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

public import Papers.arxiv_2610_02187.Model
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Optimization.Conic.MatrixSLemma
import PaperLib.Optimization.Conic.SProcedure
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Record Margin SDP, Explicit Certificates, and Exact-Fit Equivalence

Formalizes `\eqref{eq:record-margin}`, SDP attainment (`H_*`), the explicit certificate
`exactRecordCertificate`, sufficiency without rank assumptions on `[X; U]`, and exact-fit
necessity including failure at `\delta_w = r_{\mathrm{rec}}(X, Y)` (Section 4.1
`\label{sec:record-certificates}`, Lemma `\ref{lem:margin}`, Appendix `\ref{app:records}` of
`arXiv:2610.02187v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Record Margin Semidefinite Program and Attainment -/

section RecordMarginSDP

/-- The `(2n × 2n)` symmetric block matrix in the record margin SDP `\eqref{eq:record-margin}`. -/
def recordMarginBlock {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks (X * Xᵀ - H - t • 1) (X * Yᵀ) (Y * Xᵀ) (Y * Yᵀ + H)

lemma recordMarginBlock_def {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : recordMarginBlock X Y H t =
      fromBlocks (X * Xᵀ - H - t • 1) (X * Yᵀ) (Y * Xᵀ) (Y * Yᵀ + H) := by rfl

lemma recordMarginBlock_apply {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (i j : Fin n ⊕ Fin n) :
    recordMarginBlock X Y H t i j =
      fromBlocks (X * Xᵀ - H - t • 1) (X * Yᵀ) (Y * Xᵀ) (Y * Yᵀ + H) i j := by rfl

/-- Feasibility predicate `(H, t)` for `\eqref{eq:record-margin}`. -/
def IsRecordMarginFeasible {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Prop :=
  H.PosSemidef ∧ (recordMarginBlock X Y H t).PosSemidef

lemma isRecordMarginFeasible_def {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : IsRecordMarginFeasible X Y H t =
      (H.PosSemidef ∧ (recordMarginBlock X Y H t).PosSemidef) := by rfl

lemma isRecordMarginFeasible_iff {n T : ℕ} {X Y : Matrix (Fin n) (Fin T) ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} :
    IsRecordMarginFeasible X Y H t ↔ H.PosSemidef ∧ (recordMarginBlock X Y H t).PosSemidef := by
  rw [isRecordMarginFeasible_def]

/-- Optimal squared value `r_{\mathrm{rec}}(X, Y)^2` of the record margin SDP. -/
def recordMarginSq {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ) : ℝ :=
  sSup {t : ℝ | ∃ H, IsRecordMarginFeasible X Y H t}

lemma recordMarginSq_def {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ) :
    recordMarginSq X Y = sSup {t : ℝ | ∃ H, IsRecordMarginFeasible X Y H t} := by rfl

/-- Record margin `r_{\mathrm{rec}}(X, Y) = √(r_{\mathrm{rec}}(X, Y)^2) ≥ 0`. -/
def recordMargin {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ) : ℝ :=
  Real.sqrt (recordMarginSq X Y)

lemma recordMargin_def {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ) :
    recordMargin X Y = Real.sqrt (recordMarginSq X Y) := by rfl

private lemma mul_transpose_single_le_l2OpNorm_sq {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ)
    (i : Fin n) : (X * Xᵀ) i i ≤ ‖X‖ ^ 2 := by
  let e : Fin n → ℝ := Pi.single i 1
  have he : l2VecNorm e = 1 := by
    have hsq : l2VecNorm e ^ 2 = 1 := by rw [l2VecNorm_sq]; simp [e, Pi.single_apply]
    nlinarith [l2VecNorm_nonneg e]
  have hii : (X * Xᵀ) i i = l2VecNorm (Xᵀ *ᵥ e) ^ 2 := by
    rw [l2VecNorm_sq_eq_dotProduct, Matrix.mul_apply, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
  exact hii ▸ pow_le_pow_left₀ (l2VecNorm_nonneg _)
    (by simpa [Matrix.l2_opNorm_transpose, he] using l2VecNorm_mulVec_le Xᵀ e) 2

lemma isRecordMarginFeasible_zero {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ) :
    IsRecordMarginFeasible X Y 0 0 := by
  rw [isRecordMarginFeasible_iff, recordMarginBlock_def]
  refine ⟨Matrix.PosSemidef.zero, ?_⟩
  have hblk : fromBlocks (X * Xᵀ - 0 - (0 : ℝ) • 1) (X * Yᵀ) (Y * Xᵀ) (Y * Yᵀ + 0) =
      (fromRows X Y)ᴴᴴ * (fromRows X Y)ᴴ := by
    rw [conjTranspose_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_fromRows,
      fromRows_mul_fromCols]; simp
  exact hblk ▸ Matrix.posSemidef_conjTranspose_mul_self (fromRows X Y)ᴴ

private lemma le_l2OpNorm_sq_of_isRecordMarginFeasible {n T : ℕ} [NeZero n]
    {X Y : Matrix (Fin n) (Fin T) ℝ} {H : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (h : IsRecordMarginFeasible X Y H t) : t ≤ ‖X‖ ^ 2 := by
  rw [isRecordMarginFeasible_iff, recordMarginBlock_def] at h
  have hH0 : 0 ≤ H 0 0 := h.1.diag_nonneg (i := 0)
  have hblk0 := h.2.diag_nonneg (i := Sum.inl 0)
  simp only [fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hblk0
  linarith [mul_transpose_single_le_l2OpNorm_sq X 0]

lemma recordMarginSq_bddAbove {n T : ℕ} [NeZero n] (X Y : Matrix (Fin n) (Fin T) ℝ) :
    BddAbove {t : ℝ | ∃ H, IsRecordMarginFeasible X Y H t} :=
  ⟨‖X‖ ^ 2, fun _ ⟨_, h⟩ ↦ le_l2OpNorm_sq_of_isRecordMarginFeasible h⟩

lemma recordMarginSq_nonneg {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ) :
    0 ≤ recordMarginSq X Y := by
  rw [recordMarginSq_def]
  by_cases hbdd : BddAbove {t : ℝ | ∃ H, IsRecordMarginFeasible X Y H t}
  · exact le_csSup hbdd ⟨0, isRecordMarginFeasible_zero X Y⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

lemma recordMargin_nonneg {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ) : 0 ≤ recordMargin X Y :=
  Real.sqrt_nonneg _

lemma recordMargin_sq {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ) :
    recordMargin X Y ^ 2 = recordMarginSq X Y := Real.sq_sqrt (recordMarginSq_nonneg X Y)

lemma recordMargin_le_l2OpNorm {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ) :
    recordMargin X Y ≤ ‖X‖ := by
  by_cases hn : n = 0
  · subst hn
    have hset : {t : ℝ | ∃ H : Matrix (Fin 0) (Fin 0) ℝ, IsRecordMarginFeasible X Y H t} =
        Set.univ := Set.eq_univ_of_forall fun _ ↦ ⟨0, by
      rw [isRecordMarginFeasible_iff, recordMarginBlock_def]
      refine ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (by ext (i | i) <;> exact i.elim0) fun v ↦ ?_⟩
      simp [show v = 0 by ext (i | i) <;> exact i.elim0]⟩
    rw [recordMargin_def, recordMarginSq_def, hset, Real.sSup_univ, Real.sqrt_zero]
    exact norm_nonneg _
  · have : NeZero n := ⟨hn⟩
    have hsq : recordMarginSq X Y ≤ ‖X‖ ^ 2 := csSup_le ⟨0, 0, isRecordMarginFeasible_zero X Y⟩
      fun _ ⟨_, h⟩ ↦ le_l2OpNorm_sq_of_isRecordMarginFeasible h
    rw [recordMargin_def]; exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg X))

private lemma posSemidef_entry_abs_le_of_isRecordMarginFeasible {n T : ℕ}
    {X Y : Matrix (Fin n) (Fin T) ℝ} {H : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (h : IsRecordMarginFeasible X Y H t) (ht : 0 ≤ t) (i j : Fin n) : |H i j| ≤ ‖X‖ ^ 2 := by
  rw [isRecordMarginFeasible_iff, recordMarginBlock_def] at h
  have hdiag (k : Fin n) : H k k ≤ ‖X‖ ^ 2 := by
    have hblk := h.2.diag_nonneg (i := Sum.inl k)
    simp only [fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at hblk; linarith [mul_transpose_single_le_l2OpNorm_sq X k]
  have hsym : H j i = H i j := by simpa [star_trivial] using h.1.isHermitian.apply i j
  have hsing (a b : Fin n) : (Pi.single a (1 : ℝ)) ⬝ᵥ H *ᵥ (Pi.single b (1 : ℝ)) = H a b := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hquad (s : ℝ) : 0 ≤ H i i + 2 * s * H i j + s ^ 2 * H j j := by
    have hv := h.1.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + s • Pi.single j (1 : ℝ))
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsing, hsym] at hv; linarith
  have h1 := hquad 1; have h2 := hquad (-1); norm_num at h1 h2
  have habs : |H i j| ≤ (H i i + H j j) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [hdiag i, hdiag j]

/-- Attainment of the record margin SDP maximum `recordMarginSq X Y` when `n ≥ 1`. -/
theorem exists_isRecordMarginFeasible_eq {n T : ℕ} [NeZero n] (X Y : Matrix (Fin n) (Fin T) ℝ) :
    ∃ H : Matrix (Fin n) (Fin n) ℝ, IsRecordMarginFeasible X Y H (recordMarginSq X Y) := by
  let K : Set (Matrix (Fin n) (Fin n) ℝ × ℝ) :=
    {p | IsRecordMarginFeasible X Y p.1 p.2 ∧ 0 ≤ p.2}
  have hKclosed : IsClosed K := by
    have hcont : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × ℝ ↦
        recordMarginBlock X Y p.1 p.2) := by
      simp only [recordMarginBlock_def]
      exact Continuous.matrix_fromBlocks
        ((continuous_const.sub continuous_fst).sub (continuous_snd.smul continuous_const))
        continuous_const continuous_const (continuous_const.add continuous_fst)
    rw [show K = (Prod.fst ⁻¹' {H | PosSemidef H}) ∩ ((fun p ↦ recordMarginBlock X Y p.1 p.2) ⁻¹'
        {M | PosSemidef M}) ∩ (Prod.snd ⁻¹' Set.Ici 0) by
      ext p; simp only [K, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ici,
        isRecordMarginFeasible_iff, and_assoc]]
    exact ((isClosed_setOfPred_posSemidef.preimage continuous_fst).inter
      (isClosed_setOfPred_posSemidef.preimage hcont)).inter (isClosed_Ici.preimage continuous_snd)
  have hKsub : K ⊆ Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) ((n : ℝ) * ‖X‖ ^ 2) ×ˢ
      Set.Icc 0 (‖X‖ ^ 2) := fun ⟨H, t⟩ ⟨hfeas, ht0⟩ ↦ ⟨by
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa [Fintype.card_fin] using Matrix.l2_opNorm_le_card_mul_of_entry_le (A := H)
      (sq_nonneg ‖X‖) fun i j ↦ by simpa only [Real.norm_eq_abs] using
        posSemidef_entry_abs_le_of_isRecordMarginFeasible hfeas ht0 i j,
    ht0, le_l2OpNorm_sq_of_isRecordMarginFeasible hfeas⟩
  have hSndCompact : IsCompact (Prod.snd '' K) := (((isCompact_closedBall _ _).prod
    isCompact_Icc).of_isClosed_subset hKclosed hKsub).image continuous_snd
  have hSndNe : (Prod.snd '' K).Nonempty :=
    ⟨0, (0, 0), ⟨isRecordMarginFeasible_zero X Y, le_rfl⟩, rfl⟩
  have hsSup_eq : sSup (Prod.snd '' K) = recordMarginSq X Y := by
    rw [recordMarginSq_def]
    refine le_antisymm (csSup_le hSndNe fun _ ⟨⟨_, _⟩, ⟨hf, _⟩, rfl⟩ ↦
      le_csSup (recordMarginSq_bddAbove X Y) ⟨_, hf⟩)
      (csSup_le ⟨0, 0, isRecordMarginFeasible_zero X Y⟩ fun t ⟨H, hf⟩ ↦ ?_)
    by_cases ht : 0 ≤ t
    · exact le_csSup hSndCompact.bddAbove ⟨(H, t), ⟨hf, ht⟩, rfl⟩
    · exact (le_of_not_ge ht).trans (le_csSup hSndCompact.bddAbove
        ⟨(0, 0), ⟨isRecordMarginFeasible_zero X Y, le_rfl⟩, rfl⟩)
  rcases hsSup_eq ▸ hSndCompact.sSup_mem hSndNe with ⟨⟨H, _⟩, ⟨hfeas, _⟩, rfl⟩; exact ⟨H, hfeas⟩

end RecordMarginSDP

/-! ### 2. Shared Matrix Helpers, Explicit Certificate, and Sufficiency -/

section RecordCertificate

private lemma dotProduct_self_pos {α : Type*} [Fintype α] {v : α → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := l2VecNorm_sq_eq_dotProduct v ▸ pow_pos (lt_of_le_of_ne (l2VecNorm_nonneg v)
  (Ne.symm (mt (l2VecNorm_eq_zero_iff v).mp hv))) 2

private lemma transpose_eq_of_posDef {α : Type*} [Finite α] {M : Matrix α α ℝ} (hM : M.PosDef) :
    Mᵀ = M := by
  have : Fintype α := Fintype.ofFinite α
  simpa [conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq

private lemma dotProduct_transpose_mul_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (N : Matrix α α ℝ) (x : β → ℝ) :
    x ⬝ᵥ (Mᵀ * N * M) *ᵥ x = (M *ᵥ x) ⬝ᵥ N *ᵥ (M *ᵥ x) := by
  simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma dotProduct_transpose_mul_self_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : β → ℝ) : x ⬝ᵥ (Mᵀ * M) *ᵥ x = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  classical
  simpa only [Matrix.mul_one, Matrix.one_mulVec] using dotProduct_transpose_mul_mulVec M 1 x

private lemma posDef_mul_inv {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')

private lemma posDef_inv_mul {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')

private lemma posDef_inv_inv {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : M⁻¹⁻¹ = M := Matrix.inv_eq_left_inv (posDef_mul_inv hM)

private lemma smul_posDef_inv {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0)
    {M : Matrix n n ℝ} (hM : M.PosDef) : (c • M)⁻¹ = c⁻¹ • M⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      posDef_mul_inv hM]

private lemma isHermitian_transpose_mul_self_mul {α β : Type*} [Fintype α] [Finite β]
    {P : Matrix α α ℝ} (hP : P.IsHermitian) (M : Matrix α β ℝ) : (Mᵀ * P * M).IsHermitian := by
  have : Fintype β := Fintype.ofFinite β
  have hPT : Pᵀ = P := by simpa [conjTranspose_eq_transpose_of_trivial] using hP.eq
  change (Mᵀ * P * M)ᴴ = Mᵀ * P * M
  rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_transpose,
    hPT, Matrix.mul_assoc]

private lemma posDef_transpose_mul_self_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) {S : Matrix n n ℝ} (hS : IsUnit S) :
    (Sᵀ * M * S).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_transpose_mul_self_mul hM.isHermitian S) fun x hx ↦ ?_
  have hSx : S *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    have h1 : x = S⁻¹ *ᵥ (S *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det S).mp hS),
        Matrix.one_mulVec]
    simpa [h0] using h1
  simpa only [star_trivial, dotProduct_transpose_mul_mulVec] using hM.dotProduct_mulVec_pos hSx

private lemma qH_posDef {n T : ℕ} (Y : Matrix (Fin n) (Fin T) ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) : (1 + Yᵀ * H⁻¹ * Y).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.woodbury_posDef (Matrix.PosDef.one (R := ℝ)) hH.inv Y

private lemma thetaStar_mul_right {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hRH : (X * (1 + Yᵀ * H⁻¹ * Y)⁻¹ * Xᵀ).PosDef)
    {Theta0 : Matrix (Fin T) (Fin n) ℝ} (hXTheta0 : X * Theta0 = 1) :
    ((1 + Yᵀ * H⁻¹ * Y)⁻¹ * Xᵀ * (X * (1 + Yᵀ * H⁻¹ * Y)⁻¹ * Xᵀ)⁻¹)ᵀ *
      (1 + Yᵀ * H⁻¹ * Y) * Theta0 = (X * (1 + Yᵀ * H⁻¹ * Y)⁻¹ * Xᵀ)⁻¹ := by
  let QH := 1 + Yᵀ * H⁻¹ * Y; let RH := X * QH⁻¹ * Xᵀ
  change (QH⁻¹ * Xᵀ * RH⁻¹)ᵀ * QH * Theta0 = RH⁻¹; have hQH := qH_posDef Y hH
  rw [transpose_mul, transpose_mul, transpose_eq_of_posDef hRH.inv, transpose_transpose,
    transpose_eq_of_posDef hQH.inv]
  calc (RH⁻¹ * (X * QH⁻¹)) * QH * Theta0 = RH⁻¹ * (X * ((QH⁻¹ * QH) * Theta0)) := by
        simp only [Matrix.mul_assoc]
    _ = RH⁻¹ := by rw [posDef_inv_mul hQH, Matrix.one_mul, hXTheta0, Matrix.mul_one]

private lemma posDef_recordMarginBlock_iff {n T : ℕ} {X Y : Matrix (Fin n) (Fin T) ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (t : ℝ) :
    (recordMarginBlock X Y H t).PosDef ↔ (X * (1 + Yᵀ * H⁻¹ * Y)⁻¹ * Xᵀ - (H + t • 1)).PosDef := by
  have hHY : (Y * Yᵀ + H).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_one,
      add_comm] using
      Matrix.PosDef.woodbury_posDef hH (Matrix.PosDef.one (n := Fin T) (R := ℝ)) Yᵀ
  have hQH_inv : (1 + Yᵀ * H⁻¹ * Y)⁻¹ = 1 - Yᵀ * (Y * Yᵀ + H)⁻¹ * Y := by
    simpa only [conjTranspose_eq_transpose_of_trivial, inv_one, Matrix.one_mul, Matrix.mul_one,
      posDef_inv_inv hH, add_comm H (Y * Yᵀ)] using
      Matrix.PosDef.woodbury_inv_eq_sub (Matrix.PosDef.one (R := ℝ)) hH.inv Y
  have hneg_blk : -fromBlocks (-(X * Xᵀ - H - t • 1)) (-(X * Yᵀ)) (-(X * Yᵀ))ᵀ (-(Y * Yᵀ + H)) =
      recordMarginBlock X Y H t := by
    rw [recordMarginBlock_def, fromBlocks_neg, transpose_neg, transpose_mul, transpose_transpose]
    simp
  have hschur_eq : -(-(X * Xᵀ - H - t • 1) + (-(X * Yᵀ)) * (Y * Yᵀ + H)⁻¹ * (-(X * Yᵀ))ᵀ) =
      X * (1 + Yᵀ * H⁻¹ * Y)⁻¹ * Xᵀ - (H + t • 1) := by
    rw [hQH_inv, transpose_neg, transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]; abel
  rw [← hneg_blk, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ hHY, hschur_eq]

/-- Explicit computable Lyapunov certificate `(K, P)` constructed from an SDP optimizer `H_*` for
`recordMarginSq X Y` at process-error bound `δ_w < r_{\mathrm{rec}}(X, Y)` without any rank
assumption on `[X; U]`. -/
def exactRecordCertificate {n m T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (δw : ℝ) : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  let Hstar : Matrix (Fin n) (Fin n) ℝ :=
    if hn : n ≠ 0 then have : NeZero n := ⟨hn⟩; (exists_isRecordMarginFeasible_eq X Y).choose
    else 0
  let eps0 : ℝ := (recordMarginSq X Y - δw ^ 2) / 2
  let H : Matrix (Fin n) (Fin n) ℝ := Hstar + eps0 • 1
  let QH : Matrix (Fin T) (Fin T) ℝ := 1 + Yᵀ * H⁻¹ * Y
  let RH : Matrix (Fin n) (Fin n) ℝ := X * QH⁻¹ * Xᵀ
  (U * (QH⁻¹ * Xᵀ * RH⁻¹), (H + δw ^ 2 • 1)⁻¹)

lemma exactRecordCertificate_def {n m T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (δw : ℝ) : exactRecordCertificate X Y U δw =
      let Hstar : Matrix (Fin n) (Fin n) ℝ :=
        if hn : n ≠ 0 then have : NeZero n := ⟨hn⟩; (exists_isRecordMarginFeasible_eq X Y).choose
        else 0
      let eps0 : ℝ := (recordMarginSq X Y - δw ^ 2) / 2
      let H : Matrix (Fin n) (Fin n) ℝ := Hstar + eps0 • 1
      let QH : Matrix (Fin T) (Fin T) ℝ := 1 + Yᵀ * H⁻¹ * Y
      let RH : Matrix (Fin n) (Fin n) ℝ := X * QH⁻¹ * Xᵀ
      (U * (QH⁻¹ * Xᵀ * RH⁻¹), (H + δw ^ 2 • 1)⁻¹) := by rfl

private lemma two_posDef_inv_sum_ineq {n : Type*} [Fintype n] [DecidableEq n]
    {S₁ S₂ : Matrix n n ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (u w : n → ℝ) :
    (u - w) ⬝ᵥ (S₁ + S₂)⁻¹ *ᵥ (u - w) ≤ u ⬝ᵥ S₁⁻¹ *ᵥ u + w ⬝ᵥ S₂⁻¹ *ᵥ w := by
  let q := (S₁ + S₂)⁻¹ *ᵥ (u - w); let xi := u - S₁ *ᵥ q
  have hmul : (S₁ + S₂) *ᵥ q = u - w := by
    dsimp [q]; rw [Matrix.mulVec_mulVec, posDef_mul_inv (hS₁.add hS₂), Matrix.one_mulVec]
  have hxi_eq : w + S₂ *ᵥ q = xi := by
    rw [Matrix.add_mulVec] at hmul; ext i
    have hi := congrFun hmul i; simp only [Pi.add_apply, Pi.sub_apply, xi] at hi ⊢; linarith
  have hinv {S : Matrix n n ℝ} (hS : S.PosDef) : S⁻¹ *ᵥ (S *ᵥ q) = q := by
    rw [Matrix.mulVec_mulVec, posDef_inv_mul hS, Matrix.one_mulVec]
  have hcross {S : Matrix n n ℝ} (hS : S.PosDef) : (S *ᵥ q) ⬝ᵥ (S⁻¹ *ᵥ xi) = xi ⬝ᵥ q := by
    rw [Matrix.dotProduct_mulVec, ← transpose_eq_of_posDef hS.inv, Matrix.vecMul_transpose,
      hinv hS, dotProduct_comm]
  have hu_quad : u ⬝ᵥ S₁⁻¹ *ᵥ u = xi ⬝ᵥ S₁⁻¹ *ᵥ xi + 2 * (xi ⬝ᵥ q) + q ⬝ᵥ S₁ *ᵥ q := by
    conv_lhs => rw [show u = xi + S₁ *ᵥ q by simp [xi]]
    rw [Matrix.mulVec_add, hinv hS₁, add_dotProduct, dotProduct_add, dotProduct_add,
      hcross hS₁, dotProduct_comm (S₁ *ᵥ q) q]; ring
  have hw_quad : w ⬝ᵥ S₂⁻¹ *ᵥ w = xi ⬝ᵥ S₂⁻¹ *ᵥ xi - 2 * (xi ⬝ᵥ q) + q ⬝ᵥ S₂ *ᵥ q := by
    conv_lhs => rw [show w = xi - S₂ *ᵥ q by rw [← hxi_eq]; abel]
    rw [Matrix.mulVec_sub, hinv hS₂, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hcross hS₂, dotProduct_comm (S₂ *ᵥ q) q]; ring
  have hq_quad : q ⬝ᵥ S₁ *ᵥ q + q ⬝ᵥ S₂ *ᵥ q = (u - w) ⬝ᵥ (S₁ + S₂)⁻¹ *ᵥ (u - w) := by
    have hsum : q ⬝ᵥ (S₁ + S₂) *ᵥ q = (u - w) ⬝ᵥ (S₁ + S₂)⁻¹ *ᵥ (u - w) := by
      rw [hmul, dotProduct_comm]
    rwa [Matrix.add_mulVec, dotProduct_add] at hsum
  have hxi_nonneg : 0 ≤ xi ⬝ᵥ (S₁⁻¹ + S₂⁻¹) *ᵥ xi := by
    simpa only [star_trivial] using (hS₁.inv.add hS₂.inv).posSemidef.dotProduct_mulVec_nonneg xi
  rw [Matrix.add_mulVec, dotProduct_add] at hxi_nonneg; linarith

private lemma exactRecordCertificate_isCertificate_aux {n m T : ℕ}
    (X Y : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    {Hstar : Matrix (Fin n) (Fin n) ℝ} {δw tStar : ℝ}
    (hHstar : IsRecordMarginFeasible X Y Hstar tStar) (hδw0 : 0 ≤ δw) (hδw_sq : δw ^ 2 < tStar) :
    let eps0 := (tStar - δw ^ 2) / 2
    let H := Hstar + eps0 • 1
    let QH := 1 + Yᵀ * H⁻¹ * Y
    let RH := X * QH⁻¹ * Xᵀ
    IsCertificate (algCompatibilitySet δw X Y U) (U * (QH⁻¹ * Xᵀ * RH⁻¹)) (H + δw ^ 2 • 1)⁻¹ := by
  rw [isRecordMarginFeasible_iff] at hHstar
  let eps0 := (tStar - δw ^ 2) / 2; have heps0 : 0 < eps0 := by dsimp [eps0]; linarith
  let H := Hstar + eps0 • 1
  have hH : H.PosDef := by
    dsimp [H]; rw [add_comm]; exact (Matrix.PosDef.one.smul heps0).add_posSemidef hHstar.1
  have hHd : (H + δw ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    hH.add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg δw))
  let P := (H + δw ^ 2 • 1)⁻¹
  have hblk_pos : (recordMarginBlock X Y H (δw ^ 2)).PosDef := by
    have hadd : recordMarginBlock X Y H (δw ^ 2) =
        eps0 • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) +
          recordMarginBlock X Y Hstar tStar := by
      rw [recordMarginBlock_def, recordMarginBlock_def, ← fromBlocks_one, fromBlocks_smul,
        fromBlocks_add, smul_zero, fromBlocks_inj]
      refine ⟨?_, (zero_add _).symm, (zero_add _).symm, by simp only [H]; abel⟩
      rw [show tStar = eps0 + eps0 + δw ^ 2 by dsimp [eps0]; linarith, add_smul, add_smul]
      simp only [H]; abel
    exact hadd ▸ (Matrix.PosDef.one.smul heps0).add_posSemidef hHstar.2
  let QH := 1 + Yᵀ * H⁻¹ * Y; let RH := X * QH⁻¹ * Xᵀ
  have hRH_sub : (RH - (H + δw ^ 2 • 1)).PosDef :=
    (posDef_recordMarginBlock_iff hH (δw ^ 2)).mp hblk_pos
  have hRH : RH.PosDef := by
    rw [show RH = (H + δw ^ 2 • 1) + (RH - (H + δw ^ 2 • 1)) by abel]; exact hHd.add hRH_sub
  let Theta := QH⁻¹ * Xᵀ * RH⁻¹
  have hXTheta : X * Theta = 1 := by
    calc X * (QH⁻¹ * Xᵀ * RH⁻¹) = RH * RH⁻¹ := by simp only [RH, Matrix.mul_assoc]
      _ = 1 := posDef_mul_inv hRH
  have hP_sub_RHinv : (P - RH⁻¹).PosDef := Matrix.PosDef.inv_sub_inv_posDef hHd hRH_sub
  have hTheta_eq : Thetaᵀ * Theta + (Y * Theta)ᵀ * H⁻¹ * (Y * Theta) = RH⁻¹ := by
    have h1 : Thetaᵀ * (1 + Yᵀ * H⁻¹ * Y) * Theta =
        Thetaᵀ * Theta + (Y * Theta)ᵀ * H⁻¹ * (Y * Theta) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, transpose_mul, Matrix.mul_assoc]
    rw [← h1]; exact thetaStar_mul_right X Y hH hRH hXTheta
  rw [isCertificate_iff]; refine ⟨hHd.inv, fun p hp ↦ ?_⟩; rw [mem_algCompatibilitySet_iff] at hp
  let W' := Y - p.1 * X - p.2 * U
  have hcl : p.1 + p.2 * (U * Theta) = Y * Theta - W' * Theta := by
    rw [show p.1 + p.2 * (U * Theta) = (p.1 * X + p.2 * U) * Theta by
      simp only [Matrix.add_mul, Matrix.mul_assoc, hXTheta, Matrix.mul_one],
      show p.1 * X + p.2 * U = Y - W' by dsimp [W']; abel, Matrix.sub_mul]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (hHd.inv.isHermitian.sub (isHermitian_transpose_mul_self_mul hHd.inv.isHermitian _))
    fun x hx ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  change 0 < x ⬝ᵥ P *ᵥ x -
    x ⬝ᵥ ((p.1 + p.2 * (U * Theta))ᵀ * P * (p.1 + p.2 * (U * Theta))) *ᵥ x
  rw [hcl, dotProduct_transpose_mul_mulVec]
  let u := (Y * Theta) *ᵥ x; let z := Theta *ᵥ x; let w := W' *ᵥ z
  have hy_eq : (Y * Theta - W' * Theta) *ᵥ x = u - w := by
    rw [Matrix.sub_mulVec]; simp only [u, w, z, Matrix.mulVec_mulVec]
  have hbound : (u - w) ⬝ᵥ P *ᵥ (u - w) ≤ u ⬝ᵥ H⁻¹ *ᵥ u + z ⬝ᵥ z := by
    rcases eq_or_lt_of_le hδw0 with rfl | hδw_pos
    · have hw0 : w = 0 := by simp [w, norm_le_zero_iff.mp hp, W']
      have hz0 : 0 ≤ z ⬝ᵥ z := by simpa only [star_trivial] using dotProduct_self_star_nonneg z
      rw [hw0, sub_zero]; simp only [P, zero_pow two_ne_zero, zero_smul, add_zero]; linarith
    · have hw_le : w ⬝ᵥ (δw ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ w ≤ z ⬝ᵥ z := by
        rw [smul_posDef_inv (pow_ne_zero 2 hδw_pos.ne') Matrix.PosDef.one, inv_one,
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        have hnorm_w := pow_le_pow_left₀ (l2VecNorm_nonneg w)
          ((l2VecNorm_mulVec_le W' z).trans (mul_le_mul_of_nonneg_right hp (l2VecNorm_nonneg z))) 2
        rw [mul_pow, l2VecNorm_sq_eq_dotProduct, l2VecNorm_sq_eq_dotProduct] at hnorm_w
        rwa [inv_mul_le_iff₀ (pow_pos hδw_pos 2)]
      exact (two_posDef_inv_sum_ineq hH (Matrix.PosDef.one.smul (pow_pos hδw_pos 2)) u w).trans
        (add_le_add le_rfl hw_le)
  have hrhs_eq : u ⬝ᵥ H⁻¹ *ᵥ u + z ⬝ᵥ z = x ⬝ᵥ RH⁻¹ *ᵥ x := by
    rw [← hTheta_eq, Matrix.add_mulVec, dotProduct_add,
      dotProduct_transpose_mul_self_mulVec Theta x,
      dotProduct_transpose_mul_mulVec (Y * Theta) H⁻¹ x]; ring
  have hstrict : 0 < x ⬝ᵥ (P - RH⁻¹) *ᵥ x := by
    simpa only [star_trivial] using hP_sub_RHinv.dotProduct_mulVec_pos hx
  rw [Matrix.sub_mulVec, dotProduct_sub] at hstrict; rw [hy_eq]; linarith

/-- If `0 ≤ δ_w < r_{\mathrm{rec}}(X, Y)`, `exactRecordCertificate X Y U δ_w` certifies
`algCompatibilitySet δ_w X Y U` without any rank assumption on `[X; U]`. -/
theorem exactRecordCertificate_isCertificate {n m T : ℕ} [NeZero n]
    (X Y : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) {δw : ℝ}
    (hδw0 : 0 ≤ δw) (hδw : δw < recordMargin X Y) : IsCertificate (algCompatibilitySet δw X Y U)
      (exactRecordCertificate X Y U δw).1 (exactRecordCertificate X Y U δw).2 := by
  have hHstar : (if hn : n ≠ 0 then have : NeZero n := ⟨hn⟩
      (exists_isRecordMarginFeasible_eq X Y).choose else 0) =
      (exists_isRecordMarginFeasible_eq X Y).choose := by
    split_ifs with h <;> first | rfl | exact absurd (NeZero.ne n) h
  have hδw_sq : δw ^ 2 < recordMarginSq X Y := by
    rw [← recordMargin_sq X Y]; exact sq_lt_sq' (by linarith [recordMargin_nonneg X Y]) hδw
  rw [exactRecordCertificate_def]; dsimp only; rw [hHstar]
  exact exactRecordCertificate_isCertificate_aux X Y U
    (exists_isRecordMarginFeasible_eq X Y).choose_spec hδw0 hδw_sq

/-- If `Σ_{δ_w}(X, Y, U)` is nonempty and `0 ≤ δ_w < r_{\mathrm{rec}}(X, Y)`, then
`Σ_{δ_w}(X, Y, U)` is certifiable. -/
theorem isCertifiable_algCompatibilitySet_of_lt_recordMargin {n m T : ℕ} [NeZero n]
    {X Y : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ} {δw : ℝ}
    (hne : (algCompatibilitySet δw X Y U).Nonempty) (hδw0 : 0 ≤ δw) (hδw : δw < recordMargin X Y) :
    IsCertifiable (algCompatibilitySet δw X Y U) :=
  isCertifiable_iff.mpr ⟨hne, _, _, exactRecordCertificate_isCertificate X Y U hδw0 hδw⟩

end RecordCertificate

/-! ### 3. Exact-Fit Necessity and Equivalence -/

section ExactFitNecessity

open scoped MatrixOrder

private lemma exactFit_rightInverse_of_isCertificate {n m T : ℕ} [NeZero n]
    {X Y : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {δw : ℝ}
    (hδw0 : 0 ≤ δw) (hfit : Y = A * X + B * U)
    {K : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hcert : IsCertificate (algCompatibilitySet δw X Y U) K P) :
    let Z := fromRows X U
    let Theta0 := Z.pinv * fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K
    X * Theta0 = 1 ∧ U * Theta0 = K ∧ Z.pinv * Z * Theta0 = Theta0 := by
  let Z := fromRows X U; let M0 := fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K
  let I_nm : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := 1
  have hdiff : (I_nm - Z * Z.pinv) * M0 = 0 := by
    by_contra hne
    have hex : ∃ i0 j0, ((I_nm - Z * Z.pinv) * M0) i0 j0 ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hne (Matrix.ext fun i j ↦ hnone i j)
    rcases hex with ⟨i0, j0, hc⟩
    let c := ((I_nm - Z * Z.pinv) * M0) i0 j0
    let gA : Fin n → ℝ := fun k ↦ (I_nm - Z * Z.pinv) i0 (Sum.inl k)
    let gB : Fin m → ℝ := fun k ↦ (I_nm - Z * Z.pinv) i0 (Sum.inr k)
    have hZ0 : (I_nm - Z * Z.pinv) * Z = 0 := by
      dsimp [I_nm]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]
    have hgZ (s : Fin T) : (∑ k : Fin n, gA k * X k s) + ∑ k : Fin m, gB k * U k s = 0 := by
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Z, gA, gB] using congrFun (congrFun hZ0 i0) s
    have hc_eq : gA j0 + ∑ k : Fin m, gB k * K k j0 = c := by
      dsimp [c]; rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [M0, gA, gB, Matrix.one_apply]
    let t := ((n : ℝ) + |(A + B * K).trace| + 1) / c; let v : Fin n → ℝ := Pi.single j0 t
    let A' := A + Matrix.vecMulVec v gA; let B' := B + Matrix.vecMulVec v gB
    have hmem : (A', B') ∈ algCompatibilitySet δw X Y U := by
      rw [mem_algCompatibilitySet_iff]
      have hpert : Matrix.vecMulVec v gA * X + Matrix.vecMulVec v gB * U = 0 := by
        ext i s; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          Matrix.zero_apply, mul_assoc, ← Finset.mul_sum, ← mul_add, hgZ s, mul_zero]
      rw [show Y - A' * X - B' * U = (Y - A * X - B * U) -
          (Matrix.vecMulVec v gA * X + Matrix.vecMulVec v gB * U) by
        simp only [A', B', Matrix.add_mul]; abel, hfit, hpert, sub_zero,
        show A * X + B * U - A * X - B * U = 0 by abel, norm_zero]
      exact hδw0
    have htr_lt := isSchurStable_abs_trace_lt_card (hcert.isSchurStable hmem)
    have hpert_tr : (Matrix.vecMulVec v gA + Matrix.vecMulVec v gB * K).trace = t * c := by
      simp only [Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.mul_apply,
        Matrix.vecMulVec_apply, Finset.sum_add_distrib, v, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        mul_assoc, ← Finset.mul_sum, ← mul_add, hc_eq]
    have htr_eq : (A' + B' * K).trace = (A + B * K).trace + t * c := by
      rw [show A' + B' * K = (A + B * K) + (Matrix.vecMulVec v gA + Matrix.vecMulVec v gB * K) by
        simp only [A', B', Matrix.add_mul]; abel, Matrix.trace_add, hpert_tr]
    have htc : t * c = (n : ℝ) + |(A + B * K).trace| + 1 := div_mul_cancel₀ _ hc
    linarith [le_abs_self (A' + B' * K).trace, neg_le_abs (A + B * K).trace]
  have hZTheta : Z * (Z.pinv * M0) = M0 := (sub_eq_zero.mp <| by
    simpa only [I_nm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] using hdiff).symm
  exact ⟨by ext i j; simpa [Z, M0] using congrFun (congrFun hZTheta (Sum.inl i)) j,
    by ext i j; simpa [Z, M0] using congrFun (congrFun hZTheta (Sum.inr i)) j,
    by simp only [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]⟩

private lemma recordMarginSq_gt_of_inv_sub_posDef {n T : ℕ} [NeZero n]
    (X Y : Matrix (Fin n) (Fin T) ℝ) {Theta0 : Matrix (Fin T) (Fin n) ℝ}
    (hXTheta : X * Theta0 = 1) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t)
    (hineq : ((H + t • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ -
      Theta0ᵀ * (1 + Yᵀ * H⁻¹ * Y) * Theta0).PosDef) : t < recordMarginSq X Y := by
  let QH := 1 + Yᵀ * H⁻¹ * Y; have hQH := qH_posDef Y hH; let RH := X * QH⁻¹ * Xᵀ
  have hRH : RH.PosDef := by
    have hherm : RH.IsHermitian := by
      simpa [RH, transpose_transpose] using
        isHermitian_transpose_mul_self_mul hQH.inv.isHermitian Xᵀ
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
    have hXTx_ne : Xᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      have h1 : Theta0ᵀ *ᵥ (Xᵀ *ᵥ x) = x := by
        rw [Matrix.mulVec_mulVec, ← transpose_mul, hXTheta, transpose_one, Matrix.one_mulVec]
      simpa [h0] using h1.symm
    have heq : x ⬝ᵥ RH *ᵥ x = (Xᵀ *ᵥ x) ⬝ᵥ QH⁻¹ *ᵥ (Xᵀ *ᵥ x) := by
      simpa only [RH, transpose_transpose] using dotProduct_transpose_mul_mulVec Xᵀ QH⁻¹ x
    simpa only [star_trivial, heq] using hQH.inv.dotProduct_mulVec_pos hXTx_ne
  let ThetaStar := QH⁻¹ * Xᵀ * RH⁻¹
  have hXThetaStar : X * ThetaStar = 1 := by
    calc X * (QH⁻¹ * Xᵀ * RH⁻¹) = RH * RH⁻¹ := by simp only [RH, Matrix.mul_assoc]
      _ = 1 := posDef_mul_inv hRH
  have hTheta_sub : (Theta0ᵀ * QH * Theta0 - RH⁻¹).PosSemidef := by
    have h1 := thetaStar_mul_right X Y hH hRH hXTheta
    have h2 : Theta0ᵀ * QH * ThetaStar = RH⁻¹ := Matrix.transpose_injective <| by
      rw [transpose_mul (Theta0ᵀ * QH) ThetaStar, transpose_mul Theta0ᵀ QH, transpose_transpose,
        transpose_eq_of_posDef hQH, ← Matrix.mul_assoc, h1, transpose_eq_of_posDef hRH.inv]
    rw [show Theta0ᵀ * QH * Theta0 - RH⁻¹ = (Theta0 - ThetaStar)ᵀ * QH * (Theta0 - ThetaStar) by
      rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, h1, h2,
        thetaStar_mul_right X Y hH hRH hXThetaStar]; abel]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hQH.posSemidef.conjTranspose_mul_mul_same (Theta0 - ThetaStar)
  have hinv_diff : ((H + t • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - RH⁻¹).PosDef := by
    rw [show (H + t • 1)⁻¹ - RH⁻¹ =
      ((H + t • 1)⁻¹ - Theta0ᵀ * QH * Theta0) + (Theta0ᵀ * QH * Theta0 - RH⁻¹) by abel]
    exact hineq.add_posSemidef hTheta_sub
  have hblk : (recordMarginBlock X Y H t).PosDef :=
    (posDef_recordMarginBlock_iff hH t).mpr (Matrix.PosDef.sub_posDef_of_inv_sub_inv_posDef hRH
      (hH.add_posSemidef (Matrix.PosSemidef.one.smul ht0)) hinv_diff)
  let d : ℝ := Fintype.card (Fin n ⊕ Fin n)
  let eta := hblk.isHermitian.minEigenvalue / (2 * d)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have heta : 0 < eta := div_pos hblk.minEigenvalue_pos (by positivity)
  let E := fromBlocks (eta • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 (0 : Matrix (Fin n) (Fin n) ℝ)
  have hdiff : recordMarginBlock X Y H t - recordMarginBlock X Y H (t + eta) = E := by
    rw [recordMarginBlock_def, recordMarginBlock_def, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add, fromBlocks_inj]
    refine ⟨?_, by abel, by abel, by abel⟩; rw [add_smul]; abel
  have hherm_eta : (recordMarginBlock X Y H (t + eta)).IsHermitian := by
    rw [show recordMarginBlock X Y H (t + eta) = recordMarginBlock X Y H t - E by
      rw [← hdiff]; abel]
    exact hblk.isHermitian.sub (by ext (i | i) (j | j) <;> simp [E, Matrix.one_apply, eq_comm])
  have hblk_eta : (recordMarginBlock X Y H (t + eta)).PosDef := by
    refine hblk.posDef_of_l2_opNorm_sub_le hherm_eta (by norm_num : (1 / 2 : ℝ) < 1) ?_
    rw [hdiff]
    have hnorm : ‖E‖ ≤ d * eta := by
      refine Matrix.l2_opNorm_le_card_mul_of_entry_le heta.le fun i j ↦ ?_
      rcases i with i | i <;> rcases j with j | j
      · by_cases hij : i = j <;> simp [E, hij, Real.norm_eq_abs, abs_of_pos heta, heta.le]
      · simp [E, heta.le]
      · simp [E, heta.le]
      · simp [E, heta.le]
    exact hnorm.trans_eq (by dsimp [eta]; field_simp [hd.ne'])
  have hle_sup : t + eta ≤ recordMarginSq X Y :=
    le_csSup (recordMarginSq_bddAbove X Y) ⟨H, hH.posSemidef, hblk_eta.posSemidef⟩
  linarith

private lemma exactFit_perturbation_posDef {n m T : ℕ}
    {X Y : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {δw : ℝ}
    (hδw0 : 0 ≤ δw) (hfit : Y = A * X + B * U)
    {K : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hKP : IsCertificate (algCompatibilitySet δw X Y U) K P)
    {Theta0 : Matrix (Fin T) (Fin n) ℝ} (hXTheta0 : X * Theta0 = 1) (hUTheta0 : U * Theta0 = K)
    (hpi : (fromRows X U).pinv * fromRows X U * Theta0 = Theta0) :
    ∃ R1 : Matrix (Fin n) (Fin n) ℝ, IsUnit R1 ∧ R1ᵀ * R1 = Theta0ᵀ * Theta0 ∧
      ∀ Δ : Matrix (Fin n) (Fin n) ℝ, ‖Δ‖ ≤ δw →
        (P - (Y * Theta0 - Δ * R1)ᵀ * P * (Y * Theta0 - Δ * R1)).PosDef := by
  let Z := fromRows X U; let G0 := Theta0ᵀ * Theta0
  have hG0 : G0.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by simpa [G0] using isHermitian_transpose_mul_self_mul isHermitian_one Theta0) fun x hx ↦ ?_
    have hTx : Theta0 *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      simpa [h0] using (show x = X *ᵥ (Theta0 *ᵥ x) by
        rw [Matrix.mulVec_mulVec, hXTheta0, Matrix.one_mulVec])
    simpa only [star_trivial, G0, dotProduct_transpose_mul_self_mulVec] using
      dotProduct_self_pos hTx
  let R1 := hG0.posSemidef.choleskyLower
  have hR1_mul : R1ᵀ * R1 = G0 := hG0.posSemidef.transpose_choleskyLower_mul_self
  have hR1_unit : IsUnit R1 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
    exact hG0.det_pos.ne' (by rw [← hR1_mul, Matrix.det_mul, Matrix.det_transpose, hdet, mul_zero])
  have hR1_det := (Matrix.isUnit_iff_isUnit_det R1).mp hR1_unit
  have hR1_inv : R1 * R1⁻¹ = 1 := Matrix.mul_nonsing_inv R1 hR1_det
  have hinv_R1 : R1⁻¹ * R1 = 1 := Matrix.nonsing_inv_mul R1 hR1_det
  let V1 := Theta0 * R1⁻¹
  have hV1T_V1 : V1ᵀ * V1 = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Theta0ᵀ Theta0,
      show Theta0ᵀ * Theta0 = R1ᵀ * R1 from hR1_mul.symm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc R1⁻¹ᵀ, ← transpose_mul, hR1_inv, transpose_one, Matrix.one_mul, hR1_inv]
  have hV1_norm : ‖V1‖ ≤ 1 := by
    rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]
    simpa only [conjTranspose_eq_transpose_of_trivial, hV1T_V1, sub_self] using
      Matrix.PosSemidef.zero
  have hpi_V1 : Z.pinv * Z * V1 = V1 := by dsimp [V1]; rw [← Matrix.mul_assoc, hpi]
  have hV1_R1 : V1 * R1 = Theta0 := by dsimp [V1]; rw [Matrix.mul_assoc, hinv_R1, Matrix.mul_one]
  refine ⟨R1, hR1_unit, hR1_mul, fun Δ hΔ ↦ ?_⟩
  let W' := Δ * V1ᵀ; let M' := fromCols A B - W' * Z.pinv
  let A' := M'.submatrix id Sum.inl; let B' := M'.submatrix id Sum.inr
  have hM'_eq : fromCols A' B' = M' := by ext i (j | j) <;> simp [A', B']
  have hV1_proj : V1ᵀ * (Z.pinv * Z) = V1ᵀ := by
    have hherm : (Z.pinv * Z)ᵀ = Z.pinv * Z := by
      simpa [conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul Z).eq
    rw [← hherm, ← transpose_mul, hpi_V1]
  have hmem : (A', B') ∈ algCompatibilitySet δw X Y U := by
    rw [mem_algCompatibilitySet_iff]
    have hres : Y - A' * X - B' * U = W' := by
      have hABZ' : A' * X + B' * U = A * X + B * U - W' * (Z.pinv * Z) := by
        rw [← fromCols_mul_fromRows A' B' X U, hM'_eq]
        dsimp [M']; rw [Matrix.sub_mul, Matrix.mul_assoc, fromCols_mul_fromRows]
      have hW'Z : W' * (Z.pinv * Z) = W' := by dsimp [W']; rw [Matrix.mul_assoc, hV1_proj]
      rw [show Y - A' * X - B' * U = Y - (A' * X + B' * U) by abel, hABZ', hW'Z, hfit]; abel
    rw [hres]
    calc ‖W'‖ ≤ ‖Δ‖ * ‖V1ᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖Δ‖ * ‖V1‖ := by rw [Matrix.l2_opNorm_transpose]
      _ ≤ δw * 1 := mul_le_mul hΔ hV1_norm (norm_nonneg _) hδw0
      _ = δw := mul_one δw
  have hcl_eq : A' + B' * K = Y * Theta0 - Δ * R1 := by
    have hZTheta : Z * Theta0 = fromRows 1 K := by ext (i | i) j <;> simp [Z, hXTheta0, hUTheta0]
    rw [← Matrix.mul_one A', ← fromCols_mul_fromRows A' B' 1 K, ← hZTheta, hM'_eq]
    dsimp [M']
    rw [Matrix.sub_mul, ← Matrix.mul_assoc (fromCols A B), fromCols_mul_fromRows, ← hfit,
      Matrix.mul_assoc, ← Matrix.mul_assoc Z.pinv Z Theta0, hpi]
    simp only [W', ← hV1_R1, Matrix.mul_assoc, ← Matrix.mul_assoc V1ᵀ V1 R1, hV1T_V1,
      Matrix.one_mul]
  exact hcl_eq ▸ (isCertificate_iff.mp hKP).2 (A', B') hmem

private lemma exists_H_of_exactFit_zero {n T : ℕ} [NeZero n]
    {Y : Matrix (Fin n) (Fin T) ℝ} {Theta0 : Matrix (Fin T) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (hQ0 : (P - (Y * Theta0)ᵀ * P * (Y * Theta0)).PosDef) :
    ∃ H : Matrix (Fin n) (Fin n) ℝ, H.PosDef ∧
      ((H + (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ -
        Theta0ᵀ * (1 + Yᵀ * H⁻¹ * Y) * Theta0).PosDef := by
  let lam := hQ0.isHermitian.minEigenvalue; have hlam : 0 < lam := hQ0.minEigenvalue_pos
  let c := (‖Theta0‖ ^ 2 + 1) / lam; have hc : 0 < c := div_pos (by positivity) hlam
  let Hnew := (c • P)⁻¹; refine ⟨Hnew, (hP.smul hc).inv, ?_⟩
  have hHinv : Hnew⁻¹ = c • P := posDef_inv_inv (hP.smul hc)
  rw [show (Hnew + (0 : ℝ) • 1)⁻¹ - Theta0ᵀ * (1 + Yᵀ * Hnew⁻¹ * Y) * Theta0 =
      c • (P - (Y * Theta0)ᵀ * P * (Y * Theta0)) - Theta0ᵀ * Theta0 by
    simp only [zero_smul, add_zero, hHinv, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_sub]; abel]
  have hhermT : (Theta0ᵀ * Theta0).IsHermitian := by
    simpa only [Matrix.mul_one] using isHermitian_transpose_mul_self_mul isHermitian_one Theta0
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((hQ0.isHermitian.smul (IsSelfAdjoint.all c)).sub hhermT) fun x hx ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  have hlow := hQ0.isHermitian.minEigenvalue_mul_dotProduct_le x
  have hup : x ⬝ᵥ (Theta0ᵀ * Theta0) *ᵥ x ≤ ‖Theta0‖ ^ 2 * (x ⬝ᵥ x) := by
    have h1 : x ⬝ᵥ (Theta0ᵀ * Theta0) *ᵥ x = l2VecNorm (Theta0 *ᵥ x) ^ 2 := by
      rw [l2VecNorm_sq_eq_dotProduct, dotProduct_transpose_mul_self_mulVec]
    have h2 := pow_le_pow_left₀ (l2VecNorm_nonneg _) (l2VecNorm_mulVec_le Theta0 x) 2
    rw [h1]; exact h2.trans_eq (by rw [mul_pow, l2VecNorm_sq_eq_dotProduct])
  have hvv : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
  have hc_lam : c * lam = ‖Theta0‖ ^ 2 + 1 := div_mul_cancel₀ _ hlam.ne'; nlinarith

private lemma exists_H_of_exactFit_pos {n T : ℕ} [NeZero n]
    {Y : Matrix (Fin n) (Fin T) ℝ} {Theta0 : Matrix (Fin T) (Fin n) ℝ}
    {P R1 : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hR1_unit : IsUnit R1)
    (hR1_mul : R1ᵀ * R1 = Theta0ᵀ * Theta0) {δw : ℝ} (hδw_pos : 0 < δw)
    (hpert : ∀ Δ : Matrix (Fin n) (Fin n) ℝ, ‖Δ‖ ≤ δw →
      (P - (Y * Theta0 - Δ * R1)ᵀ * P * (Y * Theta0 - Δ * R1)).PosDef) :
    ∃ H : Matrix (Fin n) (Fin n) ℝ, H.PosDef ∧
      ((H + δw ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ -
        Theta0ᵀ * (1 + Yᵀ * H⁻¹ * Y) * Theta0).PosDef := by
  let R1inv := R1⁻¹; have hR1_det := (Matrix.isUnit_iff_isUnit_det R1).mp hR1_unit
  have hR1inv_unit : IsUnit R1inv := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]; exact hR1_det.ringInverse
  have hR1_inv : R1 * R1inv = 1 := Matrix.mul_nonsing_inv R1 hR1_det
  have hinv_R1 : R1inv * R1 = 1 := Matrix.nonsing_inv_mul R1 hR1_det
  let Ptilde := R1invᵀ * P * R1inv; let Dtilde := Y * Theta0 * R1inv
  let M := fromBlocks (Ptilde - Dtildeᵀ * P * Dtilde) (δw • (Dtildeᵀ * P))
    (δw • (P * Dtilde)) (-(δw ^ 2 • P))
  let N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks 1 0 0 (-1)
  have hPT : Pᵀ = P := transpose_eq_of_posDef hP
  have hPtildeT : Ptildeᵀ = Ptilde := by
    dsimp [Ptilde]; rw [transpose_mul, transpose_mul, transpose_transpose, hPT, Matrix.mul_assoc]
  have hM_symm : M.IsSymm := by
    simp only [Matrix.IsSymm, M, fromBlocks_transpose, transpose_sub, hPtildeT, transpose_smul,
      transpose_neg, transpose_mul, transpose_transpose, hPT, Matrix.mul_assoc]
  have hN_symm : N.IsSymm := by rw [Matrix.IsSymm, fromBlocks_transpose]; simp [N]
  have hN22 : (-N.toBlocks₂₂).PosDef := by simp [N, Matrix.PosDef.one]
  have hquad_M (Z0 : Matrix (Fin n) (Fin n) ℝ) :
      Matrix.quadMatForm M Z0 = Ptilde - (Dtilde - δw • Z0)ᵀ * P * (Dtilde - δw • Z0) := by
    rw [Matrix.quadMatForm_eq_add]
    simp only [M, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_sub, smul_smul,
      Matrix.mul_assoc, ← sq]; abel
  have hquad_N (Z0 : Matrix (Fin n) (Fin n) ℝ) : Matrix.quadMatForm N Z0 = 1 - Z0ᵀ * Z0 := by
    rw [Matrix.quadMatForm_eq_add]; simp [N, sub_eq_add_neg]
  have himp : ∀ Z0 : Matrix (Fin n) (Fin n) ℝ,
      (Matrix.quadMatForm N Z0).PosSemidef → (Matrix.quadMatForm M Z0).PosDef := by
    intro Z0 hNZ0; rw [hquad_N] at hNZ0
    have hZ0_norm : ‖Z0‖ ≤ 1 := by
      rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]
      simpa only [conjTranspose_eq_transpose_of_trivial] using hNZ0
    have hΔ_norm : ‖δw • Z0‖ ≤ δw := by
      rw [norm_smul, Real.norm_of_nonneg hδw_pos.le]
      exact mul_le_of_le_one_right hδw_pos.le hZ0_norm
    have hconj_pos := posDef_transpose_mul_self_of_isUnit (hpert (δw • Z0) hΔ_norm) hR1inv_unit
    have hDR : (Y * Theta0 - (δw • Z0) * R1) * R1inv = Dtilde - δw • Z0 := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc Z0 R1 R1inv,
        hR1_inv, Matrix.mul_one]
    have hconj : R1invᵀ * (P - (Y * Theta0 - (δw • Z0) * R1)ᵀ * P *
        (Y * Theta0 - (δw • Z0) * R1)) * R1inv = Matrix.quadMatForm M Z0 := by
      rw [hquad_M, Matrix.mul_sub, Matrix.sub_mul]; congr 1
      rw [← hDR, transpose_mul]; simp only [Matrix.mul_assoc]
    rwa [hconj] at hconj_pos
  obtain ⟨α, _, β, hβ, hLMI⟩ := (Matrix.sLemma_matrix_slater_iff hM_symm hN_symm hN22
    ⟨0, by simp [hquad_N, Matrix.PosDef.one]⟩).mp himp
  let α' := α + β / 2; have hα' : 0 < α' := by dsimp [α']; linarith
  have hMN_pos : (M - α' • N).PosDef := by
    have hsplit : M - α' • N = (β / 2) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) +
        (M - α • N - fromBlocks (β • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 0) := by
      rw [← fromBlocks_one]; simp only [M, N, α', sub_eq_add_neg, fromBlocks_smul, fromBlocks_neg,
        fromBlocks_add, smul_zero, neg_zero, fromBlocks_inj]; refine ⟨?_, ?_, ?_, ?_⟩ <;> module
    exact hsplit ▸ (Matrix.PosDef.one.smul (by linarith)).add_posSemidef hLMI
  let P1 := (δw ^ 2 / α') • P
  have hP1 : P1.PosDef := hP.smul (div_pos (pow_pos hδw_pos 2) hα')
  have hscaled_pos : (α'⁻¹ • (M - α' • N)).PosDef := hMN_pos.smul (inv_pos.mpr hα')
  have hMN_blk : α'⁻¹ • (M - α' • N) = fromBlocks (α'⁻¹ • (Ptilde - Dtildeᵀ * P * Dtilde) - 1)
      ((δw * α'⁻¹) • (Dtildeᵀ * P)) ((δw * α'⁻¹) • (P * Dtilde)) (1 - P1) := by
    simp only [M, N, P1, sub_eq_add_neg, fromBlocks_smul, fromBlocks_neg, fromBlocks_add,
      smul_zero, neg_zero, smul_add, smul_neg, smul_smul, div_eq_mul_inv, fromBlocks_inj]
    refine ⟨by simp only [inv_mul_cancel₀ hα'.ne', one_smul],
      by rw [add_zero, mul_comm], by rw [add_zero, mul_comm],
      by simp only [inv_mul_cancel₀ hα'.ne', one_smul]; rw [mul_comm, add_comm, neg_neg]⟩
  have hone_sub_P1 : (1 - P1).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_one.sub hP1.isHermitian) fun y hy ↦ ?_
    have hpos := hscaled_pos.dotProduct_mulVec_pos (x := Sum.elim 0 y)
      fun h0 ↦ hy (funext fun i ↦ congrFun h0 (Sum.inr i))
    have hdot : Sum.elim 0 y ⬝ᵥ (α'⁻¹ • (M - α' • N)) *ᵥ Sum.elim 0 y = y ⬝ᵥ (1 - P1) *ᵥ y := by
      rw [hMN_blk, Matrix.fromBlocks_mulVec]; simp [dotProduct, Fintype.sum_sum_type]
    simpa only [star_trivial, hdot] using hpos
  let Hnew := δw ^ 2 • (P1⁻¹ - 1)
  have hP1_sub : (P1⁻¹ - 1).PosDef := by
    simpa only [inv_one] using Matrix.PosDef.inv_sub_inv_posDef hP1 hone_sub_P1
  refine ⟨Hnew, hP1_sub.smul (pow_pos hδw_pos 2), ?_⟩
  have hHnew_add : (Hnew + δw ^ 2 • 1)⁻¹ = (δw ^ 2)⁻¹ • P1 := by
    rw [show Hnew + δw ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) = δw ^ 2 • P1⁻¹ by
      dsimp [Hnew]; rw [smul_sub]; abel,
      smul_posDef_inv (pow_ne_zero 2 hδw_pos.ne') hP1.inv, posDef_inv_inv hP1]
  have hHnew_inv : δw ^ 2 • Hnew⁻¹ = P1 + P1 * (1 - P1)⁻¹ * P1 := by
    have h1 : P1 + P1 * (1 - P1)⁻¹ * P1 = P1 * (1 - P1)⁻¹ := by
      calc P1 + P1 * (1 - P1)⁻¹ * P1
          = P1 * ((1 - P1)⁻¹ * (1 - P1) + (1 - P1)⁻¹ * P1) := by
            rw [posDef_inv_mul hone_sub_P1, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
        _ = P1 * (1 - P1)⁻¹ := by rw [← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
    have h2 : (P1⁻¹ - 1)⁻¹ = P1 * (1 - P1)⁻¹ := Matrix.inv_eq_right_inv <| by
      rw [← Matrix.mul_assoc (P1⁻¹ - 1), Matrix.sub_mul, posDef_inv_mul hP1, Matrix.one_mul,
        posDef_mul_inv hone_sub_P1]
    dsimp [Hnew]; rw [smul_posDef_inv (pow_ne_zero 2 hδw_pos.ne') hP1_sub, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hδw_pos.ne'), one_smul, h2, h1]
  let Ptilde1 := (δw ^ 2 / α') • Ptilde
  let Sδ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks (δw • 1) 0 0 1
  have hSδ_unit : IsUnit Sδ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, mul_one]
    exact pow_ne_zero n hδw_pos.ne'
  have hBpos := posDef_transpose_mul_self_of_isUnit hscaled_pos hSδ_unit
  have hnegT : (-(Dtildeᵀ * P1))ᵀ = -(P1 * Dtilde) := by
    rw [transpose_neg, transpose_mul, transpose_transpose, transpose_eq_of_posDef hP1]
  have hB_eq : Sδᵀ * (α'⁻¹ • (M - α' • N)) * Sδ = -fromBlocks
      (-(Ptilde1 - Dtildeᵀ * P1 * Dtilde - δw ^ 2 • 1)) (-(Dtildeᵀ * P1)) (-(Dtildeᵀ * P1))ᵀ
      (-(1 - P1)) := by
    rw [show Sδᵀ = fromBlocks (δw • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 1 by
        simp [Sδ, fromBlocks_transpose],
      hMN_blk, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg, hnegT, fromBlocks_inj]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_zero, smul_sub, Matrix.mul_sub,
      smul_smul, neg_neg, Ptilde1, P1, div_eq_mul_inv,
      show δw * (α'⁻¹ * δw) = δw ^ 2 * α'⁻¹ by ring, show δw * α'⁻¹ * δw = δw ^ 2 * α'⁻¹ by ring,
      show δw * δw = δw ^ 2 by ring, show δw * (δw * α'⁻¹) = δw ^ 2 * α'⁻¹ by ring,
      sub_self]
    exact ⟨trivial, trivial, trivial, trivial⟩
  rw [hB_eq, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ hone_sub_P1] at hBpos
  have hschur_pos : (Ptilde1 - δw ^ 2 • 1 - Dtildeᵀ * (δw ^ 2 • Hnew⁻¹) * Dtilde).PosDef := by
    have heq : -(-(Ptilde1 - Dtildeᵀ * P1 * Dtilde - δw ^ 2 • 1) +
          (-(Dtildeᵀ * P1)) * (1 - P1)⁻¹ * (-(Dtildeᵀ * P1))ᵀ) =
        Ptilde1 - δw ^ 2 • 1 - Dtildeᵀ * (δw ^ 2 • Hnew⁻¹) * Dtilde := by
      rw [hnegT, hHnew_inv]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc]; abel
    rwa [← heq]
  have hconj := (posDef_transpose_mul_self_of_isUnit hschur_pos hR1_unit).smul
    (inv_pos.mpr (pow_pos hδw_pos 2))
  have hconj_eq : (δw ^ 2)⁻¹ •
      (R1ᵀ * (Ptilde1 - δw ^ 2 • 1 - Dtildeᵀ * (δw ^ 2 • Hnew⁻¹) * Dtilde) * R1) =
      (Hnew + δw ^ 2 • 1)⁻¹ - Theta0ᵀ * (1 + Yᵀ * Hnew⁻¹ * Y) * Theta0 := by
    have hRP : R1ᵀ * Ptilde1 * R1 = (δw ^ 2 / α') • P := by
      dsimp [Ptilde1, Ptilde]; rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← transpose_mul, hinv_R1, transpose_one, Matrix.one_mul,
        Matrix.mul_assoc, hinv_R1, Matrix.mul_one]
    have hRD : Dtilde * R1 = Y * Theta0 := by
      dsimp [Dtilde]; rw [Matrix.mul_assoc, hinv_R1, Matrix.mul_one]
    have hRDR : R1ᵀ * (Dtildeᵀ * (δw ^ 2 • Hnew⁻¹) * Dtilde) * R1 =
        δw ^ 2 • ((Y * Theta0)ᵀ * Hnew⁻¹ * (Y * Theta0)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]; congr 1
      calc R1ᵀ * (Dtildeᵀ * Hnew⁻¹ * Dtilde) * R1
          = (R1ᵀ * Dtildeᵀ) * Hnew⁻¹ * (Dtilde * R1) := by simp only [Matrix.mul_assoc]
        _ = (Y * Theta0)ᵀ * Hnew⁻¹ * (Y * Theta0) := by rw [← transpose_mul, hRD]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, hRP, hRDR]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hR1_mul, smul_sub, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hδw_pos.ne'), one_smul, hHnew_add, P1]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, transpose_mul, Matrix.mul_assoc]
    abel
  rwa [hconj_eq] at hconj

/-- If `(A, B)` fits `(X, Y, U)` exactly (`Y = A * X + B * U`) and `Σ_{δ_w}(X, Y, U)` is
certifiable with `δ_w ≥ 0`, then `δ_w < r_{\mathrm{rec}}(X, Y)` (so certification fails at
equality `δ_w = r_{\mathrm{rec}}(X, Y)`). -/
theorem lt_recordMargin_of_isCertifiable_of_exactFit {n m T : ℕ} [NeZero n]
    {X Y : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {δw : ℝ}
    (hδw0 : 0 ≤ δw) (hfit : Y = A * X + B * U)
    (hcert : IsCertifiable (algCompatibilitySet δw X Y U)) : δw < recordMargin X Y := by
  rw [isCertifiable_iff] at hcert; rcases hcert with ⟨_, K, P, hKP⟩
  have hP : P.PosDef := (isCertificate_iff.mp hKP).1
  obtain ⟨hXTheta0, hUTheta0, hpi⟩ := exactFit_rightInverse_of_isCertificate hδw0 hfit hKP
  obtain ⟨R1, hR1_unit, hR1_mul, hpert⟩ :=
    exactFit_perturbation_posDef hδw0 hfit hKP hXTheta0 hUTheta0 hpi
  have hsq_lt : δw ^ 2 < recordMarginSq X Y := by
    rcases eq_or_lt_of_le hδw0 with rfl | hδw_pos
    · have hQ0 : (P - (Y * ((fromRows X U).pinv * fromRows 1 K))ᵀ * P *
          (Y * ((fromRows X U).pinv * fromRows 1 K))).PosDef := by simpa using hpert 0 (by simp)
      obtain ⟨Hnew, hHnew, hineq⟩ := exists_H_of_exactFit_zero hP hQ0
      simpa using recordMarginSq_gt_of_inv_sub_posDef X Y hXTheta0 hHnew le_rfl hineq
    · obtain ⟨Hnew, hHnew, hineq⟩ :=
        exists_H_of_exactFit_pos hP hR1_unit hR1_mul hδw_pos hpert
      exact recordMarginSq_gt_of_inv_sub_posDef X Y hXTheta0 hHnew (sq_nonneg δw) hineq
  rw [← recordMargin_sq X Y] at hsq_lt
  rcases lt_or_ge δw (recordMargin X Y) with hlt | hge
  · exact hlt
  · exfalso; linarith [pow_le_pow_left₀ (recordMargin_nonneg X Y) hge 2]

/-- For an exact-fit record `Y = A * X + B * U` with `n ≥ 1` and `0 ≤ δ_w`, the algebraic
compatibility set `Σ_{δ_w}(X, Y, U)` is certifiable if and only if
`δ_w < r_{\mathrm{rec}}(X, Y)`. -/
theorem isCertifiable_algCompatibilitySet_iff_lt_recordMargin_of_exactFit {n m T : ℕ} [NeZero n]
    {X Y : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {δw : ℝ}
    (hδw0 : 0 ≤ δw) (hfit : Y = A * X + B * U) :
    IsCertifiable (algCompatibilitySet δw X Y U) ↔ δw < recordMargin X Y := by
  refine ⟨lt_recordMargin_of_isCertifiable_of_exactFit hδw0 hfit, fun hlt ↦ ?_⟩
  have hne : (algCompatibilitySet δw X Y U).Nonempty :=
    ⟨(A, B), by rw [mem_algCompatibilitySet_iff, hfit]; simp [hδw0]⟩
  exact isCertifiable_algCompatibilitySet_of_lt_recordMargin hne hδw0 hlt

end ExactFitNecessity

end Papers.arxiv_2610_02187
