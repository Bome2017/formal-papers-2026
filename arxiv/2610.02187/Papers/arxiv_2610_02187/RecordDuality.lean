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
public import Papers.arxiv_2610_02187.RecordMargin
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Record Margin SDP Duality, Lipschitz Bound, and Pencil Obstruction

This module establishes the semidefinite dual formulation of the record margin `r_{\mathrm{rec}}`,
compactness of the dual feasible set, strong conic SDP duality and attainment, dual matrix
factorization, Lipschitz continuity of `r_{\mathrm{rec}}` with respect to operator-norm data
perturbations, the complex pencil obstruction bound, and the combined statement of Lemma 3 from
Section 4-A and Appendix C of Peregudin and
Dinh (`arXiv:2610.02187v1`). All proofs use only standard Lean axioms.

## Main declarations

- `dualMarginSet`, `dualMarginObj`: dual SDP feasible set `𝒮_n` and trace objective.
- `recordMarginSq_le_dualMarginObj`: weak duality `r_{\mathrm{rec}}(X, Y)^2 ≤ dualMarginObj X Y Ω`.
- `isCompact_dualMarginSet`: compactness of `𝒮_n`.
- `recordMarginSq_eq_sInf_dualMarginObj`, `exists_dualMarginSet_eq_recordMarginSq`: strong SDP
  duality via Slater's condition and attainment of the dual minimum.
- `exists_factorization_of_mem_dualMarginSet`: factorization `Ω = [F₁; F₂][F₁; F₂]ᵀ` with
  `‖F₁‖_F = 1`, `‖F₂‖_F ≤ 1`, and `dualMarginObj X Y Ω = ‖F₁ᵀ X + F₂ᵀ Y‖_F^2`.
- `abs_recordMargin_sub_le`: Lipschitz bound `\eqref{eq:margin-lipschitz}`.
- `recordMargin_le_pencil`, `recordMargin_mul_le_pencil`: complex pencil bound
  `\eqref{eq:margin-pencil}` and its unnormalized corollary.
- `lemma_margin`: combined statement of Lemma 3.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`):
- Section 4-A (`\label{lem:margin}`, `\eqref{eq:margin-lipschitz}`, `\eqref{eq:margin-pencil}`).
- Appendix C (`\label{app:records}`, paragraph on SDP duality, factorization, and rank-one dual).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Dual Feasible Set, Objective, Weak Duality, and Compactness -/

section DualSetAndWeakDuality

/-- The dual feasible set `𝒮_n = {Ω ⪰ 0 : tr Ω₁₁ = 1, Ω₂₂ ⪯ Ω₁₁}` for the record margin SDP. -/
def dualMarginSet (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  {Ω | Ω.PosSemidef ∧ (Ω.toBlocks₁₁).trace = 1 ∧ (Ω.toBlocks₁₁ - Ω.toBlocks₂₂).PosSemidef}

lemma dualMarginSet_def (n : ℕ) :
    dualMarginSet n =
      {Ω | Ω.PosSemidef ∧ (Ω.toBlocks₁₁).trace = 1 ∧ (Ω.toBlocks₁₁ - Ω.toBlocks₂₂).PosSemidef} := by
  rfl

@[simp] lemma mem_dualMarginSet_iff {n : ℕ} {Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    Ω ∈ dualMarginSet n ↔
      Ω.PosSemidef ∧ (Ω.toBlocks₁₁).trace = 1 ∧ (Ω.toBlocks₁₁ - Ω.toBlocks₂₂).PosSemidef := by
  rfl

/-- The dual SDP objective `tr(Ω [X; Y] [X; Y]ᵀ)`. -/
def dualMarginObj {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ)
    (Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : ℝ :=
  (Ω * (Matrix.fromRows X Y * (Matrix.fromRows X Y)ᵀ)).trace

lemma dualMarginObj_def {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ)
    (Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    dualMarginObj X Y Ω = (Ω * (Matrix.fromRows X Y * (Matrix.fromRows X Y)ᵀ)).trace := by
  rfl

private lemma trace_fromBlocks {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (C : Matrix β α ℝ) (D : Matrix β β ℝ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

private lemma fromBlocks_sub {α β γ δ : Type*}
    (A A' : Matrix α γ ℝ) (B B' : Matrix α δ ℝ)
    (C C' : Matrix β γ ℝ) (D D' : Matrix β δ ℝ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' =
      fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous fun x ↦ ∑ i ∈ s, f i x :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

private lemma posSemidef_fromRows_mul_transpose {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ) :
    (fromRows X Y * (fromRows X Y)ᵀ).PosSemidef := by
  have h : fromRows X Y * (fromRows X Y)ᵀ = (fromRows X Y)ᴴᴴ * (fromRows X Y)ᴴ := by
    rw [conjTranspose_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact h ▸ Matrix.posSemidef_conjTranspose_mul_self (fromRows X Y)ᴴ

lemma dualMarginObj_nonneg {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ)
    {Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hΩ : Ω.PosSemidef) :
    0 ≤ dualMarginObj X Y Ω :=
  hΩ.trace_mul_nonneg (posSemidef_fromRows_mul_transpose X Y)

private lemma fromBlocks_posSemidef_iff {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} :
    (fromBlocks A 0 0 B).PosSemidef ↔ A.PosSemidef ∧ B.PosSemidef := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  constructor
  · intro h
    refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_,
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_⟩
    · ext i j
      simpa [fromBlocks] using congrFun (congrFun h.isHermitian.eq (Sum.inl i)) (Sum.inl j)
    · have hv := h.dotProduct_mulVec_nonneg (Sum.elim v 0)
      simpa [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using hv
    · ext i j
      simpa [fromBlocks] using congrFun (congrFun h.isHermitian.eq (Sum.inr i)) (Sum.inr j)
    · have hw := h.dotProduct_mulVec_nonneg (Sum.elim 0 w)
      simpa [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using hw
  · rintro ⟨hA, hB⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, fromBlocks_transpose, transpose_zero,
        transpose_zero, Matrix.isHermitian_iff_isSymm.mp hA.isHermitian,
        Matrix.isHermitian_iff_isSymm.mp hB.isHermitian]
    · have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (i | j) <;> rfl
      rw [hv, fromBlocks_mulVec]
      have h1 := hA.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
      have h2 := hB.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
      simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add] at h1 h2 ⊢
      linarith

private lemma fromBlocks_posDef_iff {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} :
    (fromBlocks A 0 0 B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  constructor
  · intro h
    refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_,
      Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_⟩
    · ext i j
      simpa [fromBlocks] using congrFun (congrFun h.isHermitian.eq (Sum.inl i)) (Sum.inl j)
    · have hpos := h.dotProduct_mulVec_pos (x := Sum.elim v 0) fun h0 ↦
        hv (funext fun i ↦ congrFun h0 (Sum.inl i))
      simpa [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using hpos
    · ext i j
      simpa [fromBlocks] using congrFun (congrFun h.isHermitian.eq (Sum.inr i)) (Sum.inr j)
    · have hpos := h.dotProduct_mulVec_pos (x := Sum.elim 0 w) fun h0 ↦
        hw (funext fun j ↦ congrFun h0 (Sum.inr j))
      simpa [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using hpos
  · rintro ⟨hA, hB⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, fromBlocks_transpose, transpose_zero,
        transpose_zero, Matrix.isHermitian_iff_isSymm.mp hA.isHermitian,
        Matrix.isHermitian_iff_isSymm.mp hB.isHermitian]
    · have hveq : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (i | j) <;> rfl
      rw [hveq, fromBlocks_mulVec]
      simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
      have h1_nonneg : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) := by
        simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
      have h2_nonneg : 0 ≤ (v ∘ Sum.inr) ⬝ᵥ B *ᵥ (v ∘ Sum.inr) := by
        simpa [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
      simp only [dotProduct] at h1_nonneg h2_nonneg
      by_cases h1 : v ∘ Sum.inl = 0
      · have h2 : v ∘ Sum.inr ≠ 0 := by
          intro h2; apply hv; ext (i | j)
          · exact congrFun h1 i
          · exact congrFun h2 j
        have hpos : 0 < (v ∘ Sum.inr) ⬝ᵥ B *ᵥ (v ∘ Sum.inr) := by
          simpa [star_trivial] using hB.dotProduct_mulVec_pos h2
        simp only [dotProduct] at hpos
        linarith
      · have hpos : 0 < (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) := by
          simpa [star_trivial] using hA.dotProduct_mulVec_pos h1
        simp only [dotProduct] at hpos
        linarith

private lemma posSemidef_toBlocks₁₁ {α β : Type*} [Finite α] [Finite β]
    {M : Matrix (α ⊕ β) (α ⊕ β) ℝ} (hM : M.PosSemidef) : M.toBlocks₁₁.PosSemidef := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j
    simpa [toBlocks₁₁] using congrFun (congrFun hM.isHermitian.eq (Sum.inl i)) (Sum.inl j)
  · have hv := hM.dotProduct_mulVec_nonneg (Sum.elim v 0)
    have hdot : (Sum.elim v 0) ⬝ᵥ M *ᵥ (Sum.elim v 0) = v ⬝ᵥ M.toBlocks₁₁ *ᵥ v := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, toBlocks₁₁]
    simpa [star_trivial, hdot] using hv

private lemma posSemidef_toBlocks₂₂ {α β : Type*} [Finite α] [Finite β]
    {M : Matrix (α ⊕ β) (α ⊕ β) ℝ} (hM : M.PosSemidef) : M.toBlocks₂₂.PosSemidef := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
  · ext i j
    simpa [toBlocks₂₂] using congrFun (congrFun hM.isHermitian.eq (Sum.inr i)) (Sum.inr j)
  · have hw := hM.dotProduct_mulVec_nonneg (Sum.elim 0 w)
    have hdot : (Sum.elim 0 w) ⬝ᵥ M *ᵥ (Sum.elim 0 w) = w ⬝ᵥ M.toBlocks₂₂ *ᵥ w := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, toBlocks₂₂]
    simpa [star_trivial, hdot] using hw

private lemma recordMarginBlock_eq_sub {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    recordMarginBlock X Y H t =
      fromRows X Y * (fromRows X Y)ᵀ - fromBlocks (t • 1 + H) 0 0 (-H) := by
  rw [recordMarginBlock_def, transpose_fromRows, fromRows_mul_fromCols, fromBlocks_sub]
  simp only [sub_zero, sub_neg_eq_add]
  rw [fromBlocks_inj]
  exact ⟨by abel, rfl, rfl, rfl⟩

/-- Weak SDP duality: every dual feasible matrix `Ω ∈ dualMarginSet n` yields an upper bound
`r_{\mathrm{rec}}(X, Y)^2 ≤ tr(Ω [X; Y] [X; Y]ᵀ)`. -/
theorem recordMarginSq_le_dualMarginObj {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ)
    {Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hΩ : Ω ∈ dualMarginSet n) :
    recordMarginSq X Y ≤ dualMarginObj X Y Ω := by
  rcases mem_dualMarginSet_iff.mp hΩ with ⟨hΩ_psd, htr, hdiff_psd⟩
  rw [recordMarginSq_def]
  refine csSup_le ⟨0, 0, isRecordMarginFeasible_zero X Y⟩ ?_
  rintro t ⟨H, hfeas⟩
  rcases isRecordMarginFeasible_iff.mp hfeas with ⟨hH_psd, hblk_psd⟩
  have htr_blk : 0 ≤ (Ω * recordMarginBlock X Y H t).trace := hΩ_psd.trace_mul_nonneg hblk_psd
  have htr_diff : 0 ≤ ((Ω.toBlocks₁₁ - Ω.toBlocks₂₂) * H).trace :=
    hdiff_psd.trace_mul_nonneg hH_psd
  have hmul_sub :
      (Ω * recordMarginBlock X Y H t).trace =
        dualMarginObj X Y Ω - (Ω * fromBlocks (t • 1 + H) 0 0 (-H)).trace := by
    rw [recordMarginBlock_eq_sub, Matrix.mul_sub, Matrix.trace_sub, dualMarginObj_def]
  have htr_diag :
      (Ω * fromBlocks (t • 1 + H) 0 0 (-H)).trace =
        t + ((Ω.toBlocks₁₁ - Ω.toBlocks₂₂) * H).trace := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Ω]
    rw [fromBlocks_multiply, trace_fromBlocks]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_neg, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_neg,
      Matrix.sub_mul, Matrix.trace_sub, smul_eq_mul, htr, mul_one]
    ring
  linarith

/-- The dual feasible set `dualMarginSet n` is compact. -/
theorem isCompact_dualMarginSet (n : ℕ) : IsCompact (dualMarginSet n) := by
  have hcont₁₁ : Continuous fun Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ Ω.toBlocks₁₁ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (Sum.inl j)).comp (continuous_apply (Sum.inl i))
  have hcont₂₂ : Continuous fun Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ Ω.toBlocks₂₂ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (Sum.inr j)).comp (continuous_apply (Sum.inr i))
  have hcont_tr :
      Continuous fun Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ (Ω.toBlocks₁₁).trace := by
    simpa [Matrix.trace, Matrix.diag] using
      continuous_sum_finset Finset.univ
        (fun i : Fin n ↦ fun Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ Ω.toBlocks₁₁ i i)
        fun i _ ↦ (continuous_apply i).comp ((continuous_apply i).comp hcont₁₁)
  have hclosed : IsClosed (dualMarginSet n) := by
    rw [show dualMarginSet n =
        {Ω | Ω.PosSemidef} ∩
          ((fun Ω ↦ (Ω.toBlocks₁₁).trace) ⁻¹' {1}) ∩
          ((fun Ω ↦ Ω.toBlocks₁₁ - Ω.toBlocks₂₂) ⁻¹' {M | M.PosSemidef}) by
      ext Ω; simp [dualMarginSet_def, and_assoc]]
    exact (isClosed_setOfPred_posSemidef.inter (isClosed_singleton.preimage hcont_tr)).inter
      (isClosed_setOfPred_posSemidef.preimage (hcont₁₁.sub hcont₂₂))
  have hsub : dualMarginSet n ⊆
      Metric.closedBall (0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (Fintype.card (Fin n ⊕ Fin n) : ℝ) := by
    intro Ω hΩ
    rcases mem_dualMarginSet_iff.mp hΩ with ⟨hΩ_psd, htr, hdiff_psd⟩
    have hdiag_le : ∀ a : Fin n ⊕ Fin n, Ω a a ≤ 1 := by
      have hinl_le : ∀ i : Fin n, Ω (Sum.inl i) (Sum.inl i) ≤ 1 := by
        intro i
        have hle := Finset.single_le_sum
          (f := fun k : Fin n ↦ Ω (Sum.inl k) (Sum.inl k))
          (fun k _ ↦ hΩ_psd.diag_nonneg (i := Sum.inl k)) (Finset.mem_univ i)
        simpa [Matrix.trace, Matrix.diag, toBlocks₁₁] using hle.trans_eq htr
      rintro (i | i)
      · exact hinl_le i
      · have hdi := hdiff_psd.diag_nonneg (i := i)
        simp only [Matrix.sub_apply, toBlocks₁₁, toBlocks₂₂, of_apply] at hdi
        linarith [hinl_le i]
    have hentry : ∀ a b : Fin n ⊕ Fin n, ‖Ω a b‖ ≤ 1 := by
      intro a b
      have hsym : Ω b a = Ω a b := by simpa [star_trivial] using hΩ_psd.isHermitian.apply a b
      have hsing (p q : Fin n ⊕ Fin n) :
          (Pi.single p (1 : ℝ)) ⬝ᵥ Ω *ᵥ (Pi.single q (1 : ℝ)) = Ω p q := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have hquad (s : ℝ) : 0 ≤ Ω a a + 2 * s * Ω a b + s ^ 2 * Ω b b := by
        have hv := hΩ_psd.dotProduct_mulVec_nonneg
          (Pi.single a (1 : ℝ) + s • Pi.single b (1 : ℝ))
        simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
          add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsing, hsym] at hv
        linarith
      have h1 := hquad 1
      have h2 := hquad (-1)
      norm_num at h1 h2
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hdiag_le a, hdiag_le b], by linarith [hdiag_le a, hdiag_le b]⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa only [mul_one] using
      Matrix.l2_opNorm_le_card_mul_of_entry_le (A := Ω) zero_le_one hentry
  exact (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub

end DualSetAndWeakDuality

/-! ### 2. Strong Conic SDP Duality and Attainment -/

section StrongDuality

private abbrev ConicE (n : ℕ) := Matrix.SymmFrobenius ((Fin n ⊕ Fin n) ⊕ Fin n)
private abbrev ConicF (n : ℕ) := WithLp 2 (ℝ × Matrix.SymmFrobenius (Fin n))

private lemma isSymm_toBlocks₁₁ {α β : Type*} {M : Matrix (α ⊕ β) (α ⊕ β) ℝ} (hM : M.IsSymm) :
    M.toBlocks₁₁.IsSymm := by
  ext i j
  simpa [toBlocks₁₁] using congrFun (congrFun hM.eq (Sum.inl i)) (Sum.inl j)

private lemma isSymm_toBlocks₂₂ {α β : Type*} {M : Matrix (α ⊕ β) (α ⊕ β) ℝ} (hM : M.IsSymm) :
    M.toBlocks₂₂.IsSymm := by
  ext i j
  simpa [toBlocks₂₂] using congrFun (congrFun hM.eq (Sum.inr i)) (Sum.inr j)

private lemma isSymm_fromBlocks_diag {α β : Type*} {A : Matrix α α ℝ} {B : Matrix β β ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : (fromBlocks A 0 0 B).IsSymm := by
  simp [Matrix.IsSymm, fromBlocks_transpose, hA.eq, hB.eq]

private def conicLinearMap (n : ℕ) : ConicE n →ₗ[ℝ] ConicF n where
  toFun Z :=
    WithLp.toLp 2
      ((Z.toMatrix.toBlocks₁₁.toBlocks₁₁).trace,
        Matrix.SymmFrobenius.ofIsSymm
          (Z.toMatrix.toBlocks₁₁.toBlocks₁₁ - Z.toMatrix.toBlocks₁₁.toBlocks₂₂ -
            Z.toMatrix.toBlocks₂₂)
          (((isSymm_toBlocks₁₁ (isSymm_toBlocks₁₁ Z.isSymm_toMatrix)).sub
            (isSymm_toBlocks₂₂ (isSymm_toBlocks₁₁ Z.isSymm_toMatrix))).sub
            (isSymm_toBlocks₂₂ Z.isSymm_toMatrix)))
  map_add' Z₁ Z₂ := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp [Matrix.toBlocks₁₁, Matrix.trace, Matrix.diag, Finset.sum_add_distrib]
    · apply Matrix.SymmFrobenius.toMatrix_injective
      ext i j
      simp [Matrix.SymmFrobenius.toMatrix_ofIsSymm, toBlocks₁₁, toBlocks₂₂]
      ring
  map_smul' r Z := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp [Matrix.toBlocks₁₁, Matrix.trace, Matrix.diag, Finset.mul_sum]
    · apply Matrix.SymmFrobenius.toMatrix_injective
      ext i j
      simp [Matrix.SymmFrobenius.toMatrix_ofIsSymm, toBlocks₁₁, toBlocks₂₂]
      ring

private def conicCLM (n : ℕ) : ConicE n →L[ℝ] ConicF n :=
  (conicLinearMap n).toContinuousLinearMap

private lemma toMatrix_adjoint_conicCLM {n : ℕ} (t : ℝ) (H : Matrix.SymmFrobenius (Fin n)) :
    ((conicCLM n).adjoint (WithLp.toLp 2 (t, H))).toMatrix =
      fromBlocks (fromBlocks (t • 1 + H.toMatrix) 0 0 (-H.toMatrix)) 0 0 (-H.toMatrix) := by
  let Wmat : Matrix ((Fin n ⊕ Fin n) ⊕ Fin n) ((Fin n ⊕ Fin n) ⊕ Fin n) ℝ :=
    fromBlocks (fromBlocks (t • 1 + H.toMatrix) 0 0 (-H.toMatrix)) 0 0 (-H.toMatrix)
  have hWsym : Wmat.IsSymm :=
    isSymm_fromBlocks_diag
      (isSymm_fromBlocks_diag ((Matrix.isSymm_one.smul t).add H.isSymm_toMatrix)
        H.isSymm_toMatrix.neg)
      H.isSymm_toMatrix.neg
  let W : ConicE n := Matrix.SymmFrobenius.ofIsSymm Wmat hWsym
  suffices h : (conicCLM n).adjoint (WithLp.toLp 2 (t, H)) = W by
    rw [h, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  refine ext_inner_left ℝ fun Z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, Matrix.SymmFrobenius.inner_eq_trace_mul,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  change inner ℝ (conicLinearMap n Z) (WithLp.toLp 2 (t, H)) = (Z.toMatrix * Wmat).trace
  rw [WithLp.prod_inner_apply]
  simp only [conicLinearMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    RCLike.inner_apply, conj_trivial, Matrix.SymmFrobenius.inner_eq_trace_mul,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  conv_rhs => rw [← Matrix.fromBlocks_toBlocks Z.toMatrix]
  rw [show Wmat = fromBlocks (fromBlocks (t • 1 + H.toMatrix) 0 0 (-H.toMatrix)) 0 0 (-H.toMatrix)
    from rfl, fromBlocks_multiply, trace_fromBlocks]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  conv_rhs =>
    arg 1; arg 1; arg 1
    rw [← Matrix.fromBlocks_toBlocks Z.toMatrix.toBlocks₁₁]
  rw [fromBlocks_multiply, trace_fromBlocks]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_neg, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_neg, Matrix.trace_sub, smul_eq_mul]
  ring

private lemma hasPrimalSlater_conicCLM (n : ℕ) [NeZero n] :
    (ProperCone.psdCone ((Fin n ⊕ Fin n) ⊕ Fin n)).HasPrimalSlater (conicCLM n)
      (WithLp.toLp 2 (1, (0 : Matrix.SymmFrobenius (Fin n)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let α : ℝ := 1 / (n : ℝ)
  let β : ℝ := 1 / (2 * (n : ℝ))
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  let Ω₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks (α • 1) 0 0 (β • 1)
  let S₀ : Matrix (Fin n) (Fin n) ℝ := β • 1
  have hΩ₀_pd : Ω₀.PosDef :=
    fromBlocks_posDef_iff.mpr ⟨Matrix.PosDef.one.smul hα, Matrix.PosDef.one.smul hβ⟩
  have hS₀_pd : S₀.PosDef := Matrix.PosDef.one.smul hβ
  have hZ₀_pd : (fromBlocks Ω₀ 0 0 S₀).PosDef := fromBlocks_posDef_iff.mpr ⟨hΩ₀_pd, hS₀_pd⟩
  let Z₀ : ConicE n := Matrix.SymmFrobenius.ofIsSymm (fromBlocks Ω₀ 0 0 S₀)
    (Matrix.isHermitian_iff_isSymm.mp hZ₀_pd.isHermitian)
  rw [ProperCone.hasPrimalSlater_iff]
  refine ⟨Z₀, ?_, ?_⟩
  · rw [ProperCone.mem_interior_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    exact hZ₀_pd
  · apply WithLp.ofLp_injective
    apply Prod.ext
    · change (Z₀.toMatrix.toBlocks₁₁.toBlocks₁₁).trace = 1
      simp only [Z₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm, toBlocks_fromBlocks₁₁, Ω₀,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, α]
      field_simp [hn_ne]
    · apply Matrix.SymmFrobenius.toMatrix_injective
      change Z₀.toMatrix.toBlocks₁₁.toBlocks₁₁ - Z₀.toMatrix.toBlocks₁₁.toBlocks₂₂ -
        Z₀.toMatrix.toBlocks₂₂ = 0
      simp only [Z₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm, toBlocks_fromBlocks₁₁,
        toBlocks_fromBlocks₂₂, Ω₀, S₀]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, α, β]
      ring

private lemma nonempty_dualMarginSet (n : ℕ) [NeZero n] : (dualMarginSet n).Nonempty := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let Ω₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    fromBlocks ((1 / (n : ℝ)) • 1) 0 0 ((1 / (2 * (n : ℝ))) • 1)
  refine ⟨Ω₀, ?_⟩
  rw [mem_dualMarginSet_iff]
  refine ⟨fromBlocks_posSemidef_iff.mpr
      ⟨Matrix.PosSemidef.one.smul (by positivity), Matrix.PosSemidef.one.smul (by positivity)⟩,
    ?_, ?_⟩
  · simp only [Ω₀, toBlocks_fromBlocks₁₁, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    field_simp [hn_pos.ne']
  · simp only [Ω₀, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂]
    rw [← sub_smul]
    exact Matrix.PosSemidef.one.smul (by
      have : 1 / (n : ℝ) - 1 / (2 * (n : ℝ)) = 1 / (2 * (n : ℝ)) := by
        field_simp [hn_pos.ne']; ring
      rw [this]; positivity)

/-- Strong SDP duality: for `n ≥ 1`, `r_{\mathrm{rec}}(X, Y)^2` equals the infimum of
`dualMarginObj X Y` over `dualMarginSet n`. -/
theorem recordMarginSq_eq_sInf_dualMarginObj {n T : ℕ} [NeZero n]
    (X Y : Matrix (Fin n) (Fin T) ℝ) :
    recordMarginSq X Y = sInf (dualMarginObj X Y '' dualMarginSet n) := by
  let K := ProperCone.psdCone ((Fin n ⊕ Fin n) ⊕ Fin n)
  let A := conicCLM n
  let b : ConicF n := WithLp.toLp 2 (1, (0 : Matrix.SymmFrobenius (Fin n)))
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromRows X Y * (fromRows X Y)ᵀ
  have hM_sym : M.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (posSemidef_fromRows_mul_transpose X Y).isHermitian
  let c : ConicE n := Matrix.SymmFrobenius.ofIsSymm (fromBlocks M 0 0 0)
    (isSymm_fromBlocks_diag hM_sym Matrix.isSymm_zero)
  have hstrong : K.dualOptVal A b c = K.primalOptVal A b c :=
    (hasPrimalSlater_conicCLM n).dualOptVal_eq_primalOptVal
  have hdual_val : K.dualOptVal A b c = (recordMarginSq X Y : EReal) := by
    apply le_antisymm
    · rw [ProperCone.dualOptVal_le_iff]
      intro y hy
      rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone,
        ProperCone.mem_psdCone_iff] at hy
      let t : ℝ := y.ofLp.1
      let H : Matrix.SymmFrobenius (Fin n) := y.ofLp.2
      have hy_eq : y = WithLp.toLp 2 (t, H) := rfl
      have hmat : (c - A.adjoint y).toMatrix =
          fromBlocks (recordMarginBlock X Y H.toMatrix t) 0 0 H.toMatrix := by
        rw [map_sub, hy_eq, toMatrix_adjoint_conicCLM, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
          fromBlocks_sub, recordMarginBlock_eq_sub]
        simp only [sub_zero, sub_neg_eq_add, zero_add, M]
      rw [hmat, fromBlocks_posSemidef_iff] at hy
      have hfeas : IsRecordMarginFeasible X Y H.toMatrix t :=
        isRecordMarginFeasible_iff.mpr ⟨hy.2, hy.1⟩
      have hinner : inner ℝ b y = t := by
        rw [hy_eq, WithLp.prod_inner_apply]
        simp [b, RCLike.inner_apply]
      rw [hinner, EReal.coe_le_coe_iff, recordMarginSq_def]
      exact le_csSup (recordMarginSq_bddAbove X Y) ⟨H.toMatrix, hfeas⟩
    · rw [recordMarginSq_def]
      have hle : ∀ t ∈ {t : ℝ | ∃ H, IsRecordMarginFeasible X Y H t},
          (t : EReal) ≤ K.dualOptVal A b c := by
        rintro t ⟨Hmat, hfeas⟩
        rcases isRecordMarginFeasible_iff.mp hfeas with ⟨hH_psd, hblk_psd⟩
        let H : Matrix.SymmFrobenius (Fin n) := Matrix.SymmFrobenius.ofIsSymm Hmat
          (Matrix.isHermitian_iff_isSymm.mp hH_psd.isHermitian)
        let y : ConicF n := WithLp.toLp 2 (t, H)
        have hy_feas : y ∈ K.dualFeasible A c := by
          rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone,
            ProperCone.mem_psdCone_iff, map_sub, toMatrix_adjoint_conicCLM,
            Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
            fromBlocks_sub]
          simp only [sub_zero, sub_neg_eq_add, zero_add, M]
          rw [← recordMarginBlock_eq_sub, fromBlocks_posSemidef_iff]
          exact ⟨hblk_psd, hH_psd⟩
        have hinner : inner ℝ b y = t := by
          rw [WithLp.prod_inner_apply]
          simp [b, y, RCLike.inner_apply]
        simpa [hinner] using ProperCone.le_dualOptVal_of_mem (b := b) hy_feas
      have hlt_top : K.dualOptVal A b c < ⊤ :=
        ProperCone.dualOptVal_lt_top_of_primalFeasible_nonempty
          (hasPrimalSlater_conicCLM n).primalFeasible_nonempty
      have hbot_lt : ⊥ < K.dualOptVal A b c := by
        have h0 : ((0 : ℝ) : EReal) ≤ K.dualOptVal A b c :=
          hle 0 ⟨0, isRecordMarginFeasible_zero X Y⟩
        exact lt_of_lt_of_le (EReal.bot_lt_coe 0) h0
      have hcoe : ((K.dualOptVal A b c).toReal : EReal) = K.dualOptVal A b c :=
        EReal.coe_toReal hlt_top.ne hbot_lt.ne'
      rw [← hcoe, EReal.coe_le_coe_iff]
      refine csSup_le ⟨0, 0, isRecordMarginFeasible_zero X Y⟩ fun t ht ↦ ?_
      have h1 := hle t ht
      rw [← hcoe, EReal.coe_le_coe_iff] at h1
      exact h1
  have hprimal_val :
      K.primalOptVal A b c = ((sInf (dualMarginObj X Y '' dualMarginSet n) : ℝ) : EReal) := by
    have hbdd_below : BddBelow (dualMarginObj X Y '' dualMarginSet n) :=
      ⟨0, by rintro _ ⟨Ω, hΩ, rfl⟩; exact dualMarginObj_nonneg X Y (mem_dualMarginSet_iff.mp hΩ).1⟩
    apply le_antisymm
    · have hle : ∀ v ∈ dualMarginObj X Y '' dualMarginSet n, K.primalOptVal A b c ≤
      (v : EReal) := by
        rintro _ ⟨Ω, hΩ, rfl⟩
        rcases mem_dualMarginSet_iff.mp hΩ with ⟨hΩ_psd, htr, hdiff_psd⟩
        let Z : ConicE n := Matrix.SymmFrobenius.ofIsSymm
          (fromBlocks Ω 0 0 (Ω.toBlocks₁₁ - Ω.toBlocks₂₂))
          (isSymm_fromBlocks_diag
            (Matrix.isHermitian_iff_isSymm.mp hΩ_psd.isHermitian)
            (Matrix.isHermitian_iff_isSymm.mp hdiff_psd.isHermitian))
        have hZ_feas : Z ∈ K.primalFeasible A b := by
          rw [ProperCone.mem_primalFeasible_iff, ProperCone.mem_psdCone_iff]
          refine ⟨?_, ?_⟩
          · rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, fromBlocks_posSemidef_iff]
            exact ⟨hΩ_psd, hdiff_psd⟩
          · apply WithLp.ofLp_injective
            apply Prod.ext
            · simpa [A, conicCLM, conicLinearMap, Z, b, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
                using htr
            · apply Matrix.SymmFrobenius.toMatrix_injective
              simp [A, conicCLM, conicLinearMap, Z, b, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
        have hinner : inner ℝ c Z = dualMarginObj X Y Ω := by
          rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
            Matrix.SymmFrobenius.toMatrix_ofIsSymm, fromBlocks_multiply, trace_fromBlocks]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.trace_zero,
            Matrix.trace_mul_comm M, dualMarginObj_def, M]
        simpa [hinner] using ProperCone.primalOptVal_le_of_mem (c := c) hZ_feas
      have hbot_lt : ⊥ < K.primalOptVal A b c := by
        rw [← hstrong, hdual_val]; exact EReal.bot_lt_coe _
      have hlt_top : K.primalOptVal A b c < ⊤ :=
        ProperCone.primalOptVal_lt_top_of_nonempty
          (hasPrimalSlater_conicCLM n).primalFeasible_nonempty
      have hcoe : ((K.primalOptVal A b c).toReal : EReal) = K.primalOptVal A b c :=
        EReal.coe_toReal hlt_top.ne hbot_lt.ne'
      rw [← hcoe, EReal.coe_le_coe_iff]
      refine le_csInf ((nonempty_dualMarginSet n).image (dualMarginObj X Y)) fun v hv ↦ ?_
      have h1 := hle v hv
      rw [← hcoe, EReal.coe_le_coe_iff] at h1
      exact h1
    · rw [ProperCone.le_primalOptVal_iff]
      intro Z hZ
      rw [ProperCone.mem_primalFeasible_iff, ProperCone.mem_psdCone_iff] at hZ
      let Ω := Z.toMatrix.toBlocks₁₁
      let S := Z.toMatrix.toBlocks₂₂
      have htr : (Ω.toBlocks₁₁).trace = 1 := by
        simpa [A, conicCLM, conicLinearMap, b, Ω] using congrArg (fun p : ConicF n ↦ p.ofLp.1) hZ.2
      have hdiff_eq : Ω.toBlocks₁₁ - Ω.toBlocks₂₂ - S = 0 := by
        have h2 := congrArg (fun p : ConicF n ↦ p.ofLp.2.toMatrix) hZ.2
        simpa [A, conicCLM, conicLinearMap, b, Ω, S,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm] using h2
      have hΩ_mem : Ω ∈ dualMarginSet n := by
        rw [mem_dualMarginSet_iff]
        refine ⟨posSemidef_toBlocks₁₁ hZ.1, htr, ?_⟩
        have hS_eq : Ω.toBlocks₁₁ - Ω.toBlocks₂₂ = S := sub_eq_zero.mp hdiff_eq
        rw [hS_eq]
        exact posSemidef_toBlocks₂₂ hZ.1
      have hinner : inner ℝ c Z = dualMarginObj X Y Ω := by
        rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
        conv_lhs => arg 1; arg 2; rw [← Matrix.fromBlocks_toBlocks Z.toMatrix]
        rw [fromBlocks_multiply, trace_fromBlocks]
        simp only [Matrix.zero_mul, add_zero, Matrix.trace_zero, Matrix.trace_mul_comm M,
          dualMarginObj_def, Ω, M]
      rw [hinner, EReal.coe_le_coe_iff]
      exact csInf_le hbdd_below ⟨Ω, hΩ_mem, rfl⟩
  exact EReal.coe_injective (by rw [← hdual_val, hstrong, hprimal_val])

/-- Attainment of the dual record-margin SDP minimum for `n ≥ 1`. -/
theorem exists_dualMarginSet_eq_recordMarginSq {n T : ℕ} [NeZero n]
    (X Y : Matrix (Fin n) (Fin T) ℝ) :
    ∃ Ω ∈ dualMarginSet n, dualMarginObj X Y Ω = recordMarginSq X Y := by
  have hcont : Continuous (dualMarginObj X Y) := by
    have hmul : Continuous fun Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦
        Ω * (fromRows X Y * (fromRows X Y)ᵀ) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        continuous_sum_finset Finset.univ
          (fun k ↦ fun Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦
            Ω i k * (fromRows X Y * (fromRows X Y)ᵀ) k j)
          fun k _ ↦ continuous_mul.comp
            (((continuous_apply k).comp (continuous_apply i)).prodMk continuous_const)
    have heq : dualMarginObj X Y = fun Ω ↦
        ∑ i : Fin n ⊕ Fin n, (Ω * (fromRows X Y * (fromRows X Y)ᵀ)) i i := by
      funext Ω; rw [dualMarginObj_def, Matrix.trace]; rfl
    rw [heq]
    exact continuous_sum_finset Finset.univ
      (fun i : Fin n ⊕ Fin n ↦ fun Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦
        (Ω * (fromRows X Y * (fromRows X Y)ᵀ)) i i)
      fun i _ ↦ (continuous_apply i).comp ((continuous_apply i).comp hmul)
  have hcomp : IsCompact (dualMarginObj X Y '' dualMarginSet n) :=
    (isCompact_dualMarginSet n).image hcont
  have hne : (dualMarginObj X Y '' dualMarginSet n).Nonempty :=
    (nonempty_dualMarginSet n).image (dualMarginObj X Y)
  rcases hcomp.sInf_mem hne with ⟨Ω, hΩ, hval⟩
  exact ⟨Ω, hΩ, hval.trans (recordMarginSq_eq_sInf_dualMarginObj X Y).symm⟩

end StrongDuality

/-! ### 3. Dual Factorization and Lipschitz Continuity -/

section FactorizationAndLipschitz

open scoped MatrixOrder

private lemma frobeniusNorm_sq_eq_trace_mul_transpose {a b : Type*} [Fintype a] [Fintype b]
    (M : Matrix a b ℝ) : frobeniusNorm M ^ 2 = (M * Mᵀ).trace := by
  rw [frobeniusNorm_sq, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma frobeniusNorm_transpose {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℝ) :
    frobeniusNorm Mᵀ = frobeniusNorm M := by
  rw [frobeniusNorm_def, frobeniusNorm_def, Finset.sum_comm]
  rfl

private lemma frobeniusNorm_add_le {a b : Type*} [Fintype a] [Fintype b] (M N : Matrix a b ℝ) :
    frobeniusNorm (M + N) ≤ frobeniusNorm M + frobeniusNorm N := by
  let toE (A : Matrix a b ℝ) : EuclideanSpace ℝ (a × b) := WithLp.toLp 2 fun p ↦ A p.1 p.2
  have hnorm (A : Matrix a b ℝ) : frobeniusNorm A = ‖toE A‖ := by
    apply (sq_eq_sq₀ (frobeniusNorm_nonneg A) (norm_nonneg _)).mp
    rw [frobeniusNorm_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [toE, Real.norm_eq_abs, sq_abs]
  rw [hnorm, hnorm, hnorm]
  exact norm_add_le (toE M) (toE N)

private lemma frobeniusNorm_mul_le_frobeniusNorm_mul_l2OpNorm {p q r : Type*}
    [Fintype p] [Fintype q] [Fintype r] [DecidableEq r]
    (A : Matrix p q ℝ) (B : Matrix q r ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * ‖B‖ := by
  classical
  have hsq : frobeniusNorm (A * B) ^ 2 ≤ (frobeniusNorm A * ‖B‖) ^ 2 := by
    rw [frobeniusNorm_sq, mul_pow, frobeniusNorm_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow : ∑ j : r, (A * B) i j ^ 2 = l2VecNorm (Bᵀ *ᵥ fun k ↦ A i k) ^ 2 := by
      rw [l2VecNorm_sq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hrow]
    have hstep := pow_le_pow_left₀ (l2VecNorm_nonneg _)
      (l2VecNorm_mulVec_le Bᵀ (fun k ↦ A i k)) 2
    rw [mul_pow, Matrix.l2_opNorm_transpose, l2VecNorm_sq (fun k ↦ A i k)] at hstep
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg B)) hsq

/-- Any `Ω ∈ dualMarginSet n` factors as `Ω = [F₁; F₂][F₁; F₂]ᵀ` with `‖F₁‖_F = 1`, `‖F₂‖_F ≤ 1`,
and `dualMarginObj X Y Ω = ‖F₁ᵀ X + F₂ᵀ Y‖_F^2` for all data blocks `X, Y`. -/
theorem exists_factorization_of_mem_dualMarginSet {n : ℕ}
    {Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hΩ : Ω ∈ dualMarginSet n) :
    ∃ F₁ F₂ : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ,
      frobeniusNorm F₁ = 1 ∧ frobeniusNorm F₂ ≤ 1 ∧
        ∀ {T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ),
          dualMarginObj X Y Ω = frobeniusNorm (F₁ᵀ * X + F₂ᵀ * Y) ^ 2 := by
  rcases mem_dualMarginSet_iff.mp hΩ with ⟨hΩ_psd, htr, hdiff_psd⟩
  let F : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := CFC.sqrt Ω
  have hFF : F * Fᵀ = Ω := hΩ_psd.sqrt_mul_transpose_sqrt
  let F₁ : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := fun i j ↦ F (Sum.inl i) j
  let F₂ : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := fun i j ↦ F (Sum.inr i) j
  have hF_rows : fromRows F₁ F₂ = F := by ext (i | i) j <;> rfl
  have hΩ_blocks : fromBlocks (F₁ * F₁ᵀ) (F₁ * F₂ᵀ) (F₂ * F₁ᵀ) (F₂ * F₂ᵀ) = Ω := by
    rw [← fromRows_mul_fromCols, ← transpose_fromRows, hF_rows, hFF]
  have hF₁_sq : frobeniusNorm F₁ ^ 2 = 1 := by
    rw [frobeniusNorm_sq_eq_trace_mul_transpose]
    have h11 : F₁ * F₁ᵀ = Ω.toBlocks₁₁ := by
      simpa using congrArg Matrix.toBlocks₁₁ hΩ_blocks
    rw [h11, htr]
  have hF₁ : frobeniusNorm F₁ = 1 := by
    nlinarith [frobeniusNorm_nonneg F₁, hF₁_sq]
  have hF₂_sq : frobeniusNorm F₂ ^ 2 ≤ 1 := by
    rw [frobeniusNorm_sq_eq_trace_mul_transpose]
    have h22 : F₂ * F₂ᵀ = Ω.toBlocks₂₂ := by
      simpa using congrArg Matrix.toBlocks₂₂ hΩ_blocks
    have htr_diff : 0 ≤ (Ω.toBlocks₁₁ - Ω.toBlocks₂₂).trace := hdiff_psd.trace_nonneg
    rw [Matrix.trace_sub, htr] at htr_diff
    rw [h22]; linarith
  have hF₂ : frobeniusNorm F₂ ≤ 1 := by
    nlinarith [frobeniusNorm_nonneg F₂, hF₂_sq]
  refine ⟨F₁, F₂, hF₁, hF₂, fun {T} X Y ↦ ?_⟩
  have hcomb : F₁ᵀ * X + F₂ᵀ * Y = Fᵀ * fromRows X Y := by
    rw [← hF_rows, transpose_fromRows, fromCols_mul_fromRows]
  rw [hcomb, frobeniusNorm_sq_eq_trace_mul_transpose]
  calc dualMarginObj X Y Ω
      = ((fromRows X Y * (fromRows X Y)ᵀ) * Ω).trace := by
        rw [dualMarginObj_def, Matrix.trace_mul_comm]
    _ = ((fromRows X Y * (fromRows X Y)ᵀ) * (F * Fᵀ)).trace := by rw [hFF]
    _ = ((fromRows X Y * (fromRows X Y)ᵀ * F) * Fᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = (Fᵀ * (fromRows X Y * (fromRows X Y)ᵀ * F)).trace := Matrix.trace_mul_comm _ _
    _ = (Fᵀ * fromRows X Y * (Fᵀ * fromRows X Y)ᵀ).trace := by
        rw [transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]

private lemma recordMargin_add_le {n T : ℕ} [NeZero n]
    (X Y EX EY : Matrix (Fin n) (Fin T) ℝ) :
    recordMargin (X + EX) (Y + EY) ≤ recordMargin X Y + ‖EX‖ + ‖EY‖ := by
  obtain ⟨Ω, hΩ, hopt⟩ := exists_dualMarginSet_eq_recordMarginSq X Y
  obtain ⟨F₁, F₂, hF₁, hF₂, hobj⟩ := exists_factorization_of_mem_dualMarginSet hΩ
  have hweak : recordMarginSq (X + EX) (Y + EY) ≤ dualMarginObj (X + EX) (Y + EY) Ω :=
    recordMarginSq_le_dualMarginObj (X + EX) (Y + EY) hΩ
  have hsqrt : recordMargin (X + EX) (Y + EY) ≤
      frobeniusNorm (F₁ᵀ * (X + EX) + F₂ᵀ * (Y + EY)) := by
    rw [hobj (X + EX) (Y + EY)] at hweak
    rw [recordMargin_def]
    exact (Real.sqrt_le_sqrt hweak).trans_eq (Real.sqrt_sq (frobeniusNorm_nonneg _))
  have hbase : frobeniusNorm (F₁ᵀ * X + F₂ᵀ * Y) = recordMargin X Y := by
    rw [recordMargin_def, ← hopt, hobj X Y, Real.sqrt_sq (frobeniusNorm_nonneg _)]
  have hsplit : F₁ᵀ * (X + EX) + F₂ᵀ * (Y + EY) =
      (F₁ᵀ * X + F₂ᵀ * Y) + F₁ᵀ * EX + F₂ᵀ * EY := by
    rw [Matrix.mul_add, Matrix.mul_add]; abel
  have h1 : frobeniusNorm (F₁ᵀ * EX) ≤ ‖EX‖ := by
    calc frobeniusNorm (F₁ᵀ * EX) ≤ frobeniusNorm F₁ᵀ * ‖EX‖ :=
          frobeniusNorm_mul_le_frobeniusNorm_mul_l2OpNorm F₁ᵀ EX
      _ = ‖EX‖ := by rw [frobeniusNorm_transpose, hF₁, one_mul]
  have h2 : frobeniusNorm (F₂ᵀ * EY) ≤ ‖EY‖ := by
    calc frobeniusNorm (F₂ᵀ * EY) ≤ frobeniusNorm F₂ᵀ * ‖EY‖ :=
          frobeniusNorm_mul_le_frobeniusNorm_mul_l2OpNorm F₂ᵀ EY
      _ = frobeniusNorm F₂ * ‖EY‖ := by rw [frobeniusNorm_transpose]
      _ ≤ 1 * ‖EY‖ := mul_le_mul_of_nonneg_right hF₂ (norm_nonneg EY)
      _ = ‖EY‖ := one_mul _
  calc recordMargin (X + EX) (Y + EY)
      ≤ frobeniusNorm ((F₁ᵀ * X + F₂ᵀ * Y) + F₁ᵀ * EX + F₂ᵀ * EY) := hsplit ▸ hsqrt
    _ ≤ frobeniusNorm ((F₁ᵀ * X + F₂ᵀ * Y) + F₁ᵀ * EX) + frobeniusNorm (F₂ᵀ * EY) :=
        frobeniusNorm_add_le _ _
    _ ≤ frobeniusNorm (F₁ᵀ * X + F₂ᵀ * Y) + frobeniusNorm (F₁ᵀ * EX) +
          frobeniusNorm (F₂ᵀ * EY) :=
        add_le_add (frobeniusNorm_add_le _ _) le_rfl
    _ ≤ recordMargin X Y + ‖EX‖ + ‖EY‖ := by rw [hbase]; linarith

/-- Lipschitz continuity of the record margin:
`|r_{\mathrm{rec}}(X + E_X, Y + E_Y) - r_{\mathrm{rec}}(X, Y)| ≤ ‖E_X‖ + ‖E_Y‖`. -/
theorem abs_recordMargin_sub_le {n T : ℕ} [NeZero n]
    (X Y EX EY : Matrix (Fin n) (Fin T) ℝ) :
    |recordMargin (X + EX) (Y + EY) - recordMargin X Y| ≤ ‖EX‖ + ‖EY‖ := by
  have h1 := recordMargin_add_le X Y EX EY
  have h2 := recordMargin_add_le (X + EX) (Y + EY) (-EX) (-EY)
  simp only [add_neg_cancel_right, norm_neg] at h2
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

end FactorizationAndLipschitz

/-! ### 4. Pencil Obstruction and Combined Margin Result -/

section PencilObstruction

private lemma dotProduct_rankOne_re_mulVec {α : Type*} [Fintype α] (u : α → ℂ) (v : α → ℝ) :
    v ⬝ᵥ ((Matrix.vecMulVec u (star u)).map Complex.re) *ᵥ v =
      ‖∑ a : α, (v a : ℂ) * u a‖ ^ 2 := by
  have hre : (∑ a : α, (v a : ℂ) * u a) * star (∑ b : α, (v b : ℂ) * u b) =
      ∑ a : α, ∑ b : α, (((v a * v b : ℝ) : ℂ) * (u a * star (u b))) := by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  have hnorm : ‖∑ a : α, (v a : ℂ) * u a‖ ^ 2 =
      ((∑ a : α, (v a : ℂ) * u a) * star (∑ b : α, (v b : ℂ) * u b)).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [hnorm, hre, Complex.re_sum]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Complex.re_ofReal_mul]; ring

private lemma rankOne_re_posSemidef {α : Type*} [Finite α] (u : α → ℂ) :
    ((Matrix.vecMulVec u (star u)).map Complex.re).PosSemidef := by
  have := Fintype.ofFinite α
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext a b
    simp only [conjTranspose_apply, star_trivial, Matrix.map_apply, Matrix.vecMulVec_apply,
      Pi.star_apply]
    rw [← Complex.conj_re (u a * star (u b)), map_mul, Complex.star_def, Complex.conj_conj,
      mul_comm]
  · simpa only [star_trivial, dotProduct_rankOne_re_mulVec] using sq_nonneg _

/-- Complex pencil obstruction: for every complex unit vector `q` and every `τ ∈ ℂ` with
`‖τ‖ ≤ 1`, `r_{\mathrm{rec}}(X, Y) ≤ ‖q^* (X - τ Y)‖`. -/
theorem recordMargin_le_pencil {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ)
    (q : Fin n → ℂ) (τ : ℂ) (hq : l2VecNormC q = 1) (hτ : ‖τ‖ ≤ 1) :
    recordMargin X Y ≤
      l2VecNormC (fun t : Fin T ↦ ∑ i : Fin n, star (q i) * ((X i t : ℂ) - τ * (Y i t : ℂ))) := by
  let u : Fin n ⊕ Fin n → ℂ := Sum.elim q ((-(star τ)) • q)
  let Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (Matrix.vecMulVec u (star u)).map Complex.re
  have hΩ_psd : Ω.PosSemidef := rankOne_re_posSemidef u
  have htr : (Ω.toBlocks₁₁).trace = 1 := by
    have hsq : l2VecNormC q ^ 2 = 1 := by rw [hq]; norm_num
    rw [l2VecNormC_sq] at hsq
    rw [← hsq, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Ω, toBlocks₁₁, Matrix.diag_apply, of_apply, Matrix.map_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, u, Sum.elim_inl, ← Complex.normSq_eq_norm_sq,
      Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hblocks₂₂ : Ω.toBlocks₂₂ = (‖τ‖ ^ 2) • Ω.toBlocks₁₁ := by
    ext i j
    simp only [Ω, toBlocks₁₁, toBlocks₂₂, of_apply, Matrix.map_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.smul_apply, smul_eq_mul, u, Sum.elim_inl, Sum.elim_inr,
      Pi.smul_apply]
    have hmul : (-(star τ) * q i) * star (-(star τ) * q j) =
        ((‖τ‖ ^ 2 : ℝ) : ℂ) * (q i * star (q j)) := by
      rw [star_mul, star_neg, star_star, neg_mul, mul_neg, neg_mul_neg]
      have hτsq : (star τ) * τ = ((‖τ‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc star τ * q i * (star (q j) * τ)
          = (star τ * τ) * (q i * star (q j)) := by ring
        _ = ((‖τ‖ ^ 2 : ℝ) : ℂ) * (q i * star (q j)) := by rw [hτsq]
    rw [hmul, Complex.re_ofReal_mul]
  have hdiff_psd : (Ω.toBlocks₁₁ - Ω.toBlocks₂₂).PosSemidef := by
    rw [hblocks₂₂, show Ω.toBlocks₁₁ - (‖τ‖ ^ 2) • Ω.toBlocks₁₁ =
        (1 - ‖τ‖ ^ 2) • Ω.toBlocks₁₁ by module]
    have h1 : 0 ≤ 1 - ‖τ‖ ^ 2 := by nlinarith [norm_nonneg τ]
    exact (posSemidef_toBlocks₁₁ hΩ_psd).smul h1
  have hΩ_mem : Ω ∈ dualMarginSet n := mem_dualMarginSet_iff.mpr ⟨hΩ_psd, htr, hdiff_psd⟩
  have hobj : dualMarginObj X Y Ω =
      l2VecNormC (fun t : Fin T ↦ ∑ i : Fin n, star (q i) * ((X i t : ℂ) -
        τ * (Y i t : ℂ))) ^ 2 := by
    rw [dualMarginObj_def, l2VecNormC_sq, Matrix.trace]
    let Z : Matrix (Fin n ⊕ Fin n) (Fin T) ℝ := fromRows X Y
    have hLHS : ∑ a : Fin n ⊕ Fin n, (Ω * (Z * Zᵀ)) a a =
        ∑ t : Fin T, (fun a ↦ Z a t) ⬝ᵥ Ω *ᵥ (fun a ↦ Z a t) := by
      calc ∑ a : Fin n ⊕ Fin n, (Ω * (Z * Zᵀ)) a a
          = ∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n, ∑ t : Fin T,
              Ω a b * (Z b t * Z a t) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ by simp [Matrix.transpose_apply]
        _ = ∑ t : Fin T, ∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n,
              Z a t * (Ω a b * Z b t) := by
            rw [Finset.sum_comm]
            trans ∑ b : Fin n ⊕ Fin n, ∑ t : Fin T, ∑ a : Fin n ⊕ Fin n,
                Ω a b * (Z b t * Z a t)
            · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        _ = ∑ t : Fin T, (fun a ↦ Z a t) ⬝ᵥ Ω *ᵥ (fun a ↦ Z a t) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    change ∑ a : Fin n ⊕ Fin n, (Ω * (Z * Zᵀ)) a a = _
    rw [hLHS]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [dotProduct_rankOne_re_mulVec u (fun a ↦ Z a t),
      ← norm_star (∑ a : Fin n ⊕ Fin n, (Z a t : ℂ) * u a)]
    congr 2
    rw [star_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Z, fromRows_apply_inl, fromRows_apply_inr, u, Sum.elim_inl, Sum.elim_inr,
      Pi.smul_apply, smul_eq_mul, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
    ring
  have hweak := recordMarginSq_le_dualMarginObj X Y hΩ_mem
  rw [hobj] at hweak
  rw [recordMargin_def]
  exact (Real.sqrt_le_sqrt hweak).trans_eq (Real.sqrt_sq (l2VecNormC_nonneg _))

/-- Unnormalized complex pencil obstruction: for every `q : Fin n → ℂ` and `τ ∈ ℂ` with `‖τ‖ ≤ 1`,
`r_{\mathrm{rec}}(X, Y) * ‖q‖ ≤ ‖q^* (X - τ Y)‖`. -/
theorem recordMargin_mul_le_pencil {n T : ℕ} (X Y : Matrix (Fin n) (Fin T) ℝ)
    (q : Fin n → ℂ) (τ : ℂ) (hτ : ‖τ‖ ≤ 1) :
    recordMargin X Y * l2VecNormC q ≤
      l2VecNormC (fun t : Fin T ↦ ∑ i : Fin n, star (q i) * ((X i t : ℂ) - τ * (Y i t : ℂ))) := by
  by_cases hq0 : l2VecNormC q = 0
  · rw [hq0, mul_zero]; exact l2VecNormC_nonneg _
  · have hq_pos : 0 < l2VecNormC q := lt_of_le_of_ne (l2VecNormC_nonneg q) (Ne.symm hq0)
    let c : ℝ := l2VecNormC q
    let q' : Fin n → ℂ := ((c⁻¹ : ℝ) : ℂ) • q
    have hq'_norm : l2VecNormC q' = 1 := by
      have hsq : l2VecNormC q' ^ 2 = 1 := by
        rw [l2VecNormC_sq]
        calc ∑ i : Fin n, ‖q' i‖ ^ 2
            = ∑ i : Fin n, (c⁻¹) ^ 2 * ‖q i‖ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [q', Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, mul_pow]
              rw [Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
          _ = (c⁻¹) ^ 2 * ∑ i : Fin n, ‖q i‖ ^ 2 := by rw [← Finset.mul_sum]
          _ = (c⁻¹) ^ 2 * c ^ 2 := by rw [← l2VecNormC_sq]
          _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq_pos.ne', one_pow]
      nlinarith [l2VecNormC_nonneg q', hsq]
    have hunit := recordMargin_le_pencil X Y q' τ hq'_norm hτ
    have hscale :
        l2VecNormC (fun t : Fin T ↦ ∑ i : Fin n, star (q' i) * ((X i t : ℂ) - τ * (Y i t : ℂ))) =
          c⁻¹ * l2VecNormC
            (fun t : Fin T ↦ ∑ i : Fin n, star (q i) * ((X i t : ℂ) - τ * (Y i t : ℂ))) := by
      have hvec :
          (fun t : Fin T ↦ ∑ i : Fin n, star (q' i) * ((X i t : ℂ) - τ * (Y i t : ℂ))) =
            ((c⁻¹ : ℝ) : ℂ) •
              (fun t : Fin T ↦ ∑ i : Fin n, star (q i) * ((X i t : ℂ) - τ * (Y i t : ℂ))) := by
        ext t
        simp only [q', Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hvec, l2VecNormC_def, l2VecNormC_def]
      change ‖((c⁻¹ : ℝ) : ℂ) •
          WithLp.toLp 2 (fun t : Fin T ↦
            ∑ i : Fin n, star (q i) * ((X i t : ℂ) - τ * (Y i t : ℂ)))‖ = _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
    rw [hscale] at hunit
    have hmul := mul_le_mul_of_nonneg_right hunit hq_pos.le
    calc recordMargin X Y * c
        ≤ c⁻¹ * l2VecNormC
            (fun t : Fin T ↦ ∑ i : Fin n, star (q i) * ((X i t : ℂ) - τ * (Y i t : ℂ))) * c :=
          hmul
      _ = l2VecNormC
            (fun t : Fin T ↦ ∑ i : Fin n, star (q i) * ((X i t : ℂ) - τ * (Y i t : ℂ))) := by
          rw [mul_comm (c⁻¹), mul_assoc, inv_mul_cancel₀ hq_pos.ne', mul_one]

/-- Combined record-certificate and obstruction theorem: explicit certificate sufficiency without
rank assumptions on `[X; U]`, exact-fit necessity and equivalence, Lipschitz continuity with
respect to operator-norm perturbations, and complex pencil obstruction. -/
theorem lemma_margin {n m T : ℕ} [NeZero n]
    (X Y : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) :
    (∀ {δw : ℝ}, (algCompatibilitySet δw X Y U).Nonempty → 0 ≤ δw →
      δw < recordMargin X Y →
      IsCertificate (algCompatibilitySet δw X Y U)
        (exactRecordCertificate X Y U δw).1 (exactRecordCertificate X Y U δw).2 ∧
      IsCertifiable (algCompatibilitySet δw X Y U)) ∧
    (∀ {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {δw : ℝ},
      0 ≤ δw → Y = A * X + B * U →
      (IsCertifiable (algCompatibilitySet δw X Y U) ↔ δw < recordMargin X Y)) ∧
    (∀ (EX EY : Matrix (Fin n) (Fin T) ℝ),
      |recordMargin (X + EX) (Y + EY) - recordMargin X Y| ≤ ‖EX‖ + ‖EY‖) ∧
    (∀ (q : Fin n → ℂ) (τ : ℂ), l2VecNormC q = 1 → ‖τ‖ ≤ 1 →
      recordMargin X Y ≤
        l2VecNormC
          (fun t : Fin T ↦ ∑ i : Fin n, star (q i) * ((X i t : ℂ) - τ * (Y i t : ℂ)))) :=
  ⟨fun hne hδw0 hlt ↦ ⟨exactRecordCertificate_isCertificate X Y U hδw0 hlt,
      isCertifiable_algCompatibilitySet_of_lt_recordMargin hne hδw0 hlt⟩,
    fun hδw0 hfit ↦ isCertifiable_algCompatibilitySet_iff_lt_recordMargin_of_exactFit hδw0 hfit,
    fun EX EY ↦ abs_recordMargin_sub_le X Y EX EY,
    fun q τ hq hτ ↦ recordMargin_le_pencil X Y q τ hq hτ⟩

end PencilObstruction

end Papers.arxiv_2610_02187
