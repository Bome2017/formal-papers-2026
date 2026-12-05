module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Sunghyeon Jo, Chanwoo
   Park, "On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth
   Convex Optimization", arXiv:2609.07671, https://arxiv.org/abs/2609.07671. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07671.Defs

import PaperLib.Optimization.Conic.PartialSlater
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic.Positivity
import Papers.arxiv_2609_07671.DualPeps
import Papers.arxiv_2609_07671.PartialSlater
import Papers.arxiv_2609_07671.PrimalPep
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Strong Duality and Positive Dual Minimizing Sequences for Performance Estimation Programs

Strong duality between the primal and compact dual Performance Estimation Programs (Propositions
2.2, 4.2, and 5.2), exact worst-case performance reformulations for `d ≥ N + 2`, and strictly
positive (`r > 0`) dual infimum and minimizing-sequence characterizations (`eq:disttosubopt-form2`
and counterparts) for fixed-step first-order methods (`arXiv:2609.07671`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2609_07671.distPrimalPEPVal_eq_distDualPEPVal`,
  `Papers.arxiv_2609_07671.worstCaseDistToSubopt_eq_distDualPEPVal`: Proposition 2.2.
* `Papers.arxiv_2609_07671.gradPrimalPEPVal_eq_gradDualPEPVal`,
  `Papers.arxiv_2609_07671.worstCaseSuboptToGrad_eq_gradDualPEPVal`: Proposition 4.2.
* `Papers.arxiv_2609_07671.lemniPrimalPEPVal_eq_lemniDualPEPVal`,
  `Papers.arxiv_2609_07671.worstCaseDistToGrad_eq_lemniDualPEPVal`: Proposition 5.2.
* `Papers.arxiv_2609_07671.distDualPEPVal_eq_sInf_pos`,
  `Papers.arxiv_2609_07671.gradDualPEPVal_eq_sInf_pos`,
  `Papers.arxiv_2609_07671.lemniDualPEPVal_eq_sInf_pos`,
  `Papers.arxiv_2609_07671.exists_pos_distDualPEPFeasible_seq`,
  `Papers.arxiv_2609_07671.exists_pos_gradDualPEPFeasible_seq`,
  `Papers.arxiv_2609_07671.exists_pos_lemniDualPEPFeasible_seq`,
  `Papers.arxiv_2609_07671.minimaxDistToSubopt_eq_sInf_dual`,
  `Papers.arxiv_2609_07671.minimaxSuboptToGrad_eq_sInf_dual`,
  `Papers.arxiv_2609_07671.minimaxDistToGrad_eq_sInf_dual`: strictly positive (`0 < r`) dual
  infima, minimizing sequences, and minimax algorithm-design reformulations.

## Source correspondence

Formalizes results from `arXiv:2609.07671`:
* `contents/preliminaries.tex`,
* `contents/ogmg.tex`,
* `contents/lemniscate.tex`, and
* `appendix/strong_duality.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07671

open Matrix Set

/-! ### 1. Strong duality for initial-distance PEPs (Propositions 2.2 and 5.2) -/

section RowRhsStrongDuality

private abbrev DualCoord (N : ℕ) := (Fin (N + 1) × Fin (N + 1)) ⊕ Unit

private abbrev RowRhsPolyIdx (N : ℕ) :=
  (Fin (N + 1) × Fin (N + 1)) ⊕ Fin (N + 1) ⊕ Fin (N + 1)

private def packDualCoord {N : ℕ} (Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) :
    DualCoord N → ℝ
  | .inl (i, j) => Λ i j
  | .inr () => r

private def unpackDualMat {N : ℕ} (u : DualCoord N → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j ↦ u (.inl (i, j))

private def dualObjVec (N : ℕ) : DualCoord N → ℝ
  | .inl _ => 0
  | .inr () => 1

private lemma dotProduct_dualObjVec {N : ℕ} (u : DualCoord N → ℝ) :
    dotProduct (dualObjVec N) u = u (.inr ()) := by
  simp [dotProduct, Fintype.sum_sum_type, dualObjVec]

private lemma isSymm_vecMulVec_self_local {m : Type*} (x : m → ℝ) :
    (vecMulVec x x).IsSymm := by
  ext i j; simp [vecMulVec_apply, mul_comm]

private lemma sum_smul_vecMulVec_stdBasis_transpose {N : ℕ} (u : DualCoord N → ℝ) :
    (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        u (.inl (i, j)) • vecMulVec (stdBasis j) (stdBasis i)) =
      (unpackDualMat u)ᵀ := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, transpose_apply,
    unpackDualMat]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hja; rw [stdBasis_apply_ne hja.symm, zero_mul, mul_zero]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · intro i _ hib
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [stdBasis_apply_ne hib.symm, mul_zero, mul_zero]
  · intro hb; exact (hb (Finset.mem_univ b)).elim

private lemma neg_symMatrix_smul_local {n : Type*} (c : ℝ) (A : Matrix n n ℝ) :
    c • (-symMatrix A) = -symMatrix (c • A) := by
  ext i j; simp [symMatrix_apply]; ring

private lemma neg_symMatrix_sum_local {ι n : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ) :
    -symMatrix (∑ k ∈ s, f k) = ∑ k ∈ s, (-symMatrix (f k)) := by
  induction s using Finset.cons_induction with
  | empty => ext i j; simp [symMatrix_apply]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    ext i j; simp [symMatrix_apply]; ring

private lemma neg_symMatrix_unpackDualMat_mul {N : ℕ}
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u : DualCoord N → ℝ) :
    -symMatrix ((unpackDualMat u)ᵀ * W) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        u (.inl (i, j)) • (-symMatrix (vecMulVec (stdBasis j) (stdBasis i) * W)) := by
  rw [← sum_smul_vecMulVec_stdBasis_transpose u, Finset.sum_mul, neg_symMatrix_sum_local]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, neg_symMatrix_sum_local]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [smul_mul_assoc, neg_symMatrix_smul_local]

private lemma trace_symMatrix_vecMulVec_mul {N : ℕ}
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hB : B.IsSymm) (i j : Fin (N + 1)) :
    (symMatrix (vecMulVec (stdBasis j) (stdBasis i) * W) * B).trace = (W * B) i j := by
  have htr : (vecMulVec (stdBasis i) (stdBasis j))ᵀ = vecMulVec (stdBasis j) (stdBasis i) := by
    ext a b; simp [vecMulVec_apply, mul_comm]
  rw [← htr, ← sum_mul_mul_eq_trace_symMatrix (vecMulVec (stdBasis i) (stdBasis j)) W hB]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [vecMulVec_apply]
    · intro b _ hbj; simp [vecMulVec_apply, stdBasis_apply_ne hbj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro a _ hai
    exact Finset.sum_eq_zero fun b _ ↦ by simp [vecMulVec_apply, stdBasis_apply_ne hai]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private noncomputable def rowRhsPolyMat (N : ℕ) :
    Matrix (RowRhsPolyIdx N) (DualCoord N) ℝ
  | .inl (i, j), .inl (i', j') => if i ≠ j ∧ i = i' ∧ j = j' then -1 else 0
  | .inl _, .inr () => 0
  | .inr (.inl j), .inl (_, j') => if j' = j then 1 else 0
  | .inr (.inl _), .inr () => 0
  | .inr (.inr i), .inl (i', _) => if i' = i then 1 else 0
  | .inr (.inr _), .inr () => 0

private def rowRhsPolyVec {N : ℕ} (rowRhs : Fin (N + 1) → ℝ) : RowRhsPolyIdx N → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr i) => rowRhs i

private lemma sum_offDiag_indicator_mul {N : ℕ} (v : Fin (N + 1) × Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) :
    (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
        (if a ≠ b ∧ a = i ∧ b = j then (-1 : ℝ) else 0) * v (a, b)) =
      if i ≠ j then -v (i, j) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      split_ifs with h
      · exact False.elim (h.1 (h.2.1.trans h.2.2.symm))
      · simp
  · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [hij]
      · intro b _ hbj; simp [hbj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro a _ hai
      exact Finset.sum_eq_zero fun b _ ↦ by simp [hai]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma rowRhsPolyMat_mulVec_le_iff {N : ℕ} (rowRhs : Fin (N + 1) → ℝ)
    (u : DualCoord N → ℝ) :
    rowRhsPolyMat N *ᵥ u ≤ rowRhsPolyVec rowRhs ↔
      (∀ i j : Fin (N + 1), i ≠ j → 0 ≤ (unpackDualMat u) i j) ∧
      (∀ j : Fin (N + 1), ((unpackDualMat u)ᵀ.mulVec (onesVec (Fin (N + 1)))) j ≤ 0) ∧
      (∀ i : Fin (N + 1), ((unpackDualMat u).mulVec (onesVec (Fin (N + 1)))) i ≤ rowRhs i) := by
  have hinl : ∀ i j : Fin (N + 1),
      (rowRhsPolyMat N *ᵥ u) (.inl (i, j)) = if i ≠ j then -u (.inl (i, j)) else 0 := fun i j ↦ by
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_unique, rowRhsPolyMat, zero_mul, add_zero]
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte, true_and]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [hbj.symm]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro a _ hai
        exact Finset.sum_eq_zero fun b _ ↦ by simp [hai.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hcol : ∀ j : Fin (N + 1),
      (rowRhsPolyMat N *ᵥ u) (.inr (.inl j)) =
        ((unpackDualMat u)ᵀ.mulVec (onesVec (Fin (N + 1)))) j := fun j ↦ by
    rw [transpose_mulVec_onesVec]
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_unique, rowRhsPolyMat, zero_mul, add_zero, unpackDualMat]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hrow : ∀ i : Fin (N + 1),
      (rowRhsPolyMat N *ᵥ u) (.inr (.inr i)) =
        ((unpackDualMat u).mulVec (onesVec (Fin (N + 1)))) i := fun i ↦ by
    rw [mulVec_onesVec]
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_unique, rowRhsPolyMat, zero_mul, add_zero, unpackDualMat]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai
      exact Finset.sum_eq_zero fun b _ ↦ by simp [hai]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · have hij' := h (.inl (i, j))
      rw [hinl i j, rowRhsPolyVec] at hij'
      simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte] at hij'
      dsimp [unpackDualMat]; linarith
    · have hj := h (.inr (.inl j))
      rwa [hcol j, rowRhsPolyVec] at hj
    · have hi := h (.inr (.inr i))
      rwa [hrow i, rowRhsPolyVec] at hi
  · rintro ⟨hoff, hc, hr⟩ idx
    rcases idx with ⟨i, j⟩ | (j | i)
    · rw [hinl i j, rowRhsPolyVec]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
        have hij0 := hoff i j hij
        dsimp [unpackDualMat] at hij0
        linarith
    · rw [hcol j, rowRhsPolyVec]; exact hc j
    · rw [hrow i, rowRhsPolyVec]; exact hr i

private noncomputable def distLemniLmiH₀ (N : ℕ) :
    Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ :=
  scalarTopLeftBlock 0 0
    (-(1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))

private noncomputable def distLemniLmiH {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    DualCoord N → Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ
  | .inl (i, j) =>
      scalarTopLeftBlock 0 ((1 / 2 : ℝ) • stdBasis j)
        (-symMatrix (vecMulVec (stdBasis j) (stdBasis i) * W))
  | .inr () => scalarTopLeftBlock (1 / 2) 0 0

private lemma lmiEval_distLemniLmi {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : DualCoord N → ℝ) :
    Matrix.lmiEval (distLemniLmiH₀ N) (distLemniLmiH W) u =
      scalarTopLeftBlock (u (.inr ()) / 2)
        ((1 / 2 : ℝ) • ((unpackDualMat u)ᵀ.mulVec (onesVec (Fin (N + 1)))))
        (-symMatrix ((unpackDualMat u)ᵀ * W) -
          (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) := by
  ext x y
  rcases x with ⟨⟨⟩⟩ | a <;> rcases y with ⟨⟨⟩⟩ | b
  · simp [Matrix.lmiEval_apply, Fintype.sum_sum_type, distLemniLmiH₀, distLemniLmiH]
    ring
  · simp only [Matrix.lmiEval_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_unique, distLemniLmiH₀, distLemniLmiH,
      scalarTopLeftBlock_inl_inr, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero,
      zero_add, transpose_mulVec_onesVec, unpackDualMat]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp; ring
    · intro j _ hjb; rw [stdBasis_apply_ne hjb.symm, mul_zero, mul_zero]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · simp only [Matrix.lmiEval_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_unique, distLemniLmiH₀, distLemniLmiH,
      scalarTopLeftBlock_inr_inl, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero,
      zero_add, transpose_mulVec_onesVec, unpackDualMat]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp; ring
    · intro j _ hja; rw [stdBasis_apply_ne hja.symm, mul_zero, mul_zero]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · have hlhs : Matrix.lmiEval (distLemniLmiH₀ N) (distLemniLmiH W) u (.inr a) (.inr b) =
        (-(1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) a b +
          ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            u (.inl (i, j)) * (-symMatrix (vecMulVec (stdBasis j) (stdBasis i) * W)) a b := by
      simp [Matrix.lmiEval_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        distLemniLmiH₀, distLemniLmiH]
    rw [hlhs, scalarTopLeftBlock_inr_inr, Matrix.sub_apply, neg_symMatrix_unpackDualMat_mul W u]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring

private lemma exists_primal_of_rowRhs_dual_bound {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular)
    (rowRhs : Fin (N + 1) → ℝ)
    (hCert : ∃ (Λ₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (R₀ : ℝ),
      (∀ i j, i ≠ j → 0 ≤ Λ₀ i j) ∧
      (∀ j, (Λ₀ᵀ.mulVec (onesVec (Fin (N + 1)))) j ≤ 0) ∧
      (∀ i, (Λ₀.mulVec (onesVec (Fin (N + 1)))) i ≤ rowRhs i) ∧
      (scalarTopLeftBlock (R₀ / 2) ((1 / 2 : ℝ) • (Λ₀ᵀ.mulVec (onesVec (Fin (N + 1)))))
        (-symMatrix (Λ₀ᵀ * W) -
          (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosDef)
    (t : ℝ)
    (hBound : ∀ (Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ),
      (∀ i j, i ≠ j → 0 ≤ Λ i j) →
      (∀ j, (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j ≤ 0) →
      (∀ i, (Λ.mulVec (onesVec (Fin (N + 1)))) i ≤ rowRhs i) →
      (scalarTopLeftBlock (r / 2) ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
        (-symMatrix (Λᵀ * W) -
          (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosSemidef →
      t ≤ r) :
    ∃ (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ),
      IsDistPrimalPEPFeasible W F G ∧
      t ≤ -(∑ i : Fin (N + 1), (F i - (1 / 2 : ℝ) * G (.inr i) (.inr i)) * rowRhs i) +
        (1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) := by
  have hH₀ : (distLemniLmiH₀ N).IsHermitian :=
    isHermitian_iff_isSymm.mpr
      (isSymm_scalarTopLeftBlock_iff.mpr ((isSymm_vecMulVec_self_local _).smul _))
  have hH : ∀ l : DualCoord N, (distLemniLmiH W l).IsHermitian := by
    rintro (⟨i, j⟩ | ⟨⟨⟩⟩)
    · exact isHermitian_iff_isSymm.mpr (isSymm_scalarTopLeftBlock_iff.mpr (symMatrix_isSymm _).neg)
    · exact isHermitian_iff_isSymm.mpr (isSymm_scalarTopLeftBlock_iff.mpr isSymm_zero)
  obtain ⟨Λ₀, R₀, hc1, hc2, hc3, hcpd⟩ := hCert
  have hSlater : ∃ u₀ : DualCoord N → ℝ,
      rowRhsPolyMat N *ᵥ u₀ ≤ rowRhsPolyVec rowRhs ∧
        (Matrix.lmiEval (distLemniLmiH₀ N) (distLemniLmiH W) u₀).PosDef := by
    refine ⟨packDualCoord Λ₀ R₀, ?_, ?_⟩
    · rw [rowRhsPolyMat_mulVec_le_iff]; exact ⟨hc1, hc2, hc3⟩
    · rw [lmiEval_distLemniLmi]; exact hcpd
  obtain ⟨w, G, hw, hG, hstat, hval⟩ :=
    (Matrix.forall_mem_poly_spectrahedron_ge_iff hH₀ hH hSlater (dualObjVec N) t).mp
      fun u hp hs ↦ by
        rw [rowRhsPolyMat_mulVec_le_iff] at hp
        rw [Matrix.mem_spectrahedron_iff, lmiEval_distLemniLmi] at hs
        rw [dotProduct_dualObjVec]
        exact hBound (unpackDualMat u) (u (.inr ())) hp.1 hp.2.1 hp.2.2 hs
  have hGSymm : G.IsSymm := isHermitian_iff_isSymm.mp hG.isHermitian
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := G.submatrix Sum.inr Sum.inr
  have hBSymm : B.IsSymm := hGSymm.submatrix Sum.inr
  let α : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j ↦ if i ≠ j then w (.inl (i, j)) else 0
  let uCol : Fin (N + 1) → ℝ := fun j ↦ w (.inr (.inl j))
  let vRow : Fin (N + 1) → ℝ := fun i ↦ w (.inr (.inr i))
  let F : Fin (N + 1) → ℝ := fun i ↦ vRow i + (1 / 2 : ℝ) * G (.inr i) (.inr i)
  have hα_nn : ∀ i j, 0 ≤ α i j := fun i j ↦ by
    dsimp [α]; by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, not_false_eq_true, ↓reduceIte]; exact hw (.inl (i, j))
  have huCol_nn : ∀ j, 0 ≤ uCol j := fun j ↦ hw (.inr (.inl j))
  have hvRow_nn : ∀ i, 0 ≤ vRow i := fun i ↦ hw (.inr (.inr i))
  have hDTw_inr : ((rowRhsPolyMat N)ᵀ *ᵥ w) (.inr ()) = 0 := by
    simp [mulVec, dotProduct, Fintype.sum_sum_type, rowRhsPolyMat]
  have hDTw_inl : ∀ i j : Fin (N + 1),
      ((rowRhsPolyMat N)ᵀ *ᵥ w) (.inl (i, j)) = -α i j + uCol j + vRow i := fun i j ↦ by
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, transpose_apply,
      rowRhsPolyMat, α, uCol, vRow]
    have h1 := sum_offDiag_indicator_mul (fun p ↦ w (.inl p)) i j
    have h2 : (∑ b : Fin (N + 1), (if j = b then (1 : ℝ) else 0) * w (.inr (.inl b))) =
        w (.inr (.inl j)) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have h3 : (∑ a : Fin (N + 1), (if i = a then (1 : ℝ) else 0) * w (.inr (.inr a))) =
        w (.inr (.inr i)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hai; simp [hai.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [h1, h2, h3]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]; ring
  have hG0 : (1 / 2 : ℝ) * G (.inl ()) (.inl ()) = 1 := by
    have h := hstat (.inr ())
    have htr := trace_scalarTopLeftBlock_mul (1 / 2) 0 0 hGSymm
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_mul, trace_zero,
      add_zero] at htr
    dsimp [distLemniLmiH, dualObjVec] at h
    rw [htr, hDTw_inr, sub_zero] at h
    exact h
  have hstat_ij : ∀ i j : Fin (N + 1),
      α i j = vRow i + uCol j - G (.inl ()) (.inr j) + (W * B) i j := fun i j ↦ by
    have h := hstat (.inl (i, j))
    have htr := trace_scalarTopLeftBlock_mul 0 ((1 / 2 : ℝ) • stdBasis j)
      (-symMatrix (vecMulVec (stdBasis j) (stdBasis i) * W)) hGSymm
    have hb : 2 * (∑ k : Fin (N + 1),
          ((1 / 2 : ℝ) • stdBasis j) k * G (.inl ()) (.inr k)) = G (.inl ()) (.inr j) := by
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [stdBasis_apply_ne hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [zero_mul, zero_add, hb, neg_mul, trace_neg,
      trace_symMatrix_vecMulVec_mul W hBSymm i j] at htr
    dsimp [distLemniLmiH, dualObjVec, B] at h htr ⊢
    rw [htr, hDTw_inl i j] at h
    linarith
  have huCol_eq : ∀ j : Fin (N + 1),
      uCol j = -vRow j + G (.inl ()) (.inr j) - (W * B) j j := fun j ↦ by
    have hjj := hstat_ij j j
    have hα0 : α j j = 0 := by simp [α]
    linarith
  have hα_eq : ∀ i j : Fin (N + 1),
      α i j = vRow i - vRow j + (W * B) i j - (W * B) j j := fun i j ↦ by
    rw [hstat_ij i j, huCol_eq j]; ring
  have hfeas : IsDistPrimalPEPFeasible W F G := by
    rw [isDistPrimalPEPFeasible_def]
    refine ⟨?_, ?_, hG⟩
    · rintro (_ | i) (_ | j) hij
      · exact (hij rfl).elim
      · rw [pepSlack_none_some_of_isSymm hW F hGSymm j]
        have hj := huCol_eq j
        dsimp [F, B] at hj ⊢
        linarith [huCol_nn j]
      · rw [pepSlack_some_none_of_isSymm W F G i]
        dsimp [F]; linarith [hvRow_nn i]
      · rw [pepSlack_some_some_of_isSymm hW F hGSymm i j]
        have hij_eq := hα_eq i j
        dsimp [F, B] at hij_eq ⊢
        linarith [hα_nn i j]
    · rw [pepDistNorm_apply, hG0, sub_self]
  have hw_rhs : dotProduct w (rowRhsPolyVec rowRhs) = ∑ i : Fin (N + 1), vRow i * rowRhs i := by
    simp [dotProduct, Fintype.sum_sum_type, rowRhsPolyVec, vRow]
  have hH₀_tr : (distLemniLmiH₀ N * G).trace =
      -(1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) := by
    dsimp [distLemniLmiH₀]
    rw [trace_scalarTopLeftBlock_mul 0 0 _ hGSymm, smul_mul_assoc, trace_smul,
      trace_vecMulVec_stdBasis_mul]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_add, submatrix_apply,
      smul_eq_mul]
  refine ⟨F, G, hfeas, ?_⟩
  rw [hw_rhs, hH₀_tr] at hval
  have hF_sub : ∀ i : Fin (N + 1), F i - (1 / 2 : ℝ) * G (.inr i) (.inr i) = vRow i := fun i ↦ by
    dsimp [F]; ring
  simp_rw [hF_sub]
  linarith

/-- **Proposition 2.2 (`prop:distance-duality`)**: for any unit lower triangular method `W`, the
primal (`eq:PEP-SDP`) and compact dual (`eq:PEP-SDP-dual-clean`) distance-to-suboptimality PEPs
have equal optimal value. -/
theorem distPrimalPEPVal_eq_distDualPEPVal {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    distPrimalPEPVal W = distDualPEPVal W := by
  refine le_antisymm (distPrimalPEPVal_le_distDualPEPVal hW) ?_
  obtain ⟨t, _, R, _, h1, h2, h3, hpd⟩ := exists_distance_dual_posDef_certificate hW
  have hCert : ∃ (Λ₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (R₀ : ℝ),
      (∀ i j, i ≠ j → 0 ≤ Λ₀ i j) ∧
      (∀ j, (Λ₀ᵀ.mulVec (onesVec (Fin (N + 1)))) j ≤ 0) ∧
      (∀ i, (Λ₀.mulVec (onesVec (Fin (N + 1)))) i ≤ (-stdBasis (Fin.last N) : _ → ℝ) i) ∧
      (scalarTopLeftBlock (R₀ / 2) ((1 / 2 : ℝ) • (Λ₀ᵀ.mulVec (onesVec (Fin (N + 1)))))
        (-symMatrix (Λ₀ᵀ * W) -
          (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosDef :=
    ⟨distanceDualMultiplier W t, R, h1, h2, h3, hpd⟩
  have hbdd : BddBelow {r : ℝ | ∃ Λ, IsDistDualPEPFeasible W Λ r} :=
    ⟨0, fun _ ⟨_, hd⟩ ↦ hd.nonneg⟩
  obtain ⟨F, G, hFG, hge⟩ := exists_primal_of_rowRhs_dual_bound hW (-stdBasis (Fin.last N)) hCert
    (distDualPEPVal W) fun Λ r ha hb hc hd ↦ by
      rw [distDualPEPVal_def]
      exact csInf_le hbdd ⟨Λ, (isDistDualPEPFeasible_def W Λ r).mpr ⟨ha, hb, hc, hd⟩⟩
  have hsum : -(∑ i : Fin (N + 1),
        (F i - (1 / 2 : ℝ) * G (.inr i) (.inr i)) * (-stdBasis (Fin.last N) : _ → ℝ) i) +
      (1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) = F (Fin.last N) := by
    rw [Finset.sum_eq_single (Fin.last N)]
    · simp
    · intro i _ hi; simp [stdBasis_apply_ne hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum] at hge
  exact hge.trans (by
    rw [distPrimalPEPVal_def]
    exact le_csSup (bddAbove_distPrimalPEP W) ⟨(F, G), hFG, rfl⟩)

/-- For `d ≥ N + 2` and unit lower triangular `W`, `worstCaseDistToSubopt d W = distDualPEPVal W`.
-/
theorem worstCaseDistToSubopt_eq_distDualPEPVal {N d : ℕ} (hd : N + 2 ≤ d)
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    worstCaseDistToSubopt d W = distDualPEPVal W :=
  (worstCaseDistToSubopt_eq_distPrimalPEPVal hd W).trans (distPrimalPEPVal_eq_distDualPEPVal hW)

/-- **Proposition 5.2 (`prop:lemni-duality`)**: for any unit lower triangular method `W`, the
primal (`eq:lemni-PEP-SDP`) and compact dual (`eq:lemni-PEP-SDP-dual-clean`) distance-to-gradient
PEPs have equal optimal value. -/
theorem lemniPrimalPEPVal_eq_lemniDualPEPVal {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    lemniPrimalPEPVal W = lemniDualPEPVal W := by
  refine le_antisymm (lemniPrimalPEPVal_le_lemniDualPEPVal hW) ?_
  obtain ⟨t, _, R, _, h1, h2, h3, hpd⟩ := exists_lemni_dual_posDef_certificate hW
  have hCert : ∃ (Λ₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (R₀ : ℝ),
      (∀ i j, i ≠ j → 0 ≤ Λ₀ i j) ∧
      (∀ j, (Λ₀ᵀ.mulVec (onesVec (Fin (N + 1)))) j ≤ 0) ∧
      (∀ i, (Λ₀.mulVec (onesVec (Fin (N + 1)))) i ≤ (0 : Fin (N + 1) → ℝ) i) ∧
      (scalarTopLeftBlock (R₀ / 2) ((1 / 2 : ℝ) • (Λ₀ᵀ.mulVec (onesVec (Fin (N + 1)))))
        (-symMatrix (Λ₀ᵀ * W) -
          (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosDef :=
    ⟨lemniDualMultiplier W t, R, h1, h2, h3, hpd⟩
  have hbdd : BddBelow {r : ℝ | ∃ Λ, IsLemniDualPEPFeasible W Λ r} :=
    ⟨0, fun _ ⟨_, hd⟩ ↦ hd.nonneg⟩
  obtain ⟨F, G, hFG, hge⟩ := exists_primal_of_rowRhs_dual_bound hW 0 hCert
    (lemniDualPEPVal W) fun Λ r ha hb hc hd ↦ by
      rw [lemniDualPEPVal_def]
      exact csInf_le hbdd ⟨Λ, (isLemniDualPEPFeasible_def W Λ r).mpr ⟨ha, hb, hc, hd⟩⟩
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, zero_add] at hge
  have hFG' : IsLemniPrimalPEPFeasible W F G :=
    (isLemniPrimalPEPFeasible_def W F G).mpr ((isDistPrimalPEPFeasible_def W F G).mp hFG)
  exact hge.trans (by
    rw [lemniPrimalPEPVal_def]
    exact le_csSup (bddAbove_lemniPrimalPEP W) ⟨(F, G), hFG', rfl⟩)

/-- For `d ≥ N + 2` and unit lower triangular `W`, `worstCaseDistToGrad d W = lemniDualPEPVal W`. -/
theorem worstCaseDistToGrad_eq_lemniDualPEPVal {N d : ℕ} (hd : N + 2 ≤ d)
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    worstCaseDistToGrad d W = lemniDualPEPVal W :=
  (worstCaseDistToGrad_eq_lemniPrimalPEPVal hd W).trans (lemniPrimalPEPVal_eq_lemniDualPEPVal hW)

end RowRhsStrongDuality

/-! ### 2. Strong duality for the suboptimality-to-gradient PEP (Proposition 4.2) -/

section GradStrongDuality

private abbrev GradPolyIdx (N : ℕ) :=
  (Fin (N + 1) × Fin (N + 1)) ⊕ Fin (N + 1) ⊕ Fin (N + 1) ⊕ Fin (N + 1)

private noncomputable def gradPolyMat (N : ℕ) :
    Matrix (GradPolyIdx N) (DualCoord N) ℝ
  | .inl (i, j), .inl (i', j') => if i ≠ j ∧ i = i' ∧ j = j' then -1 else 0
  | .inl _, .inr () => 0
  | .inr (.inl i), .inl (i', _) => if i' = i then 1 else 0
  | .inr (.inl _), .inr () => 0
  | .inr (.inr (.inl j)), .inl (_, j') => if j' = j then 1 else 0
  | .inr (.inr (.inl j)), .inr () => stdBasis 0 j
  | .inr (.inr (.inr j)), .inl (_, j') => if j' = j then -1 else 0
  | .inr (.inr (.inr j)), .inr () => -stdBasis 0 j

private lemma gradPolyMat_mulVec_le_zero_iff {N : ℕ} (u : DualCoord N → ℝ) :
    gradPolyMat N *ᵥ u ≤ 0 ↔
      (∀ i j : Fin (N + 1), i ≠ j → 0 ≤ (unpackDualMat u) i j) ∧
      (∀ i : Fin (N + 1), ((unpackDualMat u).mulVec (onesVec (Fin (N + 1)))) i ≤ 0) ∧
      (unpackDualMat u)ᵀ.mulVec (onesVec (Fin (N + 1))) = -(u (.inr ())) • stdBasis 0 := by
  have hinl : ∀ i j : Fin (N + 1),
      (gradPolyMat N *ᵥ u) (.inl (i, j)) = if i ≠ j then -u (.inl (i, j)) else 0 := fun i j ↦ by
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_unique, gradPolyMat, zero_mul, add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [ne_eq, hij, not_false_eq_true, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [hbj.symm]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro a _ hai
        exact Finset.sum_eq_zero fun b _ ↦ by simp [hai.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hrow : ∀ i : Fin (N + 1),
      (gradPolyMat N *ᵥ u) (.inr (.inl i)) =
        ((unpackDualMat u).mulVec (onesVec (Fin (N + 1)))) i := fun i ↦ by
    rw [mulVec_onesVec]
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_unique, gradPolyMat, zero_mul, add_zero, unpackDualMat]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai
      exact Finset.sum_eq_zero fun b _ ↦ by simp [hai]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hcol_pos : ∀ j : Fin (N + 1),
      (gradPolyMat N *ᵥ u) (.inr (.inr (.inl j))) =
        ((unpackDualMat u)ᵀ.mulVec (onesVec (Fin (N + 1)))) j +
          u (.inr ()) * stdBasis 0 j := fun j ↦ by
    rw [transpose_mulVec_onesVec]
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_unique, PUnit.default_eq_unit, gradPolyMat, unpackDualMat]
    rw [mul_comm (stdBasis 0 j)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hcol_neg : ∀ j : Fin (N + 1),
      (gradPolyMat N *ᵥ u) (.inr (.inr (.inr j))) =
        -((unpackDualMat u)ᵀ.mulVec (onesVec (Fin (N + 1)))) j -
          u (.inr ()) * stdBasis 0 j := fun j ↦ by
    rw [transpose_mulVec_onesVec]
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_unique, PUnit.default_eq_unit, gradPolyMat, unpackDualMat]
    have hsum : (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          (if b = j then (-1 : ℝ) else 0) * u (.inl (a, b))) =
        -∑ a : Fin (N + 1), u (.inl (a, j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hsum]; ring
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, funext fun j ↦ ?_⟩
    · have hij' : (gradPolyMat N *ᵥ u) (.inl (i, j)) ≤ 0 := h (.inl (i, j))
      rw [hinl i j] at hij'
      simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte] at hij'
      dsimp [unpackDualMat]; linarith
    · simpa only [hrow i, Pi.zero_apply] using h (.inr (.inl i))
    · have hp : (gradPolyMat N *ᵥ u) (.inr (.inr (.inl j))) ≤ 0 := h (.inr (.inr (.inl j)))
      have hn : (gradPolyMat N *ᵥ u) (.inr (.inr (.inr j))) ≤ 0 := h (.inr (.inr (.inr j)))
      rw [hcol_pos j] at hp; rw [hcol_neg j] at hn
      simp only [Pi.smul_apply, smul_eq_mul]; linarith
  · rintro ⟨hoff, hr, hc⟩ idx
    rcases idx with ⟨i, j⟩ | (i | (j | j))
    · simp only [Pi.zero_apply, hinl i j]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
        have hij0 := hoff i j hij
        dsimp [unpackDualMat] at hij0
        linarith
    · simp only [Pi.zero_apply, hrow i]; exact hr i
    · simp only [Pi.zero_apply, hcol_pos j, hc, Pi.smul_apply, smul_eq_mul]; linarith
    · simp only [Pi.zero_apply, hcol_neg j, hc, Pi.smul_apply, smul_eq_mul]; linarith

private noncomputable def gradLmiH₀ (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  -(1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))

private noncomputable def gradLmiH {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    DualCoord N → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ
  | .inl (i, j) => -symMatrix (vecMulVec (stdBasis j) (stdBasis i) * W)
  | .inr () => -(1 / 2 : ℝ) • vecMulVec (stdBasis 0) (stdBasis 0)

private lemma lmiEval_gradLmi {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : DualCoord N → ℝ) :
    Matrix.lmiEval (gradLmiH₀ N) (gradLmiH W) u =
      -symMatrix ((unpackDualMat u)ᵀ * W) -
        (u (.inr ()) / 2) • vecMulVec (stdBasis 0) (stdBasis 0) -
        (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)) := by
  ext a b
  have hlhs : Matrix.lmiEval (gradLmiH₀ N) (gradLmiH W) u a b =
      gradLmiH₀ N a b +
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          u (.inl (i, j)) * (-symMatrix (vecMulVec (stdBasis j) (stdBasis i) * W)) a b) +
        u (.inr ()) * (-(1 / 2 : ℝ) • vecMulVec (stdBasis 0) (stdBasis 0)) a b := by
    simp [Matrix.lmiEval_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, gradLmiH]
    ring
  rw [hlhs, Matrix.sub_apply, Matrix.sub_apply, neg_symMatrix_unpackDualMat_mul W u]
  simp only [gradLmiH₀, Matrix.sum_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

private lemma exists_gram_fin {N : ℕ} {B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hB : B.PosSemidef) :
    ∃ p : Fin (N + 1) → EuclideanSpace ℝ (Fin (N + 1)), Matrix.gram ℝ p = B := by
  obtain ⟨A, hA⟩ := hB.exists_eq_conjTranspose_mul_self_of_rank_le (Matrix.rank_le_card_width B)
  refine ⟨fun i ↦ WithLp.toLp 2 (fun r ↦ A r i), ?_⟩
  ext i j
  rw [Matrix.gram_apply, PiLp.inner_apply, hA, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial, conjTranspose_apply, star_trivial, mul_comm]

private lemma exists_primal_of_grad_dual_bound {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular)
    (t : ℝ)
    (hBound : ∀ (Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ),
      IsGradDualPEPFeasible W Λ r → t ≤ r) :
    ∃ (F' : Fin (N + 1) → ℝ) (G' : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ),
      IsGradPrimalPEPFeasible W F' G' ∧
      t ≤ (1 / 2 : ℝ) * G' (.inr (Fin.last N)) (.inr (Fin.last N)) := by
  have hH₀ : (gradLmiH₀ N).IsHermitian :=
    isHermitian_iff_isSymm.mpr ((isSymm_vecMulVec_self_local _).smul _)
  have hH : ∀ l : DualCoord N, (gradLmiH W l).IsHermitian := by
    rintro (⟨i, j⟩ | ⟨⟨⟩⟩)
    · exact isHermitian_iff_isSymm.mpr (symMatrix_isSymm _).neg
    · exact isHermitian_iff_isSymm.mpr ((isSymm_vecMulVec_self_local _).smul _)
  obtain ⟨t₀, _, _, hc1, hc2, hc3, hcpd⟩ := exists_gradient_dual_posDef_certificate hW
  have hSlater : ∃ u₀ : DualCoord N → ℝ,
      gradPolyMat N *ᵥ u₀ ≤ 0 ∧ (Matrix.lmiEval (gradLmiH₀ N) (gradLmiH W) u₀).PosDef := by
    refine ⟨packDualCoord (gradientDualMultiplier W t₀) (2 * t₀ * coerciveHeadWeight W), ?_, ?_⟩
    · rw [gradPolyMat_mulVec_le_zero_iff]; exact ⟨hc1, hc2, hc3⟩
    · rw [lmiEval_gradLmi]; exact hcpd
  obtain ⟨w, B, hw, hB, hstat, hval⟩ :=
    (Matrix.forall_mem_poly_spectrahedron_ge_iff hH₀ hH hSlater (dualObjVec N) t).mp
      fun u hp hs ↦ by
        rw [gradPolyMat_mulVec_le_zero_iff] at hp
        rw [Matrix.mem_spectrahedron_iff, lmiEval_gradLmi] at hs
        rw [dotProduct_dualObjVec]
        exact hBound (unpackDualMat u) (u (.inr ()))
          ((isGradDualPEPFeasible_def W _ _).mpr ⟨hp.1, hp.2.1, hp.2.2, hs⟩)
  have hBSymm : B.IsSymm := isHermitian_iff_isSymm.mp hB.isHermitian
  let α : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j ↦ if i ≠ j then w (.inl (i, j)) else 0
  let vRow : Fin (N + 1) → ℝ := fun i ↦ w (.inr (.inl i))
  let uCol : Fin (N + 1) → ℝ := fun j ↦
    w (.inr (.inr (.inl j))) - w (.inr (.inr (.inr j)))
  have hα_nn : ∀ i j, 0 ≤ α i j := fun i j ↦ by
    dsimp [α]; by_cases hij : i ≠ j
    · simp only [hij]; exact hw (.inl (i, j))
    · simp [hij]
  have hvRow_nn : ∀ i, 0 ≤ vRow i := fun i ↦ hw (.inr (.inl i))
  have hDTw_inr : ((gradPolyMat N)ᵀ *ᵥ w) (.inr ()) = uCol 0 := by
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, transpose_apply,
      gradPolyMat, zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib,
      uCol]
    have hs1 : (∑ j : Fin (N + 1), stdBasis 0 j * w (.inr (.inr (.inl j)))) =
        w (.inr (.inr (.inl 0))) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; rw [stdBasis_apply_ne hj, zero_mul]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    have hs2 : (∑ j : Fin (N + 1), stdBasis 0 j * w (.inr (.inr (.inr j)))) =
        w (.inr (.inr (.inr 0))) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; rw [stdBasis_apply_ne hj, zero_mul]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    rw [hs1, hs2]; ring
  have hDTw_inl : ∀ i j : Fin (N + 1),
      ((gradPolyMat N)ᵀ *ᵥ w) (.inl (i, j)) = -α i j + vRow i + uCol j := fun i j ↦ by
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, transpose_apply,
      gradPolyMat, α, vRow, uCol]
    have h1 := sum_offDiag_indicator_mul (fun p ↦ w (.inl p)) i j
    have h2 : (∑ a : Fin (N + 1), (if i = a then (1 : ℝ) else 0) * w (.inr (.inl a))) =
        w (.inr (.inl i)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hai; simp [hai.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have h3 : (∑ b : Fin (N + 1), (if j = b then (1 : ℝ) else 0) * w (.inr (.inr (.inl b)))) =
        w (.inr (.inr (.inl j))) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have h4 : (∑ b : Fin (N + 1), (if j = b then (-1 : ℝ) else 0) * w (.inr (.inr (.inr b)))) =
        -w (.inr (.inr (.inr j))) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [h1, h2, h3, h4]
    by_cases hij : i ≠ j <;> simp [hij] <;> ring
  have huCol0 : uCol 0 = -1 - (1 / 2 : ℝ) * B 0 0 := by
    have h := hstat (.inr ())
    dsimp [gradLmiH, dualObjVec] at h
    rw [smul_mul_assoc, trace_smul, trace_vecMulVec_stdBasis_mul, smul_eq_mul, hDTw_inr] at h
    linarith
  have hstat_ij : ∀ i j : Fin (N + 1), α i j = vRow i + uCol j + (W * B) i j := fun i j ↦ by
    have h := hstat (.inl (i, j))
    dsimp [gradLmiH, dualObjVec] at h
    rw [neg_mul, trace_neg, trace_symMatrix_vecMulVec_mul W hBSymm i j, hDTw_inl i j] at h
    linarith
  have huCol_eq : ∀ j : Fin (N + 1), uCol j = -vRow j - (W * B) j j := fun j ↦ by
    have hjj := hstat_ij j j
    have hα0 : α j j = 0 := by simp [α]
    linarith
  have hα_eq : ∀ i j : Fin (N + 1),
      α i j = vRow i - vRow j + (W * B) i j - (W * B) j j := fun i j ↦ by
    rw [hstat_ij i j, huCol_eq j]; ring
  have hv0_B00 : vRow 0 + (1 / 2 : ℝ) * B 0 0 = 1 := by
    have hw0 := sum_Iio_add_diag_eq_mul hW B 0 0
    have hI0 : (Finset.Iio (0 : Fin (N + 1))) = ∅ := by ext k; simp
    rw [hI0, Finset.sum_empty, zero_add] at hw0
    linarith [huCol0, huCol_eq 0, hw0]
  obtain ⟨p, hp⟩ := exists_gram_fin hB
  let z : Fin (N + 1) → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun i ↦ -∑ k ∈ Finset.Iio i, W i k • p k
  let F : Fin (N + 1) → ℝ := fun i ↦ vRow i + (1 / 2 : ℝ) * ‖p i‖ ^ 2
  have hp_inner : ∀ i j : Fin (N + 1), inner ℝ (p i) (p j) = B i j := fun i j ↦ by
    rw [← hp, Matrix.gram_apply]
  have hp_norm_sq : ∀ i : Fin (N + 1), ‖p i‖ ^ 2 = B i i := fun i ↦ by
    rw [← real_inner_self_eq_norm_sq, hp_inner]
  have hslack_fin : ∀ i j : Fin (N + 1),
      smoothInterpSlack 1 F p z i j = α i j := fun i j ↦ by
    have hiz : inner ℝ (p j) (z i) = B i j - (W * B) i j := by
      dsimp [z]
      rw [inner_neg_right, inner_sum]
      have hs : (∑ k ∈ Finset.Iio i, inner ℝ (p j) (W i k • p k)) =
          ∑ k ∈ Finset.Iio i, W i k * B k j :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [real_inner_smul_right, real_inner_comm (p k) (p j), hp_inner]
      rw [hs]; linarith [sum_Iio_add_diag_eq_mul hW B i j]
    have hjz : inner ℝ (p j) (z j) = B j j - (W * B) j j := by
      dsimp [z]
      rw [inner_neg_right, inner_sum]
      have hs : (∑ k ∈ Finset.Iio j, inner ℝ (p j) (W j k • p k)) =
          ∑ k ∈ Finset.Iio j, W j k * B k j :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [real_inner_smul_right, real_inner_comm (p k) (p j), hp_inner]
      rw [hs]; linarith [sum_Iio_add_diag_eq_mul hW B j j]
    rw [smoothInterpSlack_apply, mul_one, inner_sub_right, hiz, hjz,
      norm_sub_sq_real, hp_norm_sq, hp_norm_sq, hp_inner, hα_eq]
    dsimp [F]; rw [hp_norm_sq, hp_norm_sq]; ring
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ vRow Finset.univ_nonempty
  let fStar : ℝ := vRow iMin
  let yStar : EuclideanSpace ℝ (Fin (N + 1)) := z iMin - p iMin
  let F' : Fin (N + 1) → ℝ := fun i ↦ F i - fStar
  let P : Unit ⊕ Fin (N + 1) → EuclideanSpace ℝ (Fin (N + 1)) := fun
    | .inl () => -yStar
    | .inr k => p k
  let G' := Matrix.gram ℝ P
  have hfeas : IsGradPrimalPEPFeasible W F' G' := by
    rw [isGradPrimalPEPFeasible_def]
    refine ⟨?_, ?_, Matrix.posSemidef_gram ℝ P⟩
    · intro a b hab
      rw [pepSlack_gram_eq_smoothInterpSlack W F' P fStar yStar a b]
      let fVal : Option (Fin (N + 1)) → ℝ := fun q ↦ fStar + pepFunVal F' q
      let gVal : Option (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1)) := fun
        | none => 0
        | some k => P (.inr k)
      let xVal : Option (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1)) := fun
        | none => yStar
        | some k => yStar + P (.inl ()) - ∑ l ∈ Finset.Iio k, W k l • P (.inr l)
      have hx_some : ∀ k : Fin (N + 1), xVal (some k) = z k := fun k ↦ by
        dsimp [xVal, P, z]; abel
      have hf_some : ∀ k : Fin (N + 1), fVal (some k) = F k := fun k ↦ by
        simp [fVal, F']
      rcases a with _ | i <;> rcases b with _ | j
      · exact (hab rfl).elim
      · change 0 ≤ smoothInterpSlack 1 fVal gVal xVal none (some j)
        rw [smoothInterpSlack_apply, mul_one, hf_some j, hx_some j]
        dsimp [fVal, gVal, xVal, P, yStar, fStar]
        rw [pepFunVal_none, add_zero, zero_sub, norm_neg]
        have heq : vRow iMin - F j - inner ℝ (p j) (z iMin - p iMin - z j) -
              (1 / 2 : ℝ) * ‖p j‖ ^ 2 =
            smoothInterpSlack 1 F p z iMin j := by
          rw [smoothInterpSlack_apply, mul_one, norm_sub_sq_real,
            real_inner_comm (p j) (p iMin)]
          have hsub : z iMin - p iMin - z j = (z iMin - z j) - p iMin := by abel
          rw [hsub, inner_sub_right]; dsimp [F]; ring
        rw [heq, hslack_fin]; exact hα_nn iMin j
      · change 0 ≤ smoothInterpSlack 1 fVal gVal xVal (some i) none
        rw [smoothInterpSlack_apply, mul_one, hf_some i]
        dsimp [fVal, gVal, P, fStar, F]
        rw [pepFunVal_none, add_zero, sub_zero, inner_zero_left]
        linarith [hiMin i (Finset.mem_univ i)]
      · change 0 ≤ smoothInterpSlack 1 fVal gVal xVal (some i) (some j)
        have hss : smoothInterpSlack 1 fVal gVal xVal (some i) (some j) =
            smoothInterpSlack 1 F p z i j := by
          rw [smoothInterpSlack_apply, smoothInterpSlack_apply,
            hf_some i, hf_some j, hx_some i, hx_some j]
        rw [hss, hslack_fin]
        exact hα_nn i j
    · rw [pepSuboptNorm_apply]
      dsimp [F', F, fStar]
      rw [hp_norm_sq 0, hv0_B00]
      linarith [hvRow_nn iMin]
  have hH₀_tr : (gradLmiH₀ N * B).trace = -(1 / 2 : ℝ) * B (Fin.last N) (Fin.last N) := by
    dsimp [gradLmiH₀]
    rw [smul_mul_assoc, trace_smul, trace_vecMulVec_stdBasis_mul, smul_eq_mul]
  rw [dotProduct_zero, neg_zero, zero_sub, hH₀_tr] at hval
  refine ⟨F', G', hfeas, ?_⟩
  have hGN : G' (.inr (Fin.last N)) (.inr (Fin.last N)) = B (Fin.last N) (Fin.last N) := by
    dsimp [G', P]; exact hp_inner _ _
  rw [hGN]
  linarith

/-- **Proposition 4.2 (`prop:gradient-duality`)**: for any unit lower triangular method `W`, the
primal (`eq:ogmg-PEP-SDP`) and compact dual (`eq:ogmg-PEP-SDP-dual-clean`)
suboptimality-to-gradient PEPs have equal optimal value. -/
theorem gradPrimalPEPVal_eq_gradDualPEPVal {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    gradPrimalPEPVal W = gradDualPEPVal W := by
  refine le_antisymm (gradPrimalPEPVal_le_gradDualPEPVal hW) ?_
  have hbdd : BddBelow {r : ℝ | ∃ Λ, IsGradDualPEPFeasible W Λ r} :=
    ⟨0, fun _ ⟨_, hd⟩ ↦ hd.nonneg⟩
  obtain ⟨F', G', hFG', hge⟩ := exists_primal_of_grad_dual_bound hW (gradDualPEPVal W)
    fun Λ r hd ↦ by rw [gradDualPEPVal_def]; exact csInf_le hbdd ⟨Λ, hd⟩
  exact hge.trans (by
    rw [gradPrimalPEPVal_def]
    exact le_csSup (bddAbove_gradPrimalPEP W) ⟨(F', G'), hFG', rfl⟩)

/-- For `d ≥ N + 2` and unit lower triangular `W`, `worstCaseSuboptToGrad d W = gradDualPEPVal W`.
-/
theorem worstCaseSuboptToGrad_eq_gradDualPEPVal {N d : ℕ} (hd : N + 2 ≤ d)
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    worstCaseSuboptToGrad d W = gradDualPEPVal W :=
  (worstCaseSuboptToGrad_eq_gradPrimalPEPVal hd W).trans (gradPrimalPEPVal_eq_gradDualPEPVal hW)

end GradStrongDuality

/-! ### 3. Strictly positive dual infima, minimizing sequences, and minimax reformulations -/

section PositiveDualApproximation

private lemma scalarTopLeftBlock_dual_affine {N : ℕ}
    (W Λ₁ Λ₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r₁ r₂ a b : ℝ) (hab : a + b = 1) :
    scalarTopLeftBlock ((a * r₁ + b * r₂) / 2)
      ((1 / 2 : ℝ) • ((a • Λ₁ + b • Λ₂)ᵀ.mulVec (onesVec (Fin (N + 1)))))
      (-symMatrix ((a • Λ₁ + b • Λ₂)ᵀ * W) -
        (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) =
    a • scalarTopLeftBlock (r₁ / 2) ((1 / 2 : ℝ) • (Λ₁ᵀ.mulVec (onesVec (Fin (N + 1)))))
          (-symMatrix (Λ₁ᵀ * W) -
            (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) +
    b • scalarTopLeftBlock (r₂ / 2) ((1 / 2 : ℝ) • (Λ₂ᵀ.mulVec (onesVec (Fin (N + 1)))))
          (-symMatrix (Λ₂ᵀ * W) -
            (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) := by
  have hb' : b = 1 - a := by linarith
  ext x y
  rcases x with ⟨⟨⟩⟩ | i <;> rcases y with ⟨⟨⟩⟩ | j
  · simp; ring
  · simp [transpose_add, transpose_smul, add_mulVec, smul_mulVec]; ring
  · simp [transpose_add, transpose_smul, add_mulVec, smul_mulVec]; ring
  · simp only [scalarTopLeftBlock_inr_inr, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.neg_apply, transpose_add, transpose_smul, add_mul, smul_mul_assoc, symMatrix_apply,
      smul_eq_mul]
    rw [hb']; ring

/-- Convex-combination closure of `IsDistDualPEPFeasible W`. -/
theorem IsDistDualPEPFeasible.convex_combo {N : ℕ}
    {W Λ₁ Λ₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r₁ r₂ a b : ℝ}
    (h₁ : IsDistDualPEPFeasible W Λ₁ r₁) (h₂ : IsDistDualPEPFeasible W Λ₂ r₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsDistDualPEPFeasible W (a • Λ₁ + b • Λ₂) (a * r₁ + b * r₂) := by
  rw [isDistDualPEPFeasible_def] at h₁ h₂ ⊢
  refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₁.1 i j hij)) (mul_nonneg hb (h₂.1 i j hij))
  · rw [transpose_add, transpose_smul, transpose_smul, add_mulVec, smul_mulVec, smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [h₁.2.1 j, h₂.2.1 j]
  · rw [add_mulVec, smul_mulVec, smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ha₁ := mul_le_mul_of_nonneg_left (h₁.2.2.1 i) ha
    have hb₂ := mul_le_mul_of_nonneg_left (h₂.2.2.1 i) hb
    have hb' : b = 1 - a := by linarith
    have hsum : a * -stdBasis (Fin.last N) i + b * -stdBasis (Fin.last N) i =
        -stdBasis (Fin.last N) i := by rw [hb']; ring
    linarith
  · rw [scalarTopLeftBlock_dual_affine W Λ₁ Λ₂ r₁ r₂ a b hab]
    exact (h₁.2.2.2.smul ha).add (h₂.2.2.2.smul hb)

/-- Convex-combination closure of `IsGradDualPEPFeasible W`. -/
theorem IsGradDualPEPFeasible.convex_combo {N : ℕ}
    {W Λ₁ Λ₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r₁ r₂ a b : ℝ}
    (h₁ : IsGradDualPEPFeasible W Λ₁ r₁) (h₂ : IsGradDualPEPFeasible W Λ₂ r₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsGradDualPEPFeasible W (a • Λ₁ + b • Λ₂) (a * r₁ + b * r₂) := by
  rw [isGradDualPEPFeasible_def] at h₁ h₂ ⊢
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₁.1 i j hij)) (mul_nonneg hb (h₂.1 i j hij))
  · rw [add_mulVec, smul_mulVec, smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [h₁.2.1 i, h₂.2.1 i]
  · rw [transpose_add, transpose_smul, transpose_smul, add_mulVec, smul_mulVec, smul_mulVec,
      h₁.2.2.1, h₂.2.2.1]
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have hb' : b = 1 - a := by linarith
    have haff :
        -symMatrix ((a • Λ₁ + b • Λ₂)ᵀ * W) -
            ((a * r₁ + b * r₂) / 2) • vecMulVec (stdBasis 0) (stdBasis 0) -
            (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)) =
        a • (-symMatrix (Λ₁ᵀ * W) - (r₁ / 2) • vecMulVec (stdBasis 0) (stdBasis 0) -
              (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) +
        b • (-symMatrix (Λ₂ᵀ * W) - (r₂ / 2) • vecMulVec (stdBasis 0) (stdBasis 0) -
              (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
        transpose_add, transpose_smul, add_mul, smul_mul_assoc, symMatrix_apply, smul_eq_mul]
      rw [hb']; ring
    rw [haff]
    exact (h₁.2.2.2.smul ha).add (h₂.2.2.2.smul hb)

/-- Convex-combination closure of `IsLemniDualPEPFeasible W`. -/
theorem IsLemniDualPEPFeasible.convex_combo {N : ℕ}
    {W Λ₁ Λ₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r₁ r₂ a b : ℝ}
    (h₁ : IsLemniDualPEPFeasible W Λ₁ r₁) (h₂ : IsLemniDualPEPFeasible W Λ₂ r₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsLemniDualPEPFeasible W (a • Λ₁ + b • Λ₂) (a * r₁ + b * r₂) := by
  rw [isLemniDualPEPFeasible_def] at h₁ h₂ ⊢
  refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₁.1 i j hij)) (mul_nonneg hb (h₂.1 i j hij))
  · rw [transpose_add, transpose_smul, transpose_smul, add_mulVec, smul_mulVec, smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [h₁.2.1 j, h₂.2.1 j]
  · rw [add_mulVec, smul_mulVec, smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [h₁.2.2.1 i, h₂.2.2.1 i]
  · rw [scalarTopLeftBlock_dual_affine W Λ₁ Λ₂ r₁ r₂ a b hab]
    exact (h₁.2.2.2.smul ha).add (h₂.2.2.2.smul hb)

private lemma sInf_eq_sInf_pos_and_seq {α : Type*} [Add α] [SMul ℝ α] {Feas : α → ℝ → Prop}
    (hnn : ∀ Λ r, Feas Λ r → 0 ≤ r)
    (hpos : ∃ Λ₀ R₀, 0 < R₀ ∧ Feas Λ₀ R₀)
    (hconv : ∀ {Λ₁ Λ₂ r₁ r₂ a b}, Feas Λ₁ r₁ → Feas Λ₂ r₂ → 0 ≤ a → 0 ≤ b → a + b = 1 →
      Feas (a • Λ₁ + b • Λ₂) (a * r₁ + b * r₂)) :
    sInf {r : ℝ | ∃ Λ, Feas Λ r} = sInf {r : ℝ | 0 < r ∧ ∃ Λ, Feas Λ r} ∧
      ∃ (Λseq : ℕ → α) (rseq : ℕ → ℝ),
        (∀ k, 0 < rseq k ∧ Feas (Λseq k) (rseq k)) ∧
          Filter.Tendsto rseq Filter.atTop (nhds (sInf {r : ℝ | ∃ Λ, Feas Λ r})) := by
  obtain ⟨Λ₀, R₀, hR₀, hF₀⟩ := hpos
  let S : Set ℝ := {r : ℝ | ∃ Λ, Feas Λ r}
  let Spos : Set ℝ := {r : ℝ | 0 < r ∧ ∃ Λ, Feas Λ r}
  have hS_ne : S.Nonempty := ⟨R₀, Λ₀, hF₀⟩
  have hSpos_ne : Spos.Nonempty := ⟨R₀, hR₀, Λ₀, hF₀⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨Λ, hF⟩ ↦ hnn Λ _ hF⟩
  have hSpos_bdd : BddBelow Spos := ⟨0, fun _ h ↦ h.1.le⟩
  have happrox : ∀ ε > 0, ∃ Λ r, 0 < r ∧ Feas Λ r ∧ r < sInf S + ε := fun ε hε ↦ by
    have hlt : sInf S < sInf S + ε / 2 := by linarith
    obtain ⟨r₁, ⟨Λ₁, hF₁⟩, hr₁⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt
    let θ : ℝ := min (1 / 2) (ε / (4 * R₀))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
    have hθR : θ * R₀ ≤ ε / 4 := by
      have hle : θ ≤ ε / (4 * R₀) := min_le_right _ _
      calc
        θ * R₀ ≤ (ε / (4 * R₀)) * R₀ := mul_le_mul_of_nonneg_right hle hR₀.le
        _ = ε / 4 := by field_simp [hR₀.ne']
    have hr₁_nn : 0 ≤ r₁ := hnn Λ₁ r₁ hF₁
    refine ⟨(1 - θ) • Λ₁ + θ • Λ₀, (1 - θ) * r₁ + θ * R₀, ?_,
      hconv hF₁ hF₀ (by linarith) hθ_pos.le (by ring), ?_⟩
    · nlinarith [mul_pos hθ_pos hR₀]
    · have hsub : (1 - θ) * r₁ + θ * R₀ ≤ r₁ + θ * R₀ := by nlinarith
      linarith
  have heq : sInf S = sInf Spos := by
    refine le_antisymm (csInf_le_csInf hS_bdd hSpos_ne fun _ h ↦ h.2) ?_
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨Λ, r, hr_pos, hF, hr_lt⟩ := happrox ε hε
    exact (csInf_le hSpos_bdd ⟨hr_pos, Λ, hF⟩).trans_lt hr_lt
  refine ⟨heq, ?_⟩
  have hex : ∀ k : ℕ, ∃ p : α × ℝ,
      0 < p.2 ∧ Feas p.1 p.2 ∧ sInf S ≤ p.2 ∧ p.2 < sInf S + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨Λ, r, hr_pos, hF, hr_lt⟩ := happrox (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨(Λ, r), hr_pos, hF, csInf_le hS_bdd ⟨Λ, hF⟩, hr_lt⟩
  choose p hp using hex
  refine ⟨fun k ↦ (p k).1, fun k ↦ (p k).2, fun k ↦ ⟨(hp k).1, (hp k).2.1⟩, ?_⟩
  have hupper : Filter.Tendsto (fun k : ℕ ↦ sInf S + 1 / ((k : ℝ) + 1)) Filter.atTop
      (nhds (sInf S)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun k ↦ (hp k).2.2.1) (fun k ↦ (hp k).2.2.2.le)

private lemma sInf_image_eq_sInf_exists_pos {N : ℕ}
    {WC : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ → ℝ}
    {Feas :
      Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ → ℝ → Prop}
    (hWC : ∀ W ∈ fixedStepMethods N, WC W = sInf {r : ℝ | 0 < r ∧ ∃ Λ, Feas W Λ r})
    (hne : ∀ W ∈ fixedStepMethods N, {r : ℝ | 0 < r ∧ ∃ Λ, Feas W Λ r}.Nonempty) :
    sInf (WC '' fixedStepMethods N) =
      sInf {r : ℝ | 0 < r ∧ ∃ W ∈ fixedStepMethods N, ∃ Λ, Feas W Λ r} := by
  let U : Set ℝ := {r : ℝ | 0 < r ∧ ∃ W ∈ fixedStepMethods N, ∃ Λ, Feas W Λ r}
  have hU_bdd : BddBelow U := ⟨0, fun _ h ↦ h.1.le⟩
  obtain ⟨r₁, hr₁⟩ := hne 1 (mem_fixedStepMethods_iff.mpr isUnitLowerTriangular_one)
  have hU_ne : U.Nonempty := ⟨r₁, hr₁.1, 1, mem_fixedStepMethods_iff.mpr isUnitLowerTriangular_one,
    hr₁.2⟩
  have himg_bdd : BddBelow (WC '' fixedStepMethods N) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨W, hW, rfl⟩
    rw [hWC W hW]
    exact le_csInf (hne W hW) fun _ h ↦ h.1.le
  refine le_antisymm ?_ ?_
  · refine le_csInf hU_ne ?_
    rintro r ⟨hr_pos, W, hW, Λ, hF⟩
    refine (csInf_le himg_bdd ⟨W, hW, rfl⟩).trans ?_
    rw [hWC W hW]
    exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hr_pos, Λ, hF⟩
  · refine le_csInf ((nonempty_fixedStepMethods N).image WC) ?_
    rintro _ ⟨W, hW, rfl⟩
    rw [hWC W hW]
    exact csInf_le_csInf hU_bdd (hne W hW) fun r hr ↦ ⟨hr.1, W, hW, hr.2⟩

/-- For unit lower triangular `W`, `distDualPEPVal W` equals the infimum over strictly positive
`r > 0`. -/
theorem distDualPEPVal_eq_sInf_pos {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    distDualPEPVal W = sInf {r : ℝ | 0 < r ∧ ∃ Λ, IsDistDualPEPFeasible W Λ r} := by
  rw [distDualPEPVal_def]
  obtain ⟨t, _, R, hR, h1, h2, h3, hpd⟩ := exists_distance_dual_posDef_certificate hW
  exact (sInf_eq_sInf_pos_and_seq (fun _ _ h ↦ h.nonneg)
    ⟨distanceDualMultiplier W t, R, hR,
      (isDistDualPEPFeasible_def W _ _).mpr ⟨h1, h2, h3, hpd.posSemidef⟩⟩
    fun h₁ h₂ ha hb hab ↦ h₁.convex_combo h₂ ha hb hab).1

/-- Existence of a strictly positive (`0 < r_k`) dual-feasible minimizing sequence converging to
`distDualPEPVal W`. -/
theorem exists_pos_distDualPEPFeasible_seq {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    ∃ (Λseq : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (rseq : ℕ → ℝ),
      (∀ k, 0 < rseq k ∧ IsDistDualPEPFeasible W (Λseq k) (rseq k)) ∧
        Filter.Tendsto rseq Filter.atTop (nhds (distDualPEPVal W)) := by
  rw [distDualPEPVal_def]
  obtain ⟨t, _, R, hR, h1, h2, h3, hpd⟩ := exists_distance_dual_posDef_certificate hW
  exact (sInf_eq_sInf_pos_and_seq (fun _ _ h ↦ h.nonneg)
    ⟨distanceDualMultiplier W t, R, hR,
      (isDistDualPEPFeasible_def W _ _).mpr ⟨h1, h2, h3, hpd.posSemidef⟩⟩
    fun h₁ h₂ ha hb hab ↦ h₁.convex_combo h₂ ha hb hab).2

/-- For unit lower triangular `W`, `gradDualPEPVal W` equals the infimum over strictly positive
`r > 0`. -/
theorem gradDualPEPVal_eq_sInf_pos {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    gradDualPEPVal W = sInf {r : ℝ | 0 < r ∧ ∃ Λ, IsGradDualPEPFeasible W Λ r} := by
  rw [gradDualPEPVal_def]
  obtain ⟨t, _, hR, h1, h2, h3, hpd⟩ := exists_gradient_dual_posDef_certificate hW
  exact (sInf_eq_sInf_pos_and_seq (fun _ _ h ↦ h.nonneg)
    ⟨gradientDualMultiplier W t, 2 * t * coerciveHeadWeight W, hR,
      (isGradDualPEPFeasible_def W _ _).mpr ⟨h1, h2, h3, hpd.posSemidef⟩⟩
    fun h₁ h₂ ha hb hab ↦ h₁.convex_combo h₂ ha hb hab).1

/-- Existence of a strictly positive (`0 < r_k`) dual-feasible minimizing sequence converging to
`gradDualPEPVal W`. -/
theorem exists_pos_gradDualPEPFeasible_seq {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    ∃ (Λseq : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (rseq : ℕ → ℝ),
      (∀ k, 0 < rseq k ∧ IsGradDualPEPFeasible W (Λseq k) (rseq k)) ∧
        Filter.Tendsto rseq Filter.atTop (nhds (gradDualPEPVal W)) := by
  rw [gradDualPEPVal_def]
  obtain ⟨t, _, hR, h1, h2, h3, hpd⟩ := exists_gradient_dual_posDef_certificate hW
  exact (sInf_eq_sInf_pos_and_seq (fun _ _ h ↦ h.nonneg)
    ⟨gradientDualMultiplier W t, 2 * t * coerciveHeadWeight W, hR,
      (isGradDualPEPFeasible_def W _ _).mpr ⟨h1, h2, h3, hpd.posSemidef⟩⟩
    fun h₁ h₂ ha hb hab ↦ h₁.convex_combo h₂ ha hb hab).2

/-- For unit lower triangular `W`, `lemniDualPEPVal W` equals the infimum over strictly positive
`r > 0`. -/
theorem lemniDualPEPVal_eq_sInf_pos {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    lemniDualPEPVal W = sInf {r : ℝ | 0 < r ∧ ∃ Λ, IsLemniDualPEPFeasible W Λ r} := by
  rw [lemniDualPEPVal_def]
  obtain ⟨t, _, R, hR, h1, h2, h3, hpd⟩ := exists_lemni_dual_posDef_certificate hW
  exact (sInf_eq_sInf_pos_and_seq (fun _ _ h ↦ h.nonneg)
    ⟨lemniDualMultiplier W t, R, hR,
      (isLemniDualPEPFeasible_def W _ _).mpr ⟨h1, h2, h3, hpd.posSemidef⟩⟩
    fun h₁ h₂ ha hb hab ↦ h₁.convex_combo h₂ ha hb hab).1

/-- Existence of a strictly positive (`0 < r_k`) dual-feasible minimizing sequence converging to
`lemniDualPEPVal W`. -/
theorem exists_pos_lemniDualPEPFeasible_seq {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    ∃ (Λseq : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (rseq : ℕ → ℝ),
      (∀ k, 0 < rseq k ∧ IsLemniDualPEPFeasible W (Λseq k) (rseq k)) ∧
        Filter.Tendsto rseq Filter.atTop (nhds (lemniDualPEPVal W)) := by
  rw [lemniDualPEPVal_def]
  obtain ⟨t, _, R, hR, h1, h2, h3, hpd⟩ := exists_lemni_dual_posDef_certificate hW
  exact (sInf_eq_sInf_pos_and_seq (fun _ _ h ↦ h.nonneg)
    ⟨lemniDualMultiplier W t, R, hR,
      (isLemniDualPEPFeasible_def W _ _).mpr ⟨h1, h2, h3, hpd.posSemidef⟩⟩
    fun h₁ h₂ ha hb hab ↦ h₁.convex_combo h₂ ha hb hab).2

/-- Joint dual-PEP minimax design reformulation (`eq:disttosubopt-form2`) for `N + 2 ≤ d`:
`minimaxDistToSubopt N d` equals the infimum of `r > 0` over all unit lower triangular `W` and
feasible `Λ`. -/
theorem minimaxDistToSubopt_eq_sInf_dual {N d : ℕ} (hd : N + 2 ≤ d) :
    minimaxDistToSubopt N d =
      sInf {r : ℝ | 0 < r ∧ ∃ W ∈ fixedStepMethods N, ∃ Λ, IsDistDualPEPFeasible W Λ r} := by
  rw [minimaxDistToSubopt_def]
  refine sInf_image_eq_sInf_exists_pos
    (fun W hW ↦ by
      rw [mem_fixedStepMethods_iff] at hW
      exact (worstCaseDistToSubopt_eq_distDualPEPVal hd hW).trans (distDualPEPVal_eq_sInf_pos hW))
    fun W hW ↦ ?_
  rw [mem_fixedStepMethods_iff] at hW
  obtain ⟨t, _, R, hR, h1, h2, h3, hpd⟩ := exists_distance_dual_posDef_certificate hW
  exact ⟨R, hR, distanceDualMultiplier W t,
    (isDistDualPEPFeasible_def W _ _).mpr ⟨h1, h2, h3, hpd.posSemidef⟩⟩

/-- Joint dual-PEP minimax design reformulation for suboptimality-to-gradient (`N + 2 ≤ d`):
`minimaxSuboptToGrad N d` equals the infimum of `r > 0` over all unit lower triangular `W` and
feasible `Λ`. -/
theorem minimaxSuboptToGrad_eq_sInf_dual {N d : ℕ} (hd : N + 2 ≤ d) :
    minimaxSuboptToGrad N d =
      sInf {r : ℝ | 0 < r ∧ ∃ W ∈ fixedStepMethods N, ∃ Λ, IsGradDualPEPFeasible W Λ r} := by
  rw [minimaxSuboptToGrad_def]
  refine sInf_image_eq_sInf_exists_pos
    (fun W hW ↦ by
      rw [mem_fixedStepMethods_iff] at hW
      exact (worstCaseSuboptToGrad_eq_gradDualPEPVal hd hW).trans (gradDualPEPVal_eq_sInf_pos hW))
    fun W hW ↦ ?_
  rw [mem_fixedStepMethods_iff] at hW
  obtain ⟨t, _, hR, h1, h2, h3, hpd⟩ := exists_gradient_dual_posDef_certificate hW
  exact ⟨2 * t * coerciveHeadWeight W, hR, gradientDualMultiplier W t,
    (isGradDualPEPFeasible_def W _ _).mpr ⟨h1, h2, h3, hpd.posSemidef⟩⟩

/-- Joint dual-PEP minimax design reformulation for distance-to-gradient (`N + 2 ≤ d`):
`minimaxDistToGrad N d` equals the infimum of `r > 0` over all unit lower triangular `W` and
feasible `Λ`. -/
theorem minimaxDistToGrad_eq_sInf_dual {N d : ℕ} (hd : N + 2 ≤ d) :
    minimaxDistToGrad N d =
      sInf {r : ℝ | 0 < r ∧ ∃ W ∈ fixedStepMethods N, ∃ Λ, IsLemniDualPEPFeasible W Λ r} := by
  rw [minimaxDistToGrad_def]
  refine sInf_image_eq_sInf_exists_pos
    (fun W hW ↦ by
      rw [mem_fixedStepMethods_iff] at hW
      exact (worstCaseDistToGrad_eq_lemniDualPEPVal hd hW).trans (lemniDualPEPVal_eq_sInf_pos hW))
    fun W hW ↦ ?_
  rw [mem_fixedStepMethods_iff] at hW
  obtain ⟨t, _, R, hR, h1, h2, h3, hpd⟩ := exists_lemni_dual_posDef_certificate hW
  exact ⟨R, hR, lemniDualMultiplier W t,
    (isLemniDualPEPFeasible_def W _ _).mpr ⟨h1, h2, h3, hpd.posSemidef⟩⟩

end PositiveDualApproximation

end Papers.arxiv_2609_07671

