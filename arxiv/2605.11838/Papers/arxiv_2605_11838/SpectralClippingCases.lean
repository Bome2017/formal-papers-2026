module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Yukhimchuk, Mladen Kolar, Martin
   Takáč, Sayantan Choudhury, "Gradient Clipping Beyond Vector Norms: A Spectral Approach for
   Matrix-Valued Parameters", arXiv:2605.11838 (v1), https://arxiv.org/abs/2605.11838v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2605_11838.SpectralClipping
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Truncated-SVD Clipping, Vector-Norm Special Case, and Matrix Separation Witnesses

This module complements `Papers.arxiv-2605.11838.SpectralClipping` with rank-`r` truncated-SVD
spectral clipping (Algorithm 2), classical Euclidean gradient-norm clipping as the `d × 1` special
case (Section 2.3), and a concrete `2 × 2` separation witness distinguishing spectral clipping from
Frobenius closed-ball projection.

## Main declarations

* `Papers.arxiv_2605_11838.spectralClipTruncated`: rank-`r` truncated-SVD spectral clipping
  (Algorithm 2) built on `Matrix.truncatedSVD`, with singular-vector action
  (`toEuclideanLin_spectralClipTruncated_rightSingularBasis`) and exact agreement with
  `spectralClip` whenever `σᵣ(A) ≤ τ`
  (`spectralClipTruncated_eq_spectralClip_of_singularValues_le`).
* `Papers.arxiv_2605_11838.vecToColMatrix`, `Papers.arxiv_2605_11838.colMatrixToVec`,
  `Papers.arxiv_2605_11838.vecNormClip`: Euclidean vector-norm clipping via
  `TauCeti.projClosedBall` and its exact recovery from `d × 1` spectral clipping
  (`spectralClip_vecToColMatrix`).
* `Papers.arxiv_2605_11838.spectralClip_diagonal_fin_two`: concrete `2 × 2` non-vacuity and
  separation witness.

## Source correspondence

Read against `neurips26_submission.tex` (`arXiv:2605.11838v1`):

* `\label{eq:sgd_clip}`: `vecNormClip`, `vecNormClip_eq_projClosedBall`.
* `\label{sec:gradientnorm_clip}`: `vecToColMatrix`, `colMatrixToVec`,
  `spectralClip_vecToColMatrix`, `colMatrixToVec_spectralClip_vecToColMatrix`.
* `\label{sec:spectral_clipping_power_iteration}`, `\label{alg:spectral_clipping_rsvd}`:
  `spectralClipTruncated`, `toEuclideanLin_spectralClipTruncated_rightSingularBasis`,
  `spectralClipTruncated_eq_spectralClip_of_singularValues_le`.

## Formalization Notes

None in this module; all truncated-SVD and special-case claims hold as stated.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_11838

open Matrix (toEuclideanLin)
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Truncated-SVD Spectral Clipping (Algorithm 2) -/

section TruncatedSVDClipping

/-- Rank-`r` truncated-SVD spectral clipping (Algorithm 2): subtracts the rank-`r` excess
singular-value component `A.truncatedSVD r - spectralClip τ (A.truncatedSVD r)` from `A`,
clamping only the top `r` singular values while leaving all remaining components untouched. -/
def spectralClipTruncated {m n : ℕ} (τ : ℝ) (r : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  A - (A.truncatedSVD r - spectralClip τ (A.truncatedSVD r))

/-- Definitional formula for `spectralClipTruncated`. -/
theorem spectralClipTruncated_def {m n : ℕ} (τ : ℝ) (r : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralClipTruncated τ r A =
      A - (A.truncatedSVD r - spectralClip τ (A.truncatedSVD r)) := by rfl

/-- At truncation rank `r = 0`, no singular values are clipped. -/
@[simp, grind =]
theorem spectralClipTruncated_zero_rank {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralClipTruncated τ 0 A = A := by
  rw [spectralClipTruncated_def, Matrix.truncatedSVD_zero, spectralClip_zero_matrix hτ,
    sub_zero, sub_zero]

private lemma finrank_euclidean_fin (k : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by
  rw [finrank_euclideanSpace, Fintype.card_fin]

private lemma min_le_finrank_left (m n r : ℕ) :
    min r (min m n) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
  rw [finrank_euclidean_fin m]
  exact (min_le_right r _).trans (min_le_left m n)

private lemma min_le_finrank_right (m n r : ℕ) :
    min r (min m n) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [finrank_euclidean_fin n]
  exact (min_le_right r _).trans (min_le_right m n)

private def truncatedSVDFactors {m n : ℕ} (r : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (w : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ
      (EuclideanSpace ℝ (Fin m))) : Matrix.CompactSVD m n (min r (min m n)) :=
  { U := Matrix.of fun i k ↦ w (Fin.castLE (min_le_finrank_left m n r) k) i
    s := fun k ↦ (toEuclideanLin A).singularValues k.1
    V := Matrix.of fun j k ↦
      A.toEuclideanLin.rightSingularBasis (Fin.castLE (min_le_finrank_right m n r) k) j }

private def compactSVDClampLocal {m n r : ℕ} (τ : ℝ)
    (D : Matrix.CompactSVD m n r) : Matrix.CompactSVD m n r :=
  ⟨D.U, fun i ↦ clampThreshold τ (D.s i), D.V⟩

private lemma toEuclideanLin_compactSVDClampLocal_apply {m n r : ℕ} (τ : ℝ)
    (D : Matrix.CompactSVD m n r) (x : EuclideanSpace ℝ (Fin n)) :
    (compactSVDClampLocal τ D).eval.toEuclideanLin x =
      ∑ k : Fin r,
        (clampThreshold τ (D.s k) *
          ⟪(WithLp.toLp 2 fun j ↦ D.V j k : EuclideanSpace ℝ (Fin n)), x⟫_ℝ) •
        (WithLp.toLp 2 fun i ↦ D.U i k : EuclideanSpace ℝ (Fin m)) := by
  rw [(compactSVDClampLocal τ D).eval_eq_sum_vecMulVec, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, toEuclideanLin_vecMulVec_apply, smul_smul]
  rfl

private lemma truncatedSVD_isCompactSVD {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ
      (EuclideanSpace ℝ (Fin m)))
    (hw : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))
      (j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))),
      (i : ℕ) = (j : ℕ) → (toEuclideanLin A).singularValues i ≠ 0 →
      w j = A.toEuclideanLin.leftSingularVector i) :
    (truncatedSVDFactors r A w).IsCompactSVD (A.truncatedSVD r) := by
  let D := truncatedSVDFactors r A w
  have hm := finrank_euclidean_fin m
  have hn := finrank_euclidean_fin n
  have hU : D.U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hwb := orthonormal_iff_ite.mp w.orthonormal
      (Fin.castLE (min_le_finrank_left m n r) a)
      (Fin.castLE (min_le_finrank_left m n r) b)
    have hab : Fin.castLE (min_le_finrank_left m n r) a =
        Fin.castLE (min_le_finrank_left m n r) b ↔ a = b := by
      simp [Fin.ext_iff]
    simpa [D, truncatedSVDFactors, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hab, mul_comm] using hwb
  have hV : D.V.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hvb := orthonormal_iff_ite.mp A.toEuclideanLin.rightSingularBasis.orthonormal
      (Fin.castLE (min_le_finrank_right m n r) a)
      (Fin.castLE (min_le_finrank_right m n r) b)
    have hab : Fin.castLE (min_le_finrank_right m n r) a =
        Fin.castLE (min_le_finrank_right m n r) b ↔ a = b := by
      simp [Fin.ext_iff]
    simpa [D, truncatedSVDFactors, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hab, mul_comm] using hvb
  have hA : A.truncatedSVD r = D.eval := by
    refine toEuclideanLin.injective ?_
    refine A.toEuclideanLin.rightSingularBasis.toBasis.ext fun l ↦ ?_
    rw [OrthonormalBasis.coe_toBasis,
      PaperLib.Matrix.toEuclideanLin_truncatedSVD_rightSingularBasis A r l]
    have hDeval : D.eval.toEuclideanLin (A.toEuclideanLin.rightSingularBasis l) =
        ∑ k : Fin (min r (min m n)),
          (D.s k * ⟪(WithLp.toLp 2 fun j ↦ D.V j k : EuclideanSpace ℝ (Fin n)),
            A.toEuclideanLin.rightSingularBasis l⟫_ℝ) •
          (WithLp.toLp 2 fun i ↦ D.U i k : EuclideanSpace ℝ (Fin m)) := by
      rw [D.eval_eq_sum_vecMulVec, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_vecMulVec_apply, smul_smul]
    rw [hDeval]
    have hbasis_inner : ∀ k : Fin (min r (min m n)),
        ⟪(WithLp.toLp 2 fun j ↦ D.V j k : EuclideanSpace ℝ (Fin n)),
          A.toEuclideanLin.rightSingularBasis l⟫_ℝ =
          if (k : ℕ) = l then 1 else 0 := by
      intro k
      have heq_v : (WithLp.toLp 2 fun j ↦ D.V j k : EuclideanSpace ℝ (Fin n)) =
          A.toEuclideanLin.rightSingularBasis (Fin.castLE (min_le_finrank_right m n r) k) := by
        ext j; rfl
      rw [heq_v, orthonormal_iff_ite.mp A.toEuclideanLin.rightSingularBasis.orthonormal]
      simp [Fin.ext_iff]
    simp_rw [hbasis_inner]
    by_cases hl : (l : ℕ) < min r (min m n)
    · have hl_r : (l : ℕ) < r := lt_of_lt_of_le hl (min_le_left _ _)
      simp only [hl_r, ↓reduceIte, LinearMap.apply_rightSingularBasis]
      rw [Finset.sum_eq_single ⟨l.1, hl⟩]
      · simp only [↓reduceIte, mul_one, D, truncatedSVDFactors, Matrix.of_apply]
        have heq_w : (WithLp.toLp 2 fun i ↦
            w (Fin.castLE (min_le_finrank_left m n r) ⟨l.1, hl⟩) i : EuclideanSpace ℝ (Fin m)) =
            w (Fin.castLE (min_le_finrank_left m n r) ⟨l.1, hl⟩) := by
          ext i; rfl
        rw [heq_w]
        by_cases hsig : (toEuclideanLin A).singularValues l = 0
        · simp [hsig]
        · rw [hw l (Fin.castLE (min_le_finrank_left m n r) ⟨l.1, hl⟩) rfl hsig]
          simp [RCLike.ofReal_real_eq_id]
      · intro k _ hkl
        have hkne : (k : ℕ) ≠ l := fun h ↦ hkl (Fin.ext h)
        simp [hkne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hsum_zero : ∑ k : Fin (min r (min m n)),
          (D.s k * (if (k : ℕ) = l then (1 : ℝ) else 0)) •
          (WithLp.toLp 2 fun i ↦ D.U i k : EuclideanSpace ℝ (Fin m)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hkne : (k : ℕ) ≠ l := fun h ↦ hl (h ▸ k.2)
        simp [hkne]
      rw [hsum_zero]
      split_ifs with hl_r
      · have hl_min : min m n ≤ (l : ℕ) := by
          have : ¬ ((l : ℕ) < min r (min m n)) := hl
          omega
        rcases min_le_iff.mp hl_min with hml | hnl
        · rw [LinearMap.apply_rightSingularBasis,
            LinearMap.singularValues_of_finrank_le_right A.toEuclideanLin (hm.trans_le hml)]
          simp
        · exact absurd l.2 (not_lt.mpr (hn.trans_le hnl))
      · rfl
  exact ⟨hU, hV, fun k ↦ LinearMap.singularValues_nonneg _ _, hA⟩

/-- Action of rank-`r` truncated-SVD spectral clipping (Algorithm 2) on every right singular vector
of `A`: singular values at index `i < r` are clamped at `τ`, while indices `r ≤ i` remain
unchanged. -/
theorem toEuclideanLin_spectralClipTruncated_rightSingularBasis {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (r : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    (spectralClipTruncated τ r A).toEuclideanLin (A.toEuclideanLin.rightSingularBasis i) =
      (if (i : ℕ) < r then clampThreshold τ ((toEuclideanLin A).singularValues i)
        else (toEuclideanLin A).singularValues i) •
        A.toEuclideanLin.leftSingularVector i := by
  obtain ⟨w, hw⟩ := A.toEuclideanLin.exists_orthonormalBasis_apply_eq_leftSingularVector
  have hD := truncatedSVD_isCompactSVD (r := r) A w hw
  let D := truncatedSVDFactors r A w
  have hclip_eq : spectralClip τ (A.truncatedSVD r) = (compactSVDClampLocal τ D).eval := by
    simpa [compactSVDClampLocal] using (spectralClip_eq_of_isCompactSVD hτ hD).symm
  have hm := finrank_euclidean_fin m
  have hn := finrank_euclidean_fin n
  have hclip_act : (spectralClip τ (A.truncatedSVD r)).toEuclideanLin
      (A.toEuclideanLin.rightSingularBasis i) =
      if (i : ℕ) < r then
        clampThreshold τ ((toEuclideanLin A).singularValues i) •
          A.toEuclideanLin.leftSingularVector i
      else 0 := by
    rw [hclip_eq, toEuclideanLin_compactSVDClampLocal_apply]
    have hbasis_inner : ∀ k : Fin (min r (min m n)),
        ⟪(WithLp.toLp 2 fun j ↦ D.V j k : EuclideanSpace ℝ (Fin n)),
          A.toEuclideanLin.rightSingularBasis i⟫_ℝ =
          if (k : ℕ) = i then 1 else 0 := by
      intro k
      have heq_v : (WithLp.toLp 2 fun j ↦ D.V j k : EuclideanSpace ℝ (Fin n)) =
          A.toEuclideanLin.rightSingularBasis (Fin.castLE (min_le_finrank_right m n r) k) := by
        ext j; rfl
      rw [heq_v, orthonormal_iff_ite.mp A.toEuclideanLin.rightSingularBasis.orthonormal]
      simp [Fin.ext_iff]
    simp_rw [hbasis_inner]
    by_cases hi0 : (i : ℕ) < min r (min m n)
    · have hi_r : (i : ℕ) < r := lt_of_lt_of_le hi0 (min_le_left _ _)
      simp only [hi_r, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨i.1, hi0⟩]
      · simp only [↓reduceIte, mul_one, D, truncatedSVDFactors, Matrix.of_apply]
        have heq_w : (WithLp.toLp 2 fun row ↦
            w (Fin.castLE (min_le_finrank_left m n r) ⟨i.1, hi0⟩) row :
            EuclideanSpace ℝ (Fin m)) =
            w (Fin.castLE (min_le_finrank_left m n r) ⟨i.1, hi0⟩) := by
          ext row; rfl
        rw [heq_w]
        by_cases hsig : (toEuclideanLin A).singularValues i = 0
        · simp [hsig, min_eq_left hτ]
        · rw [hw i (Fin.castLE (min_le_finrank_left m n r) ⟨i.1, hi0⟩) rfl hsig]
      · intro k _ hki
        have hkne : (k : ℕ) ≠ i := fun h ↦ hki (Fin.ext h)
        simp [hkne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hsum_zero : ∑ k : Fin (min r (min m n)),
          (clampThreshold τ (D.s k) * (if (k : ℕ) = i then (1 : ℝ) else 0)) •
          (WithLp.toLp 2 fun row ↦ D.U row k : EuclideanSpace ℝ (Fin m)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hkne : (k : ℕ) ≠ i := fun h ↦ hi0 (h ▸ k.2)
        simp [hkne]
      rw [hsum_zero]
      split_ifs with hi_r
      · have hi_min : min m n ≤ (i : ℕ) := by
          have : ¬ ((i : ℕ) < min r (min m n)) := hi0
          omega
        rcases min_le_iff.mp hi_min with hmi | hni
        · have hsig0 :=
            LinearMap.singularValues_of_finrank_le_right A.toEuclideanLin (hm.trans_le hmi)
          simp [hsig0, min_eq_left hτ]
        · exact absurd i.2 (not_lt.mpr (hn.trans_le hni))
      · rfl
  rw [spectralClipTruncated_def, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    PaperLib.Matrix.toEuclideanLin_truncatedSVD_rightSingularBasis, hclip_act,
    LinearMap.apply_rightSingularBasis]
  split_ifs with hi_r
  · simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact sub_sub_cancel _ _
  · simp

/-- Exact equivalence between truncated-SVD clipping (Algorithm 2) and full spectral clipping
when all omitted singular values satisfy `(toEuclideanLin A).singularValues r ≤ τ` (which holds
automatically whenever `min m n ≤ r`). -/
theorem spectralClipTruncated_eq_spectralClip_of_singularValues_le {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hr : (toEuclideanLin A).singularValues r ≤ τ) :
    spectralClipTruncated τ r A = spectralClip τ A := by
  have hrank : A.rank ≤ min m n := by
    rw [le_min_iff]
    exact ⟨by simpa only [Fintype.card_fin] using A.rank_le_card_height,
      by simpa only [Fintype.card_fin] using A.rank_le_card_width⟩
  have hfull : spectralClipTruncated τ (min m n) A = spectralClip τ A := by
    rw [spectralClipTruncated_def, PaperLib.Matrix.truncatedSVD_eq_self_of_rank_le hrank,
      sub_sub_cancel]
  rw [← hfull]
  refine toEuclideanLin.injective ?_
  refine A.toEuclideanLin.rightSingularBasis.toBasis.ext fun i ↦ ?_
  rw [OrthonormalBasis.coe_toBasis,
    toEuclideanLin_spectralClipTruncated_rightSingularBasis hτ r A i,
    toEuclideanLin_spectralClipTruncated_rightSingularBasis hτ (min m n) A i]
  have hm := finrank_euclidean_fin m
  have hn := finrank_euclidean_fin n
  by_cases hir : (i : ℕ) < r <;> by_cases himin : (i : ℕ) < min m n
  · simp [hir, himin]
  · have hsig0 : (toEuclideanLin A).singularValues i = 0 := by
      have hi_le : min m n ≤ (i : ℕ) := not_lt.mp himin
      rcases min_le_iff.mp hi_le with hmi | hni
      · exact LinearMap.singularValues_of_finrank_le_right A.toEuclideanLin (hm.trans_le hmi)
      · exact absurd i.2 (not_lt.mpr (hn.trans_le hni))
    simp [hir, himin, hsig0, clampThreshold_eq_min, min_eq_left hτ]
  · have hle : (toEuclideanLin A).singularValues i ≤ τ :=
      (LinearMap.singularValues_antitone _ (not_lt.mp hir)).trans hr
    simp [hir, himin, clampThreshold_eq_min, min_eq_left hle]
  · simp [hir, himin]

end TruncatedSVDClipping

/-! ### 2. Vector Gradient Norm Clipping as a Special Case (Section 2.3) -/

section NormClippingSpecialCase

/-- Embed a Euclidean vector `g : EuclideanSpace ℝ (Fin d)` as a `d × 1` column matrix. -/
def vecToColMatrix {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ g i

/-- Extract the Euclidean vector from a `d × 1` column matrix. -/
def colMatrixToVec {d : ℕ} (M : Matrix (Fin d) (Fin 1) ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ M i 0

/-- Definitional expansion of `vecToColMatrix`. -/
theorem vecToColMatrix_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    vecToColMatrix g = Matrix.of fun i _ ↦ g i := by rfl

@[simp, grind =]
theorem vecToColMatrix_apply {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) (j : Fin 1) :
    vecToColMatrix g i j = g i := by rfl

/-- Definitional expansion of `colMatrixToVec`. -/
theorem colMatrixToVec_def {d : ℕ} (M : Matrix (Fin d) (Fin 1) ℝ) :
    colMatrixToVec M = WithLp.toLp 2 fun i ↦ M i 0 := by rfl

@[simp, grind =]
theorem colMatrixToVec_apply {d : ℕ} (M : Matrix (Fin d) (Fin 1) ℝ) (i : Fin d) :
    colMatrixToVec M i = M i 0 := by rfl

@[simp, grind =]
theorem colMatrixToVec_vecToColMatrix {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    colMatrixToVec (vecToColMatrix g) = g := by
  ext i; rfl

@[simp, grind =]
theorem vecToColMatrix_colMatrixToVec {d : ℕ} (M : Matrix (Fin d) (Fin 1) ℝ) :
    vecToColMatrix (colMatrixToVec M) = M := by
  ext i j
  rw [Fin.eq_zero j]
  rfl

/-- Frobenius norm of `vecToColMatrix g` coincides with Euclidean norm `‖g‖`. -/
@[simp, grind =]
theorem frobenius_norm_vecToColMatrix {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    ‖vecToColMatrix g‖ = ‖g‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq_entries, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Standard vector gradient norm clipping `min (1, τ / ‖g‖) • g`. -/
def vecNormClip {d : ℕ} (τ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  min 1 (τ / ‖g‖) • g

/-- Definitional formula for `vecNormClip`. -/
theorem vecNormClip_def {d : ℕ} (τ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    vecNormClip τ g = min 1 (τ / ‖g‖) • g := by rfl

@[simp, grind =]
theorem vecNormClip_zero {d : ℕ} (τ : ℝ) :
    vecNormClip τ (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [vecNormClip_def]

/-- `vecNormClip τ g` coincides with Euclidean projection `TauCeti.projClosedBall 0 τ g` onto the
closed ball of radius `τ` centered at `0`. -/
theorem vecNormClip_eq_projClosedBall {d : ℕ} (τ : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    vecNormClip τ g = TauCeti.projClosedBall 0 τ g := by
  by_cases hg0 : g = 0
  · subst hg0; simp [TauCeti.projClosedBall_center]
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    rw [vecNormClip_def, TauCeti.projClosedBall_def, sub_zero, zero_add]
    by_cases hle : ‖g‖ ≤ τ
    · have hdiv : 1 ≤ τ / ‖g‖ := (one_le_div hgn).mpr hle
      simp only [hle, ↓reduceIte, min_eq_left hdiv, one_smul]
    · have hlt : τ < ‖g‖ := not_le.mp hle
      have hdiv : τ / ‖g‖ ≤ 1 := (div_le_one hgn).mpr hlt.le
      simp only [hle, ↓reduceIte, min_eq_right hdiv]

/-- Vector norm clipping bounds the norm by `τ` when `0 ≤ τ`. -/
theorem norm_vecNormClip_le {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (g : EuclideanSpace ℝ (Fin d)) :
    ‖vecNormClip τ g‖ ≤ τ := by
  rw [vecNormClip_eq_projClosedBall τ]
  simpa only [sub_zero] using
    TauCeti.norm_projClosedBall_sub_le (c := (0 : EuclideanSpace ℝ (Fin d))) hτ g

/-- **Gradient norm clipping as a special case (Section 2.3)**: viewing `g ∈ ℝ^d` as a `d × 1`
column matrix `vecToColMatrix g`, spectral clipping recovers `vecNormClip τ g` for every `g`
(including `g = 0`) whenever `0 ≤ τ`. -/
theorem spectralClip_vecToColMatrix {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (g : EuclideanSpace ℝ (Fin d)) :
    spectralClip τ (vecToColMatrix g) = vecToColMatrix (vecNormClip τ g) := by
  by_cases hg0 : g = 0
  · subst hg0
    have hmat0 : vecToColMatrix (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
      ext i j; simp
    rw [hmat0, vecNormClip_zero, hmat0, spectralClip_zero_matrix hτ]
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let u : EuclideanSpace ℝ (Fin d) := ‖g‖⁻¹ • g
    let D : Matrix.CompactSVD d 1 1 :=
      { U := vecToColMatrix u
        s := fun _ ↦ ‖g‖
        V := (1 : Matrix (Fin 1) (Fin 1) ℝ) }
    have hu_sq : ∑ i : Fin d, (u i) ^ 2 = 1 := by
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hgn.ne']
      have hsq : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    have hD : D.IsCompactSVD (vecToColMatrix g) := by
      refine ⟨?_, Matrix.isOrthonormalCols_one, fun _ ↦ hgn.le, ?_⟩
      · rw [Matrix.isOrthonormalCols_iff]
        ext a b
        rw [Fin.eq_zero a, Fin.eq_zero b]
        simpa [D, Matrix.mul_apply, Matrix.transpose_apply, ← sq] using hu_sq
      · ext i j
        rw [Fin.eq_zero j, Matrix.CompactSVD.eval_apply, Fin.sum_univ_one]
        simp only [D, vecToColMatrix_apply, Matrix.one_apply_eq, mul_one, u, PiLp.smul_apply,
          smul_eq_mul]
        field_simp [hgn.ne']
    rw [← spectralClip_eq_of_isCompactSVD hτ hD]
    ext i j
    rw [Fin.eq_zero j, Matrix.CompactSVD.eval_apply, Fin.sum_univ_one, vecToColMatrix_apply]
    simp only [D, vecToColMatrix_apply, Matrix.one_apply_eq, mul_one, u, PiLp.smul_apply,
      smul_eq_mul, clampThreshold_eq_min, vecNormClip_def]
    by_cases hle : ‖g‖ ≤ τ
    · rw [min_eq_left hle, min_eq_left ((one_le_div hgn).mpr hle), one_mul]
      field_simp [hgn.ne']
    · have hlt : τ < ‖g‖ := not_le.mp hle
      rw [min_eq_right hlt.le, min_eq_right ((div_le_one hgn).mpr hlt.le)]
      ring

/-- Column-matrix decoding of `spectralClip_vecToColMatrix`. -/
theorem colMatrixToVec_spectralClip_vecToColMatrix {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (g : EuclideanSpace ℝ (Fin d)) :
    colMatrixToVec (spectralClip τ (vecToColMatrix g)) = vecNormClip τ g := by
  rw [spectralClip_vecToColMatrix hτ, colMatrixToVec_vecToColMatrix]

end NormClippingSpecialCase

/-! ### 3. Non-Vacuity and Spectral-vs-Norm Separation Witness -/

section Witnesses

/-- Concrete `2 × 2` non-vacuity and separation witness: on `A = diag(3, 1)` at threshold
`τ = 2`, spectral clipping yields `diag(2, 1)` (preserving the unclipped singular value `1`),
distinct from Frobenius norm projection `(2 / √10) • diag(3, 1)`. -/
theorem spectralClip_diagonal_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    spectralClip 2 A = Matrix.diagonal ![2, 1] ∧
      Matrix.spectralNorm (spectralClip 2 A) = 2 ∧
      spectralClip 2 A ≠ TauCeti.projClosedBall 0 2 A := by
  intro A
  let D : Matrix.CompactSVD 2 2 2 := ⟨1, ![3, 1], 1⟩
  have hD : D.IsCompactSVD A := by
    refine ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [D]
    · rw [Matrix.CompactSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  have hclip : spectralClip 2 A = Matrix.diagonal ![2, 1] := by
    rw [← spectralClip_eq_of_isCompactSVD (by norm_num) hD, Matrix.CompactSVD.eval_def,
      Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    congr 1
    ext i
    fin_cases i <;> norm_num [D, clampThreshold_def]
  have hspec : Matrix.spectralNorm (spectralClip 2 A) = 2 := by
    refine le_antisymm (spectralNorm_spectralClip_le (by norm_num) A) ?_
    rw [hclip]
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    have hmul := Matrix.norm_toEuclideanLin_le_spectralNorm (Matrix.diagonal ![(2 : ℝ), 1]) e0
    rw [he0_norm, mul_one] at hmul
    have happly : (Matrix.diagonal ![(2 : ℝ), 1]).toEuclideanLin e0 = (2 : ℝ) • e0 := by
      ext i
      fin_cases i <;> simp [e0, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [happly, norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm, mul_one] at hmul
    exact hmul
  have hsep : spectralClip 2 A ≠ TauCeti.projClosedBall 0 2 A := by
    intro heq
    have h11 := congrFun (congrFun heq 1) 1
    have hAnorm : ‖A‖ = Real.sqrt 10 := by
      rw [frobenius_norm_eq_sqrt_sum_sq_entries, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [A]
    have hgt : ¬ (‖A‖ ≤ 2) := by
      rw [hAnorm]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10), Real.sqrt_nonneg 10]
    rw [hclip, TauCeti.projClosedBall_def, sub_zero, zero_add,
      ite_eq_right_iff.mpr fun h ↦ absurd h hgt] at h11
    simp only [A, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h11
    have hlt1 : 2 / ‖A‖ < 1 := by
      rw [div_lt_one (by rw [hAnorm]; positivity), hAnorm]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10), Real.sqrt_nonneg 10]
    linarith
  exact ⟨hclip, hspec, hsep⟩

end Witnesses

end Papers.arxiv_2605_11838

end
