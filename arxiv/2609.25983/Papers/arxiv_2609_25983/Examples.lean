module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. Encinas, K. Kranthi Priya, K. C.
   Sivakumar, "Graphs of Moore-Penrose inverse of matrices possessing the treeangle property",
   arXiv:2609.25983, https://arxiv.org/abs/2609.25983. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_25983/README.md.
-/

public import Papers.arxiv_2609_25983.GraphStructure

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Examples and Remarks

This module formalizes all concrete examples and computational remarks of A. M. Encinas,
K. Kranthi Priya, and K. C. Sivakumar, *Graphs of Moore-Penrose inverse of matrices possessing the
treeangle property* (`arXiv:2609.25983`,
`Treeangle_property_paper_preprint.tex`), proved under standard
Lean axioms.

## Source correspondence

* Lines 188–225 (Example 1.6, `\label{ex1}`): `ex16Graph`, `ex16Mat`, `ex16Pinv`,
  `ex16Graph_isTree`, `ex16Mat_hasTreeangle`, `ex16Mat_pinv`, `ex16Mat_pinv_edgeSet`,
  `ex16Mat_pinv_cycle`, `ex16Mat_pinv_supportGraph_not_isTree`.
* Lines 227–241 (Example 1.7): `ex17Mat`, `ex17Pinv`, `ex17Mat_isTreediagonal`, `ex17Mat_pinv`,
  `ex17Mat_pinv_1_1`, `ex17Mat_pinv_mul_left`, `ex17Mat_pinv_mul_right`,
  `ex17Mat_pinv_mul_right_ne_zero`, `ex17Mat_pinv_mul_right_ne_neg_twenty`,
  `ex17Mat_pinv_not_hasTreeangle`.
* Lines 454–546 (Example 2.3, `\label{ex12}`, and Remark 2.4, `\label{lps}`): `ex23Graph`,
  `ex23Mat1`, `ex23Mat2`, `ex23Pinv1`, `ex23Pinv2`, `ex23Graph_isTree`,
  `ex23Graph_isPendant_four`, `ex23Mat1_hasTreeangle`, `ex23Mat2_hasTreeangle`, `ex23Mat1_pinv`,
  `ex23Mat2_pinv`, `ex23Mat2_sScalar`, `ex23Mat2_sScalar_ne_zero`, `ex23Mat1_sScalar_eq_zero`,
  `ex23Mat1_newEdgesH`, `ex23Mat2_newEdgesH`, `ex23Mat2_pinv_edgeSet`,
  `ex23Mat2_pinv_edgeSet_eq_union`, `ex23Mat1_pinv_edgeSet`,
  `ex23Mat1_pinv_edgeSet_eq_sdiff_union`, `ex23Graph_pendants`, `ex23Mat1_submatrix_zero_det`,
  `ex23Mat1_submatrix_three_det`, `ex23Mat1_submatrix_four_det`,
  `ex23Mat1_leadingPrincipal_isUnit`.
* Lines 548–615 (Example 2.5, `\label{ex122}`): `ex25Graph`, `ex25Mat1`, `ex25Pinv1`, `ex25Mat2`,
  `ex25Pinv2`, `ex25Graph_isTree`, `ex25Graph_pendants`, `ex25Mat1_hasTreeangle`,
  `ex25Mat2_hasTreeangle`, `ex25Mat1_submatrix_zero_det`, `ex25Mat1_submatrix_two_det`,
  `ex25Mat1_submatrix_three_det`, `ex25Mat1_leadingPrincipal_isUnit`,
  `ex25Mat2_submatrix_zero_det`, `ex25Mat2_submatrix_two_det`, `ex25Mat2_submatrix_three_det`,
  `ex25Mat2_leadingPrincipal_isUnit`, `ex25Mat1_sScalar_eq_zero`, `ex25Mat2_sScalar`,
  `ex25Mat2_sScalar_ne_zero`, `ex25Mat1_newEdgesH`, `ex25Mat2_newEdgesH`, `ex25Mat1_pinv`,
  `ex25Mat2_pinv`, `ex25Mat1_pinv_edgeSet`, `ex25Mat1_pinv_edgeSet_eq_sdiff_union`,
  `ex25Mat2_pinv_edgeSet`, `ex25Mat2_pinv_edgeSet_eq_union`.
* Lines 628–644 (Remark 2.7): `rem27Mat`, `rem27Pinv`, `rem27Mat_hasTriangleProperty`,
  `rem27Mat_det`, `rem27Mat_pinv`, `rem27Mat_pinv_isTridiagonal`, `rem27Mat_pinv_isPentadiagonal`,
  `rem27Mat_sScalar`, `rem27Mat_pinv_3_3`, `rem27Mat_sScalar_ne_half`, `rem27Mat_4_3`,
  `rem27Mat_3_4`, `rem27Mat_newEdgesH`.
* Lines 675–714 (Example 2.9): `ex29Graph`, `ex29Graph1`, `ex29Mat`, `ex29Pinv`,
  `ex29Graph_isTree`, `ex29Graph1_isTree`, `ex29Mat_hasTreeangle`, `ex29Mat_pairMinors`,
  `ex29Mat_sScalar_eq_zero`, `ex29Mat_newEdgesH`, `ex29Mat_pinv`, `ex29Mat_pinv_edgeSet`,
  `ex29Mat_pinv_isTreediagonal`.
* Lines 760–786 (Example 2.11): `ex211Graph`, `ex211Mat`, `ex211Pinv`, `ex211Graph_isTree`,
  `ex211Mat_hasTreeangle`, `ex211Mat_pinv`, `ex211Mat_pinv_isTreediagonal`.
-/

public section

open SimpleGraph Matrix

namespace Papers.arxiv_2609_25983

/-! ### Private Integer Witness Helpers -/

private def hasWalk {n : ℕ} (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj] :
    ℕ → Fin n → Fin n → Bool
  | 0, i, j => decide (i = j)
  | m + 1, i, j =>
    hasWalk Γ m i j || decide (∃ u : Fin n, Γ.Adj i u ∧ hasWalk Γ m u j = true)

private lemma reachable_of_hasWalk {n : ℕ} (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj] :
    ∀ (m : ℕ) (i j : Fin n), hasWalk Γ m i j = true → Γ.Reachable i j
  | 0, i, j, h => (of_decide_eq_true h) ▸ Reachable.refl _
  | m + 1, i, j, h => by
    simp only [hasWalk, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨u, hiu, hu⟩
    · exact reachable_of_hasWalk Γ m i j h
    · exact (Adj.reachable hiu).trans (reachable_of_hasWalk Γ m u j hu)

private lemma isTree_of_decide {n : ℕ} [NeZero n] (Γ : SimpleGraph (Fin n))
    [DecidableRel Γ.Adj] (hreach : ∀ v : Fin n, hasWalk Γ n 0 v = true)
    (hcard : Γ.edgeFinset.card + 1 = n) : Γ.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · exact (reachable_of_hasWalk Γ n 0 u (hreach u)).symm.trans
      (reachable_of_hasWalk Γ n 0 v (hreach v))
  · let e : ↥(Γ.edgeFinset : Set (Sym2 (Fin n))) ≃ ↥Γ.edgeSet :=
      { toFun := fun x ↦ ⟨x.1, SimpleGraph.mem_edgeFinset.mp x.2⟩
        invFun := fun x ↦ ⟨x.1, SimpleGraph.mem_edgeFinset.mpr x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hcard_eq : Fintype.card Γ.edgeSet = Γ.edgeFinset.card := by
      rw [← Fintype.card_coe Γ.edgeFinset]; exact (Fintype.card_congr e).symm
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin, hcard_eq] using hcard

private def hasAvoidWalk {n : ℕ} (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj]
    (k : Fin n) : ℕ → Fin n → Fin n → Bool
  | 0, i, j => decide (i ≠ k ∧ j ≠ k ∧ i = j)
  | m + 1, i, j =>
    hasAvoidWalk Γ k m i j ||
      decide (i ≠ k ∧ ∃ u : Fin n, Γ.Adj i u ∧ hasAvoidWalk Γ k m u j = true)

private lemma exists_walk_not_mem_of_hasAvoidWalk {n : ℕ} (Γ : SimpleGraph (Fin n))
    [DecidableRel Γ.Adj] (k : Fin n) :
    ∀ (m : ℕ) (i j : Fin n), hasAvoidWalk Γ k m i j = true →
      ∃ q : Γ.Walk i j, k ∉ q.support
  | 0, i, j, h => by
    obtain ⟨hik, _, rfl⟩ := of_decide_eq_true h
    exact ⟨Walk.nil, by simp [hik.symm]⟩
  | m + 1, i, j, h => by
    simp only [hasAvoidWalk, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hik, u, hiu, hu⟩
    · exact exists_walk_not_mem_of_hasAvoidWalk Γ k m i j h
    · obtain ⟨q, hq⟩ := exists_walk_not_mem_of_hasAvoidWalk Γ k m u j hu
      exact ⟨Walk.cons hiu q, by simp [hik.symm, hq]⟩

private lemma hasTreeangle_of_int_decide {n : ℕ} (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj]
    (hΓ : Γ.IsTree) (A_Z : Matrix (Fin n) (Fin n) ℤ)
    (hcheck : ∀ i j k : Fin n,
      A_Z i j * A_Z k k = A_Z i k * A_Z k j ∨ hasAvoidWalk Γ k n i j = true) :
    (A_Z.map (Int.cast : ℤ → ℝ)).HasTreeangle Γ := by
  rw [hasTreeangle_def]
  intro i j k p hp hk
  rcases hcheck i j k with heq | havoid
  · simpa [Matrix.map_apply] using congrArg (Int.cast : ℤ → ℝ) heq
  · exfalso
    obtain ⟨q, hq⟩ := exists_walk_not_mem_of_hasAvoidWalk Γ k n i j havoid
    have hpath_eq : p = q.toPath.1 :=
      (hΓ.uniquePath_eq_of_isPath hp).trans (hΓ.uniquePath_eq_of_isPath q.toPath.2).symm
    rw [hpath_eq] at hk
    exact hq (Walk.support_toPath_subset_support q hk)

private lemma isTreediagonal_of_smul_int_decide {n : ℕ} (Γ : SimpleGraph (Fin n))
    [DecidableRel Γ.Adj] (X_Z : Matrix (Fin n) (Fin n) ℤ) (c : ℝ) (hc : c ≠ 0)
    (h1 : (List.finRange n).all (fun i ↦ (List.finRange n).all fun j ↦
      !(decide (i ≠ j ∧ ¬ Γ.Adj i j)) || decide (X_Z i j = 0)) = true)
    (h2 : (List.finRange n).all (fun i ↦ (List.finRange n).all fun j ↦
      !(decide (Γ.Adj i j)) || decide (X_Z i j ≠ 0 ∨ X_Z j i ≠ 0)) = true) :
    (c • X_Z.map (Int.cast : ℤ → ℝ)).IsTreediagonal Γ := by
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h1 h2
  rw [isTreediagonal_iff, isWeaklyTreediagonal_iff]
  refine ⟨fun i j hij hnot ↦ ?_, fun i j hadj ↦ ?_⟩
  · simp [Matrix.map_apply, (h1 i j).resolve_left fun h ↦ h ⟨hij, hnot⟩]
  · rcases (h2 i j).resolve_left (fun h ↦ h hadj) with h | h
    · left; simpa [Matrix.map_apply, hc] using h
    · right; simpa [Matrix.map_apply, hc] using h

private lemma hasTriangleProperty_of_int_decide {n : ℕ} (A_Z : Matrix (Fin n) (Fin n) ℤ)
    (hn : 2 < n)
    (hdiag : ∀ k : Fin n, 0 < (k : ℕ) → (k : ℕ) + 1 < n → A_Z k k ≠ 0)
    (htri : ∀ i k j : Fin n, ((i < k ∧ k < j) ∨ (j < k ∧ k < i)) →
      A_Z i j * A_Z k k = A_Z i k * A_Z k j) :
    (A_Z.map (Int.cast : ℤ → ℝ)).HasTriangleProperty := by
  rw [hasTriangleProperty_iff]
  refine ⟨hn, fun k hk0 hkn ↦ ?_, fun i k j hord ↦ ?_⟩
  · simpa [Matrix.map_apply] using hdiag k hk0 hkn
  · have hkk : (A_Z k k : ℝ) ≠ 0 := by
      rcases hord with ⟨hik, hkj⟩ | ⟨hjk, hki⟩
      · exact Int.cast_ne_zero.mpr (hdiag k (lt_of_le_of_lt (Nat.zero_le _) hik) (by omega))
      · exact Int.cast_ne_zero.mpr (hdiag k (lt_of_le_of_lt (Nat.zero_le _) hjk) (by omega))
    have heq : (A_Z i j : ℝ) * (A_Z k k : ℝ) = (A_Z i k : ℝ) * (A_Z k j : ℝ) := by
      simpa using congrArg (Int.cast : ℤ → ℝ) (htri i k j hord)
    simpa [Matrix.map_apply] using eq_div_of_mul_eq hkk heq

private lemma isTridiagonal_of_smul_int_decide {n : ℕ}
    (X_Z : Matrix (Fin n) (Fin n) ℤ) (c : ℝ)
    (h : (List.finRange n).all (fun i ↦ (List.finRange n).all fun j ↦
      !(decide ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i)) || decide (X_Z i j = 0)) = true) :
    (c • X_Z.map (Int.cast : ℤ → ℝ)).IsTridiagonal := by
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  rw [isTridiagonal_iff]
  intro i j hij
  simp [Matrix.map_apply, (h i j).resolve_left (fun hn ↦ hn hij)]

private lemma pinv_eq_of_int_witness {m n : ℕ}
    (A_Z : Matrix (Fin m) (Fin n) ℤ) (X_Z : Matrix (Fin n) (Fin m) ℤ) (d : ℤ) (hd : d ≠ 0)
    (h1 : A_Z * X_Z * A_Z = d • A_Z) (h2 : X_Z * A_Z * X_Z = d • X_Z)
    (h3 : (A_Z * X_Z)ᵀ = A_Z * X_Z) (h4 : (X_Z * A_Z)ᵀ = X_Z * A_Z) :
    (A_Z.map (Int.cast : ℤ → ℝ)).pinv = ((1 : ℝ) / (d : ℝ)) • X_Z.map (Int.cast : ℤ → ℝ) := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  let A : Matrix (Fin m) (Fin n) ℝ := A_Z.map (Int.cast : ℤ → ℝ)
  let X : Matrix (Fin n) (Fin m) ℝ := X_Z.map (Int.cast : ℤ → ℝ)
  have hmul : ∀ {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℤ) (N : Matrix (Fin b) (Fin c) ℤ),
      M.map (Int.cast : ℤ → ℝ) * N.map (Int.cast : ℤ → ℝ) =
        (M * N).map (Int.cast : ℤ → ℝ) := fun M N ↦ by
    ext i j; simp [Matrix.mul_apply, Matrix.map_apply]
  have hAXA : A * X * A = (d : ℝ) • A := by
    change A_Z.map _ * X_Z.map _ * A_Z.map _ = (d : ℝ) • A_Z.map _
    rw [hmul, hmul, h1]; ext i j; simp [Matrix.map_apply]
  have hXAX : X * A * X = (d : ℝ) • X := by
    change X_Z.map _ * A_Z.map _ * X_Z.map _ = (d : ℝ) • X_Z.map _
    rw [hmul, hmul, h2]; ext i j; simp [Matrix.map_apply]
  have hAX_symm : (A * X)ᵀ = A * X := by
    change (A_Z.map _ * X_Z.map _)ᵀ = A_Z.map _ * X_Z.map _
    rw [hmul]; ext i j
    simpa [Matrix.map_apply, Matrix.transpose_apply] using
      congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun h3 i) j)
  have hXA_symm : (X * A)ᵀ = X * A := by
    change (X_Z.map _ * A_Z.map _)ᵀ = X_Z.map _ * A_Z.map _
    rw [hmul]; ext i j
    simpa [Matrix.map_apply, Matrix.transpose_apply] using
      congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun h4 i) j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change A * (((1 : ℝ) / (d : ℝ)) • X) * A = A
    rw [Matrix.mul_smul, Matrix.smul_mul, hAXA, smul_smul, one_div, inv_mul_cancel₀ hdR, one_smul]
  · change ((1 : ℝ) / (d : ℝ)) • X * A * (((1 : ℝ) / (d : ℝ)) • X) = ((1 : ℝ) / (d : ℝ)) • X
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hXAX, smul_smul, smul_smul]
    congr 1; field_simp [hdR]
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    change (A * (((1 : ℝ) / (d : ℝ)) • X))ᵀ = A * (((1 : ℝ) / (d : ℝ)) • X)
    rw [Matrix.mul_smul, transpose_smul, hAX_symm]
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    change (((1 : ℝ) / (d : ℝ)) • X * A)ᵀ = ((1 : ℝ) / (d : ℝ)) • X * A
    rw [Matrix.smul_mul, transpose_smul, hXA_symm]

private lemma supportGraph_edgeSet_eq_of_smul_int {n : ℕ}
    (X_Z : Matrix (Fin n) (Fin n) ℤ) (c : ℝ) (hc : c ≠ 0) (E : Set (Sym2 (Fin n)))
    (hcheck : ∀ i j : Fin n, (i ≠ j ∧ (X_Z i j ≠ 0 ∨ X_Z j i ≠ 0)) ↔ s(i, j) ∈ E) :
    (c • X_Z.map (Int.cast : ℤ → ℝ)).symmSupportGraph.edgeSet = E := by
  ext e
  induction e using Sym2.ind with
  | _ i j =>
    rw [SimpleGraph.mem_edgeSet, supportGraph_adj_iff, ← hcheck i j]
    simp [Matrix.map_apply, hc]

private lemma newEdgesH_eq_of_int {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A_Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (r : Fin n) (E : Set (Sym2 (Fin (n + 1))))
    (hcheck : ∀ u v : Fin (n + 1),
      ((A_Z (Fin.last n) r.castSucc ≠ 0 ∧ ∃ j : Fin n, Γ.Adj r.castSucc j.castSucc ∧
          A_Z j.castSucc r.castSucc ≠ 0 ∧ s(u, v) = s(j.castSucc, Fin.last n)) ∨
        (A_Z r.castSucc (Fin.last n) ≠ 0 ∧ ∃ j : Fin n, Γ.Adj r.castSucc j.castSucc ∧
          A_Z r.castSucc j.castSucc ≠ 0 ∧ s(u, v) = s(j.castSucc, Fin.last n))) ↔
        s(u, v) ∈ E) :
    newEdgesH Γ (A_Z.map (Int.cast : ℤ → ℝ)) r = E := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_newEdgesH_iff, mem_pendantColNbrEdges_iff, mem_pendantRowNbrEdges_iff, ← hcheck u v]
    simp [Matrix.map_apply]

private lemma newEdgesH_eq_empty {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n)
    (hrow : A (Fin.last n) r.castSucc = 0)
    (hcol : ∀ j : Fin n, Γ.Adj r.castSucc j.castSucc → A r.castSucc j.castSucc = 0) :
    newEdgesH Γ A r = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Set.mem_empty_iff_false, iff_false, mem_newEdgesH_iff,
      mem_pendantColNbrEdges_iff, mem_pendantRowNbrEdges_iff, not_or, not_and]
    exact ⟨fun h _ ↦ (h hrow).elim, fun _ ⟨j, hj, hjA, _⟩ ↦ hjA (hcol j hj)⟩

private lemma sScalar_eq_of_filter {n : ℕ} (Γ : SimpleGraph (Fin (n + 1))) [DecidableRel Γ.Adj]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) (S : Finset (Fin n))
    (hS : Finset.univ.filter (fun k : Fin n ↦ Γ.Adj r.castSucc k.castSucc) = S) :
    sScalar Γ A r =
      (1 + ∑ k ∈ S, A r.castSucc k.castSucc * A k.castSucc r.castSucc /
        (A r.castSucc r.castSucc * A k.castSucc k.castSucc -
          A r.castSucc k.castSucc * A k.castSucc r.castSucc)) / A r.castSucc r.castSucc := by
  rw [sScalar_def, hS]; simp [pairMinor_apply, leadingPrincipal_apply]

private lemma det_map_int_eq_zero_of_mulVec {m : ℕ} (M_Z : Matrix (Fin m) (Fin m) ℤ)
    (v : Fin m → ℤ) (hv : v ≠ 0) (hmv : M_Z *ᵥ v = 0) :
    (M_Z.map (Int.cast : ℤ → ℝ)).det = 0 := by
  by_contra hdet
  have hunit : IsUnit (M_Z.map (Int.cast : ℤ → ℝ)) :=
    (isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
  have hinj :=
    (Matrix.mulVec_injective_iff_isUnit (A := M_Z.map (Int.cast : ℤ → ℝ))).mpr hunit
  let vR : Fin m → ℝ := fun i ↦ (v i : ℝ)
  have hvR_ne : vR ≠ 0 := fun h ↦ hv (funext fun i ↦ Int.cast_eq_zero.mp (congrFun h i))
  have hvR_mul : (M_Z.map (Int.cast : ℤ → ℝ)) *ᵥ vR = 0 := by
    ext i
    simpa [vR, Matrix.mulVec, dotProduct, Matrix.map_apply] using
      congrArg (Int.cast : ℤ → ℝ) (congrFun hmv i)
  exact hvR_ne (hinj (by simpa only [mulVec_zero] using hvR_mul))

private lemma det_submatrix_map_int {m n : ℕ} (M_Z : Matrix (Fin m) (Fin m) ℤ)
    (f : Fin n → Fin m) :
    ((M_Z.map (Int.cast : ℤ → ℝ)).submatrix f f).det = ((M_Z.submatrix f f).det : ℝ) := by
  have hsub : (M_Z.map (Int.cast : ℤ → ℝ)).submatrix f f =
      (Int.castRingHom ℝ).mapMatrix (M_Z.submatrix f f) := by
    ext i j; simp
  rw [hsub, ← RingHom.map_det]
  rfl

private lemma det_submatrix_map_int_zero_of_mulVec {m n : ℕ} (M_Z : Matrix (Fin m) (Fin m) ℤ)
    (f : Fin n → Fin m) (v : Fin n → ℤ) (hv : v ≠ 0)
    (hmv : M_Z.submatrix f f *ᵥ v = 0) :
    ((M_Z.map (Int.cast : ℤ → ℝ)).submatrix f f).det = 0 := by
  have hsub : (M_Z.map (Int.cast : ℤ → ℝ)).submatrix f f =
      (M_Z.submatrix f f).map (Int.cast : ℤ → ℝ) := by
    ext i j; simp
  rw [hsub]
  exact det_map_int_eq_zero_of_mulVec _ v hv hmv

private lemma det_submatrix_map_int_eq {m n : ℕ} (M_Z : Matrix (Fin m) (Fin m) ℤ)
    (f : Fin n → Fin m) (d : ℤ) (h : (M_Z.submatrix f f).det = d) :
    ((M_Z.map (Int.cast : ℤ → ℝ)).submatrix f f).det = (d : ℝ) := by
  rw [det_submatrix_map_int, h]

private lemma leadingPrincipal_isUnit_of_submatrix {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : Fin (n + 1))
    (hk : ∀ i : Fin n, k.succAbove i = i.castSucc)
    (hdet : (A.submatrix k.succAbove k.succAbove).det ≠ 0) :
    IsUnit (leadingPrincipal A) := by
  have hsub : leadingPrincipal A = A.submatrix k.succAbove k.succAbove := by
    ext i j; simp [leadingPrincipal_apply, hk]
  rw [hsub, Matrix.isUnit_iff_isUnit_det]
  exact Ne.isUnit hdet

/-! ### 1. Example 1.6 (`\label{ex1}`) -/

section Example16

/-- A 4-vertex star tree `Γ` with edges `{0, 1}`, `{1, 2}`, and `{1, 3}`. -/
def ex16Graph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Adjacency characterization for `ex16Graph`. -/
@[simp] theorem ex16Graph_adj (u v : Fin 4) :
    ex16Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by rfl

/-- Decidability of adjacency in `ex16Graph`. -/
instance instDecidableRelEx16GraphAdj : DecidableRel ex16Graph.Adj :=
  fun u v ↦ decidable_of_iff' _ (ex16Graph_adj u v)

/-- A `4 × 4` real matrix `ex16Mat` satisfying the `ex16Graph`-treeangle property. -/
def ex16Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  (Matrix.of ![![(-2 : ℤ), 2, -4, 2], ![-1, 1, -2, 1], ![-1, 1, 1, 1],
    ![-1, 1, -2, 2]]).map Int.cast

/-- Definitional expansion of `ex16Mat`. -/
theorem ex16Mat_def :
    ex16Mat = (Matrix.of ![![(-2 : ℤ), 2, -4, 2], ![-1, 1, -2, 1], ![-1, 1, 1, 1],
      ![-1, 1, -2, 2]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex16Mat`. -/
@[simp] theorem ex16Mat_apply (i j : Fin 4) :
    ex16Mat i j = (![![(-2 : ℤ), 2, -4, 2], ![-1, 1, -2, 1], ![-1, 1, 1, 1],
      ![-1, 1, -2, 2]] i j : ℝ) := by rfl

/-- The explicit Moore–Penrose pseudoinverse candidate `ex16Pinv` of `ex16Mat`. -/
noncomputable def ex16Pinv : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 30 : ℝ) • (Matrix.of ![![(-8 : ℤ), -4, -10, 15], ![8, 4, 10, -15],
    ![-4, -2, 10, 0], ![-12, -6, 0, 30]]).map Int.cast

/-- Definitional expansion of `ex16Pinv`. -/
theorem ex16Pinv_def :
    ex16Pinv = (1 / 30 : ℝ) • (Matrix.of ![![(-8 : ℤ), -4, -10, 15], ![8, 4, 10, -15],
      ![-4, -2, 10, 0], ![-12, -6, 0, 30]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex16Pinv`. -/
@[simp] theorem ex16Pinv_apply (i j : Fin 4) :
    ex16Pinv i j = (1 / 30 : ℝ) * (![![(-8 : ℤ), -4, -10, 15], ![8, 4, 10, -15],
      ![-4, -2, 10, 0], ![-12, -6, 0, 30]] i j : ℝ) := by rfl

/-- The graph `ex16Graph` is a tree. -/
theorem ex16Graph_isTree : ex16Graph.IsTree :=
  isTree_of_decide ex16Graph (by decide) (by decide)

/-- The matrix `ex16Mat` satisfies the `ex16Graph`-treeangle property. -/
theorem ex16Mat_hasTreeangle : ex16Mat.HasTreeangle ex16Graph := by
  rw [ex16Mat_def]
  exact hasTreeangle_of_int_decide ex16Graph ex16Graph_isTree _ (by decide)

/-- The Moore–Penrose pseudoinverse of `ex16Mat` equals `ex16Pinv`. -/
theorem ex16Mat_pinv : ex16Mat.pinv = ex16Pinv := by
  rw [ex16Mat_def, ex16Pinv_def]
  exact pinv_eq_of_int_witness _ _ 30 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The edge set of `ex16Mat.pinv.symmSupportGraph` is
`{s(0, 1), s(1, 2), s(1, 3), s(0, 3), s(0, 2)}`. -/
theorem ex16Mat_pinv_edgeSet :
    ex16Mat.pinv.symmSupportGraph.edgeSet = {s(0, 1), s(1, 2), s(1, 3), s(0, 3), s(0, 2)} := by
  rw [ex16Mat_pinv, ex16Pinv_def]
  refine supportGraph_edgeSet_eq_of_smul_int _ (1 / 30 : ℝ) (by norm_num) _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit 3-cycle `0 - 1 - 2 - 0` in `ex16Mat.pinv.symmSupportGraph`. -/
theorem ex16Mat_pinv_cycle :
    ∃ p : ex16Mat.pinv.symmSupportGraph.Walk 0 0, p.IsCycle ∧ p.length = 3 := by
  have h01 : ex16Mat.pinv.symmSupportGraph.Adj 0 1 := by
    rw [ex16Mat_pinv, supportGraph_adj_iff]
    exact ⟨by decide, Or.inl (by norm_num [ex16Pinv_apply])⟩
  have h12 : ex16Mat.pinv.symmSupportGraph.Adj 1 2 := by
    rw [ex16Mat_pinv, supportGraph_adj_iff]
    exact ⟨by decide, Or.inl (by norm_num [ex16Pinv_apply])⟩
  have h20 : ex16Mat.pinv.symmSupportGraph.Adj 2 0 := by
    rw [ex16Mat_pinv, supportGraph_adj_iff]
    exact ⟨by decide, Or.inl (by norm_num [ex16Pinv_apply])⟩
  refine ⟨Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil)), ?_, rfl⟩
  rw [Walk.isCycle_def]
  exact ⟨by simp [Walk.edges], by simp, by simp [Walk.support]⟩

/-- The associated graph `ex16Mat.pinv.symmSupportGraph` is not a tree. -/
theorem ex16Mat_pinv_supportGraph_not_isTree : ¬ ex16Mat.pinv.symmSupportGraph.IsTree := by
  intro htree
  obtain ⟨p, hp, _⟩ := ex16Mat_pinv_cycle
  exact (isAcyclic_iff_forall_not_isCycle.mp htree.isAcyclic) p hp

end Example16

/-! ### 2. Example 1.7 -/

section Example17

/-- A `4 × 4` strictly `ex16Graph`-treediagonal real matrix `ex17Mat`. -/
def ex17Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  (Matrix.of ![![(1 : ℤ), 2, 0, 0], ![-1, 1, 2, 1], ![0, 1, 0, 0],
    ![0, -1, 0, 0]]).map Int.cast

/-- Definitional expansion of `ex17Mat`. -/
theorem ex17Mat_def :
    ex17Mat = (Matrix.of ![![(1 : ℤ), 2, 0, 0], ![-1, 1, 2, 1], ![0, 1, 0, 0],
      ![0, -1, 0, 0]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex17Mat`. -/
@[simp] theorem ex17Mat_apply (i j : Fin 4) :
    ex17Mat i j = (![![(1 : ℤ), 2, 0, 0], ![-1, 1, 2, 1], ![0, 1, 0, 0],
      ![0, -1, 0, 0]] i j : ℝ) := by rfl

/-- The explicit Moore–Penrose pseudoinverse candidate `ex17Pinv` of `ex17Mat`. -/
noncomputable def ex17Pinv : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 10 : ℝ) • (Matrix.of ![![(10 : ℤ), 0, -10, 10], ![0, 0, 5, -5],
    ![4, 4, -6, 6], ![2, 2, -3, 3]]).map Int.cast

/-- Definitional expansion of `ex17Pinv`. -/
theorem ex17Pinv_def :
    ex17Pinv = (1 / 10 : ℝ) • (Matrix.of ![![(10 : ℤ), 0, -10, 10], ![0, 0, 5, -5],
      ![4, 4, -6, 6], ![2, 2, -3, 3]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex17Pinv`. -/
@[simp] theorem ex17Pinv_apply (i j : Fin 4) :
    ex17Pinv i j = (1 / 10 : ℝ) * (![![(10 : ℤ), 0, -10, 10], ![0, 0, 5, -5],
      ![4, 4, -6, 6], ![2, 2, -3, 3]] i j : ℝ) := by rfl

/-- The matrix `ex17Mat` is strictly `ex16Graph`-treediagonal. -/
theorem ex17Mat_isTreediagonal : ex17Mat.IsTreediagonal ex16Graph := by
  rw [ex17Mat_def, ← one_smul ℝ (Matrix.map _ _)]
  exact isTreediagonal_of_smul_int_decide ex16Graph _ 1 one_ne_zero (by decide) (by decide)

/-- The Moore–Penrose pseudoinverse of `ex17Mat` equals `ex17Pinv`. -/
theorem ex17Mat_pinv : ex17Mat.pinv = ex17Pinv := by
  rw [ex17Mat_def, ex17Pinv_def]
  exact pinv_eq_of_int_witness _ _ 10 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The `(1, 1)` entry (1-based `(2, 2)`) of `ex17Mat.pinv` vanishes. -/
theorem ex17Mat_pinv_1_1 : ex17Mat.pinv 1 1 = 0 := by
  rw [ex17Mat_pinv]; norm_num [ex17Pinv_apply]

/-- The product `ex17Mat.pinv 1 1 * ex17Mat.pinv 2 3` (1-based `b_{22} b_{34}`) vanishes. -/
theorem ex17Mat_pinv_mul_left : ex17Mat.pinv 1 1 * ex17Mat.pinv 2 3 = 0 := by
  rw [ex17Mat_pinv_1_1, zero_mul]

/-- The product `ex17Mat.pinv 2 1 * ex17Mat.pinv 1 3` (1-based `b_{32} b_{24}`) equals `-1 / 5`
(whereas the source prose writes `-20`, omitting the `(1 / 10) ^ 2` scaling factor). -/
theorem ex17Mat_pinv_mul_right : ex17Mat.pinv 2 1 * ex17Mat.pinv 1 3 = -1 / 5 := by
  rw [ex17Mat_pinv]; norm_num [ex17Pinv_apply]

/-- The product `ex17Mat.pinv 2 1 * ex17Mat.pinv 1 3` is nonzero. -/
theorem ex17Mat_pinv_mul_right_ne_zero : ex17Mat.pinv 2 1 * ex17Mat.pinv 1 3 ≠ 0 := by
  rw [ex17Mat_pinv_mul_right]; norm_num

/-- The product `ex17Mat.pinv 2 1 * ex17Mat.pinv 1 3` differs from `-20`. -/
theorem ex17Mat_pinv_mul_right_ne_neg_twenty : ex17Mat.pinv 2 1 * ex17Mat.pinv 1 3 ≠ -20 := by
  rw [ex17Mat_pinv_mul_right]; norm_num

/-- The Moore–Penrose pseudoinverse `ex17Mat.pinv` does not satisfy the `ex16Graph`-treeangle
property. -/
theorem ex17Mat_pinv_not_hasTreeangle : ¬ ex17Mat.pinv.HasTreeangle ex16Graph := by
  intro h
  rw [hasTreeangle_def] at h
  have h21 : ex16Graph.Adj 2 1 := by simp
  have h13 : ex16Graph.Adj 1 3 := by simp
  let p : ex16Graph.Walk 2 3 := Walk.cons h21 (Walk.cons h13 Walk.nil)
  have hp : p.IsPath := by rw [Walk.isPath_def]; simp [p, Walk.support]
  have hk : (1 : Fin 4) ∈ p.support := by simp [p, Walk.support]
  have htri := h p hp hk
  rw [mul_comm (ex17Mat.pinv 2 3), ex17Mat_pinv_mul_left, ex17Mat_pinv_mul_right] at htri
  norm_num at htri

end Example17

/-! ### 3. Example 2.3 (`\label{ex12}`) and Remark 2.4 (`\label{lps}`) -/

section Example23AndRemark24

/-- A 5-vertex tree `Γ` with edges `{0, 1}`, `{1, 2}`, `{2, 3}`, and `{2, 4}`. -/
def ex23Graph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Adjacency characterization for `ex23Graph`. -/
@[simp] theorem ex23Graph_adj (u v : Fin 5) :
    ex23Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) := by rfl

/-- Decidability of adjacency in `ex23Graph`. -/
instance instDecidableRelEx23GraphAdj : DecidableRel ex23Graph.Adj :=
  fun u v ↦ decidable_of_iff' _ (ex23Graph_adj u v)

/-- The first `5 × 5` real matrix `ex23Mat1` on `ex23Graph` (`s_2 = 0`). -/
def ex23Mat1 : Matrix (Fin 5) (Fin 5) ℝ :=
  (Matrix.of ![![(1 : ℤ), 1, -1, 1, 1], ![-2, -1, 1, -1, -1], ![2, 1, 1, -1, -1],
    ![-2, -1, -1, -1, 1], ![-2, -1, -1, 1, 1]]).map Int.cast

/-- Definitional expansion of `ex23Mat1`. -/
theorem ex23Mat1_def :
    ex23Mat1 = (Matrix.of ![![(1 : ℤ), 1, -1, 1, 1], ![-2, -1, 1, -1, -1], ![2, 1, 1, -1, -1],
      ![-2, -1, -1, -1, 1], ![-2, -1, -1, 1, 1]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex23Mat1`. -/
@[simp] theorem ex23Mat1_apply (i j : Fin 5) :
    ex23Mat1 i j = (![![(1 : ℤ), 1, -1, 1, 1], ![-2, -1, 1, -1, -1], ![2, 1, 1, -1, -1],
      ![-2, -1, -1, -1, 1], ![-2, -1, -1, 1, 1]] i j : ℝ) := by rfl

/-- The second `5 × 5` real matrix `ex23Mat2` on `ex23Graph` (`s_2 ≠ 0`). -/
def ex23Mat2 : Matrix (Fin 5) (Fin 5) ℝ :=
  (Matrix.of ![![(1 : ℤ), 1, -1, 2, 1], ![-2, -1, 1, -2, -1], ![2, 1, 1, -2, -1],
    ![-2, -1, -1, -1, 1], ![-2, -1, -1, 2, 1]]).map Int.cast

/-- Definitional expansion of `ex23Mat2`. -/
theorem ex23Mat2_def :
    ex23Mat2 = (Matrix.of ![![(1 : ℤ), 1, -1, 2, 1], ![-2, -1, 1, -2, -1], ![2, 1, 1, -2, -1],
      ![-2, -1, -1, -1, 1], ![-2, -1, -1, 2, 1]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex23Mat2`. -/
@[simp] theorem ex23Mat2_apply (i j : Fin 5) :
    ex23Mat2 i j = (![![(1 : ℤ), 1, -1, 2, 1], ![-2, -1, 1, -2, -1], ![2, 1, 1, -2, -1],
      ![-2, -1, -1, -1, 1], ![-2, -1, -1, 2, 1]] i j : ℝ) := by rfl

/-- The explicit Moore–Penrose pseudoinverse candidate `ex23Pinv1` of `ex23Mat1`. -/
noncomputable def ex23Pinv1 : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 4 : ℝ) • (Matrix.of ![![(-4 : ℤ), -4, 0, 0, 0], ![8, 6, 1, 0, -1], ![0, 1, 0, -1, 0],
    ![0, 0, -1, -2, 1], ![0, -1, 0, 1, 0]]).map Int.cast

/-- Definitional expansion of `ex23Pinv1`. -/
theorem ex23Pinv1_def :
    ex23Pinv1 = (1 / 4 : ℝ) • (Matrix.of ![![(-4 : ℤ), -4, 0, 0, 0], ![8, 6, 1, 0, -1],
      ![0, 1, 0, -1, 0], ![0, 0, -1, -2, 1], ![0, -1, 0, 1, 0]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex23Pinv1`. -/
@[simp] theorem ex23Pinv1_apply (i j : Fin 5) :
    ex23Pinv1 i j = (1 / 4 : ℝ) * (![![(-4 : ℤ), -4, 0, 0, 0], ![8, 6, 1, 0, -1],
      ![0, 1, 0, -1, 0], ![0, 0, -1, -2, 1], ![0, -1, 0, 1, 0]] i j : ℝ) := by rfl

/-- The explicit Moore–Penrose pseudoinverse candidate `ex23Pinv2` of `ex23Mat2`. -/
noncomputable def ex23Pinv2 : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 24 : ℝ) • (Matrix.of ![![(-24 : ℤ), -24, 0, 0, 0], ![48, 36, 6, 0, -6],
    ![0, 6, -1, -8, 1], ![0, 0, -4, -8, 4], ![0, -6, 1, 8, -1]]).map Int.cast

/-- Definitional expansion of `ex23Pinv2`. -/
theorem ex23Pinv2_def :
    ex23Pinv2 = (1 / 24 : ℝ) • (Matrix.of ![![(-24 : ℤ), -24, 0, 0, 0], ![48, 36, 6, 0, -6],
      ![0, 6, -1, -8, 1], ![0, 0, -4, -8, 4], ![0, -6, 1, 8, -1]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex23Pinv2`. -/
@[simp] theorem ex23Pinv2_apply (i j : Fin 5) :
    ex23Pinv2 i j = (1 / 24 : ℝ) * (![![(-24 : ℤ), -24, 0, 0, 0], ![48, 36, 6, 0, -6],
      ![0, 6, -1, -8, 1], ![0, 0, -4, -8, 4], ![0, -6, 1, 8, -1]] i j : ℝ) := by rfl

/-- The graph `ex23Graph` is a tree. -/
theorem ex23Graph_isTree : ex23Graph.IsTree :=
  isTree_of_decide ex23Graph (by decide) (by decide)

/-- Vertex `4` (1-based `v_5`) is pendant in `ex23Graph`. -/
theorem ex23Graph_isPendant_four : ex23Graph.IsPendant 4 := by decide

/-- The matrix `ex23Mat1` satisfies the `ex23Graph`-treeangle property. -/
theorem ex23Mat1_hasTreeangle : ex23Mat1.HasTreeangle ex23Graph := by
  rw [ex23Mat1_def]
  exact hasTreeangle_of_int_decide ex23Graph ex23Graph_isTree _ (by decide)

/-- The matrix `ex23Mat2` satisfies the `ex23Graph`-treeangle property. -/
theorem ex23Mat2_hasTreeangle : ex23Mat2.HasTreeangle ex23Graph := by
  rw [ex23Mat2_def]
  exact hasTreeangle_of_int_decide ex23Graph ex23Graph_isTree _ (by decide)

/-- The Moore–Penrose pseudoinverse of `ex23Mat1` equals `ex23Pinv1`. -/
theorem ex23Mat1_pinv : ex23Mat1.pinv = ex23Pinv1 := by
  rw [ex23Mat1_def, ex23Pinv1_def]
  exact pinv_eq_of_int_witness _ _ 4 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The Moore–Penrose pseudoinverse of `ex23Mat2` equals `ex23Pinv2`. -/
theorem ex23Mat2_pinv : ex23Mat2.pinv = ex23Pinv2 := by
  rw [ex23Mat2_def, ex23Pinv2_def]
  exact pinv_eq_of_int_witness _ _ 24 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- For `ex23Mat2`, the scalar `s_2` (1-based `s_3`) equals `-1 / 6`. -/
theorem ex23Mat2_sScalar : sScalar ex23Graph ex23Mat2 2 = -1 / 6 := by
  have hfilt : Finset.univ.filter
      (fun k : Fin 4 ↦ ex23Graph.Adj (2 : Fin 4).castSucc k.castSucc) = {1, 3} := by decide
  rw [sScalar_eq_of_filter ex23Graph ex23Mat2 2 {1, 3} hfilt]; norm_num [ex23Mat2_apply]

/-- For `ex23Mat2`, `s_2 ≠ 0`. -/
theorem ex23Mat2_sScalar_ne_zero : sScalar ex23Graph ex23Mat2 2 ≠ 0 := by
  rw [ex23Mat2_sScalar]; norm_num

/-- For `ex23Mat1`, `s_2 = 0`. -/
theorem ex23Mat1_sScalar_eq_zero : sScalar ex23Graph ex23Mat1 2 = 0 := by
  have hfilt : Finset.univ.filter
      (fun k : Fin 4 ↦ ex23Graph.Adj (2 : Fin 4).castSucc k.castSucc) = {1, 3} := by decide
  rw [sScalar_eq_of_filter ex23Graph ex23Mat1 2 {1, 3} hfilt]; norm_num [ex23Mat1_apply]

/-- The new edge set `newEdgesH ex23Graph ex23Mat1 2` equals `{s(1, 4), s(3, 4)}`. -/
theorem ex23Mat1_newEdgesH : newEdgesH ex23Graph ex23Mat1 2 = {s(1, 4), s(3, 4)} := by
  rw [ex23Mat1_def]
  refine newEdgesH_eq_of_int ex23Graph _ 2 _ fun u v ↦ ?_
  fin_cases u <;> fin_cases v <;> decide

/-- The new edge set `newEdgesH ex23Graph ex23Mat2 2` equals `{s(1, 4), s(3, 4)}`. -/
theorem ex23Mat2_newEdgesH : newEdgesH ex23Graph ex23Mat2 2 = {s(1, 4), s(3, 4)} := by
  rw [ex23Mat2_def]
  refine newEdgesH_eq_of_int ex23Graph _ 2 _ fun u v ↦ ?_
  fin_cases u <;> fin_cases v <;> decide

/-- Exact edge set of `ex23Mat2.pinv.symmSupportGraph`. -/
theorem ex23Mat2_pinv_edgeSet :
    ex23Mat2.pinv.symmSupportGraph.edgeSet =
      {s(0, 1), s(1, 2), s(2, 3), s(2, 4), s(1, 4), s(3, 4)} := by
  rw [ex23Mat2_pinv, ex23Pinv2_def]
  refine supportGraph_edgeSet_eq_of_smul_int _ (1 / 24 : ℝ) (by norm_num) _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> decide

/-- The support graph edge set of `ex23Mat2.pinv` equals
`ex23Graph.edgeSet ∪ newEdgesH ex23Graph ex23Mat2 2`. -/
theorem ex23Mat2_pinv_edgeSet_eq_union :
    ex23Mat2.pinv.symmSupportGraph.edgeSet =
      ex23Graph.edgeSet ∪ newEdgesH ex23Graph ex23Mat2 2 := by
  rw [ex23Mat2_pinv_edgeSet, ex23Mat2_newEdgesH]
  ext e; induction e using Sym2.ind with
  | _ u v => fin_cases u <;> fin_cases v <;> simp [SimpleGraph.mem_edgeSet]

/-- Exact edge set of `ex23Mat1.pinv.symmSupportGraph`. -/
theorem ex23Mat1_pinv_edgeSet :
    ex23Mat1.pinv.symmSupportGraph.edgeSet = {s(0, 1), s(1, 2), s(2, 3), s(1, 4), s(3, 4)} := by
  rw [ex23Mat1_pinv, ex23Pinv1_def]
  refine supportGraph_edgeSet_eq_of_smul_int _ (1 / 4 : ℝ) (by norm_num) _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> decide

/-- The support graph edge set of `ex23Mat1.pinv` equals
`(ex23Graph.edgeSet \ {s(2, 4)}) ∪ newEdgesH ex23Graph ex23Mat1 2`. -/
theorem ex23Mat1_pinv_edgeSet_eq_sdiff_union :
    ex23Mat1.pinv.symmSupportGraph.edgeSet =
      (ex23Graph.edgeSet \ {s(2, 4)}) ∪ newEdgesH ex23Graph ex23Mat1 2 := by
  rw [ex23Mat1_pinv_edgeSet, ex23Mat1_newEdgesH]
  ext e; induction e using Sym2.ind with
  | _ u v => fin_cases u <;> fin_cases v <;> simp [SimpleGraph.mem_edgeSet]

/-- The three pendant vertices of `ex23Graph` are `0`, `3`, and `4`. -/
theorem ex23Graph_pendants :
    ex23Graph.IsPendant 0 ∧ ex23Graph.IsPendant 3 ∧ ex23Graph.IsPendant 4 := by decide

/-- Deleting vertex `0` (1-based `v_1`) from `ex23Mat1` gives a singular submatrix. -/
theorem ex23Mat1_submatrix_zero_det :
    (ex23Mat1.submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove).det = 0 := by
  rw [ex23Mat1_def]
  exact det_submatrix_map_int_zero_of_mulVec _ (0 : Fin 5).succAbove ![0, 1, 0, 1]
    (by decide) (by decide)

/-- Deleting vertex `3` (1-based `v_4`) from `ex23Mat1` gives a singular submatrix. -/
theorem ex23Mat1_submatrix_three_det :
    (ex23Mat1.submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove).det = 0 := by
  rw [ex23Mat1_def]
  exact det_submatrix_map_int_zero_of_mulVec _ (3 : Fin 5).succAbove ![0, 0, 1, 1]
    (by decide) (by decide)

/-- Deleting vertex `4` (1-based `v_5`) from `ex23Mat1` gives determinant `-4`. -/
theorem ex23Mat1_submatrix_four_det :
    (ex23Mat1.submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove).det = -4 := by
  rw [ex23Mat1_def]
  refine (det_submatrix_map_int_eq _ (4 : Fin 5).succAbove (-4) ?_).trans (by norm_num)
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  decide

/-- Consequently, `leadingPrincipal ex23Mat1` is invertible. -/
theorem ex23Mat1_leadingPrincipal_isUnit : IsUnit (leadingPrincipal ex23Mat1) :=
  leadingPrincipal_isUnit_of_submatrix ex23Mat1 4 (fun i ↦ by fin_cases i <;> rfl)
    (by rw [ex23Mat1_submatrix_four_det]; norm_num)

end Example23AndRemark24

/-! ### 4. Example 2.5 (`\label{ex122}`) -/

section Example25

/-- A 4-vertex star tree `Γ` with edges `{0, 1}`, `{1, 2}`, and `{1, 3}`. -/
def ex25Graph : SimpleGraph (Fin 4) := ex16Graph

/-- Definitional expansion of `ex25Graph`. -/
theorem ex25Graph_def : ex25Graph = ex16Graph := by rfl

/-- Adjacency characterization for `ex25Graph`. -/
@[simp] theorem ex25Graph_adj (u v : Fin 4) :
    ex25Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
  rw [ex25Graph_def, ex16Graph_adj]

/-- Decidability of adjacency in `ex25Graph`. -/
instance instDecidableRelEx25GraphAdj : DecidableRel ex25Graph.Adj :=
  fun u v ↦ decidable_of_iff' _ (ex25Graph_adj u v)

/-- The first `4 × 4` real matrix `ex25Mat1` on `ex25Graph` (`s_1 = 0`). -/
def ex25Mat1 : Matrix (Fin 4) (Fin 4) ℝ :=
  (Matrix.of ![![(0 : ℤ), -3, -21, 3], ![5, 1, 7, -1], ![0, 0, -1, 0],
    ![0, 0, 0, 0]]).map Int.cast

/-- Definitional expansion of `ex25Mat1`. -/
theorem ex25Mat1_def :
    ex25Mat1 = (Matrix.of ![![(0 : ℤ), -3, -21, 3], ![5, 1, 7, -1], ![0, 0, -1, 0],
      ![0, 0, 0, 0]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex25Mat1`. -/
@[simp] theorem ex25Mat1_apply (i j : Fin 4) :
    ex25Mat1 i j = (![![(0 : ℤ), -3, -21, 3], ![5, 1, 7, -1], ![0, 0, -1, 0],
      ![0, 0, 0, 0]] i j : ℝ) := by rfl

/-- The explicit Moore–Penrose pseudoinverse candidate `ex25Pinv1` of `ex25Mat1`. -/
noncomputable def ex25Pinv1 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 30 : ℝ) • (Matrix.of ![![(2 : ℤ), 6, 0, 0], ![-5, 0, 105, 0], ![0, 0, -30, 0],
    ![5, 0, -105, 0]]).map Int.cast

/-- Definitional expansion of `ex25Pinv1`. -/
theorem ex25Pinv1_def :
    ex25Pinv1 = (1 / 30 : ℝ) • (Matrix.of ![![(2 : ℤ), 6, 0, 0], ![-5, 0, 105, 0],
      ![0, 0, -30, 0], ![5, 0, -105, 0]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex25Pinv1`. -/
@[simp] theorem ex25Pinv1_apply (i j : Fin 4) :
    ex25Pinv1 i j = (1 / 30 : ℝ) * (![![(2 : ℤ), 6, 0, 0], ![-5, 0, 105, 0],
      ![0, 0, -30, 0], ![5, 0, -105, 0]] i j : ℝ) := by rfl

/-- The second `4 × 4` real matrix `ex25Mat2` on `ex25Graph` (`s_1 ≠ 0`). -/
def ex25Mat2 : Matrix (Fin 4) (Fin 4) ℝ :=
  (Matrix.of ![![(1 : ℤ), 0, 0, 0], ![2, 1, -1, -1], ![2, 1, 5, -1],
    ![0, 0, 0, 0]]).map Int.cast

/-- Definitional expansion of `ex25Mat2`. -/
theorem ex25Mat2_def :
    ex25Mat2 = (Matrix.of ![![(1 : ℤ), 0, 0, 0], ![2, 1, -1, -1], ![2, 1, 5, -1],
      ![0, 0, 0, 0]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex25Mat2`. -/
@[simp] theorem ex25Mat2_apply (i j : Fin 4) :
    ex25Mat2 i j = (![![(1 : ℤ), 0, 0, 0], ![2, 1, -1, -1], ![2, 1, 5, -1],
      ![0, 0, 0, 0]] i j : ℝ) := by rfl

/-- The explicit Moore–Penrose pseudoinverse candidate `ex25Pinv2` of `ex25Mat2`. -/
noncomputable def ex25Pinv2 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 12 : ℝ) • (Matrix.of ![![(12 : ℤ), 0, 0, 0], ![-12, 5, 1, 0], ![0, -2, 2, 0],
    ![12, -5, -1, 0]]).map Int.cast

/-- Definitional expansion of `ex25Pinv2`. -/
theorem ex25Pinv2_def :
    ex25Pinv2 = (1 / 12 : ℝ) • (Matrix.of ![![(12 : ℤ), 0, 0, 0], ![-12, 5, 1, 0],
      ![0, -2, 2, 0], ![12, -5, -1, 0]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex25Pinv2`. -/
@[simp] theorem ex25Pinv2_apply (i j : Fin 4) :
    ex25Pinv2 i j = (1 / 12 : ℝ) * (![![(12 : ℤ), 0, 0, 0], ![-12, 5, 1, 0],
      ![0, -2, 2, 0], ![12, -5, -1, 0]] i j : ℝ) := by rfl

/-- The graph `ex25Graph` is a tree. -/
theorem ex25Graph_isTree : ex25Graph.IsTree := by
  rw [ex25Graph_def]; exact ex16Graph_isTree

/-- The three pendant vertices of `ex25Graph` are `0`, `2`, and `3`. -/
theorem ex25Graph_pendants :
    ex25Graph.IsPendant 0 ∧ ex25Graph.IsPendant 2 ∧ ex25Graph.IsPendant 3 := by decide

/-- The matrix `ex25Mat1` satisfies the `ex25Graph`-treeangle property. -/
theorem ex25Mat1_hasTreeangle : ex25Mat1.HasTreeangle ex25Graph := by
  rw [ex25Mat1_def]
  exact hasTreeangle_of_int_decide ex25Graph ex25Graph_isTree _ (by decide)

/-- The matrix `ex25Mat2` satisfies the `ex25Graph`-treeangle property. -/
theorem ex25Mat2_hasTreeangle : ex25Mat2.HasTreeangle ex25Graph := by
  rw [ex25Mat2_def]
  exact hasTreeangle_of_int_decide ex25Graph ex25Graph_isTree _ (by decide)

/-- Deleting pendant vertex `0` from `ex25Mat1` yields a singular principal submatrix. -/
theorem ex25Mat1_submatrix_zero_det :
    (ex25Mat1.submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove).det = 0 := by
  rw [ex25Mat1_def]
  refine (det_submatrix_map_int_eq _ (0 : Fin 4).succAbove 0 ?_).trans (by norm_num)
  rw [Matrix.det_fin_three]; decide

/-- Deleting pendant vertex `2` from `ex25Mat1` yields a singular principal submatrix. -/
theorem ex25Mat1_submatrix_two_det :
    (ex25Mat1.submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove).det = 0 := by
  rw [ex25Mat1_def]
  refine (det_submatrix_map_int_eq _ (2 : Fin 4).succAbove 0 ?_).trans (by norm_num)
  rw [Matrix.det_fin_three]; decide

/-- Deleting pendant vertex `3` from `ex25Mat1` gives determinant `-15`. -/
theorem ex25Mat1_submatrix_three_det :
    (ex25Mat1.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove).det = -15 := by
  rw [ex25Mat1_def]
  refine (det_submatrix_map_int_eq _ (3 : Fin 4).succAbove (-15) ?_).trans (by norm_num)
  rw [Matrix.det_fin_three]; decide

/-- Consequently, `leadingPrincipal ex25Mat1` is invertible. -/
theorem ex25Mat1_leadingPrincipal_isUnit : IsUnit (leadingPrincipal ex25Mat1) :=
  leadingPrincipal_isUnit_of_submatrix ex25Mat1 3 (fun i ↦ by fin_cases i <;> rfl)
    (by rw [ex25Mat1_submatrix_three_det]; norm_num)

/-- Deleting pendant vertex `0` from `ex25Mat2` yields a singular principal submatrix. -/
theorem ex25Mat2_submatrix_zero_det :
    (ex25Mat2.submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove).det = 0 := by
  rw [ex25Mat2_def]
  refine (det_submatrix_map_int_eq _ (0 : Fin 4).succAbove 0 ?_).trans (by norm_num)
  rw [Matrix.det_fin_three]; decide

/-- Deleting pendant vertex `2` from `ex25Mat2` yields a singular principal submatrix. -/
theorem ex25Mat2_submatrix_two_det :
    (ex25Mat2.submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove).det = 0 := by
  rw [ex25Mat2_def]
  refine (det_submatrix_map_int_eq _ (2 : Fin 4).succAbove 0 ?_).trans (by norm_num)
  rw [Matrix.det_fin_three]; decide

/-- Deleting pendant vertex `3` from `ex25Mat2` gives determinant `6`. -/
theorem ex25Mat2_submatrix_three_det :
    (ex25Mat2.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove).det = 6 := by
  rw [ex25Mat2_def]
  refine (det_submatrix_map_int_eq _ (3 : Fin 4).succAbove 6 ?_).trans (by norm_num)
  rw [Matrix.det_fin_three]; decide

/-- Consequently, `leadingPrincipal ex25Mat2` is invertible. -/
theorem ex25Mat2_leadingPrincipal_isUnit : IsUnit (leadingPrincipal ex25Mat2) :=
  leadingPrincipal_isUnit_of_submatrix ex25Mat2 3 (fun i ↦ by fin_cases i <;> rfl)
    (by rw [ex25Mat2_submatrix_three_det]; norm_num)

/-- For `ex25Mat1`, `sScalar ex25Graph ex25Mat1 1 = 0`. -/
theorem ex25Mat1_sScalar_eq_zero : sScalar ex25Graph ex25Mat1 1 = 0 := by
  have hfilt : Finset.univ.filter
      (fun k : Fin 3 ↦ ex25Graph.Adj (1 : Fin 3).castSucc k.castSucc) = {0, 2} := by decide
  rw [sScalar_eq_of_filter ex25Graph ex25Mat1 1 {0, 2} hfilt]; norm_num [ex25Mat1_apply]

/-- For `ex25Mat2`, `sScalar ex25Graph ex25Mat2 1 = 5 / 6`. -/
theorem ex25Mat2_sScalar : sScalar ex25Graph ex25Mat2 1 = 5 / 6 := by
  have hfilt : Finset.univ.filter
      (fun k : Fin 3 ↦ ex25Graph.Adj (1 : Fin 3).castSucc k.castSucc) = {0, 2} := by decide
  rw [sScalar_eq_of_filter ex25Graph ex25Mat2 1 {0, 2} hfilt]; norm_num [ex25Mat2_apply]

/-- For `ex25Mat2`, `sScalar ex25Graph ex25Mat2 1 ≠ 0`. -/
theorem ex25Mat2_sScalar_ne_zero : sScalar ex25Graph ex25Mat2 1 ≠ 0 := by
  rw [ex25Mat2_sScalar]; norm_num

/-- The new edge set `newEdgesH ex25Graph ex25Mat1 1` equals `{s(0, 3), s(2, 3)}`. -/
theorem ex25Mat1_newEdgesH : newEdgesH ex25Graph ex25Mat1 1 = {s(0, 3), s(2, 3)} := by
  rw [ex25Mat1_def]
  refine newEdgesH_eq_of_int ex25Graph _ 1 _ fun u v ↦ ?_
  fin_cases u <;> fin_cases v <;> decide

/-- The new edge set `newEdgesH ex25Graph ex25Mat2 1` equals `{s(0, 3), s(2, 3)}`. -/
theorem ex25Mat2_newEdgesH : newEdgesH ex25Graph ex25Mat2 1 = {s(0, 3), s(2, 3)} := by
  rw [ex25Mat2_def]
  refine newEdgesH_eq_of_int ex25Graph _ 1 _ fun u v ↦ ?_
  fin_cases u <;> fin_cases v <;> decide

/-- The Moore–Penrose pseudoinverse of `ex25Mat1` equals `ex25Pinv1`. -/
theorem ex25Mat1_pinv : ex25Mat1.pinv = ex25Pinv1 := by
  rw [ex25Mat1_def, ex25Pinv1_def]
  exact pinv_eq_of_int_witness _ _ 30 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The Moore–Penrose pseudoinverse of `ex25Mat2` equals `ex25Pinv2`. -/
theorem ex25Mat2_pinv : ex25Mat2.pinv = ex25Pinv2 := by
  rw [ex25Mat2_def, ex25Pinv2_def]
  exact pinv_eq_of_int_witness _ _ 12 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact edge set of `ex25Mat1.pinv.symmSupportGraph`. -/
theorem ex25Mat1_pinv_edgeSet :
    ex25Mat1.pinv.symmSupportGraph.edgeSet = {s(0, 1), s(1, 2), s(0, 3), s(2, 3)} := by
  rw [ex25Mat1_pinv, ex25Pinv1_def]
  refine supportGraph_edgeSet_eq_of_smul_int _ (1 / 30 : ℝ) (by norm_num) _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> decide

/-- The support graph edge set of `ex25Mat1.pinv` equals
`(ex25Graph.edgeSet \ {s(1, 3)}) ∪ newEdgesH ex25Graph ex25Mat1 1`. -/
theorem ex25Mat1_pinv_edgeSet_eq_sdiff_union :
    ex25Mat1.pinv.symmSupportGraph.edgeSet =
      (ex25Graph.edgeSet \ {s(1, 3)}) ∪ newEdgesH ex25Graph ex25Mat1 1 := by
  rw [ex25Mat1_pinv_edgeSet, ex25Mat1_newEdgesH]
  ext e; induction e using Sym2.ind with
  | _ u v => fin_cases u <;> fin_cases v <;> simp [SimpleGraph.mem_edgeSet]

/-- Exact edge set of `ex25Mat2.pinv.symmSupportGraph`. -/
theorem ex25Mat2_pinv_edgeSet :
    ex25Mat2.pinv.symmSupportGraph.edgeSet = {s(0, 1), s(1, 2), s(1, 3), s(0, 3), s(2, 3)} := by
  rw [ex25Mat2_pinv, ex25Pinv2_def]
  refine supportGraph_edgeSet_eq_of_smul_int _ (1 / 12 : ℝ) (by norm_num) _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> decide

/-- The support graph edge set of `ex25Mat2.pinv` equals
`ex25Graph.edgeSet ∪ newEdgesH ex25Graph ex25Mat2 1`. -/
theorem ex25Mat2_pinv_edgeSet_eq_union :
    ex25Mat2.pinv.symmSupportGraph.edgeSet =
      ex25Graph.edgeSet ∪ newEdgesH ex25Graph ex25Mat2 1 := by
  rw [ex25Mat2_pinv_edgeSet, ex25Mat2_newEdgesH]
  ext e; induction e using Sym2.ind with
  | _ u v => fin_cases u <;> fin_cases v <;> simp [SimpleGraph.mem_edgeSet]

end Example25

/-! ### 5. Remark 2.7 -/

section Remark27

/-- A singular `5 × 5` real matrix `rem27Mat` satisfying the triangle property. -/
def rem27Mat : Matrix (Fin 5) (Fin 5) ℝ :=
  (Matrix.of ![![(-1 : ℤ), 2, 2, -4, -4], ![1, 1, 1, -2, -2], ![1, 1, -1, 2, 2],
    ![0, 0, 0, 1, 1], ![0, 0, 0, 0, 0]]).map Int.cast

/-- Definitional expansion of `rem27Mat`. -/
theorem rem27Mat_def :
    rem27Mat = (Matrix.of ![![(-1 : ℤ), 2, 2, -4, -4], ![1, 1, 1, -2, -2], ![1, 1, -1, 2, 2],
      ![0, 0, 0, 1, 1], ![0, 0, 0, 0, 0]]).map Int.cast := by rfl

/-- Entrywise evaluation of `rem27Mat`. -/
@[simp] theorem rem27Mat_apply (i j : Fin 5) :
    rem27Mat i j = (![![(-1 : ℤ), 2, 2, -4, -4], ![1, 1, 1, -2, -2], ![1, 1, -1, 2, 2],
      ![0, 0, 0, 1, 1], ![0, 0, 0, 0, 0]] i j : ℝ) := by rfl

/-- The explicit Moore–Penrose pseudoinverse candidate `rem27Pinv` of `rem27Mat`. -/
noncomputable def rem27Pinv : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 6 : ℝ) • (Matrix.of ![![(-2 : ℤ), 4, 0, 0, 0], ![2, -1, 3, 0, 0], ![0, 3, -3, 12, 0],
    ![0, 0, 0, 3, 0], ![0, 0, 0, 3, 0]]).map Int.cast

/-- Definitional expansion of `rem27Pinv`. -/
theorem rem27Pinv_def :
    rem27Pinv = (1 / 6 : ℝ) • (Matrix.of ![![(-2 : ℤ), 4, 0, 0, 0], ![2, -1, 3, 0, 0],
      ![0, 3, -3, 12, 0], ![0, 0, 0, 3, 0], ![0, 0, 0, 3, 0]]).map Int.cast := by rfl

/-- Entrywise evaluation of `rem27Pinv`. -/
@[simp] theorem rem27Pinv_apply (i j : Fin 5) :
    rem27Pinv i j = (1 / 6 : ℝ) * (![![(-2 : ℤ), 4, 0, 0, 0], ![2, -1, 3, 0, 0],
      ![0, 3, -3, 12, 0], ![0, 0, 0, 3, 0], ![0, 0, 0, 3, 0]] i j : ℝ) := by rfl

/-- The matrix `rem27Mat` satisfies the triangle property. -/
theorem rem27Mat_hasTriangleProperty : rem27Mat.HasTriangleProperty := by
  rw [rem27Mat_def]
  exact hasTriangleProperty_of_int_decide _ (by omega) (by decide) (by decide)

/-- The matrix `rem27Mat` is singular (`det = 0`). -/
theorem rem27Mat_det : rem27Mat.det = 0 := by
  rw [rem27Mat_def]
  exact det_map_int_eq_zero_of_mulVec _ ![0, 0, 0, 1, -1] (by decide) (by decide)

/-- The Moore–Penrose pseudoinverse of `rem27Mat` equals `rem27Pinv`. -/
theorem rem27Mat_pinv : rem27Mat.pinv = rem27Pinv := by
  rw [rem27Mat_def, rem27Pinv_def]
  exact pinv_eq_of_int_witness _ _ 6 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The Moore–Penrose pseudoinverse `rem27Mat.pinv` is tridiagonal. -/
theorem rem27Mat_pinv_isTridiagonal : rem27Mat.pinv.IsTridiagonal := by
  rw [rem27Mat_pinv, rem27Pinv_def]
  exact isTridiagonal_of_smul_int_decide _ _ (by decide)

/-- Consequently, `rem27Mat.pinv` is also pentadiagonal. -/
theorem rem27Mat_pinv_isPentadiagonal : rem27Mat.pinv.IsPentadiagonal :=
  rem27Mat_pinv_isTridiagonal.isPentadiagonal

/-- The scalar `sScalar (pathGraph 5) rem27Mat 3` (1-based `s_4`) equals `1`. -/
theorem rem27Mat_sScalar : sScalar (pathGraph 5) rem27Mat 3 = 1 := by
  have hfilt : Finset.univ.filter
      (fun k : Fin 4 ↦ (pathGraph 5).Adj (3 : Fin 4).castSucc k.castSucc) = {2} := by
    ext k; fin_cases k <;> simp [pathGraph_adj]
  rw [sScalar_eq_of_filter (pathGraph 5) rem27Mat 3 {2} hfilt]; norm_num [rem27Mat_apply]

/-- The `(3, 3)` entry (1-based `(4, 4)`) of `rem27Mat.pinv` equals `1 / 2`. -/
theorem rem27Mat_pinv_3_3 : rem27Mat.pinv 3 3 = 1 / 2 := by
  rw [rem27Mat_pinv]; norm_num [rem27Pinv_apply]

/-- Thus `sScalar (pathGraph 5) rem27Mat 3 ≠ 1 / 2` (whereas the source text writes `s_4 = 1 / 2`,
confusing `(A^†)_{44} = 1 / 2` with `s_4 = 1`). -/
theorem rem27Mat_sScalar_ne_half : sScalar (pathGraph 5) rem27Mat 3 ≠ 1 / 2 := by
  rw [rem27Mat_sScalar]; norm_num

/-- Entry `rem27Mat 4 3` (1-based `a_{54}`) equals `0`. -/
theorem rem27Mat_4_3 : rem27Mat 4 3 = 0 := by norm_num [rem27Mat_apply]

/-- Entry `rem27Mat 3 4` (1-based `a_{45}`) equals `1` and is nonzero. -/
theorem rem27Mat_3_4 : rem27Mat 3 4 = 1 ∧ rem27Mat 3 4 ≠ 0 := by norm_num [rem27Mat_apply]

/-- The new edge set `newEdgesH (pathGraph 5) rem27Mat 3` is empty. -/
theorem rem27Mat_newEdgesH : newEdgesH (pathGraph 5) rem27Mat 3 = ∅ := by
  refine newEdgesH_eq_empty (pathGraph 5) rem27Mat 3 rem27Mat_4_3 fun j hj ↦ ?_
  fin_cases j
  · norm_num [rem27Mat_apply]
  · norm_num [rem27Mat_apply]
  · norm_num [rem27Mat_apply]
  · exact (hj.ne rfl).elim

end Remark27

/-! ### 6. Example 2.9 -/

section Example29

/-- A 5-vertex star tree `Γ` centered at `1` (edges `{0, 1}`, `{1, 2}`, `{1, 3}`, `{1, 4}`). -/
def ex29Graph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Adjacency characterization for `ex29Graph`. -/
@[simp] theorem ex29Graph_adj (u v : Fin 5) :
    ex29Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) := by rfl

/-- Decidability of adjacency in `ex29Graph`. -/
instance instDecidableRelEx29GraphAdj : DecidableRel ex29Graph.Adj :=
  fun u v ↦ decidable_of_iff' _ (ex29Graph_adj u v)

/-- A 5-vertex tree `Γ₁` with edges `{0, 1}`, `{1, 2}`, `{1, 3}`, and `{0, 4}`. -/
def ex29Graph1 : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Adjacency characterization for `ex29Graph1`. -/
@[simp] theorem ex29Graph1_adj (u v : Fin 5) :
    ex29Graph1.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) := by rfl

/-- Decidability of adjacency in `ex29Graph1`. -/
instance instDecidableRelEx29Graph1Adj : DecidableRel ex29Graph1.Adj :=
  fun u v ↦ decidable_of_iff' _ (ex29Graph1_adj u v)

/-- A `5 × 5` real matrix `ex29Mat` satisfying the `ex29Graph`-treeangle property. -/
def ex29Mat : Matrix (Fin 5) (Fin 5) ℝ :=
  (Matrix.of ![![(0 : ℤ), 4, 4, -4, 0], ![1, 2, 2, -2, 0], ![0, 0, 2, 0, 0],
    ![0, 0, 0, 2, 0], ![1, 2, 2, -2, 0]]).map Int.cast

/-- Definitional expansion of `ex29Mat`. -/
theorem ex29Mat_def :
    ex29Mat = (Matrix.of ![![(0 : ℤ), 4, 4, -4, 0], ![1, 2, 2, -2, 0], ![0, 0, 2, 0, 0],
      ![0, 0, 0, 2, 0], ![1, 2, 2, -2, 0]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex29Mat`. -/
@[simp] theorem ex29Mat_apply (i j : Fin 5) :
    ex29Mat i j = (![![(0 : ℤ), 4, 4, -4, 0], ![1, 2, 2, -2, 0], ![0, 0, 2, 0, 0],
      ![0, 0, 0, 2, 0], ![1, 2, 2, -2, 0]] i j : ℝ) := by rfl

/-- The explicit Moore–Penrose pseudoinverse candidate `ex29Pinv` of `ex29Mat`. -/
noncomputable def ex29Pinv : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 4 : ℝ) • (Matrix.of ![![(-2 : ℤ), 2, 0, 0, 2], ![1, 0, -2, 2, 0], ![0, 0, 2, 0, 0],
    ![0, 0, 0, 2, 0], ![0, 0, 0, 0, 0]]).map Int.cast

/-- Definitional expansion of `ex29Pinv`. -/
theorem ex29Pinv_def :
    ex29Pinv = (1 / 4 : ℝ) • (Matrix.of ![![(-2 : ℤ), 2, 0, 0, 2], ![1, 0, -2, 2, 0],
      ![0, 0, 2, 0, 0], ![0, 0, 0, 2, 0], ![0, 0, 0, 0, 0]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex29Pinv`. -/
@[simp] theorem ex29Pinv_apply (i j : Fin 5) :
    ex29Pinv i j = (1 / 4 : ℝ) * (![![(-2 : ℤ), 2, 0, 0, 2], ![1, 0, -2, 2, 0],
      ![0, 0, 2, 0, 0], ![0, 0, 0, 2, 0], ![0, 0, 0, 0, 0]] i j : ℝ) := by rfl

/-- The graph `ex29Graph` is a tree. -/
theorem ex29Graph_isTree : ex29Graph.IsTree :=
  isTree_of_decide ex29Graph (by decide) (by decide)

/-- The graph `ex29Graph1` is a tree. -/
theorem ex29Graph1_isTree : ex29Graph1.IsTree :=
  isTree_of_decide ex29Graph1 (by decide) (by decide)

/-- The matrix `ex29Mat` satisfies the `ex29Graph`-treeangle property. -/
theorem ex29Mat_hasTreeangle : ex29Mat.HasTreeangle ex29Graph := by
  rw [ex29Mat_def]
  exact hasTreeangle_of_int_decide ex29Graph ex29Graph_isTree _ (by decide)

/-- The `2 × 2` pair minors along the edges `{0, 1}`, `{1, 2}`, and `{1, 3}` are
`d_{01} = -4`, `d_{12} = 4`, and `d_{13} = 4`. -/
theorem ex29Mat_pairMinors :
    pairMinor ex29Mat 0 1 = -4 ∧ pairMinor ex29Mat 1 2 = 4 ∧ pairMinor ex29Mat 1 3 = 4 := by
  simp only [pairMinor_apply]; norm_num [ex29Mat_apply]

/-- For `ex29Mat`, `sScalar ex29Graph ex29Mat 1 = 0`. -/
theorem ex29Mat_sScalar_eq_zero : sScalar ex29Graph ex29Mat 1 = 0 := by
  have hfilt : Finset.univ.filter
      (fun k : Fin 4 ↦ ex29Graph.Adj (1 : Fin 4).castSucc k.castSucc) = {0, 2, 3} := by decide
  rw [sScalar_eq_of_filter ex29Graph ex29Mat 1 {0, 2, 3} hfilt]; norm_num [ex29Mat_apply]

/-- The new edge set `newEdgesH ex29Graph ex29Mat 1` equals `{s(0, 4)}`. -/
theorem ex29Mat_newEdgesH : newEdgesH ex29Graph ex29Mat 1 = {s(0, 4)} := by
  rw [ex29Mat_def]
  refine newEdgesH_eq_of_int ex29Graph _ 1 _ fun u v ↦ ?_
  fin_cases u <;> fin_cases v <;> decide

/-- The Moore–Penrose pseudoinverse of `ex29Mat` equals `ex29Pinv`. -/
theorem ex29Mat_pinv : ex29Mat.pinv = ex29Pinv := by
  rw [ex29Mat_def, ex29Pinv_def]
  exact pinv_eq_of_int_witness _ _ 4 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The edge set of `ex29Mat.pinv.symmSupportGraph` equals `ex29Graph1.edgeSet`. -/
theorem ex29Mat_pinv_edgeSet : ex29Mat.pinv.symmSupportGraph.edgeSet = ex29Graph1.edgeSet := by
  rw [ex29Mat_pinv, ex29Pinv_def]
  refine supportGraph_edgeSet_eq_of_smul_int _ (1 / 4 : ℝ) (by norm_num) _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [SimpleGraph.mem_edgeSet]

/-- The Moore–Penrose pseudoinverse `ex29Mat.pinv` is strictly `ex29Graph1`-treediagonal. -/
theorem ex29Mat_pinv_isTreediagonal : ex29Mat.pinv.IsTreediagonal ex29Graph1 := by
  rw [ex29Mat_pinv, ex29Pinv_def]
  exact isTreediagonal_of_smul_int_decide ex29Graph1 _ (1 / 4 : ℝ)
    (by norm_num) (by decide) (by decide)

end Example29

/-! ### 7. Example 2.11 -/

section Example211

/-- A 5-vertex tree `Γ` with edges `{0, 1}`, `{1, 2}`, `{2, 3}`, and `{2, 4}`. -/
def ex211Graph : SimpleGraph (Fin 5) := ex23Graph

/-- Definitional expansion of `ex211Graph`. -/
theorem ex211Graph_def : ex211Graph = ex23Graph := by rfl

/-- Adjacency characterization for `ex211Graph`. -/
@[simp] theorem ex211Graph_adj (u v : Fin 5) :
    ex211Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) := by
  rw [ex211Graph_def, ex23Graph_adj]

/-- Decidability of adjacency in `ex211Graph`. -/
instance instDecidableRelEx211GraphAdj : DecidableRel ex211Graph.Adj :=
  fun u v ↦ decidable_of_iff' _ (ex211Graph_adj u v)

/-- A `5 × 5` real matrix `ex211Mat` satisfying the `ex211Graph`-treeangle property. -/
def ex211Mat : Matrix (Fin 5) (Fin 5) ℝ :=
  (Matrix.of ![![(1 : ℤ), -2, -6, 0, -12], ![1, 1, 3, 0, 6], ![0, 0, 1, 0, 2],
    ![0, 0, -1, 1, -2], ![0, 0, 0, 0, 0]]).map Int.cast

/-- Definitional expansion of `ex211Mat`. -/
theorem ex211Mat_def :
    ex211Mat = (Matrix.of ![![(1 : ℤ), -2, -6, 0, -12], ![1, 1, 3, 0, 6], ![0, 0, 1, 0, 2],
      ![0, 0, -1, 1, -2], ![0, 0, 0, 0, 0]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex211Mat`. -/
@[simp] theorem ex211Mat_apply (i j : Fin 5) :
    ex211Mat i j = (![![(1 : ℤ), -2, -6, 0, -12], ![1, 1, 3, 0, 6], ![0, 0, 1, 0, 2],
      ![0, 0, -1, 1, -2], ![0, 0, 0, 0, 0]] i j : ℝ) := by rfl

/-- The explicit Moore–Penrose pseudoinverse candidate `ex211Pinv` of `ex211Mat`. -/
noncomputable def ex211Pinv : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 15 : ℝ) • (Matrix.of ![![(5 : ℤ), 10, 0, 0, 0], ![-5, 5, -45, 0, 0], ![0, 0, 3, 0, 0],
    ![0, 0, 15, 15, 0], ![0, 0, 6, 0, 0]]).map Int.cast

/-- Definitional expansion of `ex211Pinv`. -/
theorem ex211Pinv_def :
    ex211Pinv = (1 / 15 : ℝ) • (Matrix.of ![![(5 : ℤ), 10, 0, 0, 0], ![-5, 5, -45, 0, 0],
      ![0, 0, 3, 0, 0], ![0, 0, 15, 15, 0], ![0, 0, 6, 0, 0]]).map Int.cast := by rfl

/-- Entrywise evaluation of `ex211Pinv`. -/
@[simp] theorem ex211Pinv_apply (i j : Fin 5) :
    ex211Pinv i j = (1 / 15 : ℝ) * (![![(5 : ℤ), 10, 0, 0, 0], ![-5, 5, -45, 0, 0],
      ![0, 0, 3, 0, 0], ![0, 0, 15, 15, 0], ![0, 0, 6, 0, 0]] i j : ℝ) := by rfl

/-- The graph `ex211Graph` is a tree. -/
theorem ex211Graph_isTree : ex211Graph.IsTree := by
  rw [ex211Graph_def]; exact ex23Graph_isTree

/-- The matrix `ex211Mat` satisfies the `ex211Graph`-treeangle property. -/
theorem ex211Mat_hasTreeangle : ex211Mat.HasTreeangle ex211Graph := by
  rw [ex211Mat_def]
  exact hasTreeangle_of_int_decide ex211Graph ex211Graph_isTree _ (by decide)

/-- The Moore–Penrose pseudoinverse of `ex211Mat` equals `ex211Pinv`. -/
theorem ex211Mat_pinv : ex211Mat.pinv = ex211Pinv := by
  rw [ex211Mat_def, ex211Pinv_def]
  exact pinv_eq_of_int_witness _ _ 15 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The Moore–Penrose pseudoinverse `ex211Mat.pinv` is strictly `ex211Graph`-treediagonal. -/
theorem ex211Mat_pinv_isTreediagonal : ex211Mat.pinv.IsTreediagonal ex211Graph := by
  rw [ex211Mat_pinv, ex211Pinv_def]
  exact isTreediagonal_of_smul_int_decide ex211Graph _ (1 / 15 : ℝ)
    (by norm_num) (by decide) (by decide)

end Example211

end Papers.arxiv_2609_25983
