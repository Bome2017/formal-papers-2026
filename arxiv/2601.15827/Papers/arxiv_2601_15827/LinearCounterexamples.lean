module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuntal Banerjee, Anubrato Bhattacharyya,
   Krishnendu Gongopadhyay, Subhamoy Mondal, "Reversibility and symmetry of affine toral
   automorphisms", arXiv:2601.15827 (v2), https://arxiv.org/abs/2601.15827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15827.LinearReversibility
public import Papers.arxiv_2601_15827.Preliminaries

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Linear and Projective Reversibility Counterexamples for `arXiv:2601.15827v2`

This module provides `sorry`-free Lean 4 counterexamples and universal refutation witnesses for the
linear and projective reversibility statements in Sections 2 and 3 of
`main.tex` (`arXiv:2601.15827v2`), proved with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 2 (`Definition 2.2` `|c(A)|` sign witnesses)**:
   - `[[1, 1], [1, 0]]` (`det = -1`, `tr = 1`, `|c(A)| = 1 < 4`) satisfies `IsPaperElliptic A`
     yet is neither reversible nor strongly reversible in `GL (Fin 2) ℤ` or `AffTorus`
     (`paperElliptic_det_neg_one_witness`, `not_gl2Z_strong_paperElliptic_literal`).
   - `[[1, 1], [2, 1]]` (`det = -1`, `tr = 2`, `|c(A)| = 4`) satisfies `IsPaperParabolic A`
     yet is neither reversible nor strongly reversible in `GL (Fin 2) ℤ` or `AffTorus`
     (`paperParabolic_det_neg_one_witness`, `not_gl2Z_strong_paperParabolic_literal`).
2. **Section 3**: `[[4, -5], [1, -1]]` (`det = 1`, `tr = 3`, `|c(A)| = 9 > 4`)
   is hyperbolic, conjugate to `[[2, 1], [1, 1]]`, and reversible in `PGL2Z`, yet its two fixed
   points on `OnePoint ℝ` form neither a reciprocal nor a symmetric pair
   (`pgl_rev_non_reciprocal_witness`, `not_pgl2Z_isRealElem_iff_literal`,
   `not_pgl2Z_isRealElem_iff_paperHyperbolic_literal`).
3. **Section 3 (`\label{GL2Z-strong}`(2))**: `[[2, 1], [5, 2]]` (`det = -1`, `tr = 4`,
   `|c(A)| = 16 > 4`, `a = d = 2`) is hyperbolic under both `IsHyperbolic` and `IsPaperHyperbolic`
   and reversible in `PGL2Z` (`matRefl * A * matRefl⁻¹ = -A⁻¹`) with symmetric fixed points
   `±1/√5`, yet is neither reversible nor strongly reversible in `GL (Fin 2) ℤ` or `AffTorus`
   (`det_neg_one_hyp_witness`, `not_gl2Z_strong_hyp_literal`, `not_gl2Z_strong_paperHyp_literal`).

## Main declarations

* `Papers.arxiv_2601_15827.paperElliptic_det_neg_one_witness`,
  `Papers.arxiv_2601_15827.not_gl2Z_strong_paperElliptic_literal`,
  `Papers.arxiv_2601_15827.paperParabolic_det_neg_one_witness`,
  `Papers.arxiv_2601_15827.not_gl2Z_strong_paperParabolic_literal`
* `Papers.arxiv_2601_15827.pgl_rev_non_reciprocal_witness`,
  `Papers.arxiv_2601_15827.not_pgl2Z_isRealElem_iff_literal`,
  `Papers.arxiv_2601_15827.not_pgl2Z_isRealElem_iff_paperHyperbolic_literal`
* `Papers.arxiv_2601_15827.det_neg_one_hyp_witness`,
  `Papers.arxiv_2601_15827.not_gl2Z_strong_hyp_literal`,
  `Papers.arxiv_2601_15827.not_gl2Z_strong_paperHyp_literal`
-/

public section

noncomputable section

open PaperLib Set
open scoped Matrix OnePoint

namespace Papers.arxiv_2601_15827

private lemma not_isRealElem_of_det_neg_one_sq_ne_one {A : GL (Fin 2) ℤ}
    (hdet : A.val.det = -1) (h00 : (A ^ 2).val 0 0 ≠ 1) :
    ¬ Group.IsRealElem A ∧ ¬ Group.IsStronglyRealElem A ∧
      ¬ Group.IsRealElem (mkAff A 0) ∧ ¬ Group.IsStronglyRealElem (mkAff A 0) := by
  have hAsq : A ^ 2 ≠ 1 := fun h ↦ h00 (by rw [h]; simp)
  have hnotReal : ¬ Group.IsRealElem A := by
    intro h
    rcases (gl2Z_isRealElem_iff A).mp h with ⟨_, hsq⟩ | ⟨hdet1, _⟩
    · exact hAsq hsq
    · omega
  have hnotAffReal : ¬ Group.IsRealElem (mkAff A 0) := by
    rintro ⟨g, hg⟩
    apply hnotReal
    refine ⟨affLinear g, ?_⟩
    simpa [affLinear_mul, affLinear_inv] using congrArg affLinear hg
  exact ⟨hnotReal, fun h ↦ hnotReal h.isRealElem, hnotAffReal, fun h ↦ hnotAffReal h.isRealElem⟩

/-! ### 1. Definition 2.2 `|c(A)|` sign witnesses for elliptic and parabolic matrices -/

/-- `mkGL2 1 1 1 0` (`det = -1`, `tr = 1`, `|c(A)| = 1 < 4`) satisfies `IsPaperElliptic A`,
yet is neither reversible nor strongly reversible in `GL (Fin 2) ℤ` or `AffTorus`. -/
theorem paperElliptic_det_neg_one_witness :
    let A := mkGL2 1 1 1 0 (by decide)
    IsPaperElliptic A ∧
      ¬ Group.IsRealElem A ∧
      ¬ Group.IsStronglyRealElem A ∧
      ¬ Group.IsRealElem (mkAff A 0) ∧
      ¬ Group.IsStronglyRealElem (mkAff A 0) := by
  intro A
  have hell : IsPaperElliptic A := by
    rw [isPaperElliptic_iff, Matrix.trace_fin_two]
    simp [A]
  have hdet : A.val.det = -1 := by simp [A]
  have h00 : (A ^ 2).val 0 0 ≠ 1 := by
    have hval : (A ^ 2).val 0 0 = 2 := by decide
    omega
  exact ⟨hell, not_isRealElem_of_det_neg_one_sq_ne_one hdet h00⟩

/-- Universal refutation of strong reversibility under the literal `|c(A)| < 4` elliptic
condition (`IsPaperElliptic`): `mkGL2 1 1 1 0` (`det = -1`, `|c(A)| = 1 < 4`) is not strongly
reversible in `GL (Fin 2) ℤ`. -/
theorem not_gl2Z_strong_paperElliptic_literal :
    ¬ ∀ A : GL (Fin 2) ℤ, IsPaperElliptic A → Group.IsStronglyRealElem A := by
  intro h
  obtain ⟨hell, _, hnotStrong, _⟩ := paperElliptic_det_neg_one_witness
  exact hnotStrong (h _ hell)

/-- `mkGL2 1 1 2 1` (`det = -1`, `tr = 2`, `|c(A)| = 4`) satisfies `IsPaperParabolic A`,
yet is neither reversible nor strongly reversible in `GL (Fin 2) ℤ` or `AffTorus`. -/
theorem paperParabolic_det_neg_one_witness :
    let A := mkGL2 1 1 2 1 (by decide)
    IsPaperParabolic A ∧
      ¬ Group.IsRealElem A ∧
      ¬ Group.IsStronglyRealElem A ∧
      ¬ Group.IsRealElem (mkAff A 0) ∧
      ¬ Group.IsStronglyRealElem (mkAff A 0) := by
  intro A
  have hpar : IsPaperParabolic A := by
    rw [isPaperParabolic_iff, Matrix.trace_fin_two]
    simp [A]
  have hdet : A.val.det = -1 := by simp [A]
  have h00 : (A ^ 2).val 0 0 ≠ 1 := by
    have hval : (A ^ 2).val 0 0 = 3 := by decide
    omega
  exact ⟨hpar, not_isRealElem_of_det_neg_one_sq_ne_one hdet h00⟩

/-- Universal refutation of strong reversibility under the literal `|c(A)| = 4` parabolic
condition (`IsPaperParabolic`): `mkGL2 1 1 2 1` (`det = -1`, `|c(A)| = 4`) is not strongly
reversible in `GL (Fin 2) ℤ`. -/
theorem not_gl2Z_strong_paperParabolic_literal :
    ¬ ∀ A : GL (Fin 2) ℤ, IsPaperParabolic A → Group.IsStronglyRealElem A := by
  intro h
  obtain ⟨hpar, _, hnotStrong, _⟩ := paperParabolic_det_neg_one_witness
  exact hnotStrong (h _ hpar)

/-! ### 2. Non-reciprocal fixed-point witness for projective reversibility -/

/-- `mkGL2 4 (-5) 1 (-1)` is hyperbolic, conjugate in `GL (Fin 2) ℤ` to `mkGL2 2 1 1 1`, and
reversible in `PGL2Z`, yet has no pair of distinct fixed points on `OnePoint ℝ` forming a
reciprocal or symmetric pair. -/
theorem pgl_rev_non_reciprocal_witness :
    let A := mkGL2 4 (-5) 1 (-1) (by decide)
    IsHyperbolic A ∧
      IsConj (mkGL2 2 1 1 1 (by decide)) A ∧
      Group.IsRealElem (Matrix.ProjGenLinGroup.mk A : PGL2Z) ∧
      ¬ ∃ p1 p2 : OnePoint ℝ, p1 ≠ p2 ∧
        IsMobiusFixedPoint A p1 ∧ IsMobiusFixedPoint A p2 ∧
        (IsReciprocalPair p1 p2 ∨ IsSymmetricPair p1 p2) := by
  intro A
  have hhyp : IsHyperbolic A := by
    rw [isHyperbolic_iff]; right
    have hdet : A.val.det = 1 := by simp [A]
    have htr : A.val.trace = 3 := by simp [A, Matrix.trace_fin_two]
    rw [hdet, htr]; norm_num
  let B := mkGL2 2 1 1 1 (by decide)
  let C := mkGL2 1 2 0 1 (by decide)
  have hconj : IsConj B A := isConj_iff.mpr ⟨C, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  have hBreal : Group.IsRealElem B := ⟨matRot, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  have hpgl : Group.IsRealElem (Matrix.ProjGenLinGroup.mk A : PGL2Z) := by
    obtain ⟨R, hR⟩ := hBreal.of_isConj hconj
    refine ⟨Matrix.ProjGenLinGroup.mk R, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, hR]
  refine ⟨hhyp, hconj, hpgl, ?_⟩
  rintro ⟨p1, p2, hpne, hp1, hp2, hpair⟩
  have hnot_infty : ∀ p : OnePoint ℝ, IsMobiusFixedPoint A p → p ≠ ∞ := by
    intro p hp hinf; subst hinf; rw [isMobiusFixedPoint_def, mobiusAct_infty] at hp
    simp only [A, mkGL2_val_zero_zero, mkGL2_val_one_zero, Int.cast_ofNat, Int.cast_one,
      one_ne_zero, ↓reduceIte] at hp
    exact OnePoint.coe_ne_infty _ hp
  obtain ⟨x1, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (hnot_infty p1 hp1)
  obtain ⟨x2, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (hnot_infty p2 hp2)
  have hxne : x1 ≠ x2 := fun h ↦ hpne (by rw [h])
  have hquad : ∀ x : ℝ, IsMobiusFixedPoint A (x : OnePoint ℝ) → x ^ 2 - 5 * x + 5 = 0 := by
    intro x hx; rw [isMobiusFixedPoint_def, mobiusAct_coe] at hx
    simp only [A, mkGL2_val_zero_zero, mkGL2_val_zero_one, mkGL2_val_one_zero,
      mkGL2_val_one_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one, one_mul] at hx
    by_cases hden : x + (-1 : ℝ) = 0
    · simp only [hden, ↓reduceIte] at hx; exact False.elim (OnePoint.infty_ne_coe x hx)
    · simp only [hden, ↓reduceIte, OnePoint.coe_eq_coe] at hx
      have hdiv : (4 * x + -5) / (x + -1) = x := hx
      rw [div_eq_iff hden] at hdiv; linarith
  have hq1 := hquad x1 hp1; have hq2 := hquad x2 hp2
  have hfac : (x1 - x2) * (x1 + x2 - 5) = 0 := by linear_combination hq1 - hq2
  have hsum : x1 + x2 = 5 := by
    have := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hxne); linarith
  have hprod : x1 * x2 = 5 := by linear_combination -hq1 + x1 * hsum
  rcases hpair with hrec | hsym
  · rw [isReciprocalPair_def] at hrec; rcases hrec with hI1 | hI2
    · have hm1 : involutionI1 (x1 : OnePoint ℝ) ∈ ({↑x1, ↑x2} : Set (OnePoint ℝ)) :=
        hI1 ▸ ⟨↑x1, Or.inl rfl, rfl⟩
      by_cases hx1 : x1 = 0
      · rw [hx1] at hq1; norm_num at hq1
      · simp only [involutionI1_def, hx1, ↓reduceIte, mem_insert_iff, mem_singleton_iff,
          OnePoint.coe_eq_coe] at hm1
        rcases hm1 with h1 | h2
        · have hx1sq : x1 ^ 2 = 1 := by
            have := congrArg (· * x1) h1; field_simp [hx1] at this; linarith
          have hx1eq : x1 = 6 / 5 := by linarith
          rw [hx1eq] at hq1; norm_num at hq1
        · have hx12 : x1 * x2 = 1 := by
            have := congrArg (· * x1) h2; field_simp [hx1] at this; linarith
          linarith
    · have hm1 : involutionI2 (x1 : OnePoint ℝ) ∈ ({↑x1, ↑x2} : Set (OnePoint ℝ)) :=
        hI2 ▸ ⟨↑x1, Or.inl rfl, rfl⟩
      by_cases hx1 : x1 = 0
      · rw [hx1] at hq1; norm_num at hq1
      · simp only [involutionI2_def, hx1, ↓reduceIte, mem_insert_iff, mem_singleton_iff,
          OnePoint.coe_eq_coe] at hm1
        rcases hm1 with h1 | h2
        · have hx1sq : x1 ^ 2 = -1 := by
            have := congrArg (· * x1) h1; field_simp [hx1] at this; linarith
          nlinarith [sq_nonneg x1]
        · have hx12 : x1 * x2 = -1 := by
            have := congrArg (· * x1) h2; field_simp [hx1] at this; linarith
          linarith
  · rw [isSymmetricPair_def] at hsym
    have hm1 : negMobius (x1 : OnePoint ℝ) ∈ ({↑x1, ↑x2} : Set (OnePoint ℝ)) :=
      hsym ▸ ⟨↑x1, Or.inl rfl, rfl⟩
    simp only [negMobius_coe, mem_insert_iff, mem_singleton_iff, OnePoint.coe_eq_coe] at hm1
    rcases hm1 with h1 | h2
    · have hx10 : x1 = 0 := by linarith
      rw [hx10] at hq1; norm_num at hq1
    · linarith

/-- Universal refutation of the projective hyperbolic reversibility equivalence without
`PGL2Z`-conjugacy: `mkGL2 4 (-5) 1 (-1)` is hyperbolic and reversible in `PGL2Z`, yet its own
fixed points on `OnePoint ℝ` form neither a reciprocal nor a symmetric pair. -/
theorem not_pgl2Z_isRealElem_iff_literal :
    ¬ ∀ A : GL (Fin 2) ℤ, IsHyperbolic A →
      (Group.IsRealElem (Matrix.ProjGenLinGroup.mk A : PGL2Z) ↔
        ∃ p1 p2 : OnePoint ℝ, p1 ≠ p2 ∧
          IsMobiusFixedPoint A p1 ∧ IsMobiusFixedPoint A p2 ∧
          (IsReciprocalPair p1 p2 ∨ IsSymmetricPair p1 p2)) := by
  intro h
  obtain ⟨hhyp, _, hpgl, hnot⟩ := pgl_rev_non_reciprocal_witness
  exact hnot ((h _ hhyp).mp hpgl)

/-- Universal refutation of the projective hyperbolic reversibility equivalence under
`IsPaperHyperbolic` without `PGL2Z`-conjugacy: `mkGL2 4 (-5) 1 (-1)` has `tr = 3`, `det = 1`,
and `|c(A)| = 9 > 4` and is reversible in `PGL2Z`, yet its own fixed points on `OnePoint ℝ` form
neither a reciprocal nor a symmetric pair. -/
theorem not_pgl2Z_isRealElem_iff_paperHyperbolic_literal :
    ¬ ∀ A : GL (Fin 2) ℤ, IsPaperHyperbolic A →
      (Group.IsRealElem (Matrix.ProjGenLinGroup.mk A : PGL2Z) ↔
        ∃ p1 p2 : OnePoint ℝ, p1 ≠ p2 ∧
          IsMobiusFixedPoint A p1 ∧ IsMobiusFixedPoint A p2 ∧
          (IsReciprocalPair p1 p2 ∨ IsSymmetricPair p1 p2)) := by
  intro h
  obtain ⟨_, _, hpgl, hnot⟩ := pgl_rev_non_reciprocal_witness
  have hphyp : IsPaperHyperbolic (mkGL2 4 (-5) 1 (-1) (by decide)) := by
    rw [isPaperHyperbolic_iff, Matrix.trace_fin_two]
    norm_num
  exact hnot ((h _ hphyp).mp hpgl)

/-! ### 3. Determinant `-1` hyperbolic witnesses -/

/-- `mkGL2 2 1 5 2` (`det = -1`, `tr = 4`, `|c(A)| = 16 > 4`, `a = d = 2`) is hyperbolic under both
`IsHyperbolic` and `IsPaperHyperbolic`, reversible in `PGL2Z` (`matRefl * A * matRefl⁻¹ = -A⁻¹`),
and possesses symmetric fixed points `±1 / √5` on `OnePoint ℝ`, yet is neither reversible nor
strongly reversible in `GL (Fin 2) ℤ` or `AffTorus`. -/
theorem det_neg_one_hyp_witness :
    let A := mkGL2 2 1 5 2 (by decide)
    IsHyperbolic A ∧
      IsPaperHyperbolic A ∧
      A.val 0 0 = A.val 1 1 ∧
      ¬ Group.IsRealElem A ∧
      ¬ Group.IsStronglyRealElem A ∧
      ¬ Group.IsRealElem (mkAff A 0) ∧
      Group.IsRealElem (Matrix.ProjGenLinGroup.mk A : PGL2Z) ∧
      ∃ p1 p2 : OnePoint ℝ, p1 ≠ p2 ∧
        IsMobiusFixedPoint A p1 ∧ IsMobiusFixedPoint A p2 ∧
        IsSymmetricPair p1 p2 := by
  intro A
  have hdet : A.val.det = -1 := by simp [A]
  have hhyp : IsHyperbolic A := (isHyperbolic_iff A).mpr (Or.inl hdet)
  have hphyp : IsPaperHyperbolic A := by
    rw [isPaperHyperbolic_iff, Matrix.trace_fin_two]
    simp [A]
  have h00 : (A ^ 2).val 0 0 ≠ 1 := by
    have hval : (A ^ 2).val 0 0 = 9 := by decide
    omega
  obtain ⟨hnotReal, hnotStrong, hnotAffReal, _⟩ :=
    not_isRealElem_of_det_neg_one_sq_ne_one hdet h00
  have hpglReal : Group.IsRealElem (Matrix.ProjGenLinGroup.mk A : PGL2Z) := by
    refine ⟨Matrix.ProjGenLinGroup.mk matRefl, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, pgl2Z_mk_eq_mk_iff]
    right; ext i j; fin_cases i <;> fin_cases j <;> decide
  refine ⟨hhyp, hphyp, rfl, hnotReal, hnotStrong, hnotAffReal, hpglReal, ?_⟩
  let x1 : ℝ := 1 / Real.sqrt 5; let x2 : ℝ := -(1 / Real.sqrt 5)
  have hsne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hxne : x1 ≠ x2 := fun h ↦ one_div_ne_zero hsne (by dsimp [x1, x2] at h; linarith)
  have hfix : ∀ x : ℝ, 5 * x ^ 2 = 1 → IsMobiusFixedPoint A (x : OnePoint ℝ) := by
    intro x hx
    have hden : (5 : ℝ) * x + 2 ≠ 0 := fun hd0 ↦ by
      have : x = -(2 / 5) := by linarith
      rw [this] at hx; norm_num at hx
    rw [isMobiusFixedPoint_def, mobiusAct_coe]
    simp only [A, mkGL2_val_zero_zero, mkGL2_val_zero_one, mkGL2_val_one_zero,
      mkGL2_val_one_one, Int.cast_ofNat, Int.cast_one, hden, ↓reduceIte,
      OnePoint.coe_eq_coe]
    rw [div_eq_iff hden]
    linear_combination -hx
  have hx1sq : 5 * x1 ^ 2 = 1 := by
    dsimp [x1]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hx2sq : 5 * x2 ^ 2 = 1 := by dsimp [x2]; rw [neg_sq]; exact hx1sq
  refine ⟨↑x1, ↑x2, fun h ↦ hxne (OnePoint.coe_eq_coe.mp h), hfix x1 hx1sq, hfix x2 hx2sq, ?_⟩
  rw [isSymmetricPair_def]; ext z
  simp only [mem_image, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl | rfl, rfl⟩
    · right; rfl
    · left; exact congrArg (fun t : ℝ ↦ (t : OnePoint ℝ)) (neg_neg x1)
  · rintro (rfl | rfl)
    · exact ⟨↑x2, Or.inr rfl, congrArg (fun t : ℝ ↦ (t : OnePoint ℝ)) (neg_neg x1)⟩
    · exact ⟨↑x1, Or.inl rfl, rfl⟩

/-- Universal refutation of the hyperbolic strong-reversibility characterization without
`det(A) = 1`: `mkGL2 2 1 5 2` (`det = -1`) is hyperbolic with equal diagonal entries, yet is not
strongly reversible in `GL (Fin 2) ℤ`. -/
theorem not_gl2Z_strong_hyp_literal :
    ¬ ∀ A : GL (Fin 2) ℤ, IsHyperbolic A →
      (Group.IsStronglyRealElem A ↔
        ∃ B : GL (Fin 2) ℤ, IsConj A B ∧
          (B.val 0 0 = B.val 1 1 ∨ B.val 0 1 = -B.val 1 0)) := by
  intro h
  obtain ⟨hhyp, _, hdiag, _, hnotStrong, _⟩ := det_neg_one_hyp_witness
  exact hnotStrong ((h _ hhyp).mpr ⟨_, IsConj.refl _, Or.inl hdiag⟩)

/-- Universal refutation of the hyperbolic strong-reversibility characterization under
`IsPaperHyperbolic` without `det(A) = 1`: `mkGL2 2 1 5 2` (`det = -1`, `|c(A)| = 16 > 4`) has
equal diagonal entries, yet is not strongly reversible in `GL (Fin 2) ℤ`. -/
theorem not_gl2Z_strong_paperHyp_literal :
    ¬ ∀ A : GL (Fin 2) ℤ, IsPaperHyperbolic A →
      (Group.IsStronglyRealElem A ↔
        ∃ B : GL (Fin 2) ℤ, IsConj A B ∧
          (B.val 0 0 = B.val 1 1 ∨ B.val 0 1 = -B.val 1 0)) := by
  intro h
  obtain ⟨_, hphyp, hdiag, _, hnotStrong, _⟩ := det_neg_one_hyp_witness
  exact hnotStrong ((h _ hphyp).mpr ⟨_, IsConj.refl _, Or.inl hdiag⟩)

end Papers.arxiv_2601_15827
