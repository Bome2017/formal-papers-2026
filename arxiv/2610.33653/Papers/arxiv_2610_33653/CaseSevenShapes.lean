module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javaheri, "A new arrangement
   inequality (revised and extended version)", arXiv:2610.33653 (v1),
   https://arxiv.org/abs/2610.33653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2610_33653.CaseEightBoxes
public import Papers.arxiv_2610_33653.CaseSevenBoxes
public import Papers.arxiv_2610_33653.CaseEightEngine
public import Papers.arxiv_2610_33653.CaseEightShapes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Positivity Certificates for the 21 Two-Value Shapes of `n = 7`

This module defines the symmetric `n = 7` objective functional `phi7` and canonical two-value
vectors `n7Vec b c t`, and certifies `0 ≤ phi7 (n7Vec b c t)` across all 21 two-value shapes
(`b, c ≥ 1`, `b + c ≤ 7`) from Remark 5.3 (`\label{rem:n7}`) of Mohammad Javaheri, "A new
arrangement inequality (revised and extended version)" (`arXiv:2610.33653v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.33653».phi7`, `Papers.«arxiv-2610.33653».n7Vec`: symmetric `n = 7`
  functional and canonical two-value test vector.
- `Papers.«arxiv-2610.33653».n7_nonneg_1_1` .. `Papers.«arxiv-2610.33653».n7_nonneg_6_1`:
  nonnegativity on all 21 two-value shapes for `n = 7`.

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 5.3 (`\label{rem:n7}`): `phi7`, `n7Vec`, `n7_nonneg_*`.

-/

@[expose] public section

namespace Papers.arxiv_2610_33653

/-- Symmetric objective functional `Φ_7(y)` for Remark 5.3 (`n = 7`). -/
noncomputable def phi7 (y : Fin 7 → ℝ) : ℝ :=
  (∑ i : Fin 7, y i ^ (3 / 2 : ℝ)) ^ 2 -
    (∑ i : Fin 7, y i) *
      ((5 / 8 : ℝ) * (∑ i : Fin 7, y i ^ 2) + (3 / 56 : ℝ) * (∑ i : Fin 7, y i) ^ 2)

lemma phi7_def (y : Fin 7 → ℝ) :
    phi7 y = (∑ i : Fin 7, y i ^ (3 / 2 : ℝ)) ^ 2 -
      (∑ i : Fin 7, y i) *
        ((5 / 8 : ℝ) * (∑ i : Fin 7, y i ^ 2) + (3 / 56 : ℝ) * (∑ i : Fin 7, y i) ^ 2) := rfl

/-- Canonical `n = 7` vector with `b` ones, `c` entries `t ^ 2`, and `7 - b - c` zeros. -/
def n7Vec (b c : ℕ) (t : ℝ) : Fin 7 → ℝ :=
  fun k ↦ if k.val < b then 1 else if k.val < b + c then t ^ 2 else 0

lemma n7Vec_def (b c : ℕ) (t : ℝ) :
    n7Vec b c t = fun k ↦ if k.val < b then 1 else if k.val < b + c then t ^ 2 else 0 := rfl

private lemma evalPoly1D_nonneg_of_factor_one (p q : Fin 7 → QPair)
    (hfac : ∀ u : ℝ, evalPoly1D p (1 + u) = u ^ 2 * evalPoly1D q u)
    (hlo : checkIntervals1D p (0, 1) (3, 4) [((0, 1), (3, 4))] = true)
    (hmid : checkIntervals1D q (-1, 4) (1, 4) [((-1, 4), (1, 4))] = true)
    (hhi : checkIntervals1D p (5, 4) (2, 1) [((5, 4), (2, 1))] = true)
    (hinf : checkIntervals1D (revPoly1D p) (0, 1) (1, 2) n7IvsInf_1_1 = true)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ evalPoly1D p t := by
  rcases le_or_gt t (3 / 4) with ht1 | ht1
  · exact (pos_on_Icc_of_checkIntervals1D p (0, 1) (3, 4) [((0, 1), (3, 4))] hlo t
      ⟨by simpa [qToRat_def] using ht, by norm_num [qToRat_def]; linarith⟩).le
  · rcases le_or_gt t (5 / 4) with ht2 | ht2
    · have hu : t - 1 ∈ Set.Icc (qToRat (-1, 4) : ℝ) (qToRat (1, 4) : ℝ) := by
        norm_num [qToRat_def]; constructor <;> linarith
      have hq := (pos_on_Icc_of_checkIntervals1D q (-1, 4) (1, 4) [((-1, 4), (1, 4))] hmid
        (t - 1) hu).le
      have hshift := hfac (t - 1)
      simp only [add_sub_cancel] at hshift
      rw [hshift]
      exact mul_nonneg (sq_nonneg _) hq
    · rcases le_or_gt t 2 with ht3 | ht3
      · exact (pos_on_Icc_of_checkIntervals1D p (5, 4) (2, 1) [((5, 4), (2, 1))] hhi t
          ⟨by norm_num [qToRat_def]; linarith, by norm_num [qToRat_def]; linarith⟩).le
      · have ht_pos : 0 < t := by linarith
        have hinv_mem : 1 / t ∈ Set.Icc (qToRat (0, 1) : ℝ) (qToRat (1, 2) : ℝ) := by
          norm_num [qToRat_def]
          exact ⟨by positivity, inv_le_comm₀ (by norm_num) ht_pos |>.mp (by norm_num; linarith)⟩
        have hrev := pos_on_Icc_of_checkIntervals1D (revPoly1D p) (0, 1) (1, 2)
          n7IvsInf_1_1 hinf (1 / t) hinv_mem
        have hmul : 0 < t ^ 6 * evalPoly1D (revPoly1D p) (1 / t) :=
          mul_pos (pow_pos ht_pos 6) hrev
        rw [evalPoly1D_revPoly1D p ht_pos.ne'] at hmul
        exact hmul.le

lemma n7_nonneg_1_1 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 1 1 t) := by
  have heq : phi7 (n7Vec 1 1 t) = evalPoly1D n7Poly_1_1 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_1_1_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  exact (pos_on_Ici_of_checkIntervals1D n7Poly_1_1 n7Ivs02_1_1 n7IvsInf_1_1
    (by decide) (by decide) t ht).le

lemma n7_nonneg_1_2 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 1 2 t) := by
  have heq : phi7 (n7Vec 1 2 t) = evalPoly1D n7Poly_1_2 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_1_2_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  exact (pos_on_Ici_of_checkIntervals1D n7Poly_1_2 n7Ivs02_1_2 n7IvsInf_1_2
    (by decide) (by decide) t ht).le

lemma n7_nonneg_1_3 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 1 3 t) := by
  have heq : phi7 (n7Vec 1 3 t) = evalPoly1D n7Poly_1_3 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_1_3_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  exact (pos_on_Ici_of_checkIntervals1D n7Poly_1_3 n7Ivs02_1_3 n7IvsInf_1_3
    (by decide) (by decide) t ht).le

lemma n7_nonneg_1_4 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 1 4 t) := by
  have heq : phi7 (n7Vec 1 4 t) = evalPoly1D n7Poly_1_4 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_1_4_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  exact (pos_on_Ici_of_checkIntervals1D n7Poly_1_4 n7Ivs02_1_4 n7IvsInf_1_4
    (by decide) (by decide) t ht).le

lemma n7_nonneg_1_5 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 1 5 t) := by
  have heq : phi7 (n7Vec 1 5 t) = evalPoly1D n7Poly_1_5 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_1_5_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  exact (pos_on_Ici_of_checkIntervals1D n7Poly_1_5 n7Ivs02_1_5 n7IvsInf_1_5
    (by decide) (by decide) t ht).le

lemma n7_nonneg_1_6 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 1 6 t) := by
  have heq : phi7 (n7Vec 1 6 t) = evalPoly1D n7Poly_1_6 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_1_6_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  refine evalPoly1D_nonneg_of_factor_one n7Poly_1_6 n7FactorOne_1_6 (fun u ↦ ?_)
    (by decide) (by decide) (by decide) (by decide) ht
  simp only [evalPoly1D_def, n7Poly_1_6_def, n7FactorOne_1_6_def, poly1DOfList_def, List.getD,
    Fin.sum_univ_seven]
  norm_num
  ring

lemma n7_nonneg_2_1 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 2 1 t) := by
  have heq : phi7 (n7Vec 2 1 t) = evalPoly1D n7Poly_2_1 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_2_1_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  exact (pos_on_Ici_of_checkIntervals1D n7Poly_2_1 n7Ivs02_2_1 n7IvsInf_2_1
    (by decide) (by decide) t ht).le

lemma n7_nonneg_2_2 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 2 2 t) := by
  have heq : phi7 (n7Vec 2 2 t) = evalPoly1D n7Poly_2_2 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_2_2_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  exact (pos_on_Ici_of_checkIntervals1D n7Poly_2_2 n7Ivs02_2_2 n7IvsInf_2_2
    (by decide) (by decide) t ht).le

lemma n7_nonneg_2_3 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 2 3 t) := by
  have heq : phi7 (n7Vec 2 3 t) = evalPoly1D n7Poly_2_3 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_2_3_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  exact (pos_on_Ici_of_checkIntervals1D n7Poly_2_3 n7Ivs02_2_3 n7IvsInf_2_3
    (by decide) (by decide) t ht).le

lemma n7_nonneg_2_4 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 2 4 t) := by
  have heq : phi7 (n7Vec 2 4 t) = evalPoly1D n7Poly_2_4 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_2_4_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  exact (pos_on_Ici_of_checkIntervals1D n7Poly_2_4 n7Ivs02_2_4 n7IvsInf_2_4
    (by decide) (by decide) t ht).le

lemma n7_nonneg_2_5 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 2 5 t) := by
  have heq : phi7 (n7Vec 2 5 t) = evalPoly1D n7Poly_2_5 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_2_5_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  refine evalPoly1D_nonneg_of_factor_one n7Poly_2_5 n7FactorOne_2_5 (fun u ↦ ?_)
    (by decide) (by decide) (by decide) (by decide) ht
  simp only [evalPoly1D_def, n7Poly_2_5_def, n7FactorOne_2_5_def, poly1DOfList_def, List.getD,
    Fin.sum_univ_seven]
  norm_num
  ring

lemma n7_nonneg_3_1 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 3 1 t) := by
  have heq : phi7 (n7Vec 3 1 t) = evalPoly1D n7Poly_3_1 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_3_1_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  exact (pos_on_Ici_of_checkIntervals1D n7Poly_3_1 n7Ivs02_3_1 n7IvsInf_3_1
    (by decide) (by decide) t ht).le

lemma n7_nonneg_3_2 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 3 2 t) := by
  have heq : phi7 (n7Vec 3 2 t) = evalPoly1D n7Poly_3_2 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_3_2_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  exact (pos_on_Ici_of_checkIntervals1D n7Poly_3_2 n7Ivs02_3_2 n7IvsInf_3_2
    (by decide) (by decide) t ht).le

lemma n7_nonneg_3_3 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 3 3 t) := by
  have heq : phi7 (n7Vec 3 3 t) = evalPoly1D n7Poly_3_3 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_3_3_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  exact (pos_on_Ici_of_checkIntervals1D n7Poly_3_3 n7Ivs02_3_3 n7IvsInf_3_3
    (by decide) (by decide) t ht).le

lemma n7_nonneg_3_4 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 3 4 t) := by
  have heq : phi7 (n7Vec 3 4 t) = evalPoly1D n7Poly_3_4 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_3_4_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  refine evalPoly1D_nonneg_of_factor_one n7Poly_3_4 n7FactorOne_3_4 (fun u ↦ ?_)
    (by decide) (by decide) (by decide) (by decide) ht
  simp only [evalPoly1D_def, n7Poly_3_4_def, n7FactorOne_3_4_def, poly1DOfList_def, List.getD,
    Fin.sum_univ_seven]
  norm_num
  ring

lemma n7_nonneg_4_1 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 4 1 t) := by
  have heq : phi7 (n7Vec 4 1 t) = evalPoly1D n7Poly_4_1 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_4_1_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  exact (pos_on_Ici_of_checkIntervals1D n7Poly_4_1 n7Ivs02_4_1 n7IvsInf_4_1
    (by decide) (by decide) t ht).le

lemma n7_nonneg_4_2 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 4 2 t) := by
  have heq : phi7 (n7Vec 4 2 t) = evalPoly1D n7Poly_4_2 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_4_2_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  exact (pos_on_Ici_of_checkIntervals1D n7Poly_4_2 n7Ivs02_4_2 n7IvsInf_4_2
    (by decide) (by decide) t ht).le

lemma n7_nonneg_4_3 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 4 3 t) := by
  have heq : phi7 (n7Vec 4 3 t) = evalPoly1D n7Poly_4_3 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_4_3_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  refine evalPoly1D_nonneg_of_factor_one n7Poly_4_3 n7FactorOne_4_3 (fun u ↦ ?_)
    (by decide) (by decide) (by decide) (by decide) ht
  simp only [evalPoly1D_def, n7Poly_4_3_def, n7FactorOne_4_3_def, poly1DOfList_def, List.getD,
    Fin.sum_univ_seven]
  norm_num
  ring

lemma n7_nonneg_5_1 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 5 1 t) := by
  have heq : phi7 (n7Vec 5 1 t) = evalPoly1D n7Poly_5_1 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_5_1_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  exact (pos_on_Ici_of_checkIntervals1D n7Poly_5_1 n7Ivs02_5_1 n7IvsInf_5_1
    (by decide) (by decide) t ht).le

lemma n7_nonneg_5_2 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 5 2 t) := by
  have heq : phi7 (n7Vec 5 2 t) = evalPoly1D n7Poly_5_2 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_5_2_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  refine evalPoly1D_nonneg_of_factor_one n7Poly_5_2 n7FactorOne_5_2 (fun u ↦ ?_)
    (by decide) (by decide) (by decide) (by decide) ht
  simp only [evalPoly1D_def, n7Poly_5_2_def, n7FactorOne_5_2_def, poly1DOfList_def, List.getD,
    Fin.sum_univ_seven]
  norm_num
  ring

lemma n7_nonneg_6_1 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi7 (n7Vec 6 1 t) := by
  have heq : phi7 (n7Vec 6 1 t) = evalPoly1D n7Poly_6_1 t := by
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := sq_rpow_three_halves ht
    simp only [phi7, evalPoly1D_def, n7Poly_6_1_def, poly1DOfList_def, List.getD, n7Vec,
      Fin.sum_univ_seven]
    norm_num
    rw [ht3]
    ring
  rw [heq]
  refine evalPoly1D_nonneg_of_factor_one n7Poly_6_1 n7FactorOne_6_1 (fun u ↦ ?_)
    (by decide) (by decide) (by decide) (by decide) ht
  simp only [evalPoly1D_def, n7Poly_6_1_def, n7FactorOne_6_1_def, poly1DOfList_def, List.getD,
    Fin.sum_univ_seven]
  norm_num
  ring

end Papers.arxiv_2610_33653
