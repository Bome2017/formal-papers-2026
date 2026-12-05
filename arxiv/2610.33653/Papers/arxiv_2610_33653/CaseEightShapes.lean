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
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2610_33653.CaseEightBoxes
public import Papers.arxiv_2610_33653.CaseEightEngine
public import Papers.arxiv_2610_33653.CaseEightSpec

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Positivity Certificates for the 44 Shapes of `n = 8` and 21 Shapes of `n = 7`

This module certifies positivity (and exact sum-of-squares / isolated-zero behavior) of the
objective functionals `phi8` and `phi7` across all 44 parity-class canonical shapes for `n = 8`
and all 21 two-value shapes for `n = 7` from Section 5.3 and Remark 5.3 of Mohammad Javaheri,
"A new arrangement inequality (revised and extended version)" (`arXiv:2610.33653v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.33653».shapeS`, `Papers.«arxiv-2610.33653».shapeD`,
  `Papers.«arxiv-2610.33653».mkVec8`, `Papers.«arxiv-2610.33653».mkVec8Sq`: canonical parity-class
  shapes for `n = 8`.
- `Papers.«arxiv-2610.33653».zs_pos`, `Papers.«arxiv-2610.33653».zd_pos_1_1` ..
  `Papers.«arxiv-2610.33653».dd_pos_3_1_3_1`: positivity and `SS(4, 4)` equality characterization
  across all 44 `n = 8` shapes.
- `Papers.«arxiv-2610.33653».phi7`, `Papers.«arxiv-2610.33653».n7Vec`,
  `Papers.«arxiv-2610.33653».n7_nonneg_1_1` .. `Papers.«arxiv-2610.33653».n7_nonneg_6_1`:
  nonnegativity across all 21 two-value `n = 7` shapes.

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 5.3: 44-case verification (`zs_pos`, `zd_pos_*`, `ss_pos_*`, `ss_four_four_*`,
  `sd_pos_*`, `dd_pos_*`).
- Section 5.3 (`\label{rem:n7}`): `phi7`, `n7Vec`, `n7_nonneg_*`.

-/

@[expose] public section

namespace Papers.arxiv_2610_33653

/-- Canonical 4-tuple with `b` entries equal to `u` and `4 - b` zeros. -/
def shapeS (b : ℕ) (u : ℝ) : Fin 4 → ℝ :=
  fun k ↦ if k.val < b then u else 0

lemma shapeS_def (b : ℕ) (u : ℝ) : shapeS b u = fun k ↦ if k.val < b then u else 0 := rfl

/-- Canonical 4-tuple with `b` entries `u`, `c` entries `v`, and `4 - b - c` zeros. -/
def shapeD (b c : ℕ) (u v : ℝ) : Fin 4 → ℝ :=
  fun k ↦ if k.val < b then u else if k.val < b + c then v else 0

lemma shapeD_def (b c : ℕ) (u v : ℝ) :
    shapeD b c u v = fun k ↦ if k.val < b then u else if k.val < b + c then v else 0 := rfl

/-- Interleave even (`se`) and odd (`so`) 4-tuples into `Fin 8 → ℝ`. -/
def mkVec8 (se so : Fin 4 → ℝ) : Fin 8 → ℝ :=
  fun i ↦ if Even i.val then se ⟨i.val / 2, by omega⟩ else so ⟨i.val / 2, by omega⟩

lemma mkVec8_def (se so : Fin 4 → ℝ) :
    mkVec8 se so =
      fun i ↦ if Even i.val then se ⟨i.val / 2, by omega⟩ else so ⟨i.val / 2, by omega⟩ := rfl

/-- Squared interleaved 8-tuple `i ↦ (mkVec8 se so i) ^ 2`. -/
def mkVec8Sq (se so : Fin 4 → ℝ) : Fin 8 → ℝ :=
  fun i ↦ (mkVec8 se so i) ^ 2

lemma mkVec8Sq_def (se so : Fin 4 → ℝ) : mkVec8Sq se so = fun i ↦ (mkVec8 se so i) ^ 2 := rfl

lemma sq_rpow_three_halves {u : ℝ} (hu : 0 ≤ u) : (u ^ 2) ^ (3 / 2 : ℝ) = u ^ 3 := by
  rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu]
  rw [show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma phi8_mkVec8Sq (se so : Fin 4 → ℝ) (hse : ∀ k, 0 ≤ se k) (hso : ∀ k, 0 ≤ so k) :
    phi8 (mkVec8Sq se so) =
      (∑ k : Fin 4, se k ^ 3 + ∑ k : Fin 4, so k ^ 3) ^ 2 -
        (∑ k : Fin 4, se k ^ 2 + ∑ k : Fin 4, so k ^ 2) *
          ((99 / 140 : ℝ) * ((∑ k : Fin 4, se k ^ 4 + ∑ k : Fin 4, so k ^ 4) -
            ((∑ k : Fin 4, se k ^ 2) ^ 2 + (∑ k : Fin 4, so k ^ 2) ^ 2) / 4) +
            (∑ k : Fin 4, se k ^ 2) * (∑ k : Fin 4, so k ^ 2) / 2) := by
  have hev0 : Even (0 : ℕ) := by decide
  have hev2 : Even (2 : ℕ) := by decide
  have hev4 : Even (4 : ℕ) := by decide
  have hev6 : Even (6 : ℕ) := by decide
  have hodd1 : ¬ Even (1 : ℕ) := by decide
  have hodd3 : ¬ Even (3 : ℕ) := by decide
  have hodd5 : ¬ Even (5 : ℕ) := by decide
  have hodd7 : ¬ Even (7 : ℕ) := by decide
  have hE : sumEven8 (mkVec8Sq se so) = ∑ k : Fin 4, se k ^ 2 := by
    simp only [sumEven8_def, mkVec8Sq, mkVec8, Fin.sum_univ_four,
      Fin.val_zero, Fin.val_two]
    norm_num [hev0, hev2, hev4, hev6]
  have hO : sumOdd8 (mkVec8Sq se so) = ∑ k : Fin 4, so k ^ 2 := by
    simp only [sumOdd8_def, mkVec8Sq, mkVec8, Fin.sum_univ_four,
      Fin.val_one]
    norm_num [hodd1, hodd3, hodd5, hodd7]
  have hQ : sumSq8 (mkVec8Sq se so) = ∑ k : Fin 4, se k ^ 4 + ∑ k : Fin 4, so k ^ 4 := by
    simp only [sumSq8_def, mkVec8Sq, mkVec8, Fin.sum_univ_eight, Fin.sum_univ_four,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num [hev0, hev2, hev4, hev6, hodd1, hodd3, hodd5, hodd7]
    ring
  have hP : sumPow32_8 (mkVec8Sq se so) = ∑ k : Fin 4, se k ^ 3 + ∑ k : Fin 4, so k ^ 3 := by
    simp only [sumPow32_8_def, mkVec8Sq, mkVec8, Fin.sum_univ_eight, Fin.sum_univ_four,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num [hev0, hev2, hev4, hev6, hodd1, hodd3, hodd5, hodd7]
    rw [sq_rpow_three_halves (hse 0), sq_rpow_three_halves (hso 0),
      sq_rpow_three_halves (hse 1), sq_rpow_three_halves (hso 1),
      sq_rpow_three_halves (hse 2), sq_rpow_three_halves (hso 2),
      sq_rpow_three_halves (hse 3), sq_rpow_three_halves (hso 3)]
    ring
  have hS : ∑ i : Fin 8, mkVec8Sq se so i = ∑ k : Fin 4, se k ^ 2 + ∑ k : Fin 4, so k ^ 2 := by
    rw [sum_fin8_eq_sumEven8_add_sumOdd8, hE, hO]
  rw [phi8_def, kappa0_def, hE, hO, hQ, hP, hS]

lemma shapeS_nonneg {b : ℕ} {u : ℝ} (hu : 0 ≤ u) : ∀ k, 0 ≤ shapeS b u k := fun k ↦ by
  dsimp only [shapeS]; split_ifs <;> [exact hu; exact le_rfl]

lemma shapeD_nonneg {b c : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ k, 0 ≤ shapeD b c u v k := fun k ↦ by
  dsimp only [shapeD]; split_ifs <;> [exact hu; exact hv; exact le_rfl]

lemma zs_pos {b : ℕ} (hb1 : 1 ≤ b) (hb4 : b ≤ 4) :
    0 < phi8 (mkVec8Sq (shapeS 0 0) (shapeS b 1)) := by
  rw [phi8_mkVec8Sq _ _ (shapeS_nonneg le_rfl) (shapeS_nonneg zero_le_one)]
  interval_cases b <;> (simp only [shapeS, Fin.sum_univ_four]; norm_num)

lemma zd_pos_1_1 {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    0 < phi8 (mkVec8Sq (shapeS 0 0) (shapeD 1 1 (1 + p) (1 - p))) := by
  have heq : phi8 (mkVec8Sq (shapeS 0 0) (shapeD 1 1 (1 + p) (1 - p))) =
      evalPoly1D zdPoly_1_1 p := by
    rw [phi8_mkVec8Sq _ _ (shapeS_nonneg le_rfl)
      (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))]
    simp only [evalPoly1D_def, zdPoly_1_1_def, poly1DOfList_def, List.getD,
      shapeS, shapeD, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_of_checkIntervals1D zdPoly_1_1 (-1, 1) (1, 1) zdIntervals (by decide) p
    (by simpa [qToRat_def] using hp)

lemma zd_pos_2_1 {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    0 < phi8 (mkVec8Sq (shapeS 0 0) (shapeD 2 1 (1 + p) (1 - p))) := by
  have heq : phi8 (mkVec8Sq (shapeS 0 0) (shapeD 2 1 (1 + p) (1 - p))) =
      evalPoly1D zdPoly_2_1 p := by
    rw [phi8_mkVec8Sq _ _ (shapeS_nonneg le_rfl)
      (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))]
    simp only [evalPoly1D_def, zdPoly_2_1_def, poly1DOfList_def, List.getD,
      shapeS, shapeD, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_of_checkIntervals1D zdPoly_2_1 (-1, 1) (1, 1) zdIntervals (by decide) p
    (by simpa [qToRat_def] using hp)

lemma zd_pos_2_2 {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    0 < phi8 (mkVec8Sq (shapeS 0 0) (shapeD 2 2 (1 + p) (1 - p))) := by
  have heq : phi8 (mkVec8Sq (shapeS 0 0) (shapeD 2 2 (1 + p) (1 - p))) =
      evalPoly1D zdPoly_2_2 p := by
    rw [phi8_mkVec8Sq _ _ (shapeS_nonneg le_rfl)
      (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))]
    simp only [evalPoly1D_def, zdPoly_2_2_def, poly1DOfList_def, List.getD,
      shapeS, shapeD, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_of_checkIntervals1D zdPoly_2_2 (-1, 1) (1, 1) zdIntervals (by decide) p
    (by simpa [qToRat_def] using hp)

lemma zd_pos_3_1 {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    0 < phi8 (mkVec8Sq (shapeS 0 0) (shapeD 3 1 (1 + p) (1 - p))) := by
  have heq : phi8 (mkVec8Sq (shapeS 0 0) (shapeD 3 1 (1 + p) (1 - p))) =
      evalPoly1D zdPoly_3_1 p := by
    rw [phi8_mkVec8Sq _ _ (shapeS_nonneg le_rfl)
      (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))]
    simp only [evalPoly1D_def, zdPoly_3_1_def, poly1DOfList_def, List.getD,
      shapeS, shapeD, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_of_checkIntervals1D zdPoly_3_1 (-1, 1) (1, 1) zdIntervals (by decide) p
    (by simpa [qToRat_def] using hp)

lemma ss_pos_1_1 {t : ℝ} (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeS 1 1) (shapeS 1 t)) := by
  have heq : phi8 (mkVec8Sq (shapeS 1 1) (shapeS 1 t)) = evalPoly1D ssPoly_1_1 t := by
    rw [phi8_mkVec8Sq _ _ (shapeS_nonneg zero_le_one) (shapeS_nonneg ht)]
    simp only [evalPoly1D_def, ssPoly_1_1_def, poly1DOfList_def, List.getD,
      shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Ici_of_checkIntervals1D ssPoly_1_1 ssIvs02_1_1 ssIvsInf_1_1
    (by decide) (by decide) t ht

lemma ss_pos_1_2 {t : ℝ} (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeS 1 1) (shapeS 2 t)) := by
  have heq : phi8 (mkVec8Sq (shapeS 1 1) (shapeS 2 t)) = evalPoly1D ssPoly_1_2 t := by
    rw [phi8_mkVec8Sq _ _ (shapeS_nonneg zero_le_one) (shapeS_nonneg ht)]
    simp only [evalPoly1D_def, ssPoly_1_2_def, poly1DOfList_def, List.getD,
      shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Ici_of_checkIntervals1D ssPoly_1_2 ssIvs02_1_2 ssIvsInf_1_2
    (by decide) (by decide) t ht

lemma ss_pos_1_3 {t : ℝ} (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeS 1 1) (shapeS 3 t)) := by
  have heq : phi8 (mkVec8Sq (shapeS 1 1) (shapeS 3 t)) = evalPoly1D ssPoly_1_3 t := by
    rw [phi8_mkVec8Sq _ _ (shapeS_nonneg zero_le_one) (shapeS_nonneg ht)]
    simp only [evalPoly1D_def, ssPoly_1_3_def, poly1DOfList_def, List.getD,
      shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Ici_of_checkIntervals1D ssPoly_1_3 ssIvs02_1_3 ssIvsInf_1_3
    (by decide) (by decide) t ht

lemma ss_pos_1_4 {t : ℝ} (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeS 1 1) (shapeS 4 t)) := by
  have heq : phi8 (mkVec8Sq (shapeS 1 1) (shapeS 4 t)) = evalPoly1D ssPoly_1_4 t := by
    rw [phi8_mkVec8Sq _ _ (shapeS_nonneg zero_le_one) (shapeS_nonneg ht)]
    simp only [evalPoly1D_def, ssPoly_1_4_def, poly1DOfList_def, List.getD,
      shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Ici_of_checkIntervals1D ssPoly_1_4 ssIvs02_1_4 ssIvsInf_1_4
    (by decide) (by decide) t ht

lemma ss_pos_2_2 {t : ℝ} (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeS 2 1) (shapeS 2 t)) := by
  have heq : phi8 (mkVec8Sq (shapeS 2 1) (shapeS 2 t)) = evalPoly1D ssPoly_2_2 t := by
    rw [phi8_mkVec8Sq _ _ (shapeS_nonneg zero_le_one) (shapeS_nonneg ht)]
    simp only [evalPoly1D_def, ssPoly_2_2_def, poly1DOfList_def, List.getD,
      shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Ici_of_checkIntervals1D ssPoly_2_2 ssIvs02_2_2 ssIvsInf_2_2
    (by decide) (by decide) t ht

lemma ss_pos_2_3 {t : ℝ} (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeS 2 1) (shapeS 3 t)) := by
  have heq : phi8 (mkVec8Sq (shapeS 2 1) (shapeS 3 t)) = evalPoly1D ssPoly_2_3 t := by
    rw [phi8_mkVec8Sq _ _ (shapeS_nonneg zero_le_one) (shapeS_nonneg ht)]
    simp only [evalPoly1D_def, ssPoly_2_3_def, poly1DOfList_def, List.getD,
      shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Ici_of_checkIntervals1D ssPoly_2_3 ssIvs02_2_3 ssIvsInf_2_3
    (by decide) (by decide) t ht

lemma ss_pos_2_4 {t : ℝ} (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeS 2 1) (shapeS 4 t)) := by
  have heq : phi8 (mkVec8Sq (shapeS 2 1) (shapeS 4 t)) = evalPoly1D ssPoly_2_4 t := by
    rw [phi8_mkVec8Sq _ _ (shapeS_nonneg zero_le_one) (shapeS_nonneg ht)]
    simp only [evalPoly1D_def, ssPoly_2_4_def, poly1DOfList_def, List.getD,
      shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Ici_of_checkIntervals1D ssPoly_2_4 ssIvs02_2_4 ssIvsInf_2_4
    (by decide) (by decide) t ht

lemma ss_pos_3_3 {t : ℝ} (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeS 3 1) (shapeS 3 t)) := by
  have heq : phi8 (mkVec8Sq (shapeS 3 1) (shapeS 3 t)) = evalPoly1D ssPoly_3_3 t := by
    rw [phi8_mkVec8Sq _ _ (shapeS_nonneg zero_le_one) (shapeS_nonneg ht)]
    simp only [evalPoly1D_def, ssPoly_3_3_def, poly1DOfList_def, List.getD,
      shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Ici_of_checkIntervals1D ssPoly_3_3 ssIvs02_3_3 ssIvsInf_3_3
    (by decide) (by decide) t ht

lemma ss_pos_3_4 {t : ℝ} (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeS 3 1) (shapeS 4 t)) := by
  have heq : phi8 (mkVec8Sq (shapeS 3 1) (shapeS 4 t)) = evalPoly1D ssPoly_3_4 t := by
    rw [phi8_mkVec8Sq _ _ (shapeS_nonneg zero_le_one) (shapeS_nonneg ht)]
    simp only [evalPoly1D_def, ssPoly_3_4_def, poly1DOfList_def, List.getD,
      shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Ici_of_checkIntervals1D ssPoly_3_4 ssIvs02_3_4 ssIvsInf_3_4
    (by decide) (by decide) t ht

lemma ss_four_four_eq {t : ℝ} (ht : 0 ≤ t) :
    phi8 (mkVec8Sq (shapeS 4 1) (shapeS 4 t)) =
      16 * (t - 1) ^ 2 * ((t ^ 2 + t) ^ 2 + 2 * t + 1) := by
  have hev4 : Even (4 : ℕ) := by decide
  have hev6 : Even (6 : ℕ) := by decide
  have hodd3 : ¬ Even (3 : ℕ) := by decide
  have hodd5 : ¬ Even (5 : ℕ) := by decide
  have hodd7 : ¬ Even (7 : ℕ) := by decide
  have hv : ∀ i : Fin 8, mkVec8Sq (shapeS 4 1) (shapeS 4 t) i =
      if Even i.val then 1 else t ^ 2 := by
    intro i
    fin_cases i <;> simp [mkVec8Sq, mkVec8, shapeS]
  have hE : sumEven8 (mkVec8Sq (shapeS 4 1) (shapeS 4 t)) = 4 := by
    simp only [sumEven8_def, hv]
    norm_num [hev4, hev6]
  have hO : sumOdd8 (mkVec8Sq (shapeS 4 1) (shapeS 4 t)) = 4 * t ^ 2 := by
    simp only [sumOdd8_def, hv]
    norm_num [hodd3, hodd5, hodd7]
    ring
  have hQ : sumSq8 (mkVec8Sq (shapeS 4 1) (shapeS 4 t)) = 4 + 4 * t ^ 4 := by
    simp only [sumSq8_def, hv, Fin.sum_univ_eight]
    norm_num [hev4, hev6, hodd3, hodd5, hodd7]
    ring
  have hP : sumPow32_8 (mkVec8Sq (shapeS 4 1) (shapeS 4 t)) = 4 + 4 * t ^ (3 : ℝ) := by
    have h1 : (1 : ℝ) ^ (3 / 2 : ℝ) = 1 := Real.one_rpow _
    have ht3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ (3 : ℝ) := by
      rw [← Real.rpow_two t, ← Real.rpow_mul ht]
      congr 1; norm_num
    simp only [sumPow32_8_def, hv, Fin.sum_univ_eight]
    norm_num [hev4, hev6, hodd3, hodd5, hodd7, h1, ht3]
    ring
  have hS : ∑ i : Fin 8, mkVec8Sq (shapeS 4 1) (shapeS 4 t) i = 4 + 4 * t ^ 2 := by
    rw [sum_fin8_eq_sumEven8_add_sumOdd8, hE, hO]
  rw [phi8_def, kappa0_def, hE, hO, hQ, hP, hS]
  norm_cast
  ring

lemma ss_four_four_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ phi8 (mkVec8Sq (shapeS 4 1) (shapeS 4 t)) := by
  rw [ss_four_four_eq ht]; positivity

lemma ss_four_four_eq_zero_imp {t : ℝ} (ht : 0 ≤ t)
    (h : phi8 (mkVec8Sq (shapeS 4 1) (shapeS 4 t)) = 0) : t = 1 := by
  rw [ss_four_four_eq ht] at h
  have hpos : 0 < (t ^ 2 + t) ^ 2 + 2 * t + 1 := by positivity
  have hsq : (t - 1) ^ 2 = 0 := by nlinarith
  linarith [sq_eq_zero_iff.mp hsq]

private lemma pos_on_Icc_Ici_of_boxes (P : Fin 7 → Fin 7 → QPair)
    (boxes02 boxesInf : List Box2D)
    (h02 : checkBoxes2D P (-1, 1) (1, 1) (0, 1) (2, 1) boxes02 = true)
    (hinf : checkBoxes2D (revPoly2D P) (-1, 1) (1, 1) (0, 1) (1, 2) boxesInf = true)
    {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    0 < evalBivPoly P p t := by
  rcases le_or_gt t 2 with ht2 | ht2
  · exact pos_on_box_of_checkBoxes2D P (-1, 1) (1, 1) (0, 1) (2, 1) boxes02 h02
      p (by simpa [qToRat_def] using hp) t ⟨by simpa [qToRat_def] using ht,
        by norm_num [qToRat_def]; linarith⟩
  · have ht_pos : 0 < t := by linarith
    have hinv_mem : 1 / t ∈ Set.Icc (qToRat (0, 1) : ℝ) (qToRat (1, 2) : ℝ) := by
      norm_num [qToRat_def]
      exact ⟨by positivity, inv_le_comm₀ (by norm_num) ht_pos |>.mp (by norm_num; linarith)⟩
    have hrev := pos_on_box_of_checkBoxes2D (revPoly2D P) (-1, 1) (1, 1) (0, 1) (1, 2)
      boxesInf hinf p (by simpa [qToRat_def] using hp) (1 / t) hinv_mem
    have hmul : 0 < t ^ 6 * evalBivPoly (revPoly2D P) p (1 / t) := mul_pos (pow_pos ht_pos 6) hrev
    rwa [evalBivPoly_revPoly2D P p ht_pos.ne'] at hmul

lemma sd_pos_1_1_1 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p)) (shapeS 1 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p)) (shapeS 1 t)) =
      evalBivPoly sdPoly_1_1_1 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_1_1_1_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_Ici_of_boxes sdPoly_1_1_1 sdBoxes02_1_1_1 sdBoxesInf_1_1_1
    (by decide) (by decide) hp ht

lemma sd_pos_1_2_1 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeD 2 1 (1 + p) (1 - p)) (shapeS 1 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 2 1 (1 + p) (1 - p)) (shapeS 1 t)) =
      evalBivPoly sdPoly_1_2_1 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_1_2_1_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_Ici_of_boxes sdPoly_1_2_1 sdBoxes02_1_2_1 sdBoxesInf_1_2_1
    (by decide) (by decide) hp ht

lemma sd_pos_1_2_2 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeD 2 2 (1 + p) (1 - p)) (shapeS 1 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 2 2 (1 + p) (1 - p)) (shapeS 1 t)) =
      evalBivPoly sdPoly_1_2_2 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_1_2_2_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_Ici_of_boxes sdPoly_1_2_2 sdBoxes02_1_2_2 sdBoxesInf_1_2_2
    (by decide) (by decide) hp ht

lemma sd_pos_1_3_1 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeD 3 1 (1 + p) (1 - p)) (shapeS 1 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 3 1 (1 + p) (1 - p)) (shapeS 1 t)) =
      evalBivPoly sdPoly_1_3_1 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_1_3_1_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_Ici_of_boxes sdPoly_1_3_1 sdBoxes02_1_3_1 sdBoxesInf_1_3_1
    (by decide) (by decide) hp ht

lemma sd_pos_2_1_1 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p)) (shapeS 2 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p)) (shapeS 2 t)) =
      evalBivPoly sdPoly_2_1_1 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_2_1_1_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_Ici_of_boxes sdPoly_2_1_1 sdBoxes02_2_1_1 sdBoxesInf_2_1_1
    (by decide) (by decide) hp ht

lemma sd_pos_2_2_1 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeD 2 1 (1 + p) (1 - p)) (shapeS 2 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 2 1 (1 + p) (1 - p)) (shapeS 2 t)) =
      evalBivPoly sdPoly_2_2_1 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_2_2_1_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_Ici_of_boxes sdPoly_2_2_1 sdBoxes02_2_2_1 sdBoxesInf_2_2_1
    (by decide) (by decide) hp ht

lemma sd_pos_2_2_2 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeD 2 2 (1 + p) (1 - p)) (shapeS 2 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 2 2 (1 + p) (1 - p)) (shapeS 2 t)) =
      evalBivPoly sdPoly_2_2_2 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_2_2_2_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_Ici_of_boxes sdPoly_2_2_2 sdBoxes02_2_2_2 sdBoxesInf_2_2_2
    (by decide) (by decide) hp ht

lemma sd_pos_2_3_1 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeD 3 1 (1 + p) (1 - p)) (shapeS 2 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 3 1 (1 + p) (1 - p)) (shapeS 2 t)) =
      evalBivPoly sdPoly_2_3_1 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_2_3_1_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_Ici_of_boxes sdPoly_2_3_1 sdBoxes02_2_3_1 sdBoxesInf_2_3_1
    (by decide) (by decide) hp ht

lemma sd_pos_3_1_1 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p)) (shapeS 3 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p)) (shapeS 3 t)) =
      evalBivPoly sdPoly_3_1_1 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_3_1_1_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_Ici_of_boxes sdPoly_3_1_1 sdBoxes02_3_1_1 sdBoxesInf_3_1_1
    (by decide) (by decide) hp ht

lemma sd_pos_3_2_1 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeD 2 1 (1 + p) (1 - p)) (shapeS 3 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 2 1 (1 + p) (1 - p)) (shapeS 3 t)) =
      evalBivPoly sdPoly_3_2_1 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_3_2_1_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_Ici_of_boxes sdPoly_3_2_1 sdBoxes02_3_2_1 sdBoxesInf_3_2_1
    (by decide) (by decide) hp ht

lemma sd_pos_3_2_2 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeD 2 2 (1 + p) (1 - p)) (shapeS 3 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 2 2 (1 + p) (1 - p)) (shapeS 3 t)) =
      evalBivPoly sdPoly_3_2_2 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_3_2_2_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_Ici_of_boxes sdPoly_3_2_2 sdBoxes02_3_2_2 sdBoxesInf_3_2_2
    (by decide) (by decide) hp ht

lemma sd_pos_3_3_1 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeD 3 1 (1 + p) (1 - p)) (shapeS 3 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 3 1 (1 + p) (1 - p)) (shapeS 3 t)) =
      evalBivPoly sdPoly_3_3_1 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_3_3_1_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_Ici_of_boxes sdPoly_3_3_1 sdBoxes02_3_3_1 sdBoxesInf_3_3_1
    (by decide) (by decide) hp ht

lemma sd_pos_4_1_1 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p)) (shapeS 4 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p)) (shapeS 4 t)) =
      evalBivPoly sdPoly_4_1_1 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_4_1_1_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_Ici_of_boxes sdPoly_4_1_1 sdBoxes02_4_1_1 sdBoxesInf_4_1_1
    (by decide) (by decide) hp ht

lemma sd_pos_4_2_1 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    0 < phi8 (mkVec8Sq (shapeD 2 1 (1 + p) (1 - p)) (shapeS 4 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 2 1 (1 + p) (1 - p)) (shapeS 4 t)) =
      evalBivPoly sdPoly_4_2_1 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_4_2_1_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_Icc_Ici_of_boxes sdPoly_4_2_1 sdBoxes02_4_2_1 sdBoxesInf_4_2_1
    (by decide) (by decide) hp ht

lemma sd_pos_4_2_2 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t)
    (hne : p ≠ 0 ∨ t ≠ 1) :
    0 < phi8 (mkVec8Sq (shapeD 2 2 (1 + p) (1 - p)) (shapeS 4 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 2 2 (1 + p) (1 - p)) (shapeS 4 t)) =
      evalBivPoly sdPoly_4_2_2 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_4_2_2_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  rcases le_or_gt t 2 with ht2 | ht2
  · refine pos_on_box_excise_cert sdPoly_4_2_2 sdLocalCert_4_2_2 (-1, 1) (1, 1) (0, 1) (2, 1)
      (fun u v ↦ ?_) (by decide) p (by simpa [qToRat_def] using hp) t
      ⟨by simpa [qToRat_def] using ht, by norm_num [qToRat_def]; linarith⟩
      (by simpa [sdLocalCert_4_2_2_def, qToRat_def] using hne)
    simp only [evalBivPoly_def, sdPoly_4_2_2_def, sdLocalPoly_4_2_2_def, sdLocalCert_4_2_2_def,
      poly2DOfList_def, List.getD, qToRat_def, Fin.sum_univ_seven]
    norm_num
    ring
  · have ht_pos : 0 < t := by linarith
    have hinv_mem : 1 / t ∈ Set.Icc (qToRat (0, 1) : ℝ) (qToRat (1, 2) : ℝ) := by
      norm_num [qToRat_def]
      exact ⟨by positivity, inv_le_comm₀ (by norm_num) ht_pos |>.mp (by norm_num; linarith)⟩
    have hrev := pos_on_box_of_checkBoxes2D (revPoly2D sdPoly_4_2_2) (-1, 1) (1, 1) (0, 1) (1, 2)
      sdBoxesInf_4_2_2 (by decide) p (by simpa [qToRat_def] using hp) (1 / t) hinv_mem
    have hmul : 0 < t ^ 6 * evalBivPoly (revPoly2D sdPoly_4_2_2) p (1 / t) :=
      mul_pos (pow_pos ht_pos 6) hrev
    rwa [evalBivPoly_revPoly2D sdPoly_4_2_2 p ht_pos.ne'] at hmul

private def sdBoxesLeftA_4_3_1 : List (QPair × QPair × QPair × QPair) :=
  sdBoxesLeft_4_3_1.take 14 ++ [((-1, 1), (-1, 256), (1, 1), (2, 1))]

private def sdBoxesLeftB_4_3_1 : List (QPair × QPair × QPair × QPair) :=
  [((-1, 1), (-1, 256), (0, 1), (1, 2)), ((-257, 512), (-1, 256), (1, 2), (3, 4)),
    ((-259, 1024), (-1, 256), (3, 4), (7, 8)), ((-1, 1), (-1, 256), (1, 1), (2, 1))] ++
    (sdBoxesLeft_4_3_1.drop 14).take 6

private def sdBoxesLeftC_4_3_1 : List (QPair × QPair × QPair × QPair) :=
  [((-1, 1), (-1, 256), (0, 1), (1, 2)), ((-257, 512), (-1, 256), (1, 2), (3, 4)),
    ((-259, 1024), (-1, 256), (3, 4), (7, 8)), ((-263, 2048), (-1, 256), (7, 8), (15, 16)),
    ((-271, 4096), (-1, 256), (15, 16), (31, 32))] ++ sdBoxesLeft_4_3_1.drop 20

private lemma sd_leftA_4_3_1 :
    checkBoxes2D sdPoly_4_3_1 (-1, 1) (-263, 2048) (0, 1) (2, 1) sdBoxesLeftA_4_3_1 = true := by
  decide

private lemma sd_leftB_4_3_1 :
    checkBoxes2D sdPoly_4_3_1 (-263, 2048) (-287, 8192) (0, 1) (2, 1)
      sdBoxesLeftB_4_3_1 = true := by
  decide

private lemma sd_leftC_4_3_1 :
    checkBoxes2D sdPoly_4_3_1 (-287, 8192) (-1, 256) (0, 1) (2, 1) sdBoxesLeftC_4_3_1 = true := by
  decide

private lemma sd_right_4_3_1 :
    checkBoxes2D sdPoly_4_3_1 (1, 256) (1, 1) (0, 1) (2, 1) sdBoxesRight_4_3_1 = true := by
  decide

private lemma sd_bot_4_3_1 :
    checkBoxes2D sdPoly_4_3_1 (-1, 256) (1, 256) (0, 1) (255, 256) sdBoxesBot_4_3_1 = true := by
  decide

private lemma sd_top_4_3_1 :
    checkBoxes2D sdPoly_4_3_1 (-1, 256) (1, 256) (257, 256) (2, 1) sdBoxesTop_4_3_1 = true := by
  decide

private lemma sd_inf_4_3_1 :
    checkBoxes2D (revPoly2D sdPoly_4_3_1) (-1, 1) (1, 1) (0, 1) (1, 2) sdBoxesInf_4_3_1 = true := by
  decide

lemma sd_pos_4_3_1 {p t : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t)
    (hne : p ≠ 0 ∨ t ≠ 1) :
    0 < phi8 (mkVec8Sq (shapeD 3 1 (1 + p) (1 - p)) (shapeS 4 t)) := by
  have heq : phi8 (mkVec8Sq (shapeD 3 1 (1 + p) (1 - p)) (shapeS 4 t)) =
      evalBivPoly sdPoly_4_3_1 p t := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeS_nonneg ht)]
    simp only [evalBivPoly_def, sdPoly_4_3_1_def, poly2DOfList_def, List.getD,
      shapeD, shapeS, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  rcases le_or_gt t 2 with ht2 | ht2
  · have hleft : ∀ p ∈ Set.Icc (-1 : ℝ) (-1 / 256 : ℝ),
        ∀ t ∈ Set.Icc (0 : ℝ) 2, 0 < evalBivPoly sdPoly_4_3_1 p t := by
      refine pos_on_box_split_fst (um := (-263 / 2048 : ℝ))
        (fun p hp t ht ↦ pos_on_box_of_checkBoxes2D sdPoly_4_3_1 (-1, 1) (-263, 2048) (0, 1) (2, 1)
          sdBoxesLeftA_4_3_1 sd_leftA_4_3_1 p (by simpa [qToRat_def] using hp) t
          (by simpa [qToRat_def] using ht)) ?_
      refine pos_on_box_split_fst (um := (-287 / 8192 : ℝ))
        (fun p hp t ht ↦ pos_on_box_of_checkBoxes2D sdPoly_4_3_1 (-263, 2048) (-287, 8192)
          (0, 1) (2, 1) sdBoxesLeftB_4_3_1 sd_leftB_4_3_1 p (by simpa [qToRat_def] using hp) t
          (by simpa [qToRat_def] using ht))
        (fun p hp t ht ↦ pos_on_box_of_checkBoxes2D sdPoly_4_3_1 (-287, 8192) (-1, 256)
          (0, 1) (2, 1) sdBoxesLeftC_4_3_1 sd_leftC_4_3_1 p (by simpa [qToRat_def] using hp) t
          (by simpa [qToRat_def] using ht))
    have hpos := pos_on_box_excise_square (u₀ := -1) (u₁ := 1) (v₀ := 0) (v₁ := 2)
      (p₀ := 0) (q₀ := 1) (ρ := (1 / 256 : ℝ)) (F := evalBivPoly sdPoly_4_3_1)
      (hleft := fun p hp t ht ↦ hleft p (by norm_num at hp ⊢; exact hp) t ht)
      (hright := fun p hp t ht ↦ pos_on_box_of_checkBoxes2D sdPoly_4_3_1 (1, 256) (1, 1)
        (0, 1) (2, 1) sdBoxesRight_4_3_1 sd_right_4_3_1 p
        (by norm_num [qToRat_def] at hp ⊢; exact hp) t
        (by norm_num [qToRat_def] at ht ⊢; exact ht))
      (hbot := fun p hp t ht ↦ pos_on_box_of_checkBoxes2D sdPoly_4_3_1 (-1, 256) (1, 256)
        (0, 1) (255, 256) sdBoxesBot_4_3_1 sd_bot_4_3_1 p
        (by norm_num [qToRat_def] at hp ⊢; exact hp) t
        (by norm_num [qToRat_def] at ht ⊢; exact ht))
      (htop := fun p hp t ht ↦ pos_on_box_of_checkBoxes2D sdPoly_4_3_1 (-1, 256) (1, 256)
        (257, 256) (2, 1) sdBoxesTop_4_3_1 sd_top_4_3_1 p
        (by norm_num [qToRat_def] at hp ⊢; exact hp) t
        (by norm_num [qToRat_def] at ht ⊢; exact ht))
      (hloc := fun u v hu hv huv ↦ ?_)
    · exact hpos p hp t ⟨ht, ht2⟩ hne
    have hGd : ∀ i j : Fin 7, 0 < (sdLocalPoly_4_3_1 i j).2 := by decide
    have hlow : qToRat (sdLocalPoly_4_3_1 0 0) = 0 ∧
        qToRat (sdLocalPoly_4_3_1 1 0) = 0 ∧ qToRat (sdLocalPoly_4_3_1 0 1) = 0 := by
      norm_num [qToRat_def, sdLocalPoly_4_3_1_def, poly2DOfList_def, List.getD]
    have hhigh : ∀ i j : Fin 7, 6 < i.val + j.val → qToRat (sdLocalPoly_4_3_1 i j) = 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        norm_num [qToRat_def, sdLocalPoly_4_3_1_def, poly2DOfList_def, List.getD]
    have hc20 : 0 < (qToRat (sdLocalPoly_4_3_1 2 0) : ℝ) - 327 / 100 := by
      norm_num [qToRat_def, sdLocalPoly_4_3_1_def, poly2DOfList_def, List.getD]
    have hdisc : 0 ≤ 4 * ((qToRat (sdLocalPoly_4_3_1 2 0) : ℝ) - 327 / 100) *
        ((qToRat (sdLocalPoly_4_3_1 0 2) : ℝ) - 327 / 100) -
        (qToRat (sdLocalPoly_4_3_1 1 1) : ℝ) ^ 2 := by
      norm_num [qToRat_def, sdLocalPoly_4_3_1_def, poly2DOfList_def, List.getD]
    have hrem : (qToRat (homogNorm1Q sdLocalPoly_4_3_1 3) : ℝ) * (1 / 256) +
        (qToRat (homogNorm1Q sdLocalPoly_4_3_1 4) : ℝ) * (1 / 256) ^ 2 +
        (qToRat (homogNorm1Q sdLocalPoly_4_3_1 5) : ℝ) * (1 / 256) ^ 3 +
        (qToRat (homogNorm1Q sdLocalPoly_4_3_1 6) : ℝ) * (1 / 256) ^ 4 < 327 / 100 := by
      norm_num [homogNorm1Q_def, fin7QSum_def, qAbs_def, qAdd_def, qToRat_def,
        sdLocalPoly_4_3_1_def,
        poly2DOfList_def, List.getD, Fin.sum_univ_seven]
    have hloc := local_quad2D_pos
      (c20 := (qToRat (sdLocalPoly_4_3_1 2 0) : ℝ))
      (c11 := (qToRat (sdLocalPoly_4_3_1 1 1) : ℝ))
      (c02 := (qToRat (sdLocalPoly_4_3_1 0 2) : ℝ))
      (m := (327 / 100 : ℝ))
      (M3 := (qToRat (homogNorm1Q sdLocalPoly_4_3_1 3) : ℝ))
      (M4 := (qToRat (homogNorm1Q sdLocalPoly_4_3_1 4) : ℝ))
      (M5 := (qToRat (homogNorm1Q sdLocalPoly_4_3_1 5) : ℝ))
      (M6 := (qToRat (homogNorm1Q sdLocalPoly_4_3_1 6) : ℝ))
      (ρ := (1 / 256 : ℝ))
      (evalBivPoly_eq_sum_homogPart2D sdLocalPoly_4_3_1 hlow hhigh)
      (homogPart2D_two sdLocalPoly_4_3_1)
      (by norm_num) hc20 hdisc
      (homogNorm1Q_nonneg sdLocalPoly_4_3_1 hGd 3)
      (homogNorm1Q_nonneg sdLocalPoly_4_3_1 hGd 4)
      (homogNorm1Q_nonneg sdLocalPoly_4_3_1 hGd 5)
      (homogNorm1Q_nonneg sdLocalPoly_4_3_1 hGd 6)
      (abs_homogPart2D_le sdLocalPoly_4_3_1 hGd (by norm_num))
      (abs_homogPart2D_le sdLocalPoly_4_3_1 hGd (by norm_num))
      (abs_homogPart2D_le sdLocalPoly_4_3_1 hGd (by norm_num))
      (abs_homogPart2D_le sdLocalPoly_4_3_1 hGd (by norm_num))
      (by norm_num) hrem
      (by simpa using hu) (by simpa using hv)
      (huv.imp_right sub_ne_zero.mpr)
    have htaylor : evalBivPoly sdPoly_4_3_1 u v =
        evalBivPoly sdLocalPoly_4_3_1 (u - 0) (v - 1) := by
      simp only [evalBivPoly_def, sdPoly_4_3_1_def, sdLocalPoly_4_3_1_def,
        poly2DOfList_def, List.getD, Fin.sum_univ_seven]
      norm_num
      ring
    simpa only [htaylor, sub_zero] using hloc
  · have ht_pos : 0 < t := by linarith
    have hinv_mem : 1 / t ∈ Set.Icc (qToRat (0, 1) : ℝ) (qToRat (1, 2) : ℝ) := by
      norm_num [qToRat_def]
      exact ⟨by positivity, inv_le_comm₀ (by norm_num) ht_pos |>.mp (by norm_num; linarith)⟩
    have hrev := pos_on_box_of_checkBoxes2D (revPoly2D sdPoly_4_3_1) (-1, 1) (1, 1) (0, 1) (1, 2)
      sdBoxesInf_4_3_1 sd_inf_4_3_1 p (by simpa [qToRat_def] using hp) (1 / t) hinv_mem
    have hmul : 0 < t ^ 6 * evalBivPoly (revPoly2D sdPoly_4_3_1) p (1 / t) :=
      mul_pos (pow_pos ht_pos 6) hrev
    rwa [evalBivPoly_revPoly2D sdPoly_4_3_1 p ht_pos.ne'] at hmul

lemma dd_pos_1_1_1_1 {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) :
    0 < phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p)) (shapeD 1 1 (1 + q) (1 - q))) := by
  have heq : phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p))
      (shapeD 1 1 (1 + q) (1 - q))) = evalBivPoly ddPoly_1_1_1_1 p q := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeD_nonneg (by linarith [hq.1]) (by linarith [hq.2]))]
    simp only [evalBivPoly_def, ddPoly_1_1_1_1_def, poly2DOfList_def, List.getD,
      shapeD, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_box_of_checkBoxes2D ddPoly_1_1_1_1 (-1, 1) (1, 1) (-1, 1) (1, 1)
    ddBoxesAll_1_1_1_1 (by decide) p (by simpa [qToRat_def] using hp) q (by simpa [qToRat_def]
      using hq)

lemma dd_pos_1_1_2_1 {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) :
    0 < phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p)) (shapeD 2 1 (1 + q) (1 - q))) := by
  have heq : phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p))
      (shapeD 2 1 (1 + q) (1 - q))) = evalBivPoly ddPoly_1_1_2_1 p q := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeD_nonneg (by linarith [hq.1]) (by linarith [hq.2]))]
    simp only [evalBivPoly_def, ddPoly_1_1_2_1_def, poly2DOfList_def, List.getD,
      shapeD, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_box_of_checkBoxes2D ddPoly_1_1_2_1 (-1, 1) (1, 1) (-1, 1) (1, 1)
    ddBoxesAll_1_1_2_1 (by decide) p (by simpa [qToRat_def] using hp) q (by simpa [qToRat_def]
      using hq)

lemma dd_pos_1_1_2_2 {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) :
    0 < phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p)) (shapeD 2 2 (1 + q) (1 - q))) := by
  have heq : phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p))
      (shapeD 2 2 (1 + q) (1 - q))) = evalBivPoly ddPoly_1_1_2_2 p q := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeD_nonneg (by linarith [hq.1]) (by linarith [hq.2]))]
    simp only [evalBivPoly_def, ddPoly_1_1_2_2_def, poly2DOfList_def, List.getD,
      shapeD, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_box_of_checkBoxes2D ddPoly_1_1_2_2 (-1, 1) (1, 1) (-1, 1) (1, 1)
    ddBoxesAll_1_1_2_2 (by decide) p (by simpa [qToRat_def] using hp) q (by simpa [qToRat_def]
      using hq)

lemma dd_pos_1_1_3_1 {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) :
    0 < phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p)) (shapeD 3 1 (1 + q) (1 - q))) := by
  have heq : phi8 (mkVec8Sq (shapeD 1 1 (1 + p) (1 - p))
      (shapeD 3 1 (1 + q) (1 - q))) = evalBivPoly ddPoly_1_1_3_1 p q := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeD_nonneg (by linarith [hq.1]) (by linarith [hq.2]))]
    simp only [evalBivPoly_def, ddPoly_1_1_3_1_def, poly2DOfList_def, List.getD,
      shapeD, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_box_of_checkBoxes2D ddPoly_1_1_3_1 (-1, 1) (1, 1) (-1, 1) (1, 1)
    ddBoxesAll_1_1_3_1 (by decide) p (by simpa [qToRat_def] using hp) q (by simpa [qToRat_def]
      using hq)

lemma dd_pos_2_1_2_1 {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) :
    0 < phi8 (mkVec8Sq (shapeD 2 1 (1 + p) (1 - p)) (shapeD 2 1 (1 + q) (1 - q))) := by
  have heq : phi8 (mkVec8Sq (shapeD 2 1 (1 + p) (1 - p))
      (shapeD 2 1 (1 + q) (1 - q))) = evalBivPoly ddPoly_2_1_2_1 p q := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeD_nonneg (by linarith [hq.1]) (by linarith [hq.2]))]
    simp only [evalBivPoly_def, ddPoly_2_1_2_1_def, poly2DOfList_def, List.getD,
      shapeD, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_box_of_checkBoxes2D ddPoly_2_1_2_1 (-1, 1) (1, 1) (-1, 1) (1, 1)
    ddBoxesAll_2_1_2_1 (by decide) p (by simpa [qToRat_def] using hp) q (by simpa [qToRat_def]
      using hq)

lemma dd_pos_2_1_2_2 {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) :
    0 < phi8 (mkVec8Sq (shapeD 2 1 (1 + p) (1 - p)) (shapeD 2 2 (1 + q) (1 - q))) := by
  have heq : phi8 (mkVec8Sq (shapeD 2 1 (1 + p) (1 - p))
      (shapeD 2 2 (1 + q) (1 - q))) = evalBivPoly ddPoly_2_1_2_2 p q := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeD_nonneg (by linarith [hq.1]) (by linarith [hq.2]))]
    simp only [evalBivPoly_def, ddPoly_2_1_2_2_def, poly2DOfList_def, List.getD,
      shapeD, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_box_of_checkBoxes2D ddPoly_2_1_2_2 (-1, 1) (1, 1) (-1, 1) (1, 1)
    ddBoxesAll_2_1_2_2 (by decide) p (by simpa [qToRat_def] using hp) q (by simpa [qToRat_def]
      using hq)

lemma dd_pos_2_1_3_1 {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) :
    0 < phi8 (mkVec8Sq (shapeD 2 1 (1 + p) (1 - p)) (shapeD 3 1 (1 + q) (1 - q))) := by
  have heq : phi8 (mkVec8Sq (shapeD 2 1 (1 + p) (1 - p))
      (shapeD 3 1 (1 + q) (1 - q))) = evalBivPoly ddPoly_2_1_3_1 p q := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeD_nonneg (by linarith [hq.1]) (by linarith [hq.2]))]
    simp only [evalBivPoly_def, ddPoly_2_1_3_1_def, poly2DOfList_def, List.getD,
      shapeD, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  exact pos_on_box_of_checkBoxes2D ddPoly_2_1_3_1 (-1, 1) (1, 1) (-1, 1) (1, 1)
    ddBoxesAll_2_1_3_1 (by decide) p (by simpa [qToRat_def] using hp) q (by simpa [qToRat_def]
      using hq)

lemma dd_pos_2_2_2_2 {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) (hne : p ≠ 0 ∨ q ≠ 0) :
    0 < phi8 (mkVec8Sq (shapeD 2 2 (1 + p) (1 - p)) (shapeD 2 2 (1 + q) (1 - q))) := by
  have heq : phi8 (mkVec8Sq (shapeD 2 2 (1 + p) (1 - p))
      (shapeD 2 2 (1 + q) (1 - q))) = evalBivPoly ddPoly_2_2_2_2 p q := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeD_nonneg (by linarith [hq.1]) (by linarith [hq.2]))]
    simp only [evalBivPoly_def, ddPoly_2_2_2_2_def, poly2DOfList_def, List.getD,
      shapeD, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  refine pos_on_box_excise_cert ddPoly_2_2_2_2 ddLocalCert_2_2_2_2
    (-1, 1) (1, 1) (-1, 1) (1, 1) (fun u v ↦ ?_)
    (by decide) p (by simpa [qToRat_def] using hp) q (by simpa [qToRat_def] using hq)
    (by simpa [ddLocalCert_2_2_2_2_def, qToRat_def] using hne)
  simp only [evalBivPoly_def, ddPoly_2_2_2_2_def, ddLocalPoly_2_2_2_2_def, ddLocalCert_2_2_2_2_def,
    poly2DOfList_def, List.getD, qToRat_def, Fin.sum_univ_seven]
  norm_num

lemma dd_pos_2_2_3_1 {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) (hne : p ≠ 0 ∨ q ≠ 0) :
    0 < phi8 (mkVec8Sq (shapeD 2 2 (1 + p) (1 - p)) (shapeD 3 1 (1 + q) (1 - q))) := by
  have heq : phi8 (mkVec8Sq (shapeD 2 2 (1 + p) (1 - p))
      (shapeD 3 1 (1 + q) (1 - q))) = evalBivPoly ddPoly_2_2_3_1 p q := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeD_nonneg (by linarith [hq.1]) (by linarith [hq.2]))]
    simp only [evalBivPoly_def, ddPoly_2_2_3_1_def, poly2DOfList_def, List.getD,
      shapeD, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  refine pos_on_box_excise_cert ddPoly_2_2_3_1 ddLocalCert_2_2_3_1
    (-1, 1) (1, 1) (-1, 1) (1, 1) (fun u v ↦ ?_)
    (by decide) p (by simpa [qToRat_def] using hp) q (by simpa [qToRat_def] using hq)
    (by simpa [ddLocalCert_2_2_3_1_def, qToRat_def] using hne)
  simp only [evalBivPoly_def, ddPoly_2_2_3_1_def, ddLocalPoly_2_2_3_1_def, ddLocalCert_2_2_3_1_def,
    poly2DOfList_def, List.getD, qToRat_def, Fin.sum_univ_seven]
  norm_num

lemma dd_pos_3_1_3_1 {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) (hne : p ≠ 0 ∨ q ≠ 0) :
    0 < phi8 (mkVec8Sq (shapeD 3 1 (1 + p) (1 - p)) (shapeD 3 1 (1 + q) (1 - q))) := by
  have heq : phi8 (mkVec8Sq (shapeD 3 1 (1 + p) (1 - p))
      (shapeD 3 1 (1 + q) (1 - q))) = evalBivPoly ddPoly_3_1_3_1 p q := by
    rw [phi8_mkVec8Sq _ _ (shapeD_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
      (shapeD_nonneg (by linarith [hq.1]) (by linarith [hq.2]))]
    simp only [evalBivPoly_def, ddPoly_3_1_3_1_def, poly2DOfList_def, List.getD,
      shapeD, Fin.sum_univ_four, Fin.sum_univ_seven]
    norm_num
    ring
  rw [heq]
  refine pos_on_box_excise_cert ddPoly_3_1_3_1 ddLocalCert_3_1_3_1
    (-1, 1) (1, 1) (-1, 1) (1, 1) (fun u v ↦ ?_)
    (by decide) p (by simpa [qToRat_def] using hp) q (by simpa [qToRat_def] using hq)
    (by simpa [ddLocalCert_3_1_3_1_def, qToRat_def] using hne)
  simp only [evalBivPoly_def, ddPoly_3_1_3_1_def, ddLocalPoly_3_1_3_1_def, ddLocalCert_3_1_3_1_def,
    poly2DOfList_def, List.getD, qToRat_def, Fin.sum_univ_seven]
  norm_num

lemma exists_perm_fin_subset {m : ℕ} (S : Finset (Fin m)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, σ k ∈ S ↔ k.val < S.card := by
  classical
  let e1 : Fin m ≃ {x : Fin m // x ∈ S} ⊕ {x : Fin m // x ∉ S} :=
    (Equiv.sumCompl (fun x : Fin m ↦ x ∈ S)).symm
  let eCompl : {x : Fin m // x ∉ S} ≃ (Sᶜ : Finset (Fin m)) :=
    Equiv.subtypeEquivRight fun x ↦ Finset.mem_compl.symm
  let e2 : Fin m ≃ Fin (S.card + Sᶜ.card) :=
    e1.trans ((Equiv.sumCongr S.equivFin (eCompl.trans Sᶜ.equivFin)).trans finSumFinEquiv)
  let φ : Fin m ≃ Fin m :=
    e2.trans (finCongr ((Finset.card_add_card_compl S).trans (Fintype.card_fin m)))
  refine ⟨φ.symm, fun k ↦ ?_⟩
  have hk_val : (e2 (φ.symm k)).val = k.val := by
    have hk : φ (φ.symm k) = k := φ.apply_symm_apply k
    exact congrArg Fin.val hk
  rw [← hk_val]
  constructor
  · intro hx
    have hsum : e1 (φ.symm k) = Sum.inl ⟨φ.symm k, hx⟩ :=
      (Equiv.sumCompl (fun x : Fin m ↦ x ∈ S)).injective (by simp [e1])
    simp only [e2, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, Fin.val_castAdd]
    exact (S.equivFin ⟨φ.symm k, hx⟩).isLt
  · intro hlt
    by_contra hnot
    have hsum : e1 (φ.symm k) = Sum.inr ⟨φ.symm k, hnot⟩ :=
      (Equiv.sumCompl (fun x : Fin m ↦ x ∈ S)).injective (by simp [e1])
    simp only [e2, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, Fin.val_natAdd] at hlt
    omega

lemma exists_perm_fin_two_sets {m : ℕ} (S₁ S₂ : Finset (Fin m))
    (hdisj : Disjoint S₁ S₂) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ k : Fin m, σ k ∈ S₁ ↔ k.val < S₁.card) ∧
      (∀ k : Fin m, σ k ∈ S₂ ↔ S₁.card ≤ k.val ∧ k.val < S₁.card + S₂.card) := by
  classical
  obtain ⟨σ₁, hσ₁⟩ := exists_perm_fin_subset S₁
  let T : Finset (Fin (m - S₁.card)) :=
    Finset.univ.filter fun j : Fin (m - S₁.card) ↦
      σ₁ ⟨S₁.card + j.val, by omega⟩ ∈ S₂
  obtain ⟨τ, hτ⟩ := exists_perm_fin_subset T
  have hT_card : T.card = S₂.card := by
    refine Finset.card_bij (fun j _ ↦ σ₁ ⟨S₁.card + j.val, by omega⟩) ?_ ?_ ?_
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro j1 _ j2 _ h
      have hval := congrArg Fin.val (σ₁.injective h)
      dsimp only at hval
      exact Fin.ext (by omega)
    · intro x hx
      have hx_not : x ∉ S₁ := Finset.disjoint_right.mp hdisj hx
      have hge : S₁.card ≤ (σ₁.symm x).val := by
        by_contra hlt; push Not at hlt
        exact hx_not (by simpa using (hσ₁ (σ₁.symm x)).mpr hlt)
      have hx_lt : (σ₁.symm x).val < m := (σ₁.symm x).isLt
      have heq : (⟨S₁.card + ((σ₁.symm x).val - S₁.card), by omega⟩ : Fin m) = σ₁.symm x :=
        Fin.ext (by dsimp only; omega)
      refine ⟨⟨(σ₁.symm x).val - S₁.card, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [heq]; simp [hx]
      · rw [heq]; simp
  let f : Fin m → Fin m := fun k ↦
    if hk : k.val < S₁.card then k
    else ⟨S₁.card + (τ ⟨k.val - S₁.card, by omega⟩).val, by
      have := (τ ⟨k.val - S₁.card, by omega⟩).isLt; omega⟩
  have hf_inj : Function.Injective f := by
    intro k1 k2 h
    dsimp only [f] at h
    have hk1_lt : k1.val < m := k1.isLt
    have hk2_lt : k2.val < m := k2.isLt
    split_ifs at h with h1 h2 h2
    · exact h
    · exfalso
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega
    · exfalso
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega
    · have hval := congrArg Fin.val h
      dsimp only at hval
      have hτeq : τ ⟨k1.val - S₁.card, by omega⟩ = τ ⟨k2.val - S₁.card, by omega⟩ :=
        Fin.ext (by omega)
      have hjeq := congrArg Fin.val (τ.injective hτeq)
      dsimp only at hjeq
      exact Fin.ext (by omega)
  let σ₂ : Equiv.Perm (Fin m) :=
    Equiv.ofBijective f ⟨hf_inj, (Finite.injective_iff_bijective.mp hf_inj).2⟩
  refine ⟨σ₂.trans σ₁, fun k ↦ ?_, fun k ↦ ?_⟩
  · simp only [Equiv.coe_trans, Function.comp_apply]
    change σ₁ (f k) ∈ S₁ ↔ k.val < S₁.card
    dsimp only [f]
    split_ifs with hk
    · exact hσ₁ k
    · constructor
      · intro hmem
        have hlt := (hσ₁ _).mp hmem
        dsimp only at hlt
        omega
      · intro hlt
        omega
  · simp only [Equiv.coe_trans, Function.comp_apply]
    change σ₁ (f k) ∈ S₂ ↔ S₁.card ≤ k.val ∧ k.val < S₁.card + S₂.card
    dsimp only [f]
    have hk_lt : k.val < m := k.isLt
    split_ifs with hk
    · constructor
      · intro h2
        have h1 : σ₁ k ∈ S₁ := (hσ₁ k).mpr hk
        exact absurd h2 (Finset.disjoint_left.mp hdisj h1)
      · intro hbounds; omega
    · have hmem : σ₁ ⟨S₁.card + (τ ⟨k.val - S₁.card, by omega⟩).val, by omega⟩ ∈ S₂ ↔
          τ ⟨k.val - S₁.card, by omega⟩ ∈ T := by
        simp [T]
      rw [hmem, hτ, hT_card]
      dsimp only
      omega

/-- Normal-form classification of a nonnegative 4-tuple with at most two distinct positive
values (`Z`: all zero; `S`: one positive level `u` of multiplicity `b`; `D`: two distinct positive
levels `u, v` of multiplicities `b ≥ c`). -/
inductive TupleShape
  | Z
  | S (b : ℕ) (u : ℝ) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) (hu : 0 < u)
  | D (b c : ℕ) (u v : ℝ) (hb : c ≤ b) (hc1 : 1 ≤ c) (hbc : b + c ≤ 4)
      (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v)

/-- Canonical 4-tuple representative in `Fin 4 → ℝ` associated to a `TupleShape`. -/
noncomputable def TupleShape.toVec : TupleShape → Fin 4 → ℝ
  | .Z => shapeS 0 0
  | .S b u _ _ _ => shapeS b u
  | .D b c u v _ _ _ _ _ _ => shapeD b c u v

@[simp] lemma TupleShape.toVec_Z : TupleShape.Z.toVec = shapeS 0 0 := rfl
@[simp] lemma TupleShape.toVec_S (b : ℕ) (u : ℝ) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) (hu : 0 < u) :
    (TupleShape.S b u hb1 hb4 hu).toVec = shapeS b u := rfl
@[simp] lemma TupleShape.toVec_D (b c : ℕ) (u v : ℝ) (hb : c ≤ b) (hc1 : 1 ≤ c) (hbc : b + c ≤ 4)
    (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    (TupleShape.D b c u v hb hc1 hbc hu hv huv).toVec = shapeD b c u v := rfl

lemma classify_fin4_tuple (s : Fin 4 → ℝ) (hs : ∀ k, 0 ≤ s k)
    (htwo : ∃ a b : ℝ, ∀ k : Fin 4, 0 < s k → s k = a ∨ s k = b) :
    ∃ (sh : TupleShape) (σ : Equiv.Perm (Fin 4)), ∀ k : Fin 4, s (σ k) = sh.toVec k := by
  classical
  by_cases hz : ∀ k : Fin 4, s k = 0
  · refine ⟨.Z, 1, fun k ↦ ?_⟩
    simp [TupleShape.toVec, shapeS, hz k]
  · push Not at hz
    obtain ⟨k0, hk0_ne⟩ := hz
    have hk0_pos : 0 < s k0 := lt_of_le_of_ne (hs k0) (Ne.symm hk0_ne)
    rcases htwo with ⟨a, b, hab⟩
    by_cases hone : ∃ u : ℝ, 0 < u ∧ ∀ k : Fin 4, s k = 0 ∨ s k = u
    · rcases hone with ⟨u, hu, hall⟩
      let S₁ : Finset (Fin 4) := Finset.univ.filter (fun k ↦ s k = u)
      obtain ⟨σ, hσ⟩ := exists_perm_fin_subset S₁
      have hk0_mem : k0 ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hall k0).resolve_left hk0_pos.ne'⟩
      have hb1 : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨k0, hk0_mem⟩
      have hb4 : S₁.card ≤ 4 := le_trans (Finset.card_le_univ S₁) (by simp)
      refine ⟨.S S₁.card u hb1 hb4 hu, σ, fun k ↦ ?_⟩
      dsimp only [TupleShape.toVec, shapeS]
      split_ifs with hk
      · exact (Finset.mem_filter.mp ((hσ k).mpr hk)).2
      · have hnot : σ k ∉ S₁ := fun h ↦ hk ((hσ k).mp h)
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact (hall (σ k)).resolve_right hnot
    · have hab_cases : ∀ k : Fin 4, s k = 0 ∨ s k = a ∨ s k = b := fun k ↦ by
        rcases eq_or_lt_of_le (hs k) with hk0 | hkpos
        · exact Or.inl hk0.symm
        · exact Or.inr (hab k hkpos)
      have ha_pos : 0 < a := by
        by_contra ha0
        apply hone
        refine ⟨b, ?_, fun k ↦ ?_⟩
        · rcases hab k0 hk0_pos with rfl | rfl <;> linarith
        · rcases hab_cases k with hk | hk | hk
          · exact Or.inl hk
          · exact Or.inl (le_antisymm (by linarith) (hs k))
          · exact Or.inr hk
      have hb_pos : 0 < b := by
        by_contra hb0
        apply hone
        refine ⟨a, ha_pos, fun k ↦ ?_⟩
        rcases hab_cases k with hk | hk | hk
        · exact Or.inl hk
        · exact Or.inr hk
        · exact Or.inl (le_antisymm (by linarith) (hs k))
      have hab_ne : a ≠ b := fun h ↦ hone ⟨a, ha_pos, fun k ↦ by simpa [h] using hab_cases k⟩
      have ex_a : ∃ k : Fin 4, s k = a := by
        by_contra hno; push Not at hno
        exact hone ⟨b, hb_pos, fun k ↦ (hab_cases k).imp_right fun h ↦ h.resolve_left (hno k)⟩
      have ex_b : ∃ k : Fin 4, s k = b := by
        by_contra hno; push Not at hno
        exact hone ⟨a, ha_pos, fun k ↦ (hab_cases k).imp_right fun h ↦ h.resolve_right (hno k)⟩
      let SA : Finset (Fin 4) := Finset.univ.filter (fun k ↦ s k = a)
      let SB : Finset (Fin 4) := Finset.univ.filter (fun k ↦ s k = b)
      have hdisj : Disjoint SA SB :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hab_ne (h1.symm.trans h2)
      have hSA_pos : 1 ≤ SA.card := Finset.card_pos.mpr (by
        rcases ex_a with ⟨k, hk⟩; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩)
      have hSB_pos : 1 ≤ SB.card := Finset.card_pos.mpr (by
        rcases ex_b with ⟨k, hk⟩; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩)
      have hsum4 : SA.card + SB.card ≤ 4 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact le_trans (Finset.card_le_univ _) (by simp)
      by_cases horder : SB.card ≤ SA.card
      · obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_fin_two_sets SA SB hdisj
        refine ⟨.D SA.card SB.card a b horder hSB_pos hsum4 ha_pos hb_pos hab_ne, σ, fun k ↦ ?_⟩
        dsimp only [TupleShape.toVec, shapeD]
        split_ifs with hk1 hk2
        · exact (Finset.mem_filter.mp ((hσ1 k).mpr hk1)).2
        · exact (Finset.mem_filter.mp ((hσ2 k).mpr ⟨by omega, hk2⟩)).2
        · have h1 : σ k ∉ SA := fun h ↦ hk1 ((hσ1 k).mp h)
          have h2 : σ k ∉ SB := fun h ↦ hk2 ((hσ2 k).mp h).2
          simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rcases hab_cases (σ k) with h0 | ha | hb
          · exact h0
          · exact absurd ha h1
          · exact absurd hb h2
      · push Not at horder
        obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_fin_two_sets SB SA hdisj.symm
        refine ⟨.D SB.card SA.card b a horder.le hSA_pos (by omega) hb_pos ha_pos hab_ne.symm,
          σ, fun k ↦ ?_⟩
        dsimp only [TupleShape.toVec, shapeD]
        split_ifs with hk1 hk2
        · exact (Finset.mem_filter.mp ((hσ1 k).mpr hk1)).2
        · exact (Finset.mem_filter.mp ((hσ2 k).mpr ⟨by omega, hk2⟩)).2
        · have h1 : σ k ∉ SB := fun h ↦ hk1 ((hσ1 k).mp h)
          have h2 : σ k ∉ SA := fun h ↦ hk2 ((hσ2 k).mp h).2
          simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rcases hab_cases (σ k) with h0 | ha | hb
          · exact h0
          · exact absurd ha h2
          · exact absurd hb h1

/-- Lift a permutation of `Fin 4` to `Fin 8` acting on the even coordinates `2k` and fixing odd
coordinates. -/
def evenPerm (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 8) where
  toFun i := if h : Even i.val then ⟨2 * (σ ⟨i.val / 2, by omega⟩).val, by omega⟩ else i
  invFun i := if h : Even i.val then ⟨2 * (σ.symm ⟨i.val / 2, by omega⟩).val, by omega⟩ else i
  left_inv i := by
    dsimp only
    split_ifs with h1 h2
    · have hm : i.val % 2 = 0 := Nat.even_iff.mp h1
      have harg : (⟨(2 * (σ ⟨i.val / 2, by omega⟩).val) / 2, by omega⟩ : Fin 4) =
          σ ⟨i.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hσeq : σ.symm ⟨(2 * (σ ⟨i.val / 2, by omega⟩).val) / 2, by omega⟩ =
          ⟨i.val / 2, by omega⟩ := by
        rw [harg, Equiv.symm_apply_apply]
      ext; dsimp only; rw [hσeq]; dsimp only; omega
    · exfalso; apply h2; exact Nat.even_iff.mpr (by dsimp only; omega)
    · rfl
  right_inv i := by
    dsimp only
    split_ifs with h1 h2
    · have hm : i.val % 2 = 0 := Nat.even_iff.mp h1
      have harg : (⟨(2 * (σ.symm ⟨i.val / 2, by omega⟩).val) / 2, by omega⟩ : Fin 4) =
          σ.symm ⟨i.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hσeq : σ ⟨(2 * (σ.symm ⟨i.val / 2, by omega⟩).val) / 2, by omega⟩ =
          ⟨i.val / 2, by omega⟩ := by
        rw [harg, Equiv.apply_symm_apply]
      ext; dsimp only; rw [hσeq]; dsimp only; omega
    · exfalso; apply h2; exact Nat.even_iff.mpr (by dsimp only; omega)
    · rfl

/-- Lift a permutation of `Fin 4` to `Fin 8` acting on the odd coordinates `2k + 1` and fixing even
coordinates. -/
def oddPerm (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 8) where
  toFun i := if h : Odd i.val then ⟨2 * (σ ⟨i.val / 2, by omega⟩).val + 1, by omega⟩ else i
  invFun i := if h : Odd i.val then ⟨2 * (σ.symm ⟨i.val / 2, by omega⟩).val + 1, by omega⟩ else i
  left_inv i := by
    dsimp only
    split_ifs with h1 h2
    · have hm : i.val % 2 = 1 := Nat.odd_iff.mp h1
      have harg : (⟨(2 * (σ ⟨i.val / 2, by omega⟩).val + 1) / 2, by omega⟩ : Fin 4) =
          σ ⟨i.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hσeq : σ.symm ⟨(2 * (σ ⟨i.val / 2, by omega⟩).val + 1) / 2, by omega⟩ =
          ⟨i.val / 2, by omega⟩ := by
        rw [harg, Equiv.symm_apply_apply]
      ext; dsimp only; rw [hσeq]; dsimp only; omega
    · exfalso; apply h2; exact Nat.odd_iff.mpr (by dsimp only; omega)
    · rfl
  right_inv i := by
    dsimp only
    split_ifs with h1 h2
    · have hm : i.val % 2 = 1 := Nat.odd_iff.mp h1
      have harg : (⟨(2 * (σ.symm ⟨i.val / 2, by omega⟩).val + 1) / 2, by omega⟩ : Fin 4) =
          σ.symm ⟨i.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hσeq : σ ⟨(2 * (σ.symm ⟨i.val / 2, by omega⟩).val + 1) / 2, by omega⟩ =
          ⟨i.val / 2, by omega⟩ := by
        rw [harg, Equiv.apply_symm_apply]
      ext; dsimp only; rw [hσeq]; dsimp only; omega
    · exfalso; apply h2; exact Nat.odd_iff.mpr (by dsimp only; omega)
    · rfl

lemma evenPerm_fix_odd (σ : Equiv.Perm (Fin 4)) (i : Fin 8) (hi : Odd i.val) :
    evenPerm σ i = i := by
  simp only [evenPerm, Equiv.coe_fn_mk]
  split_ifs with h
  · exact absurd h (Nat.not_even_iff_odd.mpr hi)
  · rfl

lemma oddPerm_fix_even (σ : Equiv.Perm (Fin 4)) (i : Fin 8) (hi : Even i.val) :
    oddPerm σ i = i := by
  simp only [oddPerm, Equiv.coe_fn_mk]
  split_ifs with h
  · exact absurd h (Nat.not_odd_iff_even.mpr hi)
  · rfl

lemma evenPerm_even (σ : Equiv.Perm (Fin 4)) (i : Fin 8) (hi : Even i.val) :
    evenPerm σ i = ⟨2 * (σ ⟨i.val / 2, by omega⟩).val, by omega⟩ := by
  simp only [evenPerm, Equiv.coe_fn_mk, hi, ↓reduceDIte]

lemma oddPerm_odd (σ : Equiv.Perm (Fin 4)) (i : Fin 8) (hi : Odd i.val) :
    oddPerm σ i = ⟨2 * (σ ⟨i.val / 2, by omega⟩).val + 1, by omega⟩ := by
  simp only [oddPerm, Equiv.coe_fn_mk, hi, ↓reduceDIte]

lemma phi8_perm_even_odd (y : Fin 8 → ℝ) (σE σO : Equiv.Perm (Fin 4)) :
    phi8 (y ∘ ((oddPerm σO).trans (evenPerm σE))) = phi8 y := by
  have hcomp : y ∘ ((oddPerm σO).trans (evenPerm σE)) = (y ∘ evenPerm σE) ∘ oddPerm σO := rfl
  rw [hcomp,
    phi8_comp_perm_fix_even (oddPerm σO) (oddPerm_fix_even σO),
    phi8_comp_perm_fix_odd (evenPerm σE) (evenPerm_fix_odd σE)]

private lemma param_D {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    let r := (u + v) / 2
    let p := (u - v) / (u + v)
    0 < r ∧ p ∈ Set.Icc (-1 : ℝ) 1 ∧ p ≠ 0 ∧ u = r * (1 + p) ∧ v = r * (1 - p) := by
  have huv_pos : 0 < u + v := by linarith
  refine ⟨by linarith, ⟨?_, ?_⟩, div_ne_zero (sub_ne_zero.mpr huv) huv_pos.ne', ?_, ?_⟩
  · rw [le_div_iff₀ huv_pos]; linarith
  · rw [div_le_iff₀ huv_pos]; linarith
  · field_simp; ring
  · field_simp; ring

end Papers.arxiv_2610_33653
