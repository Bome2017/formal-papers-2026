module

/- Source paper attribution (adapted work):
   Segregated historical v1-only module.
   Adapted (AI-generated Lean 4 formalization) from: Chanatip Sujsuntinukul, Christophe
   Chesneau, "Variants of the Damascus inequality", arXiv:2601.00916 (v1; Section 3 removed
   prior to v4), https://arxiv.org/abs/2601.00916, DOI: https://doi.org/10.1007/s11139-026-01345-1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2601_00916.SymmetricSimplex

/-!
# Modified Damascus-Type Symmetric Rational Inequalities on the Affine Simplex

This module formalizes Section 3.2 of the earlier `arXiv:2601.00916v1` preprint (Theorem
`\label{newthm}` and line 811), which existed in `arXiv:2601.00916v1` and was removed before the
checked-in `arXiv:2601.00916v4` source (`main.tex`): the two
six-inequality families of symmetric rational inequalities with quadratic and cubic denominators
on the affine plane `S = { (x, y, z) ∈ ℝ^3 : x + y + z = 1 }`, with equality if and only if
`(x, y, z) = (1/3, 1/3, 1/3)`.

For the cubic-denominator family, `cubic_denom_inequalities_simplex_cancelled` proves the
continuously extended (cancelled-factor) inequalities across all of `S`, and
`cubic_denom_inequalities_simplex` deduces the uncancelled rational inequalities on the
non-singular domain `{ (x, y, z) ∈ S : x ≠ -1, y ≠ -1, z ≠ -1 }`.

## Main declarations

- `Papers.«arxiv-2601.00916».quadratic_denom_inequalities_simplex`
  (`arXiv:2601.00916v1` Section 3.2, Theorem `\label{newthm}`)
- `Papers.«arxiv-2601.00916».cubic_denom_inequalities_simplex_cancelled`
  (cancelled-factor cubic inequalities on all of `S`)
- `Papers.«arxiv-2601.00916».cubic_denom_inequalities_simplex`
  (`arXiv:2601.00916v1` Section 3.2, line 811, on `x ≠ -1, y ≠ -1, z ≠ -1`)

## Source correspondence

- `arXiv:2601.00916v1`, Section 3.2 (Theorem `\label{newthm}` and line 811): existed in
  `arXiv:2601.00916v1` and was removed before the checked-in `arXiv:2601.00916v4` source
  (`main.tex`).
-/

public section

namespace Papers.arxiv_2601_00916

/-- `arXiv:2601.00916v1` Section 3.2, Theorem `\label{newthm}` (existed in `arXiv:2601.00916v1`
and was removed before the checked-in `arXiv:2601.00916v4` source
`main.tex`): the six symmetric rational inequalities with quadratic
denominators `(x^2 + 1)(y^2 + 1)(z^2 + 1)` on `x + y + z = 1`, with equality if and only if
`x = y = z = 1 / 3`. -/
theorem quadratic_denom_inequalities_simplex {x y z : ℝ} (h : x + y + z = 1) :
    let A := x ^ 2 + 1
    let B := y ^ 2 + 1
    let C := z ^ 2 + 1
    let S2 := (1 - x) * (1 - y) + (1 - x) * (1 - z) + (1 - y) * (1 - z)
    let eqPt := x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3
    (((1 - x) * (1 - y) * (1 - z)) / (A * B * C) ≤ 27 / 125 ∧
      (((1 - x) * (1 - y) * (1 - z)) / (A * B * C) = 27 / 125 ↔ eqPt)) ∧
    (S2 / (A * B * C) ≤ 243 / 250 ∧
      (S2 / (A * B * C) = 243 / 250 ↔ eqPt)) ∧
    (((1 - x) * (1 - y) * (1 - z)) / (A * B + A * C + B * C) ≤ 2 / 25 ∧
      (((1 - x) * (1 - y) * (1 - z)) / (A * B + A * C + B * C) = 2 / 25 ↔ eqPt)) ∧
    (S2 / (A * B + A * C + B * C) ≤ 9 / 25 ∧
      (S2 / (A * B + A * C + B * C) = 9 / 25 ↔ eqPt)) ∧
    (((1 - x) * (1 - y)) / (A * B) + ((1 - x) * (1 - z)) / (A * C) +
        ((1 - y) * (1 - z)) / (B * C) ≤ 27 / 25 ∧
      (((1 - x) * (1 - y)) / (A * B) + ((1 - x) * (1 - z)) / (A * C) +
        ((1 - y) * (1 - z)) / (B * C) = 27 / 25 ↔ eqPt)) ∧
    ((1 - x) / (B * C) + (1 - y) / (A * C) + (1 - z) / (A * B) ≤ 81 / 50 ∧
      ((1 - x) / (B * C) + (1 - y) / (A * C) + (1 - z) / (A * B) = 81 / 50 ↔ eqPt)) := by
  intro A B C S2 eqPt
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hABC : 0 < A * B * C := by positivity
  have hAB_sum : 0 < A * B + A * C + B * C := by positivity
  have hz : z = 1 - x - y := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hle, heq⟩ := polyP1_nonpos_and_eq_iff h
    have hid : ((1 - x) * (1 - y) * (1 - z)) * 125 - 27 * (A * B * C) = polyP1 x y z := by
      dsimp only [A, B, C]
      simp only [polyP1_def, elemSymmV_def, elemSymmW_def]
      subst hz; ring
    rw [div_le_div_iff₀ hABC (by norm_num), div_eq_div_iff hABC.ne' (by norm_num)]
    refine ⟨by linarith, ?_⟩
    rw [← sub_eq_zero, hid]
    exact heq
  · obtain ⟨hle, heq⟩ := polyP2_nonpos_and_eq_iff h
    have hid : S2 * 250 - 243 * (A * B * C) = polyP2 x y z := by
      dsimp only [A, B, C, S2]
      simp only [polyP2_def, elemSymmV_def, elemSymmW_def]
      subst hz; ring
    rw [div_le_div_iff₀ hABC (by norm_num), div_eq_div_iff hABC.ne' (by norm_num)]
    refine ⟨by linarith, ?_⟩
    rw [← sub_eq_zero, hid]
    exact heq
  · obtain ⟨hle, heq⟩ := polyP3_nonpos_and_eq_iff h
    have hid : ((1 - x) * (1 - y) * (1 - z)) * 25 - 2 * (A * B + A * C + B * C) = polyP3 x y z := by
      dsimp only [A, B, C]
      simp only [polyP3_def, elemSymmV_def, elemSymmW_def]
      subst hz; ring
    rw [div_le_div_iff₀ hAB_sum (by norm_num), div_eq_div_iff hAB_sum.ne' (by norm_num)]
    refine ⟨by linarith, ?_⟩
    rw [← sub_eq_zero, hid]
    exact heq
  · obtain ⟨hle, heq⟩ := polyP4_nonpos_and_eq_iff h
    have hid : S2 * 25 - 9 * (A * B + A * C + B * C) = polyP4 x y z := by
      dsimp only [A, B, C, S2]
      simp only [polyP4_def, elemSymmV_def, elemSymmW_def]
      subst hz; ring
    rw [div_le_div_iff₀ hAB_sum (by norm_num), div_eq_div_iff hAB_sum.ne' (by norm_num)]
    refine ⟨by linarith, ?_⟩
    rw [← sub_eq_zero, hid]
    exact heq
  · obtain ⟨hle, heq⟩ := polyP5_nonpos_and_eq_iff h
    have hcomb : ((1 - x) * (1 - y)) / (A * B) + ((1 - x) * (1 - z)) / (A * C) +
        ((1 - y) * (1 - z)) / (B * C) =
        ((1 - x) * (1 - y) * C + (1 - x) * (1 - z) * B + (1 - y) * (1 - z) * A) / (A * B * C) := by
      field_simp [hA.ne', hB.ne', hC.ne']
    have hid : ((1 - x) * (1 - y) * C + (1 - x) * (1 - z) * B + (1 - y) * (1 - z) * A) * 25 -
        27 * (A * B * C) = polyP5 x y z := by
      dsimp only [A, B, C]
      simp only [polyP5_def, elemSymmV_def, elemSymmW_def]
      subst hz; ring
    rw [hcomb, div_le_div_iff₀ hABC (by norm_num), div_eq_div_iff hABC.ne' (by norm_num)]
    refine ⟨by linarith, ?_⟩
    rw [← sub_eq_zero, hid]
    exact heq
  · obtain ⟨hle, heq⟩ := polyP6_nonpos_and_eq_iff h
    have hcomb : (1 - x) / (B * C) + (1 - y) / (A * C) + (1 - z) / (A * B) =
        ((1 - x) * A + (1 - y) * B + (1 - z) * C) / (A * B * C) := by
      field_simp [hA.ne', hB.ne', hC.ne']
    have hid : ((1 - x) * A + (1 - y) * B + (1 - z) * C) * 50 -
        81 * (A * B * C) = polyP6 x y z := by
      dsimp only [A, B, C]
      simp only [polyP6_def, elemSymmV_def, elemSymmW_def]
      subst hz; ring
    rw [hcomb, div_le_div_iff₀ hABC (by norm_num), div_eq_div_iff hABC.ne' (by norm_num)]
    refine ⟨by linarith, ?_⟩
    rw [← sub_eq_zero, hid]
    exact heq

private lemma cubic_factor_div_eq {t : ℝ} (ht : t ≠ -1) :
    (1 - t ^ 2) / (t ^ 3 + 1) = (1 - t) / (t ^ 2 - t + 1) := by
  have ht1 : t + 1 ≠ 0 := fun h ↦ ht (by linarith)
  have hq : t ^ 2 - t + 1 ≠ 0 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have h3 : t ^ 3 + 1 = (t + 1) * (t ^ 2 - t + 1) := by ring
  rw [h3, div_eq_div_iff (mul_ne_zero ht1 hq) hq]
  ring

private lemma cubic_plus_div_eq {t : ℝ} (ht : t ≠ -1) :
    (t ^ 3 + 1) / (t + 1) = t ^ 2 - t + 1 := by
  have ht1 : t + 1 ≠ 0 := fun h ↦ ht (by linarith)
  have h3 : t ^ 3 + 1 = (t + 1) * (t ^ 2 - t + 1) := by ring
  rw [h3, mul_div_cancel_left₀ _ ht1]

private lemma inv_cubic_div_eq {t : ℝ} (ht : t ≠ -1) :
    (1 + t) / (t ^ 3 + 1) = 1 / (t ^ 2 - t + 1) := by
  have ht1 : t + 1 ≠ 0 := fun h ↦ ht (by linarith)
  have hq : t ^ 2 - t + 1 ≠ 0 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have h3 : t ^ 3 + 1 = (t + 1) * (t ^ 2 - t + 1) := by ring
  rw [h3, div_eq_div_iff (mul_ne_zero ht1 hq) hq]
  ring

/-- Cancelled-factor (continuously extended) form of the six cubic-denominator symmetric rational
inequalities on `x + y + z = 1` (from `arXiv:2601.00916v1` Section 3.2, line 811, removed before
the checked-in `arXiv:2601.00916v4` source `main.tex`): after
cancelling `t + 1` against `t^3 + 1 = (t + 1)(t^2 - t + 1)` and `1 - t^2 = (1 - t)(1 + t)`, every
denominator is strictly positive on all of `ℝ^3`, and equality holds if and only if
`x = y = z = 1 / 3`. -/
theorem cubic_denom_inequalities_simplex_cancelled {x y z : ℝ} (h : x + y + z = 1) :
    let Q1 := x ^ 2 - x + 1
    let Q2 := y ^ 2 - y + 1
    let Q3 := z ^ 2 - z + 1
    let S2 := (1 - x) * (1 - y) + (1 - x) * (1 - z) + (1 - y) * (1 - z)
    let M := Q1 * Q2 + Q1 * Q3 + Q2 * Q3
    let eqPt := x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3
    (((1 - x) * (1 - y) * (1 - z)) / (Q1 * Q2 * Q3) ≤ 216 / 343 ∧
      (((1 - x) * (1 - y) * (1 - z)) / (Q1 * Q2 * Q3) = 216 / 343 ↔ eqPt)) ∧
    (S2 / (Q1 * Q2 * Q3) ≤ 972 / 343 ∧
      (S2 / (Q1 * Q2 * Q3) = 972 / 343 ↔ eqPt)) ∧
    (((1 - x) * (1 - y) * (1 - z)) / M ≤ 8 / 49 ∧
      (((1 - x) * (1 - y) * (1 - z)) / M = 8 / 49 ↔ eqPt)) ∧
    (S2 / M ≤ 36 / 49 ∧
      (S2 / M = 36 / 49 ↔ eqPt)) ∧
    (((1 - x) * (1 - y)) / (Q1 * Q2) + ((1 - x) * (1 - z)) / (Q1 * Q3) +
        ((1 - y) * (1 - z)) / (Q2 * Q3) ≤ 108 / 49 ∧
      (((1 - x) * (1 - y)) / (Q1 * Q2) + ((1 - x) * (1 - z)) / (Q1 * Q3) +
        ((1 - y) * (1 - z)) / (Q2 * Q3) = 108 / 49 ↔ eqPt)) ∧
    ((1 - x) / (Q2 * Q3) + (1 - y) / (Q1 * Q3) + (1 - z) / (Q1 * Q2) ≤ 162 / 49 ∧
      ((1 - x) / (Q2 * Q3) + (1 - y) / (Q1 * Q3) + (1 - z) / (Q1 * Q2) = 162 / 49 ↔ eqPt)) := by
  intro Q1 Q2 Q3 S2 M eqPt
  have hQ1 : 0 < Q1 := by dsimp only [Q1]; nlinarith [sq_nonneg (x - 1 / 2)]
  have hQ2 : 0 < Q2 := by dsimp only [Q2]; nlinarith [sq_nonneg (y - 1 / 2)]
  have hQ3 : 0 < Q3 := by dsimp only [Q3]; nlinarith [sq_nonneg (z - 1 / 2)]
  have hQ123 : 0 < Q1 * Q2 * Q3 := by positivity
  have hM : 0 < M := by positivity
  have hz_eq : z = 1 - x - y := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hle, heq⟩ := polyP7_nonpos_and_eq_iff h
    have hid : ((1 - x) * (1 - y) * (1 - z)) * 343 - 216 * (Q1 * Q2 * Q3) = polyP7 x y z := by
      dsimp only [Q1, Q2, Q3]
      simp only [polyP7_def, elemSymmV_def, elemSymmW_def]
      subst hz_eq; ring
    rw [div_le_div_iff₀ hQ123 (by norm_num), div_eq_div_iff hQ123.ne' (by norm_num)]
    refine ⟨by linarith, ?_⟩
    rw [← sub_eq_zero, hid]
    exact heq
  · obtain ⟨hle, heq⟩ := polyP8_nonpos_and_eq_iff h
    have hid : S2 * 343 - 972 * (Q1 * Q2 * Q3) = polyP8 x y z := by
      dsimp only [Q1, Q2, Q3, S2]
      simp only [polyP8_def, elemSymmV_def, elemSymmW_def]
      subst hz_eq; ring
    rw [div_le_div_iff₀ hQ123 (by norm_num), div_eq_div_iff hQ123.ne' (by norm_num)]
    refine ⟨by linarith, ?_⟩
    rw [← sub_eq_zero, hid]
    exact heq
  · obtain ⟨hle, heq⟩ := polyP9_nonpos_and_eq_iff h
    have hid : ((1 - x) * (1 - y) * (1 - z)) * 49 - 8 * M = polyP9 x y z := by
      dsimp only [Q1, Q2, Q3, M]
      simp only [polyP9_def, elemSymmV_def, elemSymmW_def]
      subst hz_eq; ring
    rw [div_le_div_iff₀ hM (by norm_num), div_eq_div_iff hM.ne' (by norm_num)]
    refine ⟨by linarith, ?_⟩
    rw [← sub_eq_zero, hid]
    exact heq
  · obtain ⟨hle, heq⟩ := polyP10_nonpos_and_eq_iff h
    have hid : S2 * 49 - 36 * M = polyP10 x y z := by
      dsimp only [Q1, Q2, Q3, S2, M]
      simp only [polyP10_def, elemSymmV_def, elemSymmW_def]
      subst hz_eq; ring
    rw [div_le_div_iff₀ hM (by norm_num), div_eq_div_iff hM.ne' (by norm_num)]
    refine ⟨by linarith, ?_⟩
    rw [← sub_eq_zero, hid]
    exact heq
  · obtain ⟨hle, heq⟩ := polyP11_nonpos_and_eq_iff h
    have hcomb : ((1 - x) * (1 - y)) / (Q1 * Q2) + ((1 - x) * (1 - z)) / (Q1 * Q3) +
        ((1 - y) * (1 - z)) / (Q2 * Q3) =
        ((1 - x) * (1 - y) * Q3 + (1 - x) * (1 - z) * Q2 + (1 - y) * (1 - z) * Q1) /
          (Q1 * Q2 * Q3) := by
      field_simp [hQ1.ne', hQ2.ne', hQ3.ne']
    have hid : ((1 - x) * (1 - y) * Q3 + (1 - x) * (1 - z) * Q2 + (1 - y) * (1 - z) * Q1) * 49 -
        108 * (Q1 * Q2 * Q3) = polyP11 x y z := by
      dsimp only [Q1, Q2, Q3]
      simp only [polyP11_def, elemSymmV_def, elemSymmW_def]
      subst hz_eq; ring
    rw [hcomb, div_le_div_iff₀ hQ123 (by norm_num), div_eq_div_iff hQ123.ne' (by norm_num)]
    refine ⟨by linarith, ?_⟩
    rw [← sub_eq_zero, hid]
    exact heq
  · obtain ⟨hle, heq⟩ := polyP12_nonpos_and_eq_iff h
    have hcomb : (1 - x) / (Q2 * Q3) + (1 - y) / (Q1 * Q3) + (1 - z) / (Q1 * Q2) =
        ((1 - x) * Q1 + (1 - y) * Q2 + (1 - z) * Q3) / (Q1 * Q2 * Q3) := by
      field_simp [hQ1.ne', hQ2.ne', hQ3.ne']
    have hid : ((1 - x) * Q1 + (1 - y) * Q2 + (1 - z) * Q3) * 49 -
        162 * (Q1 * Q2 * Q3) = polyP12 x y z := by
      dsimp only [Q1, Q2, Q3]
      simp only [polyP12_def, elemSymmV_def, elemSymmW_def]
      subst hz_eq; ring
    rw [hcomb, div_le_div_iff₀ hQ123 (by norm_num), div_eq_div_iff hQ123.ne' (by norm_num)]
    refine ⟨by linarith, ?_⟩
    rw [← sub_eq_zero, hid]
    exact heq

/-- `arXiv:2601.00916v1` Section 3.2, line 811 (Section 3.2, including Theorem `\label{newthm}`
and line 811, existed in `arXiv:2601.00916v1` and was removed before the checked-in
`arXiv:2601.00916v4` source `main.tex`): the six symmetric rational
inequalities with cubic denominators `(x^3 + 1)(y^3 + 1)(z^3 + 1)` on the non-singular locus
`{ (x, y, z) ∈ ℝ^3 : x + y + z = 1, x ≠ -1, y ≠ -1, z ≠ -1 }`, attaining equality if and only if
`x = y = z = 1 / 3`. -/
theorem cubic_denom_inequalities_simplex {x y z : ℝ} (h : x + y + z = 1)
    (hx : x ≠ -1) (hy : y ≠ -1) (hz : z ≠ -1) :
    let D1 := x ^ 3 + 1
    let D2 := y ^ 3 + 1
    let D3 := z ^ 3 + 1
    let Q1 := x ^ 2 - x + 1
    let Q2 := y ^ 2 - y + 1
    let Q3 := z ^ 2 - z + 1
    let S2 := (1 - x) * (1 - y) + (1 - x) * (1 - z) + (1 - y) * (1 - z)
    let M := (D1 * D2) / ((x + 1) * (y + 1)) + (D1 * D3) / ((x + 1) * (z + 1)) +
             (D2 * D3) / ((y + 1) * (z + 1))
    let eqPt := x = 1 / 3 ∧ y = 1 / 3 ∧ z = 1 / 3
    (((1 - x ^ 2) * (1 - y ^ 2) * (1 - z ^ 2)) / (D1 * D2 * D3) ≤ 216 / 343 ∧
      (((1 - x ^ 2) * (1 - y ^ 2) * (1 - z ^ 2)) / (D1 * D2 * D3) = 216 / 343 ↔ eqPt)) ∧
    (S2 / (Q1 * Q2 * Q3) ≤ 972 / 343 ∧
      (S2 / (Q1 * Q2 * Q3) = 972 / 343 ↔ eqPt)) ∧
    (((1 - x) * (1 - y) * (1 - z)) / M ≤ 8 / 49 ∧
      (((1 - x) * (1 - y) * (1 - z)) / M = 8 / 49 ↔ eqPt)) ∧
    (S2 / M ≤ 36 / 49 ∧
      (S2 / M = 36 / 49 ↔ eqPt)) ∧
    (((1 - x ^ 2) * (1 - y ^ 2)) / (D1 * D2) + ((1 - x ^ 2) * (1 - z ^ 2)) / (D1 * D3) +
        ((1 - y ^ 2) * (1 - z ^ 2)) / (D2 * D3) ≤ 108 / 49 ∧
      (((1 - x ^ 2) * (1 - y ^ 2)) / (D1 * D2) + ((1 - x ^ 2) * (1 - z ^ 2)) / (D1 * D3) +
        ((1 - y ^ 2) * (1 - z ^ 2)) / (D2 * D3) = 108 / 49 ↔ eqPt)) ∧
    (((1 - x) * (1 + y) * (1 + z)) / (D2 * D3) + ((1 - y) * (1 + x) * (1 + z)) / (D1 * D3) +
        ((1 - z) * (1 + x) * (1 + y)) / (D1 * D2) ≤ 162 / 49 ∧
      (((1 - x) * (1 + y) * (1 + z)) / (D2 * D3) + ((1 - y) * (1 + x) * (1 + z)) / (D1 * D3) +
        ((1 - z) * (1 + x) * (1 + y)) / (D1 * D2) = 162 / 49 ↔ eqPt)) := by
  intro D1 D2 D3 Q1 Q2 Q3 S2 M eqPt
  have h1 : ((1 - x ^ 2) * (1 - y ^ 2) * (1 - z ^ 2)) / (D1 * D2 * D3) =
      ((1 - x) * (1 - y) * (1 - z)) / (Q1 * Q2 * Q3) := by
    dsimp only [D1, D2, D3, Q1, Q2, Q3]
    rw [← div_mul_div_comm, ← div_mul_div_comm,
      cubic_factor_div_eq hx, cubic_factor_div_eq hy, cubic_factor_div_eq hz,
      div_mul_div_comm, div_mul_div_comm]
  have hM : M = Q1 * Q2 + Q1 * Q3 + Q2 * Q3 := by
    dsimp only [M, D1, D2, D3, Q1, Q2, Q3]
    rw [← div_mul_div_comm, ← div_mul_div_comm, ← div_mul_div_comm,
      cubic_plus_div_eq hx, cubic_plus_div_eq hy, cubic_plus_div_eq hz]
  have h5_term : ∀ a b : ℝ, a ≠ -1 → b ≠ -1 →
      ((1 - a ^ 2) * (1 - b ^ 2)) / ((a ^ 3 + 1) * (b ^ 3 + 1)) =
        ((1 - a) * (1 - b)) / ((a ^ 2 - a + 1) * (b ^ 2 - b + 1)) := by
    intro a b ha hb
    rw [← div_mul_div_comm, cubic_factor_div_eq ha, cubic_factor_div_eq hb, div_mul_div_comm]
  have h6_term : ∀ a b c : ℝ, b ≠ -1 → c ≠ -1 →
      ((1 - a) * (1 + b) * (1 + c)) / ((b ^ 3 + 1) * (c ^ 3 + 1)) =
        (1 - a) / ((b ^ 2 - b + 1) * (c ^ 2 - c + 1)) := by
    intro a b c hb hc
    have hsplit : ((1 - a) * (1 + b) * (1 + c)) / ((b ^ 3 + 1) * (c ^ 3 + 1)) =
        (1 - a) * (((1 + b) / (b ^ 3 + 1)) * ((1 + c) / (c ^ 3 + 1))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    rw [hsplit, inv_cubic_div_eq hb, inv_cubic_div_eq hc]
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have h5 : ((1 - x ^ 2) * (1 - y ^ 2)) / (D1 * D2) + ((1 - x ^ 2) * (1 - z ^ 2)) / (D1 * D3) +
      ((1 - y ^ 2) * (1 - z ^ 2)) / (D2 * D3) =
      ((1 - x) * (1 - y)) / (Q1 * Q2) + ((1 - x) * (1 - z)) / (Q1 * Q3) +
        ((1 - y) * (1 - z)) / (Q2 * Q3) := by
    dsimp only [D1, D2, D3, Q1, Q2, Q3]
    rw [h5_term x y hx hy, h5_term x z hx hz, h5_term y z hy hz]
  have h6 : ((1 - x) * (1 + y) * (1 + z)) / (D2 * D3) + ((1 - y) * (1 + x) * (1 + z)) / (D1 * D3) +
      ((1 - z) * (1 + x) * (1 + y)) / (D1 * D2) =
      (1 - x) / (Q2 * Q3) + (1 - y) / (Q1 * Q3) + (1 - z) / (Q1 * Q2) := by
    dsimp only [D1, D2, D3, Q1, Q2, Q3]
    rw [h6_term x y z hy hz, h6_term y x z hx hz, h6_term z x y hx hy]
  rw [h1, hM, h5, h6]
  exact cubic_denom_inequalities_simplex_cancelled h

end Papers.arxiv_2601_00916
