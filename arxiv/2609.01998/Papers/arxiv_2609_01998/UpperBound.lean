module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrison, Chris Seiler, Aliaksei
   Semchankau, "New Upper bounds on the Mondrian Art Problem", arXiv:2609.01998,
   https://arxiv.org/abs/2609.01998. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_01998.MondrianPartition
public import Papers.arxiv_2609_01998.SubsetSum

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound $O(n^{5/6})$ on the Mondrian Art Problem and `PartitionSquare`

This module completes the formalization of the main upper-bound theorem and constructive
strip-tiling algorithm of `arXiv:2609.01998` under standard Lean axioms.

First, we verify the strip-tiling constant inequalities for `(c, c₁, c₂, C) = (1, 2, 5/2, 5)` and
formalize the existential centered-interval strip construction proving that for every
`n ≥ 1000 ^ 6`, choosing strip widths in `[2 √n, (5/2) √n]` and per-strip heights near `n^{7/6} / w`
produces a Mondrian partition of the `n × n` square with defect at most `10 * n^{5/6}`.

Second, we formalize the explicit constructive algorithm `partitionSquare` (`PartitionSquare`),
which invokes `rangeSubsetSum` on strip widths centered at `(43 / 20) * n^{1/2}` and per-strip
heights centered at `(23 / 20) * n^{7/6} / w` with half-spread `⌊5 * n^{5/6} / w⌋₊ - 1`. We prove
that for all `n ≥ 1000 ^ 6`, `partitionSquare n` forms a valid `MondrianPartition n` with all
rectangle corners in `{0, ..., n}`, areas within `5 * n^{5/6}` of `(23 / 20) * n^{7/6}`, defect at
most `10 * n^{5/6}` (`O(n^{5/6})`), and tile count in `[(1 / 2) * n^{5/6}, n^{5/6}]`
(`Θ(n^{5/6})`).

Finally, we deduce the unconditional main upper-bound theorem (`exists_mondrianPartition_defect_le`)
together with existence of Mondrian partitions for every `n ≥ 3` and the global `O(n^{5/6})` defect
bound across all `n ≥ 3`.

## Main declarations

- `Papers.arxiv_2609_01998.strip_constants_paper`,
  `Papers.arxiv_2609_01998.exists_strip_constants`: verification of the strip-width and defect
  constant inequalities for `(c, c₁, c₂, C) = (1, 2, 5/2, 5)`.
- `Papers.arxiv_2609_01998.partitionSquareThreshold`: explicit threshold `1000 ^ 6` above which
  both asymptotic strip constructions apply.
- `Papers.arxiv_2609_01998.height_mem_cor_range_of_mem_strip_width`,
  `Papers.arxiv_2609_01998.exists_mondrianPartition_via_cor_range`: centered-interval range
  containment for strip heights and the existential strip-tiling construction with
  `(c, c₁, c₂, C) = (1, 2, 5/2, 5)` achieving defect at most `10 * n^{5/6}`.
- `Papers.arxiv_2609_01998.partitionSquare`,
  `Papers.arxiv_2609_01998.partitionSquareMondrian`,
  `Papers.arxiv_2609_01998.corners_le_of_mem_partitionSquare`,
  `Papers.arxiv_2609_01998.abs_area_sub_le_of_mem_partitionSquare`,
  `Papers.arxiv_2609_01998.defect_partitionSquareMondrian_le`: constructive `PartitionSquare`
  algorithm, packaging as a `MondrianPartition n`, corner bounds, area concentration, and explicit
  `10 * n^{5/6}` defect bound.
- `Papers.arxiv_2609_01998.partitionSquareDefect`,
  `Papers.arxiv_2609_01998.partitionSquareDefect_isBigO`,
  `Papers.arxiv_2609_01998.card_partitionSquare_bounds`,
  `Papers.arxiv_2609_01998.card_partitionSquare_isTheta`: asymptotic `O(n^{5/6})` defect bound
  and `Θ(n^{5/6})` tile-count bound for `partitionSquare`.
- `Papers.arxiv_2609_01998.exists_mondrianPartition_defect_le`,
  `Papers.arxiv_2609_01998.exists_mondrianPartition_defect_eventually_le`,
  `Papers.arxiv_2609_01998.mondrianPartitionOfThreeLe`,
  `Papers.arxiv_2609_01998.nonempty_mondrianPartition_iff`,
  `Papers.arxiv_2609_01998.exists_const_mondrianPartition_defect_le`: main `10 * n^{5/6}` upper
  bound theorem, characterization `Nonempty (MondrianPartition n) ↔ 3 ≤ n`, and uniform
  `O(n^{5/6})` existence across all `n ≥ 3`.

## Source correspondence

Source file: `main.tex`:
- Abstract (`main.tex:61`): `exists_mondrianPartition_defect_eventually_le`,
  `exists_const_mondrianPartition_defect_le`.
- Section `sec:proof`,  (`main.tex:85-89`):
  `exists_mondrianPartition_defect_le`.
- Section `sec:proof`,  and proof of
  (`main.tex:171-213`): `strip_constants_paper`, `exists_strip_constants`,
  `height_mem_cor_range_of_mem_strip_width`, `exists_mondrianPartition_via_cor_range`.
- Section `sec:proof`, tile-count bound (`main.tex:214`): `card_partitionSquare_bounds`,
  `card_partitionSquare_isTheta`.
- Section `sec:impl`, Algorithm `PartitionSquare` (`main.tex:216-248`): `partitionSquare`,
  `partitionSquareMondrian`, `corners_le_of_mem_partitionSquare`,
  `abs_area_sub_le_of_mem_partitionSquare`, `defect_partitionSquareMondrian_le`,
  `partitionSquareDefect_isBigO`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2609_01998

/-! ### Constant Inequalities and Fractional-Power Helpers -/

private lemma sq_rpow_three_div_two {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((3 : ℝ) / 2)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast (x ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hx]
  have hexp : ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) := by norm_num
  rw [hexp, Real.rpow_natCast]

/-- Explicit verification of the strip-width and defect constant inequalities for the parameter
choice `(c, c₁, c₂, C) = (1, 2, 5 / 2, 5)`, each holding with strict margin. -/
theorem strip_constants_paper :
    Real.sqrt 2 * ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2) < 1 ∧
      1 < 2 * ((5 : ℝ) * 1 / (5 / 2 : ℝ) ^ 2) -
        Real.sqrt 2 * ((1 : ℝ) / (5 / 2 : ℝ)) ^ ((3 : ℝ) / 2) ∧
      2 < (5 / 2 : ℝ) ^ 2 - (2 : ℝ) ^ 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · set a : ℝ := Real.sqrt 2 * ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2)
    have ha_nn : 0 ≤ a := by positivity
    have ha_sq : a ^ 2 = 1 / 4 := by
      calc
        a ^ 2 = (Real.sqrt 2) ^ 2 * (((1 : ℝ) / 2) ^ ((3 : ℝ) / 2)) ^ 2 := by ring
        _ = 2 * ((1 : ℝ) / 2) ^ 3 := by
          rw [Real.sq_sqrt (by positivity), sq_rpow_three_div_two (by positivity)]
        _ = 1 / 4 := by norm_num
    nlinarith
  · set b : ℝ := Real.sqrt 2 * ((1 : ℝ) / (5 / 2 : ℝ)) ^ ((3 : ℝ) / 2)
    have hb_nn : 0 ≤ b := by positivity
    have hb_sq : b ^ 2 = 16 / 125 := by
      calc
        b ^ 2 = (Real.sqrt 2) ^ 2 * (((1 : ℝ) / (5 / 2 : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 := by ring
        _ = 2 * ((1 : ℝ) / (5 / 2 : ℝ)) ^ 3 := by
          rw [Real.sq_sqrt (by positivity), sq_rpow_three_div_two (by positivity)]
        _ = 16 / 125 := by norm_num
    have hb_lt : b < 3 / 5 := by nlinarith
    linarith

/-- Existence of positive parameters `(c, c₁, c₂, C)` with `c₁ < c₂` satisfying the asymptotic
strip-width and strip-height covering inequalities. -/
theorem exists_strip_constants :
    ∃ c c₁ c₂ C : ℝ, 0 < c ∧ 0 < c₁ ∧ c₁ < c₂ ∧ 0 < C ∧
      Real.sqrt 2 * (c / c₁) ^ ((3 : ℝ) / 2) ≤ 1 ∧
      1 ≤ 2 * (C * c / c₂ ^ 2) - Real.sqrt 2 * (c / c₂) ^ ((3 : ℝ) / 2) ∧
      2 < c₂ ^ 2 - c₁ ^ 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := strip_constants_paper
  exact ⟨1, 2, 5 / 2, 5, by norm_num, by norm_num, by norm_num, by norm_num,
    h₁.le, h₂.le, h₃⟩

/-- Explicit threshold `1000 ^ 6` above which the strip-tiling constructions produce valid Mondrian
partitions with defect at most `10 * n^{5/6}`. -/
def partitionSquareThreshold : ℕ := 1000 ^ 6

/-- Definitional unfolding of `partitionSquareThreshold`. -/
theorem partitionSquareThreshold_def : partitionSquareThreshold = 1000 ^ 6 := rfl

private noncomputable def sixthRoot (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((1 : ℝ) / 6)

private lemma sixthRoot_nonneg (n : ℕ) : 0 ≤ sixthRoot n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

private lemma sixthRoot_pow_three (n : ℕ) :
    sixthRoot n ^ 3 = (n : ℝ) ^ ((1 : ℝ) / 2) := by
  rw [sixthRoot, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

private lemma sixthRoot_pow_three_eq_sqrt (n : ℕ) :
    sixthRoot n ^ 3 = Real.sqrt (n : ℝ) := by
  rw [sixthRoot_pow_three, Real.sqrt_eq_rpow]

private lemma sixthRoot_pow_five (n : ℕ) :
    sixthRoot n ^ 5 = (n : ℝ) ^ ((5 : ℝ) / 6) := by
  rw [sixthRoot, ← Real.rpow_natCast _ 5, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

private lemma sixthRoot_pow_six (n : ℕ) :
    sixthRoot n ^ 6 = (n : ℝ) := by
  rw [sixthRoot, ← Real.rpow_natCast _ 6, ← Real.rpow_mul (Nat.cast_nonneg n)]
  have hexp : ((1 : ℝ) / 6) * (6 : ℕ) = 1 := by norm_num
  rw [hexp, Real.rpow_one]

private lemma sixthRoot_pow_seven (n : ℕ) :
    sixthRoot n ^ 7 = (n : ℝ) ^ ((7 : ℝ) / 6) := by
  rw [sixthRoot, ← Real.rpow_natCast _ 7, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

private lemma thousand_le_sixthRoot {n : ℕ} (hn : partitionSquareThreshold ≤ n) :
    (1000 : ℝ) ≤ sixthRoot n := by
  have hpow : (1000 : ℝ) ^ 6 ≤ sixthRoot n ^ 6 := by
    rw [sixthRoot_pow_six]
    have hnat : ((1000 ^ 6 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnat
  by_contra hlt
  push Not at hlt
  have hlt6 : sixthRoot n ^ 6 < (1000 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ hlt (sixthRoot_nonneg n) (by decide)
  linarith

private lemma sqrt_le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) :
    Real.sqrt x ≤ y :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hy)

private lemma sqrt_two_mul_le_amgm {m u2 : ℝ} (hm : 0 ≤ m) (hu2 : 0 < u2) :
    Real.sqrt (2 * m) ≤ u2 / 2 + m / u2 := by
  apply sqrt_le_of_sq (by positivity)
  have hid : (u2 / 2 + m / u2) ^ 2 - 2 * m = (u2 / 2 - m / u2) ^ 2 := by
    field_simp
    ring
  linarith [sq_nonneg (u2 / 2 - m / u2)]

private lemma mul_floor_div_bounds {X : ℝ} {w : ℕ} (hX : 0 ≤ X) (hw : 0 < w) :
    let m := Nat.floor (X / (w : ℝ))
    X - (w : ℝ) < (w : ℝ) * (m : ℝ) ∧ (w : ℝ) * (m : ℝ) ≤ X := by
  intro m
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hm_le : (m : ℝ) ≤ X / (w : ℝ) := Nat.floor_le (div_nonneg hX hw_pos.le)
  have hm_gt : X / (w : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one (X / (w : ℝ))
  have hub : (m : ℝ) * (w : ℝ) ≤ X := (le_div_iff₀ hw_pos).mp hm_le
  have hlb : X < ((m : ℝ) + 1) * (w : ℝ) := (div_lt_iff₀ hw_pos).mp hm_gt
  exact ⟨by linarith, by linarith⟩

private lemma mul_floor_div_sub_one_bounds {Y : ℝ} {w : ℕ} (hw : 0 < w)
    (hY : 2 * (w : ℝ) ≤ Y) :
    let L := Nat.floor (Y / (w : ℝ)) - 1
    0 < L ∧ Y - 2 * (w : ℝ) < (w : ℝ) * (L : ℝ) ∧ (w : ℝ) * (L : ℝ) ≤ Y - (w : ℝ) := by
  intro L
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hY_nn : 0 ≤ Y := by linarith
  have h2_div : (2 : ℝ) ≤ Y / (w : ℝ) := (le_div_iff₀ hw_pos).mpr hY
  have h2_floor : 2 ≤ Nat.floor (Y / (w : ℝ)) :=
    (Nat.le_floor_iff (div_nonneg hY_nn hw_pos.le)).mpr (by norm_num [h2_div])
  have hL_pos : 0 < L := by omega
  have hL_cast : (L : ℝ) = (Nat.floor (Y / (w : ℝ)) : ℝ) - 1 := by
    dsimp only [L]
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor (Y / (w : ℝ))), Nat.cast_one]
  obtain ⟨hlb, hub⟩ := mul_floor_div_bounds hY_nn hw
  refine ⟨hL_pos, ?_, ?_⟩ <;> rw [hL_cast] <;> linarith

private lemma strip_height_area_strict_bounds {T d : ℝ} {w : ℕ} (hw : 0 < w)
    (hd : 2 * (w : ℝ) ≤ d) (hTd : d ≤ T - (w : ℝ)) :
    let mh := Nat.floor (T / (w : ℝ))
    let Lh := Nat.floor (d / (w : ℝ)) - 1
    0 < Lh ∧ Lh < mh ∧
      ∀ h ∈ Finset.Icc (mh - Lh) (mh + Lh),
        T - d < (w : ℝ) * (h : ℝ) ∧ (w : ℝ) * (h : ℝ) < T + d := by
  intro mh Lh
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hT_nn : 0 ≤ T := by linarith
  obtain ⟨hmh_lb, hmh_ub⟩ := mul_floor_div_bounds hT_nn hw
  obtain ⟨hLh_pos, hLh_lb, hLh_ub⟩ := mul_floor_div_sub_one_bounds hw hd
  have hLh_lt_mh : Lh < mh := by
    have hmul_lt : (w : ℝ) * (Lh : ℝ) < (w : ℝ) * (mh : ℝ) := by linarith
    have hlt_real : (Lh : ℝ) < (mh : ℝ) := lt_of_mul_lt_mul_left hmul_lt hw_pos.le
    exact_mod_cast hlt_real
  refine ⟨hLh_pos, hLh_lt_mh, fun h hh ↦ ?_⟩
  obtain ⟨hh_lb, hh_ub⟩ := Finset.mem_Icc.mp hh
  have hh_lb_real : (mh : ℝ) - (Lh : ℝ) ≤ (h : ℝ) := by
    have hcast : ((mh - Lh : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_lb
    rwa [Nat.cast_sub hLh_lt_mh.le] at hcast
  have hh_ub_real : (h : ℝ) ≤ (mh : ℝ) + (Lh : ℝ) := by exact_mod_cast hh_ub
  have hwh_lb : (w : ℝ) * ((mh : ℝ) - (Lh : ℝ)) ≤ (w : ℝ) * (h : ℝ) :=
    mul_le_mul_of_nonneg_left hh_lb_real hw_pos.le
  have hwh_ub : (w : ℝ) * (h : ℝ) ≤ (w : ℝ) * ((mh : ℝ) + (Lh : ℝ)) :=
    mul_le_mul_of_nonneg_left hh_ub_real hw_pos.le
  exact ⟨by linarith, by linarith⟩

private lemma two_le_card_of_sum_eq_of_lt {W : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hsum : ∑ w ∈ W, w = n) (hlt : ∀ w ∈ W, w < n) : 2 ≤ #W := by
  by_contra hlt2
  have hne : W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
    omega
  have hpos : 0 < #W := Finset.card_pos.mpr hne
  have hcard1 : #W = 1 := by omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨w, rfl⟩
  rw [Finset.sum_singleton] at hsum
  exact absurd hsum (ne_of_lt (hlt w (Finset.mem_singleton_self w)))

/-! ### Existential Centered-Interval Construction with `(c, c₁, c₂, C) = (1, 2, 5/2, 5)` -/

private lemma paper_strip_width_bounds {n : ℕ} (hn : partitionSquareThreshold ≤ n) :
    let mw := Nat.floor ((9 / 4 : ℝ) * Real.sqrt (n : ℝ))
    let ℓw := Nat.floor ((1 / 4 : ℝ) * Real.sqrt (n : ℝ))
    ℓw < mw ∧
      (mw : ℝ) * (Real.sqrt (2 * (mw : ℝ)) + 1) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ 2 * (mw : ℝ) * (ℓw : ℝ) - (mw : ℝ) * (Real.sqrt (2 * (mw : ℝ)) + 1) ∧
      ∀ w ∈ Finset.Icc (mw - ℓw) (mw + ℓw),
        0 < w ∧ w < n ∧
          (199 / 100 : ℝ) * sixthRoot n ^ 3 ≤ (w : ℝ) ∧
          (w : ℝ) ≤ (5 / 2 : ℝ) * sixthRoot n ^ 3 := by
  intro mw ℓw
  set u := sixthRoot n
  have hu : (1000 : ℝ) ≤ u := thousand_le_sixthRoot hn
  have hu_nn : 0 ≤ u := by linarith
  have hsqrt : Real.sqrt (n : ℝ) = u ^ 3 := (sixthRoot_pow_three_eq_sqrt n).symm
  have hn_eq : (n : ℝ) = u ^ 6 := (sixthRoot_pow_six n).symm
  have hmw_le : (mw : ℝ) ≤ (9 / 4 : ℝ) * u ^ 3 := by
    simpa only [mw, hsqrt] using
      Nat.floor_le (by positivity : 0 ≤ (9 / 4 : ℝ) * Real.sqrt (n : ℝ))
  have hmw_gt : (9 / 4 : ℝ) * u ^ 3 - 1 < (mw : ℝ) := by
    have h : (9 / 4 : ℝ) * Real.sqrt (n : ℝ) < (mw : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hsqrt] at h
    linarith
  have hℓw_le : (ℓw : ℝ) ≤ (1 / 4 : ℝ) * u ^ 3 := by
    simpa only [ℓw, hsqrt] using
      Nat.floor_le (by positivity : 0 ≤ (1 / 4 : ℝ) * Real.sqrt (n : ℝ))
  have hℓw_gt : (1 / 4 : ℝ) * u ^ 3 - 1 < (ℓw : ℝ) := by
    have h : (1 / 4 : ℝ) * Real.sqrt (n : ℝ) < (ℓw : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hsqrt] at h
    linarith
  have hu3_lb : (1000 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hu 3
  have hℓw_lt_mw : ℓw < mw := by
    have hlt_real : (ℓw : ℝ) < (mw : ℝ) := by linarith
    exact_mod_cast hlt_real
  have hsqrt_2mw : Real.sqrt (2 * (mw : ℝ)) ≤ (1 / 10 : ℝ) * u ^ 2 := by
    apply sqrt_le_of_sq (by positivity)
    have h1 : (9 / 2 : ℝ) * u ^ 3 ≤ (1 / 100 : ℝ) * u ^ 4 := by
      have hmul : (9 / 2 : ℝ) * u ^ 3 ≤ ((1 / 100 : ℝ) * u) * u ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [show ((1 / 100 : ℝ) * u) * u ^ 3 = (1 / 100 : ℝ) * u ^ 4 by ring]
    have h2 : ((1 / 10 : ℝ) * u ^ 2) ^ 2 = (1 / 100 : ℝ) * u ^ 4 := by ring
    linarith
  have hmw_nn : 0 ≤ (mw : ℝ) := Nat.cast_nonneg mw
  have hprod_ub : (mw : ℝ) * (Real.sqrt (2 * (mw : ℝ)) + 1) ≤ (1 / 4 : ℝ) * u ^ 5 := by
    have h1 : (mw : ℝ) * (Real.sqrt (2 * (mw : ℝ)) + 1) ≤
        ((9 / 4 : ℝ) * u ^ 3) * ((1 / 10 : ℝ) * u ^ 2 + 1) :=
      mul_le_mul hmw_le (by linarith) (by positivity) (by positivity)
    have h2 : (9 / 4 : ℝ) * u ^ 3 ≤ (1 / 40 : ℝ) * u ^ 5 := by
      have hu2 : (1000 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
      have hmul := mul_le_mul_of_nonneg_right hu2 (show (0 : ℝ) ≤ u ^ 3 by positivity)
      linarith [show (1000 : ℝ) ^ 2 * u ^ 3 = 1000000 * u ^ 3 by ring,
        show u ^ 2 * u ^ 3 = u ^ 5 by ring]
    linarith [show ((9 / 4 : ℝ) * u ^ 3) * ((1 / 10 : ℝ) * u ^ 2 + 1) =
      (9 / 40 : ℝ) * u ^ 5 + (9 / 4 : ℝ) * u ^ 3 by ring]
  have hu5_lt_u6 : (1000 : ℝ) * u ^ 5 ≤ u ^ 6 := by
    have hmul := mul_le_mul_of_nonneg_right hu (show (0 : ℝ) ≤ u ^ 5 by positivity)
    linarith [show u * u ^ 5 = u ^ 6 by ring]
  have hlb_range : (mw : ℝ) * (Real.sqrt (2 * (mw : ℝ)) + 1) ≤ (n : ℝ) := by
    rw [hn_eq]
    linarith
  have hub_range :
      (n : ℝ) ≤ 2 * (mw : ℝ) * (ℓw : ℝ) - (mw : ℝ) * (Real.sqrt (2 * (mw : ℝ)) + 1) := by
    rw [hn_eq]
    have hmw_lb' : (224 / 100 : ℝ) * u ^ 3 ≤ (mw : ℝ) := by linarith
    have hℓw_lb' : (24 / 100 : ℝ) * u ^ 3 ≤ (ℓw : ℝ) := by linarith
    have hmul_mw_ℓw :
        ((224 / 100 : ℝ) * u ^ 3) * ((24 / 100 : ℝ) * u ^ 3) ≤ (mw : ℝ) * (ℓw : ℝ) :=
      mul_le_mul hmw_lb' hℓw_lb' (by positivity) (by positivity)
    linarith [show ((224 / 100 : ℝ) * u ^ 3) * ((24 / 100 : ℝ) * u ^ 3) =
      (672 / 1250 : ℝ) * u ^ 6 by ring]
  refine ⟨hℓw_lt_mw, hlb_range, hub_range, fun w hw ↦ ?_⟩
  obtain ⟨hw_lb, hw_ub⟩ := Finset.mem_Icc.mp hw
  have hw_lb_real : (mw : ℝ) - (ℓw : ℝ) ≤ (w : ℝ) := by
    have hcast : ((mw - ℓw : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_lb
    rwa [Nat.cast_sub hℓw_lt_mw.le] at hcast
  have hw_ub_real : (w : ℝ) ≤ (mw : ℝ) + (ℓw : ℝ) := by exact_mod_cast hw_ub
  have hw_low : (199 / 100 : ℝ) * u ^ 3 ≤ (w : ℝ) := by linarith
  have hw_high : (w : ℝ) ≤ (5 / 2 : ℝ) * u ^ 3 := by linarith
  have hw_pos : 0 < w := by
    have hpos_real : (0 : ℝ) < (w : ℝ) := by linarith
    exact_mod_cast hpos_real
  have hw_lt_n : w < n := by
    have hu3_u6 : (1000 : ℝ) ^ 3 * u ^ 3 ≤ u ^ 6 := by
      have hmul := mul_le_mul_of_nonneg_right hu3_lb (show (0 : ℝ) ≤ u ^ 3 by positivity)
      linarith [show u ^ 3 * u ^ 3 = u ^ 6 by ring]
    have hlt_real : (w : ℝ) < (n : ℝ) := by rw [hn_eq]; linarith
    exact_mod_cast hlt_real
  exact ⟨hw_pos, hw_lt_n, hw_low, hw_high⟩

/-- Centered-interval range containment for per-strip heights with
`(c, c₁, c₂, C) = (1, 2, 5 / 2, 5)`: for every `n ≥ partitionSquareThreshold` and every strip width
`w` in `[⌊(9/4) √n⌋₊ - ⌊(1/4) √n⌋₊, ⌊(9/4) √n⌋₊ + ⌊(1/4) √n⌋₊]`, setting `mh = ⌊n^{7/6} / w⌋₊` and
`ℓh = ⌊5 * n^{5/6} / w⌋₊ - 1` places `n` inside the closed interval
`[mh * (√(2 * mh) + 1), 2 * mh * ℓh - mh * (√(2 * mh) + 1)]`. -/
theorem height_mem_cor_range_of_mem_strip_width {n : ℕ} (hn : partitionSquareThreshold ≤ n)
    {w : ℕ}
    (hw : w ∈ Finset.Icc
      (Nat.floor ((9 / 4 : ℝ) * Real.sqrt (n : ℝ)) -
        Nat.floor ((1 / 4 : ℝ) * Real.sqrt (n : ℝ)))
      (Nat.floor ((9 / 4 : ℝ) * Real.sqrt (n : ℝ)) +
        Nat.floor ((1 / 4 : ℝ) * Real.sqrt (n : ℝ)))) :
    let mh := Nat.floor ((n : ℝ) ^ ((7 : ℝ) / 6) / (w : ℝ))
    let ℓh := Nat.floor (5 * (n : ℝ) ^ ((5 : ℝ) / 6) / (w : ℝ)) - 1
    ℓh < mh ∧
      (mh : ℝ) * (Real.sqrt (2 * (mh : ℝ)) + 1) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ 2 * (mh : ℝ) * (ℓh : ℝ) - (mh : ℝ) * (Real.sqrt (2 * (mh : ℝ)) + 1) := by
  intro mh ℓh
  obtain ⟨_, _, _, hw_bounds⟩ := paper_strip_width_bounds hn
  obtain ⟨hw_pos, _, hw_low, hw_high⟩ := hw_bounds w hw
  set u := sixthRoot n
  have hu : (1000 : ℝ) ≤ u := thousand_le_sixthRoot hn
  have hu_pos : 0 < u := by linarith
  have hn_eq : (n : ℝ) = u ^ 6 := (sixthRoot_pow_six n).symm
  have hn5 : (n : ℝ) ^ ((5 : ℝ) / 6) = u ^ 5 := (sixthRoot_pow_five n).symm
  have hn7 : (n : ℝ) ^ ((7 : ℝ) / 6) = u ^ 7 := (sixthRoot_pow_seven n).symm
  have hw_real_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
  have hu2_lb : (1000 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
  have hw_u5 : 2 * (w : ℝ) ≤ 5 * u ^ 5 := by
    have hmul := mul_le_mul_of_nonneg_right hu2_lb (show (0 : ℝ) ≤ u ^ 3 by positivity)
    linarith [show u ^ 2 * u ^ 3 = u ^ 5 by ring]
  have hd_u7 : 5 * u ^ 5 ≤ u ^ 7 - (w : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hu2_lb (show (0 : ℝ) ≤ u ^ 5 by positivity)
    have hmul3 := mul_le_mul_of_nonneg_right hu2_lb (show (0 : ℝ) ≤ u ^ 3 by positivity)
    linarith [show u ^ 2 * u ^ 5 = u ^ 7 by ring, show u ^ 2 * u ^ 3 = u ^ 5 by ring]
  have hhd_area := strip_height_area_strict_bounds (T := (n : ℝ) ^ ((7 : ℝ) / 6))
    (d := 5 * (n : ℝ) ^ ((5 : ℝ) / 6)) hw_pos (by rw [hn5]; exact hw_u5)
    (by rw [hn5, hn7]; exact hd_u7)
  dsimp only at hhd_area
  have hmh_bounds :
      (n : ℝ) ^ ((7 : ℝ) / 6) - (w : ℝ) < (w : ℝ) * (mh : ℝ) ∧
        (w : ℝ) * (mh : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 6) :=
    mul_floor_div_bounds (by positivity) hw_pos
  obtain ⟨hmh_lb, hmh_ub⟩ := hmh_bounds
  have hℓh_lb : 5 * (n : ℝ) ^ ((5 : ℝ) / 6) - 2 * (w : ℝ) < (w : ℝ) * (ℓh : ℝ) :=
    (mul_floor_div_sub_one_bounds hw_pos (by rw [hn5]; exact hw_u5)).2.1
  rw [hn7] at hmh_lb hmh_ub
  rw [hn5] at hℓh_lb
  have hmh_u4 : (mh : ℝ) ≤ (51 / 100 : ℝ) * u ^ 4 := by
    have hmul : (199 / 100 : ℝ) * u ^ 3 * (mh : ℝ) ≤ (w : ℝ) * (mh : ℝ) :=
      mul_le_mul_of_nonneg_right hw_low (Nat.cast_nonneg mh)
    have hchain : (199 / 100 : ℝ) * u ^ 3 * (mh : ℝ) ≤ (199 / 100 : ℝ) * u ^ 3 *
        ((51 / 100 : ℝ) * u ^ 4) := by
      linarith [show (199 / 100 : ℝ) * u ^ 3 * ((51 / 100 : ℝ) * u ^ 4) =
        (10149 / 10000 : ℝ) * u ^ 7 by ring, show (0 : ℝ) < u ^ 7 by positivity]
    exact le_of_mul_le_mul_left hchain (by positivity)
  have hsqrt_2mh_coarse : Real.sqrt (2 * (mh : ℝ)) ≤ (11 / 10 : ℝ) * u ^ 2 := by
    apply sqrt_le_of_sq (by positivity)
    linarith [show ((11 / 10 : ℝ) * u ^ 2) ^ 2 = (121 / 100 : ℝ) * u ^ 4 by ring,
      show (0 : ℝ) ≤ u ^ 4 by positivity]
  have hlb_n : (mh : ℝ) * (Real.sqrt (2 * (mh : ℝ)) + 1) ≤ (n : ℝ) := by
    rw [hn_eq]
    have hprod : (mh : ℝ) * (Real.sqrt (2 * (mh : ℝ)) + 1) ≤
        ((51 / 100 : ℝ) * u ^ 4) * ((11 / 10 : ℝ) * u ^ 2 + 1) :=
      mul_le_mul hmh_u4 (by linarith) (by positivity) (by positivity)
    have hu4_u6 : (1000 : ℝ) ^ 2 * u ^ 4 ≤ u ^ 6 := by
      have hmul := mul_le_mul_of_nonneg_right hu2_lb (show (0 : ℝ) ≤ u ^ 4 by positivity)
      linarith [show u ^ 2 * u ^ 4 = u ^ 6 by ring]
    linarith [show ((51 / 100 : ℝ) * u ^ 4) * ((11 / 10 : ℝ) * u ^ 2 + 1) =
      (561 / 1000 : ℝ) * u ^ 6 + (51 / 100 : ℝ) * u ^ 4 by ring]
  have hub_n :
      (n : ℝ) ≤ 2 * (mh : ℝ) * (ℓh : ℝ) - (mh : ℝ) * (Real.sqrt (2 * (mh : ℝ)) + 1) := by
    rw [hn_eq]
    have hamgm : Real.sqrt (2 * (mh : ℝ)) ≤ u ^ 2 / 2 + (mh : ℝ) / u ^ 2 :=
      sqrt_two_mul_le_amgm (Nat.cast_nonneg mh) (by positivity)
    have hred : 2 * (mh : ℝ) * (ℓh : ℝ) -
        (mh : ℝ) * (u ^ 2 / 2 + (mh : ℝ) / u ^ 2 + 1) ≤
        2 * (mh : ℝ) * (ℓh : ℝ) - (mh : ℝ) * (Real.sqrt (2 * (mh : ℝ)) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left (by linarith : Real.sqrt (2 * (mh : ℝ)) + 1 ≤
        u ^ 2 / 2 + (mh : ℝ) / u ^ 2 + 1) (Nat.cast_nonneg mh)
      linarith
    set A : ℝ := (w : ℝ) * (mh : ℝ)
    set B : ℝ := (w : ℝ) * (ℓh : ℝ)
    have hA_lb : (999 / 1000 : ℝ) * u ^ 7 ≤ A := by
      have hu4_lb : (1000 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by positivity) hu 4
      have hmul := mul_le_mul_of_nonneg_right hu4_lb (show (0 : ℝ) ≤ u ^ 3 by positivity)
      linarith [show u ^ 4 * u ^ 3 = u ^ 7 by ring]
    have hB_lb : (499 / 100 : ℝ) * u ^ 5 ≤ B := by
      have hmul := mul_le_mul_of_nonneg_right hu2_lb (show (0 : ℝ) ≤ u ^ 3 by positivity)
      linarith [show u ^ 2 * u ^ 3 = u ^ 5 by ring]
    have hAB : (498501 / 100000 : ℝ) * u ^ 12 ≤ A * B := by
      have hmul := mul_le_mul hA_lb hB_lb (by positivity) (by positivity)
      linarith [show ((999 / 1000 : ℝ) * u ^ 7) * ((499 / 100 : ℝ) * u ^ 5) =
        (498501 / 100000 : ℝ) * u ^ 12 by ring]
    have hAB_u14 : (498501 / 50000 : ℝ) * u ^ 14 ≤ 2 * A * B * u ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hAB (show (0 : ℝ) ≤ 2 * u ^ 2 by positivity)
      linarith [show (498501 / 100000 : ℝ) * u ^ 12 * (2 * u ^ 2) =
        (498501 / 50000 : ℝ) * u ^ 14 by ring,
        show A * B * (2 * u ^ 2) = 2 * A * B * u ^ 2 by ring]
    have hAw : A * (w : ℝ) ≤ (5 / 2 : ℝ) * u ^ 10 := by
      have hmul := mul_le_mul hmh_ub hw_high (by positivity) (by positivity)
      linarith [show u ^ 7 * ((5 / 2 : ℝ) * u ^ 3) = (5 / 2 : ℝ) * u ^ 10 by ring]
    have hAw_u14 : A * (w : ℝ) * (u ^ 4 / 2 + u ^ 2) ≤ (13 / 10 : ℝ) * u ^ 14 := by
      have hu2_u4 : u ^ 2 ≤ (1 / 1000 : ℝ) * u ^ 4 := by
        have hmul := mul_le_mul_of_nonneg_right hu2_lb (show (0 : ℝ) ≤ u ^ 2 by positivity)
        linarith [show u ^ 2 * u ^ 2 = u ^ 4 by ring]
      have hmul := mul_le_mul hAw (by linarith : u ^ 4 / 2 + u ^ 2 ≤ (52 / 100 : ℝ) * u ^ 4)
        (by positivity) (by positivity)
      linarith [show (5 / 2 : ℝ) * u ^ 10 * ((52 / 100 : ℝ) * u ^ 4) =
        (13 / 10 : ℝ) * u ^ 14 by ring]
    have hA2_u14 : A ^ 2 ≤ u ^ 14 := by
      have hpow : A ^ 2 ≤ (u ^ 7) ^ 2 := pow_le_pow_left₀ (by positivity) hmh_ub 2
      linarith [show (u ^ 7) ^ 2 = u ^ 14 by ring]
    have hw2_u14 : (w : ℝ) ^ 2 * u ^ 8 ≤ (25 / 4 : ℝ) * u ^ 14 := by
      have hpow : (w : ℝ) ^ 2 ≤ ((5 / 2 : ℝ) * u ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hw_high 2
      have hmul := mul_le_mul_of_nonneg_right hpow (show (0 : ℝ) ≤ u ^ 8 by positivity)
      linarith [show ((5 / 2 : ℝ) * u ^ 3) ^ 2 * u ^ 8 = (25 / 4 : ℝ) * u ^ 14 by ring]
    have hid : (w : ℝ) ^ 2 * u ^ 2 *
        (2 * (mh : ℝ) * (ℓh : ℝ) - (mh : ℝ) * (u ^ 2 / 2 + (mh : ℝ) / u ^ 2 + 1) - u ^ 6) =
        2 * A * B * u ^ 2 - A * (w : ℝ) * (u ^ 4 / 2 + u ^ 2) - A ^ 2 -
          (w : ℝ) ^ 2 * u ^ 8 := by
      dsimp only [A, B]
      field_simp
      ring
    have hpos_prod : 0 ≤ (w : ℝ) ^ 2 * u ^ 2 *
        (2 * (mh : ℝ) * (ℓh : ℝ) - (mh : ℝ) * (u ^ 2 / 2 + (mh : ℝ) / u ^ 2 + 1) - u ^ 6) := by
      rw [hid]
      have hu14_nn : (0 : ℝ) ≤ u ^ 14 := by positivity
      linarith
    have hnonneg_factor :
        0 ≤ 2 * (mh : ℝ) * (ℓh : ℝ) - (mh : ℝ) * (u ^ 2 / 2 + (mh : ℝ) / u ^ 2 + 1) - u ^ 6 :=
      nonneg_of_mul_nonneg_right hpos_prod (by positivity : 0 < (w : ℝ) ^ 2 * u ^ 2)
    linarith
  exact ⟨hhd_area.2.1, hlb_n, hub_n⟩

/-- Existential vertical strip-tiling construction via `exists_subset_Icc_sum_eq_of_mem_range` with
parameters `(c, c₁, c₂, C) = (1, 2, 5 / 2, 5)`: for every `n ≥ partitionSquareThreshold`, there
exists a Mondrian partition of the `n × n` square with defect at most `10 * n^{5/6}`. -/
theorem exists_mondrianPartition_via_cor_range {n : ℕ} (hn : partitionSquareThreshold ≤ n) :
    ∃ P : MondrianPartition n, (P.defect : ℝ) ≤ 10 * (n : ℝ) ^ ((5 : ℝ) / 6) := by
  classical
  let mw := Nat.floor ((9 / 4 : ℝ) * Real.sqrt (n : ℝ))
  let ℓw := Nat.floor ((1 / 4 : ℝ) * Real.sqrt (n : ℝ))
  obtain ⟨hℓw_lt_mw, hW_lb, hW_ub, hw_bounds⟩ := paper_strip_width_bounds hn
  obtain ⟨W, hW_sub, hW_sum⟩ := exists_subset_Icc_sum_eq_of_mem_range hℓw_lt_mw hW_lb hW_ub
  have hn_pos : 0 < n := by
    rw [partitionSquareThreshold_def] at hn
    omega
  have hW_pos : ∀ w ∈ W, 0 < w := fun w hw ↦ (hw_bounds w (hW_sub hw)).1
  have hW_lt_n : ∀ w ∈ W, w < n := fun w hw ↦ (hw_bounds w (hW_sub hw)).2.1
  have hW_card : 2 ≤ #W := two_le_card_of_sum_eq_of_lt hn_pos hW_sum hW_lt_n
  let mh : ℕ → ℕ := fun w ↦ Nat.floor ((n : ℝ) ^ ((7 : ℝ) / 6) / (w : ℝ))
  let ℓh : ℕ → ℕ := fun w ↦ Nat.floor (5 * (n : ℝ) ^ ((5 : ℝ) / 6) / (w : ℝ)) - 1
  have hH_ex : ∀ w ∈ W, ∃ R ⊆ Finset.Icc (mh w - ℓh w) (mh w + ℓh w), ∑ h ∈ R, h = n := by
    intro w hw
    obtain ⟨hℓh_lt, hlb, hub⟩ := height_mem_cor_range_of_mem_strip_width hn (hW_sub hw)
    exact exists_subset_Icc_sum_eq_of_mem_range hℓh_lt hlb hub
  let H : ℕ → Finset ℕ := fun w ↦ if hw : w ∈ W then (hH_ex w hw).choose else ∅
  have hH_sub : ∀ w ∈ W, H w ⊆ Finset.Icc (mh w - ℓh w) (mh w + ℓh w) := by
    intro w hw
    dsimp only [H]
    split_ifs
    exact (hH_ex w hw).choose_spec.1
  have hH_sum : ∀ w ∈ W, ∑ h ∈ H w, h = n := by
    intro w hw
    dsimp only [H]
    split_ifs
    exact (hH_ex w hw).choose_spec.2
  set u := sixthRoot n
  have hu : (1000 : ℝ) ≤ u := thousand_le_sixthRoot hn
  have hu2_lb : (1000 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
  have hn5 : (n : ℝ) ^ ((5 : ℝ) / 6) = u ^ 5 := (sixthRoot_pow_five n).symm
  have hn7 : (n : ℝ) ^ ((7 : ℝ) / 6) = u ^ 7 := (sixthRoot_pow_seven n).symm
  have harea_strict : ∀ w ∈ W, ∀ h ∈ H w,
      (n : ℝ) ^ ((7 : ℝ) / 6) - 5 * (n : ℝ) ^ ((5 : ℝ) / 6) < (w : ℝ) * (h : ℝ) ∧
        (w : ℝ) * (h : ℝ) < (n : ℝ) ^ ((7 : ℝ) / 6) + 5 * (n : ℝ) ^ ((5 : ℝ) / 6) := by
    intro w hw h hh
    obtain ⟨hw_pos, _, _, hw_high⟩ := hw_bounds w (hW_sub hw)
    have hw_u5 : 2 * (w : ℝ) ≤ 5 * (n : ℝ) ^ ((5 : ℝ) / 6) := by
      rw [hn5]
      have hmul := mul_le_mul_of_nonneg_right hu2_lb (show (0 : ℝ) ≤ u ^ 3 by positivity)
      linarith [show u ^ 2 * u ^ 3 = u ^ 5 by ring]
    have hd_u7 : 5 * (n : ℝ) ^ ((5 : ℝ) / 6) ≤ (n : ℝ) ^ ((7 : ℝ) / 6) - (w : ℝ) := by
      rw [hn5, hn7]
      have hmul := mul_le_mul_of_nonneg_right hu2_lb (show (0 : ℝ) ≤ u ^ 5 by positivity)
      have hmul3 := mul_le_mul_of_nonneg_right hu2_lb (show (0 : ℝ) ≤ u ^ 3 by positivity)
      linarith [show u ^ 2 * u ^ 5 = u ^ 7 by ring, show u ^ 2 * u ^ 3 = u ^ 5 by ring]
    exact (strip_height_area_strict_bounds hw_pos hw_u5 hd_u7).2.2 h (hH_sub w hw hh)
  have h_lt : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ h ∈ H w₂, w₁ < h := by
    intro w₁ hw₁ w₂ hw₂ h hh
    have hw₁_high := (hw_bounds w₁ (hW_sub hw₁)).2.2.2
    obtain ⟨hw₂_pos, _, _, hw₂_high⟩ := hw_bounds w₂ (hW_sub hw₂)
    have hw₂_real_pos : (0 : ℝ) < (w₂ : ℝ) := by exact_mod_cast hw₂_pos
    have hwh_lb := (harea_strict w₂ hw₂ h hh).1
    rw [hn5, hn7] at hwh_lb
    have hw₁w₂ : (w₂ : ℝ) * (w₁ : ℝ) ≤ (25 / 4 : ℝ) * u ^ 6 := by
      have hmul := mul_le_mul hw₂_high hw₁_high (by positivity) (by positivity)
      linarith [show ((5 / 2 : ℝ) * u ^ 3) * ((5 / 2 : ℝ) * u ^ 3) = (25 / 4 : ℝ) * u ^ 6 by ring]
    have hu6_u7 : (1000 : ℝ) * u ^ 6 ≤ u ^ 7 := by
      have hmul := mul_le_mul_of_nonneg_right hu (show (0 : ℝ) ≤ u ^ 6 by positivity)
      linarith [show u * u ^ 6 = u ^ 7 by ring]
    have hu5_u6 : (1000 : ℝ) * u ^ 5 ≤ u ^ 6 := by
      have hmul := mul_le_mul_of_nonneg_right hu (show (0 : ℝ) ≤ u ^ 5 by positivity)
      linarith [show u * u ^ 5 = u ^ 6 by ring]
    have hlt_real : (w₁ : ℝ) < (h : ℝ) :=
      lt_of_mul_lt_mul_left
        (by linarith [show (0 : ℝ) ≤ u ^ 5 by positivity] :
          (w₂ : ℝ) * (w₁ : ℝ) < (w₂ : ℝ) * (h : ℝ))
        hw₂_real_pos.le
    exact_mod_cast hlt_real
  have hH_pos : ∀ w ∈ W, ∀ h ∈ H w, 0 < h := fun w hw h hh ↦
    (hW_pos w hw).trans (h_lt w hw w hw h hh)
  refine ⟨stripMondrianPartition hW_card hW_pos hW_sum hH_pos hH_sum h_lt, ?_⟩
  have hdef := defect_stripMondrianPartition_le hW_card hW_pos hW_sum hH_pos hH_sum h_lt
    (a := (n : ℝ) ^ ((7 : ℝ) / 6) - 5 * (n : ℝ) ^ ((5 : ℝ) / 6))
    (b := (n : ℝ) ^ ((7 : ℝ) / 6) + 5 * (n : ℝ) ^ ((5 : ℝ) / 6))
    fun w hw h hh ↦ ⟨(harea_strict w hw h hh).1.le, (harea_strict w hw h hh).2.le⟩
  linarith

/-! ### Constructive `PartitionSquare` Algorithm and Tile-Count Asymptotics -/

/-- Constructive `PartitionSquare` strip-tiling algorithm: selects distinct strip widths summing to
`n` via `rangeSubsetSum` around `⌊(43 / 20) * n^{1/2}⌋₊` with half-spread
`⌊(1 / 4) * n^{1/2}⌋₊`, then tiles each vertical strip of width `w` with heights summing to `n`
selected via `rangeSubsetSum` around `⌊(23 / 20) * n^{7/6} / w⌋₊` with half-spread
`⌊5 * n^{5/6} / w⌋₊ - 1`. -/
noncomputable def partitionSquare (n : ℕ) : Finset PlacedRect :=
  let mw := Nat.floor ((43 / 20 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2))
  let Lw := Nat.floor ((1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2))
  let W := rangeSubsetSum mw Lw n
  let H := fun w : ℕ ↦
    let mh := Nat.floor ((23 / 20 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 6) / (w : ℝ))
    let Lh := Nat.floor (5 * (n : ℝ) ^ ((5 : ℝ) / 6) / (w : ℝ)) - 1
    rangeSubsetSum mh Lh n
  stripTiling W H

/-- Definitional unfolding of `partitionSquare`. -/
theorem partitionSquare_def (n : ℕ) :
    partitionSquare n =
      let mw := Nat.floor ((43 / 20 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2))
      let Lw := Nat.floor ((1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2))
      let W := rangeSubsetSum mw Lw n
      let H := fun w : ℕ ↦
        let mh := Nat.floor ((23 / 20 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 6) / (w : ℝ))
        let Lh := Nat.floor (5 * (n : ℝ) ^ ((5 : ℝ) / 6) / (w : ℝ)) - 1
        rangeSubsetSum mh Lh n
      stripTiling W H :=
  rfl

private lemma partitionSquare_width_preconds {n : ℕ} (hn : partitionSquareThreshold ≤ n) :
    let mw := Nat.floor ((43 / 20 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2))
    let Lw := Nat.floor ((1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2))
    0 < Lw ∧ Lw < mw ∧
      2 * (mw : ℝ) * Real.sqrt (mw : ℝ) < (n : ℝ) ∧
      (n : ℝ) < 2 * (mw : ℝ) * ((Lw : ℝ) - Real.sqrt (2 * (mw : ℝ))) ∧
      ∀ w ∈ Finset.Icc (mw - Lw) (mw + Lw),
        0 < w ∧ w < n ∧
          (189 / 100 : ℝ) * sixthRoot n ^ 3 ≤ (w : ℝ) ∧
          (w : ℝ) ≤ (12 / 5 : ℝ) * sixthRoot n ^ 3 := by
  intro mw Lw
  set u := sixthRoot n
  have hu : (1000 : ℝ) ≤ u := thousand_le_sixthRoot hn
  have hn12 : (n : ℝ) ^ ((1 : ℝ) / 2) = u ^ 3 := (sixthRoot_pow_three n).symm
  have hn_eq : (n : ℝ) = u ^ 6 := (sixthRoot_pow_six n).symm
  have hu2_lb : (1000 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
  have hu3_lb : (1000 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hu 3
  have hmw_le : (mw : ℝ) ≤ (43 / 20 : ℝ) * u ^ 3 := by
    simpa only [mw, hn12] using
      Nat.floor_le (by positivity : 0 ≤ (43 / 20 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2))
  have hmw_gt : (43 / 20 : ℝ) * u ^ 3 - 1 < (mw : ℝ) := by
    have h : (43 / 20 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) < (mw : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hn12] at h
    linarith
  have hLw_le : (Lw : ℝ) ≤ (1 / 4 : ℝ) * u ^ 3 := by
    simpa only [Lw, hn12] using
      Nat.floor_le (by positivity : 0 ≤ (1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2))
  have hLw_gt : (1 / 4 : ℝ) * u ^ 3 - 1 < (Lw : ℝ) := by
    have h : (1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) < (Lw : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hn12] at h
    linarith
  have hLw_pos : 0 < Lw := by
    have hpos_real : (0 : ℝ) < (Lw : ℝ) := by linarith
    exact_mod_cast hpos_real
  have hLw_lt_mw : Lw < mw := by
    have hlt_real : (Lw : ℝ) < (mw : ℝ) := by linarith
    exact_mod_cast hlt_real
  have hsqrt_2mw : Real.sqrt (2 * (mw : ℝ)) ≤ (1 / 10 : ℝ) * u ^ 2 := by
    apply sqrt_le_of_sq (by positivity)
    have hmul : (43 / 10 : ℝ) * u ^ 3 ≤ ((1 / 100 : ℝ) * u) * u ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show ((1 / 100 : ℝ) * u) * u ^ 3 = ((1 / 10 : ℝ) * u ^ 2) ^ 2 by ring]
  have hsqrt_mw : Real.sqrt (mw : ℝ) ≤ (1 / 10 : ℝ) * u ^ 2 := by
    have hmw_nn : (0 : ℝ) ≤ (mw : ℝ) := Nat.cast_nonneg mw
    exact (Real.sqrt_le_sqrt (by linarith)).trans hsqrt_2mw
  have hlb : 2 * (mw : ℝ) * Real.sqrt (mw : ℝ) < (n : ℝ) := by
    rw [hn_eq]
    have hmul :
        (mw : ℝ) * Real.sqrt (mw : ℝ) ≤ ((43 / 20 : ℝ) * u ^ 3) * ((1 / 10 : ℝ) * u ^ 2) :=
      mul_le_mul hmw_le hsqrt_mw (Real.sqrt_nonneg _) (by positivity)
    have hu5_u6 : (1000 : ℝ) * u ^ 5 ≤ u ^ 6 := by
      have hm := mul_le_mul_of_nonneg_right hu (show (0 : ℝ) ≤ u ^ 5 by positivity)
      linarith [show u * u ^ 5 = u ^ 6 by ring]
    linarith [show ((43 / 20 : ℝ) * u ^ 3) * ((1 / 10 : ℝ) * u ^ 2) =
      (43 / 200 : ℝ) * u ^ 5 by ring, show (0 : ℝ) < u ^ 5 by positivity]
  have hub : (n : ℝ) < 2 * (mw : ℝ) * ((Lw : ℝ) - Real.sqrt (2 * (mw : ℝ))) := by
    rw [hn_eq]
    have hu2_u3 : (1000 : ℝ) * u ^ 2 ≤ u ^ 3 := by
      have hm := mul_le_mul_of_nonneg_right hu (show (0 : ℝ) ≤ u ^ 2 by positivity)
      linarith [show u * u ^ 2 = u ^ 3 by ring]
    have hmw_lb' : (21 / 10 : ℝ) * u ^ 3 ≤ (mw : ℝ) := by linarith
    have hdiff_lb : (24 / 100 : ℝ) * u ^ 3 ≤ (Lw : ℝ) - Real.sqrt (2 * (mw : ℝ)) := by linarith
    have hmul := mul_le_mul hmw_lb' hdiff_lb (by positivity) (by positivity)
    linarith [show ((21 / 10 : ℝ) * u ^ 3) * ((24 / 100 : ℝ) * u ^ 3) =
      (126 / 250 : ℝ) * u ^ 6 by ring, show (0 : ℝ) < u ^ 6 by positivity]
  refine ⟨hLw_pos, hLw_lt_mw, hlb, hub, fun w hw ↦ ?_⟩
  obtain ⟨hw_lb, hw_ub⟩ := Finset.mem_Icc.mp hw
  have hw_lb_real : (mw : ℝ) - (Lw : ℝ) ≤ (w : ℝ) := by
    have hcast : ((mw - Lw : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_lb
    rwa [Nat.cast_sub hLw_lt_mw.le] at hcast
  have hw_ub_real : (w : ℝ) ≤ (mw : ℝ) + (Lw : ℝ) := by exact_mod_cast hw_ub
  have hw_low : (189 / 100 : ℝ) * u ^ 3 ≤ (w : ℝ) := by linarith
  have hw_high : (w : ℝ) ≤ (12 / 5 : ℝ) * u ^ 3 := by linarith
  have hw_pos : 0 < w := by
    have hpos_real : (0 : ℝ) < (w : ℝ) := by linarith
    exact_mod_cast hpos_real
  have hw_lt_n : w < n := by
    have hu3_u6 : (1000 : ℝ) ^ 3 * u ^ 3 ≤ u ^ 6 := by
      have hm := mul_le_mul_of_nonneg_right hu3_lb (show (0 : ℝ) ≤ u ^ 3 by positivity)
      linarith [show u ^ 3 * u ^ 3 = u ^ 6 by ring]
    have hlt_real : (w : ℝ) < (n : ℝ) := by rw [hn_eq]; linarith
    exact_mod_cast hlt_real
  exact ⟨hw_pos, hw_lt_n, hw_low, hw_high⟩

private lemma partitionSquare_height_preconds {n : ℕ} (hn : partitionSquareThreshold ≤ n)
    {w : ℕ} (hw_pos : 0 < w)
    (hw_low : (189 / 100 : ℝ) * sixthRoot n ^ 3 ≤ (w : ℝ))
    (hw_high : (w : ℝ) ≤ (12 / 5 : ℝ) * sixthRoot n ^ 3) :
    let mh := Nat.floor ((23 / 20 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 6) / (w : ℝ))
    let Lh := Nat.floor (5 * (n : ℝ) ^ ((5 : ℝ) / 6) / (w : ℝ)) - 1
    0 < Lh ∧ Lh < mh ∧
      2 * (mh : ℝ) * Real.sqrt (mh : ℝ) < (n : ℝ) ∧
      (n : ℝ) < 2 * (mh : ℝ) * ((Lh : ℝ) - Real.sqrt (2 * (mh : ℝ))) ∧
      ∀ h ∈ Finset.Icc (mh - Lh) (mh + Lh),
        (23 / 20 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 6) - 5 * (n : ℝ) ^ ((5 : ℝ) / 6) <
            (w : ℝ) * (h : ℝ) ∧
          (w : ℝ) * (h : ℝ) <
            (23 / 20 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 6) + 5 * (n : ℝ) ^ ((5 : ℝ) / 6) := by
  intro mh Lh
  set u := sixthRoot n
  have hu : (1000 : ℝ) ≤ u := thousand_le_sixthRoot hn
  have hn_eq : (n : ℝ) = u ^ 6 := (sixthRoot_pow_six n).symm
  have hn5 : (n : ℝ) ^ ((5 : ℝ) / 6) = u ^ 5 := (sixthRoot_pow_five n).symm
  have hn7 : (n : ℝ) ^ ((7 : ℝ) / 6) = u ^ 7 := (sixthRoot_pow_seven n).symm
  have hu2_lb : (1000 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
  have hw_u5 : 2 * (w : ℝ) ≤ 5 * (n : ℝ) ^ ((5 : ℝ) / 6) := by
    rw [hn5]
    have hm := mul_le_mul_of_nonneg_right hu2_lb (show (0 : ℝ) ≤ u ^ 3 by positivity)
    linarith [show u ^ 2 * u ^ 3 = u ^ 5 by ring]
  have hd_u7 :
      5 * (n : ℝ) ^ ((5 : ℝ) / 6) ≤ (23 / 20 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 6) - (w : ℝ) := by
    rw [hn5, hn7]
    have hm5 := mul_le_mul_of_nonneg_right hu2_lb (show (0 : ℝ) ≤ u ^ 5 by positivity)
    have hm3 := mul_le_mul_of_nonneg_right hu2_lb (show (0 : ℝ) ≤ u ^ 3 by positivity)
    linarith [show u ^ 2 * u ^ 5 = u ^ 7 by ring, show u ^ 2 * u ^ 3 = u ^ 5 by ring]
  obtain ⟨hLh_pos, hLh_lt_mh, harea⟩ := strip_height_area_strict_bounds hw_pos hw_u5 hd_u7
  have hmh_bounds :
      (23 / 20 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 6) - (w : ℝ) < (w : ℝ) * (mh : ℝ) ∧
        (w : ℝ) * (mh : ℝ) ≤ (23 / 20 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 6) :=
    mul_floor_div_bounds (by positivity) hw_pos
  obtain ⟨hmh_lb, hmh_ub⟩ := hmh_bounds
  have hLh_lb : 5 * (n : ℝ) ^ ((5 : ℝ) / 6) - 2 * (w : ℝ) < (w : ℝ) * (Lh : ℝ) :=
    (mul_floor_div_sub_one_bounds hw_pos hw_u5).2.1
  rw [hn7] at hmh_lb hmh_ub
  rw [hn5] at hLh_lb
  have hmh_u4 : (mh : ℝ) ≤ (115 / 189 : ℝ) * u ^ 4 := by
    have hmul : (189 / 100 : ℝ) * u ^ 3 * (mh : ℝ) ≤ (w : ℝ) * (mh : ℝ) :=
      mul_le_mul_of_nonneg_right hw_low (Nat.cast_nonneg mh)
    have hchain : (189 / 100 : ℝ) * u ^ 3 * (mh : ℝ) ≤
        (189 / 100 : ℝ) * u ^ 3 * ((115 / 189 : ℝ) * u ^ 4) := by
      linarith [show (189 / 100 : ℝ) * u ^ 3 * ((115 / 189 : ℝ) * u ^ 4) =
        (23 / 20 : ℝ) * u ^ 7 by ring]
    exact le_of_mul_le_mul_left hchain (by positivity)
  have hsqrt_mh : Real.sqrt (mh : ℝ) ≤ (79 / 100 : ℝ) * u ^ 2 := by
    apply sqrt_le_of_sq (by positivity)
    linarith [show ((79 / 100 : ℝ) * u ^ 2) ^ 2 = (6241 / 10000 : ℝ) * u ^ 4 by ring,
      show (0 : ℝ) ≤ u ^ 4 by positivity]
  have hlb_n : 2 * (mh : ℝ) * Real.sqrt (mh : ℝ) < (n : ℝ) := by
    rw [hn_eq]
    have hmul : (mh : ℝ) * Real.sqrt (mh : ℝ) ≤
        ((115 / 189 : ℝ) * u ^ 4) * ((79 / 100 : ℝ) * u ^ 2) :=
      mul_le_mul hmh_u4 hsqrt_mh (Real.sqrt_nonneg _) (by positivity)
    linarith [show ((115 / 189 : ℝ) * u ^ 4) * ((79 / 100 : ℝ) * u ^ 2) =
      (1817 / 3780 : ℝ) * u ^ 6 by ring, show (0 : ℝ) < u ^ 6 by positivity]
  have hub_n : (n : ℝ) < 2 * (mh : ℝ) * ((Lh : ℝ) - Real.sqrt (2 * (mh : ℝ))) := by
    rw [hn_eq]
    have hamgm : Real.sqrt (2 * (mh : ℝ)) ≤ u ^ 2 / 2 + (mh : ℝ) / u ^ 2 :=
      sqrt_two_mul_le_amgm (Nat.cast_nonneg mh) (by positivity)
    have hred : 2 * (mh : ℝ) * ((Lh : ℝ) - (u ^ 2 / 2 + (mh : ℝ) / u ^ 2)) ≤
        2 * (mh : ℝ) * ((Lh : ℝ) - Real.sqrt (2 * (mh : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    set A : ℝ := (w : ℝ) * (mh : ℝ)
    set B : ℝ := (w : ℝ) * (Lh : ℝ)
    have hA_lb : (1149 / 1000 : ℝ) * u ^ 7 ≤ A := by
      have hu4_lb : (1000 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by positivity) hu 4
      have hm := mul_le_mul_of_nonneg_right hu4_lb (show (0 : ℝ) ≤ u ^ 3 by positivity)
      linarith [show u ^ 4 * u ^ 3 = u ^ 7 by ring]
    have hB_lb : (499 / 100 : ℝ) * u ^ 5 ≤ B := by
      have hm := mul_le_mul_of_nonneg_right hu2_lb (show (0 : ℝ) ≤ u ^ 3 by positivity)
      linarith [show u ^ 2 * u ^ 3 = u ^ 5 by ring]
    have hAB_u14 : (573351 / 50000 : ℝ) * u ^ 14 ≤ 2 * A * B * u ^ 2 := by
      have hAB := mul_le_mul hA_lb hB_lb (by positivity) (by positivity)
      have hm := mul_le_mul_of_nonneg_right hAB (show (0 : ℝ) ≤ 2 * u ^ 2 by positivity)
      linarith [show ((1149 / 1000 : ℝ) * u ^ 7) * ((499 / 100 : ℝ) * u ^ 5) * (2 * u ^ 2) =
        (573351 / 50000 : ℝ) * u ^ 14 by ring,
        show A * B * (2 * u ^ 2) = 2 * A * B * u ^ 2 by ring]
    have hAw_u14 : A * (w : ℝ) * u ^ 4 ≤ (69 / 25 : ℝ) * u ^ 14 := by
      have hAw := mul_le_mul hmh_ub hw_high (by positivity) (by positivity)
      have hm := mul_le_mul_of_nonneg_right hAw (show (0 : ℝ) ≤ u ^ 4 by positivity)
      linarith [show ((23 / 20 : ℝ) * u ^ 7) * ((12 / 5 : ℝ) * u ^ 3) * u ^ 4 =
        (69 / 25 : ℝ) * u ^ 14 by ring]
    have hA2_u14 : 2 * A ^ 2 ≤ (529 / 200 : ℝ) * u ^ 14 := by
      have hpow : A ^ 2 ≤ ((23 / 20 : ℝ) * u ^ 7) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmh_ub 2
      linarith [show ((23 / 20 : ℝ) * u ^ 7) ^ 2 = (529 / 400 : ℝ) * u ^ 14 by ring]
    have hw2_u14 : (w : ℝ) ^ 2 * u ^ 8 ≤ (144 / 25 : ℝ) * u ^ 14 := by
      have hpow : (w : ℝ) ^ 2 ≤ ((12 / 5 : ℝ) * u ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hw_high 2
      have hm := mul_le_mul_of_nonneg_right hpow (show (0 : ℝ) ≤ u ^ 8 by positivity)
      linarith [show ((12 / 5 : ℝ) * u ^ 3) ^ 2 * u ^ 8 = (144 / 25 : ℝ) * u ^ 14 by ring]
    have hid : (w : ℝ) ^ 2 * u ^ 2 *
        (2 * (mh : ℝ) * ((Lh : ℝ) - (u ^ 2 / 2 + (mh : ℝ) / u ^ 2)) - u ^ 6) =
        2 * A * B * u ^ 2 - A * (w : ℝ) * u ^ 4 - 2 * A ^ 2 - (w : ℝ) ^ 2 * u ^ 8 := by
      dsimp only [A, B]
      field_simp
      ring
    have hw_real_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
    have hpos_prod : 0 < (w : ℝ) ^ 2 * u ^ 2 *
        (2 * (mh : ℝ) * ((Lh : ℝ) - (u ^ 2 / 2 + (mh : ℝ) / u ^ 2)) - u ^ 6) := by
      rw [hid]
      have hu14_pos : (0 : ℝ) < u ^ 14 := by positivity
      linarith
    have hpos_factor :
        0 < 2 * (mh : ℝ) * ((Lh : ℝ) - (u ^ 2 / 2 + (mh : ℝ) / u ^ 2)) - u ^ 6 :=
      pos_of_mul_pos_right hpos_prod (by positivity : 0 ≤ (w : ℝ) ^ 2 * u ^ 2)
    linarith
  exact ⟨hLh_pos, hLh_lt_mh, hlb_n, hub_n, harea⟩

private lemma area_strict_bounds_of_mem_partitionSquare {n : ℕ}
    (hn : partitionSquareThreshold ≤ n) {r : PlacedRect} (hr : r ∈ partitionSquare n) :
    (23 / 20 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 6) - 5 * (n : ℝ) ^ ((5 : ℝ) / 6) < (r.area : ℝ) ∧
      (r.area : ℝ) < (23 / 20 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 6) + 5 * (n : ℝ) ^ ((5 : ℝ) / 6) := by
  rw [partitionSquare_def] at hr
  rcases dims_of_mem_stripTiling hr with ⟨w, hwW, h, hhH, _, _, harea⟩
  obtain ⟨hLw_pos, hLw_lt_mw, hW_lb, hW_ub, hw_bounds⟩ := partitionSquare_width_preconds hn
  have hw_Icc := rangeSubsetSum_subset_Icc hLw_pos hLw_lt_mw hW_lb hW_ub hwW
  obtain ⟨hw_pos, _, hw_low, hw_high⟩ := hw_bounds w hw_Icc
  obtain ⟨hLh_pos, hLh_lt_mh, hH_lb, hH_ub, hH_area⟩ :=
    partitionSquare_height_preconds hn hw_pos hw_low hw_high
  have hh_Icc := rangeSubsetSum_subset_Icc hLh_pos hLh_lt_mh hH_lb hH_ub hhH
  rw [harea, Nat.cast_mul]
  exact hH_area h hh_Icc

private lemma partitionSquare_mondrian_aux {n : ℕ} (hn : partitionSquareThreshold ≤ n) :
    2 ≤ #(partitionSquare n) ∧
      IsSquareTiling n (partitionSquare n) ∧
      ((partitionSquare n) : Set PlacedRect).InjOn PlacedRect.dims := by
  let mw := Nat.floor ((43 / 20 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2))
  let Lw := Nat.floor ((1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2))
  let W := rangeSubsetSum mw Lw n
  let H := fun w : ℕ ↦
    let mh := Nat.floor ((23 / 20 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 6) / (w : ℝ))
    let Lh := Nat.floor (5 * (n : ℝ) ^ ((5 : ℝ) / 6) / (w : ℝ)) - 1
    rangeSubsetSum mh Lh n
  obtain ⟨hLw_pos, hLw_lt_mw, hW_lb, hW_ub, hw_bounds⟩ := partitionSquare_width_preconds hn
  have hW_sub := rangeSubsetSum_subset_Icc hLw_pos hLw_lt_mw hW_lb hW_ub
  have hW_sum := sum_rangeSubsetSum hLw_pos hLw_lt_mw hW_lb hW_ub
  have hn_pos : 0 < n := by rw [partitionSquareThreshold_def] at hn; omega
  have hW_card : 2 ≤ #W :=
    two_le_card_of_sum_eq_of_lt hn_pos hW_sum fun w hw ↦ (hw_bounds w (hW_sub hw)).2.1
  have hW_pos : ∀ w ∈ W, 0 < w := fun w hw ↦
    pos_of_mem_rangeSubsetSum hLw_pos hLw_lt_mw hW_lb hW_ub hw
  have hH_pos : ∀ w ∈ W, ∀ h ∈ H w, 0 < h := by
    intro w hw h hh
    obtain ⟨hw_pos, _, hw_low, hw_high⟩ := hw_bounds w (hW_sub hw)
    obtain ⟨hLh_pos, hLh_lt_mh, hH_lb, hH_ub, _⟩ :=
      partitionSquare_height_preconds hn hw_pos hw_low hw_high
    exact pos_of_mem_rangeSubsetSum hLh_pos hLh_lt_mh hH_lb hH_ub hh
  have hH_sum : ∀ w ∈ W, ∑ h ∈ H w, h = n := by
    intro w hw
    obtain ⟨hw_pos, _, hw_low, hw_high⟩ := hw_bounds w (hW_sub hw)
    obtain ⟨hLh_pos, hLh_lt_mh, hH_lb, hH_ub, _⟩ :=
      partitionSquare_height_preconds hn hw_pos hw_low hw_high
    exact sum_rangeSubsetSum hLh_pos hLh_lt_mh hH_lb hH_ub
  have h_lt : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ h ∈ H w₂, w₁ < h := by
    intro w₁ hw₁ w₂ hw₂ h hh
    have hw₁_high := (hw_bounds w₁ (hW_sub hw₁)).2.2.2
    obtain ⟨hw₂_pos, _, hw₂_low, hw₂_high⟩ := hw_bounds w₂ (hW_sub hw₂)
    obtain ⟨hLh_pos, hLh_lt_mh, hH_lb, hH_ub, hH_area⟩ :=
      partitionSquare_height_preconds hn hw₂_pos hw₂_low hw₂_high
    have hh_Icc := rangeSubsetSum_subset_Icc hLh_pos hLh_lt_mh hH_lb hH_ub hh
    have hwh_lb := (hH_area h hh_Icc).1
    set u := sixthRoot n
    have hu : (1000 : ℝ) ≤ u := thousand_le_sixthRoot hn
    rw [(sixthRoot_pow_five n).symm, (sixthRoot_pow_seven n).symm] at hwh_lb
    have hw₁w₂ : (w₂ : ℝ) * (w₁ : ℝ) ≤ (144 / 25 : ℝ) * u ^ 6 := by
      have hm := mul_le_mul hw₂_high hw₁_high (by positivity) (by positivity)
      linarith [show ((12 / 5 : ℝ) * u ^ 3) * ((12 / 5 : ℝ) * u ^ 3) =
        (144 / 25 : ℝ) * u ^ 6 by ring]
    have hu6_u7 : (1000 : ℝ) * u ^ 6 ≤ u ^ 7 := by
      have hm := mul_le_mul_of_nonneg_right hu (show (0 : ℝ) ≤ u ^ 6 by positivity)
      linarith [show u * u ^ 6 = u ^ 7 by ring]
    have hu5_u6 : (1000 : ℝ) * u ^ 5 ≤ u ^ 6 := by
      have hm := mul_le_mul_of_nonneg_right hu (show (0 : ℝ) ≤ u ^ 5 by positivity)
      linarith [show u * u ^ 5 = u ^ 6 by ring]
    have hw₂_real_pos : (0 : ℝ) < (w₂ : ℝ) := by exact_mod_cast hw₂_pos
    have hlt_real : (w₁ : ℝ) < (h : ℝ) :=
      lt_of_mul_lt_mul_left
        (by linarith [show (0 : ℝ) ≤ u ^ 5 by positivity] :
          (w₂ : ℝ) * (w₁ : ℝ) < (w₂ : ℝ) * (h : ℝ))
        hw₂_real_pos.le
    exact_mod_cast hlt_real
  let P := stripMondrianPartition hW_card hW_pos hW_sum hH_pos hH_sum h_lt
  exact ⟨P.two_le_card, P.isSquareTiling, P.injOn_dims⟩

/-- Packaging of `partitionSquare n` as a verified `MondrianPartition n` for all
`n ≥ partitionSquareThreshold`. -/
noncomputable def partitionSquareMondrian {n : ℕ}
    (hn : partitionSquareThreshold ≤ n) : MondrianPartition n where
  rects := partitionSquare n
  two_le_card := by exact (partitionSquare_mondrian_aux hn).1
  isSquareTiling := by exact (partitionSquare_mondrian_aux hn).2.1
  injOn_dims := by exact (partitionSquare_mondrian_aux hn).2.2

@[simp, grind =]
theorem rects_partitionSquareMondrian {n : ℕ} (hn : partitionSquareThreshold ≤ n) :
    (partitionSquareMondrian hn).rects = partitionSquare n :=
  rfl

/-- Every rectangle output by `partitionSquare n` (for `n ≥ partitionSquareThreshold`) has upper
right coordinates bounded by `(n, n)`, so all four corner coordinates lie in `{0, ..., n}`. -/
theorem corners_le_of_mem_partitionSquare {n : ℕ} (hn : partitionSquareThreshold ≤ n)
    {r : PlacedRect} (hr : r ∈ partitionSquare n) : r.x₁ ≤ n ∧ r.y₁ ≤ n := by
  rw [← rects_partitionSquareMondrian hn] at hr
  exact ⟨(partitionSquareMondrian hn).isSquareTiling.x₁_le hr,
    (partitionSquareMondrian hn).isSquareTiling.y₁_le hr⟩

/-- Every rectangle output by `partitionSquare n` (for `n ≥ partitionSquareThreshold`) has area
within `5 * n^{5/6}` of `(23 / 20) * n^{7/6}`. -/
theorem abs_area_sub_le_of_mem_partitionSquare {n : ℕ} (hn : partitionSquareThreshold ≤ n)
    {r : PlacedRect} (hr : r ∈ partitionSquare n) :
    |(r.area : ℝ) - (23 / 20 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 6)| ≤
      5 * (n : ℝ) ^ ((5 : ℝ) / 6) := by
  obtain ⟨hlb, hub⟩ := area_strict_bounds_of_mem_partitionSquare hn hr
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Explicit defect bound for `partitionSquareMondrian`: for all `n ≥ partitionSquareThreshold`,
the defect is at most `10 * n^{5/6}`. -/
theorem defect_partitionSquareMondrian_le {n : ℕ} (hn : partitionSquareThreshold ≤ n) :
    ((partitionSquareMondrian hn).defect : ℝ) ≤ 10 * (n : ℝ) ^ ((5 : ℝ) / 6) := by
  have hdef := (partitionSquareMondrian hn).defect_le_of_area_bounds
    (a := (23 / 20 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 6) - 5 * (n : ℝ) ^ ((5 : ℝ) / 6))
    (b := (23 / 20 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 6) + 5 * (n : ℝ) ^ ((5 : ℝ) / 6))
    fun r hr ↦ by
      rw [rects_partitionSquareMondrian hn] at hr
      obtain ⟨hlb, hub⟩ := area_strict_bounds_of_mem_partitionSquare hn hr
      exact ⟨hlb.le, hub.le⟩
  linarith

/-- Totalized defect sequence of `partitionSquareMondrian`, equal to
`((partitionSquareMondrian h).defect : ℝ)` for `n ≥ partitionSquareThreshold` and `0` below the
threshold, suitable for `Filter.atTop` asymptotic statements. -/
noncomputable def partitionSquareDefect (n : ℕ) : ℝ :=
  if h : partitionSquareThreshold ≤ n then ((partitionSquareMondrian h).defect : ℝ) else 0

/-- Definitional unfolding of `partitionSquareDefect`. -/
theorem partitionSquareDefect_def (n : ℕ) :
    partitionSquareDefect n =
      if h : partitionSquareThreshold ≤ n then ((partitionSquareMondrian h).defect : ℝ) else 0 :=
  rfl

/-- Above `partitionSquareThreshold`, `partitionSquareDefect n` agrees with the defect of
`partitionSquareMondrian`. -/
theorem partitionSquareDefect_of_le {n : ℕ} (hn : partitionSquareThreshold ≤ n) :
    partitionSquareDefect n = ((partitionSquareMondrian hn).defect : ℝ) := by
  rw [partitionSquareDefect_def]
  split_ifs
  rfl

/-- Below `partitionSquareThreshold`, `partitionSquareDefect n` evaluates to `0`. -/
theorem partitionSquareDefect_of_lt {n : ℕ} (hn : n < partitionSquareThreshold) :
    partitionSquareDefect n = 0 := by
  rw [partitionSquareDefect_def]
  split_ifs with h
  · omega
  · rfl

/-- The defect of `partitionSquare` grows as `O(n^{5/6})` as `n → ∞`. -/
theorem partitionSquareDefect_isBigO :
    partitionSquareDefect =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ ((5 : ℝ) / 6) := by
  refine Asymptotics.IsBigO.of_bound 10 (Filter.eventually_atTop.mpr ⟨partitionSquareThreshold, ?_⟩)
  intro n hn
  rw [partitionSquareDefect_of_le hn]
  have hdef_nn : 0 ≤ ((partitionSquareMondrian hn).defect : ℝ) := Nat.cast_nonneg _
  have hrpow_nn : 0 ≤ (n : ℝ) ^ ((5 : ℝ) / 6) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [Real.norm_of_nonneg hdef_nn, Real.norm_of_nonneg hrpow_nn]
  exact defect_partitionSquareMondrian_le hn

/-- Explicit two-sided bounds on the number of tiles produced by `partitionSquare n`: for all
`n ≥ partitionSquareThreshold`, `(1 / 2) * n^{5/6} ≤ #(partitionSquare n) ≤ n^{5/6}`. -/
theorem card_partitionSquare_bounds {n : ℕ} (hn : partitionSquareThreshold ≤ n) :
    (1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 6) ≤ (#(partitionSquare n) : ℝ) ∧
      (#(partitionSquare n) : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 6) := by
  set u := sixthRoot n
  have hu : (1000 : ℝ) ≤ u := thousand_le_sixthRoot hn
  have hu_pos : 0 < u := by linarith
  have hu2_lb : (1000 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
  have hn_eq : (n : ℝ) = u ^ 6 := (sixthRoot_pow_six n).symm
  have hn5 : (n : ℝ) ^ ((5 : ℝ) / 6) = u ^ 5 := (sixthRoot_pow_five n).symm
  have hn7 : (n : ℝ) ^ ((7 : ℝ) / 6) = u ^ 7 := (sixthRoot_pow_seven n).symm
  have hu5_u7 : (1000 : ℝ) ^ 2 * u ^ 5 ≤ u ^ 7 := by
    have hm := mul_le_mul_of_nonneg_right hu2_lb (show (0 : ℝ) ≤ u ^ 5 by positivity)
    linarith [show u ^ 2 * u ^ 5 = u ^ 7 by ring]
  have hcard := (partitionSquareMondrian hn).card_rects_bounds_of_area_bounds
    (a := u ^ 7) (b := 2 * u ^ 7) (by positivity) (by positivity)
    fun r hr ↦ by
      rw [rects_partitionSquareMondrian hn] at hr
      obtain ⟨hlb, hub⟩ := area_strict_bounds_of_mem_partitionSquare hn hr
      rw [hn5, hn7] at hlb hub
      exact ⟨by linarith, by linarith⟩
  rw [rects_partitionSquareMondrian hn] at hcard
  have hlow_eq : (n : ℝ) ^ 2 / (2 * u ^ 7) = (1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 6) := by
    rw [hn5, hn_eq]
    field_simp
  have hhigh_eq : (n : ℝ) ^ 2 / u ^ 7 = (n : ℝ) ^ ((5 : ℝ) / 6) := by
    rw [hn5, hn_eq]
    field_simp
  exact ⟨hlow_eq ▸ hcard.1, hhigh_eq ▸ hcard.2⟩

/-- The number of tiles produced by `partitionSquare` is `Θ(n^{5/6})` as `n → ∞`. -/
theorem card_partitionSquare_isTheta :
    (fun n : ℕ ↦ (#(partitionSquare n) : ℝ)) =Θ[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((5 : ℝ) / 6) := by
  refine Asymptotics.IsBigO.antisymm ?_ ?_
  · refine Asymptotics.IsBigO.of_bound'
      (Filter.eventually_atTop.mpr ⟨partitionSquareThreshold, fun n hn ↦ ?_⟩)
    have hcard_nn : 0 ≤ (#(partitionSquare n) : ℝ) := Nat.cast_nonneg _
    have hrpow_nn : 0 ≤ (n : ℝ) ^ ((5 : ℝ) / 6) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rw [Real.norm_of_nonneg hcard_nn, Real.norm_of_nonneg hrpow_nn]
    exact (card_partitionSquare_bounds hn).2
  · refine Asymptotics.IsBigO.of_bound 2
      (Filter.eventually_atTop.mpr ⟨partitionSquareThreshold, fun n hn ↦ ?_⟩)
    have hcard_nn : 0 ≤ (#(partitionSquare n) : ℝ) := Nat.cast_nonneg _
    have hrpow_nn : 0 ≤ (n : ℝ) ^ ((5 : ℝ) / 6) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rw [Real.norm_of_nonneg hrpow_nn, Real.norm_of_nonneg hcard_nn]
    linarith [(card_partitionSquare_bounds hn).1]

/-! ### Main Upper Bound Theorem and Global Existence for `n ≥ 3` -/

/-- Main upper bound on the Mondrian Art Problem: there exists `n₀` such that for every `n ≥ n₀`,
there exists a Mondrian partition of the `n × n` square with defect at most `10 * n^{5/6}`. -/
theorem exists_mondrianPartition_defect_le :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ P : MondrianPartition n,
      (P.defect : ℝ) ≤ 10 * (n : ℝ) ^ ((5 : ℝ) / 6) :=
  ⟨partitionSquareThreshold, fun _ hn ↦
    ⟨partitionSquareMondrian hn, defect_partitionSquareMondrian_le hn⟩⟩

/-- Filter formulation of the main upper bound: eventually for `n` along `Filter.atTop`, there
exists a Mondrian partition of the `n × n` square with defect at most `10 * n^{5/6}`. -/
theorem exists_mondrianPartition_defect_eventually_le :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ P : MondrianPartition n,
      (P.defect : ℝ) ≤ 10 * (n : ℝ) ^ ((5 : ℝ) / 6) :=
  Filter.eventually_atTop.mpr exists_mondrianPartition_defect_le

/-- Explicit 3-rectangle Mondrian partition of any `n × n` square with `3 ≤ n`, decomposing
`[0, n] × [0, n]` into `[0, 1] × [0, n]` (`1 × n`), `[1, n] × [0, 1]` (`(n - 1) × 1`), and
`[1, n] × [1, n]` (`(n - 1) × (n - 1)`). -/
def mondrianPartitionOfThreeLe {n : ℕ} (hn : 3 ≤ n) : MondrianPartition n where
  rects :=
    {⟨0, 0, 1, n, by omega, by omega⟩,
     ⟨1, 0, n, 1, by omega, by omega⟩,
     ⟨1, 1, n, n, by omega, by omega⟩}
  two_le_card := by
    let r₁ : PlacedRect := ⟨0, 0, 1, n, by omega, by omega⟩
    let r₂ : PlacedRect := ⟨1, 0, n, 1, by omega, by omega⟩
    let r₃ : PlacedRect := ⟨1, 1, n, n, by omega, by omega⟩
    have h₁₂ : r₁ ≠ r₂ := fun h ↦ by
      have := congrArg PlacedRect.x₀ h; dsimp [r₁, r₂] at this; omega
    have h₁₃ : r₁ ≠ r₃ := fun h ↦ by
      have := congrArg PlacedRect.x₀ h; dsimp [r₁, r₃] at this; omega
    have h₂₃ : r₂ ≠ r₃ := fun h ↦ by
      have := congrArg PlacedRect.y₀ h; dsimp [r₂, r₃] at this; omega
    have hnot₁ : r₁ ∉ ({r₂, r₃} : Finset PlacedRect) := by simp [h₁₂, h₁₃]
    have hnot₂ : r₂ ∉ ({r₃} : Finset PlacedRect) := by simp [h₂₃]
    change 2 ≤ #(insert r₁ (insert r₂ {r₃}))
    rw [Finset.card_insert_of_notMem hnot₁, Finset.card_insert_of_notMem hnot₂,
      Finset.card_singleton]
    omega
  isSquareTiling := by
    let r₁ : PlacedRect := ⟨0, 0, 1, n, by omega, by omega⟩
    let r₂ : PlacedRect := ⟨1, 0, n, 1, by omega, by omega⟩
    let r₃ : PlacedRect := ⟨1, 1, n, n, by omega, by omega⟩
    have h₁₂ : r₁ ≠ r₂ := fun h ↦ by
      have := congrArg PlacedRect.x₀ h; dsimp [r₁, r₂] at this; omega
    have h₁₃ : r₁ ≠ r₃ := fun h ↦ by
      have := congrArg PlacedRect.x₀ h; dsimp [r₁, r₃] at this; omega
    have h₂₃ : r₂ ≠ r₃ := fun h ↦ by
      have := congrArg PlacedRect.y₀ h; dsimp [r₂, r₃] at this; omega
    refine isSquareTiling_of_pairwiseDisjoint_of_sum_area_eq ?_ ?_ ?_ ?_
    · intro a ha b hb hab
      change Disjoint a.cells b.cells
      rw [PlacedRect.disjoint_cells_iff]
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · left; dsimp [r₁, r₂]; omega
      · left; dsimp [r₁, r₃]; omega
      · right; left; dsimp [r₁, r₂]; omega
      · exact absurd rfl hab
      · right; right; left; dsimp [r₂, r₃]; omega
      · right; left; dsimp [r₁, r₃]; omega
      · right; right; right; dsimp [r₂, r₃]; omega
      · exact absurd rfl hab
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> dsimp [r₁, r₂, r₃] <;> omega
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> dsimp [r₁, r₂, r₃] <;> omega
    · have hnot₁ : r₁ ∉ ({r₂, r₃} : Finset PlacedRect) := by simp [h₁₂, h₁₃]
      have hnot₂ : r₂ ∉ ({r₃} : Finset PlacedRect) := by simp [h₂₃]
      change ∑ x ∈ insert r₁ (insert r₂ {r₃}), x.area = n * n
      rw [Finset.sum_insert hnot₁, Finset.sum_insert hnot₂, Finset.sum_singleton]
      simp only [PlacedRect.area_def, PlacedRect.width_def, PlacedRect.height_def, r₁, r₂, r₃]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.sub_zero, Nat.add_sub_cancel]
      ring
  injOn_dims := by
    intro a ha b hb hd
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rw [PlacedRect.dims_eq_dims_iff] at hd
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · rfl
    · simp only [PlacedRect.width_def, PlacedRect.height_def] at hd; omega
    · simp only [PlacedRect.width_def, PlacedRect.height_def] at hd; omega
    · simp only [PlacedRect.width_def, PlacedRect.height_def] at hd; omega
    · rfl
    · simp only [PlacedRect.width_def, PlacedRect.height_def] at hd; omega
    · simp only [PlacedRect.width_def, PlacedRect.height_def] at hd; omega
    · simp only [PlacedRect.width_def, PlacedRect.height_def] at hd; omega
    · rfl

@[simp, grind =]
theorem rects_mondrianPartitionOfThreeLe {n : ℕ} (hn : 3 ≤ n) :
    (mondrianPartitionOfThreeLe hn).rects =
      {⟨0, 0, 1, n, by omega, by omega⟩,
       ⟨1, 0, n, 1, by omega, by omega⟩,
       ⟨1, 1, n, n, by omega, by omega⟩} :=
  rfl

/-- Characterization of square sizes admitting a Mondrian partition: an `n × n` square admits a
Mondrian partition if and only if `3 ≤ n`. -/
theorem nonempty_mondrianPartition_iff {n : ℕ} :
    Nonempty (MondrianPartition n) ↔ 3 ≤ n := by
  refine ⟨fun ⟨P⟩ ↦ ?_, fun hn ↦ ⟨mondrianPartitionOfThreeLe hn⟩⟩
  by_contra hlt
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact isEmpty_mondrianPartition_zero.false P
  · exact isEmpty_mondrianPartition_one.false P
  · exact isEmpty_mondrianPartition_two.false P

/-- Global `O(n^{5/6})` existence across all valid square sizes: there exists an absolute constant
`C > 0` such that for every `n ≥ 3`, the `n × n` square admits a Mondrian partition of defect at
most `C * n^{5/6}`. -/
theorem exists_const_mondrianPartition_defect_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 3, ∃ P : MondrianPartition n,
      (P.defect : ℝ) ≤ C * (n : ℝ) ^ ((5 : ℝ) / 6) := by
  refine ⟨(partitionSquareThreshold : ℝ) ^ 2, ?_, fun n hn3 ↦ ?_⟩
  · rw [partitionSquareThreshold_def]
    positivity
  · by_cases hlarge : partitionSquareThreshold ≤ n
    · refine ⟨partitionSquareMondrian hlarge, (defect_partitionSquareMondrian_le hlarge).trans ?_⟩
      have hC : (10 : ℝ) ≤ (partitionSquareThreshold : ℝ) ^ 2 := by
        rw [partitionSquareThreshold_def]
        norm_num
      exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · let P := mondrianPartitionOfThreeLe hn3
      refine ⟨P, ?_⟩
      rcases P.exists_area_eq_maxArea with ⟨r, hr, hmax⟩
      have hmax_le : P.maxArea ≤ n * n := by
        calc
          P.maxArea = r.area := hmax.symm
          _ ≤ ∑ x ∈ P.rects, x.area :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr
          _ = n * n := P.isSquareTiling.sum_area_eq
      have hdef_le_nat : P.defect ≤ n * n := by
        rw [MondrianPartition.defect_def]
        omega
      have hdef_le_real : (P.defect : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hcast : (P.defect : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr hdef_le_nat
        simpa only [Nat.cast_mul, sq] using hcast
      have hn_le : (n : ℝ) ≤ (partitionSquareThreshold : ℝ) :=
        Nat.cast_le.mpr (Nat.le_of_lt (Nat.lt_of_not_ge hlarge))
      have hsq_le : (n : ℝ) ^ 2 ≤ (partitionSquareThreshold : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2
      have h1_rpow : (1 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 6) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
      calc
        (P.defect : ℝ) ≤ (partitionSquareThreshold : ℝ) ^ 2 * 1 := by linarith
        _ ≤ (partitionSquareThreshold : ℝ) ^ 2 * (n : ℝ) ^ ((5 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left h1_rpow (by positivity)

end Papers.arxiv_2609_01998
