module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chanatip Sujsuntinukul, Christophe
   Chesneau, "Variants of the Damascus inequality", arXiv:2601.00916 (v4),
   https://arxiv.org/abs/2601.00916, DOI: https://doi.org/10.1007/s11139-026-01345-1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00916.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Triple Cubic Damascus Inequality (`m = 3, n = 3`)

This module formalizes Theorem 3.2 (`\label{finally}`, Section 3) of Sujsuntinukul and Chesneau
(`arXiv:2601.00916v4`), proving that `S_3^3(x, y, z) ≤ 0` on the constraint hypersurface
`H_3 = {(x, y, z) ∈ (0, ∞)^3 : x y z = 1}` with equality if and only if `(x, y, z) = (1, 1, 1)`.

## Main declarations

- `Papers.«arxiv-2601.00916».damascusSum_three_three_le_zero`: global non-positivity `S_3^3 ≤ 0` on
  `H_3`.
- `Papers.«arxiv-2601.00916».eq_ones_of_damascusSum_three_three_eq_zero`: equality characterization
  `S_3^3(x) = 0 → x = (1, 1, 1)` on `H_3`.

## Source correspondence

- `main.tex` (`arXiv:2601.00916v4`), Section 3
  (Theorem 3.2, `\label{finally}`):
  - Auxiliary logarithmic comparison `f(x) = (x^3 - 1)/(x^4 + 1) - (3/2) log x` on `[4/5, ∞)`.
  - Case analysis when at least one coordinate lies in `(0, 4/5)`, using global bounds on
    `h(x) = (x^3 - 1)/(x^4 + 1)` and GA-concavity (`IsGAConcaveOn`) of `h` on `(9/10, 14/5)`.
-/

public section

namespace Papers.arxiv_2601_00916

/-! ### Part A: Logarithmic comparison function `f3` on `[4/5, ∞)` -/

/-- Auxiliary function `f(x) = (x^3 - 1)/(x^4 + 1) - (3/2) log x` from the proof of
Theorem `\label{finally}`. -/
private noncomputable def f3 (x : ℝ) : ℝ :=
  (x ^ 3 - 1) / (x ^ 4 + 1) - (3 / 2) * Real.log x

/-- Numerator polynomial `3 x^8 + 2 x^7 - 2 x^4 - 6 x^3 + 3` of `-2 x (x^4 + 1)^2 f'(x)`. -/
private def f3Num (x : ℝ) : ℝ :=
  3 * x ^ 8 + 2 * x ^ 7 - 2 * x ^ 4 - 6 * x ^ 3 + 3

/-- Cofactor `3 x^7 + 5 x^6 + 5 x^5 + 5 x^4 + 3 x^3 - 3 x^2 - 3 x - 3` in `f3Num x`. -/
private def f3Cofactor (x : ℝ) : ℝ :=
  3 * x ^ 7 + 5 * x ^ 6 + 5 * x ^ 5 + 5 * x ^ 4 + 3 * x ^ 3 - 3 * x ^ 2 - 3 * x - 3

private lemma f3Num_eq_sub_one_mul (x : ℝ) : f3Num x = (x - 1) * f3Cofactor x := by
  unfold f3Num f3Cofactor
  ring

private lemma hasDerivAt_f3 {x : ℝ} (hx : 0 < x) :
    HasDerivAt f3 (-f3Num x / (2 * x * (x ^ 4 + 1) ^ 2)) x := by
  have hd : x ^ 4 + 1 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 3 - 1) (3 * x ^ 2) x := by
    simpa using ((hasDerivAt_pow 3 x).sub_const 1)
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 4 + 1) (4 * x ^ 3) x := by
    simpa using ((hasDerivAt_pow 4 x).add_const 1)
  have hrat : HasDerivAt (fun t : ℝ ↦ (t ^ 3 - 1) / (t ^ 4 + 1))
      ((3 * x ^ 2 * (x ^ 4 + 1) - (x ^ 3 - 1) * (4 * x ^ 3)) / (x ^ 4 + 1) ^ 2) x :=
    hnum.div hden hd
  have hlog : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * Real.log t) ((3 / 2) * x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_mul (3 / 2)
  refine (hrat.sub hlog).congr_deriv ?_
  unfold f3Num
  field_simp [hx.ne', hd]
  ring

private lemma deriv_f3_eq {x : ℝ} (hx : 0 < x) :
    deriv f3 x = -f3Num x / (2 * x * (x ^ 4 + 1) ^ 2) :=
  (hasDerivAt_f3 hx).deriv

private lemma f3Num_pos_of_Icc {a b x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hgap : 2 * b ^ 4 + 6 * b ^ 3 < 3 * a ^ 8 + 2 * a ^ 7 + 3) : 0 < f3Num x := by
  have hx0 : 0 ≤ x := ha.trans hax
  have ha8 : a ^ 8 ≤ x ^ 8 := pow_le_pow_left₀ ha hax 8
  have ha7 : a ^ 7 ≤ x ^ 7 := pow_le_pow_left₀ ha hax 7
  have hb4 : x ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hx0 hxb 4
  have hb3 : x ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 hxb 3
  unfold f3Num
  linarith

private lemma f3Num_pos_on_Ioc_four_fifths {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 4 / 5) :
    0 < f3Num x := by
  by_cases h1 : x ≤ 7 / 10
  · exact f3Num_pos_of_Icc le_rfl hx0.le h1 (by norm_num)
  push Not at h1
  by_cases h2 : x ≤ 3 / 4
  · exact f3Num_pos_of_Icc (by norm_num) h1.le h2 (by norm_num)
  push Not at h2
  by_cases h3 : x ≤ 31 / 40
  · exact f3Num_pos_of_Icc (by norm_num) h2.le h3 (by norm_num)
  push Not at h3
  by_cases h4 : x ≤ 157 / 200
  · exact f3Num_pos_of_Icc (by norm_num) h3.le h4 (by norm_num)
  push Not at h4
  by_cases h5 : x ≤ 79 / 100
  · exact f3Num_pos_of_Icc (by norm_num) h4.le h5 (by norm_num)
  push Not at h5
  by_cases h6 : x ≤ 159 / 200
  · exact f3Num_pos_of_Icc (by norm_num) h5.le h6 (by norm_num)
  push Not at h6
  by_cases h7 : x ≤ 319 / 400
  · exact f3Num_pos_of_Icc (by norm_num) h6.le h7 (by norm_num)
  push Not at h7
  exact f3Num_pos_of_Icc (by norm_num) h7.le hx (by norm_num)

private lemma f3Cofactor_pos_of_nine_tenths_le {x : ℝ} (hx : 9 / 10 ≤ x) :
    0 < f3Cofactor x := by
  have hx0 : 0 ≤ x := by linarith
  by_cases hx1 : x ≤ 1
  · have h7 : (9 / 10 : ℝ) ^ 7 ≤ x ^ 7 := pow_le_pow_left₀ (by norm_num) hx 7
    have h6 : (9 / 10 : ℝ) ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ (by norm_num) hx 6
    have h5 : (9 / 10 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx 5
    have h4 : (9 / 10 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
    have h3 : (9 / 10 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
    have h2 : x ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hx0 hx1 2
    unfold f3Cofactor
    linarith
  · push Not at hx1
    have h7 : 1 ≤ x ^ 7 := one_le_pow₀ hx1.le
    have h6 : 1 ≤ x ^ 6 := one_le_pow₀ hx1.le
    have h3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1.le
    have h52 : x ^ 2 ≤ x ^ 5 := pow_le_pow_right₀ hx1.le (by decide)
    have h41 : x ≤ x ^ 4 := by
      calc
        x = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ 4 := pow_le_pow_right₀ hx1.le (by decide)
    have hx5 : 0 ≤ x ^ 5 := by positivity
    have hx4 : 0 ≤ x ^ 4 := by positivity
    unfold f3Cofactor
    linarith

private lemma deriv_f3_pos_on_Ico_nine_tenths {x : ℝ} (hx : 9 / 10 ≤ x) (hx1 : x < 1) :
    0 < deriv f3 x := by
  have hx0 : 0 < x := by linarith
  rw [deriv_f3_eq hx0, f3Num_eq_sub_one_mul]
  have hneg : (x - 1) * f3Cofactor x < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.2 hx1) (f3Cofactor_pos_of_nine_tenths_le hx)
  exact div_pos (neg_pos.2 hneg) (by positivity)

private lemma deriv_f3_neg_on_Ioi_one {x : ℝ} (hx1 : 1 < x) : deriv f3 x < 0 := by
  have hx0 : 0 < x := by linarith
  rw [deriv_f3_eq hx0, f3Num_eq_sub_one_mul]
  have hpos : 0 < (x - 1) * f3Cofactor x :=
    mul_pos (sub_pos.2 hx1) (f3Cofactor_pos_of_nine_tenths_le (by linarith))
  exact div_neg_of_neg_of_pos (neg_lt_zero.2 hpos) (by positivity)

/-- Second-order Taylor lower bound `1 + t + t^2 / 2 ≤ exp t` for `0 ≤ t`. -/
private lemma one_add_add_sq_div_two_le_exp {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h
  linarith

private lemma log_twenty_div_seventeen_lt : Real.log (20 / 17 : ℝ) < 41 / 250 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp := one_add_add_sq_div_two_le_exp (by norm_num : (0 : ℝ) ≤ 41 / 250)
  linarith [show (20 / 17 : ℝ) < 1 + 41 / 250 + (41 / 250) ^ 2 / 2 by norm_num]

private lemma neg_log_le_rational {x : ℝ} (hx : 0 < x) :
    -Real.log x ≤ 17 / (20 * x) - 209 / 250 := by
  have hpos : 0 < (17 / 20 : ℝ) / x := by positivity
  have hlog1 : Real.log ((17 / 20 : ℝ) / x) ≤ (17 / 20 : ℝ) / x - 1 :=
    Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by norm_num) hx.ne'] at hlog1
  have hlog2 : Real.log (17 / 20 : ℝ) = -Real.log (20 / 17 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  have hlog3 : Real.log (20 / 17 : ℝ) < 41 / 250 := log_twenty_div_seventeen_lt
  have hdiv : (17 / 20 : ℝ) / x = 17 / (20 * x) := by ring
  linarith

private lemma f3_neg_on_Icc_four_fifths_nine_tenths {x : ℝ} (hx1 : 4 / 5 ≤ x) (hx2 : x ≤ 9 / 10) :
    f3 x < 0 := by
  have hx0 : 0 < x := by linarith
  have hd : 0 < 1000 * x * (x ^ 4 + 1) := by positivity
  have hlog : -Real.log x ≤ 17 / (20 * x) - 209 / 250 := neg_log_le_rational hx0
  let R : ℝ → ℝ := fun t ↦ -1254 * t ^ 5 + 2275 * t ^ 4 - 2254 * t + 1275
  have hd1 : deriv R = fun s : ℝ ↦ -6270 * s ^ 4 + 9100 * s ^ 3 - 2254 := by
    ext s
    have hp5 := (hasDerivAt_pow 5 s).const_mul (-1254 : ℝ)
    have hp4 := (hasDerivAt_pow 4 s).const_mul (2275 : ℝ)
    have hp1 := (hasDerivAt_id s).const_mul (2254 : ℝ)
    have h1 : HasDerivAt R (-6270 * s ^ 4 + 9100 * s ^ 3 - 2254) s := by
      refine (((hp5.add hp4).sub hp1).add_const (1275 : ℝ)).congr_deriv ?_
      ring
    exact h1.deriv
  have hconv : ConvexOn ℝ (Set.Icc (4 / 5) (9 / 10)) R := by
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop)
      (by rw [hd1]; fun_prop) ?_
    intro t ht
    rw [interior_Icc] at ht
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    have hd2 : deriv (deriv R) t = 120 * t ^ 2 * (455 / 2 - 209 * t) := by
      rw [hd1]
      have hp4 := (hasDerivAt_pow 4 t).const_mul (-6270 : ℝ)
      have hp3 := (hasDerivAt_pow 3 t).const_mul (9100 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ -6270 * s ^ 4 + 9100 * s ^ 3 - 2254)
          (120 * t ^ 2 * (455 / 2 - 209 * t)) t := by
        refine ((hp4.add hp3).sub_const (2254 : ℝ)).congr_deriv ?_
        ring
      exact h2.deriv
    rw [hd2]
    have ht_hi : t < 9 / 10 := ht.2
    have hpos_fac : 0 < 455 / 2 - 209 * t := by linarith
    positivity
  have hR_le : R x ≤ max (R (4 / 5)) (R (9 / 10)) := by
    have hsub : (4 / 5 : ℝ) ≤ 9 / 10 := by norm_num
    obtain ⟨a, b, ha, hb, hab, hx_comb⟩ :
        ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * (4 / 5) + b * (9 / 10) = x :=
      ⟨(9 / 10 - x) / (1 / 10), (x - 4 / 5) / (1 / 10),
        by linarith, by linarith, by ring, by ring⟩
    have hmem_a : (4 / 5 : ℝ) ∈ Set.Icc (4 / 5) (9 / 10) := ⟨le_rfl, hsub⟩
    have hmem_b : (9 / 10 : ℝ) ∈ Set.Icc (4 / 5) (9 / 10) := ⟨hsub, le_rfl⟩
    have hsec := hconv.2 hmem_a hmem_b ha hb hab
    simp only [smul_eq_mul] at hsec
    rw [hx_comb] at hsec
    have hmax1 : R (4 / 5) ≤ max (R (4 / 5)) (R (9 / 10)) := le_max_left _ _
    have hmax2 : R (9 / 10) ≤ max (R (4 / 5)) (R (9 / 10)) := le_max_right _ _
    nlinarith
  have hR_neg : R x < 0 := by
    have h1 : R (4 / 5) < 0 := by dsimp [R]; norm_num
    have h2 : R (9 / 10) < 0 := by dsimp [R]; norm_num
    exact lt_of_le_of_lt hR_le (max_lt h1 h2)
  have hbound : f3 x ≤ R x / (1000 * x * (x ^ 4 + 1)) := by
    unfold f3
    rw [le_div_iff₀ hd]
    have hmul : ((x ^ 3 - 1) / (x ^ 4 + 1) - (3 / 2) * Real.log x) * (1000 * x * (x ^ 4 + 1)) =
        1000 * x * (x ^ 3 - 1) + 1500 * x * (x ^ 4 + 1) * (-Real.log x) := by
      have hd0 : x ^ 4 + 1 ≠ 0 := by positivity
      field_simp [hd0]
      ring
    rw [hmul]
    have h1 : 1500 * x * (x ^ 4 + 1) * (-Real.log x) ≤
        1500 * x * (x ^ 4 + 1) * (17 / (20 * x) - 209 / 250) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have h2 : 1000 * x * (x ^ 3 - 1) + 1500 * x * (x ^ 4 + 1) * (17 / (20 * x) - 209 / 250) =
        R x := by
      dsimp only [R]
      field_simp [hx0.ne']
      ring
    linarith
  exact lt_of_le_of_lt hbound (div_neg_of_neg_of_pos hR_neg hd)

private lemma f3_one : f3 1 = 0 := by
  simp [f3]

private lemma f3_neg_of_Ico_nine_tenths {x : ℝ} (hx : 9 / 10 ≤ x) (hx1 : x < 1) : f3 x < 0 := by
  have hmono : StrictMonoOn f3 (Set.Icc (9 / 10) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · unfold f3
      refine ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) ?_
      · intro t _
        positivity
      · refine ContinuousOn.mul continuousOn_const (Real.continuousOn_log.mono ?_)
        intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        exact ht0.ne'
    · rw [interior_Icc]
      intro t ht
      exact deriv_f3_pos_on_Ico_nine_tenths ht.1.le ht.2
  have hlt := hmono ⟨hx, hx1.le⟩ ⟨by norm_num, le_rfl⟩ hx1
  rwa [f3_one] at hlt

private lemma f3_neg_of_one_lt {x : ℝ} (hx1 : 1 < x) : f3 x < 0 := by
  have hanti : StrictAntiOn f3 (Set.Ici 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 1) ?_ ?_
    · unfold f3
      refine ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) ?_
      · intro t _
        positivity
      · refine ContinuousOn.mul continuousOn_const (Real.continuousOn_log.mono ?_)
        intro t ht
        have ht0 : 0 < t := by linarith [show (1 : ℝ) ≤ t from ht]
        exact ht0.ne'
    · rw [interior_Ici]
      intro t ht
      exact deriv_f3_neg_on_Ioi_one ht
  have hlt := hanti le_rfl hx1.le hx1
  rwa [f3_one] at hlt

private lemma f3_nonpos_of_four_fifths_le {x : ℝ} (hx : 4 / 5 ≤ x) : f3 x ≤ 0 := by
  by_cases h1 : x ≤ 9 / 10
  · exact (f3_neg_on_Icc_four_fifths_nine_tenths hx h1).le
  push Not at h1
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · exact (f3_neg_of_Ico_nine_tenths h1.le hlt).le
  · exact f3_one.le
  · exact (f3_neg_of_one_lt hgt).le

private lemma f3_eq_zero_iff_of_four_fifths_le {x : ℝ} (hx : 4 / 5 ≤ x) : f3 x = 0 ↔ x = 1 := by
  constructor
  · intro heq
    by_cases h1 : x ≤ 9 / 10
    · exact absurd heq (f3_neg_on_Icc_four_fifths_nine_tenths hx h1).ne
    push Not at h1
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · exact absurd heq (f3_neg_of_Ico_nine_tenths h1.le hlt).ne
    · rfl
    · exact absurd heq (f3_neg_of_one_lt hgt).ne
  · rintro rfl
    exact f3_one

private lemma damascusSum_three_three_eq_f3_sum {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxyz : x * y * z = 1) :
    damascusTerm 3 x + damascusTerm 3 y + damascusTerm 3 z = f3 x + f3 y + f3 z := by
  have hlog : Real.log x + Real.log y + Real.log z = 0 := by
    rw [← Real.log_mul hx.ne' hy.ne', ← Real.log_mul (mul_pos hx hy).ne' hz.ne', hxyz,
      Real.log_one]
  simp only [f3, damascusTerm_def]
  linarith

/-! ### Part B: Global bounds and GA-concavity of `h3` when some coordinate is `< 4/5` -/

/-- The cubic Damascus summand `h(x) = damascusTerm 3 x = (x^3 - 1)/(x^4 + 1)`. -/
private noncomputable def h3 (x : ℝ) : ℝ :=
  damascusTerm 3 x

private lemma h3_lt_of_lt_four_fifths {x : ℝ} (hx0 : 0 < x) (hx : x < 4 / 5) :
    h3 x < -305 / 881 := by
  have hlt := strictMonoOn_damascusTerm_Ioc (by decide : 1 ≤ 3)
    ⟨hx0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hx
  have hval : damascusTerm 3 (4 / 5) = -305 / 881 := by
    rw [damascusTerm_def]
    norm_num
  simpa only [h3, hval] using hlt

private lemma h3_le_two_fifths {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 2 / 5) :
    h3 x ≤ -585 / 641 := by
  have hle := (strictMonoOn_damascusTerm_Ioc (by decide : 1 ≤ 3)).monotoneOn
    ⟨hx0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hx
  have hval : damascusTerm 3 (2 / 5) = -585 / 641 := by
    rw [damascusTerm_def]
    norm_num
  simpa only [h3, hval] using hle

private lemma h3_le_nine_tenths {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 9 / 10) :
    h3 x ≤ -2710 / 16561 := by
  have hle := (strictMonoOn_damascusTerm_Ioc (by decide : 1 ≤ 3)).monotoneOn
    ⟨hx0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hx
  have hval : damascusTerm 3 (9 / 10) = -2710 / 16561 := by
    rw [damascusTerm_def]
    norm_num
  simpa only [h3, hval] using hle

private lemma h3_lt_global_max (x : ℝ) : h3 x < 1051 / 2500 := by
  have hden : 0 < x ^ (3 + 1) + 1 := by
    have : x ^ (3 + 1) = (x ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (x ^ 2)]
  rw [h3, damascusTerm_def, div_lt_div_iff₀ hden (by norm_num)]
  have hpow : x ^ (3 + 1) = x ^ 4 := rfl
  rw [hpow]
  have hid : 1051 * x ^ 4 - 2500 * x ^ 3 + 3551 =
      1051 * (x - 1875 / 1051) ^ 2 *
        ((x + 625 / 1051) ^ 2 + 2 * (625 / 1051) ^ 2) +
      (3551 - 1051 * (1875 / 1051) ^ 4 / 3) := by ring
  have hsq : 0 ≤ 1051 * (x - 1875 / 1051) ^ 2 *
      ((x + 625 / 1051) ^ 2 + 2 * (625 / 1051) ^ 2) := by positivity
  have hc : 0 < 3551 - 1051 * (1875 / 1051) ^ 4 / 3 := by norm_num
  linarith

private lemma hasDerivAt_h3 (y : ℝ) :
    HasDerivAt h3 (-y ^ 2 * (y ^ 4 - 4 * y - 3) / (y ^ 4 + 1) ^ 2) y := by
  have hd : y ^ 4 + 1 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 3 - 1) (3 * y ^ 2) y := by
    simpa using ((hasDerivAt_pow 3 y).sub_const 1)
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 4 + 1) (4 * y ^ 3) y := by
    simpa using ((hasDerivAt_pow 4 y).add_const 1)
  have hfn : h3 = fun t : ℝ ↦ (t ^ 3 - 1) / (t ^ 4 + 1) := by
    ext t
    exact damascusTerm_def 3 t
  rw [hfn]
  refine (hnum.div hden hd).congr_deriv ?_
  field_simp [hd]
  ring

private lemma deriv_h3_eq (y : ℝ) :
    deriv h3 y = -y ^ 2 * (y ^ 4 - 4 * y - 3) / (y ^ 4 + 1) ^ 2 :=
  (hasDerivAt_h3 y).deriv

private lemma hasDerivAt_deriv_h3 (y : ℝ) :
    HasDerivAt (deriv h3)
      (2 * y * (y ^ 8 - 10 * y ^ 5 - 12 * y ^ 4 + 6 * y + 3) / (y ^ 4 + 1) ^ 3) y := by
  have hd1 : y ^ 4 + 1 ≠ 0 := by positivity
  have hd2 : (y ^ 4 + 1) ^ 2 ≠ 0 := by positivity
  have hfn : deriv h3 = fun t : ℝ ↦ (-t ^ 6 + 4 * t ^ 3 + 3 * t ^ 2) / (t ^ 4 + 1) ^ 2 := by
    ext t
    rw [deriv_h3_eq t]
    ring
  rw [hfn]
  have hu : HasDerivAt (fun t : ℝ ↦ -t ^ 6 + 4 * t ^ 3 + 3 * t ^ 2)
      (-6 * y ^ 5 + 12 * y ^ 2 + 6 * y) y := by
    have hp6 := (hasDerivAt_pow 6 y).neg
    have hp3 := (hasDerivAt_pow 3 y).const_mul (4 : ℝ)
    have hp2 := (hasDerivAt_pow 2 y).const_mul (3 : ℝ)
    refine ((hp6.add hp3).add hp2).congr_deriv ?_
    ring
  have hv : HasDerivAt (fun t : ℝ ↦ (t ^ 4 + 1) ^ 2) (8 * y ^ 3 * (y ^ 4 + 1)) y := by
    have hbase : HasDerivAt (fun t : ℝ ↦ t ^ 4 + 1) (4 * y ^ 3) y := by
      simpa using ((hasDerivAt_pow 4 y).add_const 1)
    refine ((hasDerivAt_pow 2 (y ^ 4 + 1)).comp y hbase).congr_deriv ?_
    ring
  refine (hu.div hv hd2).congr_deriv ?_
  field_simp [hd1]
  ring

private lemma deriv_add_mul_deriv_deriv_h3 (y : ℝ) :
    deriv h3 y + y * deriv (deriv h3) y =
      y ^ 2 * (y ^ 8 - 16 * y ^ 5 - 22 * y ^ 4 + 16 * y + 9) / (y ^ 4 + 1) ^ 3 := by
  rw [deriv_h3_eq y, (hasDerivAt_deriv_h3 y).deriv]
  have hd : y ^ 4 + 1 ≠ 0 := by positivity
  field_simp [hd]
  ring

private lemma delta_poly_nonpos_of_Icc {a b y : ℝ} (ha : 0 ≤ a) (hay : a ≤ y) (hyb : y ≤ b)
    (hgap : b ^ 8 + 16 * b + 9 ≤ 16 * a ^ 5 + 22 * a ^ 4) :
    y ^ 8 - 16 * y ^ 5 - 22 * y ^ 4 + 16 * y + 9 ≤ 0 := by
  have hy0 : 0 ≤ y := ha.trans hay
  have hb8 : y ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ hy0 hyb 8
  have ha5 : a ^ 5 ≤ y ^ 5 := pow_le_pow_left₀ ha hay 5
  have ha4 : a ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ ha hay 4
  linarith

private lemma delta_poly_nonpos_on_Ioo {y : ℝ} (hy1 : 9 / 10 < y) (hy2 : y < 14 / 5) :
    y ^ 8 - 16 * y ^ 5 - 22 * y ^ 4 + 16 * y + 9 ≤ 0 := by
  by_cases h1 : y ≤ 451 / 500
  · exact delta_poly_nonpos_of_Icc (by norm_num) hy1.le h1 (by norm_num)
  push Not at h1
  by_cases h2 : y ≤ 91 / 100
  · exact delta_poly_nonpos_of_Icc (by norm_num) h1.le h2 (by norm_num)
  push Not at h2
  by_cases h3 : y ≤ 93 / 100
  · exact delta_poly_nonpos_of_Icc (by norm_num) h2.le h3 (by norm_num)
  push Not at h3
  by_cases h4 : y ≤ 1
  · exact delta_poly_nonpos_of_Icc (by norm_num) h3.le h4 (by norm_num)
  push Not at h4
  by_cases h5 : y ≤ 13 / 10
  · exact delta_poly_nonpos_of_Icc (by norm_num) h4.le h5 (by norm_num)
  push Not at h5
  by_cases h6 : y ≤ 8 / 5
  · exact delta_poly_nonpos_of_Icc (by norm_num) h5.le h6 (by norm_num)
  push Not at h6
  by_cases h7 : y ≤ 2
  · exact delta_poly_nonpos_of_Icc (by norm_num) h6.le h7 (by norm_num)
  push Not at h7
  by_cases h8 : y ≤ 23 / 10
  · exact delta_poly_nonpos_of_Icc (by norm_num) h7.le h8 (by norm_num)
  push Not at h8
  by_cases h9 : y ≤ 49 / 20
  · exact delta_poly_nonpos_of_Icc (by norm_num) h8.le h9 (by norm_num)
  push Not at h9
  by_cases h10 : y ≤ 13 / 5
  · exact delta_poly_nonpos_of_Icc (by norm_num) h9.le h10 (by norm_num)
  push Not at h10
  by_cases h11 : y ≤ 27 / 10
  · exact delta_poly_nonpos_of_Icc (by norm_num) h10.le h11 (by norm_num)
  push Not at h11
  by_cases h12 : y ≤ 11 / 4
  · exact delta_poly_nonpos_of_Icc (by norm_num) h11.le h12 (by norm_num)
  push Not at h12
  by_cases h13 : y ≤ 139 / 50
  · exact delta_poly_nonpos_of_Icc (by norm_num) h12.le h13 (by norm_num)
  push Not at h13
  exact delta_poly_nonpos_of_Icc (by norm_num) h13.le hy2.le (by norm_num)

private lemma isGAConcaveOn_h3 : IsGAConcaveOn (Set.Ioo (9 / 10 : ℝ) (14 / 5)) h3 := by
  have hs_geom : IsGeomConvexSet (Set.Ioo (9 / 10 : ℝ) (14 / 5)) :=
    isGeomConvexSet_of_ordConnected (fun y hy ↦ lt_trans (by norm_num) hy.1)
      Set.ordConnected_Ioo
  refine isGAConcaveOn_of_deriv_add_mul_deriv_deriv_nonpos hs_geom
    (fun y _ ↦ (hasDerivAt_h3 y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hasDerivAt_h3 y).differentiableAt.differentiableWithinAt)
    (fun y _ ↦ (hasDerivAt_deriv_h3 y).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ioo]
  intro y hy
  rcases hy with ⟨hy1, hy2⟩
  rw [deriv_add_mul_deriv_deriv_h3 y]
  have hy0 : 0 < y := by linarith
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) (delta_poly_nonpos_on_Ioo hy1 hy2))
    (by positivity)

private lemma h3_add_le_two_mul_h3_inv_sqrt {x y z : ℝ} (hx0 : 0 < x)
    (hy : y ∈ Set.Ioo (9 / 10 : ℝ) (14 / 5)) (hz : z ∈ Set.Ioo (9 / 10 : ℝ) (14 / 5))
    (hxyz : x * y * z = 1) :
    h3 y + h3 z ≤ 2 * h3 (Real.sqrt x)⁻¹ := by
  have hy0 : 0 < y := by rw [Set.mem_Ioo] at hy; linarith [hy.1]
  have hj := gaConcaveOn_weighted_prod_le isGAConcaveOn_h3 (Finset.univ : Finset (Fin 2))
    (fun _ ↦ (1 / 2 : ℝ)) ![y, z] (fun _ _ ↦ by norm_num) (by simp)
    (fun i _ ↦ by fin_cases i <;> assumption)
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hj
  have hprod_eq : y ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ) = (Real.sqrt x)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hy0.le, ← Real.sqrt_inv]
    congr 1
    have hmul : x * (y * z) = x * x⁻¹ := by
      rw [← mul_assoc, hxyz, mul_inv_cancel₀ hx0.ne']
    exact mul_left_cancel₀ hx0.ne' hmul
  rw [hprod_eq] at hj
  linarith

private lemma h3_add_two_mul_h3_inv_sqrt_neg {x : ℝ} (hx1 : 2 / 5 < x) (hx2 : x < 4 / 5) :
    h3 x + 2 * h3 (Real.sqrt x)⁻¹ < 0 := by
  have hx0 : 0 < x := by linarith
  set t : ℝ := Real.sqrt x
  have ht0 : 0 < t := Real.sqrt_pos.2 hx0
  have htsq : t ^ 2 = x := Real.sq_sqrt hx0.le
  have ht_lo : 3 / 5 < t := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have ht_hi : t < 9 / 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    exact Real.sqrt_lt_sqrt hx0.le (by linarith)
  have ht_ne1 : t ≠ 1 := by linarith
  have hden : 0 < (t ^ 4 + 1) * (t ^ 8 + 1) := by positivity
  have heq : h3 x + 2 * h3 t⁻¹ =
      -((t - 1) ^ 2 * (t ^ 2 + t + 1) *
        (2 * t ^ 8 + 2 * t ^ 7 + t ^ 6 + t ^ 5 + t ^ 4 - t ^ 2 - t + 1)) /
        ((t ^ 4 + 1) * (t ^ 8 + 1)) := by
    have hx_t : x = t ^ 2 := htsq.symm
    rw [hx_t, h3, h3, damascusTerm_def, damascusTerm_def]
    simp only [inv_pow]
    have hd1 : t ^ 4 + 1 ≠ 0 := by positivity
    have hd2 : t ^ 8 + 1 ≠ 0 := by positivity
    have hd3 : (t ^ 2) ^ 4 + 1 ≠ 0 := by positivity
    have hd4 : (t ^ 4)⁻¹ + 1 ≠ 0 := by positivity
    field_simp [ht0.ne', hd1, hd2, hd3, hd4]
    ring
  rw [heq]
  refine div_neg_of_neg_of_pos (neg_lt_zero.2 ?_) hden
  have hsq1 : 0 < (t - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 ht_ne1)
  have hquad : 0 < t ^ 2 + t + 1 := by positivity
  have hell : 0 < 2 * t ^ 8 + 2 * t ^ 7 + t ^ 6 + t ^ 5 + t ^ 4 - t ^ 2 - t + 1 := by
    have hid : 2 * t ^ 8 + 2 * t ^ 7 + t ^ 6 + t ^ 5 + t ^ 4 - t ^ 2 - t + 1 =
        2 * (t ^ 4 + (1 / 2) * t ^ 3 - (1 / 4) * t ^ 2) ^ 2 +
          (1 / 2) * (t ^ 2 - 1) ^ 2 + (1 / 2) * (t - 1) ^ 2 +
          t ^ 2 * ((3 / 2) * t ^ 4 + (3 / 2) * t ^ 3 + (3 / 8) * t ^ 2 - 1 / 2) := by ring
    have ht4 : (3 / 5 : ℝ) ^ 4 < t ^ 4 := pow_lt_pow_left₀ ht_lo (by norm_num) (by decide)
    have ht3 : (3 / 5 : ℝ) ^ 3 < t ^ 3 := pow_lt_pow_left₀ ht_lo (by norm_num) (by decide)
    have ht2 : (3 / 5 : ℝ) ^ 2 < t ^ 2 := pow_lt_pow_left₀ ht_lo (by norm_num) (by decide)
    have htail : 0 < (3 / 2) * t ^ 4 + (3 / 2) * t ^ 3 + (3 / 8) * t ^ 2 - 1 / 2 := by linarith
    have hs1 : 0 ≤ 2 * (t ^ 4 + (1 / 2) * t ^ 3 - (1 / 4) * t ^ 2) ^ 2 := by positivity
    have hs2 : 0 ≤ (1 / 2) * (t ^ 2 - 1) ^ 2 := by positivity
    have hs3 : 0 ≤ (1 / 2) * (t - 1) ^ 2 := by positivity
    have hs4 : 0 < t ^ 2 * ((3 / 2) * t ^ 4 + (3 / 2) * t ^ 3 + (3 / 8) * t ^ 2 - 1 / 2) :=
      mul_pos (sq_pos_of_pos ht0) htail
    linarith
  exact mul_pos (mul_pos hsq1 hquad) hell

private lemma h3_sum_lt_zero_of_ordered {x y z : ℝ} (hx0 : 0 < x) (hx : x < 4 / 5)
    (hy : 4 / 5 ≤ y) (hyz : y ≤ z) (hxyz : x * y * z = 1) :
    h3 x + h3 y + h3 z < 0 := by
  by_cases hx25 : x ≤ 2 / 5
  · have h1 := h3_le_two_fifths hx0 hx25
    have h2 := h3_lt_global_max y
    have h3' := h3_lt_global_max z
    linarith
  push Not at hx25
  by_cases hy910 : y ≤ 9 / 10
  · have h1 := h3_lt_of_lt_four_fifths hx0 hx
    have h2 := h3_le_nine_tenths (by linarith) hy910
    have h3' := h3_lt_global_max z
    linarith
  push Not at hy910
  have hz_gt : 9 / 10 < z := lt_of_lt_of_le hy910 hyz
  have hz_lt : z < 14 / 5 := by
    have hprod_gt : (2 / 5 : ℝ) * (9 / 10) * z < x * y * z := by
      have hxy_gt : (2 / 5 : ℝ) * (9 / 10) < x * y :=
        mul_lt_mul'' hx25 hy910 (by norm_num) (by norm_num)
      exact mul_lt_mul_of_pos_right hxy_gt (by linarith)
    linarith
  have hy_lt : y < 14 / 5 := lt_of_le_of_lt hyz hz_lt
  have hga := h3_add_le_two_mul_h3_inv_sqrt hx0 ⟨hy910, hy_lt⟩ ⟨hz_gt, hz_lt⟩ hxyz
  have h1d := h3_add_two_mul_h3_inv_sqrt_neg hx25 hx
  linarith

private lemma h3_sum_lt_zero_of_not_all_ge {x y z : ℝ}
    (hx0 : 0 < x) (hy0 : 0 < y) (hz0 : 0 < z) (hxyz : x * y * z = 1)
    (hnot : ¬(4 / 5 ≤ x ∧ 4 / 5 ≤ y ∧ 4 / 5 ≤ z)) :
    h3 x + h3 y + h3 z < 0 := by
  have two_lt : ∀ a b c : ℝ, 0 < a → a < 4 / 5 → 0 < b → b < 4 / 5 → h3 a + h3 b + h3 c < 0 := by
    intro a b c ha0 ha hb0 hb
    have h1 := h3_lt_of_lt_four_fifths ha0 ha
    have h2 := h3_lt_of_lt_four_fifths hb0 hb
    have h3' := h3_lt_global_max c
    linarith
  have one_lt : ∀ a b c : ℝ, 0 < a → a < 4 / 5 → 4 / 5 ≤ b → 4 / 5 ≤ c →
      a * b * c = 1 → h3 a + h3 b + h3 c < 0 := by
    intro a b c ha0 ha hb hc habc
    rcases le_total b c with hbc | hcb
    · exact h3_sum_lt_zero_of_ordered ha0 ha hb hbc habc
    · have hacb : a * c * b = 1 := by linarith [show a * c * b = a * b * c by ring]
      linarith [h3_sum_lt_zero_of_ordered ha0 ha hc hcb hacb,
        show h3 a + h3 b + h3 c = h3 a + h3 c + h3 b by ring]
  by_cases hx : x < 4 / 5
  · by_cases hy : y < 4 / 5
    · exact two_lt x y z hx0 hx hy0 hy
    push Not at hy
    by_cases hz : z < 4 / 5
    · linarith [two_lt x z y hx0 hx hz0 hz, show h3 x + h3 y + h3 z = h3 x + h3 z + h3 y by ring]
    push Not at hz
    exact one_lt x y z hx0 hx hy hz hxyz
  push Not at hx
  by_cases hy : y < 4 / 5
  · by_cases hz : z < 4 / 5
    · linarith [two_lt y z x hy0 hy hz0 hz, show h3 x + h3 y + h3 z = h3 y + h3 z + h3 x by ring]
    push Not at hz
    have hyxz : y * x * z = 1 := by linarith [show y * x * z = x * y * z by ring]
    linarith [one_lt y x z hy0 hy hx hz hyxz, show h3 x + h3 y + h3 z = h3 y + h3 x + h3 z by ring]
  push Not at hy
  have hz : z < 4 / 5 := by
    by_contra hz_ge
    push Not at hz_ge
    exact hnot ⟨hx, hy, hz_ge⟩
  have hzxy : z * x * y = 1 := by linarith [show z * x * y = x * y * z by ring]
  linarith [one_lt z x y hz0 hz hx hy hzxy, show h3 x + h3 y + h3 z = h3 z + h3 x + h3 y by ring]

/-! ### Main Theorem (`\label{finally}`): `S_3^3 ≤ 0` on `H_3` with equality only at `(1, 1, 1)` -/

/-- Theorem (`\label{finally}`, Section 3): for every `(x_1, x_2, x_3) ∈ H_3`,
`S_3^3(x_1, x_2, x_3) ≤ 0`. -/
theorem damascusSum_three_three_le_zero {x : Fin 3 → ℝ} (hx : x ∈ constraintHypersurface 3) :
    damascusSum 3 3 x ≤ 0 := by
  have hx_eq : x = vec3 (x 0) (x 1) (x 2) := by
    ext i
    fin_cases i <;> rfl
  rw [hx_eq, vec3_mem_constraintHypersurface_iff] at hx
  obtain ⟨hx0, hx1, hx2, hprod⟩ := hx
  rw [hx_eq, damascusSum_vec3]
  by_cases hall : 4 / 5 ≤ x 0 ∧ 4 / 5 ≤ x 1 ∧ 4 / 5 ≤ x 2
  · rw [damascusSum_three_three_eq_f3_sum hx0 hx1 hx2 hprod]
    linarith [f3_nonpos_of_four_fifths_le hall.1,
      f3_nonpos_of_four_fifths_le hall.2.1,
      f3_nonpos_of_four_fifths_le hall.2.2]
  · exact (h3_sum_lt_zero_of_not_all_ge hx0 hx1 hx2 hprod hall).le

/-- Equality characterization in Theorem (`\label{finally}`, Section 3): if `x ∈ H_3` satisfies
`S_3^3(x) = 0`, then `x = (1, 1, 1)`. -/
theorem eq_ones_of_damascusSum_three_three_eq_zero {x : Fin 3 → ℝ}
    (hx : x ∈ constraintHypersurface 3) (heq : damascusSum 3 3 x = 0) :
    x = fun _ ↦ 1 := by
  have hx_eq : x = vec3 (x 0) (x 1) (x 2) := by
    ext i
    fin_cases i <;> rfl
  rw [hx_eq, vec3_mem_constraintHypersurface_iff] at hx
  obtain ⟨hx0, hx1, hx2, hprod⟩ := hx
  rw [hx_eq, damascusSum_vec3] at heq
  by_cases hall : 4 / 5 ≤ x 0 ∧ 4 / 5 ≤ x 1 ∧ 4 / 5 ≤ x 2
  · rw [damascusSum_three_three_eq_f3_sum hx0 hx1 hx2 hprod] at heq
    have hf0 := f3_nonpos_of_four_fifths_le hall.1
    have hf1 := f3_nonpos_of_four_fifths_le hall.2.1
    have hf2 := f3_nonpos_of_four_fifths_le hall.2.2
    have h0 : x 0 = 1 := (f3_eq_zero_iff_of_four_fifths_le hall.1).mp (by linarith)
    have h1 : x 1 = 1 := (f3_eq_zero_iff_of_four_fifths_le hall.2.1).mp (by linarith)
    have h2 : x 2 = 1 := (f3_eq_zero_iff_of_four_fifths_le hall.2.2).mp (by linarith)
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  · exact absurd heq (h3_sum_lt_zero_of_not_all_ge hx0 hx1 hx2 hprod hall).ne

end Papers.arxiv_2601_00916
