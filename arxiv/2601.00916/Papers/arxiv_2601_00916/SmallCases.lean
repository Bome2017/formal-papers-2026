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

public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2601_00916.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Dimension Cases and Local Maximality for Variants of the Damascus Inequality

This module formalizes the low-dimensional nonpositivity and equality results for the generalized
Damascus sum `S_n^m` on the multiplicative constraint hypersurface `H_m`, together with the strict
local maximality of `(1, 1, 1)` on `H_3` for every `n ≥ 1`.

## Main declarations

- `Papers.«arxiv-2601.00916».damascusSum_one_le_zero`,
  `Papers.«arxiv-2601.00916».eq_ones_of_damascusSum_one_eq_zero`:
  the `m = 1` case for every `n`.
- `Papers.«arxiv-2601.00916».damascusSum_two_le_zero`,
  `Papers.«arxiv-2601.00916».eq_ones_of_damascusSum_two_eq_zero`:
  the `m = 2` case for every `n ≥ 1` via the single-variable reduction `ψ(x)`.
- `Papers.«arxiv-2601.00916».damascusSum_three_one_le_zero`,
  `Papers.«arxiv-2601.00916».eq_ones_of_damascusSum_three_one_eq_zero`:
  the `(m, n) = (3, 1)` generalized Damascus inequality (Kalinin–Pankratova).
- `Papers.«arxiv-2601.00916».damascusSum_three_two_le_zero`,
  `Papers.«arxiv-2601.00916».eq_ones_of_damascusSum_three_two_eq_zero`:
  the `(m, n) = (3, 2)` Damascus inequality (Kalinin–Pankratova).
- `Papers.«arxiv-2601.00916».exists_nhds_strict_max_damascusSum_three_ones`,
  `Papers.«arxiv-2601.00916».isLocalMaxOn_damascusSum_three_ones`:
  strict local maximality of `(1, 1, 1)` on `H_3` for every `n ≥ 1`.

## Source correspondence

- `main.tex` (`arXiv:2601.00916v4`):
  - Section 1 & Section 3 (background on `(m, n) = (3, 1)` and `(3, 2)`):
    `damascusSum_three_one_le_zero`, `eq_ones_of_damascusSum_three_one_eq_zero`,
    `damascusSum_three_two_le_zero`, `eq_ones_of_damascusSum_three_two_eq_zero`.
  - Section 2 (opening remark `m = 1` and Theorem 2.1 `\label{subsec2.1}`, `m = 2`):
    `damascusSum_one_le_zero`, `eq_ones_of_damascusSum_one_eq_zero`,
    `damascusSum_two_le_zero`, `eq_ones_of_damascusSum_two_eq_zero`.
  - Section 3 (`\label{subsec2.2}`, second derivative test at `(1, 1, 1)`):
    `exists_nhds_strict_max_damascusSum_three_ones`,
    `isLocalMaxOn_damascusSum_three_ones`.
-/

public section

namespace Papers.arxiv_2601_00916

open scoped BigOperators Topology

/-! ### Case `m = 1` -/

/-- For `m = 1` and any `n : ℕ`, `S_n^1(x) ≤ 0` on `H_1`. -/
theorem damascusSum_one_le_zero (n : ℕ) {x : Fin 1 → ℝ} (hx : x ∈ constraintHypersurface 1) :
    damascusSum 1 n x ≤ 0 := by
  have hx0 : x 0 = 1 := by
    simpa [Fin.prod_univ_one] using (mem_constraintHypersurface_iff.mp hx).2
  rw [damascusSum_def, Fin.sum_univ_one, hx0, damascusTerm_one]

/-- For `m = 1` and `1 ≤ n`, `S_n^1(x) = 0` on `H_1` implies `x = (1)`. -/
theorem eq_ones_of_damascusSum_one_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : Fin 1 → ℝ}
    (hx : x ∈ constraintHypersurface 1) (heq : damascusSum 1 n x = 0) :
    x = fun _ ↦ 1 := by
  have hpos : 0 ≤ x 0 := ((mem_constraintHypersurface_iff.mp hx).1 0).le
  rw [damascusSum_def, Fin.sum_univ_one] at heq
  have hx0 : x 0 = 1 := (damascusTerm_eq_zero_iff hn hpos).mp heq
  ext j
  fin_cases j
  exact hx0

/-! ### Case `m = 2`, all `n ≥ 1` -/

private noncomputable def psiTwo (n : ℕ) (a : ℝ) : ℝ :=
  a⁻¹ + a ^ n - a⁻¹ ^ (n + 1) + a + a⁻¹ ^ n - a ^ (n + 1) - 2

private lemma damascusTerm_add_inv_eq_psiTwo {n : ℕ} {a : ℝ} (ha : 0 < a) :
    damascusTerm n a + damascusTerm n a⁻¹ =
      psiTwo n a / ((a ^ (n + 1) + 1) * (a⁻¹ ^ (n + 1) + 1)) := by
  have hd1 : a ^ (n + 1) + 1 ≠ 0 := (damascusTerm_denom_pos ha.le).ne'
  have hd2 : a⁻¹ ^ (n + 1) + 1 ≠ 0 := (damascusTerm_denom_pos (inv_nonneg.2 ha.le)).ne'
  have hpow_inv : a ^ n * a⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ha.ne', one_pow]
  have h1 : a ^ n * a⁻¹ ^ (n + 1) = a⁻¹ := by
    calc
      a ^ n * a⁻¹ ^ (n + 1) = (a ^ n * a⁻¹ ^ n) * a⁻¹ := by ring
      _ = a⁻¹ := by rw [hpow_inv, one_mul]
  have h2 : a⁻¹ ^ n * a ^ (n + 1) = a := by
    calc
      a⁻¹ ^ n * a ^ (n + 1) = (a ^ n * a⁻¹ ^ n) * a := by ring
      _ = a := by rw [hpow_inv, one_mul]
  rw [damascusTerm_def, damascusTerm_def, div_add_div _ _ hd1 hd2, psiTwo]
  congr 1
  linear_combination h1 + h2

private lemma psiTwo_eq_neg_prod {n : ℕ} {a : ℝ} (ha : 0 < a) :
    psiTwo n a = -((a - 1) * (a ^ n - 1) * (a ^ (n + 1) + 1)) / a ^ (n + 1) := by
  have hpow : a ^ (n + 1) ≠ 0 := (pow_pos ha _).ne'
  have hpow_inv : a ^ n * a⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ha.ne', one_pow]
  have h1 : a ^ (n + 1) * a⁻¹ = a ^ n := by
    calc
      a ^ (n + 1) * a⁻¹ = a ^ n * (a * a⁻¹) := by ring
      _ = a ^ n := by rw [mul_inv_cancel₀ ha.ne', mul_one]
  have h2 : a ^ (n + 1) * a⁻¹ ^ (n + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ha.ne', one_pow]
  have h3 : a ^ (n + 1) * a⁻¹ ^ n = a := by
    calc
      a ^ (n + 1) * a⁻¹ ^ n = (a ^ n * a⁻¹ ^ n) * a := by ring
      _ = a := by rw [hpow_inv, one_mul]
  rw [psiTwo, eq_div_iff hpow]
  have hexp : (a⁻¹ + a ^ n - a⁻¹ ^ (n + 1) + a + a⁻¹ ^ n - a ^ (n + 1) - 2) * a ^ (n + 1) =
      a ^ (n + 1) * a⁻¹ + a ^ n * a ^ (n + 1) - a ^ (n + 1) * a⁻¹ ^ (n + 1) +
        a * a ^ (n + 1) + a ^ (n + 1) * a⁻¹ ^ n - a ^ (n + 1) * a ^ (n + 1) -
        2 * a ^ (n + 1) := by ring
  rw [hexp, h1, h2, h3, pow_succ a]
  ring

private lemma psiTwo_nonpos {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    psiTwo n a ≤ 0 := by
  rw [psiTwo_eq_neg_prod ha]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (pow_nonneg ha.le _)
  have hden : 0 < a ^ (n + 1) + 1 := damascusTerm_denom_pos ha.le
  rcases lt_trichotomy a 1 with hlt | rfl | hgt
  · have h1 : a - 1 < 0 := by linarith
    have h2 : a ^ n - 1 < 0 := by
      have hpow : a ^ n < 1 := pow_lt_one₀ ha.le hlt (by omega)
      linarith
    have hprod : 0 < (a - 1) * (a ^ n - 1) := mul_pos_of_neg_of_neg h1 h2
    nlinarith
  · simp
  · have h1 : 0 < a - 1 := by linarith
    have h2 : 0 < a ^ n - 1 := by
      have hpow : 1 < a ^ n := one_lt_pow₀ hgt (by omega)
      linarith
    have hprod : 0 < (a - 1) * (a ^ n - 1) := mul_pos h1 h2
    nlinarith

private lemma psiTwo_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    psiTwo n a = 0 ↔ a = 1 := by
  constructor
  · intro h
    rw [psiTwo_eq_neg_prod ha, div_eq_zero_iff] at h
    rcases h with hnum | hden
    · have hden' : a ^ (n + 1) + 1 ≠ 0 := (damascusTerm_denom_pos ha.le).ne'
      have hprod : (a - 1) * (a ^ n - 1) = 0 := by
        have : (a - 1) * (a ^ n - 1) * (a ^ (n + 1) + 1) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hden'
      rcases mul_eq_zero.mp hprod with h1 | h2
      · linarith
      · have hpow : a ^ n = 1 := by linarith
        rcases lt_trichotomy a 1 with hlt | rfl | hgt
        · exact absurd hpow (pow_lt_one₀ ha.le hlt (by omega)).ne
        · rfl
        · exact absurd hpow (one_lt_pow₀ hgt (by omega)).ne'
    · exact absurd hden (pow_pos ha _).ne'
  · rintro rfl
    rw [psiTwo_eq_neg_prod zero_lt_one]
    simp

/-- For `m = 2` and every `1 ≤ n`, `S_n^2(x) ≤ 0` on `H_2`. -/
theorem damascusSum_two_le_zero {n : ℕ} (hn : 1 ≤ n) {x : Fin 2 → ℝ}
    (hx : x ∈ constraintHypersurface 2) :
    damascusSum 2 n x ≤ 0 := by
  have hxvec : x = vec2 (x 0) (x 1) := by
    ext j
    fin_cases j <;> rfl
  rw [hxvec] at hx ⊢
  obtain ⟨ha, _, hab⟩ := vec2_mem_constraintHypersurface_iff.mp hx
  have hb_eq : x 1 = (x 0)⁻¹ := eq_inv_of_mul_eq_one_right hab
  rw [damascusSum_vec2, hb_eq, damascusTerm_add_inv_eq_psiTwo ha]
  refine div_nonpos_of_nonpos_of_nonneg (psiTwo_nonpos hn ha) ?_
  exact mul_nonneg (damascusTerm_denom_pos ha.le).le
    (damascusTerm_denom_pos (inv_nonneg.2 ha.le)).le

/-- For `m = 2` and every `1 ≤ n`, `S_n^2(x) = 0` on `H_2` implies `x = (1, 1)`. -/
theorem eq_ones_of_damascusSum_two_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : Fin 2 → ℝ}
    (hx : x ∈ constraintHypersurface 2) (heq : damascusSum 2 n x = 0) :
    x = fun _ ↦ 1 := by
  have hxvec : x = vec2 (x 0) (x 1) := by
    ext j
    fin_cases j <;> rfl
  rw [hxvec] at hx heq
  obtain ⟨ha, _, hab⟩ := vec2_mem_constraintHypersurface_iff.mp hx
  have hb_eq : x 1 = (x 0)⁻¹ := eq_inv_of_mul_eq_one_right hab
  rw [damascusSum_vec2, hb_eq, damascusTerm_add_inv_eq_psiTwo ha, div_eq_zero_iff] at heq
  have hden : (x 0 ^ (n + 1) + 1) * ((x 0)⁻¹ ^ (n + 1) + 1) ≠ 0 :=
    mul_ne_zero (damascusTerm_denom_pos ha.le).ne'
      (damascusTerm_denom_pos (inv_nonneg.2 ha.le)).ne'
  have hpsi : psiTwo n (x 0) = 0 := heq.resolve_right hden
  have ha1 : x 0 = 1 := (psiTwo_eq_zero_iff hn ha).mp hpsi
  have hb1 : x 1 = 1 := by rw [hb_eq, ha1, inv_one]
  ext j
  fin_cases j <;> simp [ha1, hb1]

/-! ### Case `(m, n) = (3, 1)` (Kalinin–Pankratova) -/

private noncomputable def auxThreeOne (x : ℝ) : ℝ :=
  damascusTerm 1 x - (1 / 2) * Real.log x

private lemma auxThreeOne_one : auxThreeOne 1 = 0 := by
  simp [auxThreeOne]

private lemma damascusTerm_one_eq (x : ℝ) :
    damascusTerm 1 x = (x - 1) / (x ^ 2 + 1) := by
  rw [damascusTerm_def]
  ring

private lemma damascusTerm_one_le_quarter (x : ℝ) :
    damascusTerm 1 x ≤ 1 / 4 := by
  rw [damascusTerm_one_eq]
  have hd : 0 < x ^ 2 + 1 := by positivity
  rw [div_le_div_iff₀ hd (by norm_num)]
  nlinarith [sq_nonneg (x - 2)]

private lemma hasDerivAt_auxThreeOne {x : ℝ} (hx : 0 < x) :
    HasDerivAt auxThreeOne
      (-((x - 1) * (x + 1) * (x ^ 2 + 2 * x - 1)) / (2 * x * (x ^ 2 + 1) ^ 2)) x := by
  have hd1 : x ^ 2 + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - 1) / (t ^ 2 + 1))
      ((1 * (x ^ 2 + 1) - (x - 1) * (2 * x)) / (x ^ 2 + 1) ^ 2) x := by
    have hnum : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add_const (1 : ℝ))
    exact hnum.div hden hd1
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t) ((1 / 2 : ℝ) * x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_mul (1 / 2 : ℝ)
  have hsub : HasDerivAt auxThreeOne
      ((1 * (x ^ 2 + 1) - (x - 1) * (2 * x)) / (x ^ 2 + 1) ^ 2 - (1 / 2 : ℝ) * x⁻¹) x := by
    have hdiff := h1.sub h2
    convert hdiff using 1
    ext t
    simp [auxThreeOne, damascusTerm_one_eq]
  convert hsub using 1
  field_simp [hd1, hx.ne']
  ring

private lemma continuousOn_auxThreeOne : ContinuousOn auxThreeOne (Set.Ioi 0) := by
  intro x hx
  exact (hasDerivAt_auxThreeOne hx).continuousAt.continuousWithinAt

private lemma log_three_lt : Real.log 3 < 11 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp : (2715 / 1000 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num : (2715 / 1000 : ℝ) < 2.7182818283) Real.exp_one_gt_d9
  have hpow1 : (3 : ℝ) ^ 10 < (2715 / 1000 : ℝ) ^ 11 := by norm_num
  have hpow2 : (2715 / 1000 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
    pow_lt_pow_left₀ hexp (by norm_num) (by norm_num)
  have hpow3 : (Real.exp 1) ^ 11 = (Real.exp (11 / 10 : ℝ)) ^ 10 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
  have hlt : (3 : ℝ) ^ 10 < (Real.exp (11 / 10 : ℝ)) ^ 10 := by
    calc
      (3 : ℝ) ^ 10 < (2715 / 1000 : ℝ) ^ 11 := hpow1
      _ < (Real.exp 1) ^ 11 := hpow2
      _ = (Real.exp (11 / 10 : ℝ)) ^ 10 := hpow3
  exact lt_of_pow_lt_pow_left₀ 10 (Real.exp_pos _).le hlt

private lemma log_hundred_div_fortyone_lt : Real.log (100 / 41) < 9 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp : (27 / 10 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num : (27 / 10 : ℝ) < 2.7182818283) Real.exp_one_gt_d9
  have hpow1 : (100 / 41 : ℝ) ^ 10 < (27 / 10 : ℝ) ^ 9 := by norm_num
  have hpow2 : (27 / 10 : ℝ) ^ 9 < (Real.exp 1) ^ 9 :=
    pow_lt_pow_left₀ hexp (by norm_num) (by norm_num)
  have hpow3 : (Real.exp 1) ^ 9 = (Real.exp (9 / 10)) ^ 10 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have hlt : (100 / 41 : ℝ) ^ 10 < (Real.exp (9 / 10)) ^ 10 := by
    calc
      (100 / 41 : ℝ) ^ 10 < (27 / 10 : ℝ) ^ 9 := hpow1
      _ < (Real.exp 1) ^ 9 := hpow2
      _ = (Real.exp (9 / 10)) ^ 10 := hpow3
  exact lt_of_pow_lt_pow_left₀ 10 (Real.exp_pos _).le hlt

private lemma auxThreeOne_neg_on_Icc1 {x : ℝ} (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 41 / 100) :
    auxThreeOne x < 0 := by
  have hanti : StrictAntiOn auxThreeOne (Set.Icc (1 / 3) (41 / 100)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 3 : ℝ) (41 / 100))
      (continuousOn_auxThreeOne.mono fun t ht ↦ ?_) ?_
    · have ht1 : (1 / 3 : ℝ) ≤ t := ht.1
      change 0 < t
      linarith
    · intro t ht
      rw [interior_Icc] at ht
      have ht1 : (1 / 3 : ℝ) < t := ht.1
      have ht2 : t < 41 / 100 := ht.2
      have ht0 : 0 < t := by linarith
      rw [(hasDerivAt_auxThreeOne ht0).deriv]
      refine div_neg_of_neg_of_pos ?_ (by positivity)
      have hq : t ^ 2 + 2 * t - 1 < 0 := by nlinarith
      have hm1 : t - 1 < 0 := by linarith
      have hp1 : 0 < t + 1 := by linarith
      nlinarith [mul_neg_of_neg_of_pos hm1 hp1]
  have hle : auxThreeOne x ≤ auxThreeOne (1 / 3) :=
    hanti.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨hx1, hx2⟩ hx1
  have hval : auxThreeOne (1 / 3) = -3 / 5 + (1 / 2) * Real.log 3 := by
    have hlog : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
      rw [one_div, Real.log_inv]
    rw [auxThreeOne, damascusTerm_one_eq, hlog]
    norm_num
  linarith [log_three_lt]

private lemma auxThreeOne_neg_on_Icc2 {x : ℝ} (hx1 : 41 / 100 ≤ x) (hx2 : x ≤ 42 / 100) :
    auxThreeOne x < 0 := by
  have hx0 : 0 < x := by linarith
  have hterm : damascusTerm 1 x ≤ damascusTerm 1 (42 / 100) := by
    rcases eq_or_lt_of_le hx2 with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_damascusTerm_Ioc le_rfl ⟨hx0, by linarith⟩
        ⟨by norm_num, by norm_num⟩ hlt).le
  have hterm_val : damascusTerm 1 (42 / 100) = -5800 / 11764 := by
    rw [damascusTerm_one_eq]
    norm_num
  have hlog_ge : Real.log (41 / 100) ≤ Real.log x :=
    Real.log_le_log (by norm_num) hx1
  have hlog_inv : Real.log (41 / 100 : ℝ) = -Real.log (100 / 41) := by
    have hinv : (41 / 100 : ℝ) = (100 / 41 : ℝ)⁻¹ := by norm_num
    rw [hinv, Real.log_inv]
  rw [auxThreeOne]
  linarith [log_hundred_div_fortyone_lt]

private lemma auxThreeOne_nonpos_of_third_le {x : ℝ} (hx : 1 / 3 ≤ x) :
    auxThreeOne x ≤ 0 := by
  rcases le_or_gt x (41 / 100) with h1 | h1
  · exact (auxThreeOne_neg_on_Icc1 hx h1).le
  rcases le_or_gt x (42 / 100) with h2 | h2
  · exact (auxThreeOne_neg_on_Icc2 h1.le h2).le
  rcases le_or_gt x 1 with h3 | h3
  · have hmono : StrictMonoOn auxThreeOne (Set.Icc (42 / 100) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc (42 / 100 : ℝ) 1)
        (continuousOn_auxThreeOne.mono fun t ht ↦ ?_) ?_
      · have ht1 : (42 / 100 : ℝ) ≤ t := ht.1
        change 0 < t
        linarith
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : (42 / 100 : ℝ) < t := ht.1
        have ht2 : t < 1 := ht.2
        have ht0 : 0 < t := by linarith
        rw [(hasDerivAt_auxThreeOne ht0).deriv]
        refine div_pos ?_ (by positivity)
        have hq : 0 < t ^ 2 + 2 * t - 1 := by nlinarith
        have hm1 : t - 1 < 0 := by linarith
        have hp1 : 0 < t + 1 := by linarith
        nlinarith [mul_neg_of_neg_of_pos hm1 hp1]
    rcases eq_or_lt_of_le h3 with rfl | hlt
    · simp [auxThreeOne_one]
    · exact (auxThreeOne_one ▸ hmono ⟨h2.le, h3⟩ ⟨by norm_num, le_rfl⟩ hlt).le
  · have hanti : StrictAntiOn auxThreeOne (Set.Ici 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici (1 : ℝ))
        (continuousOn_auxThreeOne.mono fun t ht ↦ ?_) ?_
      · have ht1 : (1 : ℝ) ≤ t := ht
        change 0 < t
        linarith
      · intro t ht
        rw [interior_Ici] at ht
        have ht1 : (1 : ℝ) < t := ht
        have ht0 : 0 < t := by linarith
        rw [(hasDerivAt_auxThreeOne ht0).deriv]
        refine div_neg_of_neg_of_pos ?_ (by positivity)
        have hq : 0 < t ^ 2 + 2 * t - 1 := by nlinarith
        have hm1 : 0 < t - 1 := by linarith
        have hp1 : 0 < t + 1 := by linarith
        nlinarith [mul_pos hm1 hp1]
    exact (auxThreeOne_one ▸ hanti le_rfl h3.le h3).le

private lemma auxThreeOne_eq_zero_iff_of_third_le {x : ℝ} (hx : 1 / 3 ≤ x) :
    auxThreeOne x = 0 ↔ x = 1 := by
  constructor
  · intro heq
    rcases le_or_gt x (41 / 100) with h1 | h1
    · exact absurd heq (auxThreeOne_neg_on_Icc1 hx h1).ne
    rcases le_or_gt x (42 / 100) with h2 | h2
    · exact absurd heq (auxThreeOne_neg_on_Icc2 h1.le h2).ne
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · have hmono : StrictMonoOn auxThreeOne (Set.Icc (42 / 100) 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc (42 / 100 : ℝ) 1)
          (continuousOn_auxThreeOne.mono fun t ht ↦ ?_) ?_
        · have ht1 : (42 / 100 : ℝ) ≤ t := ht.1
          change 0 < t
          linarith
        · intro t ht
          rw [interior_Icc] at ht
          have ht1 : (42 / 100 : ℝ) < t := ht.1
          have ht2 : t < 1 := ht.2
          have ht0 : 0 < t := by linarith
          rw [(hasDerivAt_auxThreeOne ht0).deriv]
          refine div_pos ?_ (by positivity)
          have hq : 0 < t ^ 2 + 2 * t - 1 := by nlinarith
          have hm1 : t - 1 < 0 := by linarith
          have hp1 : 0 < t + 1 := by linarith
          nlinarith [mul_neg_of_neg_of_pos hm1 hp1]
      exact absurd heq (auxThreeOne_one ▸ hmono ⟨h2.le, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt).ne
    · rfl
    · have hanti : StrictAntiOn auxThreeOne (Set.Ici 1) := by
        refine strictAntiOn_of_deriv_neg (convex_Ici (1 : ℝ))
          (continuousOn_auxThreeOne.mono fun t ht ↦ ?_) ?_
        · have ht1 : (1 : ℝ) ≤ t := ht
          change 0 < t
          linarith
        · intro t ht
          rw [interior_Ici] at ht
          have ht1 : (1 : ℝ) < t := ht
          have ht0 : 0 < t := by linarith
          rw [(hasDerivAt_auxThreeOne ht0).deriv]
          refine div_neg_of_neg_of_pos ?_ (by positivity)
          have hq : 0 < t ^ 2 + 2 * t - 1 := by nlinarith
          have hm1 : 0 < t - 1 := by linarith
          have hp1 : 0 < t + 1 := by linarith
          nlinarith [mul_pos hm1 hp1]
      exact absurd heq (auxThreeOne_one ▸ hanti le_rfl hgt.le hgt).ne
  · rintro rfl
    exact auxThreeOne_one

private lemma damascusSum_vec3_one_lt_zero_of_lt_third {a b c : ℝ}
    (ha : 0 < a) (hlt : a < 1 / 3) :
    damascusSum 3 1 (vec3 a b c) < 0 := by
  have h1 : damascusTerm 1 a < damascusTerm 1 (1 / 3) :=
    strictMonoOn_damascusTerm_Ioc le_rfl ⟨ha, by linarith⟩ ⟨by norm_num, by norm_num⟩ hlt
  have h1_val : damascusTerm 1 (1 / 3) = -3 / 5 := by
    rw [damascusTerm_one_eq]
    norm_num
  rw [damascusSum_vec3]
  linarith [damascusTerm_one_le_quarter b, damascusTerm_one_le_quarter c]

private lemma damascusSum_vec3_one_eq_aux {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) :
    damascusSum 3 1 (vec3 a b c) = auxThreeOne a + auxThreeOne b + auxThreeOne c := by
  have hlog : Real.log a + Real.log b + Real.log c = 0 := by
    rw [← Real.log_mul ha.ne' hb.ne', ← Real.log_mul (mul_pos ha hb).ne' hc.ne', habc,
      Real.log_one]
  rw [damascusSum_vec3, auxThreeOne, auxThreeOne, auxThreeOne]
  linarith

/-- The `(m, n) = (3, 1)` generalized Damascus inequality (Kalinin–Pankratova):
`S_1^3(x) ≤ 0` on `H_3`. -/
theorem damascusSum_three_one_le_zero {x : Fin 3 → ℝ} (hx : x ∈ constraintHypersurface 3) :
    damascusSum 3 1 x ≤ 0 := by
  have hxvec : x = vec3 (x 0) (x 1) (x 2) := by
    ext j
    fin_cases j <;> rfl
  rw [hxvec] at hx ⊢
  obtain ⟨ha, hb, hc, habc⟩ := vec3_mem_constraintHypersurface_iff.mp hx
  by_cases ha3 : x 0 < 1 / 3
  · exact (damascusSum_vec3_one_lt_zero_of_lt_third ha ha3).le
  by_cases hb3 : x 1 < 1 / 3
  · have hperm : damascusSum 3 1 (vec3 (x 0) (x 1) (x 2)) =
        damascusSum 3 1 (vec3 (x 1) (x 0) (x 2)) := by
      simp only [damascusSum_vec3]
      ring
    rw [hperm]
    exact (damascusSum_vec3_one_lt_zero_of_lt_third hb hb3).le
  by_cases hc3 : x 2 < 1 / 3
  · have hperm : damascusSum 3 1 (vec3 (x 0) (x 1) (x 2)) =
        damascusSum 3 1 (vec3 (x 2) (x 0) (x 1)) := by
      simp only [damascusSum_vec3]
      ring
    rw [hperm]
    exact (damascusSum_vec3_one_lt_zero_of_lt_third hc hc3).le
  push Not at ha3 hb3 hc3
  rw [damascusSum_vec3_one_eq_aux ha hb hc habc]
  linarith [auxThreeOne_nonpos_of_third_le ha3, auxThreeOne_nonpos_of_third_le hb3,
    auxThreeOne_nonpos_of_third_le hc3]

/-- Equality characterization for `(m, n) = (3, 1)`: `S_1^3(x) = 0` on `H_3` implies
`x = (1, 1, 1)`. -/
theorem eq_ones_of_damascusSum_three_one_eq_zero {x : Fin 3 → ℝ}
    (hx : x ∈ constraintHypersurface 3) (heq : damascusSum 3 1 x = 0) :
    x = fun _ ↦ 1 := by
  have hxvec : x = vec3 (x 0) (x 1) (x 2) := by
    ext j
    fin_cases j <;> rfl
  rw [hxvec] at hx heq
  obtain ⟨ha, hb, hc, habc⟩ := vec3_mem_constraintHypersurface_iff.mp hx
  have ha3 : 1 / 3 ≤ x 0 := by
    by_contra hlt
    push Not at hlt
    exact absurd heq (damascusSum_vec3_one_lt_zero_of_lt_third ha hlt).ne
  have hb3 : 1 / 3 ≤ x 1 := by
    by_contra hlt
    push Not at hlt
    have hperm : damascusSum 3 1 (vec3 (x 0) (x 1) (x 2)) =
        damascusSum 3 1 (vec3 (x 1) (x 0) (x 2)) := by
      simp only [damascusSum_vec3]
      ring
    rw [hperm] at heq
    exact absurd heq (damascusSum_vec3_one_lt_zero_of_lt_third hb hlt).ne
  have hc3 : 1 / 3 ≤ x 2 := by
    by_contra hlt
    push Not at hlt
    have hperm : damascusSum 3 1 (vec3 (x 0) (x 1) (x 2)) =
        damascusSum 3 1 (vec3 (x 2) (x 0) (x 1)) := by
      simp only [damascusSum_vec3]
      ring
    rw [hperm] at heq
    exact absurd heq (damascusSum_vec3_one_lt_zero_of_lt_third hc hlt).ne
  rw [damascusSum_vec3_one_eq_aux ha hb hc habc] at heq
  have hfa := auxThreeOne_nonpos_of_third_le ha3
  have hfb := auxThreeOne_nonpos_of_third_le hb3
  have hfc := auxThreeOne_nonpos_of_third_le hc3
  have ha1 : x 0 = 1 := (auxThreeOne_eq_zero_iff_of_third_le ha3).mp (by linarith)
  have hb1 : x 1 = 1 := (auxThreeOne_eq_zero_iff_of_third_le hb3).mp (by linarith)
  have hc1 : x 2 = 1 := (auxThreeOne_eq_zero_iff_of_third_le hc3).mp (by linarith)
  ext j
  fin_cases j <;> simp [ha1, hb1, hc1]

/-! ### Case `(m, n) = (3, 2)` (Kalinin–Pankratova) -/

private def cyclicThreeTwoNum (a b c : ℝ) : ℝ :=
  b * (a ^ 2 - b ^ 2) * (b ^ 3 + c ^ 3) * (c ^ 3 + a ^ 3) +
    c * (b ^ 2 - c ^ 2) * (c ^ 3 + a ^ 3) * (a ^ 3 + b ^ 3) +
    a * (c ^ 2 - a ^ 2) * (a ^ 3 + b ^ 3) * (b ^ 3 + c ^ 3)

private lemma cyclicThreeTwoNum_cycle (a b c : ℝ) :
    cyclicThreeTwoNum a b c = cyclicThreeTwoNum b c a := by
  simp only [cyclicThreeTwoNum]
  ring

private lemma neg_cyclicThreeTwoNum_shift (x u v : ℝ) :
    -cyclicThreeTwoNum x (x + u) (x + v) =
      x ^ 7 * (4 * ((u - v) ^ 2 + u ^ 2 + v ^ 2)) +
      x ^ 6 * (16 * u * (u - v) ^ 2 + 16 * u ^ 2 * v + 8 * u * v ^ 2 + 16 * v ^ 3) +
      x ^ 5 * (18 * u ^ 2 * (u - v) ^ 2 + 8 * u ^ 3 * v + 12 * u ^ 2 * v ^ 2 +
        52 * u * v ^ 3 + 18 * v ^ 4) +
      x ^ 4 * (10 * u ^ 3 * (u - v) ^ 2 + 7 * u ^ 2 * v * (u - v) ^ 2 +
        57 * u ^ 2 * v ^ 3 + 53 * u * v ^ 4 + 10 * v ^ 5) +
      x ^ 3 * (u ^ 3 * v * ((u - 2 * v) ^ 2 + 5 * v ^ 2) + u ^ 4 * v ^ 2 +
        64 * u ^ 2 * v ^ 4 + 27 * u * v ^ 5 + 2 * u ^ 6 + 2 * v ^ 6) +
      x ^ 2 * (u ^ 6 * v + 3 * u ^ 3 * v ^ 2 * (u - v) ^ 2 + 3 * u ^ 5 * v ^ 2 +
        12 * u ^ 3 * v ^ 4 + 33 * u ^ 2 * v ^ 5 + 5 * u * v ^ 6) +
      x * (2 * u ^ 4 * v ^ 2 * (u - v) ^ 2 + 6 * u ^ 3 * v ^ 3 * (u - v) ^ 2 +
        5 * u ^ 4 * v ^ 4 + 5 * u ^ 3 * v ^ 5 + 6 * u ^ 2 * v ^ 6) +
      u ^ 3 * v ^ 3 * ((u - v) ^ 2 * (u + v) + u * v ^ 2 + v ^ 3) := by
  simp only [cyclicThreeTwoNum]
  ring

private lemma neg_cyclicThreeTwoNum_shift_nonneg {x u v : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ -cyclicThreeTwoNum x (x + u) (x + v) := by
  rw [neg_cyclicThreeTwoNum_shift]
  have h7 : 0 ≤ x ^ 7 * (4 * ((u - v) ^ 2 + u ^ 2 + v ^ 2)) := by positivity
  have h6 : 0 ≤ x ^ 6 * (16 * u * (u - v) ^ 2 + 16 * u ^ 2 * v + 8 * u * v ^ 2 + 16 * v ^ 3) := by
    positivity
  have h5 : 0 ≤ x ^ 5 * (18 * u ^ 2 * (u - v) ^ 2 + 8 * u ^ 3 * v + 12 * u ^ 2 * v ^ 2 +
      52 * u * v ^ 3 + 18 * v ^ 4) := by positivity
  have h4 : 0 ≤ x ^ 4 * (10 * u ^ 3 * (u - v) ^ 2 + 7 * u ^ 2 * v * (u - v) ^ 2 +
      57 * u ^ 2 * v ^ 3 + 53 * u * v ^ 4 + 10 * v ^ 5) := by positivity
  have h3 : 0 ≤ x ^ 3 * (u ^ 3 * v * ((u - 2 * v) ^ 2 + 5 * v ^ 2) + u ^ 4 * v ^ 2 +
      64 * u ^ 2 * v ^ 4 + 27 * u * v ^ 5 + 2 * u ^ 6 + 2 * v ^ 6) := by positivity
  have h2 : 0 ≤ x ^ 2 * (u ^ 6 * v + 3 * u ^ 3 * v ^ 2 * (u - v) ^ 2 + 3 * u ^ 5 * v ^ 2 +
      12 * u ^ 3 * v ^ 4 + 33 * u ^ 2 * v ^ 5 + 5 * u * v ^ 6) := by positivity
  have h1 : 0 ≤ x * (2 * u ^ 4 * v ^ 2 * (u - v) ^ 2 + 6 * u ^ 3 * v ^ 3 * (u - v) ^ 2 +
      5 * u ^ 4 * v ^ 4 + 5 * u ^ 3 * v ^ 5 + 6 * u ^ 2 * v ^ 6) := by positivity
  have h0 : 0 ≤ u ^ 3 * v ^ 3 * ((u - v) ^ 2 * (u + v) + u * v ^ 2 + v ^ 3) := by positivity
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg h7 h6) h5) h4) h3) h2) h1) h0

private lemma cyclicThreeTwoNum_nonpos_of_le {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c) :
    cyclicThreeTwoNum a b c ≤ 0 := by
  set u := b - a
  set v := c - a
  have hu : 0 ≤ u := sub_nonneg.2 hab
  have hv : 0 ≤ v := sub_nonneg.2 hac
  have hb : b = a + u := by simp [u]
  have hc : c = a + v := by simp [v]
  rw [hb, hc]
  linarith [neg_cyclicThreeTwoNum_shift_nonneg ha.le hu hv]

private lemma cyclicThreeTwoNum_eq_zero_of_le {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c) (heq : cyclicThreeTwoNum a b c = 0) :
    a = b ∧ a = c := by
  set u := b - a
  set v := c - a
  have hu : 0 ≤ u := sub_nonneg.2 hab
  have hv : 0 ≤ v := sub_nonneg.2 hac
  have hb : b = a + u := by simp [u]
  have hc : c = a + v := by simp [v]
  rw [hb, hc] at heq
  have hneg : -cyclicThreeTwoNum a (a + u) (a + v) = 0 := by linarith
  rw [neg_cyclicThreeTwoNum_shift] at hneg
  have h7 : 0 ≤ a ^ 7 * (4 * ((u - v) ^ 2 + u ^ 2 + v ^ 2)) := by positivity
  have h6 : 0 ≤ a ^ 6 * (16 * u * (u - v) ^ 2 + 16 * u ^ 2 * v + 8 * u * v ^ 2 + 16 * v ^ 3) := by
    positivity
  have h5 : 0 ≤ a ^ 5 * (18 * u ^ 2 * (u - v) ^ 2 + 8 * u ^ 3 * v + 12 * u ^ 2 * v ^ 2 +
      52 * u * v ^ 3 + 18 * v ^ 4) := by positivity
  have h4 : 0 ≤ a ^ 4 * (10 * u ^ 3 * (u - v) ^ 2 + 7 * u ^ 2 * v * (u - v) ^ 2 +
      57 * u ^ 2 * v ^ 3 + 53 * u * v ^ 4 + 10 * v ^ 5) := by positivity
  have h3 : 0 ≤ a ^ 3 * (u ^ 3 * v * ((u - 2 * v) ^ 2 + 5 * v ^ 2) + u ^ 4 * v ^ 2 +
      64 * u ^ 2 * v ^ 4 + 27 * u * v ^ 5 + 2 * u ^ 6 + 2 * v ^ 6) := by positivity
  have h2 : 0 ≤ a ^ 2 * (u ^ 6 * v + 3 * u ^ 3 * v ^ 2 * (u - v) ^ 2 + 3 * u ^ 5 * v ^ 2 +
      12 * u ^ 3 * v ^ 4 + 33 * u ^ 2 * v ^ 5 + 5 * u * v ^ 6) := by positivity
  have h1 : 0 ≤ a * (2 * u ^ 4 * v ^ 2 * (u - v) ^ 2 + 6 * u ^ 3 * v ^ 3 * (u - v) ^ 2 +
      5 * u ^ 4 * v ^ 4 + 5 * u ^ 3 * v ^ 5 + 6 * u ^ 2 * v ^ 6) := by positivity
  have h0 : 0 ≤ u ^ 3 * v ^ 3 * ((u - v) ^ 2 * (u + v) + u * v ^ 2 + v ^ 3) := by positivity
  have hrest :=
    add_nonneg h6 (add_nonneg h5 (add_nonneg h4 (add_nonneg h3 (add_nonneg h2 (add_nonneg h1 h0)))))
  have hneg' :
      a ^ 7 * (4 * ((u - v) ^ 2 + u ^ 2 + v ^ 2)) +
        (a ^ 6 * (16 * u * (u - v) ^ 2 + 16 * u ^ 2 * v + 8 * u * v ^ 2 + 16 * v ^ 3) +
          (a ^ 5 * (18 * u ^ 2 * (u - v) ^ 2 + 8 * u ^ 3 * v + 12 * u ^ 2 * v ^ 2 +
              52 * u * v ^ 3 + 18 * v ^ 4) +
            (a ^ 4 * (10 * u ^ 3 * (u - v) ^ 2 + 7 * u ^ 2 * v * (u - v) ^ 2 +
                57 * u ^ 2 * v ^ 3 + 53 * u * v ^ 4 + 10 * v ^ 5) +
              (a ^ 3 * (u ^ 3 * v * ((u - 2 * v) ^ 2 + 5 * v ^ 2) + u ^ 4 * v ^ 2 +
                  64 * u ^ 2 * v ^ 4 + 27 * u * v ^ 5 + 2 * u ^ 6 + 2 * v ^ 6) +
                (a ^ 2 * (u ^ 6 * v + 3 * u ^ 3 * v ^ 2 * (u - v) ^ 2 + 3 * u ^ 5 * v ^ 2 +
                    12 * u ^ 3 * v ^ 4 + 33 * u ^ 2 * v ^ 5 + 5 * u * v ^ 6) +
                  (a * (2 * u ^ 4 * v ^ 2 * (u - v) ^ 2 + 6 * u ^ 3 * v ^ 3 * (u - v) ^ 2 +
                      5 * u ^ 4 * v ^ 4 + 5 * u ^ 3 * v ^ 5 + 6 * u ^ 2 * v ^ 6) +
                    u ^ 3 * v ^ 3 * ((u - v) ^ 2 * (u + v) + u * v ^ 2 + v ^ 3))))))) = 0 := by
    simpa only [add_assoc] using hneg
  have hlead_le : a ^ 7 * (4 * ((u - v) ^ 2 + u ^ 2 + v ^ 2)) ≤ 0 :=
    hneg' ▸ le_add_of_nonneg_right (a := a ^ 7 * (4 * ((u - v) ^ 2 + u ^ 2 + v ^ 2))) hrest
  have hlead0 : a ^ 7 * (4 * ((u - v) ^ 2 + u ^ 2 + v ^ 2)) = 0 :=
    le_antisymm hlead_le h7
  have ha7 : a ^ 7 ≠ 0 := (pow_pos ha 7).ne'
  have hsq0 : (u - v) ^ 2 + u ^ 2 + v ^ 2 = 0 := by
    have : 4 * ((u - v) ^ 2 + u ^ 2 + v ^ 2) = 0 := (mul_eq_zero.mp hlead0).resolve_left ha7
    linarith
  have hu0 : u = 0 := by nlinarith only [hsq0, sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]
  have hv0 : v = 0 := by nlinarith only [hsq0, sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]
  exact ⟨by linarith [show b - a = 0 from hu0], by linarith [show c - a = 0 from hv0]⟩

private lemma cyclicThreeTwoNum_nonpos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    cyclicThreeTwoNum a b c ≤ 0 := by
  rcases le_total a b with hab | hba
  · rcases le_total a c with hac | hca
    · exact cyclicThreeTwoNum_nonpos_of_le ha hab hac
    · rw [cyclicThreeTwoNum_cycle, cyclicThreeTwoNum_cycle]
      exact cyclicThreeTwoNum_nonpos_of_le hc hca (hca.trans hab)
  · rcases le_total b c with hbc | hcb
    · rw [cyclicThreeTwoNum_cycle]
      exact cyclicThreeTwoNum_nonpos_of_le hb hbc hba
    · rw [cyclicThreeTwoNum_cycle, cyclicThreeTwoNum_cycle]
      exact cyclicThreeTwoNum_nonpos_of_le hc (hcb.trans hba) hcb

private lemma cyclicThreeTwoNum_eq_zero_iff {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    cyclicThreeTwoNum a b c = 0 ↔ a = b ∧ b = c := by
  constructor
  · intro heq
    rcases le_total a b with hab | hba
    · rcases le_total a c with hac | hca
      · obtain ⟨rfl, rfl⟩ := cyclicThreeTwoNum_eq_zero_of_le ha hab hac heq
        exact ⟨rfl, rfl⟩
      · rw [cyclicThreeTwoNum_cycle, cyclicThreeTwoNum_cycle] at heq
        obtain ⟨rfl, rfl⟩ := cyclicThreeTwoNum_eq_zero_of_le hc hca (hca.trans hab) heq
        exact ⟨rfl, rfl⟩
    · rcases le_total b c with hbc | hcb
      · rw [cyclicThreeTwoNum_cycle] at heq
        obtain ⟨rfl, rfl⟩ := cyclicThreeTwoNum_eq_zero_of_le hb hbc hba heq
        exact ⟨rfl, rfl⟩
      · rw [cyclicThreeTwoNum_cycle, cyclicThreeTwoNum_cycle] at heq
        obtain ⟨rfl, rfl⟩ := cyclicThreeTwoNum_eq_zero_of_le hc (hcb.trans hba) hcb heq
        exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    simp [cyclicThreeTwoNum]

private lemma damascusSum_three_two_eq_div {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxyz : x * y * z = 1) :
    damascusSum 3 2 (vec3 x y z) =
      cyclicThreeTwoNum 1 x⁻¹ z /
        ((1 + x⁻¹ ^ 3) * (x⁻¹ ^ 3 + z ^ 3) * (z ^ 3 + 1)) := by
  have hy_eq : y = x⁻¹ * z⁻¹ := by
    calc
      y = x⁻¹ * (x * y * z) * z⁻¹ := by field_simp [hx.ne', hz.ne']
      _ = x⁻¹ * 1 * z⁻¹ := by rw [hxyz]
      _ = x⁻¹ * z⁻¹ := by ring
  have hd1 : x ^ 3 + 1 ≠ 0 := (damascusTerm_denom_pos hx.le).ne'
  have hd2 : y ^ 3 + 1 ≠ 0 := (damascusTerm_denom_pos hy.le).ne'
  have hd3 : z ^ 3 + 1 ≠ 0 := (damascusTerm_denom_pos hz.le).ne'
  have hq1 : 1 + x⁻¹ ^ 3 ≠ 0 := (by positivity : 0 < 1 + x⁻¹ ^ 3).ne'
  have hq2 : x⁻¹ ^ 3 + z ^ 3 ≠ 0 := (by positivity : 0 < x⁻¹ ^ 3 + z ^ 3).ne'
  have hq3 : z ^ 3 + 1 ≠ 0 := (by positivity : 0 < z ^ 3 + 1).ne'
  have hterm1 : (x ^ 2 - 1) / (x ^ 3 + 1) = (1 - x⁻¹ ^ 2) * x⁻¹ / (1 + x⁻¹ ^ 3) := by
    rw [div_eq_div_iff hd1 hq1]
    have hx2 : x ^ 2 * x⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx.ne', one_pow]
    have hx3 : x ^ 3 * x⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx.ne', one_pow]
    have hxa : x ^ 2 * x⁻¹ ^ 3 = x⁻¹ := by
      calc
        x ^ 2 * x⁻¹ ^ 3 = (x ^ 2 * x⁻¹ ^ 2) * x⁻¹ := by ring
        _ = x⁻¹ := by rw [hx2, one_mul]
    have hxb : x⁻¹ * x ^ 3 = x ^ 2 := by
      calc
        x⁻¹ * x ^ 3 = (x * x⁻¹) * x ^ 2 := by ring
        _ = x ^ 2 := by rw [mul_inv_cancel₀ hx.ne', one_mul]
    have hxc : x⁻¹ ^ 3 * x ^ 3 = 1 := by rw [mul_comm, hx3]
    calc
      (x ^ 2 - 1) * (1 + x⁻¹ ^ 3) = x ^ 2 + x ^ 2 * x⁻¹ ^ 3 - 1 - x⁻¹ ^ 3 := by ring
      _ = x ^ 2 + x⁻¹ - 1 - x⁻¹ ^ 3 := by rw [hxa]
      _ = x⁻¹ * x ^ 3 + x⁻¹ - x⁻¹ ^ 3 * x ^ 3 - x⁻¹ ^ 3 := by rw [hxb, hxc]
      _ = (1 - x⁻¹ ^ 2) * x⁻¹ * (x ^ 3 + 1) := by ring
  have hterm2 : (y ^ 2 - 1) / (y ^ 3 + 1) = z * (x⁻¹ ^ 2 - z ^ 2) / (x⁻¹ ^ 3 + z ^ 3) := by
    rw [hy_eq] at hd2 ⊢
    rw [div_eq_div_iff hd2 hq2, mul_pow, mul_pow]
    have hz2 : z ^ 2 * z⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz.ne', one_pow]
    have hz3 : z ^ 3 * z⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz.ne', one_pow]
    have hza : z⁻¹ ^ 2 * z ^ 3 = z := by
      calc
        z⁻¹ ^ 2 * z ^ 3 = z * (z ^ 2 * z⁻¹ ^ 2) := by ring
        _ = z := by rw [hz2, mul_one]
    have hzb : z * z⁻¹ ^ 3 = z⁻¹ ^ 2 := by
      calc
        z * z⁻¹ ^ 3 = (z * z⁻¹) * z⁻¹ ^ 2 := by ring
        _ = z⁻¹ ^ 2 := by rw [mul_inv_cancel₀ hz.ne', one_mul]
    calc
      (x⁻¹ ^ 2 * z⁻¹ ^ 2 - 1) * (x⁻¹ ^ 3 + z ^ 3) =
          x⁻¹ ^ 5 * z⁻¹ ^ 2 + x⁻¹ ^ 2 * (z⁻¹ ^ 2 * z ^ 3) - x⁻¹ ^ 3 - z ^ 3 := by ring
      _ = x⁻¹ ^ 5 * z⁻¹ ^ 2 + x⁻¹ ^ 2 * z - x⁻¹ ^ 3 - z ^ 3 := by rw [hza]
      _ = x⁻¹ ^ 5 * (z * z⁻¹ ^ 3) + x⁻¹ ^ 2 * z - x⁻¹ ^ 3 * (z ^ 3 * z⁻¹ ^ 3) - z ^ 3 := by
          rw [hzb, hz3, mul_one]
      _ = z * (x⁻¹ ^ 2 - z ^ 2) * (x⁻¹ ^ 3 * z⁻¹ ^ 3 + 1) := by ring
  rw [damascusSum_vec3, damascusTerm_def, damascusTerm_def, damascusTerm_def, hterm1, hterm2,
    cyclicThreeTwoNum]
  rw [div_add_div _ _ hq1 hq2, div_add_div _ _ (mul_ne_zero hq1 hq2) hq3]
  congr 1
  ring

/-- The `(m, n) = (3, 2)` Damascus inequality (Kalinin–Pankratova):
`S_2^3(x) ≤ 0` on `H_3`. -/
theorem damascusSum_three_two_le_zero {x : Fin 3 → ℝ} (hx : x ∈ constraintHypersurface 3) :
    damascusSum 3 2 x ≤ 0 := by
  have hxvec : x = vec3 (x 0) (x 1) (x 2) := by
    ext j
    fin_cases j <;> rfl
  rw [hxvec] at hx ⊢
  obtain ⟨ha, hb, hc, habc⟩ := vec3_mem_constraintHypersurface_iff.mp hx
  rw [damascusSum_three_two_eq_div ha hb hc habc]
  refine div_nonpos_of_nonpos_of_nonneg
    (cyclicThreeTwoNum_nonpos zero_lt_one (inv_pos.2 ha) hc) ?_
  positivity

/-- Equality characterization for `(m, n) = (3, 2)`: `S_2^3(x) = 0` on `H_3` implies
`x = (1, 1, 1)`. -/
theorem eq_ones_of_damascusSum_three_two_eq_zero {x : Fin 3 → ℝ}
    (hx : x ∈ constraintHypersurface 3) (heq : damascusSum 3 2 x = 0) :
    x = fun _ ↦ 1 := by
  have hxvec : x = vec3 (x 0) (x 1) (x 2) := by
    ext j
    fin_cases j <;> rfl
  rw [hxvec] at hx heq
  obtain ⟨ha, hb, hc, habc⟩ := vec3_mem_constraintHypersurface_iff.mp hx
  rw [damascusSum_three_two_eq_div ha hb hc habc, div_eq_zero_iff] at heq
  have hden : (1 + (x 0)⁻¹ ^ 3) * ((x 0)⁻¹ ^ 3 + x 2 ^ 3) * (x 2 ^ 3 + 1) ≠ 0 := by
    positivity
  have hnum : cyclicThreeTwoNum 1 (x 0)⁻¹ (x 2) = 0 := heq.resolve_right hden
  obtain ⟨h1, h2⟩ := (cyclicThreeTwoNum_eq_zero_iff zero_lt_one (inv_pos.2 ha) hc).mp hnum
  have hx0 : x 0 = 1 := inv_eq_one.mp h1.symm
  have hx2 : x 2 = 1 := h2.symm.trans h1.symm
  have hx1 : x 1 = 1 := by
    rw [hx0, hx2] at habc
    linarith
  ext j
  fin_cases j <;> simp [hx0, hx1, hx2]

/-! ### Strict local maximality of `(1, 1, 1)` on `H_3` for all `n ≥ 1` -/

private noncomputable def powRemainder (k : ℕ) (t : ℝ) : ℝ :=
  (1 + t) ^ k - (1 + (k : ℝ) * t + (k : ℝ) * ((k : ℝ) - 1) / 2 * t ^ 2)

private lemma powRemainder_zero (t : ℝ) : powRemainder 0 t = 0 := by
  simp [powRemainder]

private lemma powRemainder_succ (k : ℕ) (t : ℝ) :
    powRemainder (k + 1) t =
      (1 + t) * powRemainder k t + ((k : ℝ) * ((k : ℝ) - 1) / 2) * t ^ 3 := by
  simp only [powRemainder, pow_succ', Nat.cast_add, Nat.cast_one]
  ring

private lemma abs_powRemainder_le (k : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |powRemainder k t| ≤ (2 : ℝ) ^ k * (k : ℝ) ^ 2 * |t| ^ 3 := by
  induction k with
  | zero =>
    rw [powRemainder_zero]
    simp
  | succ k ih =>
    rw [powRemainder_succ]
    have h1t : |1 + t| ≤ 2 := by
      have := abs_add_le (1 : ℝ) t
      norm_num at this
      linarith
    have hcoeff : |(k : ℝ) * ((k : ℝ) - 1) / 2| ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk1 : |(k : ℝ) - 1| ≤ (k : ℝ) + 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hmul : |(k : ℝ) * ((k : ℝ) - 1)| ≤ (k : ℝ) * ((k : ℝ) + 1) := by
        rw [abs_mul, abs_of_nonneg hk0]
        exact mul_le_mul_of_nonneg_left hk1 hk0
      push_cast
      nlinarith
    have htri := abs_add_le ((1 + t) * powRemainder k t)
      (((k : ℝ) * ((k : ℝ) - 1) / 2) * t ^ 3)
    rw [abs_mul, abs_mul, abs_pow] at htri
    have hterm1 : |1 + t| * |powRemainder k t| ≤
        2 * ((2 : ℝ) ^ k * (k : ℝ) ^ 2 * |t| ^ 3) :=
      mul_le_mul h1t ih (abs_nonneg _) (by norm_num)
    have hterm2 : |(k : ℝ) * ((k : ℝ) - 1) / 2| * |t| ^ 3 ≤
        ((k + 1 : ℕ) : ℝ) ^ 2 * |t| ^ 3 :=
      mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (abs_nonneg t) 3)
    have hpow_ge : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.lt_two_pow_self (n := k)
    have hsq_le : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ k * (2 * (k : ℝ) + 1) := by
      push_cast at hpow_ge ⊢
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      calc
        ((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1) * ((k : ℝ) + 1) := sq _
        _ ≤ (2 : ℝ) ^ k * (2 * (k : ℝ) + 1) :=
            mul_le_mul hpow_ge (by linarith) (by linarith) (by positivity)
        _ ≤ 2 * (2 : ℝ) ^ k * (2 * (k : ℝ) + 1) := by
            have : 0 ≤ (2 : ℝ) ^ k * (2 * (k : ℝ) + 1) := by positivity
            linarith
    have hsum : 2 * ((2 : ℝ) ^ k * (k : ℝ) ^ 2) + ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        (2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      calc
        2 * ((2 : ℝ) ^ k * (k : ℝ) ^ 2) + ((k + 1 : ℕ) : ℝ) ^ 2
          ≤ 2 * ((2 : ℝ) ^ k * (k : ℝ) ^ 2) + 2 * (2 : ℝ) ^ k * (2 * (k : ℝ) + 1) := by
              gcongr
        _ = (2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
              rw [pow_succ']
              push_cast
              ring
    have ht3 : 0 ≤ |t| ^ 3 := pow_nonneg (abs_nonneg t) 3
    nlinarith only [htri, hterm1, hterm2, hsum, ht3]

private noncomputable def termTaylorConst (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * (n : ℝ) ^ 2 + (n : ℝ) * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) ^ 2 +
    (n : ℝ) ^ 2 * ((n : ℝ) + 1) + 2 * (n : ℝ) * ((n : ℝ) + 1) +
    (n : ℝ) ^ 2 * ((n : ℝ) + 1)

private lemma termTaylorConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < termTaylorConst n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [termTaylorConst]
  positivity

private lemma abs_damascusTerm_sub_quad_le {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |damascusTerm n (1 + t) - ((n : ℝ) / 2 * t - (n : ℝ) / 2 * t ^ 2)| ≤
      termTaylorConst n * |t| ^ 3 := by
  have h1t_pos : 0 < 1 + t := by
    have := (abs_le.mp ht).1
    linarith
  have hden_ge : (1 : ℝ) ≤ (1 + t) ^ (n + 1) + 1 := by
    have := pow_nonneg h1t_pos.le (n + 1)
    linarith
  have hden_pos : 0 < 4 * ((1 + t) ^ (n + 1) + 1) := by linarith
  have hdiff : damascusTerm n (1 + t) - ((n : ℝ) / 2 * t - (n : ℝ) / 2 * t ^ 2) =
      (4 * powRemainder n t - (2 * (n : ℝ) * t - 2 * (n : ℝ) * t ^ 2) * powRemainder (n + 1) t +
        (2 * (n : ℝ) * ((n : ℝ) + 1) - (n : ℝ) ^ 2 * ((n : ℝ) + 1)) * t ^ 3 +
        (n : ℝ) ^ 2 * ((n : ℝ) + 1) * t ^ 4) /
        (4 * ((1 + t) ^ (n + 1) + 1)) := by
    rw [damascusTerm_def]
    have hpow_n : (1 + t) ^ n =
        powRemainder n t + (1 + (n : ℝ) * t + (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 2) := by
      simp [powRemainder]
    have hpow_n1 : (1 + t) ^ (n + 1) =
        powRemainder (n + 1) t +
          (1 + ((n : ℝ) + 1) * t + ((n : ℝ) + 1) * (n : ℝ) / 2 * t ^ 2) := by
      have h0 : (1 + t) ^ (n + 1) =
          powRemainder (n + 1) t +
            (1 + ((n + 1 : ℕ) : ℝ) * t +
              ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2 * t ^ 2) := by
        simp [powRemainder]
      rw [h0]
      push_cast
      ring
    rw [hpow_n, hpow_n1]
    have hdn : (powRemainder (n + 1) t +
        (1 + ((n : ℝ) + 1) * t + ((n : ℝ) + 1) * (n : ℝ) / 2 * t ^ 2) + 1) ≠ 0 := by
      rw [← hpow_n1]
      exact (damascusTerm_denom_pos h1t_pos.le).ne'
    have hq4 : (n : ℝ) / 2 * t - (n : ℝ) / 2 * t ^ 2 =
        (2 * (n : ℝ) * t - 2 * (n : ℝ) * t ^ 2) / 4 := by ring
    rw [hq4, div_sub_div _ _ hdn (by norm_num : (4 : ℝ) ≠ 0)]
    congr 1 <;> ring
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  refine (div_le_iff₀ hden_pos).2 ?_
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1_0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hlin : |2 * (n : ℝ) * t - 2 * (n : ℝ) * t ^ 2| ≤ 4 * (n : ℝ) := by
    have ht1 : |t| ≤ 1 := by linarith
    have ht2 : |t ^ 2| ≤ 1 := by
      rw [abs_pow]
      nlinarith [abs_nonneg t]
    have htri := abs_sub (2 * (n : ℝ) * t) (2 * (n : ℝ) * t ^ 2)
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hn0] at htri
    nlinarith
  have ht4 : |t ^ 4| ≤ |t| ^ 3 := by
    rw [abs_pow]
    have hpow4 : |t| ^ 4 = |t| * |t| ^ 3 := by ring
    nlinarith [abs_nonneg t, pow_nonneg (abs_nonneg t) 3]
  have hR1 := abs_powRemainder_le n ht
  have hR2 := abs_powRemainder_le (n + 1) ht
  push_cast at hR2
  have hcoeff3 : |2 * (n : ℝ) * ((n : ℝ) + 1) - (n : ℝ) ^ 2 * ((n : ℝ) + 1)| ≤
      2 * (n : ℝ) * ((n : ℝ) + 1) + (n : ℝ) ^ 2 * ((n : ℝ) + 1) := by
    have htri := abs_sub (2 * (n : ℝ) * ((n : ℝ) + 1)) ((n : ℝ) ^ 2 * ((n : ℝ) + 1))
    simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg hn0, abs_of_nonneg hn1_0] at htri
    exact htri
  have htri1 := abs_add_le
    (4 * powRemainder n t - (2 * (n : ℝ) * t - 2 * (n : ℝ) * t ^ 2) * powRemainder (n + 1) t +
      (2 * (n : ℝ) * ((n : ℝ) + 1) - (n : ℝ) ^ 2 * ((n : ℝ) + 1)) * t ^ 3)
    ((n : ℝ) ^ 2 * ((n : ℝ) + 1) * t ^ 4)
  have htri2 := abs_add_le
    (4 * powRemainder n t - (2 * (n : ℝ) * t - 2 * (n : ℝ) * t ^ 2) * powRemainder (n + 1) t)
    ((2 * (n : ℝ) * ((n : ℝ) + 1) - (n : ℝ) ^ 2 * ((n : ℝ) + 1)) * t ^ 3)
  have htri3 := abs_sub (4 * powRemainder n t)
    ((2 * (n : ℝ) * t - 2 * (n : ℝ) * t ^ 2) * powRemainder (n + 1) t)
  simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_nonneg hn0, abs_of_nonneg hn1_0] at htri1 htri2 htri3
  have hb1 : 4 * |powRemainder n t| ≤ 4 * ((2 : ℝ) ^ n * (n : ℝ) ^ 2 * |t| ^ 3) :=
    mul_le_mul_of_nonneg_left hR1 (by norm_num)
  have hprod_R2 :
      |2 * (n : ℝ) * t - 2 * (n : ℝ) * t ^ 2| * |powRemainder (n + 1) t| ≤
        4 * ((n : ℝ) * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) ^ 2 * |t| ^ 3) := by
    calc
      |2 * (n : ℝ) * t - 2 * (n : ℝ) * t ^ 2| * |powRemainder (n + 1) t|
        ≤ (4 * (n : ℝ)) * ((2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) ^ 2 * |t| ^ 3) :=
          mul_le_mul hlin hR2 (abs_nonneg _) (by positivity)
      _ = 4 * ((n : ℝ) * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) ^ 2 * |t| ^ 3) := by ring
  have hterm3 : |2 * (n : ℝ) * ((n : ℝ) + 1) - (n : ℝ) ^ 2 * ((n : ℝ) + 1)| * |t| ^ 3 ≤
      4 * ((2 * (n : ℝ) * ((n : ℝ) + 1) + (n : ℝ) ^ 2 * ((n : ℝ) + 1)) * |t| ^ 3) := by
    have hm := mul_le_mul_of_nonneg_right hcoeff3 (pow_nonneg (abs_nonneg t) 3)
    have hnn : 0 ≤ (2 * (n : ℝ) * ((n : ℝ) + 1) + (n : ℝ) ^ 2 * ((n : ℝ) + 1)) * |t| ^ 3 := by
      positivity
    linarith
  have hb4 : (n : ℝ) ^ 2 * ((n : ℝ) + 1) * |t| ^ 4 ≤
      4 * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) * |t| ^ 3) := by
    have ht4' : |t| ^ 4 ≤ |t| ^ 3 := by simpa only [abs_pow] using ht4
    have hm := mul_le_mul_of_nonneg_left ht4' (by positivity : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) + 1))
    have hnn : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) + 1) * |t| ^ 3 := by positivity
    linarith only [hm, hnn]
  have hnum_le :
      |4 * powRemainder n t - (2 * (n : ℝ) * t - 2 * (n : ℝ) * t ^ 2) * powRemainder (n + 1) t +
          (2 * (n : ℝ) * ((n : ℝ) + 1) - (n : ℝ) ^ 2 * ((n : ℝ) + 1)) * t ^ 3 +
          (n : ℝ) ^ 2 * ((n : ℝ) + 1) * t ^ 4| ≤
        4 * (termTaylorConst n * |t| ^ 3) := by
    dsimp only [termTaylorConst]
    linarith only [htri1, htri2, htri3, hb1, hprod_R2, hterm3, hb4]
  have hconst_nn : 0 ≤ termTaylorConst n * |t| ^ 3 :=
    mul_nonneg (termTaylorConst_pos hn).le (pow_nonneg (abs_nonneg t) 3)
  calc
    |4 * powRemainder n t - (2 * (n : ℝ) * t - 2 * (n : ℝ) * t ^ 2) * powRemainder (n + 1) t +
        (2 * (n : ℝ) * ((n : ℝ) + 1) - (n : ℝ) ^ 2 * ((n : ℝ) + 1)) * t ^ 3 +
        (n : ℝ) ^ 2 * ((n : ℝ) + 1) * t ^ 4|
      ≤ 4 * (termTaylorConst n * |t| ^ 3) := hnum_le
    _ = termTaylorConst n * |t| ^ 3 * 4 := by ring
    _ ≤ termTaylorConst n * |t| ^ 3 * (4 * ((1 + t) ^ (n + 1) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hconst_nn

private lemma third_coord_bounds {u v w : ℝ} (hu : |u| ≤ 1 / 12) (hv : |v| ≤ 1 / 12)
    (hprod : (1 + u) * (1 + v) * (1 + w) = 1) :
    |w| ≤ 3 * (|u| + |v|) ∧
      |w - (-u - v + u ^ 2 + u * v + v ^ 2)| ≤ 8 * (|u| + |v|) ^ 3 ∧
      |w ^ 2 - (u + v) ^ 2| ≤ 36 * (|u| + |v|) ^ 3 := by
  have hu_b := abs_le.mp hu
  have hv_b := abs_le.mp hv
  have h1u : 11 / 12 ≤ 1 + u := by linarith
  have h1v : 11 / 12 ≤ 1 + v := by linarith
  have hden : 1 / 2 ≤ (1 + u) * (1 + v) := by nlinarith
  have hden_pos : 0 < (1 + u) * (1 + v) := by linarith
  have hw_eq : w = (-u - v - u * v) / ((1 + u) * (1 + v)) := by
    have : (1 + u) * (1 + v) * w = -u - v - u * v := by linarith
    exact eq_div_of_mul_eq hden_pos.ne' (by linarith)
  have habs_uv : |u| + |v| ≤ 1 / 6 := by linarith
  have hw_abs : |w| ≤ 3 * (|u| + |v|) := by
    rw [hw_eq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have htri := abs_sub (-u - v) (u * v)
    have htri2 := abs_sub (-u) v
    simp only [abs_neg, abs_mul] at htri htri2
    have huv_le : |u| * |v| ≤ (1 / 12 : ℝ) * (|u| + |v|) := by
      nlinarith [abs_nonneg u, abs_nonneg v]
    nlinarith [abs_nonneg u, abs_nonneg v]
  have hdiff1 : w - (-u - v + u ^ 2 + u * v + v ^ 2) =
      (-(u + v) * (u ^ 2 + v ^ 2) - u * v * (u ^ 2 + u * v + v ^ 2)) / ((1 + u) * (1 + v)) := by
    rw [hw_eq, div_sub' hden_pos.ne']
    congr 1
    ring
  have hq_bound : |u ^ 2 + u * v + v ^ 2| ≤ (|u| + |v|) ^ 2 := by
    rw [abs_le]
    have hu_le : -|u| ≤ u ∧ u ≤ |u| := abs_le.mp le_rfl
    have hv_le : -|v| ≤ v ∧ v ≤ |v| := abs_le.mp le_rfl
    have huv_abs : -(|u| * |v|) ≤ u * v ∧ u * v ≤ |u| * |v| := by
      rw [← abs_mul]
      exact abs_le.mp le_rfl
    constructor <;> nlinarith [sq_abs u, sq_abs v, abs_nonneg u, abs_nonneg v]
  have hq2_bound : |u ^ 2 + v ^ 2| ≤ (|u| + |v|) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_abs u, sq_abs v, abs_nonneg u, abs_nonneg v]
  have hcub1 : |w - (-u - v + u ^ 2 + u * v + v ^ 2)| ≤ 8 * (|u| + |v|) ^ 3 := by
    rw [hdiff1, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have htri := abs_sub (-(u + v) * (u ^ 2 + v ^ 2)) (u * v * (u ^ 2 + u * v + v ^ 2))
    simp only [abs_mul, abs_neg] at htri
    have hsum_uv : |u + v| ≤ |u| + |v| := abs_add_le u v
    have huv_le : |u| * |v| ≤ |u| + |v| := by
      nlinarith [abs_nonneg u, abs_nonneg v]
    have hp1 : |u + v| * |u ^ 2 + v ^ 2| ≤ (|u| + |v|) * (|u| + |v|) ^ 2 :=
      mul_le_mul hsum_uv hq2_bound (abs_nonneg _) (by positivity)
    have hp2 : |u| * |v| * |u ^ 2 + u * v + v ^ 2| ≤ (|u| + |v|) * (|u| + |v|) ^ 2 :=
      mul_le_mul huv_le hq_bound (abs_nonneg _) (by positivity)
    have hcub_eq : (|u| + |v|) * (|u| + |v|) ^ 2 = (|u| + |v|) ^ 3 := by ring
    nlinarith [pow_nonneg (add_nonneg (abs_nonneg u) (abs_nonneg v)) 3]
  have hw_plus : |w + (u + v)| ≤ 4 * (|u| + |v|) := by
    have htri := abs_add_le w (u + v)
    have htri2 := abs_add_le u v
    linarith
  have hw_minus : |w - (u + v)| ≤ 4 * (|u| + |v|) := by
    have htri := abs_sub w (u + v)
    have htri2 := abs_add_le u v
    linarith
  have hsq_diff : w ^ 2 - (u + v) ^ 2 = (w + (u + v)) * (w - (u + v)) := by ring
  have hcub2 : |w ^ 2 - (u + v) ^ 2| ≤ 36 * (|u| + |v|) ^ 3 := by
    rw [hsq_diff, abs_mul]
    have hlin2 : |w + (u + v)| ≤ 9 * (|u| + |v|) ^ 2 := by
      have hdecomp : w + (u + v) =
          (w - (-u - v + u ^ 2 + u * v + v ^ 2)) + (u ^ 2 + u * v + v ^ 2) := by ring
      rw [hdecomp]
      have htri := abs_add_le (w - (-u - v + u ^ 2 + u * v + v ^ 2)) (u ^ 2 + u * v + v ^ 2)
      have hcub_le : (|u| + |v|) ^ 3 ≤ (|u| + |v|) ^ 2 := by
        nlinarith [sq_nonneg (|u| + |v|), add_nonneg (abs_nonneg u) (abs_nonneg v)]
      linarith
    have hmul3 : |w + (u + v)| * |w - (u + v)| ≤
        (9 * (|u| + |v|) ^ 2) * (4 * (|u| + |v|)) :=
      mul_le_mul hlin2 hw_minus (abs_nonneg _) (by positivity)
    linarith [show (9 * (|u| + |v|) ^ 2) * (4 * (|u| + |v|)) = 36 * (|u| + |v|) ^ 3 by ring]
  exact ⟨hw_abs, hcub1, hcub2⟩

private noncomputable def nhdsConst (n : ℕ) : ℝ :=
  29 * termTaylorConst n + 22 * (n : ℝ)

private lemma nhdsConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < nhdsConst n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hC_pos := termTaylorConst_pos hn
  rw [nhdsConst]
  positivity

/-- Strict local maximality of `(1, 1, 1)` on `H_3` in explicit coordinate neighborhood form
for every `1 ≤ n`. -/
theorem exists_nhds_strict_max_damascusSum_three_ones {n : ℕ} (hn : 1 ≤ n) :
    ∃ ε > 0, ∀ p ∈ constraintHypersurface 3, p ≠ (fun _ ↦ 1) →
      (∀ j, |p j - 1| < ε) → damascusSum 3 n p < 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hK_pos : 0 < nhdsConst n := nhdsConst_pos hn
  refine ⟨min (1 / 12) ((n : ℝ) / (32 * nhdsConst n)), ?_, ?_⟩
  · exact lt_min (by norm_num) (by positivity)
  intro p hp hne hnear
  have hpvec : p = vec3 (p 0) (p 1) (p 2) := by
    ext j
    fin_cases j <;> rfl
  rw [hpvec] at hp hne ⊢
  obtain ⟨_, _, _, hprod_p⟩ := vec3_mem_constraintHypersurface_iff.mp hp
  set u : ℝ := p 0 - 1
  set v : ℝ := p 1 - 1
  set w : ℝ := p 2 - 1
  have hu_lt : |u| < min (1 / 12) ((n : ℝ) / (32 * nhdsConst n)) := hnear 0
  have hv_lt : |v| < min (1 / 12) ((n : ℝ) / (32 * nhdsConst n)) := hnear 1
  have hu_le : |u| ≤ 1 / 12 := (lt_of_lt_of_le hu_lt (min_le_left _ _)).le
  have hv_le : |v| ≤ 1 / 12 := (lt_of_lt_of_le hv_lt (min_le_left _ _)).le
  have hp0 : p 0 = 1 + u := by simp [u]
  have hp1 : p 1 = 1 + v := by simp [v]
  have hp2 : p 2 = 1 + w := by simp [w]
  rw [hp0, hp1, hp2] at hprod_p
  obtain ⟨hw_abs, hcub1, hcub2⟩ := third_coord_bounds hu_le hv_le hprod_p
  have hu_half : |u| ≤ 1 / 2 := by linarith
  have hv_half : |v| ≤ 1 / 2 := by linarith
  have hw_half : |w| ≤ 1 / 2 := by linarith
  have ht1 := (abs_le.mp (abs_damascusTerm_sub_quad_le hn hu_half)).2
  have ht2 := (abs_le.mp (abs_damascusTerm_sub_quad_le hn hv_half)).2
  have ht3 := (abs_le.mp (abs_damascusTerm_sub_quad_le hn hw_half)).2
  have hu_cub : |u| ^ 3 ≤ (|u| + |v|) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg u) (by linarith [abs_nonneg v]) 3
  have hv_cub : |v| ^ 3 ≤ (|u| + |v|) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg v) (by linarith [abs_nonneg u]) 3
  have hw_cub : |w| ^ 3 ≤ 27 * (|u| + |v|) ^ 3 := by
    calc
      |w| ^ 3 ≤ (3 * (|u| + |v|)) ^ 3 := pow_le_pow_left₀ (abs_nonneg w) hw_abs 3
      _ = 27 * (|u| + |v|) ^ 3 := by ring
  have hw_lin : w ≤ -u - v + u ^ 2 + u * v + v ^ 2 + 8 * (|u| + |v|) ^ 3 := by
    linarith [(abs_le.mp hcub1).2]
  have hw_sq : -(w ^ 2) ≤ -(u + v) ^ 2 + 36 * (|u| + |v|) ^ 3 := by
    linarith [(abs_le.mp hcub2).1]
  have hquad_id :
      ((n : ℝ) / 2 * u - (n : ℝ) / 2 * u ^ 2) + ((n : ℝ) / 2 * v - (n : ℝ) / 2 * v ^ 2) +
        ((n : ℝ) / 2 * (-u - v + u ^ 2 + u * v + v ^ 2) - (n : ℝ) / 2 * (u + v) ^ 2) =
        -(n : ℝ) / 2 * (u ^ 2 + u * v + v ^ 2) := by ring
  have hquad_bound : -(n : ℝ) / 2 * (u ^ 2 + u * v + v ^ 2) ≤ -(n : ℝ) / 4 * (u ^ 2 + v ^ 2) := by
    nlinarith only [hn_pos, sq_nonneg (u + v)]
  have hC_pos := termTaylorConst_pos hn
  have hC1 : termTaylorConst n * |u| ^ 3 ≤ termTaylorConst n * (|u| + |v|) ^ 3 :=
    mul_le_mul_of_nonneg_left hu_cub hC_pos.le
  have hC2 : termTaylorConst n * |v| ^ 3 ≤ termTaylorConst n * (|u| + |v|) ^ 3 :=
    mul_le_mul_of_nonneg_left hv_cub hC_pos.le
  have hC3 : termTaylorConst n * |w| ^ 3 ≤ 27 * termTaylorConst n * (|u| + |v|) ^ 3 := by
    calc
      termTaylorConst n * |w| ^ 3 ≤ termTaylorConst n * (27 * (|u| + |v|) ^ 3) :=
        mul_le_mul_of_nonneg_left hw_cub hC_pos.le
      _ = 27 * termTaylorConst n * (|u| + |v|) ^ 3 := by ring
  have hterm_sum :
      damascusTerm n (1 + u) + damascusTerm n (1 + v) + damascusTerm n (1 + w) ≤
        ((n : ℝ) / 2 * u - (n : ℝ) / 2 * u ^ 2) + ((n : ℝ) / 2 * v - (n : ℝ) / 2 * v ^ 2) +
          ((n : ℝ) / 2 * w - (n : ℝ) / 2 * w ^ 2) +
          29 * termTaylorConst n * (|u| + |v|) ^ 3 := by
    have h123 := add_le_add (add_le_add ht1 ht2) ht3
    have h123' :
        damascusTerm n (1 + u) + damascusTerm n (1 + v) + damascusTerm n (1 + w) ≤
          ((n : ℝ) / 2 * u - (n : ℝ) / 2 * u ^ 2) + ((n : ℝ) / 2 * v - (n : ℝ) / 2 * v ^ 2) +
            ((n : ℝ) / 2 * w - (n : ℝ) / 2 * w ^ 2) +
            (termTaylorConst n * |u| ^ 3 + termTaylorConst n * |v| ^ 3 +
              termTaylorConst n * |w| ^ 3) := by
      rw [← sub_le_iff_le_add']
      calc
        damascusTerm n (1 + u) + damascusTerm n (1 + v) + damascusTerm n (1 + w) -
            (((n : ℝ) / 2 * u - (n : ℝ) / 2 * u ^ 2) + ((n : ℝ) / 2 * v - (n : ℝ) / 2 * v ^ 2) +
              ((n : ℝ) / 2 * w - (n : ℝ) / 2 * w ^ 2))
          = (damascusTerm n (1 + u) - ((n : ℝ) / 2 * u - (n : ℝ) / 2 * u ^ 2)) +
              (damascusTerm n (1 + v) - ((n : ℝ) / 2 * v - (n : ℝ) / 2 * v ^ 2)) +
              (damascusTerm n (1 + w) - ((n : ℝ) / 2 * w - (n : ℝ) / 2 * w ^ 2)) := by ring
        _ ≤ termTaylorConst n * |u| ^ 3 + termTaylorConst n * |v| ^ 3 +
              termTaylorConst n * |w| ^ 3 := h123
    calc
      damascusTerm n (1 + u) + damascusTerm n (1 + v) + damascusTerm n (1 + w)
        ≤ ((n : ℝ) / 2 * u - (n : ℝ) / 2 * u ^ 2) + ((n : ℝ) / 2 * v - (n : ℝ) / 2 * v ^ 2) +
            ((n : ℝ) / 2 * w - (n : ℝ) / 2 * w ^ 2) +
            (termTaylorConst n * |u| ^ 3 + termTaylorConst n * |v| ^ 3 +
              termTaylorConst n * |w| ^ 3) := h123'
      _ ≤ ((n : ℝ) / 2 * u - (n : ℝ) / 2 * u ^ 2) + ((n : ℝ) / 2 * v - (n : ℝ) / 2 * v ^ 2) +
            ((n : ℝ) / 2 * w - (n : ℝ) / 2 * w ^ 2) +
            (termTaylorConst n * (|u| + |v|) ^ 3 + termTaylorConst n * (|u| + |v|) ^ 3 +
              27 * termTaylorConst n * (|u| + |v|) ^ 3) := by gcongr
      _ = ((n : ℝ) / 2 * u - (n : ℝ) / 2 * u ^ 2) + ((n : ℝ) / 2 * v - (n : ℝ) / 2 * v ^ 2) +
            ((n : ℝ) / 2 * w - (n : ℝ) / 2 * w ^ 2) +
            29 * termTaylorConst n * (|u| + |v|) ^ 3 := by ring
  have hw1 : (n : ℝ) / 2 * w ≤
      (n : ℝ) / 2 * (-u - v + u ^ 2 + u * v + v ^ 2) + 4 * (n : ℝ) * (|u| + |v|) ^ 3 := by
    calc
      (n : ℝ) / 2 * w ≤
          (n : ℝ) / 2 * (-u - v + u ^ 2 + u * v + v ^ 2 + 8 * (|u| + |v|) ^ 3) :=
        mul_le_mul_of_nonneg_left hw_lin (by positivity)
      _ = (n : ℝ) / 2 * (-u - v + u ^ 2 + u * v + v ^ 2) + 4 * (n : ℝ) * (|u| + |v|) ^ 3 := by
        ring
  have hw2 : (n : ℝ) / 2 * (-(w ^ 2)) ≤
      (n : ℝ) / 2 * (-(u + v) ^ 2) + 18 * (n : ℝ) * (|u| + |v|) ^ 3 := by
    calc
      (n : ℝ) / 2 * (-(w ^ 2)) ≤
          (n : ℝ) / 2 * (-(u + v) ^ 2 + 36 * (|u| + |v|) ^ 3) :=
        mul_le_mul_of_nonneg_left hw_sq (by positivity)
      _ = (n : ℝ) / 2 * (-(u + v) ^ 2) + 18 * (n : ℝ) * (|u| + |v|) ^ 3 := by
        ring
  have hw_part : (n : ℝ) / 2 * w - (n : ℝ) / 2 * w ^ 2 ≤
      (n : ℝ) / 2 * (-u - v + u ^ 2 + u * v + v ^ 2) - (n : ℝ) / 2 * (u + v) ^ 2 +
        22 * (n : ℝ) * (|u| + |v|) ^ 3 := by
    calc
      (n : ℝ) / 2 * w - (n : ℝ) / 2 * w ^ 2 = (n : ℝ) / 2 * w + (n : ℝ) / 2 * (-(w ^ 2)) := by
        ring
      _ ≤ ((n : ℝ) / 2 * (-u - v + u ^ 2 + u * v + v ^ 2) + 4 * (n : ℝ) * (|u| + |v|) ^ 3) +
            ((n : ℝ) / 2 * (-(u + v) ^ 2) + 18 * (n : ℝ) * (|u| + |v|) ^ 3) :=
        add_le_add hw1 hw2
      _ = (n : ℝ) / 2 * (-u - v + u ^ 2 + u * v + v ^ 2) - (n : ℝ) / 2 * (u + v) ^ 2 +
            22 * (n : ℝ) * (|u| + |v|) ^ 3 := by
        ring
  have hK_def : nhdsConst n = 29 * termTaylorConst n + 22 * (n : ℝ) := rfl
  have hsum_bound : damascusSum 3 n (vec3 (p 0) (p 1) (p 2)) ≤
      -(n : ℝ) / 4 * (u ^ 2 + v ^ 2) + nhdsConst n * (|u| + |v|) ^ 3 := by
    rw [damascusSum_vec3, hp0, hp1, hp2, hK_def]
    calc
      damascusTerm n (1 + u) + damascusTerm n (1 + v) + damascusTerm n (1 + w)
        ≤ ((n : ℝ) / 2 * u - (n : ℝ) / 2 * u ^ 2) + ((n : ℝ) / 2 * v - (n : ℝ) / 2 * v ^ 2) +
            ((n : ℝ) / 2 * w - (n : ℝ) / 2 * w ^ 2) +
            29 * termTaylorConst n * (|u| + |v|) ^ 3 := hterm_sum
      _ ≤ ((n : ℝ) / 2 * u - (n : ℝ) / 2 * u ^ 2) + ((n : ℝ) / 2 * v - (n : ℝ) / 2 * v ^ 2) +
            ((n : ℝ) / 2 * (-u - v + u ^ 2 + u * v + v ^ 2) - (n : ℝ) / 2 * (u + v) ^ 2 +
              22 * (n : ℝ) * (|u| + |v|) ^ 3) +
            29 * termTaylorConst n * (|u| + |v|) ^ 3 := by gcongr
      _ = (((n : ℝ) / 2 * u - (n : ℝ) / 2 * u ^ 2) + ((n : ℝ) / 2 * v - (n : ℝ) / 2 * v ^ 2) +
            ((n : ℝ) / 2 * (-u - v + u ^ 2 + u * v + v ^ 2) - (n : ℝ) / 2 * (u + v) ^ 2)) +
            (29 * termTaylorConst n + 22 * (n : ℝ)) * (|u| + |v|) ^ 3 := by ring
      _ ≤ -(n : ℝ) / 4 * (u ^ 2 + v ^ 2) +
            (29 * termTaylorConst n + 22 * (n : ℝ)) * (|u| + |v|) ^ 3 := by
          rw [hquad_id]
          gcongr
  have huv_nz : 0 < u ^ 2 + v ^ 2 := by
    by_contra hle
    push Not at hle
    have hu0 : u = 0 := by nlinarith only [hle, sq_nonneg u, sq_nonneg v]
    have hv0 : v = 0 := by nlinarith only [hle, sq_nonneg u, sq_nonneg v]
    have hw0 : w = 0 := by
      rw [hu0, hv0] at hprod_p
      linarith
    apply hne
    ext j
    fin_cases j <;> simp [hp0, hp1, hp2, hu0, hv0, hw0]
  have hs_lt : |u| + |v| < (n : ℝ) / (16 * nhdsConst n) := by
    have h1 := lt_of_lt_of_le hu_lt (min_le_right _ _)
    have h2 := lt_of_lt_of_le hv_lt (min_le_right _ _)
    have hhalf : (n : ℝ) / (32 * nhdsConst n) + (n : ℝ) / (32 * nhdsConst n) =
        (n : ℝ) / (16 * nhdsConst n) := by
      field_simp [hK_pos.ne']
      ring
    linarith only [h1, h2, hhalf]
  have hcub_bound : nhdsConst n * (|u| + |v|) ^ 3 ≤ (n : ℝ) / 8 * (u ^ 2 + v ^ 2) := by
    have hsq : (|u| + |v|) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
      nlinarith only [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
    calc
      nhdsConst n * (|u| + |v|) ^ 3 = (nhdsConst n * (|u| + |v|)) * (|u| + |v|) ^ 2 := by ring
      _ ≤ (nhdsConst n * ((n : ℝ) / (16 * nhdsConst n))) * (2 * (u ^ 2 + v ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs_lt.le hK_pos.le) hsq
          (sq_nonneg _) (by positivity)
      _ = (n : ℝ) / 8 * (u ^ 2 + v ^ 2) := by
        field_simp [hK_pos.ne']
        ring
  have hneg_pos : 0 < (n : ℝ) / 8 * (u ^ 2 + v ^ 2) := mul_pos (by positivity) huv_nz
  calc
    damascusSum 3 n (vec3 (p 0) (p 1) (p 2))
      ≤ -(n : ℝ) / 4 * (u ^ 2 + v ^ 2) + nhdsConst n * (|u| + |v|) ^ 3 := hsum_bound
    _ ≤ -(n : ℝ) / 4 * (u ^ 2 + v ^ 2) + (n : ℝ) / 8 * (u ^ 2 + v ^ 2) := by gcongr
    _ = -(n : ℝ) / 8 * (u ^ 2 + v ^ 2) := by ring
    _ < 0 := by linarith only [hneg_pos]

/-- `(1, 1, 1)` is a local maximum of `S_n^3` on `H_3` for every `1 ≤ n`. -/
theorem isLocalMaxOn_damascusSum_three_ones {n : ℕ} (hn : 1 ≤ n) :
    IsLocalMaxOn (damascusSum 3 n) (constraintHypersurface 3) (fun _ ↦ 1) := by
  obtain ⟨ε, hε, hstrict⟩ := exists_nhds_strict_max_damascusSum_three_ones hn
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, ?_⟩
  intro p hp_dist hp_mem
  rw [damascusSum_ones]
  by_cases hpeq : p = fun _ ↦ 1
  · subst hpeq
    simp
  · refine (hstrict p hp_mem hpeq ?_).le
    intro j
    have hj : dist (p j) ((fun _ : Fin 3 ↦ (1 : ℝ)) j) < ε :=
      lt_of_le_of_lt (dist_le_pi_dist p (fun _ ↦ 1) j) hp_dist
    simpa [Real.dist_eq] using hj

end Papers.arxiv_2601_00916
