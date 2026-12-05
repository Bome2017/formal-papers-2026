module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Power series for roots of a
   trinomial and Kummer-like identities for higher order hypergeometric series",
   arXiv:2606.23750, https://arxiv.org/abs/2606.23750. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23750.TrinomialDefs
public import Papers.arxiv_2606_23750.HypergeometricIdentities
public import Papers.arxiv_2606_23750.CubicHelpers
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Small-Discriminant Hypergeometric Solutions for the Cubic (Section 2, Part 1)

Formalizes the small-discriminant part of Section 2 (`CC26_4.tex:165-266`) under standard Lean
axioms:

1. Direct Cardano-binomial root series `cubicR0`, `cubicR1`, `cubicR2` (`|D| < 27 q^2`), bridge
   to `Real.cardanoRoot`, exact root equations, and the sharp `iff` convergence criterion
   `|D| ≤ 27 q^2` (repairing `CC26_4.tex:248` with integer boundary witness `(p, q) = (-6, 4)`).
2. Kummer-Pfaff transformed root series `cubicR0Prime`, `cubicFs`, `cubicR1Prime`, `cubicR2Prime`
   (`|D| < |4 p^3|`), agreement with `cubicR0`, `cubicR1`, `cubicR2` on the overlap domain, root
   equations, real/complex-conjugate/repeated-root dichotomy (`CC26_4.tex:258-265`), and the
   counterexample `(p, q) = (-1, 2)` refuting `CC26_4.tex:255`.
-/

public section

namespace Papers.arxiv_2606_23750

noncomputable section

/-- Real root `r₀` (`eq:r0`, `CC26_4.tex:185`) for `|D| < 27 q^2`. -/
def cubicR0 (p q : ℝ) : ℝ :=
  2 * Real.signedCbrt (-q / 2) *
    ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2)
      (-trinomialDiscriminant 3 p q / (27 * q ^ 2))

/-- Defining formula for `cubicR0`. -/
theorem cubicR0_def (p q : ℝ) :
    cubicR0 p q =
      2 * Real.signedCbrt (-q / 2) *
        ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2)
          (-trinomialDiscriminant 3 p q / (27 * q ^ 2)) := by
  unfold cubicR0
  rfl

/-- Complex root `r₁` (`eq:r1`, `CC26_4.tex:200-201`) for `|D| < 27 q^2`. -/
def cubicR1 (p q : ℝ) : ℂ :=
  let w : ℂ := -(((trinomialDiscriminant 3 p q : ℝ) : ℂ) / (27 * (q : ℂ) ^ 2));
  -((Real.signedCbrt (-q / 2) : ℝ) : ℂ) *
    (ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (1 / 2) w -
      (Complex.I / (Real.sqrt 3 : ℂ)) * w ^ ((1 : ℂ) / 2) *
        ordinaryHypergeometric (1 / 3 : ℂ) (5 / 6) (3 / 2) w)

/-- Defining formula for `cubicR1`. -/
theorem cubicR1_def (p q : ℝ) :
    cubicR1 p q =
      let w : ℂ := -(((trinomialDiscriminant 3 p q : ℝ) : ℂ) / (27 * (q : ℂ) ^ 2));
      -((Real.signedCbrt (-q / 2) : ℝ) : ℂ) *
        (ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (1 / 2) w -
          (Complex.I / (Real.sqrt 3 : ℂ)) * w ^ ((1 : ℂ) / 2) *
            ordinaryHypergeometric (1 / 3 : ℂ) (5 / 6) (3 / 2) w) := by
  unfold cubicR1
  rfl

/-- Complex root `r₂` (`eq:r2`, `CC26_4.tex:208-209`) for `|D| < 27 q^2`. -/
def cubicR2 (p q : ℝ) : ℂ :=
  let w : ℂ := -(((trinomialDiscriminant 3 p q : ℝ) : ℂ) / (27 * (q : ℂ) ^ 2));
  -((Real.signedCbrt (-q / 2) : ℝ) : ℂ) *
    (ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (1 / 2) w +
      (Complex.I / (Real.sqrt 3 : ℂ)) * w ^ ((1 : ℂ) / 2) *
        ordinaryHypergeometric (1 / 3 : ℂ) (5 / 6) (3 / 2) w)

/-- Defining formula for `cubicR2`. -/
theorem cubicR2_def (p q : ℝ) :
    cubicR2 p q =
      let w : ℂ := -(((trinomialDiscriminant 3 p q : ℝ) : ℂ) / (27 * (q : ℂ) ^ 2));
      -((Real.signedCbrt (-q / 2) : ℝ) : ℂ) *
        (ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (1 / 2) w +
          (Complex.I / (Real.sqrt 3 : ℂ)) * w ^ ((1 : ℂ) / 2) *
            ordinaryHypergeometric (1 / 3 : ℂ) (5 / 6) (3 / 2) w) := by
  unfold cubicR2
  rfl

private lemma cubic_uv_small_discriminant {p q : ℝ} (hq : q ≠ 0)
    (hlt : |trinomialDiscriminant 3 p q| < 27 * q ^ 2) :
    let w : ℂ := -(((trinomialDiscriminant 3 p q : ℝ) : ℂ) / (27 * (q : ℂ) ^ 2))
    let s : ℂ := w ^ ((1 : ℂ) / 2)
    let c : ℂ := (Real.signedCbrt (-q / 2) : ℝ)
    let u : ℂ := c * (1 - s) ^ ((1 : ℂ) / 3)
    let v : ℂ := c * (1 + s) ^ ((1 : ℂ) / 3)
    ‖s‖ < 1 ∧ u ^ 3 + v ^ 3 = -(q : ℂ) ∧ u * v = -(p : ℂ) / 3 ∧
      u + v = (cubicR0 p q : ℂ) ∧
      omega3 ^ 2 * u + omega3 * v = cubicR1 p q ∧
      omega3 * u + omega3 ^ 2 * v = cubicR2 p q := by
  intro w s c u v
  have hq2_pos : 0 < 27 * q ^ 2 := by positivity
  set wr : ℝ := -trinomialDiscriminant 3 p q / (27 * q ^ 2)
  have hwr_abs : |wr| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos hq2_pos]
    exact (div_lt_one hq2_pos).mpr hlt
  have hw_eq : w = (wr : ℂ) := by
    dsimp only [w, wr]
    push_cast
    ring
  have hs_norm : ‖s‖ < 1 := by
    have hsn : ‖s‖ = Real.sqrt |wr| := by
      dsimp only [s]
      rw [hw_eq]
      rcases eq_or_ne wr 0 with h0 | hne
      · simp [h0]
      · rw [Complex.norm_cpow_of_ne_zero (Complex.ofReal_ne_zero.mpr hne)]
        simp [Complex.norm_real, Real.norm_eq_abs, Real.sqrt_eq_rpow]
    rw [hsn, Real.sqrt_lt' one_pos]
    simpa using hwr_abs
  have hs_sq : s ^ 2 = w := by
    dsimp only [s]
    rcases eq_or_ne w 0 with h0 | hne
    · simp [h0]
    · rw [sq, ← Complex.cpow_add _ _ hne]
      norm_num
  have h1s_re : 0 < (1 - s).re := Complex.re_one_sub_pos_of_norm_lt_one hs_norm
  have h1ps_re : 0 < (1 + s).re := by
    have hneg := Complex.re_one_sub_pos_of_norm_lt_one (by simpa using hs_norm : ‖-s‖ < 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.add_re] at hneg ⊢
    linarith
  have hc3 : c ^ 3 = -(q : ℂ) / 2 := by
    have hr : Real.signedCbrt (-q / 2) ^ 3 = -q / 2 := Real.signedCbrt_pow_three (-q / 2)
    have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hr
    push_cast at hC
    exact hC
  have hsum : u ^ 3 + v ^ 3 = -(q : ℂ) := by
    dsimp only [u, v]
    rw [mul_pow, mul_pow, cpow_third_cube_of_re_pos h1s_re, cpow_third_cube_of_re_pos h1ps_re, hc3]
    ring
  have h1w : 1 - wr = -4 * p ^ 3 / (27 * q ^ 2) := by
    simpa [wr, div_eq_mul_inv, neg_div] using one_add_discriminant_three_div_q_sq hq
  have hp_neg : p < 0 := ((abs_discriminant_three_lt_q_sq_iff p q).mp hlt).1
  have h1w_pos : 0 < 1 - wr := by
    rw [h1w]
    have : 0 < -4 * p ^ 3 := by
      have : p ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hp_neg
      linarith
    positivity
  have huv_pow : (1 - s) ^ ((1 : ℂ) / 3) * (1 + s) ^ ((1 : ℂ) / 3) =
      (((1 - wr : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) := by
    rcases le_or_gt 0 wr with hwr_nn | hwr_neg
    · have hsR : s = (Real.sqrt wr : ℂ) := by
        dsimp only [s]
        rw [hw_eq, show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
          ← Complex.ofReal_cpow hwr_nn]
        congr 1
        exact (Real.sqrt_eq_rpow wr).symm
      have hsqrt_abs : |Real.sqrt wr| < 1 := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' one_pos]
        simpa using (le_abs_self wr).trans_lt hwr_abs
      have h1m : 0 ≤ 1 - Real.sqrt wr := by linarith [(abs_lt.mp hsqrt_abs).2]
      have h1p : 0 ≤ 1 + Real.sqrt wr := by linarith [(abs_lt.mp hsqrt_abs).1]
      rw [hsR, show ((1 : ℂ) / 3) = (((1 / 3 : ℝ) : ℂ)) by norm_num,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
        ← Complex.ofReal_cpow h1m, ← Complex.ofReal_cpow h1p, ← Complex.ofReal_mul,
        ← Real.mul_rpow h1m h1p]
      have hsq : Real.sqrt wr ^ 2 = wr := Real.sq_sqrt hwr_nn
      have halg : (1 - Real.sqrt wr) * (1 + Real.sqrt wr) = 1 - wr := by
        linear_combination -hsq
      rw [halg]
    · set y : ℝ := Real.sqrt (-wr)
      have hy_pos : 0 < -wr := by linarith
      have hy_abs : |y| < 1 := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' one_pos]
        simpa using show -wr < 1 by linarith [(abs_lt.mp hwr_abs).1]
      have hsI : s = Complex.I * (y : ℂ) := by
        have hwr_eq : (wr : ℂ) = ((-(-wr) : ℝ) : ℂ) := by norm_num
        dsimp only [s]
        rw [hw_eq, hwr_eq, ofReal_neg_cpow_half hy_pos]
      rw [hsI, cpow_third_mul_of_norm_lt_one hy_abs]
      congr 2
      have hsq : y ^ 2 = -wr := Real.sq_sqrt hy_pos.le
      linarith
  have hprod : u * v = -(p : ℂ) / 3 := by
    have hrprod : Real.signedCbrt (-q / 2) ^ 2 * (1 - wr) ^ ((1 : ℝ) / 3) = -p / 3 := by
      rw [← Real.signedCbrt_pow, ← Real.signedCbrt_of_nonneg h1w_pos.le, ← Real.signedCbrt_mul,
        h1w]
      have harg : (-q / 2) ^ 2 * (-4 * p ^ 3 / (27 * q ^ 2)) = (-p / 3) ^ 3 := by
        field_simp [hq]
        ring
      rw [harg, Real.signedCbrt_cube]
    calc
      u * v = c ^ 2 * ((1 - s) ^ ((1 : ℂ) / 3) * (1 + s) ^ ((1 : ℂ) / 3)) := by
        dsimp only [u, v]
        ring
      _ = ((Real.signedCbrt (-q / 2) ^ 2 * (1 - wr) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) := by
        rw [huv_pow]
        dsimp only [c]
        push_cast
        rfl
      _ = -(p : ℂ) / 3 := by
        rw [hrprod]
        push_cast
        ring
  have hadd := complex_cpow_third_add hs_norm
  have hsub := complex_cpow_third_sub hs_norm
  rw [hs_sq] at hadd hsub
  have hF_real : ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (1 / 2) w =
      ((ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2) wr : ℝ) : ℂ) := by
    rw [hw_eq]
    simpa [Complex.ofReal_div, Complex.ofReal_neg] using
      Complex.ordinaryHypergeometric_ofReal (-1 / 6) (1 / 3) (1 / 2) wr
  have hu_add_v : u + v = (cubicR0 p q : ℂ) := by
    calc
      u + v = c * ((1 + s) ^ ((1 : ℂ) / 3) + (1 - s) ^ ((1 : ℂ) / 3)) := by
        dsimp only [u, v]
        ring
      _ = 2 * c * ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (1 / 2) w := by
        rw [hadd]
        ring
      _ = (cubicR0 p q : ℂ) := by
        rw [hF_real, cubicR0_def]
        dsimp only [c, wr]
        push_cast
        ring
  have hdiff : v - u =
      (2 / 3 : ℂ) * c * s * ordinaryHypergeometric (1 / 3 : ℂ) (5 / 6) (3 / 2) w := by
    calc
      v - u = c * ((1 + s) ^ ((1 : ℂ) / 3) - (1 - s) ^ ((1 : ℂ) / 3)) := by
        dsimp only [u, v]
        ring
      _ = (2 / 3 : ℂ) * c * s * ordinaryHypergeometric (1 / 3 : ℂ) (5 / 6) (3 / 2) w := by
        rw [hsub]
        ring
  have h3pos : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hsqrt3_sq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hcoeff :
      (Complex.I * (Real.sqrt 3 : ℂ) / 2) * ((2 / 3 : ℂ) * c * w ^ ((1 : ℂ) / 2) *
          ordinaryHypergeometric (1 / 3 : ℂ) (5 / 6) (3 / 2) w) =
        c * ((Complex.I / (Real.sqrt 3 : ℂ)) * w ^ ((1 : ℂ) / 2) *
          ordinaryHypergeometric (1 / 3 : ℂ) (5 / 6) (3 / 2) w) := by
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by rw [sq, hsqrt3_sq]
    field_simp [h3pos]
    rw [hsq3]
  have hR0_eq : (cubicR0 p q : ℂ) =
      2 * c * ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (1 / 2) w := by
    rw [hF_real, cubicR0_def]
    dsimp only [c, wr]
    push_cast
    ring
  have hr1 : omega3 ^ 2 * u + omega3 * v = cubicR1 p q := by
    rw [omega_combo_conj_eq, hu_add_v, hdiff, cubicR1_def]
    dsimp only [s, w]
    rw [hcoeff, hR0_eq]
    ring
  have hr2 : omega3 * u + omega3 ^ 2 * v = cubicR2 p q := by
    rw [omega_combo_eq, hu_add_v, hdiff, cubicR2_def]
    dsimp only [s, w]
    rw [hcoeff, hR0_eq]
    ring
  exact ⟨hs_norm, hsum, hprod, hu_add_v, hr1, hr2⟩

/-- `cubicR0` agrees with `Real.cardanoRoot` on `D ≤ 0` and `|D| < 27 q^2`. -/
theorem cubicR0_eq_cardanoRoot {p q : ℝ} (hq : q ≠ 0)
    (hD : trinomialDiscriminant 3 p q ≤ 0)
    (hlt : |trinomialDiscriminant 3 p q| < 27 * q ^ 2) :
    cubicR0 p q = Real.cardanoRoot p q := by
  have hq2_pos : 0 < 27 * q ^ 2 := by positivity
  set D : ℝ := trinomialDiscriminant 3 p q
  set wr : ℝ := -D / (27 * q ^ 2)
  have hwr_lt : wr < 1 := by
    rw [show wr = -D / (27 * q ^ 2) from rfl, div_lt_one hq2_pos]
    linarith [(abs_lt.mp hlt).1]
  set s : ℝ := Real.sqrt (-D) / (Real.sqrt 27 * q)
  have hs_sq : s ^ 2 = wr := by
    rw [div_pow, mul_pow, Real.sq_sqrt (neg_nonneg.mpr hD), Real.sq_sqrt (by norm_num)]
  have hs_abs : |s| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, hs_sq]
    exact hwr_lt
  have hrad : Real.sqrt (Real.depressedCubicRadicand p q) =
      Real.sqrt (-D) / (2 * Real.sqrt 27) := by
    rw [Real.depressedCubicRadicand_eq_neg_discriminant_div, ← trinomialDiscriminant_three p q,
      show -D / 108 = (-D) / (4 * 27) by ring, Real.sqrt_div (neg_nonneg.mpr hD),
      Real.sqrt_mul (by norm_num),
      (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num : (2 : ℝ) * 2 = 4)]
  have h1m : 0 ≤ 1 - s := by linarith [(abs_lt.mp hs_abs).2]
  have h1p : 0 ≤ 1 + s := by linarith [(abs_lt.mp hs_abs).1]
  have hsqrt27 : Real.sqrt 27 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hu_eq : Real.signedCbrt (-q / 2 + Real.sqrt (Real.depressedCubicRadicand p q)) =
      Real.signedCbrt (-q / 2) * (1 - s) ^ ((1 : ℝ) / 3) := by
    rw [hrad, ← Real.signedCbrt_of_nonneg h1m, ← Real.signedCbrt_mul]
    congr 1
    dsimp only [s]
    field_simp [hq, hsqrt27]
    ring
  have hv_eq : Real.signedCbrt (-q / 2 - Real.sqrt (Real.depressedCubicRadicand p q)) =
      Real.signedCbrt (-q / 2) * (1 + s) ^ ((1 : ℝ) / 3) := by
    rw [hrad, ← Real.signedCbrt_of_nonneg h1p, ← Real.signedCbrt_mul]
    congr 1
    dsimp only [s]
    field_simp [hq, hsqrt27]
    ring
  have hadd := rpow_add_rpow_eq_ordinaryHypergeometric (-1 / 6 : ℝ) hs_abs
  norm_num at hadd
  rw [show (-(1 / 6 : ℝ)) = -1 / 6 by norm_num] at hadd
  rw [Real.cardanoRoot_def, hu_eq, hv_eq, ← mul_add, add_comm ((1 - s) ^ _), hadd, hs_sq,
    cubicR0_def]
  dsimp only [wr, D]
  ring

/-- `cubicR0 p q` solves `x^3 + p x + q = 0` for all `q ≠ 0` and `|D| < 27 q^2`. -/
theorem cubicR0_eval_eq_zero {p q : ℝ} (hq : q ≠ 0)
    (hlt : |trinomialDiscriminant 3 p q| < 27 * q ^ 2) :
    (trinomialPoly 3 p q).eval (cubicR0 p q) = 0 := by
  obtain ⟨_, hsum, hprod, hr0, _, _⟩ := cubic_uv_small_discriminant hq hlt
  have hC := cardano_root_zero hsum hprod
  rw [hr0] at hC
  exact Complex.ofReal_injective (by simpa [trinomialPoly_eval] using hC)

/-- `cubicR1 p q` solves `x^3 + p x + q = 0` over `ℂ` for all `q ≠ 0` and `|D| < 27 q^2`. -/
theorem cubicR1_eval_eq_zero {p q : ℝ} (hq : q ≠ 0)
    (hlt : |trinomialDiscriminant 3 p q| < 27 * q ^ 2) :
    (trinomialPoly 3 (p : ℂ) (q : ℂ)).eval (cubicR1 p q) = 0 := by
  obtain ⟨_, hsum, hprod, _, hr1, _⟩ := cubic_uv_small_discriminant hq hlt
  rw [trinomialPoly_eval, ← hr1]
  exact cardano_root_two hsum hprod

/-- `cubicR2 p q` solves `x^3 + p x + q = 0` over `ℂ` for all `q ≠ 0` and `|D| < 27 q^2`. -/
theorem cubicR2_eval_eq_zero {p q : ℝ} (hq : q ≠ 0)
    (hlt : |trinomialDiscriminant 3 p q| < 27 * q ^ 2) :
    (trinomialPoly 3 (p : ℂ) (q : ℂ)).eval (cubicR2 p q) = 0 := by
  obtain ⟨_, hsum, hprod, _, _, hr2⟩ := cubic_uv_small_discriminant hq hlt
  rw [trinomialPoly_eval, ← hr2]
  exact cardano_root_one hsum hprod

private lemma neg_sixth_add_nat_ne_zero (n : ℕ) : (-1 / 6 : ℝ) + n ≠ 0 := by
  intro h
  have h6 : (6 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (6 * (n : ℝ)) = 1)
  omega

/-- Repair of `CC26_4.tex:248`: the `eq:r0..r2` series `₂F₁(-1/6, 1/3; 1/2; -D/(27 q^2))` converges
unconditionally iff `|D| ≤ 27 q^2` (including the boundary `|D| = 27 q^2`). -/
theorem summable_cubicR0_series_iff {p q : ℝ} (hq : q ≠ 0) :
    Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (-1 / 6 : ℝ) (1 / 3) (1 / 2) n *
        (-trinomialDiscriminant 3 p q / (27 * q ^ 2)) ^ n) ↔
      |trinomialDiscriminant 3 p q| ≤ 27 * q ^ 2 := by
  have hq2_pos : 0 < 27 * q ^ 2 := by positivity
  have habs_le : |-trinomialDiscriminant 3 p q / (27 * q ^ 2)| ≤ 1 ↔
      |trinomialDiscriminant 3 p q| ≤ 27 * q ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos hq2_pos, div_le_one hq2_pos]
  rw [← habs_le]
  constructor
  · intro hs
    by_contra hgt
    push Not at hgt
    exact not_summable_real_ordinaryHypergeometric_of_one_lt_abs
      neg_sixth_add_nat_ne_zero
      (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) hgt hs
  · intro hle
    exact (summable_abs_ordinaryHypergeometric_of_abs_le_one
      (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) hle).of_abs

/-- Boundary convergence witness for `CC26_4.tex:248` (`p = -6, q = 4`, `p ≠ 0`, `q ≠ 0`):
`|D| = 432 = 27 * q^2` and both series in `eq:r0..r2` converge absolutely. -/
theorem erratum_sec2_item1_boundary_witness :
    let p : ℝ := -6
    let q : ℝ := 4
    p ≠ 0 ∧ q ≠ 0 ∧ |trinomialDiscriminant 3 p q| = 27 * q ^ 2 ∧
      Summable (fun n : ℕ ↦
        |ordinaryHypergeometricCoefficient (-1 / 6 : ℝ) (1 / 3) (1 / 2) n *
          (-trinomialDiscriminant 3 p q / (27 * q ^ 2)) ^ n|) ∧
      Summable (fun n : ℕ ↦
        |ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (5 / 6) (3 / 2) n *
          (-trinomialDiscriminant 3 p q / (27 * q ^ 2)) ^ n|) := by
  have hD : trinomialDiscriminant 3 (-6 : ℝ) 4 = 432 := by
    rw [trinomialDiscriminant_three_eq]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hD]
    norm_num
  · refine summable_abs_ordinaryHypergeometric_of_abs_le_one
      (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) ?_
    rw [hD]
    norm_num
  · refine summable_abs_ordinaryHypergeometric_of_abs_le_one
      (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) ?_
    rw [hD]
    norm_num

/-- Boundary convergence witness for `eq:Fs` at `|D| = |4 p^3|` (`CC26_4.tex:249`):
at `(p, q) = (-6, 8)`, `|D| = 864 = |4 p^3|`, yet `₂F₁(1/3, 2/3; 3/2; -D/(4 p^3))` still converges
absolutely (`c - a - b = 1/2 > 0`). -/
theorem erratum_sec2_fs_boundary_witness :
    let p : ℝ := -6
    let q : ℝ := 8
    p ≠ 0 ∧ q ≠ 0 ∧ |trinomialDiscriminant 3 p q| = |4 * p ^ 3| ∧
      Summable (fun n : ℕ ↦
        |ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (2 / 3) (3 / 2) n *
          (-trinomialDiscriminant 3 p q / (4 * p ^ 3)) ^ n|) := by
  have hD : trinomialDiscriminant 3 (-6 : ℝ) 8 = -864 := by
    rw [trinomialDiscriminant_three_eq]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [hD]
    norm_num
  · refine summable_abs_ordinaryHypergeometric_of_abs_le_one
      (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) ?_
    rw [hD]
    norm_num

/-- Kummer-transformed real root `r₀'` (`eq:r0prime`, `CC26_4.tex:221`). -/
def cubicR0Prime (p q : ℝ) : ℝ :=
  (3 * q / p) *
    ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) (-trinomialDiscriminant 3 p q / (4 * p ^ 3))

/-- Defining formula for `cubicR0Prime`. -/
theorem cubicR0Prime_def (p q : ℝ) :
    cubicR0Prime p q =
      (3 * q / p) *
        ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2)
          (-trinomialDiscriminant 3 p q / (4 * p ^ 3)) := by
  unfold cubicR0Prime
  rfl

/-- Kummer-transformed half-difference `F_s` (`eq:Fs`, `CC26_4.tex:236`). -/
def cubicFs (p q : ℝ) : ℂ :=
  (((trinomialDiscriminant 3 p q : ℝ) : ℂ) ^ ((1 : ℂ) / 2) / (6 * (p : ℂ))) *
    ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2)
      (-(((trinomialDiscriminant 3 p q : ℝ) : ℂ) / (4 * (p : ℂ) ^ 3)))

/-- Defining formula for `cubicFs`. -/
theorem cubicFs_def (p q : ℝ) :
    cubicFs p q =
      (((trinomialDiscriminant 3 p q : ℝ) : ℂ) ^ ((1 : ℂ) / 2) / (6 * (p : ℂ))) *
        ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2)
          (-(((trinomialDiscriminant 3 p q : ℝ) : ℂ) / (4 * (p : ℂ) ^ 3))) := by
  unfold cubicFs
  rfl

/-- Complex root `r₁'` (`eq:r12prime`, `CC26_4.tex:242`). -/
def cubicR1Prime (p q : ℝ) : ℂ := -(cubicR0Prime p q : ℂ) / 2 + cubicFs p q

/-- Defining formula for `cubicR1Prime`. -/
theorem cubicR1Prime_def (p q : ℝ) :
    cubicR1Prime p q = -(cubicR0Prime p q : ℂ) / 2 + cubicFs p q := by
  unfold cubicR1Prime
  rfl

/-- Complex root `r₂'` (`eq:r12prime`, `CC26_4.tex:242`). -/
def cubicR2Prime (p q : ℝ) : ℂ := -(cubicR0Prime p q : ℂ) / 2 - cubicFs p q

/-- Defining formula for `cubicR2Prime`. -/
theorem cubicR2Prime_def (p q : ℝ) :
    cubicR2Prime p q = -(cubicR0Prime p q : ℂ) / 2 - cubicFs p q := by
  unfold cubicR2Prime
  rfl

/-- Agreement `r₀ = r₀'` (`CC26_4.tex:215-223`) on the overlap `|D| < 27 q^2 ∧ |D| < |4 p^3|`. -/
theorem cubicR0_eq_cubicR0Prime {p q : ℝ} (hq : q ≠ 0)
    (h1 : |trinomialDiscriminant 3 p q| < 27 * q ^ 2)
    (h2 : |trinomialDiscriminant 3 p q| < |4 * p ^ 3|) :
    cubicR0 p q = cubicR0Prime p q := by
  have hp_neg : p < 0 := p_neg_of_abs_discriminant_three_lt_p_cube h2
  have h8 : 8 * p ^ 3 < -27 * q ^ 2 := ((abs_discriminant_three_lt_p_cube_iff hq).mp h2).2
  set D : ℝ := trinomialDiscriminant 3 p q
  set x : ℝ := -D / (27 * q ^ 2)
  have hx1 : -1 < x := by
    have hq2 : 0 < 27 * q ^ 2 := by positivity
    rw [show x = -D / (27 * q ^ 2) from rfl, lt_div_iff₀ hq2]
    linarith [(abs_lt.mp h1).2]
  have hx2 : x < 1 / 2 := by
    have hq2 : 0 < 27 * q ^ 2 := by positivity
    rw [show x = -D / (27 * q ^ 2) from rfl, div_lt_iff₀ hq2]
    have hDeq : D = -(4 * p ^ 3 + 27 * q ^ 2) := trinomialDiscriminant_three_eq p q
    linarith
  have hdiv : x / (x - 1) = -D / (4 * p ^ 3) := by
    have hp3_ne : 4 * p ^ 3 ≠ 0 := by
      have : p ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hp_neg
      linarith
    have hq2_ne : 27 * q ^ 2 ≠ 0 := by positivity
    have hDeq : D = -(4 * p ^ 3 + 27 * q ^ 2) := trinomialDiscriminant_three_eq p q
    dsimp only [x]
    field_simp [hq2_ne, hp3_ne]
    rw [hDeq]
    ring
  have h1mx : 1 - x = -4 * p ^ 3 / (27 * q ^ 2) := by
    simpa [x, div_eq_mul_inv, neg_div] using one_add_discriminant_three_div_q_sq hq
  have h1mx_pos : 0 < 1 - x := by linarith
  have hc : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpf := real_kummer_pfaff_left (1 / 3 : ℝ) (-1 / 6) hc hx1 hx2
  rw [cubicR0_def, cubicR0Prime_def, show -trinomialDiscriminant 3 p q / (27 * q ^ 2) = x from rfl,
    ordinaryHypergeometric_symm (-1 / 6 : ℝ) (1 / 3) (1 / 2), hpf,
    show (1 / 2 : ℝ) - (-1 / 6) = 2 / 3 by norm_num, hdiv, h1mx]
  have hpref : 2 * Real.signedCbrt (-q / 2) * (-4 * p ^ 3 / (27 * q ^ 2)) ^ (-(1 / 3 : ℝ)) =
      3 * q / p := by
    have hbase_nn : 0 ≤ -4 * p ^ 3 / (27 * q ^ 2) := h1mx ▸ h1mx_pos.le
    rw [Real.rpow_neg hbase_nn, ← Real.signedCbrt_of_nonneg hbase_nn, ← Real.signedCbrt_inv,
      mul_assoc, ← Real.signedCbrt_mul]
    have harg : (-q / 2) * (-4 * p ^ 3 / (27 * q ^ 2))⁻¹ = (3 * q / (2 * p)) ^ 3 := by
      field_simp [hq, hp_neg.ne]
      ring
    rw [harg, Real.signedCbrt_cube]
    ring
  calc
    2 * Real.signedCbrt (-q / 2) *
        ((-4 * p ^ 3 / (27 * q ^ 2)) ^ (-(1 / 3 : ℝ)) *
          ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) (-D / (4 * p ^ 3)))
      = (2 * Real.signedCbrt (-q / 2) * (-4 * p ^ 3 / (27 * q ^ 2)) ^ (-(1 / 3 : ℝ))) *
          ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) (-D / (4 * p ^ 3)) := by ring
    _ = 3 * q / p * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) (-D / (4 * p ^ 3)) := by
      rw [hpref]

/-- Pfaff-transform relation for the second term of `cubicR1, cubicR2` vs `cubicFs` on the overlap
`|D| < 27 q^2 ∧ |D| < |4 p^3|` (`CC26_4.tex:225-238`). -/
theorem cubic_r1_r2_eq_prime_overlap {p q : ℝ} (hq : q ≠ 0)
    (h1 : |trinomialDiscriminant 3 p q| < 27 * q ^ 2)
    (h2 : |trinomialDiscriminant 3 p q| < |4 * p ^ 3|) :
    (cubicR1 p q = cubicR1Prime p q ∧ cubicR2 p q = cubicR2Prime p q) ∨
      (cubicR1 p q = cubicR2Prime p q ∧ cubicR2 p q = cubicR1Prime p q) := by
  have hp_neg : p < 0 := p_neg_of_abs_discriminant_three_lt_p_cube h2
  have h8 : 8 * p ^ 3 < -27 * q ^ 2 := ((abs_discriminant_three_lt_p_cube_iff hq).mp h2).2
  set D : ℝ := trinomialDiscriminant 3 p q
  set x : ℝ := -D / (27 * q ^ 2)
  set w : ℝ := -D / (4 * p ^ 3)
  have hx1 : -1 < x := by
    have hq2 : 0 < 27 * q ^ 2 := by positivity
    rw [show x = -D / (27 * q ^ 2) from rfl, lt_div_iff₀ hq2]
    linarith [(abs_lt.mp h1).2]
  have hx2 : x < 1 / 2 := by
    have hq2 : 0 < 27 * q ^ 2 := by positivity
    rw [show x = -D / (27 * q ^ 2) from rfl, div_lt_iff₀ hq2]
    have hDeq : D = -(4 * p ^ 3 + 27 * q ^ 2) := trinomialDiscriminant_three_eq p q
    linarith
  have hdiv : x / (x - 1) = w := by
    have hp3_ne : 4 * p ^ 3 ≠ 0 := by
      have : p ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hp_neg
      linarith
    have hq2_ne : 27 * q ^ 2 ≠ 0 := by positivity
    have hDeq : D = -(4 * p ^ 3 + 27 * q ^ 2) := trinomialDiscriminant_three_eq p q
    dsimp only [x, w]
    field_simp [hq2_ne, hp3_ne]
    rw [hDeq]
    ring
  have h1mx : 1 - x = -4 * p ^ 3 / (27 * q ^ 2) := by
    simpa [x, div_eq_mul_inv, neg_div] using one_add_discriminant_three_div_q_sq hq
  have h1mx_pos : 0 < 1 - x := by linarith
  have hc32 : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpfR := real_kummer_pfaff_left (1 / 3 : ℝ) (5 / 6) hc32 hx1 hx2
  rw [show (3 / 2 : ℝ) - 5 / 6 = 2 / 3 by norm_num, hdiv, h1mx] at hpfR
  have hpfC : ordinaryHypergeometric (1 / 3 : ℂ) (5 / 6) (3 / 2) (x : ℂ) =
      ((((-4 * p ^ 3 / (27 * q ^ 2)) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)) *
        ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2) (w : ℂ) := by
    have hL : ordinaryHypergeometric (1 / 3 : ℂ) (5 / 6) (3 / 2) (x : ℂ) =
        ((ordinaryHypergeometric (1 / 3 : ℝ) (5 / 6) (3 / 2) x : ℝ) : ℂ) := by
      simpa [Complex.ofReal_div] using
        Complex.ordinaryHypergeometric_ofReal (1 / 3) (5 / 6) (3 / 2) x
    have hR : ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2) (w : ℂ) =
        ((ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w : ℝ) : ℂ) := by
      simpa [Complex.ofReal_div] using
        Complex.ordinaryHypergeometric_ofReal (1 / 3) (2 / 3) (3 / 2) w
    rw [hL, hR, hpfR]
    push_cast
    rfl
  have hw_eq1 : -(((D : ℝ) : ℂ) / (27 * (q : ℂ) ^ 2)) = (x : ℂ) := by
    dsimp only [x]; push_cast; ring
  have hw_eq2 : -(((D : ℝ) : ℂ) / (4 * (p : ℂ) ^ 3)) = (w : ℂ) := by
    dsimp only [w]; push_cast; ring
  have hr0_half : -((Real.signedCbrt (-q / 2) : ℝ) : ℂ) *
      ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (1 / 2) (x : ℂ) =
      -(cubicR0Prime p q : ℂ) / 2 := by
    have h0 := cubicR0_eq_cubicR0Prime hq h1 h2
    have hF : ordinaryHypergeometric (-1 / 6 : ℂ) (1 / 3) (1 / 2) (x : ℂ) =
        ((ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 3) (1 / 2) x : ℝ) : ℂ) := by
      simpa [Complex.ofReal_div, Complex.ofReal_neg] using
        Complex.ordinaryHypergeometric_ofReal (-1 / 6) (1 / 3) (1 / 2) x
    rw [← h0, cubicR0_def, show -trinomialDiscriminant 3 p q / (27 * q ^ 2) = x from rfl, hF]
    push_cast
    ring
  have hc_prod :
      ((Real.signedCbrt (-q / 2) : ℝ) : ℂ) *
          (((-4 * p ^ 3 / (27 * q ^ 2)) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) =
        ((3 * q / (2 * p) : ℝ) : ℂ) := by
    have hpref : Real.signedCbrt (-q / 2) * (-4 * p ^ 3 / (27 * q ^ 2)) ^ (-(1 / 3 : ℝ)) =
        3 * q / (2 * p) := by
      have hbase_nn : 0 ≤ -4 * p ^ 3 / (27 * q ^ 2) := h1mx ▸ h1mx_pos.le
      rw [Real.rpow_neg hbase_nn, ← Real.signedCbrt_of_nonneg hbase_nn, ← Real.signedCbrt_inv,
        ← Real.signedCbrt_mul]
      have harg : (-q / 2) * (-4 * p ^ 3 / (27 * q ^ 2))⁻¹ = (3 * q / (2 * p)) ^ 3 := by
        field_simp [hq, hp_neg.ne]; ring
      rw [harg, Real.signedCbrt_cube]
    exact_mod_cast hpref
  set Fs0 : ℂ := ((Real.signedCbrt (-q / 2) : ℝ) : ℂ) *
      ((Complex.I / (Real.sqrt 3 : ℂ)) * (x : ℂ) ^ ((1 : ℂ) / 2) *
        ordinaryHypergeometric (1 / 3 : ℂ) (5 / 6) (3 / 2) (x : ℂ))
  have hr1_eq : cubicR1 p q = -(cubicR0Prime p q : ℂ) / 2 + Fs0 := by
    rw [cubicR1_def, hw_eq1, mul_sub, hr0_half, show Fs0 = _ from rfl]
    ring
  have hr2_eq : cubicR2 p q = -(cubicR0Prime p q : ℂ) / 2 - Fs0 := by
    rw [cubicR2_def, hw_eq1, mul_add, hr0_half, show Fs0 = _ from rfl]
    ring
  have hFs_sign : Fs0 = cubicFs p q ∨ Fs0 = -cubicFs p q := by
    have hsqrt27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
      rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have h3nz : (Real.sqrt 3 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hFs0_rew : Fs0 =
        ((3 * q / (2 * p) : ℝ) : ℂ) * (Complex.I / (Real.sqrt 3 : ℂ)) * (x : ℂ) ^ ((1 : ℂ) / 2) *
          ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2) (w : ℂ) := by
      dsimp only [Fs0]
      rw [hpfC]
      calc
        ((Real.signedCbrt (-q / 2) : ℝ) : ℂ) * ((Complex.I / (Real.sqrt 3 : ℂ)) *
            (x : ℂ) ^ ((1 : ℂ) / 2) *
            ((((-4 * p ^ 3 / (27 * q ^ 2)) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
              ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2) (w : ℂ)))
          = (((Real.signedCbrt (-q / 2) : ℝ) : ℂ) *
              (((-4 * p ^ 3 / (27 * q ^ 2)) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)) *
              (Complex.I / (Real.sqrt 3 : ℂ)) * (x : ℂ) ^ ((1 : ℂ) / 2) *
              ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2) (w : ℂ) := by ring
        _ = _ := by rw [hc_prod]
    rcases lt_trichotomy D 0 with hDn | hD0 | hDp
    · have hx_pos : 0 < x := div_pos (neg_pos.mpr hDn) (by positivity)
      have hx12 : (x : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt x : ℂ) := by
        rw [show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
          ← Complex.ofReal_cpow hx_pos.le, Real.sqrt_eq_rpow]
      have hsqrtx : Real.sqrt x = Real.sqrt (-D) / (3 * Real.sqrt 3 * |q|) := by
        dsimp only [x]
        rw [Real.sqrt_div (neg_nonneg.mpr hDn.le), Real.sqrt_mul (by norm_num),
          Real.sqrt_sq_eq_abs, hsqrt27]
      have hD12 : ((D : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = Complex.I * (Real.sqrt (-D) : ℂ) := by
        simpa [neg_neg] using ofReal_neg_cpow_half (neg_pos.mpr hDn)
      have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rcases lt_or_gt_of_ne hq with hqn | hqp
      · right
        rw [hFs0_rew, cubicFs_def, show (trinomialDiscriminant 3 p q : ℝ) = D from rfl, hw_eq2,
          hx12, hsqrtx, hD12, abs_of_neg hqn]
        push_cast
        field_simp [h3nz, Complex.ofReal_ne_zero.mpr hq, Complex.ofReal_ne_zero.mpr hp_neg.ne]
        rw [hsq3]
        ring
      · left
        rw [hFs0_rew, cubicFs_def, show (trinomialDiscriminant 3 p q : ℝ) = D from rfl, hw_eq2,
          hx12, hsqrtx, hD12, abs_of_pos hqp]
        push_cast
        field_simp [h3nz, Complex.ofReal_ne_zero.mpr hq, Complex.ofReal_ne_zero.mpr hp_neg.ne]
        rw [hsq3]
        ring
    · left
      have hx0 : x = 0 := by simp [x, hD0]
      rw [hFs0_rew, cubicFs_def, show (trinomialDiscriminant 3 p q : ℝ) = 0 from hD0, hx0]
      simp
    · have hmx_pos : 0 < -x := by
        dsimp only [x]
        rw [neg_div, neg_neg]
        exact div_pos hDp (by positivity)
      have hx12 : (x : ℂ) ^ ((1 : ℂ) / 2) = Complex.I * (Real.sqrt (-x) : ℂ) := by
        rw [show (x : ℂ) = ((-(-x) : ℝ) : ℂ) by norm_num, ofReal_neg_cpow_half hmx_pos]
      have hsqrtx : Real.sqrt (-x) = Real.sqrt D / (3 * Real.sqrt 3 * |q|) := by
        dsimp only [x]
        rw [show -(-D / (27 * q ^ 2)) = D / (27 * q ^ 2) by ring, Real.sqrt_div hDp.le,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs, hsqrt27]
      have hD12 : ((D : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt D : ℂ) := by
        rw [show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
          ← Complex.ofReal_cpow hDp.le, Real.sqrt_eq_rpow]
      have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rcases lt_or_gt_of_ne hq with hqn | hqp
      · left
        rw [hFs0_rew, cubicFs_def, show (trinomialDiscriminant 3 p q : ℝ) = D from rfl, hw_eq2,
          hx12, hsqrtx, hD12, abs_of_neg hqn]
        push_cast
        field_simp [h3nz, Complex.ofReal_ne_zero.mpr hq, Complex.ofReal_ne_zero.mpr hp_neg.ne]
        rw [Complex.I_sq, hsq3]
        ring
      · right
        rw [hFs0_rew, cubicFs_def, show (trinomialDiscriminant 3 p q : ℝ) = D from rfl, hw_eq2,
          hx12, hsqrtx, hD12, abs_of_pos hqp]
        push_cast
        field_simp [h3nz, Complex.ofReal_ne_zero.mpr hq, Complex.ofReal_ne_zero.mpr hp_neg.ne]
        rw [Complex.I_sq, hsq3]
        ring
  rcases hFs_sign with hpos | hneg
  · left
    rw [hr1_eq, hr2_eq, hpos, cubicR1Prime_def, cubicR2Prime_def]
    exact ⟨rfl, rfl⟩
  · right
    rw [hr1_eq, hr2_eq, hneg, cubicR1Prime_def, cubicR2Prime_def]
    exact ⟨by ring, by ring⟩

private lemma cubic_prime_arg_lt_one {p q : ℝ}
    (hlt : |trinomialDiscriminant 3 p q| < |4 * p ^ 3|) :
    p < 0 ∧ 4 * p ^ 3 < 0 ∧ |-trinomialDiscriminant 3 p q / (4 * p ^ 3)| < 1 := by
  have hp_neg : p < 0 := p_neg_of_abs_discriminant_three_lt_p_cube hlt
  have hp3_neg : 4 * p ^ 3 < 0 := by
    have : p ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hp_neg
    linarith
  have hw_abs : |-trinomialDiscriminant 3 p q / (4 * p ^ 3)| < 1 := by
    rw [abs_div, abs_neg, div_lt_one (abs_pos.mpr hp3_neg.ne)]
    exact hlt
  exact ⟨hp_neg, hp3_neg, hw_abs⟩

/-- `cubicR0Prime p q` solves `x^3 + p x + q = 0` for all `|D| < |4 p^3|`. -/
theorem cubicR0Prime_eval_eq_zero {p q : ℝ}
    (hlt : |trinomialDiscriminant 3 p q| < |4 * p ^ 3|) :
    (trinomialPoly 3 p q).eval (cubicR0Prime p q) = 0 := by
  obtain ⟨hp_neg, _, hw_abs⟩ := cubic_prime_arg_lt_one hlt
  set D : ℝ := trinomialDiscriminant 3 p q
  set w : ℝ := -D / (4 * p ^ 3)
  have hcubic := real_ordinaryHypergeometric_one_third_two_thirds_half_cubic hw_abs
  have hw1 : w - 1 = 27 * q ^ 2 / (4 * p ^ 3) := by
    have h1 := one_add_discriminant_three_div_p_cube hp_neg.ne (q := q)
    change 1 + D / (4 * p ^ 3) = -27 * q ^ 2 / (4 * p ^ 3) at h1
    dsimp only [w]
    linear_combination -h1
  rw [hw1] at hcubic
  have hmul := congrArg (fun t ↦ q * t) hcubic
  simp only [mul_zero] at hmul
  rw [trinomialPoly_eval, cubicR0Prime_def,
    show -trinomialDiscriminant 3 p q / (4 * p ^ 3) = w from rfl]
  have hp_ne : p ≠ 0 := hp_neg.ne
  linear_combination hmul + (by field_simp [hp_ne]; ring :
    ((3 * q / p * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w) ^ 3 +
        p * (3 * q / p * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w) + q) -
      q * (4 * (27 * q ^ 2 / (4 * p ^ 3)) *
        ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w ^ 3 +
        3 * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w + 1) = 0)

private lemma cubicFs_sq_eq {p q : ℝ} (hq : q ≠ 0)
    (hlt : |trinomialDiscriminant 3 p q| < |4 * p ^ 3|) :
    (cubicFs p q) ^ 2 = -(3 / 4 : ℂ) * (cubicR0Prime p q : ℂ) ^ 2 - p := by
  obtain ⟨hp_neg, hp3_neg, hw_abs⟩ := cubic_prime_arg_lt_one hlt
  set D : ℝ := trinomialDiscriminant 3 p q
  set w : ℝ := -D / (4 * p ^ 3)
  have hw_sq := real_ordinaryHypergeometric_birkeland_trig_sq hw_abs
  have hc_half : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have heul := real_kummer_euler (-1 / 6 : ℝ) (1 / 6) hc_half hw_abs
  rw [show (1 / 2 : ℝ) - (-1 / 6) - 1 / 6 = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) - (-1 / 6) = 2 / 3 by norm_num,
    show (1 / 2 : ℝ) - 1 / 6 = 1 / 3 by norm_num,
    ordinaryHypergeometric_symm (2 / 3 : ℝ) (1 / 3) (1 / 2)] at heul
  have h1mw : 1 - w = -27 * q ^ 2 / (4 * p ^ 3) := by
    have h1 := one_add_discriminant_three_div_p_cube hp_neg.ne (q := q)
    change 1 + D / (4 * p ^ 3) = -27 * q ^ 2 / (4 * p ^ 3) at h1
    dsimp only [w]
    rw [neg_div, sub_neg_eq_add]
    exact h1
  have h1mw_pos : 0 < 1 - w := by
    rw [h1mw]
    exact div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hq]) hp3_neg
  have h1mw_sq : ((1 - w) ^ ((1 : ℝ) / 2)) ^ 2 = 1 - w := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1mw_pos.le]
    norm_num
  have hF_sq :
      (ordinaryHypergeometric (-1 / 6 : ℝ) (1 / 6) (1 / 2) w) ^ 2 =
        (-3 / (4 * p)) * (cubicR0Prime p q) ^ 2 := by
    rw [heul, mul_pow, h1mw_sq, h1mw, cubicR0Prime_def]
    change (-27 * q ^ 2 / (4 * p ^ 3)) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w ^ 2 =
        -3 / (4 * p) * (3 * q / p * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (1 / 2) w) ^ 2
    field_simp [hp_neg.ne]
    ring
  have hD_cpow : (((D : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) ^ 2 = (D : ℂ) := by
    rcases eq_or_ne (D : ℂ) 0 with h0 | hne
    · simp [h0]
    · rw [sq, ← Complex.cpow_add _ _ hne]
      norm_num
  have hFs_real : ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2) (w : ℂ) =
      ((ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w : ℝ) : ℂ) := by
    simpa [Complex.ofReal_div] using Complex.ordinaryHypergeometric_ofReal (1 / 3) (2 / 3) (3 / 2) w
  have hw_C : -(((D : ℝ) : ℂ) / (4 * (p : ℂ) ^ 3)) = (w : ℂ) := by
    dsimp only [w]
    push_cast
    ring
  rw [cubicFs_def, show trinomialDiscriminant 3 p q = D from rfl, hw_C, hFs_real, mul_pow,
    div_pow, hD_cpow]
  rw [hF_sq] at hw_sq
  have hw_sq' : w * (ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w) ^ 2 =
      9 * (1 + 3 / (4 * p) * (cubicR0Prime p q) ^ 2) := by
    linear_combination 9 * hw_sq
  have hreal_alg : (D / (36 * p ^ 2)) *
      (ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w) ^ 2 =
      -(3 / 4 : ℝ) * (cubicR0Prime p q) ^ 2 - p := by
    rcases eq_or_ne D 0 with hD0 | hDnz
    · rw [hD0]
      have hw0 : w = 0 := by simp [w, hD0]
      have hR0 : cubicR0Prime p q = 3 * q / p := by
        rw [cubicR0Prime_def, show -trinomialDiscriminant 3 p q / (4 * p ^ 3) = w from rfl, hw0,
          ordinaryHypergeometric_zero, mul_one]
      have h4p3 : 4 * p ^ 3 + 27 * q ^ 2 = 0 := by
        linarith [trinomialDiscriminant_three_eq p q]
      rw [hR0]
      have hq2 : 27 * q ^ 2 = -4 * p ^ 3 := by linarith
      calc
        0 / (36 * p ^ 2) * (ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w) ^ 2 = 0 := by ring
        _ = -(27 * q ^ 2 + 4 * p ^ 3) / (4 * p ^ 2) := by rw [hq2]; ring
        _ = -(3 / 4 : ℝ) * (3 * q / p) ^ 2 - p := by field_simp [hp_neg.ne]; ring
    · have hw_nz : w ≠ 0 := div_ne_zero (neg_ne_zero.mpr hDnz) hp3_neg.ne
      have hF1_sq : (ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w) ^ 2 =
          9 * (1 + 3 / (4 * p) * (cubicR0Prime p q) ^ 2) / w := by
        rw [eq_div_iff hw_nz, mul_comm]
        exact hw_sq'
      rw [hF1_sq]
      dsimp only [w]
      field_simp [hp_neg.ne, hDnz]
      ring
  have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal_alg
  push_cast at hC
  linear_combination hC

/-- `cubicR1Prime p q` solves `x^3 + p x + q = 0` for all `|D| < |4 p^3|`. -/
theorem cubicR1Prime_eval_eq_zero {p q : ℝ} (hq : q ≠ 0)
    (hlt : |trinomialDiscriminant 3 p q| < |4 * p ^ 3|) :
    (trinomialPoly 3 (p : ℂ) (q : ℂ)).eval (cubicR1Prime p q) = 0 := by
  have h0 : (cubicR0Prime p q : ℂ) ^ 3 + p * (cubicR0Prime p q : ℂ) + q = 0 := by
    exact_mod_cast (by simpa [trinomialPoly_eval] using cubicR0Prime_eval_eq_zero hlt)
  have hfs := cubicFs_sq_eq hq hlt
  rw [trinomialPoly_eval, cubicR1Prime_def]
  have hid :
      (-(cubicR0Prime p q : ℂ) / 2 + cubicFs p q) ^ 3 +
          (p : ℂ) * (-(cubicR0Prime p q : ℂ) / 2 + cubicFs p q) + (q : ℂ) =
        ((cubicR0Prime p q : ℂ) ^ 3 + p * (cubicR0Prime p q : ℂ) + q) +
          (-(3 / 2 : ℂ) * (cubicR0Prime p q : ℂ) + cubicFs p q) *
            ((cubicFs p q) ^ 2 - (-(3 / 4 : ℂ) * (cubicR0Prime p q : ℂ) ^ 2 - p)) := by
    ring
  rw [hid]
  linear_combination h0 +
    (-(3 / 2 : ℂ) * (cubicR0Prime p q : ℂ) + cubicFs p q) * hfs

/-- `cubicR2Prime p q` solves `x^3 + p x + q = 0` for all `|D| < |4 p^3|`. -/
theorem cubicR2Prime_eval_eq_zero {p q : ℝ} (hq : q ≠ 0)
    (hlt : |trinomialDiscriminant 3 p q| < |4 * p ^ 3|) :
    (trinomialPoly 3 (p : ℂ) (q : ℂ)).eval (cubicR2Prime p q) = 0 := by
  have h0 : (cubicR0Prime p q : ℂ) ^ 3 + p * (cubicR0Prime p q : ℂ) + q = 0 := by
    exact_mod_cast (by simpa [trinomialPoly_eval] using cubicR0Prime_eval_eq_zero hlt)
  have hfs := cubicFs_sq_eq hq hlt
  rw [trinomialPoly_eval, cubicR2Prime_def]
  have hid :
      (-(cubicR0Prime p q : ℂ) / 2 - cubicFs p q) ^ 3 +
          (p : ℂ) * (-(cubicR0Prime p q : ℂ) / 2 - cubicFs p q) + (q : ℂ) =
        ((cubicR0Prime p q : ℂ) ^ 3 + p * (cubicR0Prime p q : ℂ) + q) +
          (-(3 / 2 : ℂ) * (cubicR0Prime p q : ℂ) - cubicFs p q) *
            ((cubicFs p q) ^ 2 - (-(3 / 4 : ℂ) * (cubicR0Prime p q : ℂ) ^ 2 - p)) := by
    ring
  rw [hid]
  linear_combination h0 +
    (-(3 / 2 : ℂ) * (cubicR0Prime p q : ℂ) - cubicFs p q) * hfs

/-- Complex-conjugate symmetry of `r₁', r₂'` when `D < 0` (`CC26_4.tex:264`). -/
theorem cubicR1Prime_conjugate_of_discriminant_neg {p q : ℝ}
    (hD : trinomialDiscriminant 3 p q < 0) :
    cubicR2Prime p q = star (cubicR1Prime p q) := by
  set D : ℝ := trinomialDiscriminant 3 p q
  set w : ℝ := -D / (4 * p ^ 3)
  have hFs_real : ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2)
      (-(((D : ℝ) : ℂ) / (4 * (p : ℂ) ^ 3))) =
      ((ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w : ℝ) : ℂ) := by
    rw [show -(((D : ℝ) : ℂ) / (4 * (p : ℂ) ^ 3)) = (w : ℂ) by dsimp [w]; push_cast; ring]
    simpa [Complex.ofReal_div] using Complex.ordinaryHypergeometric_ofReal (1 / 3) (2 / 3) (3 / 2) w
  have hD_cpow : ((D : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = Complex.I * (Real.sqrt (-D) : ℂ) := by
    simpa [neg_neg] using ofReal_neg_cpow_half (neg_pos.mpr hD)
  rw [cubicR1Prime_def, cubicR2Prime_def, cubicFs_def,
    show trinomialDiscriminant 3 p q = D from rfl, hFs_real, hD_cpow]
  simp only [Complex.star_def, map_add, map_div₀, map_neg, map_mul,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- On `D > 0` (`|D| < |4 p^3|`), `r₀', r₁', r₂'` are real and `r₁' ≠ r₂'` (`CC26_4.tex:260,263`).
-/
theorem cubicR1Prime_real_distinct_of_discriminant_pos {p q : ℝ}
    (hD : 0 < trinomialDiscriminant 3 p q)
    (hlt : |trinomialDiscriminant 3 p q| < |4 * p ^ 3|) :
    (cubicR1Prime p q).im = 0 ∧ (cubicR2Prime p q).im = 0 ∧
      cubicR1Prime p q ≠ cubicR2Prime p q := by
  obtain ⟨hp_neg, hp3_neg, hw_abs⟩ := cubic_prime_arg_lt_one hlt
  set D : ℝ := trinomialDiscriminant 3 p q
  set w : ℝ := -D / (4 * p ^ 3)
  have hw_pos : 0 < w := div_pos_of_neg_of_neg (neg_neg_of_pos hD) hp3_neg
  have hw_lt : w < 1 := (abs_lt.mp hw_abs).2
  have hFs_real : ordinaryHypergeometric (1 / 3 : ℂ) (2 / 3) (3 / 2)
      (-(((D : ℝ) : ℂ) / (4 * (p : ℂ) ^ 3))) =
      ((ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w : ℝ) : ℂ) := by
    rw [show -(((D : ℝ) : ℂ) / (4 * (p : ℂ) ^ 3)) = (w : ℂ) by dsimp [w]; push_cast; ring]
    simpa [Complex.ofReal_div] using Complex.ordinaryHypergeometric_ofReal (1 / 3) (2 / 3) (3 / 2) w
  have hD_cpow : ((D : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt D : ℂ) := by
    rw [show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
      ← Complex.ofReal_cpow hD.le, Real.sqrt_eq_rpow]
  have hF_pos : 0 < ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w := by
    have hw_norm : ‖w‖ < 1 := by
      simpa [Real.norm_eq_abs, abs_of_pos hw_pos] using hw_lt
    have hs := hasSum_ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) hw_norm
    have hterm0 : ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (2 / 3) (3 / 2) 0 * w ^ 0 = 1 := by
      simp [ordinaryHypergeometricCoefficient]
    have hnonneg : ∀ n : ℕ, 0 ≤
        ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (2 / 3) (3 / 2) n * w ^ n := by
      intro n
      have hc : ∀ a : ℝ, 0 < a → 0 < (ascPochhammer ℝ n).eval a := by
        intro a ha
        induction n with
        | zero => simp
        | succ n ih =>
          rw [ascPochhammer_succ_eval]
          exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have ha1 := hc (1 / 3) (by norm_num)
      have ha2 := hc (2 / 3) (by norm_num)
      have hc3 := hc (3 / 2) (by norm_num)
      rw [ordinaryHypergeometricCoefficient]
      positivity
    have hle := hs.tsum_eq ▸ hs.summable.le_tsum 0 (fun n _ ↦ hnonneg n)
    linarith
  have hfs_eq : cubicFs p q =
      ((Real.sqrt D / (6 * p) * ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) (3 / 2) w : ℝ) : ℂ) := by
    rw [cubicFs_def, show trinomialDiscriminant 3 p q = D from rfl, hFs_real, hD_cpow]
    push_cast
    ring
  have hfs_nz : cubicFs p q ≠ 0 := by
    rw [hfs_eq, Ne, Complex.ofReal_eq_zero]
    exact mul_ne_zero (div_ne_zero (Real.sqrt_ne_zero'.mpr hD) (by linarith)) hF_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [cubicR1Prime_def, hfs_eq]
    norm_cast
  · rw [cubicR2Prime_def, hfs_eq]
    norm_cast
  · rw [cubicR1Prime_def, cubicR2Prime_def]
    intro heq
    apply hfs_nz
    linear_combination heq / 2

/-- At `D = 0`, `r₁' = r₂'` is a repeated real root (`CC26_4.tex:265`). -/
theorem cubicR1Prime_eq_cubicR2Prime_of_discriminant_zero {p q : ℝ}
    (hD : trinomialDiscriminant 3 p q = 0) :
    cubicR1Prime p q = cubicR2Prime p q ∧ (cubicR1Prime p q).im = 0 := by
  have hfs : cubicFs p q = 0 := by
    rw [cubicFs_def, hD]
    simp
  rw [cubicR1Prime_def, cubicR2Prime_def, hfs]
  simp

/-- Counterexample refuting `CC26_4.tex:255` ("`|D| < |4 p^3|` is satisfied for all `p < 0`"):
`(p, q) = (-1, 2)` satisfies `p < 0` and `q ≠ 0` yet `|D| = 104 ≥ 4 = |4 p^3|`. -/
theorem erratum_sec2_item3_counterexample :
    let p : ℝ := -1
    let q : ℝ := 2
    p < 0 ∧ q ≠ 0 ∧ |trinomialDiscriminant 3 p q| = 104 ∧ |4 * p ^ 3| = 4 ∧
      ¬ (|trinomialDiscriminant 3 p q| < |4 * p ^ 3|) := by
  have hD : trinomialDiscriminant 3 (-1 : ℝ) 2 = -104 := by
    rw [trinomialDiscriminant_three_eq]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, ?_⟩ <;> rw [hD] <;> norm_num

/-- Witness refuting the misprint `eq:r0prime` at `CC26_4.tex:378`: at `(p, q) = (1, 1)`,
`|D| = 31 > 4 = |4 p^3|`, yet `eq:r0prime`'s series `₂F₁(1/3, 2/3; 1/2; -D/(4 p^3))` diverges
(`|-D/(4 p^3)| = 31/4 > 1`; `CC26_4.tex:378` meant `eq:rhoprime`, i.e. `cubicRho0Prime`). -/
theorem erratum_sec2_large_r0prime_typo_witness :
    let p : ℝ := 1
    let q : ℝ := 1
    p ≠ 0 ∧ q ≠ 0 ∧ |4 * p ^ 3| < |trinomialDiscriminant 3 p q| ∧
      ¬ Summable (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (2 / 3) (1 / 2) n *
          (-trinomialDiscriminant 3 p q / (4 * p ^ 3)) ^ n) := by
  have hD : trinomialDiscriminant 3 (1 : ℝ) 1 = -31 := by
    rw [trinomialDiscriminant_three_eq]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [hD]
    norm_num
  · rw [hD]
    exact not_summable_real_ordinaryHypergeometric_of_one_lt_abs
      (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by norm_num)

end

end Papers.arxiv_2606_23750
