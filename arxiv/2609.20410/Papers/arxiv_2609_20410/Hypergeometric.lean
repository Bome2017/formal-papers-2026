module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, "Maximum Entropy
   Probability Distributions on Spheres with Fixed Mean Busemann Function and
   Holomorphic-Information-Geometric Model of Cognition", arXiv:2609.20410 (v1),
   https://arxiv.org/abs/2609.20410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.Binomial

/-!
# Gauss Hypergeometric Evaluations and Parameter Derivatives

This module formalizes the Gauss hypergeometric function `₂F₁` specializations, parameter
derivatives, and canonical Busemann energy polynomials used in Sections 2 and the Appendix of
Vladimir Jaćimović, *"Maximum entropy probability distributions on spheres with fixed mean
Busemann function and holomorphic-information-geometric model of cognition"* (`arXiv:2609.20410v1`).

## Main declarations

- `twoF1_apply_eq_tsum`, `twoF1_symm`: power-series representation and symmetry in the first two
  parameters of `₂F₁ a b c x`.
- `twoF1_eq_one_sub_rpow_neg`: binomial identity `₂F₁ a c c x = (1 - x) ^ (-a)` for `|x| < 1`
  when `-c ∉ ℕ`.
- `twoF1_one_one_one`, `twoF1_neg_one_neg_one_one`, `twoF1_poincare_canonical`,
  `twoF1_bergman_canonical`: canonical parameter specializations for the circle (wrapped Cauchy
  and cardioid), real Poincaré sphere (`λ = d - 1`), and complex Bergman sphere (`λ = m`).
- `hasDerivAt_twoF1_diag`: parameter derivative of `λ ↦ ₂F₁ λ λ m (r ^ 2)` at `λ = m`.
- `canonicalEnergyPoly`, `canonicalEnergyPoly_eq_sum_sub_one`, `canonicalEnergyPoly_two`,
  `canonicalEnergyPoly_three`, `canonicalEnergyPoly_four`: the canonical energy polynomial
  `P_{d-3}(x)` and its low-dimensional evaluations.
- `hasDerivAt_twoF1_poincare`, `hasDerivAt_twoF1_poincare_two`, `hasDerivAt_twoF1_poincare_four`,
  `poincareEvenPoly`, `hasDerivAt_twoF1_poincare_even`, `hasDerivAt_twoF1_poincare_three`,
  `not_hasDerivAt_twoF1_poincare_paper_three`: parameter derivative of
  `λ ↦ ₂F₁ λ (λ - (d - 2)/2) (d/2) (r ^ 2)` at `λ = d - 1`, exact closed forms for `d = 2, 3, 4`
  and all even dimensions `d = 2 * m` (`m ≥ 1`), and a counterexample to eq. (892) at
  `d = 3, r = 1 / 2`.

## Source correspondence

- `twoF1_one_one_one`: Section 2.1.1, unnumbered display equation (line 217).
- `twoF1_neg_one_neg_one_one`: Section 2.1.1, Remark (lines 234–239).
- `twoF1_poincare_canonical`: Section 2.2.2, eq. `\label{hyp_Poin_d-1}` (line 368).
- `canonicalEnergyPoly`, `canonicalEnergyPoly_two`–`four`: Section 2.2.2, unnumbered display
  (line 389) and itemized dimension formulas (lines 407–411); Appendix, eq. `\label{P_d-3}`
  (line 897).
- `twoF1_bergman_canonical`, `hasDerivAt_twoF1_diag`: Section 2.3.2, eq. `\label{hyp_geom_eval}`
  (line 540) and unnumbered display (line 560); Appendix Proposition 1, `\label{hyp_diff}`
  (lines 858–887).
- `hasDerivAt_twoF1_poincare`: Appendix Proposition 2, eqs. `\label{derivative_a}`–
  `\label{derivative_b}` (lines 889–939).

## Formalization Notes

1. In Appendix Proposition 1 (`\label{hyp_diff}`, line 861 of `arXiv:2609.20410v1`), the display
   equation omits the leading minus sign and writes `2 log(1 - r^2) / (1 - r^2)^m`, whereas the
   proof (line 884) and main text (line 560) give the true value `-2 log(1 - r^2) / (1 - r^2)^m`.
2. In Appendix Proposition 2 (eq. (892), lines 889–939 of `arXiv:2609.20410v1`, and consequently
   eq. (394) for `d ≥ 3`), evaluating
   `∑_{n=1}^∞ ((d - 1)_n / n!) (∑_{k=0}^{n-1} 1/(d/2 + k)) r^{2n}` in eq. (930) equals
   `-log(1 - r^2)/(1 - r^2)^{d-1} + P_{d-3}(r^2)/(1 - r^2)^{d-1}` only for `d = 2` (where
   `P_{-1} = 0`), and fails for `d ≥ 3` (verified at `d = 3, r = 1 / 2` and `d = 4`; note also
   that eq. `\label{P_d-3}` gives `P_1(x) = -2x + x^2/2`, opposite in sign on `x^2/2` to line 411).
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2609_20410

/-! ### Power-series representation and symmetry -/

/-- The real Gauss hypergeometric function `₂F₁ a b c x` equals its defining power series. -/
theorem twoF1_apply_eq_tsum (a b c x : ℝ) :
    ₂F₁ a b c x = ∑' n : ℕ,
      ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
        ((ascPochhammer ℝ n).eval c)⁻¹) * x ^ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [smul_eq_mul]

/-- Symmetry of the Gauss hypergeometric function in its first two parameters. -/
theorem twoF1_symm (a b c x : ℝ) : ₂F₁ a b c x = ₂F₁ b a c x := by
  simp only [ordinaryHypergeometric, ordinaryHypergeometricSeries_symm]

/-! ### Binomial identity `₂F₁ a c c x = (1 - x) ^ (-a)` and specializations -/

private lemma descPochhammer_int_smeval_eq_eval (n : ℕ) (x : ℝ) :
    (descPochhammer ℤ n).smeval x = (descPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, descPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp

private lemma ring_choose_add_sub_one_eq (a : ℝ) (n : ℕ) :
    Ring.choose (a + (n : ℝ) - 1) n = (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a := by
  rw [Ring.choose_eq_smul, smul_eq_mul, descPochhammer_int_smeval_eq_eval,
    descPochhammer_eval_eq_ascPochhammer]
  congr 2
  ring

private lemma hasSum_ascPochhammer_div_factorial_mul_pow (a x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a) * x ^ n)
      ((1 - x) ^ (-a)) := by
  have hx_eball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs x]
    exact ENNReal.ofReal_lt_one.mpr hx
  have hsum := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum hx_eball
  have h1x : 0 ≤ 1 - x := by linarith [(abs_lt.mp hx).2]
  rw [zero_add, one_div, ← Real.rpow_neg h1x] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ring_choose_add_sub_one_eq]

/-- When `b = c` is not a non-positive integer and `|x| < 1`, the Gauss hypergeometric function
reduces to the binomial power `(1 - x) ^ (-a)`. -/
theorem twoF1_eq_one_sub_rpow_neg (a c x : ℝ) (hc : ∀ n : ℕ, (n : ℝ) ≠ -c) (hx : |x| < 1) :
    ₂F₁ a c c x = (1 - x) ^ (-a) := by
  rw [twoF1_apply_eq_tsum]
  have hterm :
      (fun n : ℕ ↦
        ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval c *
          ((ascPochhammer ℝ n).eval c)⁻¹) * x ^ n) =
      fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a) * x ^ n := by
    ext n
    have hne : (ascPochhammer ℝ n).eval c ≠ 0 := by
      rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, -, hk⟩
      exact hc k hk
    rw [mul_assoc ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a), mul_inv_cancel₀ hne,
      mul_one]
  rw [hterm]
  exact (hasSum_ascPochhammer_div_factorial_mul_pow a x hx).tsum_eq

/-- Circle canonical evaluation (`λ = 1`, wrapped Cauchy case): `₂F₁ 1 1 1 x = (1 - x)⁻¹`. -/
theorem twoF1_one_one_one (x : ℝ) (hx : |x| < 1) : ₂F₁ (1 : ℝ) (1 : ℝ) (1 : ℝ) x = (1 - x)⁻¹ := by
  rw [twoF1_eq_one_sub_rpow_neg 1 1 x (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) hx,
    Real.rpow_neg_one]

/-- Circle cardioid evaluation (`λ = -1`): `₂F₁ (-1) (-1) 1 x = 1 + x`. -/
theorem twoF1_neg_one_neg_one_one (x : ℝ) : ₂F₁ (-1 : ℝ) (-1 : ℝ) (1 : ℝ) x = 1 + x := by
  rw [twoF1_apply_eq_tsum, tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hzero : (ascPochhammer ℝ n).eval (-1) = 0 := by
      rw [ascPochhammer_eval_eq_zero_iff]
      exact ⟨1, by omega, by norm_num⟩
    simp [hzero]

/-- Poincaré sphere canonical evaluation (`λ = d - 1`):
`₂F₁ (d - 1) (d / 2) (d / 2) x = (1 - x) ^ (-(d - 1))`. -/
theorem twoF1_poincare_canonical (d : ℕ) (hd : 1 ≤ d) (x : ℝ) (hx : |x| < 1) :
    ₂F₁ ((d : ℝ) - 1) ((d : ℝ) / 2) ((d : ℝ) / 2) x = (1 - x) ^ (-((d : ℝ) - 1)) := by
  refine twoF1_eq_one_sub_rpow_neg ((d : ℝ) - 1) ((d : ℝ) / 2) x (fun n ↦ ?_) hx
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Bergman sphere canonical evaluation (`λ = m`): `₂F₁ m m m x = (1 - x) ^ (-m)`. -/
theorem twoF1_bergman_canonical (m : ℕ) (hm : 1 ≤ m) (x : ℝ) (hx : |x| < 1) :
    ₂F₁ (m : ℝ) m m x = (1 - x) ^ (-(m : ℝ)) := by
  refine twoF1_eq_one_sub_rpow_neg (m : ℝ) (m : ℝ) x (fun n ↦ ?_) hx
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-! ### Derivatives of Pochhammer symbols and dominating series bounds -/

private noncomputable def ascPochhammerDeriv : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => ascPochhammerDeriv n x * (x + (n : ℝ)) + (ascPochhammer ℝ n).eval x

private lemma hasDerivAt_ascPochhammer_eval (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (ascPochhammer ℝ n).eval t) (ascPochhammerDeriv n x) x := by
  induction n with
  | zero =>
    simpa [ascPochhammerDeriv] using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have hlin : HasDerivAt (fun t : ℝ ↦ t + (n : ℝ)) 1 x :=
      (hasDerivAt_id x).add_const (n : ℝ)
    convert ih.mul hlin using 1
    · ext t; simp [ascPochhammer_succ_eval]
    · simp [ascPochhammerDeriv]

private lemma ascPochhammerDeriv_eq_mul_sum (n : ℕ) {x : ℝ} (hx : ∀ k < n, x + (k : ℝ) ≠ 0) :
    ascPochhammerDeriv n x =
      (ascPochhammer ℝ n).eval x * ∑ k ∈ Finset.range n, (x + (k : ℝ))⁻¹ := by
  induction n with
  | zero => simp [ascPochhammerDeriv]
  | succ n ih =>
    have hx_lt : ∀ k < n, x + (k : ℝ) ≠ 0 := fun k hk ↦ hx k (Nat.lt_succ_of_lt hk)
    have hxn : x + (n : ℝ) ≠ 0 := hx n (Nat.lt_succ_self n)
    rw [ascPochhammerDeriv, ih hx_lt, ascPochhammer_succ_eval, Finset.sum_range_succ,
      mul_add ((ascPochhammer ℝ n).eval x * (x + (n : ℝ)))]
    have h1 : ((ascPochhammer ℝ n).eval x * (x + (n : ℝ))) * (x + (n : ℝ))⁻¹ =
        (ascPochhammer ℝ n).eval x :=
      mul_inv_cancel_right₀ hxn _
    rw [h1]
    ring

private lemma abs_ascPochhammer_eval_le' (n : ℕ) {x B : ℝ} (hB : 0 < B) (hx : |x| ≤ B) :
    |(ascPochhammer ℝ n).eval x| ≤ (ascPochhammer ℝ n).eval B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, abs_mul, ascPochhammer_succ_eval]
    refine mul_le_mul ih ?_ (abs_nonneg _) (ascPochhammer_pos n B hB).le
    calc
      |x + (n : ℝ)| ≤ |x| + |(n : ℝ)| := abs_add_le x (n : ℝ)
      _ ≤ B + (n : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        linarith

private lemma abs_ascPochhammerDeriv_le (n : ℕ) {x B : ℝ} (hB : 0 < B) (hx : |x| ≤ B) :
    |ascPochhammerDeriv n x| ≤ (ascPochhammer ℝ n).eval B * ((n : ℝ) * B⁻¹) := by
  have hle : |ascPochhammerDeriv n x| ≤ ascPochhammerDeriv n B := by
    induction n with
    | zero => simp [ascPochhammerDeriv]
    | succ n ih =>
      rw [ascPochhammerDeriv, ascPochhammerDeriv]
      calc
        |ascPochhammerDeriv n x * (x + (n : ℝ)) + (ascPochhammer ℝ n).eval x|
          ≤ |ascPochhammerDeriv n x * (x + (n : ℝ))| + |(ascPochhammer ℝ n).eval x| :=
            abs_add_le _ _
        _ = |ascPochhammerDeriv n x| * |x + (n : ℝ)| + |(ascPochhammer ℝ n).eval x| := by
            rw [abs_mul]
        _ ≤ ascPochhammerDeriv n B * (B + (n : ℝ)) + (ascPochhammer ℝ n).eval B := by
            have hxn : |x + (n : ℝ)| ≤ B + (n : ℝ) := by
              calc
                |x + (n : ℝ)| ≤ |x| + |(n : ℝ)| := abs_add_le x (n : ℝ)
                _ ≤ B + (n : ℝ) := by
                  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
                  linarith
            exact add_le_add
              (mul_le_mul ih hxn (abs_nonneg _) (by
                have := (abs_nonneg (ascPochhammerDeriv n x)).trans ih
                exact this))
              (abs_ascPochhammer_eval_le' n hB hx)
  refine hle.trans ?_
  rw [ascPochhammerDeriv_eq_mul_sum n (fun k _ ↦ by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (ascPochhammer_pos n B hB).le
  calc
    ∑ k ∈ Finset.range n, (B + (k : ℝ))⁻¹
      ≤ ∑ _k ∈ Finset.range n, B⁻¹ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact inv_anti₀ hB (by linarith [Nat.cast_nonneg (α := ℝ) k])
    _ = (n : ℝ) * B⁻¹ := by simp

private lemma summable_pochhammer_ratio_mul_pow
    {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦
      ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval A * (ascPochhammer ℝ n).eval B *
        ((ascPochhammer ℝ n).eval C)⁻¹ * (n : ℝ)) * q ^ n := by
  set u : ℕ → ℝ := fun n ↦
    ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval A * (ascPochhammer ℝ n).eval B *
      ((ascPochhammer ℝ n).eval C)⁻¹ * (n : ℝ)) * q ^ n
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [u, hn]
  · refine summable_of_ratio_test_tendsto_lt_one hq1 ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hAn : (ascPochhammer ℝ n).eval A ≠ 0 := (ascPochhammer_pos n A hA).ne'
      have hBn : (ascPochhammer ℝ n).eval B ≠ 0 := (ascPochhammer_pos n B hB).ne'
      have hCn : (ascPochhammer ℝ n).eval C ≠ 0 := (ascPochhammer_pos n C hC).ne'
      have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hnn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hqn : q ^ n ≠ 0 := pow_ne_zero n hqpos.ne'
      simp only [u, ne_eq, mul_eq_zero, inv_eq_zero, not_or]
      exact ⟨⟨⟨⟨⟨hfn, hAn⟩, hBn⟩, hCn⟩, hnn⟩, hqn⟩
    · have h_ratio :
          ∀ᶠ n : ℕ in Filter.atTop,
            ‖u (n + 1)‖ / ‖u n‖ =
              ((A + (n : ℝ)) / ((n : ℝ) + 1)) * ((B + (n : ℝ)) / (C + (n : ℝ))) *
                (((n : ℝ) + 1) / (n : ℝ)) * q := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hAn : 0 < (ascPochhammer ℝ n).eval A := ascPochhammer_pos n A hA
        have hBn : 0 < (ascPochhammer ℝ n).eval B := ascPochhammer_pos n B hB
        have hCn : 0 < (ascPochhammer ℝ n).eval C := ascPochhammer_pos n C hC
        have hfn : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        have hnn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hun_nonneg : 0 ≤ u n := by
          dsimp only [u]
          positivity
        have hun1_nonneg : 0 ≤ u (n + 1) := by
          dsimp only [u]
          have h1 : 0 ≤ ((n + 1).factorial : ℝ)⁻¹ * (ascPochhammer ℝ (n + 1)).eval A :=
            mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (ascPochhammer_pos _ A hA).le
          have h2 : 0 ≤ ((n + 1).factorial : ℝ)⁻¹ * (ascPochhammer ℝ (n + 1)).eval A *
              (ascPochhammer ℝ (n + 1)).eval B :=
            mul_nonneg h1 (ascPochhammer_pos _ B hB).le
          have h3 : 0 ≤ ((n + 1).factorial : ℝ)⁻¹ * (ascPochhammer ℝ (n + 1)).eval A *
              (ascPochhammer ℝ (n + 1)).eval B * ((ascPochhammer ℝ (n + 1)).eval C)⁻¹ :=
            mul_nonneg h2 (inv_nonneg.mpr (ascPochhammer_pos _ C hC).le)
          have h4 : 0 ≤ ((n + 1).factorial : ℝ)⁻¹ * (ascPochhammer ℝ (n + 1)).eval A *
              (ascPochhammer ℝ (n + 1)).eval B * ((ascPochhammer ℝ (n + 1)).eval C)⁻¹ *
              ((n + 1 : ℕ) : ℝ) :=
            mul_nonneg h3 (Nat.cast_nonneg _)
          exact mul_nonneg h4 (pow_nonneg hqpos.le _)
        rw [Real.norm_of_nonneg hun1_nonneg, Real.norm_of_nonneg hun_nonneg]
        dsimp only [u]
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
          ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
        have hCn' : C + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hn1' : (n : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        field_simp [hAn.ne', hBn.ne', hCn.ne', hfn.ne', hnn.ne', hqpos.ne', hCn', hn1']
      refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm h_ratio) ?_
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (A + (n : ℝ)) / ((n : ℝ) + 1)) Filter.atTop (𝓝 1) := by
        have hrew : (fun n : ℕ ↦ (A + (n : ℝ)) / ((n : ℝ) + 1)) =
            fun n : ℕ ↦ (A + (n : ℝ)) / (1 + (n : ℝ)) := by
          ext n; ring
        rw [hrew]
        simpa using tendsto_add_mul_div_add_mul_atTop_nhds A 1 (1 : ℝ) one_ne_zero
      have h2 : Filter.Tendsto (fun n : ℕ ↦ (B + (n : ℝ)) / (C + (n : ℝ))) Filter.atTop (𝓝 1) := by
        simpa using tendsto_add_mul_div_add_mul_atTop_nhds B C (1 : ℝ) one_ne_zero
      have h3 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (𝓝 1) := by
        have hrew : (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) =
            fun n : ℕ ↦ (1 + (n : ℝ)) / (0 + (n : ℝ)) := by
          ext n; ring
        rw [hrew]
        simpa using tendsto_add_mul_div_add_mul_atTop_nhds 1 0 (1 : ℝ) one_ne_zero
      simpa using ((h1.mul h2).mul h3).mul tendsto_const_nhds

private lemma hasSum_ascPochhammer_mul_harmonic
    {a q : ℝ} (ha : 0 < a) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum
      (fun n : ℕ ↦
        ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a *
          ∑ k ∈ Finset.range n, (a + (k : ℝ))⁻¹) * q ^ n)
      (-Real.log (1 - q) * (1 - q) ^ (-a)) := by
  let g : ℕ → ℝ → ℝ := fun n t ↦ ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval t) * q ^ n
  let g' : ℕ → ℝ → ℝ := fun n t ↦ ((n.factorial : ℝ)⁻¹ * ascPochhammerDeriv n t) * q ^ n
  let B : ℝ := a + 1
  have hB : 0 < B := by linarith
  let u : ℕ → ℝ := fun n ↦
    B⁻¹ * (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval B * (ascPochhammer ℝ n).eval 1 *
      ((ascPochhammer ℝ n).eval 1)⁻¹ * (n : ℝ)) * q ^ n)
  have hu : Summable u :=
    (summable_pochhammer_ratio_mul_pow hB zero_lt_one zero_lt_one hq0 hq1).mul_left B⁻¹
  have hg : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball a 1 → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    exact ((hasDerivAt_ascPochhammer_eval n y).const_mul (n.factorial : ℝ)⁻¹).mul_const (q ^ n)
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball a 1 → ‖g' n y‖ ≤ u n := by
    intro n y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hyB : |y| ≤ B := by
      have := abs_sub_abs_le_abs_sub y a
      have ha_abs : |a| = a := abs_of_pos ha
      linarith
    rw [Real.norm_eq_abs]
    dsimp only [g', u]
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      abs_of_nonneg (pow_nonneg hq0 n), ascPochhammer_eval_one, mul_inv_cancel_right₀ hfac_ne]
    calc
      (n.factorial : ℝ)⁻¹ * |ascPochhammerDeriv n y| * q ^ n
        ≤ (n.factorial : ℝ)⁻¹ * ((ascPochhammer ℝ n).eval B * ((n : ℝ) * B⁻¹)) * q ^ n := by
          gcongr
          exact abs_ascPochhammerDeriv_le n hB hyB
      _ = B⁻¹ * (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval B * (n : ℝ)) * q ^ n) := by
          ring
  have hg0 : Summable fun n ↦ g n a :=
    (hasSum_ascPochhammer_div_factorial_mul_pow a q (by
      rw [abs_of_nonneg hq0]; exact hq1)).summable
  have hderiv_series : HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ, g n t) (∑' n : ℕ, g' n a) a :=
    hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball a 1).isPreconnected hg hg' (Metric.mem_ball_self zero_lt_one) hg0
      (Metric.mem_ball_self zero_lt_one)
  have heq_fn : (fun t : ℝ ↦ ∑' n : ℕ, g n t) = fun t : ℝ ↦ (1 - q) ^ (-t) := by
    ext t
    exact (hasSum_ascPochhammer_div_factorial_mul_pow t q (by
      rw [abs_of_nonneg hq0]; exact hq1)).tsum_eq
  rw [heq_fn] at hderiv_series
  have h1q : 0 < 1 - q := by linarith
  have hderiv_rpow :
      HasDerivAt (fun t : ℝ ↦ (1 - q) ^ (-t)) (-Real.log (1 - q) * (1 - q) ^ (-a)) a := by
    convert (hasDerivAt_neg a).const_rpow h1q using 1
    ring
  have htsum_eq : ∑' n : ℕ, g' n a = -Real.log (1 - q) * (1 - q) ^ (-a) :=
    hderiv_series.unique hderiv_rpow
  have hsummable_g' : Summable fun n ↦ g' n a :=
    .of_norm_bounded hu fun n ↦ hg' n a (Metric.mem_ball_self zero_lt_one)
  have hrew :
      (fun n : ℕ ↦
        ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a *
          ∑ k ∈ Finset.range n, (a + (k : ℝ))⁻¹) * q ^ n) =
      fun n ↦ g' n a := by
    ext n
    dsimp only [g']
    rw [ascPochhammerDeriv_eq_mul_sum n (fun k _ ↦ by positivity)]
    ring
  rw [hrew, ← htsum_eq]
  exact hsummable_g'.hasSum

/-! ### Appendix Proposition 1: diagonal parameter derivative -/

/-- Appendix Proposition 1: differentiating `λ ↦ ₂F₁ λ λ m (r ^ 2)` at
`λ = m` yields `-2 * Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ m`. -/
theorem hasDerivAt_twoF1_diag (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (hr : r ^ 2 < 1) :
    HasDerivAt (fun lam : ℝ ↦ ₂F₁ lam lam (m : ℝ) (r ^ 2))
      (-2 * Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ m) (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 ≤ r ^ 2 := sq_nonneg r
  let g : ℕ → ℝ → ℝ := fun n lam ↦
    ((n.factorial : ℝ)⁻¹ * ((ascPochhammer ℝ n).eval lam) ^ 2 *
      ((ascPochhammer ℝ n).eval (m : ℝ))⁻¹) * (r ^ 2) ^ n
  let g' : ℕ → ℝ → ℝ := fun n lam ↦
    ((n.factorial : ℝ)⁻¹ * (2 * (ascPochhammer ℝ n).eval lam * ascPochhammerDeriv n lam) *
      ((ascPochhammer ℝ n).eval (m : ℝ))⁻¹) * (r ^ 2) ^ n
  let B : ℝ := (m : ℝ) + 1
  have hB : 0 < B := by linarith
  let u : ℕ → ℝ := fun n ↦
    (2 * B⁻¹) * (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval B *
      (ascPochhammer ℝ n).eval B * ((ascPochhammer ℝ n).eval (m : ℝ))⁻¹ * (n : ℝ)) * (r ^ 2) ^ n)
  have hu : Summable u :=
    (summable_pochhammer_ratio_mul_pow hB hB hm_pos hq0 hr).mul_left (2 * B⁻¹)
  have hg : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (m : ℝ) 1 → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    have hsq : HasDerivAt (fun t : ℝ ↦ ((ascPochhammer ℝ n).eval t) ^ 2)
        (2 * (ascPochhammer ℝ n).eval y * ascPochhammerDeriv n y) y := by
      convert (hasDerivAt_ascPochhammer_eval n y).mul (hasDerivAt_ascPochhammer_eval n y) using 1
      · ext t; simp [pow_two]
      · ring
    exact ((hsq.const_mul (n.factorial : ℝ)⁻¹).mul_const
      ((ascPochhammer ℝ n).eval (m : ℝ))⁻¹).mul_const ((r ^ 2) ^ n)
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (m : ℝ) 1 → ‖g' n y‖ ≤ u n := by
    intro n y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hyB : |y| ≤ B := by
      have := abs_sub_abs_le_abs_sub y (m : ℝ)
      have hm_abs : |(m : ℝ)| = (m : ℝ) := abs_of_pos hm_pos
      linarith
    rw [Real.norm_eq_abs]
    dsimp only [g', u]
    have hPm_pos : 0 < (ascPochhammer ℝ n).eval (m : ℝ) := ascPochhammer_pos n (m : ℝ) hm_pos
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (inv_nonneg.mpr hPm_pos.le),
      abs_of_nonneg (pow_nonneg hq0 n)]
    have hmid :
        2 * |(ascPochhammer ℝ n).eval y| * |ascPochhammerDeriv n y| ≤
          2 * (ascPochhammer ℝ n).eval B *
            ((ascPochhammer ℝ n).eval B * ((n : ℝ) * B⁻¹)) := by
      rw [mul_assoc 2, mul_assoc 2]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul (abs_ascPochhammer_eval_le' n hB hyB)
        (abs_ascPochhammerDeriv_le n hB hyB) (abs_nonneg _) (ascPochhammer_pos n B hB).le
    calc
      (n.factorial : ℝ)⁻¹ * (2 * |(ascPochhammer ℝ n).eval y| * |ascPochhammerDeriv n y|) *
          ((ascPochhammer ℝ n).eval (m : ℝ))⁻¹ * (r ^ 2) ^ n
        ≤ (n.factorial : ℝ)⁻¹ *
            (2 * (ascPochhammer ℝ n).eval B *
              ((ascPochhammer ℝ n).eval B * ((n : ℝ) * B⁻¹))) *
            ((ascPochhammer ℝ n).eval (m : ℝ))⁻¹ * (r ^ 2) ^ n := by
          gcongr
      _ = (2 * B⁻¹) * (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval B *
            (ascPochhammer ℝ n).eval B * ((ascPochhammer ℝ n).eval (m : ℝ))⁻¹ * (n : ℝ)) *
            (r ^ 2) ^ n) := by
          ring
  have hg0 : Summable fun n ↦ g n (m : ℝ) := by
    have hrew : (fun n : ℕ ↦ g n (m : ℝ)) =
        fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (m : ℝ)) * (r ^ 2) ^ n := by
      ext n
      dsimp only [g]
      have hPm : (ascPochhammer ℝ n).eval (m : ℝ) ≠ 0 := (ascPochhammer_pos n (m : ℝ) hm_pos).ne'
      rw [pow_two]
      field_simp [hPm]
    rw [hrew]
    exact (hasSum_ascPochhammer_div_factorial_mul_pow (m : ℝ) (r ^ 2) (by
      rw [abs_of_nonneg hq0]; exact hr)).summable
  have hderiv :
      HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ, g n t) (∑' n : ℕ, g' n (m : ℝ)) (m : ℝ) :=
    hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball (m : ℝ) 1).isPreconnected hg hg' (Metric.mem_ball_self zero_lt_one) hg0
      (Metric.mem_ball_self zero_lt_one)
  have hfn : (fun lam : ℝ ↦ ₂F₁ lam lam (m : ℝ) (r ^ 2)) = fun t : ℝ ↦ ∑' n : ℕ, g n t := by
    ext lam
    rw [twoF1_apply_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [g]
    ring
  have hsum_val :
      ∑' n : ℕ, g' n (m : ℝ) = -2 * Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ m := by
    have hrew :
        (fun n : ℕ ↦ g' n (m : ℝ)) =
        fun n : ℕ ↦
          2 * (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (m : ℝ) *
            ∑ k ∈ Finset.range n, ((m : ℝ) + (k : ℝ))⁻¹) * (r ^ 2) ^ n) := by
      ext n
      dsimp only [g']
      have hPm : (ascPochhammer ℝ n).eval (m : ℝ) ≠ 0 := (ascPochhammer_pos n (m : ℝ) hm_pos).ne'
      rw [ascPochhammerDeriv_eq_mul_sum n (fun k _ ↦ by positivity)]
      field_simp [hPm]
    rw [hrew, tsum_mul_left,
      (hasSum_ascPochhammer_mul_harmonic hm_pos hq0 hr).tsum_eq]
    have h1r : 1 - r ^ 2 ≠ 0 := by linarith
    rw [Real.rpow_neg (by linarith : 0 ≤ 1 - r ^ 2), Real.rpow_natCast]
    field_simp [h1r]
  rw [hfn]
  convert hderiv using 1
  exact hsum_val.symm

/-! ### Canonical energy polynomial `P_{d-3}(x)` -/

/-- The canonical Busemann energy polynomial `P_{d-3}(x)` defined in eq. `\label{P_d-3}`:
`P_{d-3}(x) = ∑_{j=1}^{d-2} (1 / j) ∑_{k=1}^j (-1)^k \binom{j}{k} x^k`. -/
noncomputable def canonicalEnergyPoly (d : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (d - 2),
    (1 / (j : ℝ)) * ∑ k ∈ Finset.Icc 1 j, (-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * x ^ k

/-- Equivalent expression `canonicalEnergyPoly d x = ∑_{j=1}^{d-2} ((1 - x)^j - 1) / j`. -/
theorem canonicalEnergyPoly_eq_sum_sub_one (d : ℕ) (x : ℝ) :
    canonicalEnergyPoly d x = ∑ j ∈ Finset.Icc 1 (d - 2), ((1 - x) ^ j - 1) / (j : ℝ) := by
  unfold canonicalEnergyPoly
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbinom :
      (1 - x) ^ j =
        1 + ∑ k ∈ Finset.Icc 1 j, (-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * x ^ k := by
    have h1 : (1 - x) ^ j = (1 + (-x)) ^ j := by ring
    rw [h1, add_pow, Finset.sum_range_succ]
    simp only [one_pow, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    rw [add_comm]
    refine congr_arg (1 + ·) ?_
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < j := Finset.mem_range.mp hk
    have hsub : j - (j - 1 - k) = k + 1 := by omega
    rw [hsub, Nat.choose_symm_of_eq_add (by omega : j = j - 1 - k + (k + 1)),
      add_comm 1 k, ← neg_one_mul, mul_pow]
    ring
  rw [hbinom, add_sub_cancel_left, one_div, inv_mul_eq_div]

/-- Dimension `d = 2` (disc): `canonicalEnergyPoly 2 x = 0`. -/
theorem canonicalEnergyPoly_two (x : ℝ) : canonicalEnergyPoly 2 x = 0 := by
  simp [canonicalEnergyPoly]

/-- Dimension `d = 3` (3-ball): `canonicalEnergyPoly 3 x = -x`. -/
theorem canonicalEnergyPoly_three (x : ℝ) : canonicalEnergyPoly 3 x = -x := by
  rw [canonicalEnergyPoly_eq_sum_sub_one]
  norm_num

/-- Dimension `d = 4` (4-ball): `canonicalEnergyPoly 4 x = -2 * x + x ^ 2 / 2`. -/
theorem canonicalEnergyPoly_four (x : ℝ) : canonicalEnergyPoly 4 x = -2 * x + x ^ 2 / 2 := by
  rw [canonicalEnergyPoly_eq_sum_sub_one]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  norm_num [hIcc]
  ring

/-! ### Appendix Proposition 2: Poincaré parameter derivative -/

/-- Appendix Proposition 2 (exact series identity combining eqs. `\label{derivative_a}` and
`\label{derivative_b}`): derivative of `λ ↦ ₂F₁ λ (λ - (d - 2)/2) (d/2) (r ^ 2)` at `λ = d - 1`. -/
theorem hasDerivAt_twoF1_poincare (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr : r ^ 2 < 1) :
    HasDerivAt
      (fun lam : ℝ ↦ ₂F₁ lam (lam - ((d : ℝ) - 2) / 2) ((d : ℝ) / 2) (r ^ 2))
      (-Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ (d - 1) +
        ∑' n : ℕ,
          ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((d : ℝ) - 1) *
            ∑ k ∈ Finset.range n, ((d : ℝ) / 2 + (k : ℝ))⁻¹) * (r ^ 2) ^ n)
      ((d : ℝ) - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) / 2 := by linarith
  have hq0 : 0 ≤ r ^ 2 := sq_nonneg r
  let shift : ℝ := ((d : ℝ) - 2) / 2
  let g : ℕ → ℝ → ℝ := fun n lam ↦
    ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval lam *
      (ascPochhammer ℝ n).eval (lam - shift) *
      ((ascPochhammer ℝ n).eval ((d : ℝ) / 2))⁻¹) * (r ^ 2) ^ n
  let g' : ℕ → ℝ → ℝ := fun n lam ↦
    ((n.factorial : ℝ)⁻¹ *
      (ascPochhammerDeriv n lam * (ascPochhammer ℝ n).eval (lam - shift) +
        (ascPochhammer ℝ n).eval lam * ascPochhammerDeriv n (lam - shift)) *
      ((ascPochhammer ℝ n).eval ((d : ℝ) / 2))⁻¹) * (r ^ 2) ^ n
  let A : ℝ := (d : ℝ)
  let B : ℝ := (d : ℝ) / 2 + 1
  have hB : 0 < B := by dsimp only [B]; linarith
  let u : ℕ → ℝ := fun n ↦
    (A⁻¹ + B⁻¹) * (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval A *
      (ascPochhammer ℝ n).eval B * ((ascPochhammer ℝ n).eval ((d : ℝ) / 2))⁻¹ * (n : ℝ)) *
      (r ^ 2) ^ n)
  have hu : Summable u :=
    (summable_pochhammer_ratio_mul_pow hd_pos hB hd2_pos hq0 hr).mul_left (A⁻¹ + B⁻¹)
  have hg :
      ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball ((d : ℝ) - 1) 1 → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    have h2 : HasDerivAt (fun t : ℝ ↦ (ascPochhammer ℝ n).eval (t - shift))
        (ascPochhammerDeriv n (y - shift)) y := by
      convert (hasDerivAt_ascPochhammer_eval n (y - shift)).comp y
        ((hasDerivAt_id y).sub_const shift) using 1
      · ext t; simp
      · simp
    have hprod := (hasDerivAt_ascPochhammer_eval n y).mul h2
    convert ((hprod.const_mul (n.factorial : ℝ)⁻¹).mul_const
      ((ascPochhammer ℝ n).eval ((d : ℝ) / 2))⁻¹).mul_const ((r ^ 2) ^ n) using 1
    ext lam
    dsimp only [g]
    simp [mul_assoc]
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball ((d : ℝ) - 1) 1 → ‖g' n y‖ ≤ u n := by
    intro n y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hyA : |y| ≤ A := by
      have := abs_sub_abs_le_abs_sub y ((d : ℝ) - 1)
      have hd1_abs : |(d : ℝ) - 1| = (d : ℝ) - 1 := abs_of_pos hd1_pos
      dsimp only [A]
      linarith
    have hyB : |y - shift| ≤ B := by
      have hcenter : ((d : ℝ) - 1) - shift = (d : ℝ) / 2 := by
        dsimp only [shift]; ring
      have hsub : y - shift = (y - ((d : ℝ) - 1)) + (d : ℝ) / 2 := by linarith
      calc
        |y - shift| ≤ |y - ((d : ℝ) - 1)| + |(d : ℝ) / 2| := by
          rw [hsub]; exact abs_add_le _ _
        _ ≤ 1 + (d : ℝ) / 2 := by
          rw [abs_of_pos hd2_pos]; linarith
        _ = B := by dsimp only [B]; ring
    rw [Real.norm_eq_abs]
    dsimp only [g', u]
    have hPd_pos : 0 < (ascPochhammer ℝ n).eval ((d : ℝ) / 2) :=
      ascPochhammer_pos n ((d : ℝ) / 2) hd2_pos
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      abs_of_nonneg (inv_nonneg.mpr hPd_pos.le),
      abs_of_nonneg (pow_nonneg hq0 n)]
    have hmid :
        |ascPochhammerDeriv n y * (ascPochhammer ℝ n).eval (y - shift) +
          (ascPochhammer ℝ n).eval y * ascPochhammerDeriv n (y - shift)| ≤
        (A⁻¹ + B⁻¹) * ((ascPochhammer ℝ n).eval A * (ascPochhammer ℝ n).eval B * (n : ℝ)) := by
      have hnonneg1 : 0 ≤ (ascPochhammer ℝ n).eval A * ((n : ℝ) * A⁻¹) :=
        mul_nonneg (ascPochhammer_pos n A hd_pos).le
          (mul_nonneg (Nat.cast_nonneg n) (inv_nonneg.mpr hd_pos.le))
      have hnonneg2 : 0 ≤ (ascPochhammer ℝ n).eval A :=
        (ascPochhammer_pos n A hd_pos).le
      calc
        |ascPochhammerDeriv n y * (ascPochhammer ℝ n).eval (y - shift) +
            (ascPochhammer ℝ n).eval y * ascPochhammerDeriv n (y - shift)|
          ≤ |ascPochhammerDeriv n y * (ascPochhammer ℝ n).eval (y - shift)| +
              |(ascPochhammer ℝ n).eval y * ascPochhammerDeriv n (y - shift)| :=
            abs_add_le _ _
        _ = |ascPochhammerDeriv n y| * |(ascPochhammer ℝ n).eval (y - shift)| +
              |(ascPochhammer ℝ n).eval y| * |ascPochhammerDeriv n (y - shift)| := by
            rw [abs_mul, abs_mul]
        _ ≤ ((ascPochhammer ℝ n).eval A * ((n : ℝ) * A⁻¹)) * (ascPochhammer ℝ n).eval B +
              (ascPochhammer ℝ n).eval A * ((ascPochhammer ℝ n).eval B * ((n : ℝ) * B⁻¹)) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul (abs_ascPochhammerDeriv_le n hd_pos hyA)
                (abs_ascPochhammer_eval_le' n hB hyB) (abs_nonneg _) hnonneg1
            · exact mul_le_mul (abs_ascPochhammer_eval_le' n hd_pos hyA)
                (abs_ascPochhammerDeriv_le n hB hyB) (abs_nonneg _) hnonneg2
        _ = (A⁻¹ + B⁻¹) * ((ascPochhammer ℝ n).eval A * (ascPochhammer ℝ n).eval B * (n : ℝ)) := by
            ring
    calc
      (n.factorial : ℝ)⁻¹ *
          |ascPochhammerDeriv n y * (ascPochhammer ℝ n).eval (y - shift) +
            (ascPochhammer ℝ n).eval y * ascPochhammerDeriv n (y - shift)| *
          ((ascPochhammer ℝ n).eval ((d : ℝ) / 2))⁻¹ * (r ^ 2) ^ n
        ≤ (n.factorial : ℝ)⁻¹ *
            ((A⁻¹ + B⁻¹) * ((ascPochhammer ℝ n).eval A * (ascPochhammer ℝ n).eval B * (n : ℝ))) *
            ((ascPochhammer ℝ n).eval ((d : ℝ) / 2))⁻¹ * (r ^ 2) ^ n := by
          gcongr
      _ = (A⁻¹ + B⁻¹) * (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval A *
            (ascPochhammer ℝ n).eval B * ((ascPochhammer ℝ n).eval ((d : ℝ) / 2))⁻¹ * (n : ℝ)) *
            (r ^ 2) ^ n) := by
          ring
  have hg0 : Summable fun n ↦ g n ((d : ℝ) - 1) := by
    have hcenter : ((d : ℝ) - 1) - shift = (d : ℝ) / 2 := by dsimp only [shift]; ring
    have hrew :
        (fun n : ℕ ↦ g n ((d : ℝ) - 1)) =
        fun n : ℕ ↦
          ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((d : ℝ) - 1)) * (r ^ 2) ^ n := by
      ext n
      dsimp only [g]
      rw [hcenter]
      have hPd : (ascPochhammer ℝ n).eval ((d : ℝ) / 2) ≠ 0 :=
        (ascPochhammer_pos n ((d : ℝ) / 2) hd2_pos).ne'
      field_simp [hPd]
    rw [hrew]
    exact (hasSum_ascPochhammer_div_factorial_mul_pow ((d : ℝ) - 1) (r ^ 2) (by
      rw [abs_of_nonneg hq0]; exact hr)).summable
  have hderiv :
      HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ, g n t) (∑' n : ℕ, g' n ((d : ℝ) - 1)) ((d : ℝ) - 1) :=
    hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball ((d : ℝ) - 1) 1).isPreconnected hg hg' (Metric.mem_ball_self zero_lt_one) hg0
      (Metric.mem_ball_self zero_lt_one)
  have hfn :
      (fun lam : ℝ ↦ ₂F₁ lam (lam - ((d : ℝ) - 2) / 2) ((d : ℝ) / 2) (r ^ 2)) =
      fun t : ℝ ↦ ∑' n : ℕ, g n t := by
    ext lam
    rw [twoF1_apply_eq_tsum]
  let termA : ℕ → ℝ := fun n ↦
    ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((d : ℝ) - 1) *
      ∑ k ∈ Finset.range n, (((d : ℝ) - 1) + (k : ℝ))⁻¹) * (r ^ 2) ^ n
  let termB : ℕ → ℝ := fun n ↦
    ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((d : ℝ) - 1) *
      ∑ k ∈ Finset.range n, ((d : ℝ) / 2 + (k : ℝ))⁻¹) * (r ^ 2) ^ n
  have hcenter : ((d : ℝ) - 1) - shift = (d : ℝ) / 2 := by dsimp only [shift]; ring
  have hsplit : (fun n : ℕ ↦ g' n ((d : ℝ) - 1)) = fun n : ℕ ↦ termA n + termB n := by
    ext n
    dsimp only [g', termA, termB]
    rw [hcenter,
      ascPochhammerDeriv_eq_mul_sum n (fun k _ ↦ by positivity),
      ascPochhammerDeriv_eq_mul_sum n (fun k _ ↦ by positivity)]
    have hPd : (ascPochhammer ℝ n).eval ((d : ℝ) / 2) ≠ 0 :=
      (ascPochhammer_pos n ((d : ℝ) / 2) hd2_pos).ne'
    field_simp [hPd]
  have hsumA : Summable termA :=
    (hasSum_ascPochhammer_mul_harmonic hd1_pos hq0 hr).summable
  have hsumB : Summable termB := by
    have hsum_all : Summable fun n ↦ g' n ((d : ℝ) - 1) :=
      .of_norm_bounded hu fun n ↦ hg' n ((d : ℝ) - 1) (Metric.mem_ball_self zero_lt_one)
    rw [hsplit] at hsum_all
    exact (hsum_all.sub hsumA).congr fun n ↦ add_sub_cancel_left _ _
  have htsum_split : ∑' n : ℕ, g' n ((d : ℝ) - 1) = (∑' n : ℕ, termA n) + ∑' n : ℕ, termB n := by
    rw [hsplit]
    exact hsumA.tsum_add hsumB
  have hvalA : ∑' n : ℕ, termA n = -Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ (d - 1) := by
    rw [(hasSum_ascPochhammer_mul_harmonic hd1_pos hq0 hr).tsum_eq]
    have h1r : 1 - r ^ 2 ≠ 0 := by linarith
    have hcast : ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hcast, Real.rpow_neg (by linarith : 0 ≤ 1 - r ^ 2), Real.rpow_natCast]
    field_simp [h1r]
  rw [hfn]
  convert hderiv using 1
  rw [htsum_split, hvalA]

/-- Dimension `d = 2` specialization of Appendix Proposition 2, matching eq. (892) with
`canonicalEnergyPoly 2 (r ^ 2) = 0`. -/
theorem hasDerivAt_twoF1_poincare_two (r : ℝ) (hr : r ^ 2 < 1) :
    HasDerivAt
      (fun lam : ℝ ↦ ₂F₁ lam (lam - ((2 : ℕ) - 2) / 2) ((2 : ℕ) / 2) (r ^ 2))
      (-2 * Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ (2 - 1) +
        canonicalEnergyPoly 2 (r ^ 2) / (1 - r ^ 2) ^ (2 - 1))
      ((2 : ℕ) - 1) := by
  have h := hasDerivAt_twoF1_diag 1 le_rfl r hr
  convert h using 2 <;> norm_num [canonicalEnergyPoly_two]

private lemma two_mul_ascPochhammer_three (n : ℕ) :
    2 * (ascPochhammer ℝ n).eval 3 = ((n + 2).factorial : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hfac : (n + 1 + 2).factorial = (n + 2 + 1) * (n + 2).factorial := by
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.factorial_succ]
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, hfac, Nat.cast_mul]
    push_cast
    ring

/-- Dimension `d = 4` exact closed form for Appendix Proposition 2: the rational correction
term is `(r ^ 2 / 2) / (1 - r ^ 2) ^ 3` (replacing `canonicalEnergyPoly 4 (r ^ 2)`). -/
theorem hasDerivAt_twoF1_poincare_four (r : ℝ) (hr : r ^ 2 < 1) :
    HasDerivAt
      (fun lam : ℝ ↦ ₂F₁ lam (lam - ((4 : ℕ) - 2) / 2) ((4 : ℕ) / 2) (r ^ 2))
      (-2 * Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ 3 + (r ^ 2 / 2) / (1 - r ^ 2) ^ 3)
      ((4 : ℕ) - 1) := by
  have hbase := hasDerivAt_twoF1_poincare 4 (by omega) r hr
  have hq0 : 0 ≤ r ^ 2 := sq_nonneg r
  have h1r : 1 - r ^ 2 ≠ 0 := by linarith
  let t3 : ℕ → ℝ := fun n ↦
    ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval 3 *
      ∑ k ∈ Finset.range n, (3 + (k : ℝ))⁻¹) * (r ^ 2) ^ n
  let p3 : ℕ → ℝ := fun n ↦
    ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval 3) * (r ^ 2) ^ n
  let p2 : ℕ → ℝ := fun n ↦
    ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval 2) * (r ^ 2) ^ n
  have hterm :
      (fun n : ℕ ↦
        ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((4 : ℝ) - 1) *
          ∑ k ∈ Finset.range n, ((4 : ℝ) / 2 + (k : ℝ))⁻¹) * (r ^ 2) ^ n) =
      fun n : ℕ ↦ t3 n + (2⁻¹ * p3 n - 2⁻¹ * p2 n) := by
    ext n
    cases n with
    | zero => simp [t3, p3, p2]
    | succ m =>
      have hharm :
          ∑ k ∈ Finset.range (m + 1), ((4 : ℝ) / 2 + (k : ℝ))⁻¹ =
            (∑ k ∈ Finset.range (m + 1), (3 + (k : ℝ))⁻¹) + 2⁻¹ - ((m : ℝ) + 3)⁻¹ := by
        have h2eq : (4 : ℝ) / 2 = (2 : ℝ) := by norm_num
        simp_rw [h2eq]
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        have hshift :
            ∑ k ∈ Finset.range m, ((2 : ℝ) + ((k + 1 : ℕ) : ℝ))⁻¹ =
              ∑ k ∈ Finset.range m, (3 + (k : ℝ))⁻¹ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          push_cast
          ring
        rw [hshift]
        push_cast
        ring
      have h41 : ((4 : ℝ) - 1) = 3 := by norm_num
      dsimp only [t3, p3, p2]
      rw [h41, hharm]
      have hfac_m1 : ((m + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
      have hP3 : (ascPochhammer ℝ (m + 1)).eval 3 =
          ((m + 1).factorial : ℝ) * (((m : ℝ) + 2) * ((m : ℝ) + 3) / 2) := by
        have h := two_mul_ascPochhammer_three (m + 1)
        have hfac : ((m + 1 + 2).factorial : ℝ) =
            ((m + 1).factorial : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 3) := by
          rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          ring
        linarith
      have hP2 : (ascPochhammer ℝ (m + 1)).eval 2 =
          ((m + 1).factorial : ℝ) * ((m : ℝ) + 2) := by
        have h := factorial_mul_ascPochhammer ℝ 1 (m + 1)
        have h1 : (1 : ℝ) + 1 = 2 := by norm_num
        rw [Nat.factorial_one, Nat.cast_one, one_mul, h1, add_comm 1 (m + 1),
          Nat.factorial_succ] at h
        push_cast at h
        linarith
      rw [hP3, hP2]
      field_simp [hfac_m1, hm3]
      ring
  have hs_t3 : Summable t3 :=
    (hasSum_ascPochhammer_mul_harmonic (by norm_num : (0 : ℝ) < 3) hq0 hr).summable
  have hs_p3 : Summable p3 :=
    (hasSum_ascPochhammer_div_factorial_mul_pow 3 (r ^ 2) (by
      rw [abs_of_nonneg hq0]; exact hr)).summable
  have hs_p2 : Summable p2 :=
    (hasSum_ascPochhammer_div_factorial_mul_pow 2 (r ^ 2) (by
      rw [abs_of_nonneg hq0]; exact hr)).summable
  have htsum_eq :
      ∑' n : ℕ,
        ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((4 : ℝ) - 1) *
          ∑ k ∈ Finset.range n, ((4 : ℝ) / 2 + (k : ℝ))⁻¹) * (r ^ 2) ^ n =
      -Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ 3 + (r ^ 2 / 2) / (1 - r ^ 2) ^ 3 := by
    rw [hterm, hs_t3.tsum_add ((hs_p3.mul_left 2⁻¹).sub (hs_p2.mul_left 2⁻¹)),
      (hs_p3.mul_left 2⁻¹).tsum_sub (hs_p2.mul_left 2⁻¹),
      tsum_mul_left, tsum_mul_left,
      (hasSum_ascPochhammer_mul_harmonic (by norm_num : (0 : ℝ) < 3) hq0 hr).tsum_eq,
      (hasSum_ascPochhammer_div_factorial_mul_pow 3 (r ^ 2) (by
        rw [abs_of_nonneg hq0]; exact hr)).tsum_eq,
      (hasSum_ascPochhammer_div_factorial_mul_pow 2 (r ^ 2) (by
        rw [abs_of_nonneg hq0]; exact hr)).tsum_eq]
    have hnonneg : 0 ≤ 1 - r ^ 2 := by linarith
    have hr3 : (1 - r ^ 2) ^ (-(3 : ℝ)) = ((1 - r ^ 2) ^ 3)⁻¹ := by
      rw [Real.rpow_neg hnonneg]; norm_cast
    have hr2 : (1 - r ^ 2) ^ (-(2 : ℝ)) = ((1 - r ^ 2) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hnonneg]; norm_cast
    rw [hr3, hr2]
    field_simp [h1r]
    ring
  refine hbase.congr_deriv ?_
  simp only [Nat.cast_ofNat] at htsum_eq ⊢
  rw [htsum_eq]
  ring

/-- Counterexample witness at `d = 3, r = 1 / 2`: the closed-form formula stated in Appendix
Proposition 2 (eq. (892)) does not equal the derivative of
`λ ↦ ₂F₁ λ (λ - (3 - 2)/2) (3/2) ((1/2)^2)` at `λ = 3 - 1`. -/
theorem not_hasDerivAt_twoF1_poincare_paper_three :
    ¬ HasDerivAt
      (fun lam : ℝ ↦ ₂F₁ lam (lam - ((3 : ℕ) - 2) / 2) ((3 : ℕ) / 2) ((1 / 2 : ℝ) ^ 2))
      (-2 * Real.log (1 - (1 / 2 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ) ^ 2) ^ (3 - 1) +
        canonicalEnergyPoly 3 ((1 / 2 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ) ^ 2) ^ (3 - 1))
      ((3 : ℕ) - 1) := by
  intro hpaper
  have htrue := hasDerivAt_twoF1_poincare 3 (by omega) (1 / 2 : ℝ) (by norm_num)
  have heq := htrue.unique hpaper
  let f : ℕ → ℝ := fun n ↦
    ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((3 : ℝ) - 1) *
      ∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹) * ((1 / 2 : ℝ) ^ 2) ^ n
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    dsimp only [f]
    have hP : 0 ≤ (ascPochhammer ℝ n).eval ((3 : ℝ) - 1) :=
      (ascPochhammer_pos n _ (by norm_num)).le
    have hS : 0 ≤ ∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹ :=
      Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    positivity
  have hsum_f : Summable f := by
    have hle : ∀ n : ℕ, ‖f n‖ ≤
        ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ n).eval 1 *
          ((ascPochhammer ℝ n).eval 1)⁻¹ * (n : ℝ)) * ((1 / 2 : ℝ) ^ 2) ^ n := by
      intro n
      rw [Real.norm_of_nonneg (hf_nonneg n)]
      dsimp only [f]
      have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [ascPochhammer_eval_one, mul_inv_cancel_right₀ hfac_ne]
      have h31 : ((3 : ℝ) - 1) = 2 := by norm_num
      rw [h31]
      have hharm_le : ∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹ ≤ (n : ℝ) := by
        calc
          ∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹
            ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have : (1 : ℝ) ≤ (3 : ℝ) / 2 + (k : ℝ) := by
                have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                linarith
              exact inv_le_one_of_one_le₀ this
          _ = (n : ℝ) := by simp
      have hP2 : 0 ≤ (ascPochhammer ℝ n).eval 2 := (ascPochhammer_pos n 2 (by norm_num)).le
      gcongr
    exact .of_norm_bounded
      (summable_pochhammer_ratio_mul_pow (by norm_num) zero_lt_one zero_lt_one
        (by norm_num) (by norm_num)) hle
  have hpart_ge : ∑ i ∈ Finset.range 3, f i ≤ ∑' n : ℕ, f n :=
    hsum_f.sum_le_tsum (Finset.range 3) fun n _ ↦ hf_nonneg n
  have hsum3 : ∑ i ∈ Finset.range 3, f i = 8 / 15 := by
    simp only [f, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one]
  have hlog_bound : -Real.log (3 / 4) ≤ 1 / 3 := by
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    have h43 : -Real.log (3 / 4) = Real.log (4 / 3) := by
      rw [← Real.log_inv]
      norm_num
    linarith
  have hlog_nonpos : Real.log (3 / 4) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  rw [canonicalEnergyPoly_three] at heq
  have h3 : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
  rw [h3] at heq
  dsimp only [f] at hpart_ge hsum3
  norm_num at heq hpart_ge hsum3
  linarith

/-! ### Exact closed-form evaluation for all even dimensions `d = 2 * m` (`m ≥ 1`) -/

/-- Exact rational-numerator polynomial `P^{\mathrm{even}}_m(x)` for even dimensions `d = 2 * m`
(`m ≥ 1`) in Appendix Proposition 2. It agrees with `canonicalEnergyPoly 2 x = 0` at `m = 1`
(`d = 2`) and equals `x / 2` at `m = 2` (`d = 4`), whereas `canonicalEnergyPoly (2 * m) x`
differs for `m ≥ 2`. -/
noncomputable def poincareEvenPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc m (2 * m - 2),
    ∑ r ∈ Finset.range (2 * m - 1 - j),
      (((2 * m - 2 - j).factorial * (j + r - 1).factorial : ℕ) : ℝ) /
        ((r.factorial * (2 * m - 2).factorial : ℕ) : ℝ) *
        (1 - (1 - x) ^ (2 * m - 1 - j - r))

/-- At `m = 1` (`d = 2`), `poincareEvenPoly 1 x = 0`. -/
theorem poincareEvenPoly_one (x : ℝ) : poincareEvenPoly 1 x = 0 := by
  simp [poincareEvenPoly]

/-- At `m = 2` (`d = 4`), `poincareEvenPoly 2 x = x / 2`. -/
theorem poincareEvenPoly_two (x : ℝ) : poincareEvenPoly 2 x = x / 2 := by
  have hIcc : Finset.Icc 2 2 = {2} := by decide
  norm_num [poincareEvenPoly, hIcc]
  ring

private lemma ascPochhammer_eval_add_nat (a r : ℕ) (x : ℝ) :
    (ascPochhammer ℝ a).eval x * (ascPochhammer ℝ r).eval (x + (a : ℕ)) =
      (ascPochhammer ℝ (a + r)).eval x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, ← add_assoc, ascPochhammer_succ_eval]
    push_cast; ring

private lemma ascPochhammer_succ_left_eval (k : ℕ) (x : ℝ) :
    (ascPochhammer ℝ (k + 1)).eval x = x * (ascPochhammer ℝ k).eval (x + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval]; push_cast; ring

private lemma ascPochhammer_eval_add_one (k : ℕ) (y : ℝ) :
    (ascPochhammer ℝ k).eval (y + 1) =
      ∑ r ∈ Finset.range (k + 1),
        (Nat.choose k r : ℝ) * ((k - r).factorial : ℝ) * (ascPochhammer ℝ r).eval y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Finset.sum_mul]
    have hsplit :
        (∑ r ∈ Finset.range (k + 1),
          (Nat.choose k r : ℝ) * ((k - r).factorial : ℝ) *
            (ascPochhammer ℝ r).eval y * (y + 1 + (k : ℝ))) =
        (∑ r ∈ Finset.range (k + 1),
          (Nat.choose k r : ℝ) * (((k + 1) - (r + 1)).factorial : ℝ) *
            (ascPochhammer ℝ (r + 1)).eval y) +
        (∑ r ∈ Finset.range (k + 1),
          (Nat.choose k r : ℝ) * ((k + 1 - r).factorial : ℝ) *
            (ascPochhammer ℝ r).eval y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hy : y + 1 + (k : ℝ) = (y + (r : ℝ)) + ((k + 1 - r : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : r ≤ k + 1), Nat.cast_add, Nat.cast_one]; ring
      have hfac : ((k - r).factorial : ℝ) * ((k + 1 - r : ℕ) : ℝ) =
          ((k + 1 - r).factorial : ℝ) := by
        rw [show k + 1 - r = (k - r) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]; ring
      rw [hy, mul_add, ascPochhammer_succ_eval, Nat.succ_sub_succ_eq_sub, ← hfac]; ring
    have hmid :
        (∑ r ∈ Finset.range k,
          (Nat.choose k r : ℝ) * (((k + 1) - (r + 1)).factorial : ℝ) *
            (ascPochhammer ℝ (r + 1)).eval y) +
        (∑ r ∈ Finset.range k,
          (Nat.choose k (r + 1) : ℝ) * ((k + 1 - (r + 1)).factorial : ℝ) *
            (ascPochhammer ℝ (r + 1)).eval y) =
        ∑ r ∈ Finset.range k,
          (Nat.choose (k + 1) (r + 1) : ℝ) * ((k + 1 - (r + 1)).factorial : ℝ) *
            (ascPochhammer ℝ (r + 1)).eval y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, Nat.choose_zero_right]
    linear_combination hmid

private lemma factorial_mul_ascPochhammer_comm (a n : ℕ) (ha : 1 ≤ a) :
    ((a - 1).factorial : ℝ) * (ascPochhammer ℝ n).eval (a : ℝ) =
      (n.factorial : ℝ) * (ascPochhammer ℝ (a - 1)).eval ((n + 1 : ℕ) : ℝ) := by
  have h1 := factorial_mul_ascPochhammer ℝ (a - 1) n
  have h2 := factorial_mul_ascPochhammer ℝ n (a - 1)
  have ha1 : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by rw [Nat.cast_sub ha, Nat.cast_one]; ring
  rw [ha1, show a - 1 + n = n + (a - 1) by omega] at h1
  rw [Nat.cast_add_one]
  linarith

private lemma ascPochhammer_div_factorial_div_add
    {m j : ℕ} (hm : 1 ≤ m) (hjm : m ≤ j) (hj2 : j ≤ 2 * m - 2) (n : ℕ) :
    ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((2 * m : ℝ) - 1)) / ((j : ℝ) + (n : ℝ)) =
      ∑ r ∈ Finset.range (2 * m - 1 - j),
        (((2 * m - 2 - j).factorial * (j + r - 1).factorial : ℕ) : ℝ) /
          ((r.factorial * (2 * m - 2).factorial : ℕ) : ℝ) *
          ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((j + r : ℕ) : ℝ)) := by
  have hm2 : 2 ≤ m := by omega
  have hj1 : 1 ≤ j := by omega
  have h2m1_eq : ((2 * m : ℝ) - 1) = ((2 * m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac2m2 : ((2 * m - 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m - 2))
  have hcomm_lhs := factorial_mul_ascPochhammer_comm (2 * m - 1) n (by omega)
  rw [show 2 * m - 1 - 1 = 2 * m - 2 by omega] at hcomm_lhs
  have h_lhs :
      (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((2 * m : ℝ) - 1) =
        ((2 * m - 2).factorial : ℝ)⁻¹ * (ascPochhammer ℝ (2 * m - 2)).eval ((n + 1 : ℕ) : ℝ) := by
    rw [h2m1_eq]; field_simp [hfn, hfac2m2]; linarith
  rw [show 2 * m - 1 - j = (2 * m - 2 - j) + 1 by omega, h_lhs]
  have hmul_poly := ascPochhammer_eval_add_nat (j - 1) (1 + (2 * m - 2 - j)) ((n + 1 : ℕ) : ℝ)
  rw [show j - 1 + (1 + (2 * m - 2 - j)) = 2 * m - 2 by omega] at hmul_poly
  have hshift_jn : ((n + 1 : ℕ) : ℝ) + ((j - 1 : ℕ) : ℝ) = (j : ℝ) + (n : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hj1, Nat.cast_one]; ring
  rw [hshift_jn, add_comm 1 (2 * m - 2 - j), ascPochhammer_succ_left_eval] at hmul_poly
  have hjn_ne : (j : ℝ) + (n : ℝ) ≠ 0 := by positivity
  rw [← hmul_poly, ascPochhammer_eval_add_one (2 * m - 2 - j) ((j : ℝ) + (n : ℝ))]
  field_simp [hjn_ne, hfac2m2]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ 2 * m - 2 - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hcomm_jr := factorial_mul_ascPochhammer_comm (j + r) n (by omega)
  have hmul_r := ascPochhammer_eval_add_nat (j - 1) r ((n + 1 : ℕ) : ℝ)
  rw [show j - 1 + r = j + r - 1 by omega, hshift_jn] at hmul_r
  have hchoose_id :
      (Nat.choose (2 * m - 2 - j) r : ℝ) * (r.factorial : ℝ) *
        (((2 * m - 2 - j) - r).factorial : ℝ) = ((2 * m - 2 - j).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrk
  have hfr : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hfjr : ((j + r - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + r - 1))
  rw [Nat.cast_mul, Nat.cast_mul]
  field_simp [hfac2m2, hfr, hfjr, hfn]
  have hrearr :
      (ascPochhammer ℝ (j - 1)).eval ((n + 1 : ℕ) : ℝ) *
          (Nat.choose (2 * m - 2 - j) r : ℝ) * (((2 * m - 2 - j) - r).factorial : ℝ) *
          (ascPochhammer ℝ r).eval ((j : ℝ) + (n : ℝ)) * (r.factorial : ℝ) * (n.factorial : ℝ) =
        ((ascPochhammer ℝ (j - 1)).eval ((n + 1 : ℕ) : ℝ) *
            (ascPochhammer ℝ r).eval ((j : ℝ) + (n : ℝ))) *
          ((Nat.choose (2 * m - 2 - j) r : ℝ) * (r.factorial : ℝ) *
            (((2 * m - 2 - j) - r).factorial : ℝ)) * (n.factorial : ℝ) := by ring
  rw [hrearr, hmul_r, hchoose_id]
  linear_combination -(((2 * m - 2 - j).factorial : ℝ) * hcomm_jr)

private lemma sum_Icc_sub_succ (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b + 1) :
    ∑ j ∈ Finset.Icc a b, (f j - f (j + 1)) = f a - f (b + 1) := by
  induction b with
  | zero => rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hab with rfl | rfl <;> simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega : a ≤ b + 1), ih (by omega)]; ring

private lemma harmonic_diff_even (m n : ℕ) (hm : 1 ≤ m) :
    (∑ k ∈ Finset.range n, ((m : ℝ) + (k : ℝ))⁻¹) -
        (∑ k ∈ Finset.range n, (((2 * m : ℝ) - 1) + (k : ℝ))⁻¹) =
      ∑ j ∈ Finset.Icc m (2 * m - 2), ((j : ℝ)⁻¹ - ((j : ℝ) + (n : ℝ))⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h_split :
        (∑ j ∈ Finset.Icc m (2 * m - 2), ((j : ℝ)⁻¹ - ((j : ℝ) + ((n + 1 : ℕ) : ℝ))⁻¹)) =
        (∑ j ∈ Finset.Icc m (2 * m - 2), ((j : ℝ)⁻¹ - ((j : ℝ) + (n : ℝ))⁻¹)) +
          ∑ j ∈ Finset.Icc m (2 * m - 2),
            (((j : ℝ) + (n : ℝ))⁻¹ - ((j : ℝ) + ((n + 1 : ℕ) : ℝ))⁻¹) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h_tel := sum_Icc_sub_succ (fun j : ℕ ↦ ((j : ℝ) + (n : ℝ))⁻¹) m (2 * m - 2) (by omega)
    simp only [Nat.cast_add_one] at h_split h_tel ⊢
    have h_fn : (fun j : ℕ ↦ ((j : ℝ) + (n : ℝ))⁻¹ - ((j : ℝ) + 1 + (n : ℝ))⁻¹) =
        fun j : ℕ ↦ ((j : ℝ) + (n : ℝ))⁻¹ - ((j : ℝ) + ((n : ℝ) + 1))⁻¹ := by
      ext j; ring_nf
    rw [h_fn] at h_tel
    have h2m_cast : (((2 * m - 2 : ℕ) : ℝ) + 1 + (n : ℝ)) = (((2 * m : ℝ) - 1) + (n : ℝ)) := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [h_split, h_tel, h2m_cast]; linarith

/-- Exact closed form of Appendix Proposition 2 for ALL even dimensions `d = 2 * m` (`m ≥ 1`):
`∂/∂λ ₂F₁(λ, λ - (2m - 2)/2; 2m/2; r^2)|_{λ = 2m - 1} =
  -2 log(1 - r^2) / (1 - r^2)^{2m - 1} + poincareEvenPoly m (r^2) / (1 - r^2)^{2m - 1}`. -/
theorem hasDerivAt_twoF1_poincare_even (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (hr : r ^ 2 < 1) :
    HasDerivAt
      (fun lam : ℝ ↦
        ₂F₁ lam (lam - ((2 * m : ℕ) - 2 : ℝ) / 2) ((2 * m : ℕ) / 2 : ℝ) (r ^ 2))
      (-2 * Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ (2 * m - 1) +
        poincareEvenPoly m (r ^ 2) / (1 - r ^ 2) ^ (2 * m - 1))
      ((2 * m : ℕ) - 1 : ℝ) := by
  have hbase := hasDerivAt_twoF1_poincare (2 * m) (by omega) r hr
  have hq0 : 0 ≤ r ^ 2 := sq_nonneg r
  have h1r : 1 - r ^ 2 ≠ 0 := by linarith
  have h1r_nonneg : 0 ≤ 1 - r ^ 2 := by linarith
  have h2m1_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
    linarith
  let mainTerm : ℕ → ℝ := fun n ↦
    ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (((2 * m : ℕ) : ℝ) - 1) *
      ∑ k ∈ Finset.range n, ((((2 * m : ℕ) : ℝ) - 1) + (k : ℝ))⁻¹) * (r ^ 2) ^ n
  let corrTerm : ℕ → ℝ := fun n ↦
    ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (((2 * m : ℕ) : ℝ) - 1) *
      ∑ j ∈ Finset.Icc m (2 * m - 2), ((j : ℝ)⁻¹ - ((j : ℝ) + (n : ℝ))⁻¹)) * (r ^ 2) ^ n
  have hterm_eq :
      (fun n : ℕ ↦
        ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (((2 * m : ℕ) : ℝ) - 1) *
          ∑ k ∈ Finset.range n, (((2 * m : ℕ) : ℝ) / 2 + (k : ℝ))⁻¹) * (r ^ 2) ^ n) =
      fun n ↦ mainTerm n + corrTerm n := by
    ext n; dsimp only [mainTerm, corrTerm]
    rw [show ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) by rw [Nat.cast_mul, Nat.cast_ofNat]; ring]
    have hdiff := harmonic_diff_even m n hm
    have hsum_eq :
        ∑ k ∈ Finset.range n, ((m : ℝ) + (k : ℝ))⁻¹ =
          (∑ k ∈ Finset.range n, ((((2 * m : ℕ) : ℝ) - 1) + (k : ℝ))⁻¹) +
            ∑ j ∈ Finset.Icc m (2 * m - 2), ((j : ℝ)⁻¹ - ((j : ℝ) + (n : ℝ))⁻¹) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
    rw [hsum_eq]; ring
  have hs_main : Summable mainTerm :=
    (hasSum_ascPochhammer_mul_harmonic h2m1_pos hq0 hr).summable
  have hs_corr :
      HasSum corrTerm (poincareEvenPoly m (r ^ 2) / (1 - r ^ 2) ^ (2 * m - 1)) := by
    have h_rew_corr :
        corrTerm = fun n : ℕ ↦
          ∑ j ∈ Finset.Icc m (2 * m - 2),
            ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (((2 * m : ℕ) : ℝ) - 1) *
              ((j : ℝ)⁻¹ - ((j : ℝ) + (n : ℝ))⁻¹)) * (r ^ 2) ^ n := by
      ext n; dsimp only [corrTerm]; rw [Finset.mul_sum, Finset.sum_mul]
    rw [h_rew_corr, poincareEvenPoly, Finset.sum_div]
    refine hasSum_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    let c : ℕ → ℝ := fun r_idx ↦
      (((2 * m - 2 - j).factorial * (j + r_idx - 1).factorial : ℕ) : ℝ) /
        ((r_idx.factorial * (2 * m - 2).factorial : ℕ) : ℝ)
    have hj_inv_eq : (j : ℝ)⁻¹ = ∑ r_idx ∈ Finset.range (2 * m - 1 - j), c r_idx := by
      have h0 := ascPochhammer_div_factorial_div_add hm hj.1 hj.2 0
      simpa [c] using h0
    have h_rew :
        (fun n : ℕ ↦
          ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (((2 * m : ℕ) : ℝ) - 1) *
            ((j : ℝ)⁻¹ - ((j : ℝ) + (n : ℝ))⁻¹)) * (r ^ 2) ^ n) =
        fun n : ℕ ↦
          ∑ r_idx ∈ Finset.range (2 * m - 1 - j),
            c r_idx *
              ((((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((2 * m : ℝ) - 1)) * (r ^ 2) ^ n) -
                (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((j + r_idx : ℕ) : ℝ)) *
                  (r ^ 2) ^ n)) := by
      ext n
      have hdiv := ascPochhammer_div_factorial_div_add hm hj.1 hj.2 n
      rw [Nat.cast_mul, Nat.cast_ofNat,
        show ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((2 * m : ℝ) - 1) *
            ((j : ℝ)⁻¹ - ((j : ℝ) + (n : ℝ))⁻¹)) * (r ^ 2) ^ n =
          ((j : ℝ)⁻¹ * ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((2 * m : ℝ) - 1)) -
            ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((2 * m : ℝ) - 1)) /
              ((j : ℝ) + (n : ℝ))) * (r ^ 2) ^ n by rw [div_eq_mul_inv]; ring,
        hj_inv_eq, hdiv, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r_idx _ ↦ by dsimp only [c]; ring
    rw [h_rew, Finset.sum_div]
    refine hasSum_sum fun r_idx hr_idx ↦ ?_
    have hr_lt : r_idx < 2 * m - 1 - j := Finset.mem_range.mp hr_idx
    have h_base_sum := hasSum_ascPochhammer_div_factorial_mul_pow
      ((2 * m : ℝ) - 1) (r ^ 2) (by rw [abs_of_nonneg hq0]; exact hr)
    have h_jr_sum := hasSum_ascPochhammer_div_factorial_mul_pow
      ((j + r_idx : ℕ) : ℝ) (r ^ 2) (by rw [abs_of_nonneg hq0]; exact hr)
    convert (h_base_sum.sub h_jr_sum).mul_left (c r_idx) using 1
    have hcast : ((2 * m : ℝ) - 1) = ((2 * m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast, Real.rpow_neg h1r_nonneg, Real.rpow_natCast,
      Real.rpow_neg h1r_nonneg, Real.rpow_natCast]
    have hpow_split : (1 - r ^ 2) ^ (2 * m - 1) =
        (1 - r ^ 2) ^ (j + r_idx) * (1 - r ^ 2) ^ (2 * m - 1 - j - r_idx) := by
      rw [← pow_add]; congr 1; omega
    have hp1 : (1 - r ^ 2) ^ (j + r_idx) ≠ 0 := pow_ne_zero _ h1r
    have hp2 : (1 - r ^ 2) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ h1r
    rw [hpow_split] at hp2 ⊢; dsimp only [c]; field_simp [hp1, hp2]
  refine hbase.congr_deriv ?_
  rw [hterm_eq, hs_main.tsum_add hs_corr.summable, hs_corr.tsum_eq,
    (hasSum_ascPochhammer_mul_harmonic h2m1_pos hq0 hr).tsum_eq]
  have hcast : (((2 * m : ℕ) : ℝ) - 1) = ((2 * m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_one]
  rw [hcast, Real.rpow_neg h1r_nonneg, Real.rpow_natCast]
  have hp : (1 - r ^ 2) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ h1r
  field_simp [hp]; ring

/-! ### Exact closed-form evaluation for odd dimension `d = 3` -/

private lemma summable_odd_pow_div {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦ x ^ (2 * n + 1) / (2 * (n : ℝ) + 1) := by
  have hq : x ^ 2 < 1 := by nlinarith [abs_nonneg x, sq_abs x]
  refine .of_norm_bounded (summable_geometric_of_lt_one (sq_nonneg x) hq) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1)]
  have hpow : |x| ^ (2 * n + 1) ≤ (x ^ 2) ^ n := by
    rw [pow_succ, pow_mul, sq_abs]
    nlinarith [hx.le, pow_nonneg (sq_nonneg x) n]
  calc
    |x ^ (2 * n + 1)| / (2 * (n : ℝ) + 1)
      = |x| ^ (2 * n + 1) / (2 * (n : ℝ) + 1) := by rw [abs_pow]
    _ ≤ (x ^ 2) ^ n / 1 :=
        div_le_div₀ (by positivity) hpow zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
    _ = (x ^ 2) ^ n := div_one _

private noncomputable def oddPowLogSeries (y : ℝ) : ℝ :=
  ∑' n : ℕ, y ^ (2 * n + 1) / (2 * (n : ℝ) + 1)

private lemma hasSum_odd_pow_div_eq_half_log {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ (2 * n + 1) / (2 * (n : ℝ) + 1))
      ((1 / 2) * Real.log ((1 + x) / (1 - x))) := by
  let R : ℝ := (|x| + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith [abs_nonneg x]
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hxR : x ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; dsimp only [R]; linarith
  have h0R : (0 : ℝ) ∈ Metric.ball (0 : ℝ) R := Metric.mem_ball_self hR0
  let g : ℝ → ℝ := fun y ↦ (1 / 2) * Real.log ((1 + y) / (1 - y))
  have hu : Summable fun n : ℕ ↦ (R ^ 2) ^ n :=
    summable_geometric_of_lt_one (sq_nonneg R) (by nlinarith)
  have hf_deriv :
      ∀ y ∈ Metric.ball (0 : ℝ) R, HasDerivAt oddPowLogSeries (1 - y ^ 2)⁻¹ y := by
    intro y hy
    have hy_lt : |y| < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hterm :
        ∀ (n : ℕ) (z : ℝ), z ∈ Metric.ball (0 : ℝ) R →
          HasDerivAt (fun t : ℝ ↦ t ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) (z ^ (2 * n)) z := by
      intro n z _
      convert (hasDerivAt_pow (2 * n + 1) z).div_const (2 * (n : ℝ) + 1) using 1
      have hne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hne]
    have hbound :
        ∀ (n : ℕ) (z : ℝ), z ∈ Metric.ball (0 : ℝ) R → ‖z ^ (2 * n)‖ ≤ (R ^ 2) ^ n := by
      intro n z hz
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
      rw [Real.norm_eq_abs, abs_pow, pow_mul, sq_abs]
      exact pow_le_pow_left₀ (sq_nonneg z) (by nlinarith [abs_nonneg z, sq_abs z]) n
    have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball (0 : ℝ) R).isPreconnected hterm hbound h0R
      (summable_odd_pow_div (by rw [abs_zero]; exact zero_lt_one)) hy
    have hy1 : |y| < 1 := hy_lt.trans hR1
    have hgeom : ∑' n : ℕ, y ^ (2 * n) = (1 - y ^ 2)⁻¹ := by
      have hrew : (fun n : ℕ ↦ y ^ (2 * n)) = fun n : ℕ ↦ (y ^ 2) ^ n := by ext n; rw [pow_mul]
      rw [hrew, tsum_geometric_of_lt_one (sq_nonneg y) (by nlinarith [abs_nonneg y, sq_abs y])]
    rwa [hgeom] at hd
  have hg_deriv :
      ∀ y ∈ Metric.ball (0 : ℝ) R, HasDerivAt g (1 - y ^ 2)⁻¹ y := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    have hy_abs := abs_lt.mp (hy.trans hR1)
    have h1py : 0 < 1 + y := by linarith
    have h1my : 0 < 1 - y := by linarith
    have hq_d :
        HasDerivAt (fun t : ℝ ↦ (1 + t) / (1 - t))
          ((1 * (1 - y) - (1 + y) * (-1)) / (1 - y) ^ 2) y :=
      ((hasDerivAt_id y).const_add 1).div ((hasDerivAt_id y).const_sub 1) h1my.ne'
    have hlog_d :
        HasDerivAt g
          ((1 / 2) * (((1 * (1 - y) - (1 + y) * (-1)) / (1 - y) ^ 2) / ((1 + y) / (1 - y)))) y :=
      (hq_d.log (div_ne_zero h1py.ne' h1my.ne')).const_mul (1 / 2 : ℝ)
    convert hlog_d using 1
    have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith
    field_simp [h1my.ne', h1py.ne', h1y2]; ring
  have heq_on : Set.EqOn oddPowLogSeries g (Metric.ball (0 : ℝ) R) :=
    Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℝ) R).isPreconnected
      (fun y hy ↦ (hf_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hg_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by rw [(hf_deriv y hy).deriv, (hg_deriv y hy).deriv])
      h0R (by simp [oddPowLogSeries, g])
  have hval := heq_on hxR
  dsimp only [oddPowLogSeries, g] at hval
  exact hval ▸ (summable_odd_pow_div hx).hasSum

private noncomputable def poincareThreeAuxSeries (x : ℝ) : ℝ :=
  ∑' n : ℕ, (∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹) * x ^ (2 * n + 2)

private lemma sum_three_half_inv_le (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹ ∧
      ∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹ ≤ (n : ℝ) := by
  refine ⟨Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]), ?_⟩
  calc
    ∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹
      ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    _ = (n : ℝ) := by simp

private lemma summable_poincareThreeAux {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹) * x ^ (2 * n + 2) := by
  have hq : x ^ 2 < 1 := by nlinarith [abs_nonneg x, sq_abs x]
  have hdom : Summable fun n : ℕ ↦ (n : ℝ) * (x ^ 2) ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by
      rw [Real.norm_of_nonneg (sq_nonneg x)]; exact hq)
  refine .of_norm_bounded hdom fun n ↦ ?_
  obtain ⟨hh0, hh1⟩ := sum_three_half_inv_le n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hh0, abs_pow, pow_add, pow_mul, sq_abs]
  have hx2_le : x ^ 2 ≤ 1 := hq.le
  calc
    (∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹) * ((x ^ 2) ^ n * x ^ 2)
      ≤ (n : ℝ) * ((x ^ 2) ^ n * 1) := by gcongr
    _ = (n : ℝ) * (x ^ 2) ^ n := by ring

private lemma poincareThreeAuxSeries_eq {x : ℝ} (hx : |x| < 1) :
    poincareThreeAuxSeries x =
      (x * Real.log ((1 + x) / (1 - x)) - 2 * x ^ 2) / (1 - x ^ 2) := by
  let h : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹
  have hs0 : Summable fun n : ℕ ↦ h n * x ^ (2 * n + 2) := summable_poincareThreeAux hx
  have hs_shift : Summable fun n : ℕ ↦ h (n + 1) * x ^ (2 * (n + 1) + 2) :=
    hs0.comp_injective (add_left_injective 1)
  have hs1 : Summable fun n : ℕ ↦ h n * x ^ (2 * (n + 1) + 2) := by
    have hrew : (fun n : ℕ ↦ h n * x ^ (2 * (n + 1) + 2)) =
        fun n : ℕ ↦ x ^ 2 * (h n * x ^ (2 * n + 2)) := by
      ext n; rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by omega, pow_add]; ring
    rw [hrew]; exact hs0.mul_left (x ^ 2)
  have hshift0 :
      (∑' n : ℕ, h n * x ^ (2 * n + 2)) = ∑' n : ℕ, h (n + 1) * x ^ (2 * (n + 1) + 2) := by
    rw [hs0.tsum_eq_zero_add]; simp [h]
  have hx2F : x ^ 2 * poincareThreeAuxSeries x = ∑' n : ℕ, h n * x ^ (2 * (n + 1) + 2) := by
    dsimp only [poincareThreeAuxSeries, h]; rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by
      rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by omega, pow_add]; ring
  have hF0 : poincareThreeAuxSeries x = ∑' n : ℕ, h (n + 1) * x ^ (2 * (n + 1) + 2) := by
    dsimp only [poincareThreeAuxSeries, h]; exact hshift0
  have hdiff_sum :
      (1 - x ^ 2) * poincareThreeAuxSeries x =
        ∑' n : ℕ, (h (n + 1) - h n) * x ^ (2 * (n + 1) + 2) := by
    rw [sub_mul, one_mul, hx2F, hF0, ← hs_shift.tsum_sub hs1]
    exact tsum_congr fun n ↦ by ring
  have hodd_sum := hasSum_odd_pow_div_eq_half_log hx
  have hodd_tail :
      (∑' n : ℕ, x ^ (2 * (n + 1) + 1) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) =
        (1 / 2) * Real.log ((1 + x) / (1 - x)) - x := by
    have h0 := hodd_sum.tsum_eq
    rw [hodd_sum.summable.tsum_eq_zero_add] at h0
    simp only [mul_zero, zero_add, pow_one, Nat.cast_zero, div_one] at h0; linarith
  have h_ident :
      (∑' n : ℕ, (h (n + 1) - h n) * x ^ (2 * (n + 1) + 2)) =
        2 * x * (∑' n : ℕ, x ^ (2 * (n + 1) + 1) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [h]
    rw [Finset.sum_range_succ, add_sub_cancel_left,
      show 2 * (n + 1) + 2 = (2 * (n + 1) + 1) + 1 by omega, pow_succ]
    have hne : 2 * ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [show (3 : ℝ) / 2 + (n : ℝ) = (2 * ((n + 1 : ℕ) : ℝ) + 1) / 2 by push_cast; ring]
    field_simp [hne]
  have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [abs_nonneg x, sq_abs x]
  rw [eq_div_iff h1x2, mul_comm, hdiff_sum, h_ident, hodd_tail]; ring

private lemma hasDerivAt_poincareThreeAuxSeries {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt poincareThreeAuxSeries
      (∑' n : ℕ,
        (2 * (n : ℝ) + 2) * (∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹) *
          r ^ (2 * n + 1)) r := by
  let R : ℝ := (r + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hrR : r ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hr0.le]; dsimp only [R]; linarith
  let g : ℕ → ℝ → ℝ := fun n y ↦
    (∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹) * y ^ (2 * n + 2)
  let g' : ℕ → ℝ → ℝ := fun n y ↦
    (2 * (n : ℝ) + 2) * (∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹) * y ^ (2 * n + 1)
  let u : ℕ → ℝ := fun n ↦ (2 * (n : ℝ) + 2) * (n : ℝ) * (R ^ 2) ^ n
  have hu : Summable u := by
    have h1 : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * (R ^ 2) ^ n := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 2 (by
        rw [Real.norm_of_nonneg (sq_nonneg R)]; nlinarith)
    have h2 : Summable fun n : ℕ ↦ (n : ℝ) * (R ^ 2) ^ n := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by
        rw [Real.norm_of_nonneg (sq_nonneg R)]; nlinarith)
    exact ((h1.mul_left 2).add (h2.mul_left 2)).congr fun n ↦ by dsimp only [u]; ring
  have hg : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    dsimp only [g, g']
    convert (hasDerivAt_pow (2 * n + 2) y).const_mul
      (∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹) using 1
    push_cast; ring
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R → ‖g' n y‖ ≤ u n := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    obtain ⟨hh0, hh1⟩ := sum_three_half_inv_le n
    dsimp only [g', u]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 2),
      abs_of_nonneg hh0, abs_pow, pow_succ, pow_mul, sq_abs]
    have hy_le : |y| ≤ 1 := (hy.trans hR1).le
    have hy2_le : y ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
    calc
      (2 * (n : ℝ) + 2) * (∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹) *
          ((y ^ 2) ^ n * |y|)
        ≤ (2 * (n : ℝ) + 2) * (n : ℝ) * ((R ^ 2) ^ n * 1) := by gcongr
      _ = (2 * (n : ℝ) + 2) * (n : ℝ) * (R ^ 2) ^ n := by ring
  have hfn : poincareThreeAuxSeries = fun y : ℝ ↦ ∑' n : ℕ, g n y := rfl
  rw [hfn]
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hg hg' hrR
    (summable_poincareThreeAux (by rw [abs_of_pos hr0]; exact hr1)) hrR

/-- Dimension `d = 3` (`3`-ball) exact closed form for Appendix Proposition 2: for `0 < r < 1`,
the derivative of `λ ↦ ₂F₁ λ (λ - 1 / 2) (3 / 2) (r ^ 2)` at `λ = 2` equals
`-Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ 2 +
  ((1 + r ^ 2) * Real.log ((1 + r) / (1 - r)) / (2 * r) - 1) / (1 - r ^ 2) ^ 2`. -/
theorem hasDerivAt_twoF1_poincare_three {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt
      (fun lam : ℝ ↦ ₂F₁ lam (lam - 1 / 2) (3 / 2) (r ^ 2))
      (-Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ 2 +
        ((1 + r ^ 2) * Real.log ((1 + r) / (1 - r)) / (2 * r) - 1) / (1 - r ^ 2) ^ 2)
      (2 : ℝ) := by
  have hbase := hasDerivAt_twoF1_poincare 3 (by omega) r (by nlinarith)
  norm_num at hbase
  have hF_deriv := hasDerivAt_poincareThreeAuxSeries hr0 hr1
  let g : ℝ → ℝ := fun x ↦ (x * Real.log ((1 + x) / (1 - x)) - 2 * x ^ 2) / (1 - x ^ 2)
  have hFg_ev : poincareThreeAuxSeries =ᶠ[𝓝 r] g := by
    filter_upwards [Metric.ball_mem_nhds r (by linarith : 0 < 1 - r)] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hx_abs : |x| < 1 := by
      have := abs_sub_abs_le_abs_sub x r; rw [abs_of_pos hr0] at this; linarith
    exact poincareThreeAuxSeries_eq hx_abs
  have hg_deriv :
      HasDerivAt g
        (((1 + r ^ 2) * Real.log ((1 + r) / (1 - r)) - 2 * r) / (1 - r ^ 2) ^ 2) r := by
    have h1pr : 0 < 1 + r := by linarith
    have h1mr : 0 < 1 - r := by linarith
    have h1r2_ne : 1 - r ^ 2 ≠ 0 := by nlinarith
    have hq_d :=
      ((hasDerivAt_id r).const_add 1).div ((hasDerivAt_id r).const_sub 1) h1mr.ne'
    have h2r2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (2 * (2 * r)) r := by
      convert (hasDerivAt_pow 2 r).const_mul 2 using 1; norm_num
    have hnum_d :=
      ((hasDerivAt_id r).mul (hq_d.log (div_ne_zero h1pr.ne' h1mr.ne'))).sub h2r2
    have hden_d : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
      convert (hasDerivAt_pow 2 r).const_sub 1 using 1; ring
    have hgeq :
        g = ((id * fun y ↦ Real.log (((fun x : ℝ ↦ 1 + id x) / fun x : ℝ ↦ 1 - id x) y)) -
          fun x : ℝ ↦ 2 * x ^ 2) / fun x : ℝ ↦ 1 - x ^ 2 := by ext x; simp [g]
    rw [hgeq]
    convert hnum_d.div hden_d h1r2_ne using 1
    simp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
    field_simp [h1mr.ne', h1pr.ne', h1r2_ne]; ring
  have heq_deriv := (hF_deriv.congr_of_eventuallyEq hFg_ev.symm).unique hg_deriv
  set S : ℝ := ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((3 : ℝ) - 1) *
    ∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹) * (r ^ 2) ^ n
  have hfactor : (∑' n : ℕ, (2 * (n : ℝ) + 2) *
      (∑ k ∈ Finset.range n, ((3 : ℝ) / 2 + (k : ℝ))⁻¹) * r ^ (2 * n + 1)) = (2 * r) * S := by
    dsimp only [S]; rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hP2 : (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((3 : ℝ) - 1) = (n : ℝ) + 1 := by
      have hfac_id := factorial_mul_ascPochhammer ℝ 1 n
      rw [Nat.factorial_one, Nat.cast_one, one_mul, add_comm 1 n, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add_one] at hfac_id
      have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [show ((3 : ℝ) - 1) = (1 + 1 : ℝ) by norm_num, hfac_id]; field_simp [hfn]
    rw [hP2, pow_succ, pow_mul]; ring
  rw [hfactor] at heq_deriv
  have hseries_val :
      S = ((1 + r ^ 2) * Real.log ((1 + r) / (1 - r)) / (2 * r) - 1) / (1 - r ^ 2) ^ 2 := by
    apply mul_left_cancel₀ (show (2 * r) ≠ 0 by positivity)
    rw [heq_deriv]; field_simp [hr0.ne', (show 1 - r ^ 2 ≠ 0 by nlinarith)]
  refine hbase.congr_deriv ?_
  dsimp only [S] at hseries_val
  norm_num at hseries_val
  rw [hseries_val]

end Papers.arxiv_2609_20410
