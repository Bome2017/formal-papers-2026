module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2611_12688.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Papers.arxiv_2611_12688.CoeffBounds
import Papers.arxiv_2611_12688.SecondSolution
import Papers.arxiv_2611_12688.Wronskian

/-!
# Numerical Example Coefficients, Singularity, and Joint Bounds (§11.1–§11.3)

Model coefficients `exampleACoeff` / `exampleBCoeff` for `\eqref{exampleUeq}`, singularity and
Darboux $O(q^{2n} n^{-3/2})$ asymptotics for `dCoeff`, and explicit $q = 1/2$ bounds for
`dCoeff`, `betaCoeff`, and `alphaCoeff` supporting `NumericalExample`.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter Metric Set
open scoped BigOperators Real Topology

private lemma sum_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [← one_div, le_div_iff₀ h1r]
  have hmul : (∑ k ∈ Finset.range n, r ^ k) * (1 - r) = 1 - r ^ n := by
    linear_combination -mul_geom_sum r n
  rw [hmul]
  linarith [pow_nonneg hr0 n]

/-! ### §11.1 Model Coefficients and Equation `\eqref{exampleUeq}` -/

section ModelEquation

/-- Taylor coefficients $a_m = (-1)^m \binom{1/2}{m}$ of $a(z) = (1 - z)^{1/2}$. -/
noncomputable def exampleACoeff (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * Ring.choose (1 / 2 : ℂ) m

/-- Defining formula for `exampleACoeff`. -/
theorem exampleACoeff_def (m : ℕ) :
    exampleACoeff m = (-1 : ℂ) ^ m * Ring.choose (1 / 2 : ℂ) m := by
  unfold exampleACoeff; rfl

/-- Taylor coefficients $b_m = (-1/2)^m \binom{1/3}{m}$ of $b(z) = (1 - z/2)^{1/3}$. -/
noncomputable def exampleBCoeff (m : ℕ) : ℂ :=
  (-1 / 2 : ℂ) ^ m * Ring.choose (1 / 3 : ℂ) m

/-- Defining formula for `exampleBCoeff`. -/
theorem exampleBCoeff_def (m : ℕ) :
    exampleBCoeff m = (-1 / 2 : ℂ) ^ m * Ring.choose (1 / 3 : ℂ) m := by
  unfold exampleBCoeff; rfl

@[simp]
theorem exampleACoeff_zero : exampleACoeff 0 = 1 := by
  rw [exampleACoeff_def, pow_zero, one_mul, Ring.choose_zero_right]

@[simp]
theorem exampleBCoeff_zero : exampleBCoeff 0 = 1 := by
  rw [exampleBCoeff_def, pow_zero, one_mul, Ring.choose_zero_right]

private lemma ring_choose_succ_eq {R : Type*} [Field R] [CharZero R] (α : R) (m : ℕ) :
    Ring.choose α (m + 1) = Ring.choose α m * ((α - (m : R)) / ((m : R) + 1)) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, Nat.factorial_succ, Nat.cast_mul, mul_inv,
    smul_eq_mul, smul_eq_mul, Nat.cast_succ]
  have hm : ((m : R) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  ring

/-- One-step recurrence for `exampleACoeff`. -/
theorem exampleACoeff_succ (m : ℕ) :
    exampleACoeff (m + 1) =
      exampleACoeff m * ((((m : ℂ) - 1 / 2)) / ((m : ℂ) + 1)) := by
  rw [exampleACoeff_def, exampleACoeff_def, pow_succ, ring_choose_succ_eq]
  ring

/-- One-step recurrence for `exampleBCoeff`. -/
theorem exampleBCoeff_succ (m : ℕ) :
    exampleBCoeff (m + 1) =
      exampleBCoeff m * ((((m : ℂ) - 1 / 3)) / (2 * ((m : ℂ) + 1))) := by
  rw [exampleBCoeff_def, exampleBCoeff_def, pow_succ, ring_choose_succ_eq]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Product representation of `exampleACoeff`. -/
theorem exampleACoeff_eq_prod (m : ℕ) :
    exampleACoeff m =
      (∏ k ∈ Finset.range m, ((1 / 2 : ℂ) - (k : ℂ)) / ((k : ℂ) + 1)) * (-1 : ℂ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [exampleACoeff_succ, ih, Finset.prod_range_succ, pow_succ]
    ring

/-- Product representation of `exampleBCoeff`. -/
theorem exampleBCoeff_eq_prod (m : ℕ) :
    exampleBCoeff m =
      (∏ k ∈ Finset.range m, ((1 / 3 : ℂ) - (k : ℂ)) / ((k : ℂ) + 1)) * (-1 / 2 : ℂ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfrac : (((m : ℂ) - 1 / 3) / (2 * ((m : ℂ) + 1))) =
        (((1 / 3 : ℂ) - (m : ℂ)) / ((m : ℂ) + 1)) * (-1 / 2 : ℂ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [exampleBCoeff_succ, ih, hfrac, Finset.prod_range_succ, pow_succ]
    ring

private lemma real_choose_unit_interval_norm_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (m : ℕ) : ‖Ring.choose (α : ℂ) m‖ ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ring_choose_succ_eq, norm_mul, norm_div]
    have hnum : ‖(α : ℂ) - (m : ℂ)‖ ≤ (m : ℝ) + 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      cases m with
      | zero => simpa [abs_of_nonneg hα0] using hα1.trans (by norm_num)
      | succ k =>
        have hnonpos : α - ((k + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
        rw [abs_of_nonpos hnonpos]
        push_cast; linarith
    have hden : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hratio : ‖(α : ℂ) - (m : ℂ)‖ / ‖((m : ℂ) + 1)‖ ≤ 1 := by
      rw [hden]
      exact (div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr hnum
    calc ‖Ring.choose (α : ℂ) m‖ * (‖(α : ℂ) - (m : ℂ)‖ / ‖((m : ℂ) + 1)‖)
        ≤ 1 * 1 := mul_le_mul ih hratio (by positivity) zero_le_one
      _ = 1 := one_mul 1

/-- Sharp bound $\|a_m\| \le 1^m$. -/
theorem norm_exampleACoeff_le (m : ℕ) : ‖exampleACoeff m‖ ≤ (1 : ℝ) ^ m := by
  rw [exampleACoeff_def, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
  exact real_choose_unit_interval_norm_le (by norm_num) (by norm_num) m

/-- Sharp decay bound $\|a_m\| \le \frac{1}{2} m^{-3/2}$ for $m \ge 1$. -/
theorem norm_exampleACoeff_le_rpow {m : ℕ} (hm : 1 ≤ m) :
    ‖exampleACoeff m‖ ≤ (1 / 2 : ℝ) * (m : ℝ) ^ (-3 / 2 : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero =>
    rw [zero_add,
      show exampleACoeff 1 = -1 / 2 by rw [exampleACoeff_succ, exampleACoeff_zero]; norm_num]
    norm_num
  | succ k ih =>
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hrec : ‖exampleACoeff (k + 2)‖ =
        ‖exampleACoeff (k + 1)‖ * ((((k + 1 : ℕ) : ℝ) - 1 / 2) / (((k + 1 : ℕ) : ℝ) + 1)) := by
      rw [exampleACoeff_succ, norm_mul, norm_div,
        show (((k + 1 : ℕ) : ℂ) - 1 / 2) = (((((k + 1 : ℕ) : ℝ) - 1 / 2 : ℝ) : ℂ)) by
          push_cast; ring,
        show (((k + 1 : ℕ) : ℂ) + 1) = (((((k + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ)) by push_cast; ring,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by push_cast; linarith),
        Real.norm_of_nonneg (by positivity)]
    have hnonneg : 0 ≤ (((k + 1 : ℕ) : ℝ) - 1 / 2) / (((k + 1 : ℕ) : ℝ) + 1) := by
      have : (1 / 2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        linarith
      exact div_nonneg (sub_nonneg.mpr this) (by positivity)
    have hstep : (((k + 1 : ℕ) : ℝ) - 1 / 2) / (((k + 1 : ℕ) : ℝ) + 1) ≤
        (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [show ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        ← Real.rpow_le_rpow_iff hnonneg (by positivity) (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * 2 = (3 : ℝ) by norm_num,
        Real.rpow_two, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hm1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)]
    have hrpow_mul : (((k + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) *
        ((((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) =
        ((k + 2 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [Real.div_rpow hk_pos.le (by positivity), show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
        Real.rpow_neg hk_pos.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))]
      field_simp [(Real.rpow_pos_of_pos hk_pos _).ne']
    exact hrec.symm ▸ (mul_le_mul ih hstep hnonneg (by positivity)).trans_eq
      (by rw [mul_assoc, hrpow_mul])

/-- Sharp bound $\|b_m\| \le (1 / 2)^m$. -/
theorem norm_exampleBCoeff_le (m : ℕ) : ‖exampleBCoeff m‖ ≤ (1 / 2 : ℝ) ^ m := by
  rw [exampleBCoeff_def, norm_mul, norm_pow,
    show ‖(-1 / 2 : ℂ)‖ = 1 / 2 by
      rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs]; norm_num,
    show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl]
  exact mul_le_of_le_one_right (by positivity)
    (real_choose_unit_interval_norm_le (α := 1 / 3) (by norm_num) (by norm_num) m)

/-- Sharper bound $\|b_{m+1}\| \le \frac{1}{6} (1 / 2)^m$ for $m \ge 0$. -/
theorem norm_exampleBCoeff_succ_le (m : ℕ) :
    ‖exampleBCoeff (m + 1)‖ ≤ (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero =>
    have h1 : exampleBCoeff 1 = -1 / 6 := by
      rw [exampleBCoeff_succ, exampleBCoeff_zero]; norm_num
    rw [zero_add, h1]; norm_num
  | succ m ih =>
    rw [exampleBCoeff_succ, norm_mul, norm_div]
    have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 / 3 := by push_cast; linarith
    have hnum : ‖(((m + 1 : ℕ) : ℂ) - 1 / 3)‖ = ((m + 1 : ℕ) : ℝ) - 1 / 3 := by
      rw [show (((m + 1 : ℕ) : ℂ) - 1 / 3) = (((((m + 1 : ℕ) : ℝ) - 1 / 3 : ℝ) : ℂ)) by
        push_cast; ring, Complex.norm_real, Real.norm_of_nonneg hpos]
    have hden : ‖(2 : ℂ) * (((m + 1 : ℕ) : ℂ) + 1)‖ = 2 * (((m + 1 : ℕ) : ℝ) + 1) := by
      rw [show (2 : ℂ) * (((m + 1 : ℕ) : ℂ) + 1) =
          (((2 * (((m + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ)) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hratio : (((m + 1 : ℕ) : ℝ) - 1 / 3) / (2 * (((m + 1 : ℕ) : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      push_cast; linarith
    calc ‖exampleBCoeff (m + 1)‖ *
          (‖(((m + 1 : ℕ) : ℂ) - 1 / 3)‖ / ‖(2 : ℂ) * (((m + 1 : ℕ) : ℂ) + 1)‖)
        ≤ ((1 / 6 : ℝ) * (1 / 2 : ℝ) ^ m) * (1 / 2) := by
          rw [hnum, hden]
          exact mul_le_mul ih hratio (div_nonneg hpos (by positivity)) (by positivity)
      _ = (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

/-- Power-series identity $\sum_{m=0}^\infty a_m z^m = (1 - z)^{1/2}$ for $\|z\| < 1$. -/
theorem hasSum_exampleACoeff {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ exampleACoeff m * z ^ m) ((1 - z) ^ (1 / 2 : ℂ)) := by
  have hball : -z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_neg, ← ENNReal.ofReal_one,
      ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hz
  have hs := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℂ))).hasSum hball
  rw [zero_add, ← sub_eq_add_neg] at hs
  refine hs.congr_fun fun m ↦ ?_
  simp only [binomialSeries_apply, smul_eq_mul, exampleACoeff_def, List.prod_ofFn,
    Finset.prod_const, Finset.card_fin, neg_eq_neg_one_mul z, mul_pow]
  ring

/-- `tsum` form of `hasSum_exampleACoeff`. -/
theorem tsum_exampleACoeff_eq {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' m : ℕ, exampleACoeff m * z ^ m = (1 - z) ^ (1 / 2 : ℂ) :=
  (hasSum_exampleACoeff hz).tsum_eq

/-- Power-series identity $\sum_{m=0}^\infty b_m z^m = (1 - z/2)^{1/3}$ for $\|z\| < 2$. -/
theorem hasSum_exampleBCoeff {z : ℂ} (hz : ‖z‖ < 2) :
    HasSum (fun m : ℕ ↦ exampleBCoeff m * z ^ m) ((1 - z / 2) ^ (1 / 3 : ℂ)) := by
  have hball : -(z / 2) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_neg, ← ENNReal.ofReal_one,
      ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff zero_lt_one, norm_div,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  have hs := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (1 / 3 : ℂ))).hasSum hball
  rw [zero_add, ← sub_eq_add_neg] at hs
  refine hs.congr_fun fun m ↦ ?_
  simp only [binomialSeries_apply, smul_eq_mul, exampleBCoeff_def, List.prod_ofFn,
    Finset.prod_const, Finset.card_fin, show -(z / 2) = (-1 / 2 : ℂ) * z by ring, mul_pow]
  ring

/-- `tsum` form of `hasSum_exampleBCoeff`. -/
theorem tsum_exampleBCoeff_eq {z : ℂ} (hz : ‖z‖ < 2) :
    ∑' m : ℕ, exampleBCoeff m * z ^ m = (1 - z / 2) ^ (1 / 3 : ℂ) :=
  (hasSum_exampleBCoeff hz).tsum_eq

/-- Real specialization $(1 - x)^{1/2}$ on $(-1, 1)$. -/
theorem tsum_exampleACoeff_ofReal {x : ℝ} (hx : |x| < 1) :
    ∑' m : ℕ, exampleACoeff m * (x : ℂ) ^ m = (((1 - x : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [tsum_exampleACoeff_eq (by simpa [Complex.norm_real, Real.norm_eq_abs] using hx)]
  have hnn : 0 ≤ 1 - x := by linarith [(abs_lt.mp hx).2]
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hnn]

/-- Real specialization $(1 - x/2)^{1/3}$ on $(-2, 2)$. -/
theorem tsum_exampleBCoeff_ofReal {x : ℝ} (hx : |x| < 2) :
    ∑' m : ℕ, exampleBCoeff m * (x : ℂ) ^ m = (((1 - x / 2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
  rw [tsum_exampleBCoeff_eq (by simpa [Complex.norm_real, Real.norm_eq_abs] using hx)]
  have hnn : 0 ≤ 1 - x / 2 := by linarith [(abs_lt.mp hx).2]
  rw [show (1 : ℂ) - (x : ℂ) / 2 = ((1 - x / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hnn]

/-- For $0 < q < 1$ and $\|z\| < 1$, `uSol (q : ℂ) exampleACoeff exampleBCoeff` satisfies
`\eqref{exampleUeq}`:
$$u(zq^{-2}) - (1 - z)^{1/2} u(zq^{-1}) - q z (1 - z/2)^{1/3} u(z) = 0.$$ -/
theorem uSol_example_satisfies_exampleUeq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : ‖z‖ < 1) :
    uSol (q : ℂ) exampleACoeff exampleBCoeff (z * (q : ℂ)⁻¹ ^ 2) -
      (1 - z) ^ (1 / 2 : ℂ) * uSol (q : ℂ) exampleACoeff exampleBCoeff (z * (q : ℂ)⁻¹) -
      (q : ℂ) * z * (1 - z / 2) ^ (1 / 3 : ℂ) *
        uSol (q : ℂ) exampleACoeff exampleBCoeff z = 0 := by
  have hmax : (max (1 : ℝ) (1 / 2 : ℝ))⁻¹ = 1 := by norm_num
  have h := uSol_satisfies_uequation (A := 1) (B := 1 / 2) hq0 hq1 one_pos (by norm_num)
    exampleACoeff_zero norm_exampleACoeff_le norm_exampleBCoeff_le (by rwa [hmax])
  dsimp only at h
  rwa [tsum_exampleACoeff_eq hz, tsum_exampleBCoeff_eq (hz.trans (by norm_num))] at h

end ModelEquation

/-! ### §11.2 Singularity at $z = q^{-2} = 4$ and Darboux Asymptotics of $d_n$ -/

section SingularityAndAsymptotics

/-- Analyticity of `uSol (q : ℂ) exampleACoeff exampleBCoeff` on `Metric.ball 0 (q ^ (-2 : ℤ))`
(for $q = 1/2$, this is the open disk `Metric.ball 0 4`). -/
theorem analyticOnNhd_uSol_example {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    AnalyticOnNhd ℂ (uSol (q : ℂ) exampleACoeff exampleBCoeff)
      (Metric.ball (0 : ℂ) (q ^ (-2 : ℤ))) := by
  have h := analyticOnNhd_uSol (A := 1) (B := 1 / 2) hq0 hq1 one_pos (by norm_num)
    norm_exampleACoeff_le norm_exampleBCoeff_le
  rwa [show (max (1 : ℝ) (1 / 2 : ℝ) * q ^ 2)⁻¹ = q ^ (-2 : ℤ) by
    rw [max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), one_mul, zpow_neg]; norm_cast] at h

/-- At $q = 1/2$, $d_1 = 0$. -/
theorem dCoeff_example_half_one :
    dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff 1 = 0 := by
  rw [dCoeff_succ, Finset.sum_range_one]
  have ha1 : exampleACoeff 1 = -1 / 2 := by
    rw [exampleACoeff_succ, exampleACoeff_zero]; norm_num
  simp only [Nat.cast_zero, neg_zero, zpow_zero, dCoeff_zero]
  rw [ha1]
  norm_num

/-- At $q = 1/2$, $\|d_n\| \le 4^{-n}$ for all $n \in \mathbb{N}$. -/
theorem norm_dCoeff_example_half_le (n : ℕ) :
    ‖dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff n‖ ≤ (1 / 4 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp [dCoeff_zero]
    · rw [dCoeff_example_half_one, norm_zero]; positivity
    · have h1q_lb : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) - (1 / 2 : ℂ) ^ (n + 2)‖ := by
        have hp : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 :=
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 2 ≤ n + 2)).trans_eq
            (by norm_num)
        rw [show (1 : ℂ) - (1 / 2 : ℂ) ^ (n + 2) =
            ((1 - (1 / 2 : ℝ) ^ (n + 2) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      have hpref : ‖(1 / 2 : ℂ) ^ (2 * (n + 2)) / (1 - (1 / 2 : ℂ) ^ (n + 2))‖ ≤
          (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (n + 2) := by
        rw [norm_div, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
          show (1 / 2 : ℝ) ^ (2 * (n + 2)) = (1 / 4 : ℝ) ^ (n + 2) by rw [pow_mul]; norm_num]
        exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) h1q_lb).trans_eq (by ring)
      have hterm_bd : ∀ k ∈ Finset.range (n + 2),
          ‖(1 / 2 : ℂ) ^ (-(k : ℤ)) * dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff k *
            (exampleACoeff (n + 2 - k) + (1 / 2 : ℂ) ^ (k + 1) * exampleBCoeff (n + 1 - k))‖ ≤
          if k = 1 then 0 else (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := fun k hk ↦ by
        split_ifs with hk1
        · subst hk1; rw [dCoeff_example_half_one, mul_zero, zero_mul, norm_zero]
        · have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hq_k : ‖(1 / 2 : ℂ) ^ (-(k : ℤ))‖ = (2 : ℝ) ^ k := by
            rw [norm_zpow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, zpow_neg, zpow_natCast,
              ← inv_pow]; norm_num
          have hab_le : ‖exampleACoeff (n + 2 - k) +
              (1 / 2 : ℂ) ^ (k + 1) * exampleBCoeff (n + 1 - k)‖ ≤ 1 / 2 := by
            by_cases hkn : k = n + 1
            · subst hkn
              have ha1 : exampleACoeff 1 = -1 / 2 := by
                rw [exampleACoeff_succ, exampleACoeff_zero]; norm_num
              rw [Nat.sub_self, exampleBCoeff_zero, mul_one,
                show n + 2 - (n + 1) = 1 by omega, ha1]
              have hle : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 :=
                (pow_le_pow_of_le_one (by positivity) (by norm_num)
                  (by omega : 2 ≤ n + 2)).trans_eq (by norm_num)
              rw [show (-1 / 2 : ℂ) + (1 / 2 : ℂ) ^ (n + 1 + 1) =
                  ((-(1 / 2 - (1 / 2 : ℝ) ^ (n + 2)) : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
              linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 2)]
            · have ha_le : ‖exampleACoeff (n + 2 - k)‖ ≤ 1 / 4 := by
                have h2 := norm_exampleACoeff_le_rpow (m := n + 2 - k) (by omega)
                have hrpow : ((n + 2 - k : ℕ) : ℝ) ^ (-3 / 2 : ℝ) ≤ (2 : ℝ) ^ (-3 / 2 : ℝ) :=
                  Real.rpow_le_rpow_of_nonpos (by norm_num)
                    (by exact_mod_cast (by omega : 2 ≤ n + 2 - k)) (by norm_num)
                have h2lt : (2 : ℝ) ^ (-3 / 2 : ℝ) ≤ 1 / 2 := by
                  rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg zero_le_two,
                    inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos zero_lt_two _)]
                  calc (1 : ℝ) ≤ 1 / 2 * (2 : ℝ) ^ (1 : ℝ) := by norm_num
                    _ ≤ 1 / 2 * (2 : ℝ) ^ (3 / 2 : ℝ) :=
                        mul_le_mul_of_nonneg_left
                          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
                          (by norm_num)
                linarith [h2.trans (mul_le_mul_of_nonneg_left (hrpow.trans h2lt) (by norm_num))]
              have hb_le : ‖(1 / 2 : ℂ) ^ (k + 1) * exampleBCoeff (n + 1 - k)‖ ≤ 1 / 4 := by
                rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
                have hpb : (1 / 2 : ℝ) ^ (n + 1 - k) ≤ 1 / 2 :=
                  (pow_le_pow_of_le_one (by positivity) (by norm_num)
                    (by omega : 1 ≤ n + 1 - k)).trans_eq (pow_one _)
                have hpq : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 :=
                  (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)).trans_eq
                    (pow_one _)
                exact (mul_le_mul hpq ((norm_exampleBCoeff_le _).trans hpb) (norm_nonneg _)
                  (by norm_num)).trans_eq (by norm_num)
              exact (norm_add_le _ _).trans (by linarith)
          rw [norm_mul, norm_mul, hq_k]
          calc (2 : ℝ) ^ k * ‖dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff k‖ *
                ‖exampleACoeff (n + 2 - k) +
                  (1 / 2 : ℂ) ^ (k + 1) * exampleBCoeff (n + 1 - k)‖
              ≤ (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k * (1 / 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (ih k (Nat.lt_succ_of_le hk_le))
                  (by positivity)) hab_le (norm_nonneg _) (by positivity)
            _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
                rw [← mul_pow, show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num]; ring
      have hgeo : ∑ k ∈ Finset.range (n + 2),
          (if k = 1 then (0 : ℝ) else (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) ≤ 3 / 4 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∑ x ∈ Finset.range n,
            (if x + 1 + 1 = 1 then (0 : ℝ) else (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (x + 1 + 1)) ≤
            1 / 4 := by
          calc ∑ x ∈ Finset.range n,
                (if x + 1 + 1 = 1 then (0 : ℝ) else (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (x + 1 + 1))
              = (1 / 8 : ℝ) * ∑ x ∈ Finset.range n, (1 / 2 : ℝ) ^ x := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
                  show x + 1 + 1 = x + 2 by omega, pow_add]; ring
            _ ≤ (1 / 8 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_left
                  (sum_geom_le (by norm_num) (by norm_num) n) (by norm_num)
            _ = 1 / 4 := by norm_num
        norm_num at *; linarith
      rw [dCoeff_succ, norm_mul]
      exact (mul_le_mul hpref ((norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_bd).trans hgeo))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- At $q = 1/2$, $\mathrm{Re}(u(2)) \ge 1/2$ and in particular $u(2) \ne 0$. -/
theorem uSol_example_half_two_ne_zero :
    1 / 2 ≤ (uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff 2).re ∧
      uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff 2 ≠ 0 := by
  have hs_norm : Summable fun n : ℕ ↦
      ‖dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff n * (2 : ℂ) ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))
    rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc ‖dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff n‖ * 2 ^ n
        ≤ (1 / 4 : ℝ) ^ n * 2 ^ n :=
          mul_le_mul_of_nonneg_right (norm_dCoeff_example_half_le n) (by positivity)
      _ = (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have hs := hs_norm.of_norm
  have hs1 : Summable fun n : ℕ ↦
      dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (n + 1) * (2 : ℂ) ^ (n + 1) :=
    hs.comp_injective Nat.succ_injective
  have hsplit : uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff 2 =
      1 + ∑' n : ℕ,
        dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (n + 2) * (2 : ℂ) ^ (n + 2) := by
    rw [uSol_def, hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add, dCoeff_zero, dCoeff_example_half_one]
    simp
  have hs_tail_norm : Summable fun n : ℕ ↦
      ‖dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (n + 2) * (2 : ℂ) ^ (n + 2)‖ :=
    hs_norm.comp_injective (fun _ _ h ↦ by omega)
  have htail : ‖∑' n : ℕ,
      dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (n + 2) * (2 : ℂ) ^ (n + 2)‖ ≤ 1 / 2 := by
    calc ‖∑' n : ℕ, dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (n + 2) * (2 : ℂ) ^ (n + 2)‖
        ≤ ∑' n : ℕ,
            ‖dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (n + 2) * (2 : ℂ) ^ (n + 2)‖ :=
          norm_tsum_le_tsum_norm hs_tail_norm
      _ ≤ ∑' n : ℕ, ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) := by
          refine hs_tail_norm.tsum_le_tsum (fun n ↦ ?_)
            ((summable_geometric_of_lt_one (by positivity)
              (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 4))
          rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
          calc ‖dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (n + 2)‖ * 2 ^ (n + 2)
              ≤ (1 / 4 : ℝ) ^ (n + 2) * 2 ^ (n + 2) :=
                mul_le_mul_of_nonneg_right (norm_dCoeff_example_half_le (n + 2)) (by positivity)
            _ = (1 / 2 : ℝ) ^ (n + 2) := by rw [← mul_pow]; norm_num
            _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by rw [pow_add]; ring
      _ = 1 / 2 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
  have hre : 1 / 2 ≤ (uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff 2).re := by
    rw [hsplit, Complex.add_re, Complex.one_re]
    have h1 := (Complex.abs_re_le_norm _).trans htail
    linarith [(abs_le.mp h1).1]
  refine ⟨hre, fun h0 ↦ ?_⟩
  rw [h0, Complex.zero_re] at hre
  linarith

/-- No function `U : ℂ → ℂ` agreeing with `uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff` on
`Metric.ball 0 4` can be differentiable at `4 : ℂ`, confirming that $z = q^{-2} = 4$ is a true
singularity on the boundary of analyticity (L1101–1104). -/
theorem not_differentiableAt_extension_uSol_example_four {U : ℂ → ℂ}
    (hU_eq : Set.EqOn U (uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff) (Metric.ball (0 : ℂ) 4)) :
    ¬ DifferentiableAt ℂ U 4 := by
  intro hU4
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hu_an : AnalyticOnNhd ℂ (uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff)
      (Metric.ball (0 : ℂ) 4) := by
    have hq_sq : ((1 / 2 : ℝ) ^ (-2 : ℤ)) = 4 := by norm_num
    have hu' := analyticOnNhd_uSol_example hq0 hq1
    rwa [hq_sq, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl] at hu'
  have hU_an : AnalyticOnNhd ℂ U (Metric.ball (0 : ℂ) 4) := fun w hw ↦
    (hu_an w hw).congr (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw)
      fun _ hx ↦ (hU_eq hx).symm)
  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 4 := by norm_num [Metric.mem_ball]
  have h2_mem : (2 : ℂ) ∈ Metric.ball (0 : ℂ) 4 := by norm_num [Metric.mem_ball]
  have hU1 : DifferentiableAt ℂ U 1 := (hU_an 1 h1_mem).differentiableAt
  have hU2 : DifferentiableAt ℂ U 2 := (hU_an 2 h2_mem).differentiableAt
  have hU2_ne : U 2 ≠ 0 := by rw [hU_eq h2_mem]; exact uSol_example_half_two_ne_zero.2
  let g : ℂ → ℂ := fun w ↦ U (4 * w) - (1 / 2 : ℂ) * w * (1 - w / 2) ^ (1 / 3 : ℂ) * U w
  let h : ℂ → ℂ := fun w ↦ g w / U (2 * w)
  have hpow_diff : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w / 2) ^ (1 / 3 : ℂ)) 1 :=
    ((hasDerivAt_const 1 (1 : ℂ) |>.sub ((hasDerivAt_id (1 : ℂ)).div_const 2)).cpow_const
      (Or.inl (by norm_num))).differentiableAt
  have hg_diff : DifferentiableAt ℂ g 1 :=
    ((by simpa using hU4 : DifferentiableAt ℂ U (4 * 1)).comp 1
      ((hasDerivAt_id (1 : ℂ)).const_mul 4).differentiableAt).sub
      ((((differentiableAt_const (1 / 2 : ℂ)).mul differentiableAt_id).mul hpow_diff).mul hU1)
  have hden_diff : DifferentiableAt ℂ (fun w : ℂ ↦ U (2 * w)) 1 :=
    (by simpa using hU2 : DifferentiableAt ℂ U (2 * 1)).comp 1
      ((hasDerivAt_id (1 : ℂ)).const_mul 2).differentiableAt
  have hh_diff : DifferentiableAt ℂ h 1 := hg_diff.div hden_diff (by simpa using hU2_ne)
  have hh_ev : ∀ᶠ t : ℝ in 𝓝[<] 1, h (t : ℂ) = (((1 - t : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have hU2_real : ∀ᶠ t : ℝ in 𝓝[<] 1, U (2 * (t : ℂ)) ≠ 0 :=
      ((Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
        (hden_diff.continuousAt.eventually_ne (by simpa using hU2_ne))
    filter_upwards [hU2_real, Ioo_mem_nhdsLT zero_lt_one] with t hU2t ⟨ht0, ht1⟩
    have hmem : ∀ c : ℝ, 0 ≤ c → c * t < 4 → (c : ℂ) * (t : ℂ) ∈ Metric.ball (0 : ℂ) 4 :=
      fun c hc hct ↦ by simp [Metric.mem_ball, abs_of_nonneg hc, abs_of_nonneg ht0.le, hct]
    have ht_ball1 : ‖(t : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht1
    have hu_eq := uSol_example_satisfies_exampleUeq hq0 hq1 ht_ball1
    rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl,
      show (1 / 2 : ℂ)⁻¹ = 2 by norm_num, show (t : ℂ) * 2 ^ 2 = 4 * (t : ℂ) by ring,
      show (t : ℂ) * 2 = 2 * (t : ℂ) by ring,
      ← hU_eq (by simpa using hmem 4 (by norm_num) (by linarith)),
      ← hU_eq (by simpa using hmem 2 (by norm_num) (by linarith)),
      ← hU_eq (by simpa using hmem 1 zero_le_one (by linarith))] at hu_eq
    have hcpow : (1 - (t : ℂ)) ^ (1 / 2 : ℂ) = (((1 - t : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow (by linarith)]
    have hg_eq : g (t : ℂ) = (1 - (t : ℂ)) ^ (1 / 2 : ℂ) * U (2 * (t : ℂ)) := by
      dsimp [g]; linear_combination hu_eq
    dsimp [h]; rw [hg_eq, mul_div_cancel_right₀ _ hU2t, hcpow]
  have hh1 : h 1 = 0 := by
    have htend2 : Tendsto (fun t : ℝ ↦ (((1 - t : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) (𝓝[<] 1) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ (1 - t) ^ (1 / 2 : ℝ)) (𝓝 1)
          (𝓝 ((1 - 1 : ℝ) ^ (1 / 2 : ℝ))) :=
        (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by norm_num))
      rw [sub_self, Real.zero_rpow (by norm_num)] at h0
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique
      ((hh_diff.continuousAt.tendsto.comp
        Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
      (htend2.congr' (hh_ev.mono fun _ hx ↦ hx.symm))
  have hh_deriv_real : HasDerivAt (fun t : ℝ ↦ (h (t : ℂ)).re) (deriv h 1).re 1 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 1 (by simpa using hh_diff.hasDerivAt.comp_ofReal)
  have hslope_lim : Tendsto (fun t : ℝ ↦ ((h (t : ℂ)).re - (h 1).re) / (t - 1)) (𝓝[<] 1)
      (𝓝 (deriv h 1).re) := by
    have hsub : Tendsto (fun t : ℝ ↦ t - 1) (𝓝[<] 1) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have ht0 : Tendsto (fun t : ℝ ↦ t - 1) (𝓝 1) (𝓝 (1 - 1)) :=
          tendsto_id.sub tendsto_const_nhds
        simpa using ht0.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht ↦ sub_ne_zero.mpr (ne_of_lt ht)⟩
    exact (hh_deriv_real.tendsto_slope_zero.comp hsub).congr fun t ↦ by
      simp [smul_eq_mul, add_sub_cancel, div_eq_inv_mul]
  have hslope_unbdd : Tendsto (fun t : ℝ ↦ (1 - t) ^ (-1 / 2 : ℝ)) (𝓝[<] 1) atTop := by
    have hpos_tend : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have ht0 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub tendsto_id
        simpa using ht0.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht ↦ sub_pos.mpr ht⟩
    have hinv : Tendsto (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (𝓝[>] 0) atTop := by
      have hcongr : Tendsto (fun u : ℝ ↦ (u ^ (1 / 2 : ℝ))⁻¹) (𝓝[>] 0) atTop :=
        Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_iff.mpr ⟨by
          simpa using (continuousAt_id.rpow_const (Or.inr (by norm_num)) :
            ContinuousAt (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) 0).tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun u hu ↦ Real.rpow_pos_of_pos hu _⟩
      refine hcongr.congr' ?_
      filter_upwards [eventually_nhdsWithin_of_forall fun _ hu ↦ hu] with u (hu : 0 < u)
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hu.le]
    exact hinv.comp hpos_tend
  set L := |(deriv h 1).re| + 1
  have h1 : ∀ᶠ t : ℝ in 𝓝[<] 1, |((h (t : ℂ)).re - (h 1).re) / (t - 1)| ≤ L := by
    filter_upwards [hslope_lim (Metric.ball_mem_nhds _ zero_lt_one)] with t ht
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at ht
    have := abs_sub_abs_le_abs_sub (((h (t : ℂ)).re - (h 1).re) / (t - 1)) (deriv h 1).re
    dsimp [L]; linarith
  obtain ⟨t, ht_ev, ht_b1, ht_b2, ht_lt⟩ := (hh_ev.and (h1.and
    ((hslope_unbdd.eventually_ge_atTop (L + 1)).and
      (eventually_nhdsWithin_of_forall fun _ ht ↦ ht)))).exists
  have hpos : 0 < 1 - t := sub_pos.mpr ht_lt
  have hquot : |((h (t : ℂ)).re - (h 1).re) / (t - 1)| = (1 - t) ^ (-1 / 2 : ℝ) := by
    rw [ht_ev, Complex.ofReal_re, hh1, Complex.zero_re, sub_zero, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hpos _), show t - 1 = -(1 - t) by ring, abs_neg,
      abs_of_pos hpos]
    nth_rw 2 [← Real.rpow_one (1 - t)]
    rw [← Real.rpow_sub hpos]; norm_num
  linarith

private lemma rpow_five_halves_mul_geom_bd {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) * r ^ n ≤ K := by
  have hr_norm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
  have hs3 : Summable fun n : ℕ ↦ (n : ℝ) ^ 3 * r ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 3 hr_norm
  have hs2 : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm
  have hs1 : Summable fun n : ℕ ↦ (n : ℝ) * r ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm
  have hs0 : Summable fun n : ℕ ↦ r ^ n := summable_geometric_of_lt_one hr0 hr1
  have hs : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 3 * r ^ n := by
    refine (((hs3.add (hs2.mul_left 3)).add (hs1.mul_left 3)).add hs0).congr fun n ↦ ?_
    push_cast; ring
  refine ⟨max 1 (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 3 * r ^ n), lt_of_lt_of_le zero_lt_one
    (le_max_left _ _), fun n ↦ ?_⟩
  have h1 : ((n + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) (by norm_num)
  have h2 : ((n + 1 : ℕ) : ℝ) ^ 3 * r ^ n ≤ ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 3 * r ^ m :=
    hs.le_tsum n (fun m _ ↦ by positivity)
  exact ((mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 n)).trans h2).trans (le_max_right _ _)

/-- Darboux-type asymptotics (L1104–1106): for $0 < q < 1$,
$$\|d_n\| = \mathcal{O}\!\left(q^{2n} n^{-3/2}\right) \qquad (n \ge 1).$$ -/
theorem dCoeff_example_isBigO {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ‖dCoeff (q : ℂ) exampleACoeff exampleBCoeff n‖ ≤
        C * q ^ (2 * n) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
  have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hqpi_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_self_pos hq0.le hq1
  set r := 1 + q
  set M_d := max 1 (r * Real.exp (r * q / (1 - q)) / TauCeti.qPochhammerInf q q)
  have hd_bd : ∀ k : ℕ,
      ‖dCoeff (q : ℂ) exampleACoeff exampleBCoeff k‖ ≤ M_d * q ^ (2 * k) := fun k ↦ by
    cases k with
    | zero => rw [dCoeff_zero, norm_one, pow_zero, mul_one]; exact le_max_left _ _
    | succ k =>
      have hdm := norm_dCoeff_succ_le (A := 1) (B := 1 / 2) hq0 hq1 one_pos (by norm_num)
        norm_exampleACoeff_le norm_exampleBCoeff_le k
      dsimp only at hdm
      rw [max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), div_one, one_pow, mul_one] at hdm
      have hqp_num : TauCeti.qPochhammer (-r * q) q k ≤ Real.exp (r * q / (1 - q)) := by
        have hle := QCalculus.norm_qPochhammer_le_exp (-r * q) hq_norm k
        have hnn : 0 ≤ TauCeti.qPochhammer (-r * q) q k :=
          (TauCeti.qPochhammer_pos (by nlinarith) hq0.le hq1.le k).le
        rwa [Real.norm_of_nonneg hnn, norm_mul, norm_neg,
          Real.norm_of_nonneg (by positivity : 0 ≤ r), Real.norm_of_nonneg hq0.le] at hle
      have hqp_den : TauCeti.qPochhammerInf q q ≤ TauCeti.qPochhammer q q (k + 1) :=
        qPochhammer_self_inf_le hq0.le hq1 (k + 1)
      refine hdm.trans ?_
      rw [show (1 + q) * q ^ (2 * (k + 1)) * TauCeti.qPochhammer (-(1 + q) * q) q k /
          TauCeti.qPochhammer q q (k + 1) =
          (r * TauCeti.qPochhammer (-r * q) q k / TauCeti.qPochhammer q q (k + 1)) *
            q ^ (2 * (k + 1)) by dsimp [r]; ring]
      exact mul_le_mul_of_nonneg_right ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        hqp_num (by positivity)) hqpi_pos hqp_den).trans (le_max_right _ _)) (by positivity)
  have hsqrt_lt : Real.sqrt q < 1 := by rw [Real.sqrt_lt' zero_lt_one]; simpa using hq1
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := rpow_five_halves_mul_geom_bd (Real.sqrt_nonneg q) hsqrt_lt
  set ρ := max q (1 / 2 : ℝ)
  have hρ_lt : ρ < 1 := max_lt hq1 (by norm_num)
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := rpow_five_halves_mul_geom_bd (by positivity : 0 ≤ ρ) hρ_lt
  let C : ℝ := M_d / (1 - q) * ((1 / 2) * (2 ^ (3 / 2 : ℝ) / (1 - q) + K₁) + q * K₂)
  have hM_d_pos : 0 < M_d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [dCoeff_succ, norm_mul]
  have h1q : 1 - q ≤ ‖(1 : ℂ) - (q : ℂ) ^ (m + 1)‖ := by
    have hle : q ^ (m + 1) ≤ q := (pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_pos m)).trans_eq
      (pow_one q)
    rw [show (1 : ℂ) - (q : ℂ) ^ (m + 1) = ((1 - q ^ (m + 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hpref : ‖(q : ℂ) ^ (2 * (m + 1)) / (1 - (q : ℂ) ^ (m + 1))‖ ≤
      q ^ (2 * (m + 1)) / (1 - q) := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hq1) h1q
  have hK_bd : ∀ {s : ℝ} {K : ℝ}, 0 ≤ s → ((m + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) * s ^ m ≤ K →
      ((m + 1 : ℕ) : ℝ) * s ^ m ≤ K * ((m + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := fun {s K} _ hK ↦ by
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))]
    calc ((m + 1 : ℕ) : ℝ) * s ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
        = (((m + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) * s ^ m := by
          rw [Real.rpow_one]; ring
      _ = ((m + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) * s ^ m := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]; norm_num
      _ ≤ K := hK
  have hK1_bd := hK_bd (Real.sqrt_nonneg q) (hK₁ m)
  have hK2_bd := hK_bd (by positivity : 0 ≤ ρ) (hK₂ m)
  have hsum1 : ∑ k ∈ Finset.range (m + 1), q ^ k * ‖exampleACoeff (m + 1 - k)‖ ≤
      (1 / 2 : ℝ) * (2 ^ (3 / 2 : ℝ) / (1 - q) + K₁) * ((m + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
    have hterm : ∀ k ∈ Finset.range (m + 1), q ^ k * ‖exampleACoeff (m + 1 - k)‖ ≤
        (1 / 2 : ℝ) * (2 ^ (3 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * q ^ k +
          (Real.sqrt q) ^ m) := fun k hk ↦ by
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have ha_k := norm_exampleACoeff_le_rpow (m := m + 1 - k) (by omega)
      by_cases hk_half : k ≤ (m + 1) / 2
      · have hmk : ((m + 1 : ℕ) : ℝ) / 2 ≤ ((m + 1 - k : ℕ) : ℝ) := by
          have : (2 : ℝ) * k ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ m + 1)
          rw [Nat.cast_sub (by omega)]; linarith
        have hrpow : ((m + 1 - k : ℕ) : ℝ) ^ (-3 / 2 : ℝ) ≤
            2 ^ (3 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
          refine (Real.rpow_le_rpow_of_nonpos (by positivity) hmk (by norm_num)).trans_eq ?_
          rw [Real.div_rpow (by positivity) zero_le_two,
            show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg zero_le_two,
            div_inv_eq_mul, mul_comm]
        have hnn : 0 ≤ (1 / 2 : ℝ) * (Real.sqrt q) ^ m := by positivity
        linarith [mul_le_mul_of_nonneg_left (ha_k.trans (mul_le_mul_of_nonneg_left hrpow
          (by norm_num))) (pow_nonneg hq0.le k)]
      · push Not at hk_half
        have hmk_ge : (1 : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ m + 1 - k)
        have ha_half : ‖exampleACoeff (m + 1 - k)‖ ≤ 1 / 2 :=
          ha_k.trans (mul_le_of_le_one_right (by norm_num)
            (Real.rpow_le_one_of_one_le_of_nonpos hmk_ge (by norm_num)))
        have hq_sqrt : q ^ k ≤ (Real.sqrt q) ^ m := by
          nth_rw 1 [← Real.sq_sqrt hq0.le]
          rw [← pow_mul]
          exact pow_le_pow_of_le_one (Real.sqrt_nonneg q) hsqrt_lt.le (by omega)
        have hnn : 0 ≤ (1 / 2 : ℝ) *
            (2 ^ (3 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * q ^ k) := by
          positivity
        linarith [mul_le_mul hq_sqrt ha_half (norm_nonneg _) (by positivity)]
    calc ∑ k ∈ Finset.range (m + 1), q ^ k * ‖exampleACoeff (m + 1 - k)‖
        ≤ (1 / 2 : ℝ) * (2 ^ (3 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) *
            ∑ k ∈ Finset.range (m + 1), q ^ k + ((m + 1 : ℕ) : ℝ) * (Real.sqrt q) ^ m) := by
          refine (Finset.sum_le_sum hterm).trans_eq ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
      _ ≤ (1 / 2 : ℝ) * (2 ^ (3 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * (1 - q)⁻¹ +
            K₁ * ((m + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) := by
          gcongr; exact sum_geom_le hq0.le hq1 (m + 1)
      _ = (1 / 2 : ℝ) * (2 ^ (3 / 2 : ℝ) / (1 - q) + K₁) * ((m + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
          rw [div_eq_mul_inv]; ring
  have hsum2 : ∑ k ∈ Finset.range (m + 1), q ^ k * (q ^ (k + 1) * ‖exampleBCoeff (m - k)‖) ≤
      q * K₂ * ((m + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
    have hterm : ∀ k ∈ Finset.range (m + 1),
        q ^ k * (q ^ (k + 1) * ‖exampleBCoeff (m - k)‖) ≤ q * ρ ^ m := fun k hk ↦ by
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hb_le := (norm_exampleBCoeff_le (m - k)).trans
        (pow_le_pow_left₀ (by norm_num) (le_max_right q (1 / 2)) (m - k))
      have hq_le : q ^ k ≤ ρ ^ k := pow_le_pow_left₀ hq0.le (le_max_left q (1 / 2)) k
      have hq1_le : q ^ (k + 1) ≤ q :=
        (pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_pos k)).trans_eq (pow_one q)
      calc q ^ k * (q ^ (k + 1) * ‖exampleBCoeff (m - k)‖)
          ≤ ρ ^ k * (q * ρ ^ (m - k)) := by gcongr
        _ = q * ρ ^ m := by rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hk_le]
    calc ∑ k ∈ Finset.range (m + 1), q ^ k * (q ^ (k + 1) * ‖exampleBCoeff (m - k)‖)
        ≤ q * (((m + 1 : ℕ) : ℝ) * ρ ^ m) := by
          refine (Finset.sum_le_sum hterm).trans_eq ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ q * K₂ * ((m + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hK2_bd hq0.le
  have hsum_all :
      ‖∑ k ∈ Finset.range (m + 1),
        (q : ℂ) ^ (-(k : ℤ)) * dCoeff (q : ℂ) exampleACoeff exampleBCoeff k *
          (exampleACoeff (m + 1 - k) + (q : ℂ) ^ (k + 1) * exampleBCoeff (m - k))‖ ≤
        M_d * ((1 / 2 : ℝ) * (2 ^ (3 / 2 : ℝ) / (1 - q) + K₁) + q * K₂) *
          ((m + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (m + 1),
          ‖(q : ℂ) ^ (-(k : ℤ)) * dCoeff (q : ℂ) exampleACoeff exampleBCoeff k *
            (exampleACoeff (m + 1 - k) + (q : ℂ) ^ (k + 1) * exampleBCoeff (m - k))‖
        ≤ M_d * (∑ k ∈ Finset.range (m + 1), q ^ k * ‖exampleACoeff (m + 1 - k)‖ +
            ∑ k ∈ Finset.range (m + 1), q ^ k * (q ^ (k + 1) * ‖exampleBCoeff (m - k)‖)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
          have hqd : q ^ (-(k : ℤ)) * (M_d * q ^ (2 * k)) = M_d * q ^ k := by
            rw [zpow_neg, zpow_natCast, show 2 * k = k + k by ring, pow_add]
            field_simp [(pow_pos hq0 k).ne']
          have htri : ‖exampleACoeff (m + 1 - k) +
                (q : ℂ) ^ (k + 1) * exampleBCoeff (m - k)‖ ≤
              ‖exampleACoeff (m + 1 - k)‖ + q ^ (k + 1) * ‖exampleBCoeff (m - k)‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg hq0.le])
          calc q ^ (-(k : ℤ)) * ‖dCoeff (q : ℂ) exampleACoeff exampleBCoeff k‖ *
                ‖exampleACoeff (m + 1 - k) + (q : ℂ) ^ (k + 1) * exampleBCoeff (m - k)‖
              ≤ q ^ (-(k : ℤ)) * (M_d * q ^ (2 * k)) *
                  (‖exampleACoeff (m + 1 - k)‖ + q ^ (k + 1) * ‖exampleBCoeff (m - k)‖) := by
                have := hd_bd k; gcongr
            _ = M_d * (q ^ k * ‖exampleACoeff (m + 1 - k)‖ +
                  q ^ k * (q ^ (k + 1) * ‖exampleBCoeff (m - k)‖)) := by rw [hqd]; ring
      _ ≤ M_d * ((1 / 2 : ℝ) * (2 ^ (3 / 2 : ℝ) / (1 - q) + K₁) + q * K₂) *
            ((m + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
          have := add_le_add hsum1 hsum2
          calc M_d * _ ≤ M_d * ((1 / 2 : ℝ) * (2 ^ (3 / 2 : ℝ) / (1 - q) + K₁) *
                ((m + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) + q * K₂ * ((m + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left this hM_d_pos.le
            _ = _ := by ring
  exact (mul_le_mul hpref hsum_all (norm_nonneg _) (by positivity)).trans_eq (by dsimp [C]; ring)

end SingularityAndAsymptotics

/-! ### §11.3 Joint Non-Vacuity Witness at $q = 1/2$, $z = 1/1000$, $\lambda = 6/5$ -/

section JointNonVacuity

private lemma four_ninths_nat_le_two_pow (n : ℕ) :
    (4 / 9 : ℝ) * ((n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ m _ =>
    have h1 : (2 : ℝ) ^ (m + 3) = 2 * (2 : ℝ) ^ (m + 2) := by rw [pow_succ]; ring
    have h2 : ((m + 3 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hge : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
    rw [h1, h2]; linarith

/-- At $q = 1/2$, $\|\beta_n\| \le 2^{-n}$ for all $n \in \mathbb{N}$. -/
theorem norm_betaCoeff_example_half_le (n : ℕ) :
    ‖betaCoeff (1 / 2 : ℂ) exampleBCoeff n‖ ≤ (1 / 2 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp [betaCoeff_zero]
    · rw [betaCoeff_succ, Finset.sum_range_one, betaCoeff_zero, one_mul]
      rw [show exampleBCoeff 1 = -1 / 6 by rw [exampleBCoeff_succ, exampleBCoeff_zero]; norm_num]
      norm_num
    · have h1q_lb : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) - (1 / 2 : ℂ) ^ (n + 2)‖ := by
        have hp : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 :=
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 2 ≤ n + 2)).trans_eq
            (by norm_num)
        rw [show (1 : ℂ) - (1 / 2 : ℂ) ^ (n + 2) =
            ((1 - (1 / 2 : ℝ) ^ (n + 2) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      have hpref : ‖(1 / 2 : ℂ) ^ (n + 2) / (1 - (1 / 2 : ℂ) ^ (n + 2))‖ ≤
          (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ (n + 2) := by
        rw [norm_div, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) h1q_lb).trans_eq (by ring)
      have hsum_bd : ∑ k ∈ Finset.range (n + 2),
          ‖betaCoeff (1 / 2 : ℂ) exampleBCoeff k * exampleBCoeff (n + 2 - k)‖ ≤
          ((n + 2 : ℕ) : ℝ) * (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
        calc ∑ k ∈ Finset.range (n + 2),
              ‖betaCoeff (1 / 2 : ℂ) exampleBCoeff k * exampleBCoeff (n + 2 - k)‖
            ≤ ∑ _k ∈ Finset.range (n + 2), ((1 / 6 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hexb :
                  ‖exampleBCoeff (n + 2 - k)‖ ≤ (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ (n + 1 - k) := by
                rw [show n + 2 - k = (n + 1 - k) + 1 by omega]
                exact norm_exampleBCoeff_succ_le (n + 1 - k)
              rw [norm_mul]
              exact (mul_le_mul (ih k (Nat.lt_succ_of_le hk_le)) hexb (norm_nonneg _)
                (by positivity)).trans_eq (by
                  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hk_le])
          _ = ((n + 2 : ℕ) : ℝ) * (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rw [betaCoeff_succ, norm_mul]
      calc ‖(1 / 2 : ℂ) ^ (n + 2) / (1 - (1 / 2 : ℂ) ^ (n + 2))‖ *
            ‖∑ k ∈ Finset.range (n + 2),
              betaCoeff (1 / 2 : ℂ) exampleBCoeff k * exampleBCoeff (n + 2 - k)‖
          ≤ ((4 / 3 : ℝ) * (1 / 2 : ℝ) ^ (n + 2)) *
              (((n + 2 : ℕ) : ℝ) * (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) :=
            mul_le_mul hpref ((norm_sum_le _ _).trans hsum_bd) (norm_nonneg _) (by positivity)
        _ = ((4 / 9 : ℝ) * ((n + 2 : ℕ) : ℝ)) *
              (1 / 2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ (n + 2) := by
            rw [show (1 / 2 : ℝ) ^ (n + 1) = 2 * (1 / 2 : ℝ) ^ (n + 2) by
              rw [pow_succ']; ring]
            ring
        _ ≤ (2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ (n + 2) := by
            have := four_ninths_nat_le_two_pow n; gcongr
        _ = (1 / 2 : ℝ) ^ (n + 2) := by
            rw [← mul_pow, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow, one_mul]

/-- At $q = 1/2$, $\|\alpha_n\| \le 1$ for all $n \in \mathbb{N}$. -/
theorem norm_alphaCoeff_example_half_le (n : ℕ) :
    ‖alphaCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff n‖ ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp [alphaCoeff_zero]
    · rw [alphaCoeff_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
        dCoeff_zero, dCoeff_example_half_one,
        show betaCoeff (1 / 2 : ℂ) exampleBCoeff 1 = -1 / 6 by
          rw [betaCoeff_succ, Finset.sum_range_one, betaCoeff_zero, one_mul,
            show exampleBCoeff 1 = -1 / 6 by
              rw [exampleBCoeff_succ, exampleBCoeff_zero]; norm_num]
          norm_num]
      norm_num
    · have hbeta : ‖betaCoeff (1 / 2 : ℂ) exampleBCoeff (n + 2) * (1 / 2 : ℂ) ^ (n + 2)‖ ≤
          (1 / 4 : ℝ) ^ (n + 2) := by
        rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        exact (mul_le_mul_of_nonneg_right (norm_betaCoeff_example_half_le (n + 2))
          (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)
      have hS1 : ∑ k ∈ Finset.range 2,
          dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff k *
            dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (1 - k) * (1 / 2 : ℂ) ^ k = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, pow_one, dCoeff_zero,
          dCoeff_example_half_one]
        ring
      have hSr : ∀ r : ℕ, 2 ≤ r →
          ‖∑ k ∈ Finset.range (r + 1),
            dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff k *
              dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (r - k) * (1 / 2 : ℂ) ^ k‖ ≤
            2 * (1 / 4 : ℝ) ^ r := fun r _ ↦ by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k ∈ Finset.range (r + 1),
              ‖dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff k *
                dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (r - k) * (1 / 2 : ℂ) ^ k‖
            ≤ (1 / 4 : ℝ) ^ r * ∑ k ∈ Finset.range (r + 1), (1 / 2 : ℝ) ^ k := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              rw [norm_mul, norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
              exact (mul_le_mul_of_nonneg_right (mul_le_mul (norm_dCoeff_example_half_le k)
                (norm_dCoeff_example_half_le (r - k)) (norm_nonneg _) (by positivity))
                (by positivity)).trans_eq (by rw [← pow_add, Nat.add_sub_of_le hk_le])
          _ ≤ (1 / 4 : ℝ) ^ r * (1 - 1 / 2 : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left (sum_geom_le (by norm_num) (by norm_num) (r + 1))
                (by positivity)
          _ = 2 * (1 / 4 : ℝ) ^ r := by ring
      have hsum_bd : ∑ m ∈ Finset.range (n + 2),
          ‖alphaCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff m *
            ∑ k ∈ Finset.range (n + 3 - m),
              dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff k *
                dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (n + 2 - m - k) *
                (1 / 2 : ℂ) ^ k‖ ≤ 1 / 6 := by
        rw [Finset.sum_range_succ, show n + 3 - (n + 1) = 2 by omega,
          show n + 2 - (n + 1) = 1 by omega, hS1, mul_zero, norm_zero, add_zero]
        calc ∑ m ∈ Finset.range (n + 1),
              ‖alphaCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff m *
                ∑ k ∈ Finset.range (n + 3 - m),
                  dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff k *
                    dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (n + 2 - m - k) *
                    (1 / 2 : ℂ) ^ k‖
            ≤ 2 * (1 / 16 : ℝ) * ∑ j ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ j := by
              have hrefl : ∑ j ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ (n - j + 2) =
                  ∑ j ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ (j + 2) := by
                simpa using Finset.sum_range_reflect (fun j ↦ (1 / 4 : ℝ) ^ (j + 2)) (n + 1)
              have hsum_eq : ∑ j ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ (j + 2) =
                  (1 / 16 : ℝ) * ∑ j ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [pow_add]; norm_num; ring
              rw [mul_assoc, ← hsum_eq, ← hrefl, Finset.mul_sum]
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              have hSr_m := hSr (n + 2 - m) (by omega)
              rw [show n + 2 - m + 1 = n + 3 - m by omega] at hSr_m
              rw [norm_mul, show n - m + 2 = n + 2 - m by omega]
              exact (mul_le_mul (ih m (by omega)) hSr_m (norm_nonneg _) zero_le_one).trans_eq
                (one_mul _)
          _ ≤ 2 * (1 / 16 : ℝ) * (1 - 1 / 4 : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left (sum_geom_le (by norm_num) (by norm_num) (n + 1))
                (by norm_num)
          _ = 1 / 6 := by norm_num
      have hpow4 : (1 / 4 : ℝ) ^ (n + 2) ≤ 1 / 16 :=
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 2 ≤ n + 2)).trans_eq
          (by norm_num)
      rw [alphaCoeff_succ]
      exact (norm_sub_le _ _).trans (by linarith [(norm_sum_le _ _).trans hsum_bd])

/-- Explicit uniform coefficient product bound for Theorem 6.1 at $q = 1/2$:
$\sum_{m=0}^\ell \|d_m \alpha_{\ell - m}\| \le \frac{4}{3}$ for all $\ell \in \mathbb{N}$. -/
theorem sum_dCoeff_mul_alphaCoeff_example_half_le (l : ℕ) :
    ∑ m ∈ Finset.range (l + 1),
      ‖dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff m *
        alphaCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (l - m)‖ ≤
      (4 / 3 : ℝ) * (1 : ℝ) ^ l := by
  calc ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff m *
          alphaCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (l - m)‖
      ≤ ∑ m ∈ Finset.range (l + 1), (1 / 4 : ℝ) ^ m := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [norm_mul]
        calc ‖dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff m‖ *
              ‖alphaCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (l - m)‖
            ≤ (1 / 4 : ℝ) ^ m * 1 :=
              mul_le_mul (norm_dCoeff_example_half_le m) (norm_alphaCoeff_example_half_le (l - m))
                (norm_nonneg _) (by positivity)
          _ = (1 / 4 : ℝ) ^ m := mul_one _
    _ ≤ (1 - 1 / 4 : ℝ)⁻¹ := sum_geom_le (by norm_num) (by norm_num) (l + 1)
    _ = (4 / 3 : ℝ) * (1 : ℝ) ^ l := by norm_num


end JointNonVacuity

end Papers.arxiv_2611_12688
