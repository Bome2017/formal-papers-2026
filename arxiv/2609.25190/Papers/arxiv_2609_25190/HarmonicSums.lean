module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, "On the Euler transform
   and the floor function", arXiv:2609.25190, https://arxiv.org/abs/2609.25190. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_25190.EulerTransform

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Floor-Weighted Binomial Sums Involving Harmonic Numbers

This module formalizes Section 3.1 of Robert Frontczak,
*On the Euler transform and the floor function* (`arXiv:2609.25190`), establishing the integral
representation and ordinary generating function of the harmonic numbers, two parametric identities
for the floor-weighted binomial sum `Papers.arxiv_2609_25190.floorEulerSum` applied to
`(H_k)_{k \ge 0}`, and closed-form specializations involving dyadic harmonic sums, alternating
harmonic numbers, and odd harmonic numbers (`Harmonic.oddHarmonic`), proved under standard Lean
axioms.

## Main declarations

- `intervalIntegrable_one_sub_pow_div_one_sub`, `harmonic_eq_integral`: integral representation
  `H_n = ∫ x in 0..1, (1 - x ^ n) / (1 - x)`.
- `hasSum_harmonic_mul_pow_complex`, `hasSum_harmonic_mul_pow_real`, `sum_range_harmonic`:
  ordinary generating series `\sum_{n=0}^\infty H_n z^n = -\log(1 - z) / (1 - z)` and finite
  prefix sum `\sum_{k=0}^n H_k = (n + 1)(H_{n+1} - 1)`.
- `bin_fl_har`, `bin_fl_har_real`: convolution-form parametric evaluation of
  `S_n(\mu, \lambda, H)` for `1 ≤ n`.
- `boyadzhiev_log_div_hasSum`, `sum_Icc_pow_mul_pow`, `bin_fl_har2_poly`, `bin_fl_har2`:
  Knuth-Boyadzhiev-type parametric evaluation of `S_n(\mu, \lambda, H)` in unconditional polynomial
  form and in quotient form when `\lambda + \mu \ne 0`.
- `sum_floor_choose_harmonic_eq_conv`, `sum_floor_choose_harmonic_eq_series`,
  `sum_two_pow_mul_harmonic`, `erratum_harmonic_cor_proof_step`,
  `sum_floor_choose_neg_one_pow_harmonic`, `sum_choose_harmonic`,
  `sum_choose_neg_one_pow_harmonic`: unweighted and alternating specializations at
  `\lambda = 1, \mu = \pm 1` together with classical Boyadzhiev comparison sums.
- `altHarmonic`, `altHarmonic_def`, `altHarmonic_zero`, `altHarmonic_succ`,
  `harmonic_add_altHarmonic`, `sum_floor_choose_alt_two_pow_harmonic_eq_alt`,
  `sum_floor_choose_alt_two_pow_harmonic`: alternating harmonic numbers `\overline{H}_n`, parity
  identity `H_n + \overline{H}_n = 2 O_{\lfloor (n+1)/2 \rfloor}`, and evaluation of
  `\sum_{k=0}^n \binom{n}{k} \lfloor k/2 \rfloor (-1)^{n-k} 2^k H_k`.

## Source correspondence

- `arxiv-2609.25190` (`arXiv:2609.25190`, Section 3.1, lines 269–448):
  - Integral representation (L274): `intervalIntegrable_one_sub_pow_div_one_sub`,
    `harmonic_eq_integral`.
  - Generating function `\eqref{har_gf}` (L277) and prefix sum (L332):
    `hasSum_harmonic_mul_pow_complex`, `hasSum_harmonic_mul_pow_real`, `sum_range_harmonic`.
  - Proposition 5 (`\eqref{bin_fl_har}`, L280–288): `bin_fl_har`, `bin_fl_har_real`.
  - Boyadzhiev series (L359), geometric sum (L396), and Proposition 6 (`\eqref{bin_fl_har2}`,
    L346–355, L393): `boyadzhiev_log_div_hasSum`, `sum_Icc_pow_mul_pow`, `bin_fl_har2_poly`,
    `bin_fl_har2`.
  - Corollary 7 at `\mu = \pm 1, \lambda = 1` (L400–421) and Remark 8 classical comparison sums
    (L424–427): `sum_floor_choose_harmonic_eq_conv`, `sum_floor_choose_harmonic_eq_series`,
    `sum_two_pow_mul_harmonic`, `erratum_harmonic_cor_proof_step`,
    `sum_floor_choose_neg_one_pow_harmonic`, `sum_choose_harmonic`,
    `sum_choose_neg_one_pow_harmonic`.
  - Corollary 9 at `\mu = 2, \lambda = -1` (L429–447): `altHarmonic`, `harmonic_add_altHarmonic`,
    `sum_floor_choose_alt_two_pow_harmonic_eq_alt`, `sum_floor_choose_alt_two_pow_harmonic`.

## Formalization Notes

- **Proof-step lower index in Corollary 7 (L416–417)**: Specializing `\eqref{bin_fl_har}` to
  `\mu = -1` and `\lambda = 1` for `n \ge 2` yields `- \sum_{k=0}^{n-1} 2^{k-2} H_{n-1-k}`
  starting at `k = 0` rather than `k = 1` (`erratum_harmonic_cor_proof_step`); at `n = 2`, the
  true sum is `3 / 2` whereas the literal `k = 1` display evaluates to `7 / 4`. Applying the
  `k = 0` convolution (L419) recovers the third displayed equation of Corollary 7 (L411), which
  holds as written for all `n \ge 2`.
-/

public section

namespace Papers.arxiv_2609_25190

open Filter Finset MeasureTheory
open scoped Topology ENNReal

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Icc 1 m, f k = ∑ k ∈ range m, f (k + 1) := by
  induction m with
  | zero => simp
  | succ q ih => rw [sum_Icc_succ_top (Nat.succ_pos q), sum_range_succ, ih]

private lemma harmonic_cast_eq_sum_range {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (harmonic n : K) = ∑ k ∈ range n, ((k + 1 : ℕ) : K)⁻¹ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, sum_range_succ, ih]

/-! ### Section 1: Integral Representation of Harmonic Numbers -/

private lemma ae_one_sub_pow_div_one_sub_eq_sum (n : ℕ) :
    ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      (1 - x ^ n) / (1 - x) = ∑ k ∈ range n, x ^ k := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [hne] with x hx _
  rw [div_eq_iff (sub_ne_zero.mpr hx.symm)]
  linarith [geom_sum_mul_neg x n]

/-- Interval integrability of `x ↦ (1 - x ^ n) / (1 - x)` on `[0, 1]` for all `n : ℕ`. -/
theorem intervalIntegrable_one_sub_pow_div_one_sub (n : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (1 - x ^ n) / (1 - x)) volume 0 1 := by
  have hcont : Continuous (fun x : ℝ ↦ ∑ k ∈ range n, x ^ k) := by fun_prop
  refine (hcont.intervalIntegrable 0 1).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
  filter_upwards [ae_one_sub_pow_div_one_sub_eq_sum n] with x hx hmem using (hx hmem).symm

/-- Integral representation of the harmonic numbers:
`H_n = ∫ x in 0..1, (1 - x ^ n) / (1 - x)`. -/
theorem harmonic_eq_integral (n : ℕ) :
    (harmonic n : ℝ) = ∫ x in (0 : ℝ)..1, (1 - x ^ n) / (1 - x) := by
  rw [intervalIntegral.integral_congr_ae (ae_one_sub_pow_div_one_sub_eq_sum n),
    intervalIntegral.integral_finsetSum (fun k _ ↦ (continuous_pow k).intervalIntegrable 0 1),
    harmonic_cast_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_pow]
  simp

/-! ### Section 2: Ordinary Generating Series and Finite Prefix Sums -/

/-- Ordinary generating function of the harmonic numbers over `ℂ`: for `‖z‖ < 1`,
`\sum_{n=0}^\infty H_n z^n = -\log(1 - z) / (1 - z)`. -/
theorem hasSum_harmonic_mul_pow_complex {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℂ) * z ^ n) (-Complex.log (1 - z) / (1 - z)) := by
  let u : ℕ → ℂ := fun k ↦ z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)
  let v : ℕ → ℂ := fun k ↦ z ^ k
  have hu : HasSum u (-Complex.log (1 - z)) := by
    simpa [u] using Complex.hasSum_taylorSeries_neg_log' hz
  have hv : HasSum v (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hz
  have hv_norm : Summable fun k : ℕ ↦ ‖v k‖ := by
    simpa [v, norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
  have hu_norm : Summable fun k : ℕ ↦ ‖u k‖ := by
    refine hv_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    dsimp [u, v]
    rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast, pow_succ]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact (div_le_self (by positivity) hk1).trans (mul_le_of_le_one_right (by positivity) hz.le)
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hu_norm hv_norm
  rw [hu.tsum_eq, hv.tsum_eq, ← div_eq_mul_inv] at hcauchy
  rw [← hasSum_nat_add_iff' 1, sum_range_one]
  simp only [harmonic_zero, Rat.cast_zero, pow_zero, mul_one, sub_zero]
  refine hcauchy.congr_fun fun m ↦ ?_
  rw [harmonic_cast_eq_sum_range, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  dsimp [u, v]
  rw [div_eq_mul_inv, show z ^ (m + 1) = z ^ (k + 1) * z ^ (m - k) by
    rw [← pow_add]; congr 1; omega]
  ring

/-- Ordinary generating function of the harmonic numbers over `ℝ`: for `|x| < 1`,
`\sum_{n=0}^\infty H_n x^n = -\log(1 - x) / (1 - x)`. -/
theorem hasSum_harmonic_mul_pow_real {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * x ^ n) (-Real.log (1 - x) / (1 - x)) := by
  have hxc : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hx
  have hpos : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  have hc := Complex.hasSum_re (hasSum_harmonic_mul_pow_complex hxc)
  have hval : (-Complex.log (1 - (x : ℂ)) / (1 - (x : ℂ))).re =
      -Real.log (1 - x) / (1 - x) := by
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hpos.le, ← Complex.ofReal_neg, ← Complex.ofReal_div,
      Complex.ofReal_re]
  rw [hval] at hc
  exact hc.congr_fun fun n ↦ by
    rw [show (harmonic n : ℂ) * (x : ℂ) ^ n = (((harmonic n : ℝ) * x ^ n : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re]

private lemma sum_range_harmonic_cast {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ range (n + 1), (harmonic k : K) = ((n + 1 : ℕ) : K) * ((harmonic (n + 1) : K) - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, harmonic_succ (m + 1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    set d : K := ((m + 1 + 1 : ℕ) : K)
    have hd : d ≠ 0 := by dsimp [d]; exact_mod_cast Nat.succ_ne_zero (m + 1)
    field_simp
    dsimp [d]
    push_cast
    ring

/-- Finite prefix sum of harmonic numbers: `\sum_{k=0}^n H_k = (n + 1)(H_{n+1} - 1)`. -/
theorem sum_range_harmonic (n : ℕ) :
    ∑ k ∈ range (n + 1), (harmonic k : ℝ) = (n + 1 : ℝ) * (harmonic (n + 1) - 1) := by
  simpa using sum_range_harmonic_cast (K := ℝ) n

/-! ### Section 3: Power-Series Infrastructure and Proposition 5 (`\eqref{bin_fl_har}`) -/

private lemma eq_of_forall_hasSum_pow {c₁ c₂ : ℕ → ℂ} {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (h₁ : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n ↦ c₁ n * z ^ n) (g z))
    (h₂ : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n ↦ c₂ n * z ^ n) (g z)) (n : ℕ) :
    c₁ n = c₂ n := by
  let d : ℕ → ℂ := fun k ↦ c₁ k - c₂ k
  have hd : ∀ z : ℂ, ‖z‖ < r → HasSum (fun k ↦ d k * z ^ k) 0 := fun z hz ↦ by
    simpa [d, sub_mul] using (h₁ z hz).sub (h₂ z hz)
  let r₁ : ℝ := r / 2
  have hr₁_pos : 0 < r₁ := half_pos hr
  have hr₁_lt : r₁ < r := half_lt_self hr
  have htend : Tendsto (fun k : ℕ ↦ ‖d k * (r₁ : ℂ) ^ k‖) atTop (𝓝 0) := by
    have hnorm_r₁ : ‖(r₁ : ℂ)‖ < r := by
      rwa [Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le]
    simpa using (hd (r₁ : ℂ) hnorm_r₁).summable.tendsto_atTop_zero.norm
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  let C : ℝ := max 1 (∑ j ∈ range K, ‖d j * (r₁ : ℂ) ^ j‖)
  have hbound : ∀ k : ℕ, ‖d k‖ * r₁ ^ k ≤ C := fun k ↦ by
    rw [show ‖d k‖ * r₁ ^ k = ‖d k * (r₁ : ℂ) ^ k‖ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le]]
    by_cases hk : k < K
    · exact (single_le_sum (fun j _ ↦ norm_nonneg (d j * (r₁ : ℂ) ^ j))
        (mem_range.mpr hk)).trans (le_max_right _ _)
    · have hlt := hK k (not_lt.mp hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
      exact hlt.le.trans (le_max_left _ _)
  let r₂ : NNReal := ⟨r / 4, by positivity⟩
  have hr₂_coe : (r₂ : ℝ) = r / 4 := rfl
  have hr₂_real_pos : 0 < (r₂ : ℝ) := by rw [hr₂_coe]; positivity
  have hr₂_pos : (0 : ℝ≥0∞) < r₂ := by exact_mod_cast hr₂_real_pos
  let p := FormalMultilinearSeries.ofScalars ℂ d
  have hp_sum : Summable fun k : ℕ ↦ ‖p k‖ * (r₂ : ℝ) ^ k := by
    refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hdk : ‖d k‖ ≤ C / r₁ ^ k := (le_div_iff₀ (pow_pos hr₁_pos k)).mpr (hbound k)
    have hratio : (r₂ : ℝ) / r₁ = 1 / 2 := by
      rw [hr₂_coe]; dsimp [r₁]; have hr_ne : r ≠ 0 := hr.ne'; field_simp; ring
    calc ‖d k‖ * (r₂ : ℝ) ^ k
        ≤ (C / r₁ ^ k) * (r₂ : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hdk (pow_nonneg r₂.coe_nonneg k)
      _ = C * ((r₂ : ℝ) / r₁) ^ k := by
          rw [div_pow (r₂ : ℝ) r₁ k, div_mul_eq_mul_div, mul_div_assoc]
      _ = C * (1 / 2 : ℝ) ^ k := by rw [hratio]
  have hp_ball : HasFPowerSeriesOnBall (0 : ℂ → ℂ) p 0 r₂ :=
    { r_le := FormalMultilinearSeries.le_radius_of_summable_norm p hp_sum
      r_pos := hr₂_pos
      hasSum := fun {y} hy ↦ by
        rw [zero_add, Pi.zero_apply]
        have hy_lt : ‖y‖ < r := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.coe_nnreal_eq,
            ENNReal.ofReal_lt_ofReal_iff hr₂_real_pos, hr₂_coe] at hy
          linarith
        exact (hd y hy_lt).congr_fun fun k ↦ by
          dsimp [p]; rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  have hd0 : d = 0 :=
    (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).mp hp_ball.hasFPowerSeriesAt.eq_zero
  exact sub_eq_zero.mp (congrFun hd0 n)

private lemma log_div_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.log (a / b) = Complex.log a - Complex.log b := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hb_ne : b ≠ 0 := fun h ↦ by simp [h] at hb
  have harg_a := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have harg_b := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  rw [show a / b = Complex.exp (Complex.log a - Complex.log b) by
    rw [Complex.exp_sub, Complex.exp_log ha_ne, Complex.exp_log hb_ne]]
  apply Complex.log_exp <;> (simp only [Complex.sub_im, Complex.log_im]; linarith)

private lemma disc_bounds (μ l : ℂ) {z : ℂ} (hz : ‖z‖ < 1 / (4 * (‖μ‖ + ‖l‖ + 1))) :
    ‖l * z‖ < 1 / 4 ∧ ‖μ * z‖ < 1 / 4 ∧ ‖(l + μ) * z‖ < 1 / 2 ∧ ‖(l - μ) * z‖ < 1 / 2 := by
  have hprod : ‖z‖ * (4 * (‖μ‖ + ‖l‖ + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hz
  refine ⟨by rw [norm_mul]; nlinarith [norm_nonneg μ, norm_nonneg l, norm_nonneg z],
    by rw [norm_mul]; nlinarith [norm_nonneg μ, norm_nonneg l, norm_nonneg z], ?_, ?_⟩
  · calc ‖(l + μ) * z‖ ≤ (‖l‖ + ‖μ‖) * ‖z‖ := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le l μ) (norm_nonneg z)
      _ < 1 / 2 := by nlinarith [norm_nonneg z]
  · calc ‖(l - μ) * z‖ ≤ (‖l‖ + ‖μ‖) * ‖z‖ := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le l μ) (norm_nonneg z)
      _ < 1 / 2 := by nlinarith [norm_nonneg z]

private lemma one_sub_ne_zero_of_norm_lt {u : ℂ} (hu : ‖u‖ < 1) : 1 - u ≠ 0 := fun h ↦ by
  have h1 := norm_sub_norm_le (1 : ℂ) u; rw [h, norm_zero, norm_one] at h1; linarith

private lemma hasSum_cauchy_pow {a b : ℕ → ℂ} {z A B : ℂ}
    (ha : HasSum (fun n ↦ a n * z ^ n) A) (ha_norm : Summable fun n ↦ ‖a n * z ^ n‖)
    (hb : HasSum (fun n ↦ b n * z ^ n) B) (hb_norm : Summable fun n ↦ ‖b n * z ^ n‖) :
    HasSum (fun n ↦ (∑ k ∈ range (n + 1), a k * b (n - k)) * z ^ n) (A * B) := by
  have hc := hasSum_sum_range_mul_of_summable_norm ha_norm hb_norm
  rw [ha.tsum_eq, hb.tsum_eq] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [show z ^ n = z ^ k * z ^ (n - k) by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))]]
  ring

private lemma summable_norm_pow_mul_pow {α z : ℂ} (h : ‖α * z‖ < 1) :
    Summable fun n : ℕ ↦ ‖α ^ n * z ^ n‖ := by
  refine (summable_geometric_of_lt_one (norm_nonneg (α * z)) h).congr fun n ↦ ?_
  rw [← mul_pow, norm_pow]

private lemma summable_norm_succ_mul_pow {α z : ℂ} (h : ‖α * z‖ < 1) :
    Summable fun n : ℕ ↦ ‖((n + 1 : ℂ) * α ^ n) * z ^ n‖ := by
  have hr : ‖(‖α * z‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg _)]
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0 := summable_geometric_of_lt_one (norm_nonneg (α * z)) h
  refine (h1.add h0).congr fun n ↦ ?_
  have heq : ((n + 1 : ℂ) * α ^ n) * z ^ n = ((n + 1 : ℕ) : ℂ) * (α * z) ^ n := by
    push_cast; rw [mul_pow]; ring
  rw [heq, norm_mul ((n + 1 : ℕ) : ℂ), Complex.norm_natCast, norm_pow]
  simp only [pow_one, Nat.cast_add, Nat.cast_one]; ring

private lemma harmonic_le_nat (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    have hinv : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos m)
    push_cast at hinv ⊢
    linarith

private lemma summable_norm_harmonic_mul_pow {α z : ℂ} (h : ‖α * z‖ < 1) :
    Summable fun n : ℕ ↦ ‖((harmonic n : ℂ) * α ^ n) * z ^ n‖ := by
  have hr : ‖(‖α * z‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg _)]
  refine (summable_pow_mul_geometric_of_norm_lt_one 1 hr).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hnn : 0 ≤ (harmonic n : ℝ) := by
    rw [harmonic_cast_eq_sum_range]; exact sum_nonneg fun k _ ↦ by positivity
  rw [show ((harmonic n : ℂ) * α ^ n) * z ^ n = (((harmonic n : ℝ) : ℂ)) * (α * z) ^ n by
    push_cast; rw [mul_pow]; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, norm_pow,
    pow_one]
  exact mul_le_mul_of_nonneg_right (harmonic_le_nat n) (pow_nonneg (norm_nonneg _) n)

private lemma hasSum_succ_mul_pow {α z : ℂ} (h : ‖α * z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℂ) * α ^ n) * z ^ n) ((1 - α * z)⁻¹ * (1 - α * z)⁻¹) := by
  have hg : HasSum (fun n : ℕ ↦ α ^ n * z ^ n) (1 - α * z)⁻¹ := by
    simpa [mul_pow] using hasSum_geometric_of_norm_lt_one h
  refine (hasSum_cauchy_pow hg (summable_norm_pow_mul_pow h) hg
    (summable_norm_pow_mul_pow h)).congr_fun fun n ↦ ?_
  have hterm : ∀ k ∈ range (n + 1), α ^ k * α ^ (n - k) = α ^ n := fun k hk ↦ by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]; push_cast; rfl

private lemma hasSum_mul_z_shift {c : ℕ → ℂ} {z S : ℂ}
    (hc : HasSum (fun n ↦ c n * z ^ n) S) :
    HasSum (fun n : ℕ ↦ (if n = 0 then 0 else c (n - 1)) * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1, sum_range_one]
  simp only [↓reduceIte, zero_mul, sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel]
  exact (hc.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

private lemma hasSum_harmonic_deriv_piece {μ l z : ℂ} (hlμz : ‖(l + μ) * z‖ < 1) :
    HasSum (fun m : ℕ ↦
        (if m = 0 then 0 else (m : ℂ) * μ / 2 * (l + μ) ^ (m - 1) * (harmonic m : ℂ)) * z ^ m)
      (μ / 2 * (z * ((1 - (l + μ) * z)⁻¹ * (1 - (l + μ) * z)⁻¹ +
        (1 - (l + μ) * z)⁻¹ * (-Complex.log (1 - (l + μ) * z) / (1 - (l + μ) * z))))) := by
  have hG_lp : HasSum (fun m : ℕ ↦ (l + μ) ^ m * z ^ m) (1 - (l + μ) * z)⁻¹ := by
    simpa [mul_pow] using hasSum_geometric_of_norm_lt_one hlμz
  have hL_lp : HasSum (fun m : ℕ ↦ ((harmonic m : ℂ) * (l + μ) ^ m) * z ^ m)
      (-Complex.log (1 - (l + μ) * z) / (1 - (l + μ) * z)) :=
    (hasSum_harmonic_mul_pow_complex hlμz).congr_fun fun m ↦ by rw [mul_pow]; ring
  have hGL_lp := hasSum_cauchy_pow hG_lp (summable_norm_pow_mul_pow hlμz) hL_lp
    (summable_norm_harmonic_mul_pow hlμz)
  have hInner : HasSum
      (fun m : ℕ ↦ ((m + 1 : ℂ) * (l + μ) ^ m * (harmonic (m + 1) : ℂ)) * z ^ m)
      ((1 - (l + μ) * z)⁻¹ * (1 - (l + μ) * z)⁻¹ +
        (1 - (l + μ) * z)⁻¹ * (-Complex.log (1 - (l + μ) * z) / (1 - (l + μ) * z))) := by
    refine ((hasSum_succ_mul_pow hlμz).add hGL_lp).congr_fun fun m ↦ ?_
    have h1 : ∑ k ∈ range (m + 1), (l + μ) ^ k * ((harmonic (m - k) : ℂ) * (l + μ) ^ (m - k)) =
        (l + μ) ^ m * ∑ k ∈ range (m + 1), (harmonic k : ℂ) := by
      have hterm : ∑ k ∈ range (m + 1),
            (l + μ) ^ k * ((harmonic (m - k) : ℂ) * (l + μ) ^ (m - k)) =
          ∑ k ∈ range (m + 1), (l + μ) ^ m * (harmonic (m - k) : ℂ) :=
        sum_congr rfl fun k hk ↦ by
          rw [show (l + μ) ^ m = (l + μ) ^ k * (l + μ) ^ (m - k) by
            rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))]]; ring
      have hrefl : ∑ k ∈ range (m + 1), (harmonic (m - k) : ℂ) =
          ∑ k ∈ range (m + 1), (harmonic k : ℂ) := by
        simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun k ↦ (harmonic k : ℂ)) (m + 1)
      rw [hterm, ← mul_sum, hrefl]
    rw [← add_mul, h1, sum_range_harmonic_cast m]
    push_cast; ring
  refine ((hasSum_mul_z_shift hInner).mul_left (μ / 2)).congr_fun fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_iff_ne_zero.mpr hm0)
    simp only [hm0, ↓reduceIte, hm_sub]
    rw [show ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) by exact_mod_cast hm_sub]; ring

private lemma floorEulerSum_harmonic_generating (μ l : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1 / (4 * (‖μ‖ + ‖l‖ + 1))) :
    HasSum (fun n : ℕ ↦ floorEulerSum n μ l (fun k ↦ (harmonic k : ℂ)) * z ^ n)
      (μ * z / 2 * (1 - Complex.log (1 - (l + μ) * z) + Complex.log (1 - l * z)) /
          (1 - (l + μ) * z) ^ 2 -
        1 / 4 *
          ((-Complex.log (1 - (l + μ) * z) + Complex.log (1 - l * z)) / (1 - (l + μ) * z) -
            (-Complex.log (1 - (l - μ) * z) + Complex.log (1 - l * z)) / (1 - (l - μ) * z))) := by
  obtain ⟨hlz, hμz, hlμz, hlmμz⟩ := disc_bounds μ l hz
  have re_pos_of_lt_half : ∀ u : ℂ, ‖u‖ < 1 / 2 → 0 < (1 - u).re := fun u hu ↦ by
    have hre := Complex.re_le_norm u; simp only [Complex.sub_re, Complex.one_re]; linarith
  have hre_l : 0 < (1 - l * z).re := re_pos_of_lt_half _ (by linarith)
  have hre_lp : 0 < (1 - (l + μ) * z).re := re_pos_of_lt_half _ hlμz
  have hre_lm : 0 < (1 - (l - μ) * z).re := re_pos_of_lt_half _ hlmμz
  let f : ℂ → ℂ := fun w ↦ -Complex.log (1 - w) / (1 - w)
  let w₀ : ℂ := μ * z / (1 - l * z)
  have hw₀_norm : ‖w₀‖ < 1 / 2 := by
    have hlow : 3 / 4 ≤ ‖1 - l * z‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (l * z); rw [norm_one] at h1; linarith
    dsimp [w₀]; rw [norm_div]
    exact ((div_le_div₀ (by norm_num) hμz.le (by norm_num) hlow)).trans_lt (by norm_num)
  have hre_w₀ : 0 < (1 - w₀).re := re_pos_of_lt_half w₀ hw₀_norm
  have hdf : HasDerivAt f ((1 - Complex.log (1 - w₀)) / (1 - w₀) ^ 2) w₀ := by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (0 - 1) w₀ :=
      (hasDerivAt_const w₀ (1 : ℂ)).sub (hasDerivAt_id w₀)
    rw [zero_sub] at hsub
    set A : ℂ := 1 - w₀
    have hne_w₀ : A ≠ 0 := fun h ↦ by simp [h] at hre_w₀
    have hlog : HasDerivAt (fun w : ℂ ↦ -Complex.log (1 - w)) A⁻¹ w₀ := by
      refine ((Complex.hasDerivAt_log (Or.inl hre_w₀)).comp w₀ hsub).neg.congr_deriv ?_
      field_simp
    have hinv : HasDerivAt (fun w : ℂ ↦ (1 - w)⁻¹) ((A ^ 2)⁻¹) w₀ :=
      (hsub.inv hne_w₀).congr_deriv (by ring)
    refine (hlog.mul hinv).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm) |>.congr_deriv ?_
    change A⁻¹ * A⁻¹ + -Complex.log A * (A ^ 2)⁻¹ = (1 - Complex.log A) / A ^ 2
    field_simp; ring
  have hs := floorEulerSum_hasSum zero_lt_one (fun _ hw ↦ hasSum_harmonic_mul_pow_complex hw)
    (by linarith : ‖l * z‖ < 1) (by linarith : ‖μ * z‖ < 1 * (1 - ‖l * z‖)) hdf
  set X : ℂ := 1 - l * z
  set P : ℂ := 1 - (l + μ) * z
  set M : ℂ := 1 - (l - μ) * z
  have hne_l : X ≠ 0 := one_sub_ne_zero_of_norm_lt (by linarith)
  have hne_lp : P ≠ 0 := one_sub_ne_zero_of_norm_lt (by linarith)
  have hne_lm : M ≠ 0 := one_sub_ne_zero_of_norm_lt (by linarith)
  have hsub_p : 1 - μ * z / X = P / X := by
    rw [eq_div_iff hne_l, sub_mul, one_mul, div_mul_cancel₀ _ hne_l]; dsimp [X, P]; ring
  have hsub_m : 1 - (-μ * z / X) = M / X := by
    rw [eq_div_iff hne_l, sub_mul, one_mul, div_mul_cancel₀ _ hne_l]; dsimp [X, M]; ring
  have hlog_p : Complex.log (1 - w₀) = Complex.log P - Complex.log X := by
    change Complex.log (1 - μ * z / X) = _; rw [hsub_p, log_div_of_re_pos hre_lp hre_l]
  have hlog_m : Complex.log (1 - (-μ * z / X)) = Complex.log M - Complex.log X := by
    rw [hsub_m, log_div_of_re_pos hre_lm hre_l]
  have hrhs_eq :
      μ * z / (2 * X ^ 2) * ((1 - Complex.log (1 - w₀)) / (1 - w₀) ^ 2) -
          1 / 4 * X⁻¹ * (f w₀ - f (-μ * z / X)) =
        μ * z / 2 * (1 - Complex.log P + Complex.log X) / P ^ 2 -
          1 / 4 *
            ((-Complex.log P + Complex.log X) / P - (-Complex.log M + Complex.log X) / M) := by
    dsimp [f]
    rw [hlog_p, hlog_m]
    change μ * z / (2 * X ^ 2) * ((1 - (Complex.log P - Complex.log X)) / (1 - μ * z / X) ^ 2) -
        1 / 4 * X⁻¹ * (-(Complex.log P - Complex.log X) / (1 - μ * z / X) -
          -(Complex.log M - Complex.log X) / (1 - (-μ * z / X))) = _
    rw [hsub_p, hsub_m]
    field_simp
    ring
  rw [hrhs_eq] at hs
  exact hs.congr_fun fun n ↦ mul_comm _ _

/-- Convolution-form evaluation of `floorEulerSum` on harmonic numbers: valid for all complex
parameters `μ, l : ℂ` and `1 ≤ n`. -/
theorem bin_fl_har (μ l : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    floorEulerSum n μ l (fun k ↦ (harmonic k : ℂ)) =
      (n : ℂ) * μ / 2 * (l + μ) ^ (n - 1) * (harmonic n : ℂ) -
        1 / 4 * ((l + μ) ^ n - (l - μ) ^ n) * (harmonic n : ℂ) -
        μ / 4 * (∑ k ∈ range n,
          ((l + μ) ^ k - (l - μ) ^ k) * l ^ (n - 1 - k) * (harmonic (n - 1 - k) : ℂ)) -
        μ ^ 2 / 2 * (∑ k ∈ range (n - 1),
          (k + 1 : ℂ) * (l + μ) ^ k * l ^ (n - 2 - k) * (harmonic (n - 2 - k) : ℂ)) := by
  let r : ℝ := 1 / (4 * (‖μ‖ + ‖l‖ + 1))
  let cR : ℕ → ℂ := fun m ↦
    (if m = 0 then 0 else (m : ℂ) * μ / 2 * (l + μ) ^ (m - 1) * (harmonic m : ℂ)) -
      1 / 4 * ((l + μ) ^ m - (l - μ) ^ m) * (harmonic m : ℂ) -
      μ / 4 * (∑ k ∈ range m,
        ((l + μ) ^ k - (l - μ) ^ k) * l ^ (m - 1 - k) * (harmonic (m - 1 - k) : ℂ)) -
      μ ^ 2 / 2 * (∑ k ∈ range (m - 1),
        (k + 1 : ℂ) * (l + μ) ^ k * l ^ (m - 2 - k) * (harmonic (m - 2 - k) : ℂ))
  have hcR_series : ∀ z : ℂ, ‖z‖ < r →
      HasSum (fun m : ℕ ↦ cR m * z ^ m)
        (μ * z / 2 * (1 - Complex.log (1 - (l + μ) * z) + Complex.log (1 - l * z)) /
            (1 - (l + μ) * z) ^ 2 -
          1 / 4 *
            ((-Complex.log (1 - (l + μ) * z) + Complex.log (1 - l * z)) / (1 - (l + μ) * z) -
              (-Complex.log (1 - (l - μ) * z) + Complex.log (1 - l * z)) /
                (1 - (l - μ) * z))) := fun z hz ↦ by
    obtain ⟨hlz4, _, hlμz2, hlmμz2⟩ := disc_bounds μ l hz
    have hlz : ‖l * z‖ < 1 := by linarith
    have hlμz : ‖(l + μ) * z‖ < 1 := by linarith
    have hlmμz : ‖(l - μ) * z‖ < 1 := by linarith
    have hG_lp : HasSum (fun m : ℕ ↦ (l + μ) ^ m * z ^ m) (1 - (l + μ) * z)⁻¹ := by
      simpa [mul_pow] using hasSum_geometric_of_norm_lt_one hlμz
    have hG_lm : HasSum (fun m : ℕ ↦ (l - μ) ^ m * z ^ m) (1 - (l - μ) * z)⁻¹ := by
      simpa [mul_pow] using hasSum_geometric_of_norm_lt_one hlmμz
    have hL_l : HasSum (fun m : ℕ ↦ ((harmonic m : ℂ) * l ^ m) * z ^ m)
        (-Complex.log (1 - l * z) / (1 - l * z)) :=
      (hasSum_harmonic_mul_pow_complex hlz).congr_fun fun m ↦ by rw [mul_pow]; ring
    have hL_lp : HasSum (fun m : ℕ ↦ ((harmonic m : ℂ) * (l + μ) ^ m) * z ^ m)
        (-Complex.log (1 - (l + μ) * z) / (1 - (l + μ) * z)) :=
      (hasSum_harmonic_mul_pow_complex hlμz).congr_fun fun m ↦ by rw [mul_pow]; ring
    have hL_lm : HasSum (fun m : ℕ ↦ ((harmonic m : ℂ) * (l - μ) ^ m) * z ^ m)
        (-Complex.log (1 - (l - μ) * z) / (1 - (l - μ) * z)) :=
      (hasSum_harmonic_mul_pow_complex hlmμz).congr_fun fun m ↦ by rw [mul_pow]; ring
    have hPiece1 := hasSum_harmonic_deriv_piece hlμz
    have hPiece2 := (hL_lp.sub hL_lm).mul_left (1 / 4 : ℂ)
    have hG_diff : HasSum (fun m : ℕ ↦ ((l + μ) ^ m - (l - μ) ^ m) * z ^ m)
        ((1 - (l + μ) * z)⁻¹ - (1 - (l - μ) * z)⁻¹) := by
      simpa [sub_mul] using hG_lp.sub hG_lm
    have hG_diff_norm : Summable fun m : ℕ ↦ ‖((l + μ) ^ m - (l - μ) ^ m) * z ^ m‖ := by
      refine ((summable_norm_pow_mul_pow hlμz).add (summable_norm_pow_mul_pow hlmμz)
        ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by rw [sub_mul]; exact norm_sub_le _ _
    have hPiece3 := (hasSum_mul_z_shift (hasSum_cauchy_pow hG_diff hG_diff_norm hL_l
      (summable_norm_harmonic_mul_pow hlz))).mul_left (μ / 4)
    have hPiece4 := (hasSum_mul_z_shift (hasSum_mul_z_shift
      (hasSum_cauchy_pow (hasSum_succ_mul_pow hlμz) (summable_norm_succ_mul_pow hlμz) hL_l
        (summable_norm_harmonic_mul_pow hlz)))).mul_left (μ ^ 2 / 2)
    have hcomb := ((hPiece1.sub hPiece2).sub hPiece3).sub hPiece4
    set X : ℂ := 1 - l * z
    set P : ℂ := 1 - (l + μ) * z
    set M : ℂ := 1 - (l - μ) * z
    have hne_l : X ≠ 0 := one_sub_ne_zero_of_norm_lt hlz
    have hne_lp : P ≠ 0 := one_sub_ne_zero_of_norm_lt hlμz
    have hne_lm : M ≠ 0 := one_sub_ne_zero_of_norm_lt hlmμz
    have hval_eq :
        μ / 2 * (z * (P⁻¹ * P⁻¹ + P⁻¹ * (-Complex.log P / P))) -
          1 / 4 * (-Complex.log P / P - -Complex.log M / M) -
          μ / 4 * (z * ((P⁻¹ - M⁻¹) * (-Complex.log X / X))) -
          μ ^ 2 / 2 * (z * (z * ((P⁻¹ * P⁻¹) * (-Complex.log X / X)))) =
        μ * z / 2 * (1 - Complex.log P + Complex.log X) / P ^ 2 -
          1 / 4 *
            ((-Complex.log P + Complex.log X) / P - (-Complex.log M + Complex.log X) / M) := by
      field_simp
      dsimp [X, P, M]
      ring
    rw [hval_eq] at hcomb
    refine hcomb.congr_fun fun m ↦ ?_
    dsimp [cR]
    have ht3 : (if m = 0 then 0 else ∑ k ∈ range (m - 1 + 1),
        ((l + μ) ^ k - (l - μ) ^ k) * ((harmonic (m - 1 - k) : ℂ) * l ^ (m - 1 - k))) =
        ∑ k ∈ range m,
          ((l + μ) ^ k - (l - μ) ^ k) * l ^ (m - 1 - k) * (harmonic (m - 1 - k) : ℂ) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · simp only [hm0, ↓reduceIte, Nat.sub_add_cancel (Nat.pos_iff_ne_zero.mpr hm0)]
        exact sum_congr rfl fun k _ ↦ by ring
    have ht4 : (if m = 0 then 0 else if m - 1 = 0 then 0 else ∑ k ∈ range (m - 1 - 1 + 1),
        ((k + 1 : ℂ) * (l + μ) ^ k) * ((harmonic (m - 1 - 1 - k) : ℂ) * l ^ (m - 1 - 1 - k))) =
        ∑ k ∈ range (m - 1),
          (k + 1 : ℂ) * (l + μ) ^ k * l ^ (m - 2 - k) * (harmonic (m - 2 - k) : ℂ) := by
      rcases m with _ | _ | q
      · simp
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          show q + 1 + 1 - 2 = q by omega]
        exact sum_congr rfl fun k _ ↦ by ring
    rw [ht3, ht4]
    ring
  have heq := eq_of_forall_hasSum_pow (by positivity : 0 < r)
    (fun _ hz ↦ floorEulerSum_harmonic_generating μ l hz) hcR_series n
  have hn0 : n ≠ 0 := by omega
  simpa [cR, hn0] using heq

/-- Real convolution-form evaluation of `floorEulerSum` on harmonic numbers: valid for all real
parameters `μ, l : ℝ` and `1 ≤ n`. -/
theorem bin_fl_har_real (μ l : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    floorEulerSum n μ l (fun k ↦ (harmonic k : ℝ)) =
      (n : ℝ) * μ / 2 * (l + μ) ^ (n - 1) * (harmonic n : ℝ) -
        1 / 4 * ((l + μ) ^ n - (l - μ) ^ n) * (harmonic n : ℝ) -
        μ / 4 * (∑ k ∈ range n,
          ((l + μ) ^ k - (l - μ) ^ k) * l ^ (n - 1 - k) * (harmonic (n - 1 - k) : ℝ)) -
        μ ^ 2 / 2 * (∑ k ∈ range (n - 1),
          (k + 1 : ℝ) * (l + μ) ^ k * l ^ (n - 2 - k) * (harmonic (n - 2 - k) : ℝ)) := by
  apply Complex.ofReal_injective
  have hc := bin_fl_har (μ : ℂ) (l : ℂ) hn
  have hlhs : (((floorEulerSum n μ l (fun k ↦ (harmonic k : ℝ)) : ℝ) : ℂ)) =
      floorEulerSum n (μ : ℂ) (l : ℂ) (fun k ↦ (harmonic k : ℂ)) := by
    rw [floorEulerSum_def, floorEulerSum_def]; push_cast; rfl
  rw [hlhs, hc]
  push_cast; rfl

/-! ### Section 4: Boyadzhiev Series and Proposition 6 (`\eqref{bin_fl_har2}`) -/

/-- Boyadzhiev's logarithmic quotient generating series: for `‖α * z‖ < 1` and `‖β * z‖ < 1`,
`\sum_{n=0}^\infty (\sum_{k=1}^n \alpha^k \beta^{n-k} / k) z^n` equals
`-\log(1 - \alpha z) / (1 - \beta z)`. -/
theorem boyadzhiev_log_div_hasSum {α β z : ℂ} (hα : ‖α * z‖ < 1) (hβ : ‖β * z‖ < 1) :
    HasSum (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, α ^ k * β ^ (n - k) / (k : ℂ)) * z ^ n)
      (-Complex.log (1 - α * z) / (1 - β * z)) := by
  let u : ℕ → ℂ := fun j ↦ (α * z) ^ (j + 1) / ((j + 1 : ℕ) : ℂ)
  let v : ℕ → ℂ := fun j ↦ (β * z) ^ j
  have hu : HasSum u (-Complex.log (1 - α * z)) := by
    simpa [u] using Complex.hasSum_taylorSeries_neg_log' hα
  have hv : HasSum v (1 - β * z)⁻¹ := hasSum_geometric_of_norm_lt_one hβ
  have hv_norm : Summable fun j : ℕ ↦ ‖v j‖ := by
    simpa [v, norm_pow] using summable_geometric_of_lt_one (norm_nonneg (β * z)) hβ
  have hu_norm : Summable fun j : ℕ ↦ ‖u j‖ := by
    refine (summable_geometric_of_lt_one (norm_nonneg (α * z)) hα).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    dsimp [u]
    rw [norm_div, norm_pow, Complex.norm_natCast, pow_succ]
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    exact (div_le_self (by positivity) hj1).trans (mul_le_of_le_one_right (by positivity) hα.le)
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hu_norm hv_norm
  rw [hu.tsum_eq, hv.tsum_eq, ← div_eq_mul_inv] at hcauchy
  rw [← hasSum_nat_add_iff' 1, sum_range_one]
  simp only [Icc_eq_empty (by decide : ¬1 ≤ 0), sum_empty, pow_zero, mul_one, sub_zero]
  refine hcauchy.congr_fun fun m ↦ ?_
  rw [sum_Icc_one_eq_sum_range (fun k ↦ α ^ k * β ^ (m + 1 - k) / (k : ℂ)) (m + 1), sum_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  dsimp [u, v]
  rw [Nat.succ_sub_succ_eq_sub, mul_pow, mul_pow, show z ^ (m + 1) = z ^ (j + 1) * z ^ (m - j) by
    rw [← pow_add]; congr 1; omega]
  ring

private lemma summable_norm_boyadzhiev {α β z : ℂ} (hα : ‖α * z‖ < 1) (hβ : ‖β * z‖ < 1) :
    Summable fun n : ℕ ↦ ‖(∑ k ∈ Icc 1 n, α ^ k * β ^ (n - k) / (k : ℂ)) * z ^ n‖ := by
  have h1 : Summable fun k : ℕ ↦ ‖‖α * z‖ ^ k‖ := by
    simpa [abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using
      summable_geometric_of_lt_one (norm_nonneg (α * z)) hα
  have h2 : Summable fun k : ℕ ↦ ‖‖β * z‖ ^ k‖ := by
    simpa [abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using
      summable_geometric_of_lt_one (norm_nonneg (β * z)) hβ
  have hg : Summable fun n : ℕ ↦ ∑ k ∈ range (n + 1), ‖α * z‖ ^ k * ‖β * z‖ ^ (n - k) :=
    (summable_norm_sum_mul_range_of_summable_norm h1 h2).congr fun n ↦
      Real.norm_of_nonneg (sum_nonneg fun k _ ↦ by positivity)
  refine hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [sum_mul]
  have hsub : Icc 1 n ⊆ range (n + 1) :=
    fun k hk ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k hk ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity))
  have hk_le : k ≤ n := (mem_Icc.mp hk).2
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
  rw [show α ^ k * β ^ (n - k) / (k : ℂ) * z ^ n = (α * z) ^ k * (β * z) ^ (n - k) / (k : ℂ) by
    rw [mul_pow, mul_pow, show z ^ n = z ^ k * z ^ (n - k) by
      rw [← pow_add, Nat.add_sub_of_le hk_le]]; ring,
    norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  exact div_le_self (by positivity) hk_pos

/-- Cleared geometric progression identity over `Icc 1 n`: in any commutative ring,
`(a - b) * \sum_{k=1}^n a^k b^{n-k} = a (a^n - b^n)`. -/
theorem sum_Icc_pow_mul_pow {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (a - b) * ∑ k ∈ Icc 1 n, a ^ k * b ^ (n - k) = a * (a ^ n - b ^ n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos m), Nat.sub_self, pow_zero, mul_one]
    have hsplit : ∑ k ∈ Icc 1 m, a ^ k * b ^ (m + 1 - k) =
        b * ∑ k ∈ Icc 1 m, a ^ k * b ^ (m - k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := (mem_Icc.mp hk).2
      rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]; ring
    rw [hsplit, mul_add]
    linear_combination b * ih

/-- Unconditional polynomial Knuth-Boyadzhiev evaluation of `floorEulerSum` on harmonic numbers:
valid for all complex parameters `μ, l : ℂ` (including `l + μ = 0`) and `1 ≤ n`. -/
theorem bin_fl_har2_poly (μ l : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    floorEulerSum n μ l (fun k ↦ (harmonic k : ℂ)) =
      (n : ℂ) * μ / 2 * (l + μ) ^ (n - 1) * (harmonic n : ℂ) -
        (n : ℂ) * μ / 2 * (∑ k ∈ Icc 1 (n - 1), l ^ k * (l + μ) ^ (n - 1 - k) / (k : ℂ)) -
        l / 2 * (l ^ (n - 1) - (l + μ) ^ (n - 1)) -
        1 / 4 * ((l + μ) ^ n - (l - μ) ^ n) * (harmonic n : ℂ) +
        1 / 4 * ∑ k ∈ Icc 1 n, l ^ k / (k : ℂ) * ((l + μ) ^ (n - k) - (l - μ) ^ (n - k)) := by
  let r : ℝ := 1 / (4 * (‖μ‖ + ‖l‖ + 1))
  let cR : ℕ → ℂ := fun m ↦
    (if m = 0 then 0 else (m : ℂ) * μ / 2 * (l + μ) ^ (m - 1) * (harmonic m : ℂ)) -
      (if m = 0 then 0 else
        (m : ℂ) * μ / 2 * (∑ k ∈ Icc 1 (m - 1), l ^ k * (l + μ) ^ (m - 1 - k) / (k : ℂ)) +
          l / 2 * (l ^ (m - 1) - (l + μ) ^ (m - 1))) -
      1 / 4 * ((l + μ) ^ m - (l - μ) ^ m) * (harmonic m : ℂ) +
      1 / 4 * ∑ k ∈ Icc 1 m, l ^ k / (k : ℂ) * ((l + μ) ^ (m - k) - (l - μ) ^ (m - k))
  have hconv_boy : ∀ m : ℕ,
      ∑ j ∈ range (m + 1), (l + μ) ^ j *
          (∑ k ∈ Icc 1 (m - j), l ^ k * (l + μ) ^ (m - j - k) / (k : ℂ)) =
        ∑ k ∈ Icc 1 m, ((m + 1 - k : ℕ) : ℂ) * (l ^ k * (l + μ) ^ (m - k) / (k : ℂ)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ q ih =>
      rw [sum_range_succ' (fun j ↦ (l + μ) ^ j *
        (∑ k ∈ Icc 1 (q + 1 - j), l ^ k * (l + μ) ^ (q + 1 - j - k) / (k : ℂ))),
        pow_zero, one_mul, Nat.sub_zero]
      have hshift : ∑ j ∈ range (q + 1), (l + μ) ^ (j + 1) *
            (∑ k ∈ Icc 1 (q + 1 - (j + 1)), l ^ k * (l + μ) ^ (q + 1 - (j + 1) - k) / (k : ℂ)) =
          (l + μ) * ∑ j ∈ range (q + 1), (l + μ) ^ j *
            (∑ k ∈ Icc 1 (q - j), l ^ k * (l + μ) ^ (q - j - k) / (k : ℂ)) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by rw [Nat.succ_sub_succ_eq_sub, pow_succ]; ring
      rw [hshift, ih, mul_sum, sum_Icc_succ_top (Nat.succ_pos q),
        sum_Icc_succ_top (Nat.succ_pos q), ← add_assoc, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun x hx ↦ ?_
        have hx_le : x ≤ q := (mem_Icc.mp hx).2
        have hqx1 : ((q + 1 - x : ℕ) : ℂ) = ((q - x : ℕ) : ℂ) + 1 := by
          exact_mod_cast (by omega : q + 1 - x = (q - x) + 1)
        have hqx2 : ((q + 1 + 1 - x : ℕ) : ℂ) = ((q - x : ℕ) : ℂ) + 2 := by
          exact_mod_cast (by omega : q + 1 + 1 - x = (q - x) + 2)
        have hpow : (l + μ) ^ (q + 1 - x) = (l + μ) ^ (q - x) * (l + μ) := by
          rw [show q + 1 - x = (q - x) + 1 by omega, pow_succ]
        rw [hqx2, hqx1, hpow]; ring
      · rw [show q + 1 + 1 - (q + 1) = 1 by omega]; simp
  have hcR_series : ∀ z : ℂ, ‖z‖ < r →
      HasSum (fun m : ℕ ↦ cR m * z ^ m)
        (μ * z / 2 * (1 - Complex.log (1 - (l + μ) * z) + Complex.log (1 - l * z)) /
            (1 - (l + μ) * z) ^ 2 -
          1 / 4 *
            ((-Complex.log (1 - (l + μ) * z) + Complex.log (1 - l * z)) / (1 - (l + μ) * z) -
              (-Complex.log (1 - (l - μ) * z) + Complex.log (1 - l * z)) /
                (1 - (l - μ) * z))) := fun z hz ↦ by
    obtain ⟨hlz4, _, hlμz2, hlmμz2⟩ := disc_bounds μ l hz
    have hlz : ‖l * z‖ < 1 := by linarith
    have hlμz : ‖(l + μ) * z‖ < 1 := by linarith
    have hlmμz : ‖(l - μ) * z‖ < 1 := by linarith
    have hG_lp : HasSum (fun m : ℕ ↦ (l + μ) ^ m * z ^ m) (1 - (l + μ) * z)⁻¹ := by
      simpa [mul_pow] using hasSum_geometric_of_norm_lt_one hlμz
    have hL_lp : HasSum (fun m : ℕ ↦ ((harmonic m : ℂ) * (l + μ) ^ m) * z ^ m)
        (-Complex.log (1 - (l + μ) * z) / (1 - (l + μ) * z)) :=
      (hasSum_harmonic_mul_pow_complex hlμz).congr_fun fun m ↦ by rw [mul_pow]; ring
    have hL_lm : HasSum (fun m : ℕ ↦ ((harmonic m : ℂ) * (l - μ) ^ m) * z ^ m)
        (-Complex.log (1 - (l - μ) * z) / (1 - (l - μ) * z)) :=
      (hasSum_harmonic_mul_pow_complex hlmμz).congr_fun fun m ↦ by rw [mul_pow]; ring
    have hB_lp := boyadzhiev_log_div_hasSum hlz hlμz
    have hB_lm := boyadzhiev_log_div_hasSum hlz hlmμz
    have hPiece1 := hasSum_harmonic_deriv_piece hlμz
    have hGB_lp := (hasSum_cauchy_pow hG_lp (summable_norm_pow_mul_pow hlμz) hB_lp
      (summable_norm_boyadzhiev hlz hlμz)).congr_fun fun m ↦ by rw [hconv_boy m]
    have hPieceB := (hasSum_mul_z_shift hGB_lp).mul_left (μ / 2)
    have hPiece2 := (hL_lp.sub hL_lm).mul_left (1 / 4 : ℂ)
    have hPiece3 := (hB_lp.sub hB_lm).mul_left (1 / 4 : ℂ)
    have hcomb := ((hPiece1.sub hPieceB).sub hPiece2).add hPiece3
    set X : ℂ := 1 - l * z
    set P : ℂ := 1 - (l + μ) * z
    set M : ℂ := 1 - (l - μ) * z
    have hne_lp : P ≠ 0 := one_sub_ne_zero_of_norm_lt hlμz
    have hne_lm : M ≠ 0 := one_sub_ne_zero_of_norm_lt hlmμz
    have hval_eq :
        μ / 2 * (z * (P⁻¹ * P⁻¹ + P⁻¹ * (-Complex.log P / P))) -
          μ / 2 * (z * (P⁻¹ * (-Complex.log X / P))) -
          1 / 4 * (-Complex.log P / P - -Complex.log M / M) +
          1 / 4 * (-Complex.log X / P - -Complex.log X / M) =
        μ * z / 2 * (1 - Complex.log P + Complex.log X) / P ^ 2 -
          1 / 4 *
            ((-Complex.log P + Complex.log X) / P - (-Complex.log M + Complex.log X) / M) := by
      field_simp
      ring
    rw [hval_eq] at hcomb
    refine hcomb.congr_fun fun m ↦ ?_
    dsimp [cR]
    have htB : μ / 2 * ((if m = 0 then 0 else
          ∑ k ∈ Icc 1 (m - 1), ((m - 1 + 1 - k : ℕ) : ℂ) *
            (l ^ k * (l + μ) ^ (m - 1 - k) / (k : ℂ))) * z ^ m) =
        (if m = 0 then 0 else
          (m : ℂ) * μ / 2 * (∑ k ∈ Icc 1 (m - 1), l ^ k * (l + μ) ^ (m - 1 - k) / (k : ℂ)) +
            l / 2 * (l ^ (m - 1) - (l + μ) ^ (m - 1))) * z ^ m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_iff_ne_zero.mpr hm0)
        simp only [hm0, ↓reduceIte, hm_sub]
        have hsplit_sum : ∑ k ∈ Icc 1 (m - 1), ((m - k : ℕ) : ℂ) *
              (l ^ k * (l + μ) ^ (m - 1 - k) / (k : ℂ)) =
            (m : ℂ) * (∑ k ∈ Icc 1 (m - 1), l ^ k * (l + μ) ^ (m - 1 - k) / (k : ℂ)) -
              ∑ k ∈ Icc 1 (m - 1), l ^ k * (l + μ) ^ (m - 1 - k) := by
          rw [mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun k hk ↦ ?_
          set kc : ℂ := (k : ℂ)
          have hkc : kc ≠ 0 := by dsimp [kc]; exact_mod_cast (by have := (mem_Icc.mp hk).1; omega)
          have hk_le : k ≤ m := by have := (mem_Icc.mp hk).2; omega
          rw [Nat.cast_sub hk_le]
          field_simp
          dsimp [kc]; ring
        have hgeom := sum_Icc_pow_mul_pow l (l + μ) (m - 1)
        rw [hsplit_sum]
        linear_combination (z ^ m / 2) * hgeom
    have ht3 : ∑ k ∈ Icc 1 m, l ^ k / (k : ℂ) * ((l + μ) ^ (m - k) - (l - μ) ^ (m - k)) =
        (∑ k ∈ Icc 1 m, l ^ k * (l + μ) ^ (m - k) / (k : ℂ)) -
          ∑ k ∈ Icc 1 m, l ^ k * (l - μ) ^ (m - k) / (k : ℂ) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ ↦ by ring
    rw [htB, ht3]
    ring
  have heq := eq_of_forall_hasSum_pow (by positivity : 0 < r)
    (fun _ hz ↦ floorEulerSum_harmonic_generating μ l hz) hcR_series n
  have hn0 : n ≠ 0 := by omega
  simp only [cR, hn0, ↓reduceIte] at heq
  linear_combination heq

/-- Knuth-Boyadzhiev evaluation of `floorEulerSum` on harmonic numbers: valid for `1 ≤ n` and
`l + μ ≠ 0`. -/
theorem bin_fl_har2 {μ l : ℂ} {n : ℕ} (hn : 1 ≤ n) (hlμ : l + μ ≠ 0) :
    floorEulerSum n μ l (fun k ↦ (harmonic k : ℂ)) =
      (n : ℂ) * μ / 2 * (l + μ) ^ (n - 1) *
          ((harmonic n : ℂ) - ∑ k ∈ Icc 1 (n - 1), 1 / (k : ℂ) * (l / (l + μ)) ^ k) -
        l / 2 * (l ^ (n - 1) - (l + μ) ^ (n - 1)) -
        1 / 4 * ((l + μ) ^ n - (l - μ) ^ n) * (harmonic n : ℂ) +
        1 / 4 * ∑ k ∈ Icc 1 n, l ^ k / (k : ℂ) * ((l + μ) ^ (n - k) - (l - μ) ^ (n - k)) := by
  rw [bin_fl_har2_poly μ l hn]
  have hfactor : (l + μ) ^ (n - 1) * (∑ k ∈ Icc 1 (n - 1), 1 / (k : ℂ) * (l / (l + μ)) ^ k) =
      ∑ k ∈ Icc 1 (n - 1), l ^ k * (l + μ) ^ (n - 1 - k) / (k : ℂ) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n - 1 := (mem_Icc.mp hk).2
    set Q : ℂ := (l + μ) ^ k
    have hQ : Q ≠ 0 := pow_ne_zero k hlμ
    set kc : ℂ := (k : ℂ)
    have hkc : kc ≠ 0 := by dsimp [kc]; exact_mod_cast (by have := (mem_Icc.mp hk).1; omega)
    rw [div_pow, show (l + μ) ^ (n - 1) = (l + μ) ^ (n - 1 - k) * Q by
      dsimp [Q]; rw [← pow_add, Nat.sub_add_cancel hk_le]]
    field_simp
    dsimp [Q]; ring
  linear_combination ((n : ℂ) * μ / 2) * hfactor

private lemma bin_fl_har2_real {μ l : ℝ} {n : ℕ} (hn : 1 ≤ n) (hlμ : l + μ ≠ 0) :
    floorEulerSum n μ l (fun k ↦ (harmonic k : ℝ)) =
      (n : ℝ) * μ / 2 * (l + μ) ^ (n - 1) *
          ((harmonic n : ℝ) - ∑ k ∈ Icc 1 (n - 1), 1 / (k : ℝ) * (l / (l + μ)) ^ k) -
        l / 2 * (l ^ (n - 1) - (l + μ) ^ (n - 1)) -
        1 / 4 * ((l + μ) ^ n - (l - μ) ^ n) * (harmonic n : ℝ) +
        1 / 4 * ∑ k ∈ Icc 1 n, l ^ k / (k : ℝ) * ((l + μ) ^ (n - k) - (l - μ) ^ (n - k)) := by
  apply Complex.ofReal_injective
  have hc := bin_fl_har2 hn (show (l : ℂ) + (μ : ℂ) ≠ 0 by exact_mod_cast hlμ)
  have hlhs : (((floorEulerSum n μ l (fun k ↦ (harmonic k : ℝ)) : ℝ) : ℂ)) =
      floorEulerSum n (μ : ℂ) (l : ℂ) (fun k ↦ (harmonic k : ℂ)) := by
    rw [floorEulerSum_def, floorEulerSum_def]; push_cast; rfl
  rw [hlhs, hc]
  push_cast; rfl

/-! ### Section 5: Unweighted and Alternating Binomial Harmonic Corollaries -/

/-- Convolution-form evaluation of `\sum_{k=0}^n \binom{n}{k} \lfloor k/2 \rfloor H_k`:
for `1 ≤ n`, equals `(n - 1) 2^{n-2} H_n - \sum_{k=1}^{n-2} 2^{k-1} (H_{n-1-k} + k H_{n-2-k})`. -/
theorem sum_floor_choose_harmonic_eq_conv {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * (⌊(k : ℝ) / 2⌋ : ℝ) * (harmonic k : ℝ) =
      ((n : ℝ) - 1) * (2 : ℝ) ^ ((n : ℤ) - 2) * (harmonic n : ℝ) -
        ∑ k ∈ Icc 1 (n - 2),
          (2 : ℝ) ^ (k - 1) *
            ((harmonic (n - 1 - k) : ℝ) + (k : ℝ) * (harmonic (n - 2 - k) : ℝ)) := by
  have hlhs : ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * (⌊(k : ℝ) / 2⌋ : ℝ) * (harmonic k : ℝ) =
      floorEulerSum n 1 1 (fun k ↦ (harmonic k : ℝ)) := by
    rw [floorEulerSum_eq_floor_real]; exact sum_congr rfl fun k _ ↦ by ring
  rw [hlhs, bin_fl_har_real 1 1 hn]
  rcases n with _ | _ | m
  · omega
  · simp [harmonic_succ]; norm_num
  · have hpow1 : (1 + 1 : ℝ) ^ (m + 2 - 1) = 2 * (2 : ℝ) ^ m := by
      rw [show m + 2 - 1 = m + 1 by omega, show (1 + 1 : ℝ) = 2 by norm_num, pow_succ']
    have hpow2 : (1 + 1 : ℝ) ^ (m + 2) - (1 - 1 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by
      rw [sub_self, zero_pow (by omega), sub_zero, show (1 + 1 : ℝ) = 2 by norm_num,
        pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]; ring
    have hzpow : (2 : ℝ) ^ (((m + 2 : ℕ) : ℤ) - 2) = (2 : ℝ) ^ m := by
      rw [show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega, zpow_natCast]
    have hsum1 : 1 / 4 * (∑ k ∈ range (m + 2),
          ((1 + 1 : ℝ) ^ k - (1 - 1 : ℝ) ^ k) * 1 ^ (m + 2 - 1 - k) *
            (harmonic (m + 2 - 1 - k) : ℝ)) =
        1 / 2 * ∑ k ∈ Icc 1 m, (2 : ℝ) ^ (k - 1) * (harmonic (m + 1 - k) : ℝ) := by
      rw [sum_range_succ' (fun k ↦
        ((1 + 1 : ℝ) ^ k - (1 - 1 : ℝ) ^ k) * 1 ^ (m + 2 - 1 - k) *
          (harmonic (m + 2 - 1 - k) : ℝ))]
      simp only [pow_zero, sub_self, zero_mul, add_zero, one_pow, mul_one,
        show (1 + 1 : ℝ) = 2 by norm_num, zero_pow (Nat.succ_ne_zero _), sub_zero,
        sum_range_succ (fun k ↦ (2 : ℝ) ^ (k + 1) * (harmonic (m + 2 - 1 - (k + 1)) : ℝ)),
        show m + 2 - 1 - (m + 1) = 0 by omega, harmonic_zero, Rat.cast_zero, mul_zero]
      rw [sum_Icc_one_eq_sum_range, mul_sum, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_cancel, show m + 2 - 1 - (k + 1) = m + 1 - (k + 1) by omega, pow_succ]
      ring
    have hsum2 : 1 ^ 2 / 2 * (∑ k ∈ range (m + 2 - 1),
          (k + 1 : ℝ) * (1 + 1 : ℝ) ^ k * 1 ^ (m + 2 - 2 - k) *
            (harmonic (m + 2 - 2 - k) : ℝ)) =
        1 / 2 * (∑ k ∈ Icc 1 m, (2 : ℝ) ^ (k - 1) * (harmonic (m + 1 - k) : ℝ)) +
          ∑ k ∈ Icc 1 m, (2 : ℝ) ^ (k - 1) * ((k : ℝ) * (harmonic (m - k) : ℝ)) := by
      have hsplit : ∑ k ∈ range (m + 1),
            (k + 1 : ℝ) * (2 : ℝ) ^ k * (harmonic (m - k) : ℝ) =
          (∑ k ∈ range (m + 1), (2 : ℝ) ^ k * (harmonic (m - k) : ℝ)) +
            ∑ k ∈ range (m + 1), (k : ℝ) * (2 : ℝ) ^ k * (harmonic (m - k) : ℝ) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ by ring
      have hp1 : ∑ k ∈ range (m + 1), (2 : ℝ) ^ k * (harmonic (m - k) : ℝ) =
          ∑ k ∈ Icc 1 m, (2 : ℝ) ^ (k - 1) * (harmonic (m + 1 - k) : ℝ) := by
        rw [sum_range_succ (fun k ↦ (2 : ℝ) ^ k * (harmonic (m - k) : ℝ)), Nat.sub_self,
          harmonic_zero, Rat.cast_zero, mul_zero, add_zero, sum_Icc_one_eq_sum_range]
        exact sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub]
      have hp2 : 1 / 2 * ∑ k ∈ range (m + 1), (k : ℝ) * (2 : ℝ) ^ k * (harmonic (m - k) : ℝ) =
          ∑ k ∈ Icc 1 m, (2 : ℝ) ^ (k - 1) * ((k : ℝ) * (harmonic (m - k) : ℝ)) := by
        rw [sum_range_succ' (fun k ↦ (k : ℝ) * (2 : ℝ) ^ k * (harmonic (m - k) : ℝ)),
          Nat.cast_zero, zero_mul, zero_mul, add_zero, sum_Icc_one_eq_sum_range, mul_sum]
        exact sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
        show (1 + 1 : ℝ) = 2 by norm_num, one_pow, mul_one]
      rw [hsplit, mul_add, hp1, hp2]
    rw [hpow1, hpow2, hzpow, show (1 : ℝ) / 4 * _ = _ from hsum1, hsum2,
      show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega]
    have hcomb : ∑ k ∈ Icc 1 m, (2 : ℝ) ^ (k - 1) *
          ((harmonic (m + 1 - k) : ℝ) + (k : ℝ) * (harmonic (m - k) : ℝ)) =
        (∑ k ∈ Icc 1 m, (2 : ℝ) ^ (k - 1) * (harmonic (m + 1 - k) : ℝ)) +
          ∑ k ∈ Icc 1 m, (2 : ℝ) ^ (k - 1) * ((k : ℝ) * (harmonic (m - k) : ℝ)) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ by ring
    rw [hcomb]; push_cast; ring

/-- Series-form evaluation of `\sum_{k=0}^n \binom{n}{k} \lfloor k/2 \rfloor H_k`:
for `1 ≤ n`, equals `(n - 1) 2^{n-2} (H_n - \sum_{k=1}^{n-1} 1 / (k 2^k)) + (2^{n-1} - 1) / 2`. -/
theorem sum_floor_choose_harmonic_eq_series {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * (⌊(k : ℝ) / 2⌋ : ℝ) * (harmonic k : ℝ) =
      ((n : ℝ) - 1) * (2 : ℝ) ^ ((n : ℤ) - 2) *
          ((harmonic n : ℝ) - ∑ k ∈ Icc 1 (n - 1), 1 / ((k : ℝ) * (2 : ℝ) ^ k)) +
        ((2 : ℝ) ^ (n - 1) - 1) / 2 := by
  have hlhs : ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * (⌊(k : ℝ) / 2⌋ : ℝ) * (harmonic k : ℝ) =
      floorEulerSum n 1 1 (fun k ↦ (harmonic k : ℝ)) := by
    rw [floorEulerSum_eq_floor_real]; exact sum_congr rfl fun k _ ↦ by ring
  rw [hlhs, bin_fl_har2_real hn (by norm_num : (1 : ℝ) + 1 ≠ 0)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, show (1 + 1 : ℝ) = 2 by norm_num, sub_self, one_pow]
  have hzpow : (2 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 2) = (2 : ℝ) ^ m / 2 := by
    rw [show ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 by omega, zpow_sub₀ two_ne_zero, zpow_natCast,
      zpow_one]
  have hsum_top : ∑ k ∈ Icc 1 (m + 1), 1 / (k : ℝ) * ((2 : ℝ) ^ (m + 1 - k) - 0 ^ (m + 1 - k)) =
      (2 : ℝ) ^ (m + 1) * ∑ k ∈ Icc 1 m, 1 / ((k : ℝ) * (2 : ℝ) ^ k) := by
    rw [sum_Icc_succ_top (Nat.succ_pos m), mul_sum]
    simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, add_zero]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := (mem_Icc.mp hk).2
    have h0pow : (0 : ℝ) ^ (m + 1 - k) = 0 := zero_pow (by omega)
    set Q : ℝ := (2 : ℝ) ^ k
    have hQ : Q ≠ 0 := by positivity
    set kr : ℝ := (k : ℝ)
    have hkr : kr ≠ 0 := by dsimp [kr]; exact_mod_cast (by have := (mem_Icc.mp hk).1; omega)
    rw [h0pow, sub_zero, show (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1 - k) * Q by
      dsimp [Q]; rw [← pow_add]; congr 1; omega]
    field_simp
  have hsum_inner : ∑ k ∈ Icc 1 m, 1 / (k : ℝ) * (1 / (2 : ℝ)) ^ k =
      ∑ k ∈ Icc 1 m, 1 / ((k : ℝ) * (2 : ℝ) ^ k) :=
    sum_congr rfl fun k _ ↦ by rw [one_div_pow]; ring
  rw [zero_pow (Nat.succ_ne_zero m), sub_zero, hzpow, hsum_top, hsum_inner, pow_succ]
  push_cast; ring

/-- Dyadic harmonic convolution identity: for all `n : ℕ`,
`\sum_{k=0}^n 2^{k-2} H_{n-k} = 2^{n-1} \sum_{k=1}^n 1 / (k 2^k) - H_n / 4`. -/
theorem sum_two_pow_mul_harmonic (n : ℕ) :
    ∑ k ∈ range (n + 1), (2 : ℝ) ^ ((k : ℤ) - 2) * (harmonic (n - k) : ℝ) =
      (2 : ℝ) ^ ((n : ℤ) - 1) * (∑ k ∈ Icc 1 n, 1 / ((k : ℝ) * (2 : ℝ) ^ k)) -
        1 / 4 * (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ' (fun k ↦ (2 : ℝ) ^ ((k : ℤ) - 2) * (harmonic (m + 1 - k) : ℝ)),
      Nat.sub_zero, Nat.cast_zero, zero_sub]
    have hshift : ∑ k ∈ range (m + 1),
          (2 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 2) * (harmonic (m + 1 - (k + 1)) : ℝ) =
        2 * ∑ k ∈ range (m + 1), (2 : ℝ) ^ ((k : ℤ) - 2) * (harmonic (m - k) : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub,
        show ((k + 1 : ℕ) : ℤ) - 2 = 1 + ((k : ℤ) - 2) by omega,
        zpow_add₀ two_ne_zero, zpow_one]; ring
    rw [hshift, ih, sum_Icc_succ_top (Nat.succ_pos m), harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast]
    have hz1 : (2 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 1) = (2 : ℝ) ^ m := by
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast]
    have hz2 : 2 * (2 : ℝ) ^ ((m : ℤ) - 1) = (2 : ℝ) ^ m := by
      rw [← zpow_one_add₀ two_ne_zero, show 1 + ((m : ℤ) - 1) = (m : ℤ) by omega, zpow_natCast]
    have hexpand : 2 * ((2 : ℝ) ^ ((m : ℤ) - 1) *
          (∑ k ∈ Icc 1 m, 1 / ((k : ℝ) * (2 : ℝ) ^ k)) - 1 / 4 * (harmonic m : ℝ)) =
        (2 : ℝ) ^ m * (∑ k ∈ Icc 1 m, 1 / ((k : ℝ) * (2 : ℝ) ^ k)) -
          1 / 2 * (harmonic m : ℝ) := by
      rw [mul_sub, ← mul_assoc, hz2]; ring
    have hlast : (2 : ℝ) ^ m * (1 / (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1))) =
        1 / (2 * ((m + 1 : ℕ) : ℝ)) := by
      set Q : ℝ := (2 : ℝ) ^ m
      have hQ : Q ≠ 0 := by positivity
      rw [pow_succ, show (2 : ℝ) ^ m = Q from rfl]
      field_simp
    rw [hz1, show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num, hexpand,
      mul_add ((2 : ℝ) ^ m), hlast]
    set d : ℝ := ((m + 1 : ℕ) : ℝ)
    have hd : d ≠ 0 := by positivity
    field_simp
    ring

/-- Counterexample and repair for the lower summation index in the alternating harmonic identity:
for all `2 ≤ n`, specializing `bin_fl_har` to `μ = -1, l = 1` gives the convolution sum starting
at `k = 0` (`range n`); at `n = 2`, the true value is `3 / 2` whereas starting at `k = 1`
(`Icc 1 (2 - 1)`) gives `7 / 4 ≠ 3 / 2`. -/
theorem erratum_harmonic_cor_proof_step :
    (∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ range (n + 1),
          (Nat.choose n k : ℝ) * (⌊(k : ℝ) / 2⌋ : ℝ) * (-1 : ℝ) ^ k * (harmonic k : ℝ) =
        1 / 4 * ((2 : ℝ) ^ n * (harmonic n : ℝ) + (harmonic (n - 1) : ℝ) -
          2 * (harmonic (n - 2) : ℝ)) -
          ∑ k ∈ range n, (2 : ℝ) ^ ((k : ℤ) - 2) * (harmonic (n - 1 - k) : ℝ)) ∧
    (∑ k ∈ range (2 + 1),
        (Nat.choose 2 k : ℝ) * (⌊(k : ℝ) / 2⌋ : ℝ) * (-1 : ℝ) ^ k * (harmonic k : ℝ) = 3 / 2 ∧
      1 / 4 * ((2 : ℝ) ^ 2 * (harmonic 2 : ℝ) + (harmonic (2 - 1) : ℝ) -
        2 * (harmonic (2 - 2) : ℝ)) -
        ∑ k ∈ Icc (1 : ℕ) (2 - 1), (2 : ℝ) ^ ((k : ℤ) - 2) * (harmonic (2 - 1 - k) : ℝ) = 7 / 4 ∧
      (7 / 4 : ℝ) ≠ 3 / 2) := by
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have hlhs : ∑ k ∈ range (n + 1),
          (Nat.choose n k : ℝ) * (⌊(k : ℝ) / 2⌋ : ℝ) * (-1 : ℝ) ^ k * (harmonic k : ℝ) =
        floorEulerSum n (-1) 1 (fun k ↦ (harmonic k : ℝ)) := by
      rw [floorEulerSum_eq_floor_real]; exact sum_congr rfl fun k _ ↦ by ring
    rw [hlhs, bin_fl_har_real (-1) 1 (by omega : 1 ≤ n)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, add_neg_cancel,
      show (1 - (-1) : ℝ) = 2 by norm_num, one_pow, mul_one, zero_pow (Nat.succ_ne_zero _)]
    have hterm3 : ∑ k ∈ range (m + 2),
          ((0 : ℝ) ^ k - (2 : ℝ) ^ k) * (harmonic (m + 1 - k) : ℝ) =
        (harmonic (m + 1) : ℝ) -
          4 * ∑ k ∈ range (m + 2), (2 : ℝ) ^ ((k : ℤ) - 2) * (harmonic (m + 1 - k) : ℝ) := by
      rw [sum_range_succ' (fun k ↦ ((0 : ℝ) ^ k - (2 : ℝ) ^ k) * (harmonic (m + 1 - k) : ℝ)),
        sum_range_succ' (fun k ↦ (2 : ℝ) ^ ((k : ℤ) - 2) * (harmonic (m + 1 - k) : ℝ))]
      simp only [pow_zero, sub_self, zero_mul, add_zero, Nat.sub_zero, Nat.cast_zero, zero_sub,
        show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num, mul_add, mul_sum]
      have htail : ∑ k ∈ range (m + 1),
            ((0 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (k + 1)) * (harmonic (m + 1 - (k + 1)) : ℝ) =
          -(∑ k ∈ range (m + 1),
            4 * ((2 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 2) * (harmonic (m + 1 - (k + 1)) : ℝ))) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [zero_pow (Nat.succ_ne_zero k), zero_sub,
          show ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 by omega, zpow_sub₀ two_ne_zero,
          zpow_natCast, zpow_one, pow_succ]
        ring
      rw [htail]; ring
    have hterm4 : ∑ k ∈ range (m + 1),
          (k + 1 : ℝ) * (0 : ℝ) ^ k * (harmonic (m - k) : ℝ) = (harmonic m : ℝ) := by
      rw [sum_range_succ' (fun k ↦ (k + 1 : ℝ) * (0 : ℝ) ^ k * (harmonic (m - k) : ℝ)),
        Nat.cast_zero, zero_add, pow_zero, one_mul, one_mul, Nat.sub_zero]
      have hzero : ∑ k ∈ range m,
          ((k + 1 : ℕ) + 1 : ℝ) * (0 : ℝ) ^ (k + 1) * (harmonic (m - (k + 1)) : ℝ) = 0 :=
        sum_eq_zero fun k _ ↦ by rw [zero_pow (Nat.succ_ne_zero k)]; ring
      rw [hzero, zero_add]
    rw [hterm3, hterm4]; ring
  · have hf0 : ⌊(0 : ℝ) / 2⌋ = 0 := by norm_num
    have hf1 : ⌊(1 : ℝ) / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    have hf2 : ⌊(2 : ℝ) / 2⌋ = 1 := by norm_num
    have hh1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic_succ]
    have hh2 : (harmonic 2 : ℝ) = 3 / 2 := by norm_num [harmonic_succ]
    refine ⟨?_, ?_, by norm_num⟩
    · simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
        hf0, hf1, hf2, hh1, hh2]
      norm_num
    · rw [show (2 : ℕ) - 1 = 1 by rfl, show (2 : ℕ) - 2 = 0 by rfl, Icc_self, sum_singleton,
        Nat.sub_self, harmonic_zero, Rat.cast_zero, mul_zero, hh1, hh2]
      norm_num

/-- Alternating evaluation `\sum_{k=0}^n \binom{n}{k} \lfloor k/2 \rfloor (-1)^k H_k`:
for `2 ≤ n`, equals `2^{n-2} (H_n - \sum_{k=1}^{n-1} 1 / (k 2^k)) + 1 / (2 (n - 1))`. -/
theorem sum_floor_choose_neg_one_pow_harmonic {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ range (n + 1),
        (Nat.choose n k : ℝ) * (⌊(k : ℝ) / 2⌋ : ℝ) * (-1 : ℝ) ^ k * (harmonic k : ℝ) =
      (2 : ℝ) ^ (n - 2) *
          ((harmonic n : ℝ) - ∑ k ∈ Icc 1 (n - 1), 1 / ((k : ℝ) * (2 : ℝ) ^ k)) +
        1 / (2 * ((n : ℝ) - 1)) := by
  rw [erratum_harmonic_cor_proof_step.1 n hn,
    show range n = range (n - 1 + 1) by congr 1; omega, sum_two_pow_mul_harmonic (n - 1)]
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  have hzpow : (2 : ℝ) ^ (((n - 1 : ℕ) : ℤ) - 1) = (2 : ℝ) ^ (n - 2) := by
    rw [show ((n - 1 : ℕ) : ℤ) - 1 = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast]
  have hpow_n : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega]
    rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]; ring
  have hrec : (harmonic (n - 1) : ℝ) = (harmonic (n - 2) : ℝ) + 1 / ((n : ℝ) - 1) := by
    rw [hn1, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]
    congr 2
    rw [show ((n - 2 + 1 : ℕ) : ℝ) = (n : ℝ) - 1 by
      rw [← hn1, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]]
  rw [hzpow, hpow_n, hrec,
    show (1 : ℝ) / (2 * ((n : ℝ) - 1)) = (1 / 2) * (1 / ((n : ℝ) - 1)) by
      rw [div_mul_div_comm, one_mul]]
  ring

/-- Classical unweighted binomial sum of harmonic numbers:
`\sum_{k=0}^n \binom{n}{k} H_k = 2^n (H_n - \sum_{k=1}^n 1 / (k 2^k))`. -/
theorem sum_choose_harmonic (n : ℕ) :
    ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * (harmonic k : ℝ) =
      (2 : ℝ) ^ n * ((harmonic n : ℝ) - ∑ k ∈ Icc 1 n, 1 / ((k : ℝ) * (2 : ℝ) ^ k)) := by
  have hlhs : ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * (harmonic k : ℝ) =
      ∫ x in (0 : ℝ)..1,
        ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * ((1 - x ^ k) / (1 - x)) := by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (intervalIntegrable_one_sub_pow_div_one_sub k).const_mul _]
    exact sum_congr rfl fun k _ ↦ by
      rw [harmonic_eq_integral k, intervalIntegral.integral_const_mul]
  have hae : ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      (∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * ((1 - x ^ k) / (1 - x))) =
        ∑ j ∈ range n, (2 : ℝ) ^ (n - 1 - j) * (1 + x) ^ j := by
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx _
    have hsub : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
    have hnum1 : ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    have hnum2 : ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * x ^ k = (1 + x) ^ n := by
      rw [add_comm 1 x, add_pow]; exact sum_congr rfl fun k _ ↦ by ring
    have hsum_div : (∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * ((1 - x ^ k) / (1 - x))) =
        ((2 : ℝ) ^ n - (1 + x) ^ n) / (1 - x) := by
      rw [← hnum1, ← hnum2, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun k _ ↦ by ring
    have htel : ∀ m : ℕ, (2 : ℝ) ^ m - (1 + x) ^ m =
        (1 - x) * ∑ j ∈ range m, (2 : ℝ) ^ (m - 1 - j) * (1 + x) ^ j := fun m ↦ by
      induction m with
      | zero => simp
      | succ q ih =>
        rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
        have hstep : ∑ j ∈ range q, (2 : ℝ) ^ (q - j) * (1 + x) ^ j =
            2 * ∑ j ∈ range q, (2 : ℝ) ^ (q - 1 - j) * (1 + x) ^ j := by
          rw [mul_sum]
          refine sum_congr rfl fun j hj ↦ ?_
          have hj_lt : j < q := mem_range.mp hj
          rw [show q - j = (q - 1 - j) + 1 by omega, pow_succ]; ring
        rw [hstep, mul_add, pow_succ (2 : ℝ), pow_succ (1 + x)]
        linear_combination 2 * ih
    rw [hsum_div, htel n, mul_div_cancel_left₀ _ hsub]
  rw [hlhs, intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_finsetSum fun j _ ↦
      (by fun_prop : Continuous fun x : ℝ ↦ (2 : ℝ) ^ (n - 1 - j) * (1 + x) ^ j).intervalIntegrable
        0 1]
  have hint : ∀ j ∈ range n,
      (∫ x in (0 : ℝ)..1, (2 : ℝ) ^ (n - 1 - j) * (1 + x) ^ j) =
        (2 : ℝ) ^ n * ((j + 1 : ℕ) : ℝ)⁻¹ -
          (2 : ℝ) ^ n * (1 / (((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1))) := fun j hj ↦ by
    have hj_lt : j < n := mem_range.mp hj
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ j) 1, integral_pow]
    set Q : ℝ := (2 : ℝ) ^ (j + 1)
    have hQ : Q ≠ 0 := by positivity
    set jr : ℝ := ((j + 1 : ℕ) : ℝ)
    have hjr : jr ≠ 0 := by positivity
    have hpow : (2 : ℝ) ^ (n - 1 - j) * Q = (2 : ℝ) ^ n := by
      dsimp [Q]; rw [← pow_add]; congr 1; omega
    simp only [add_zero, one_pow, show (1 + 1 : ℝ) ^ (j + 1) = Q by norm_num [Q],
      show (j : ℝ) + 1 = jr by push_cast [jr]; rfl]
    rw [← hpow]
    field_simp
  rw [sum_congr rfl hint, sum_sub_distrib, ← mul_sum, ← mul_sum, ← harmonic_cast_eq_sum_range,
    ← mul_sub, sum_Icc_one_eq_sum_range]

/-- Classical alternating binomial sum of harmonic numbers: for `1 ≤ n`,
`\sum_{k=0}^n \binom{n}{k} (-1)^k H_k = -1 / n`. -/
theorem sum_choose_neg_one_pow_harmonic {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * (-1 : ℝ) ^ k * (harmonic k : ℝ) =
      -1 / (n : ℝ) := by
  have hlhs : ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * (-1 : ℝ) ^ k * (harmonic k : ℝ) =
      ∫ x in (0 : ℝ)..1,
        ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * (-1 : ℝ) ^ k * ((1 - x ^ k) / (1 - x)) := by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (intervalIntegrable_one_sub_pow_div_one_sub k).const_mul _]
    exact sum_congr rfl fun k _ ↦ by
      rw [harmonic_eq_integral k, intervalIntegral.integral_const_mul]
  have hae : ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      (∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * (-1 : ℝ) ^ k * ((1 - x ^ k) / (1 - x))) =
        -(1 - x) ^ (n - 1) := by
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx _
    have hsub : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
    have hnum1 : ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * (-1 : ℝ) ^ k = 0 := by
      have hb := add_pow (-1 : ℝ) (1 : ℝ) n
      rw [neg_add_cancel, zero_pow (by omega)] at hb
      exact (sum_congr rfl fun k _ ↦ by ring).trans hb.symm
    have hnum2 : ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * (-1 : ℝ) ^ k * x ^ k =
        (1 - x) ^ n := by
      rw [sub_eq_add_neg, add_comm 1 (-x), add_pow]
      exact sum_congr rfl fun k _ ↦ by rw [neg_eq_neg_one_mul x, mul_pow]; ring
    have hsum_div :
        (∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * (-1 : ℝ) ^ k * ((1 - x ^ k) / (1 - x))) =
          (0 - (1 - x) ^ n) / (1 - x) := by
      rw [← hnum1, ← hnum2, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [hsum_div, zero_sub, show (1 - x) ^ n = (1 - x) * (1 - x) ^ (n - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hn], neg_div, mul_div_cancel_left₀ _ hsub]
  rw [hlhs, intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ -u ^ (n - 1)) 1,
    intervalIntegral.integral_neg, integral_pow, sub_self, sub_zero, Nat.sub_add_cancel hn,
    one_pow, zero_pow (by omega), sub_zero,
    show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel hn]
  ring

/-! ### Section 6: Alternating Harmonic Numbers and Odd Harmonic Corollary -/

/-- The `n`-th alternating harmonic number
`\overline{H}_n = \sum_{j=1}^n \frac{(-1)^{j-1}}{j}`, with `\overline{H}_0 = 0`. -/
noncomputable def altHarmonic (n : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 n, (-1 : ℝ) ^ (j - 1) / (j : ℝ)

/-- Definitional unfolding of `altHarmonic`. -/
theorem altHarmonic_def (n : ℕ) :
    altHarmonic n = ∑ j ∈ Icc 1 n, (-1 : ℝ) ^ (j - 1) / (j : ℝ) := by
  rfl

/-- At `n = 0`, `\overline{H}_0 = 0`. -/
@[simp, grind =]
theorem altHarmonic_zero : altHarmonic 0 = 0 := by
  simp [altHarmonic_def]

/-- Step recursion `\overline{H}_{n+1} = \overline{H}_n + (-1)^n / (n + 1)`. -/
@[simp, grind =]
theorem altHarmonic_succ (n : ℕ) :
    altHarmonic (n + 1) = altHarmonic n + (-1 : ℝ) ^ n / (n + 1 : ℝ) := by
  rw [altHarmonic_def, sum_Icc_succ_top (Nat.succ_pos n), Nat.add_sub_cancel, ← altHarmonic_def]
  push_cast; rfl

/-- Parity identity relating classical, alternating, and odd harmonic numbers:
`H_n + \overline{H}_n = 2 O_{\lfloor (n + 1) / 2 \rfloor}`. -/
theorem harmonic_add_altHarmonic (n : ℕ) :
    (harmonic n : ℝ) + altHarmonic n = 2 * Harmonic.oddHarmonic ((n + 1) / 2) 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, altHarmonic_succ]
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · rw [show (2 * r + 1) / 2 = r by omega] at ih
      rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, Harmonic.oddHarmonic_succ,
        Real.rpow_neg_one, pow_mul, neg_one_sq, one_pow]
      push_cast
      linarith [one_div (2 * (r : ℝ) + 1)]
    · rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega] at ih
      rw [show (2 * r + 1 + 1 + 1) / 2 = r + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow,
        one_mul, pow_one]
      push_cast
      rw [neg_div, one_div]
      linarith

/-- Evaluation of `\sum_{k=0}^n \binom{n}{k} \lfloor k/2 \rfloor (-1)^{n-k} 2^k H_k` in terms of
alternating harmonic numbers: valid for `1 ≤ n`. -/
theorem sum_floor_choose_alt_two_pow_harmonic_eq_alt {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (Nat.choose n k : ℝ) * (⌊(k : ℝ) / 2⌋ : ℝ) * (-1 : ℝ) ^ (n - k) * (2 : ℝ) ^ k *
          (harmonic k : ℝ) =
      (n : ℝ) * ((harmonic (n - 1) : ℝ) + altHarmonic (n - 1)) -
        1 / 4 * ((harmonic n : ℝ) + altHarmonic n) +
        (1 + (-1 : ℝ) ^ (n - 1)) / 2 +
        (-1 : ℝ) ^ n / 4 * (3 : ℝ) ^ n *
          ((harmonic n : ℝ) - ∑ k ∈ Icc 1 n, 1 / ((k : ℝ) * (3 : ℝ) ^ k)) := by
  have hlhs : ∑ k ∈ range (n + 1),
        (Nat.choose n k : ℝ) * (⌊(k : ℝ) / 2⌋ : ℝ) * (-1 : ℝ) ^ (n - k) * (2 : ℝ) ^ k *
          (harmonic k : ℝ) =
      floorEulerSum n 2 (-1) (fun k ↦ (harmonic k : ℝ)) := by
    rw [floorEulerSum_eq_floor_real]; exact sum_congr rfl fun k _ ↦ by ring
  rw [hlhs, bin_fl_har2_real hn (by norm_num : (-1 : ℝ) + 2 ≠ 0)]
  have hrec : (n : ℝ) * (harmonic n : ℝ) = (n : ℝ) * (harmonic (n - 1) : ℝ) + 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    set d : ℝ := ((m + 1 : ℕ) : ℝ)
    have hd : d ≠ 0 := by positivity
    field_simp
  have halt_nm1 : -∑ k ∈ Icc 1 (n - 1), 1 / (k : ℝ) * ((-1 : ℝ) / ((-1 : ℝ) + 2)) ^ k =
      altHarmonic (n - 1) := by
    rw [altHarmonic_def, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.mp hk).1
    rw [Nat.add_sub_cancel, show (-1 : ℝ) / ((-1 : ℝ) + 2) = -1 by norm_num, pow_succ]
    ring
  have hneg3 : ((-1 : ℝ) - 2) ^ n = (-1 : ℝ) ^ n * (3 : ℝ) ^ n := by
    rw [show (-1 : ℝ) - 2 = (-1 : ℝ) * 3 by norm_num, mul_pow]
  have hterm4 : ∑ k ∈ Icc 1 n, (-1 : ℝ) ^ k / (k : ℝ) *
        (((-1 : ℝ) + 2) ^ (n - k) - ((-1 : ℝ) - 2) ^ (n - k)) =
      -altHarmonic n -
        (-1 : ℝ) ^ n * (3 : ℝ) ^ n * ∑ k ∈ Icc 1 n, 1 / ((k : ℝ) * (3 : ℝ) ^ k) := by
    rw [altHarmonic_def, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := (mem_Icc.mp hk).2
    have hsign2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.mp hk).1
    have hsign1 : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) := by rw [pow_succ]; ring
    set Q : ℝ := (3 : ℝ) ^ (j + 1)
    have hQ : Q ≠ 0 := by positivity
    set kr : ℝ := ((j + 1 : ℕ) : ℝ)
    have hkr : kr ≠ 0 := by positivity
    have h3pow : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - (j + 1)) * Q := by
      dsimp [Q]; rw [← pow_add, Nat.sub_add_cancel hk_le]
    rw [Nat.add_sub_cancel, show (-1 : ℝ) + 2 = 1 by norm_num, one_pow,
      show (-1 : ℝ) - 2 = (-1 : ℝ) * 3 by norm_num, mul_pow, mul_sub, mul_one,
      div_mul_eq_mul_div, ← mul_assoc ((-1 : ℝ) ^ (j + 1)), hsign2, hsign1, h3pow]
    field_simp
  rw [hterm4]
  simp only [show (-1 : ℝ) + 2 = 1 by norm_num, one_pow] at halt_nm1 ⊢
  rw [show (n : ℝ) * 2 / 2 * 1 * ((harmonic n : ℝ) - _) =
      (n : ℝ) * (harmonic n : ℝ) + (n : ℝ) * altHarmonic (n - 1) by
    rw [← halt_nm1]; ring, hrec, hneg3]
  ring

/-- Odd-harmonic evaluation of `\sum_{k=0}^n \binom{n}{k} \lfloor k/2 \rfloor (-1)^{n-k} 2^k H_k`:
for `1 ≤ n`, expressed via `Harmonic.oddHarmonic`. -/
theorem sum_floor_choose_alt_two_pow_harmonic {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (Nat.choose n k : ℝ) * (⌊(k : ℝ) / 2⌋ : ℝ) * (-1 : ℝ) ^ (n - k) * (2 : ℝ) ^ k *
          (harmonic k : ℝ) =
      2 * (n : ℝ) * Harmonic.oddHarmonic (n / 2) 1 -
        1 / 2 * Harmonic.oddHarmonic ((n + 1) / 2) 1 +
        (1 + (-1 : ℝ) ^ (n - 1)) / 2 +
        (-1 : ℝ) ^ n / 4 * (3 : ℝ) ^ n *
          ((harmonic n : ℝ) - ∑ k ∈ Icc 1 n, 1 / ((k : ℝ) * (3 : ℝ) ^ k)) := by
  rw [sum_floor_choose_alt_two_pow_harmonic_eq_alt hn, harmonic_add_altHarmonic (n - 1),
    harmonic_add_altHarmonic n, Nat.sub_add_cancel hn]
  ring

end Papers.arxiv_2609_25190

end
