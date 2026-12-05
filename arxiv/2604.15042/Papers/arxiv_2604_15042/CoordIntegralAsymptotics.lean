module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_15042.ZetaLocalFactor

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeBounds.Mertens
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Asymptotic Estimates for 2D Coordinate Integrals and Medium-Prime Sums

This module proves uniform asymptotic bounds and main-term approximations for the separable 2D
coordinate integrals `Papers.arxiv_2604_15042.coordIntegral` across all shifts
$k \in [1, K(x)]$ and Dirichlet weights $m, m' \ge 1$ (with $A$-independent constants), together
with uniform factorial-weighted sum bounds over $j$-element subsets of medium primes
$w(x) < p \le R_k(x, A)$ for both `Papers.arxiv_2604_15042.mediumPrimeAbsIntegral` and
`Papers.arxiv_2604_15042.mediumPrimeCoordIntegral`.

## Main declarations

- `Papers.arxiv_2604_15042.eventually_norm_coordIntegral_le`: uniform upper bound for
  `‖coordIntegral x A k m m'‖` over all $k \in [1, K(x)]$ and $m, m' \ge 1$.
- `Papers.arxiv_2604_15042.eventually_norm_coordIntegral_one_sub_le`: main-term asymptotic for
  `coordIntegral x A k 1 1` uniformly over $k \in [1, K(x)]$.
- `Papers.arxiv_2604_15042.eventually_sum_mediumPrimeAbsIntegral_le`: uniform
  factorial-weighted sum bound for `mediumPrimeAbsIntegral x A k P` over $j$-element sets of
  medium primes $w < p \le R_k(x, A)$ for all $0 \le j \le s \le A \log k$ ($3 \le s$,
  $2 \le k \le K(x)$).
- `Papers.arxiv_2604_15042.eventually_sum_norm_mediumPrimeCoordIntegral_le`: uniform
  factorial-weighted sum bound for `‖mediumPrimeCoordIntegral x A k m m' P‖` over $j$-element
  sets of medium primes $w < p \le R_k(x, A)$ for all $0 \le j \le s \le A \log k$ and
  $m, m' \ge 1$.
- `Papers.arxiv_2604_15042.eventually_sum_norm_mediumPrimeCoordIntegral_one_le`: uniform sum
  bound for singleton medium-prime coordinate integrals at shift $k = 1$.

## Source correspondence

- `main__1_.tex` (v3), Subsection 6.2
  (Lemma `\label{lem:sieve-integral}`) and Subsection 6.3:
  `Papers.arxiv_2604_15042.eventually_norm_coordIntegral_le`,
  `Papers.arxiv_2604_15042.eventually_norm_coordIntegral_one_sub_le`.
- `main__1_.tex` (v3), Subsection 6.4:
  `Papers.arxiv_2604_15042.eventually_sum_mediumPrimeAbsIntegral_le`,
  `Papers.arxiv_2604_15042.eventually_sum_norm_mediumPrimeCoordIntegral_le`,
  `Papers.arxiv_2604_15042.eventually_sum_norm_mediumPrimeCoordIntegral_one_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

open Gevrey

/-! ### 1. Auxiliary Tail, Mertens, and Combinatorial Helpers -/

section Helpers

private lemma norm_one_add_I_mul_le (t : ℝ) : ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ ≤ 1 + |t| :=
  (norm_add_le _ _).trans_eq <| by
    rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_eq_abs]

private lemma norm_gevreySieveKernel_le (t t' : ℝ) :
    ‖gevreySieveKernel t t'‖ ≤
      ((1 + |t|) * (1 + |t'|) / 2) * gevreyAutoconvFourier t * gevreyAutoconvFourier t' := by
  rw [gevreySieveKernel_def, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_real,
    Complex.norm_real, norm_eq_abs, norm_eq_abs, abs_of_nonneg (gevreyAutoconvFourier_nonneg t),
    abs_of_nonneg (gevreyAutoconvFourier_nonneg t')]
  have hden : (2 : ℝ) ≤ ‖(2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ))‖ :=
    (by simp : (2 : ℝ) = |((2 : ℂ) + Complex.I * ((t : ℂ) + (t' : ℂ))).re|).trans_le
      (Complex.abs_re_le_norm _)
  have hdiv := div_le_div₀ (by positivity)
    (mul_le_mul (norm_one_add_I_mul_le t) (norm_one_add_I_mul_le t') (norm_nonneg _)
      (by positivity)) (by norm_num) hden
  have h1 := gevreyAutoconvFourier_nonneg t; have h2 := gevreyAutoconvFourier_nonneg t'; gcongr

private lemma integrable_one_add_abs_mul_exp_neg_sqrt {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ (1 + |t|) * exp (-a * sqrt |t|)) := by
  refine (integrable_inv_one_add_sq.const_mul (4 * (1 + 720 / a ^ 6))).mono'
    (by fun_prop : Continuous fun t : ℝ ↦ (1 + |t|) * exp (-a * sqrt |t|)).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
  have hpoly : (1 + |t|) * (1 + t ^ 2) ≤ 4 * (1 + |t| ^ 3) := by
    have htsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    by_cases h1 : |t| ≤ 1 <;> [nlinarith [pow_nonneg (abs_nonneg t) 3]; nlinarith]
  have h2 : |t| ^ 3 * exp (-a * sqrt |t|) ≤ 720 / a ^ 6 := by
    have hser := pow_div_factorial_le_exp (a * sqrt |t|) (by positivity) 6
    rw [show ((Nat.factorial 6 : ℕ) : ℝ) = 720 by norm_num [Nat.factorial], mul_pow,
      show (sqrt |t|) ^ 6 = |t| ^ 3 by rw [show 6 = 2 * 3 by rfl, pow_mul, sq_sqrt (abs_nonneg t)],
      div_le_iff₀ (by norm_num : (0 : ℝ) < 720)] at hser
    rw [show -a * sqrt |t| = -(a * sqrt |t|) by ring, exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (exp_pos _) (by positivity)]; linarith
  nlinarith [exp_le_one_iff.mpr (by nlinarith [sqrt_nonneg |t|] : -a * sqrt |t| ≤ 0),
    exp_pos (-a * sqrt |t|)]

private lemma measurableSet_box (B : ℝ) : MeasurableSet {q : ℝ × ℝ | |q.1| ≤ B ∧ |q.2| ≤ B} :=
  (measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const).inter
    (measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const)

private lemma setIntegral_compl_box_mul_le {B : ℝ} {f : ℝ → ℝ} (hf_int : Integrable f)
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) :
    ∫ p in ({q : ℝ × ℝ | |q.1| ≤ B ∧ |q.2| ≤ B})ᶜ, f p.1 * f p.2 ≤
      2 * (∫ t : ℝ, f t) * (∫ t in {u : ℝ | B < |u|}, f t) := by
  let Q : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1| ≤ B ∧ |q.2| ≤ B}; let T : Set ℝ := {u : ℝ | B < |u|}
  have hT_meas : MeasurableSet T := measurableSet_lt measurable_const continuous_abs.measurable
  rw [← integral_indicator (measurableSet_box B).compl]
  have hR1 := (hf_int.indicator hT_meas).mul_prod hf_int
  have hR2 := hf_int.mul_prod (hf_int.indicator hT_meas)
  have hT_nn : ∀ u : ℝ, 0 ≤ T.indicator f u := fun u ↦ Set.indicator_nonneg (fun w _ ↦ hf_nn w) u
  have hpt : ∀ p : ℝ × ℝ, Qᶜ.indicator (fun q : ℝ × ℝ ↦ f q.1 * f q.2) p ≤
      T.indicator f p.1 * f p.2 + f p.1 * T.indicator f p.2 := fun p ↦ by
    by_cases hp : p ∈ Qᶜ
    · rw [Set.indicator_of_mem hp]
      rcases not_and_or.mp (hp : ¬ (|p.1| ≤ B ∧ |p.2| ≤ B)) with h1 | h2
      · rw [Set.indicator_of_mem (a := p.1) (lt_of_not_ge h1) f]
        linarith [mul_nonneg (hf_nn p.1) (hT_nn p.2)]
      · rw [Set.indicator_of_mem (a := p.2) (lt_of_not_ge h2) f]
        linarith [mul_nonneg (hT_nn p.1) (hf_nn p.2)]
    · rw [Set.indicator_of_notMem hp]
      exact add_nonneg (mul_nonneg (hT_nn p.1) (hf_nn p.2)) (mul_nonneg (hf_nn p.1) (hT_nn p.2))
  exact ((integral_mono ((hf_int.mul_prod hf_int).indicator (measurableSet_box B).compl)
    (hR1.add hR2) hpt).trans_eq (integral_add hR1 hR2)).trans_eq (by
      rw [integral_prod_mul, integral_prod_mul, integral_indicator hT_meas]; ring)

private lemma exists_gevrey_tail_decay :
    ∃ C_t > 0, ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ B : ℝ, 0 ≤ B →
      (∫ t in {u : ℝ | B < |u|}, (1 + |t|) * gevreyAutoconvFourier t) ≤
        C_t * exp (-(c / 2) * sqrt B) ∧
      (∫ t in {u : ℝ | B < |u|}, gevreyAutoconvFourier t) ≤ C_t * exp (-(c / 2) * sqrt B) := by
  obtain ⟨C, hC, c, hc0, hc1, hdecay⟩ := exists_gevreyAutoconvFourier_decay
  have hint_g := integrable_one_add_abs_mul_exp_neg_sqrt (half_pos hc0)
  let J : ℝ := ∫ t : ℝ, (1 + |t|) * exp (-(c / 2) * sqrt |t|)
  have hJ_nn : 0 ≤ J := integral_nonneg fun _ ↦ by positivity
  refine ⟨C * (J + 1), by positivity, c, hc0, hc1, fun B _ ↦ ?_⟩
  let T : Set ℝ := {u : ℝ | B < |u|}
  have hT_meas : MeasurableSet T := measurableSet_lt measurable_const continuous_abs.measurable
  have h1 : ∫ t in T, (1 + |t|) * gevreyAutoconvFourier t ≤
      C * (J + 1) * exp (-(c / 2) * sqrt B) := by
    have hpt : ∀ t ∈ T, (1 + |t|) * gevreyAutoconvFourier t ≤
        (C * exp (-(c / 2) * sqrt B)) * ((1 + |t|) * exp (-(c / 2) * sqrt |t|)) := fun t ht ↦ by
      have hsq : sqrt B ≤ sqrt |t| := sqrt_le_sqrt (le_of_lt ht)
      have hexp : exp (-c * sqrt |t|) = exp (-(c / 2) * sqrt |t|) * exp (-(c / 2) * sqrt |t|) := by
        rw [← exp_add]; congr 1; ring
      have hle_e : exp (-(c / 2) * sqrt |t|) ≤ exp (-(c / 2) * sqrt B) :=
        exp_le_exp.mpr (by nlinarith)
      have hf := (abs_of_nonneg (gevreyAutoconvFourier_nonneg t)) ▸ hdecay t
      exact ((mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (by rw [hexp]; ring)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_e hC.le) (by positivity))
    have hle := ((setIntegral_mono_on integrable_one_add_abs_mul_gevreyAutoconvFourier.integrableOn
      (hint_g.const_mul _).integrableOn hT_meas hpt).trans_eq (integral_const_mul _ _)).trans
        (mul_le_mul_of_nonneg_left (setIntegral_le_integral hint_g
          (Eventually.of_forall fun _ ↦ by positivity)) (by positivity))
    nlinarith [show 0 ≤ C * exp (-(c / 2) * sqrt B) by positivity]
  exact ⟨h1, (setIntegral_mono_on integrable_gevreyAutoconvFourier.integrableOn
    integrable_one_add_abs_mul_gevreyAutoconvFourier.integrableOn hT_meas fun t _ ↦ by
      nlinarith [abs_nonneg t, gevreyAutoconvFourier_nonneg t]).trans h1⟩

private lemma eventually_mul_rpow_neg_le {α : ℝ} (hα : 0 < α) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, C * (log x) ^ (-α) ≤ ε := by
  have ht : Tendsto (fun x : ℝ ↦ C * (log x) ^ (-α)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hα).comp tendsto_log_atTop).const_mul C
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with x hx; exact le_of_lt hx

private lemma eventually_log_log_sq_le_rpow {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, (log (log x)) ^ 2 ≤ C * (log x) ^ α := by
  have h := (isLittleO_log_rpow_atTop (half_pos hα)).bound (sqrt_pos.mpr hC)
  filter_upwards [tendsto_log_atTop.eventually h,
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hL1
  have hL0 : 0 < log x := zero_lt_one.trans_le hL1
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (log_nonneg hL1),
    abs_of_nonneg (rpow_nonneg hL0.le _)] at hx
  exact (pow_le_pow_left₀ (log_nonneg hL1) hx 2).trans_eq <| by
    rw [mul_pow, sq_sqrt hC.le, ← rpow_natCast, ← rpow_mul hL0.le]; congr 2; push_cast; ring

private lemma eventually_pow_mul_exp_neg_log_tenth {a C : ℝ} (ha : 0 < a) (N : ℕ) :
    ∀ᶠ x : ℝ in atTop, C * (log x) ^ N * exp (-a * (log x) ^ (1 / 10 : ℝ)) ≤ 1 := by
  have ht_u : Tendsto (fun x : ℝ ↦ a * (log x) ^ (1 / 10 : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop ha
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_log_atTop)
  have hC0 : Tendsto (fun x : ℝ ↦ (max C 1 / a ^ (10 * N)) *
      ((a * (log x) ^ (1 / 10 : ℝ)) ^ (10 * N) *
        exp (-(a * (log x) ^ (1 / 10 : ℝ))))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_pow_mul_exp_neg_atTop_nhds_zero (10 * N)).comp ht_u).const_mul _
  filter_upwards [hC0.eventually (Iio_mem_nhds zero_lt_one),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hL1
  have hL0 : 0 < log x := zero_lt_one.trans_le hL1
  have hpow : ((log x) ^ (1 / 10 : ℝ)) ^ (10 * N) = (log x) ^ N := by
    rw [← rpow_natCast, ← rpow_mul hL0.le, Nat.cast_mul, Nat.cast_ofNat,
      show (1 / 10 : ℝ) * (10 * (N : ℝ)) = (N : ℝ) by ring, rpow_natCast]
  have hlt : max C 1 * (log x) ^ N * exp (-a * (log x) ^ (1 / 10 : ℝ)) < 1 := by
    convert hx using 1; rw [mul_pow, hpow, show -(a * (log x) ^ (1 / 10 : ℝ)) =
      -a * (log x) ^ (1 / 10 : ℝ) by ring]; field_simp [pow_ne_zero (10 * N) ha.ne']
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
    (by positivity)).trans hlt.le

private lemma eventually_totient_ratio_le_log :
    ∀ᶠ x : ℝ in atTop, (modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ) ≤ log x := by
  filter_upwards [eventually_totient_ratio_pow_KParam_le, eventually_one_le_KParam,
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hpow hK1 hL1
  have hL0 : 0 < log x := zero_lt_one.trans_le hL1
  rw [exp_nat_mul, exp_log hL0] at hpow; exact le_of_pow_le_pow_left₀ (by omega) hL0.le hpow

private lemma fifteen_div_log_le_thirty {u : ℝ} (hu : 2 ≤ u) : 15 / log u ≤ 30 := by
  have h2 : (1 : ℝ) < 2 * log 2 := by
    have h := log_lt_log (exp_pos 1) (by linarith [exp_one_lt_d9] : exp 1 < (2 : ℝ) ^ 2)
    rw [log_exp, log_pow] at h; push_cast at h; exact h
  rw [div_le_iff₀ ((log_pos one_lt_two).trans_le (log_le_log (by norm_num) hu))]
  linarith [log_le_log (by norm_num : (0 : ℝ) < 2) hu]

private lemma log_RParam_and_Mk_bounds {x A : ℝ} (hA : 0 ≤ A) {k : ℕ} (hx_exp : exp 1 ≤ x)
    (hk : k ∈ Icc 1 (KParam x))
    (hRge : (1 / (100 * (A + 1)) : ℝ) * (log x) ^ (95 / 100 : ℝ) ≤ log (RParam x A k)) :
    0 < log (RParam x A k) ∧ RParam x A k ≤ x ∧ log (RParam x A k) ≤ log x ∧
    0 < (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * log (RParam x A k)) ∧
    (log x)⁻¹ ≤ (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * log (RParam x A k)) := by
  have hx1 : 1 < x := (one_lt_exp_iff.mpr zero_lt_one).trans_le hx_exp
  rcases mem_Icc.mp hk with ⟨hk1, hkK⟩
  have hLk_pos : 0 < log (RParam x A k) :=
    lt_of_lt_of_le (mul_pos (by positivity) (rpow_pos_of_pos (log_pos hx1) _)) hRge
  have hden : (1 : ℝ) ≤ 100 * (A + 1) * (k : ℝ) ^ 50 := by
    have hk50 : (1 : ℝ) ≤ (k : ℝ) ^ 50 := one_le_pow₀ (by exact_mod_cast hk1 : (1 : ℝ) ≤ k)
    nlinarith
  have hRk_le : RParam x A k ≤ x := by
    rw [RParam_of_le hkK]
    exact (rpow_le_rpow_of_exponent_le hx1.le (div_le_one_of_le₀ hden (by positivity))).trans_eq
      (rpow_one x)
  have h1W : 1 ≤ (modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ) := by
    rw [one_le_div (by exact_mod_cast Nat.totient_pos.mpr (modulusW_pos x))]
    exact_mod_cast Nat.totient_le (modulusW x)
  refine ⟨hLk_pos, hRk_le, log_le_log (RParam_pos hx1 k) hRk_le,
    div_pos (by exact_mod_cast modulusW_pos x)
      (mul_pos (by exact_mod_cast Nat.totient_pos.mpr (modulusW_pos x)) hLk_pos), ?_⟩
  rw [div_mul_eq_div_div, ← one_div]
  exact div_le_div₀ (by positivity) h1W hLk_pos (log_le_log (RParam_pos hx1 k) hRk_le)

private lemma setIntegral_compl_box_norm_coordKernel_le {x A C_t c : ℝ} {k : ℕ}
    (hL1 : 1 ≤ log x) (hLk_pos : 0 < log (RParam x A k)) (hLk_le : log (RParam x A k) ≤ log x)
    (hWlog : (modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ) ≤ log x) (hC_t : 0 < C_t)
    (htail : ∫ t in {u : ℝ | (log x) ^ (1 / 5 : ℝ) < |u|}, gevreyAutoconvFourier t ≤
      C_t * exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ))) :
    ∫ q in ({q : ℝ × ℝ | |q.1| ≤ (log x) ^ (1 / 5 : ℝ) ∧ |q.2| ≤ (log x) ^ (1 / 5 : ℝ)})ᶜ,
        ‖coordKernel x A k q.1 q.2‖ ≤
      16 * ((∫ t : ℝ, gevreyAutoconvFourier t) + 1) * C_t * (log x) ^ 6 *
        exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ)) := by
  let B : ℝ := (log x) ^ (1 / 5 : ℝ); let Q : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1| ≤ B ∧ |q.2| ≤ B}
  have hdom : Integrable (fun q : ℝ × ℝ ↦
      8 * (log x) ^ 6 * (gevreyAutoconvFourier q.1 * gevreyAutoconvFourier q.2)) := by
    rw [Measure.volume_eq_prod]
    exact (integrable_gevreyAutoconvFourier.mul_prod integrable_gevreyAutoconvFourier).const_mul _
  have h1 : ∫ q in Qᶜ, ‖coordKernel x A k q.1 q.2‖ ≤
      8 * (log x) ^ 6 * ∫ q in Qᶜ, gevreyAutoconvFourier q.1 * gevreyAutoconvFourier q.2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrable_coordKernel_of_log_pos hLk_pos).norm.integrableOn
      hdom.integrableOn (measurableSet_box B).compl fun q _ ↦
        (norm_coordKernel_le hLk_pos q.1 q.2).trans ?_
    have hmul : ((modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ)) ^ 3 *
        (1 + log (RParam x A k)) ^ 3 ≤ 8 * (log x) ^ 6 :=
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hWlog 3)
        (pow_le_pow_left₀ (by linarith) (by linarith : 1 + log (RParam x A k) ≤ 2 * log x) 3)
        (by positivity) (by positivity)).trans_eq (by ring)
    nlinarith [mul_nonneg (gevreyAutoconvFourier_nonneg q.1) (gevreyAutoconvFourier_nonneg q.2)]
  have hI0_nn : 0 ≤ ∫ t : ℝ, gevreyAutoconvFourier t := integral_nonneg gevreyAutoconvFourier_nonneg
  have h2 := (h1.trans (mul_le_mul_of_nonneg_left
    (setIntegral_compl_box_mul_le integrable_gevreyAutoconvFourier gevreyAutoconvFourier_nonneg)
    (by positivity))).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail (by positivity)) (by positivity))
  have hnn : 0 ≤ C_t * (log x) ^ 6 * exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ)) := by positivity
  nlinarith

private lemma sum_powersetCard_factorial_mul_prod_le (S : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ S, 0 ≤ f p) (j : ℕ) :
    ∑ P ∈ S.powersetCard j, (j.factorial : ℝ) * (∏ p ∈ P, f p) ≤ (∑ p ∈ S, f p) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : ∑ P ∈ S.powersetCard (j + 1), ((j + 1).factorial : ℝ) * (∏ p ∈ P, f p) =
        ∑ P ∈ S.powersetCard (j + 1),
          ∑ p ∈ S, if p ∈ P then f p * ((j.factorial : ℝ) * ∏ q ∈ P.erase p, f q) else 0 :=
      sum_congr rfl fun P hP ↦ by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hP).1,
          sum_congr rfl fun p hp ↦ by rw [mul_left_comm, mul_prod_erase P f hp], sum_const,
          (mem_powersetCard.mp hP).2, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    have hswap : (∑ P ∈ S.powersetCard (j + 1),
            ∑ p ∈ S, if p ∈ P then f p * ((j.factorial : ℝ) * ∏ q ∈ P.erase p, f q) else 0) =
          ∑ p ∈ S, f p * ∑ Q ∈ (S.erase p).powersetCard j, (j.factorial : ℝ) * ∏ q ∈ Q, f q := by
      rw [sum_comm]; refine sum_congr rfl fun p hp ↦ ?_; rw [← sum_filter, mul_sum]
      exact sum_nbij' (fun P ↦ P.erase p) (fun Q ↦ insert p Q)
        (fun P hP ↦ by
          rcases mem_filter.mp hP with ⟨hPc, hpP⟩; rcases mem_powersetCard.mp hPc with ⟨hPS, hc⟩
          exact mem_powersetCard.mpr ⟨erase_subset_erase p hPS, by
            rw [card_erase_of_mem hpP, hc]; omega⟩)
        (fun Q hQ ↦ by
          rcases mem_powersetCard.mp hQ with ⟨hQS, hc⟩
          exact mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨insert_subset hp (hQS.trans (erase_subset p S)),
              by rw [card_insert_of_notMem (fun h ↦ notMem_erase p S (hQS h)), hc]⟩,
            mem_insert_self p Q⟩)
        (fun P hP ↦ insert_erase (mem_filter.mp hP).2)
        (fun Q hQ ↦ erase_insert fun h ↦ notMem_erase p S ((mem_powersetCard.mp hQ).1 h))
        (fun _ _ ↦ rfl)
    rw [hstep, hswap, pow_succ']
    refine (sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (powersetCard_mono (erase_subset p S)) fun Q hQ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun q hq ↦
          hf q ((mem_powersetCard.mp hQ).1 hq))) (hf p hp)).trans ?_
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_left ih (sum_nonneg hf)

private lemma exists_mertens_min_sum_bound :
    ∃ C_M : ℝ, 2 ≤ C_M ∧ ∀ {R : ℝ}, 2 ≤ R → ∀ t : ℝ,
      ∑ p ∈ (Icc 1 ⌊R⌋₊).filter Nat.Prime,
        (2 / (p : ℝ)) * min 2 ((1 + |t|) * log (p : ℝ) / log R) ≤ C_M * (1 + log (1 + |t|)) := by
  let K_M : ℝ := max 60 (|EulerProduct.meisselMertensConstant| + 30) + 1
  have hK_ge : 61 ≤ K_M := by
    dsimp only [K_M]; linarith [le_max_left 60 (|EulerProduct.meisselMertensConstant| + 30)]
  refine ⟨4 * K_M, by linarith, fun {R} hR t ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hlogR_pos : 0 < log R := (log_pos one_lt_two).trans_le (log_le_log (by norm_num) hR)
  let a : ℝ := 1 + |t|
  have ha1 : 1 ≤ a := by dsimp only [a]; linarith [abs_nonneg t]
  have ha0 : 0 < a := by linarith
  have hloga_nn : 0 ≤ log a := log_nonneg ha1
  let Y : ℝ := R ^ (2 / a); have hY_pos : 0 < Y := rpow_pos_of_pos hR0 _
  have hlogY : log Y = (2 / a) * log R := log_rpow hR0 _
  set P := (Icc 1 ⌊R⌋₊).filter Nat.Prime
  set P₁ := P.filter (fun p : ℕ ↦ (p : ℝ) ≤ Y); set P₂ := P.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ Y)
  have hsplit := (sum_filter_add_sum_filter_not P (fun p : ℕ ↦ (p : ℝ) ≤ Y)
    (fun p ↦ (1 / (p : ℝ)) * min 2 (a * log (p : ℝ) / log R))).symm
  have hpart1 : (∑ p ∈ P₁, (1 / (p : ℝ)) * min 2 (a * log (p : ℝ) / log R)) ≤ 2 := by
    have hle1 : (∑ p ∈ P₁, (1 / (p : ℝ)) * min 2 (a * log (p : ℝ) / log R)) ≤
        (a / log R) * ∑ p ∈ P₁, log (p : ℝ) / (p : ℝ) := by
      rw [mul_sum]; exact sum_le_sum fun p _ ↦
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by ring)
    have hsub_le : ∑ p ∈ P₁, log (p : ℝ) / (p : ℝ) ≤ ArithmeticFunction.mertensFirstSum ⌊Y⌋₊ := by
      rw [ArithmeticFunction.mertensFirstSum_def]
      refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p hp _ ↦
        div_nonneg (log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg p)
      rcases mem_filter.mp hp with ⟨hpP, hpY⟩; rcases mem_filter.mp hpP with ⟨hpI, hpr⟩
      exact mem_filter.mpr
        ⟨mem_Icc.mpr ⟨(mem_Icc.mp hpI).1, (Nat.le_floor_iff hY_pos.le).mpr hpY⟩, hpr⟩
    have hmert1 : ∑ p ∈ P₁, log (p : ℝ) / (p : ℝ) ≤ log Y := by
      by_cases hfl2 : 2 ≤ ⌊Y⌋₊
      · exact hsub_le.trans ((ArithmeticFunction.mertensFirstSum_le_log hfl2).trans
          (log_le_log (by exact_mod_cast (by omega : 0 < ⌊Y⌋₊)) (Nat.floor_le hY_pos.le)))
      · rcases (by omega : ⌊Y⌋₊ = 0 ∨ ⌊Y⌋₊ = 1) with h0 | h1 <;>
          [rw [h0, ArithmeticFunction.mertensFirstSum_zero] at hsub_le;
           rw [h1, ArithmeticFunction.mertensFirstSum_one] at hsub_le] <;>
          linarith [show 0 ≤ log Y by rw [hlogY]; positivity]
    exact (hle1.trans (mul_le_mul_of_nonneg_left hmert1 (by positivity))).trans_eq
      (by rw [hlogY]; field_simp [ha0.ne', hlogR_pos.ne'])
  have hpart2 : (∑ p ∈ P₂, (1 / (p : ℝ)) * min 2 (a * log (p : ℝ) / log R)) ≤
      2 * (log a + K_M - 1) := by
    have hle2 : (∑ p ∈ P₂, (1 / (p : ℝ)) * min 2 (a * log (p : ℝ) / log R)) ≤
        2 * ∑ p ∈ P₂, (1 / (p : ℝ)) := by
      rw [mul_sum]; exact sum_le_sum fun p _ ↦
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by ring)
    have hmR := (abs_le.mp
      (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hR)).2
    have hP2_sub : P₂ ⊆ Nat.primesLE ⌊R⌋₊ := fun p hp ↦ by
      rcases mem_filter.mp (mem_filter.mp hp).1 with ⟨hI, hpr⟩
      exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hI).2, hpr⟩
    have hsumP2 : ∑ p ∈ P₂, (1 / (p : ℝ)) ≤ log a + K_M - 1 := by
      by_cases hYR : Y < R
      · by_cases hY2 : 2 ≤ Y
        · have hlogY_pos : 0 < log Y := (log_pos one_lt_two).trans_le (log_le_log (by norm_num) hY2)
          have hmY := (abs_le.mp
            (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hY2)).1
          have hdisj : Disjoint P₂ (Nat.primesLE ⌊Y⌋₊) := disjoint_left.mpr fun p hp1 hp2 ↦
            (mem_filter.mp hp1).2 ((Nat.le_floor_iff hY_pos.le).mp (Nat.mem_primesLE.mp hp2).1)
          have hdiff : ∑ p ∈ P₂, (1 / (p : ℝ)) ≤
              EulerProduct.mertensSecondSum R - EulerProduct.mertensSecondSum Y := by
            rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq,
              le_sub_iff_add_le, ← sum_union hdisj]
            refine sum_le_sum_of_subset_of_nonneg (union_subset hP2_sub fun p hp ↦ ?_)
              fun _ _ _ ↦ by positivity
            rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans (Nat.floor_mono hYR.le), hp.2⟩
          have hlog_div : log (log R) - log (log Y) ≤ log a := by
            rw [← log_div hlogR_pos.ne' hlogY_pos.ne',
              show log R / log Y = a / 2 by rw [hlogY]; field_simp [ha0.ne', hlogR_pos.ne']]
            exact log_le_log (by positivity) (by linarith)
          linarith [fifteen_div_log_le_thirty hR, fifteen_div_log_le_thirty hY2,
            le_max_left 60 (|EulerProduct.meisselMertensConstant| + 30)]
        · push Not at hY2
          have hlogY_lt := (log_lt_log hY_pos hY2).trans (by linarith [log_two_lt_d9] : log 2 < 1)
          have hlogR_lt : log R < a := by
            rw [hlogY, div_mul_eq_mul_div, div_lt_one ha0] at hlogY_lt; linarith
          have hsub_le : ∑ p ∈ P₂, (1 / (p : ℝ)) ≤ EulerProduct.mertensSecondSum R := by
            rw [EulerProduct.mertensSecondSum_eq]
            exact sum_le_sum_of_subset_of_nonneg hP2_sub fun _ _ _ ↦ by positivity
          linarith [fifteen_div_log_le_thirty hR, log_le_log hlogR_pos hlogR_lt.le,
            le_max_right 60 (|EulerProduct.meisselMertensConstant| + 30),
            le_abs_self EulerProduct.meisselMertensConstant]
      · rw [sum_eq_zero fun p hp ↦ absurd (((Nat.le_floor_iff hR0.le).mp
          (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2).trans (not_lt.mp hYR))
          (mem_filter.mp hp).2]; linarith
    linarith
  rw [show (∑ p ∈ P, (2 / (p : ℝ)) * min 2 (a * log (p : ℝ) / log R)) =
    2 * ∑ p ∈ P, (1 / (p : ℝ)) * min 2 (a * log (p : ℝ) / log R) by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, hsplit]; nlinarith

private lemma pointwise_log_pow_mul_exp_neg_sqrt_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {s : ℕ} (hs : 3 ≤ s) {u : ℝ} (hu : 0 ≤ u) :
    (1 + log (1 + u)) ^ s * exp (-(c / 2) * sqrt u) ≤
      ((6 + 4 * log (2 / c)) * log (s : ℝ)) ^ s := by
  have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < (s : ℝ) := by linarith
  have hlogs1 : 1 ≤ log (s : ℝ) := (le_log_iff_exp_le hs0).mpr (by linarith [exp_one_lt_d9])
  let D₁ : ℝ := 6 + 4 * log (2 / c)
  have hD₁_ge : 6 ≤ D₁ := by
    dsimp only [D₁]; linarith [log_nonneg (by rw [one_le_div hc0]; linarith : 1 ≤ 2 / c)]
  have h1_le_rhs : 1 ≤ (D₁ * log (s : ℝ)) ^ s := one_le_pow₀ (by nlinarith)
  have hnn : 0 ≤ 1 + log (1 + u) := add_nonneg zero_le_one (log_nonneg (by linarith))
  by_cases hcase : u ≤ (2 * (s : ℝ) / c) ^ 4
  · let T : ℝ := (2 * (s : ℝ) / c) ^ 4
    have hq_gt : 6 < 2 * (s : ℝ) / c := by rw [lt_div_iff₀ hc0]; nlinarith
    have hT1 : 1 ≤ T := one_le_pow₀ (by linarith)
    have hlog_bound : 1 + log (1 + u) ≤ D₁ * log (s : ℝ) := by
      have h1 := log_le_log (by linarith : 0 < 1 + u) (by linarith : 1 + u ≤ 2 * T)
      have h2 : log (2 * T) = log 2 + 4 * log (2 / c) + 4 * log (s : ℝ) := by
        dsimp only [T]; rw [log_mul (by norm_num) (pow_pos (by linarith) 4).ne', log_pow,
          show 2 * (s : ℝ) / c = (2 / c) * (s : ℝ) by ring, log_mul (by positivity) hs0.ne']
        push_cast; ring
      dsimp only [D₁]; nlinarith [log_two_lt_d9]
    exact (mul_le_mul (pow_le_pow_left₀ hnn hlog_bound s)
      (exp_le_one_iff.mpr (by nlinarith [sqrt_nonneg u])) (exp_pos _).le (by positivity)).trans_eq
      (mul_one _)
  · push Not at hcase
    let r : ℝ := sqrt (sqrt u); have hr_nn : 0 ≤ r := sqrt_nonneg _
    have hr2 : r ^ 2 = sqrt u := sq_sqrt (sqrt_nonneg u)
    have hr4 : r ^ 4 = u := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2, sq_sqrt hu]
    have hr_gt : 2 * (s : ℝ) / c < r := lt_of_pow_lt_pow_left₀ 4 hr_nn (by rwa [hr4])
    have hr6 : 6 < r := lt_trans (by rw [lt_div_iff₀ hc0]; nlinarith) hr_gt
    have hlog_le_6r : 1 + log (1 + u) ≤ 6 * r := by
      have h1u : 1 + u ≤ r ^ 5 := by
        rw [← hr4]; linarith [mul_le_mul_of_nonneg_right (by linarith : 2 ≤ r) (pow_nonneg hr_nn 4),
          show r * r ^ 4 = r ^ 5 by ring, one_le_pow₀ (by linarith : 1 ≤ r) (n := 4)]
      have h1 := log_le_log (by linarith : 0 < 1 + u) h1u
      rw [log_pow] at h1; push_cast at h1; linarith [log_le_sub_one_of_pos (by linarith : 0 < r)]
    have h6r_le_exp : 6 * r ≤ exp r := by
      have hser := pow_div_factorial_le_exp r hr_nn 3
      rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at hser
      nlinarith [sq_nonneg r]
    have hr_le_quad : r ≤ (c / (2 * (s : ℝ))) * sqrt u := by
      rw [← hr2]
      have h1 : 1 < (c / (2 * (s : ℝ))) * r := by
        rw [div_mul_eq_mul_div, one_lt_div (by positivity)]
        exact ((div_lt_iff₀ hc0).mp hr_gt).trans_eq (by ring)
      exact ((mul_le_mul_of_nonneg_right h1.le hr_nn).trans_eq (by ring)).trans_eq' (by ring)
    have hpow_le : (1 + log (1 + u)) ^ s ≤ exp ((c / 2) * sqrt u) :=
      (pow_le_pow_left₀ hnn (hlog_le_6r.trans (h6r_le_exp.trans (exp_le_exp.mpr hr_le_quad)))
        s).trans_eq (by rw [← exp_nat_mul]; congr 1; field_simp [hs0.ne'])
    exact (mul_le_mul_of_nonneg_right hpow_le (exp_pos _).le).trans
      ((by rw [← exp_add]; simp : _ = (1 : ℝ)).trans_le h1_le_rhs)

end Helpers

/-! ### 2. Coordinate Integral Asymptotics (`coordIntegral`) -/

section CoordIntegralEstimates

private lemma eventually_coordIntegral_sub_sieveKernel_le {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ Icc 1 (KParam x), ∀ m m' : ℕ, 1 ≤ m → 1 ≤ m' →
      ‖coordIntegral x A k m m' -
        (((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * log (RParam x A k)) : ℝ) : ℂ) *
          (∫ t : ℝ, ∫ t' : ℝ,
            Complex.exp (-(1 + Complex.I * (t : ℂ)) *
              ((log (m : ℝ) / log (RParam x A k) : ℝ) : ℂ)) *
            Complex.exp (-(1 + Complex.I * (t' : ℂ)) *
              ((log (m' : ℝ) / log (RParam x A k) : ℝ) : ℂ)) *
            gevreySieveKernel t t')‖ ≤
        ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * log (RParam x A k))) *
          gevreySieveConst * (log x) ^ (-(7 : ℝ) / 10) := by
  obtain ⟨C_R, hC_R, hbox⟩ := eventually_norm_coordKernel_box_approx hA
  obtain ⟨C_t, hC_t, c, hc0, _, htail⟩ := exists_gevrey_tail_decay
  let I₀ : ℝ := ∫ t : ℝ, gevreyAutoconvFourier t
  let I₁ : ℝ := ∫ t : ℝ, (1 + |t|) * gevreyAutoconvFourier t
  let I_K : ℝ := ∫ p : ℝ × ℝ, ‖gevreySieveKernel p.1 p.2‖
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg gevreyAutoconvFourier_nonneg
  have hI₁_nn : 0 ≤ I₁ :=
    integral_nonneg fun t ↦ mul_nonneg (by positivity) (gevreyAutoconvFourier_nonneg t)
  filter_upwards [hbox, eventually_log_RParam_ge hA, eventually_totient_ratio_le_log,
    eventually_mul_rpow_neg_le (by norm_num : (0 : ℝ) < 1 / 20) (I_K * C_R)
      (by norm_num : (0 : ℝ) < 1 / 3),
    eventually_pow_mul_exp_neg_log_tenth (a := c / 2) (C := 48 * (I₀ + 1) * C_t) (half_pos hc0) 8,
    eventually_pow_mul_exp_neg_log_tenth (a := c / 2) (C := 6 * (I₁ + 1) * C_t) (half_pos hc0) 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)), eventually_ge_atTop (exp 1)] with
    x hbox_x hRge hWlog h120 ht1 ht2 hL1 hx_exp k hk m m' hm hm'
  have hL0 : 0 < log x := zero_lt_one.trans_le hL1; let B : ℝ := (log x) ^ (1 / 5 : ℝ)
  have hsqrtB : sqrt B = (log x) ^ (1 / 10 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_mul hL0.le]; congr 1; norm_num
  let Q : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1| ≤ B ∧ |q.2| ≤ B}
  obtain ⟨hLk_pos, _, hLk_le, hMk_pos, hMk_ge⟩ :=
    log_RParam_and_Mk_bounds hA hx_exp hk (hRge k hk)
  let M_k : ℝ := (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * log (RParam x A k))
  let E : ℝ × ℝ → ℂ := fun p ↦
    (m : ℂ) ^ (-complexShift x A k p.1) * (m' : ℂ) ^ (-complexShift x A k p.2)
  have hE_le : ∀ p : ℝ × ℝ, ‖E p‖ ≤ 1 := fun p ↦ by
    dsimp only [E]; rw [norm_mul]
    exact (mul_le_mul (norm_nat_cpow_neg_shift_le_one hLk_pos hm p.1)
      (norm_nat_cpow_neg_shift_le_one hLk_pos hm' p.2) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hint_left : Integrable (fun p : ℝ × ℝ ↦ E p * coordKernel x A k p.1 p.2) := by
    simpa only [E, prod_empty, mul_one] using
      integrable_mediumPrime_mul_coordKernel_of_log_pos hLk_pos hm hm' ∅ (by simp)
  have hcont_K : Continuous (Function.uncurry gevreySieveKernel) := by
    rw [show Function.uncurry gevreySieveKernel = fun p : ℝ × ℝ ↦
      ((1 + Complex.I * (p.1 : ℂ)) * (1 + Complex.I * (p.2 : ℂ))) /
        (2 + Complex.I * ((p.1 : ℂ) + (p.2 : ℂ))) *
        (gevreyAutoconvFourier p.1 : ℂ) * (gevreyAutoconvFourier p.2 : ℂ) from
      funext fun p ↦ gevreySieveKernel_def p.1 p.2]
    have hden : ∀ p : ℝ × ℝ, (2 : ℂ) + Complex.I * ((p.1 : ℂ) + (p.2 : ℂ)) ≠ 0 := fun p h ↦ by
      have := congrArg Complex.re h; simp at this
    exact (((((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (1 : ℂ) + Complex.I * p.1).mul
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (1 : ℂ) + Complex.I * p.2)).div
      (by fun_prop) hden).mul
      (Complex.continuous_ofReal.comp (continuous_gevreyAutoconvFourier.comp continuous_fst))).mul
      (Complex.continuous_ofReal.comp (continuous_gevreyAutoconvFourier.comp continuous_snd)))
  have hcont_E : Continuous E :=
    ((continuous_nat_cpow_neg_shift x A k hm).comp continuous_fst).mul
      ((continuous_nat_cpow_neg_shift x A k hm').comp continuous_snd)
  have hint_EK : Integrable (fun p : ℝ × ℝ ↦ E p * gevreySieveKernel p.1 p.2) :=
    integrable_norm_gevreySieveKernel.mono' (hcont_E.mul hcont_K).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hE_le p))
  have hint_right := hint_EK.const_mul (M_k : ℂ)
  have hdiff_eq : coordIntegral x A k m m' - (M_k : ℂ) * (∫ t : ℝ, ∫ t' : ℝ,
        Complex.exp (-(1 + Complex.I * (t : ℂ)) *
          ((log (m : ℝ) / log (RParam x A k) : ℝ) : ℂ)) *
        Complex.exp (-(1 + Complex.I * (t' : ℂ)) *
          ((log (m' : ℝ) / log (RParam x A k) : ℝ) : ℂ)) *
        gevreySieveKernel t t') =
      ∫ p : ℝ × ℝ, E p * (coordKernel x A k p.1 p.2 - (M_k : ℂ) * gevreySieveKernel p.1 p.2) := by
    rw [coordIntegral_def]
    simp_rw [← nat_cpow_neg_shift_eq_cexp hm, ← nat_cpow_neg_shift_eq_cexp hm']
    rw [← integral_prod (fun p : ℝ × ℝ ↦ E p * coordKernel x A k p.1 p.2) hint_left,
      ← integral_prod (fun p : ℝ × ℝ ↦ E p * gevreySieveKernel p.1 p.2) hint_EK,
      ← integral_const_mul, ← Measure.volume_eq_prod, ← integral_sub hint_left hint_right]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  rw [hdiff_eq]
  have hint_diff : Integrable (fun p : ℝ × ℝ ↦
      E p * (coordKernel x A k p.1 p.2 - (M_k : ℂ) * gevreySieveKernel p.1 p.2)) :=
    (hint_left.sub hint_right).congr
      (Eventually.of_forall fun p ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [← integral_add_compl (measurableSet_box B) hint_diff]
  have hQ_bound :
      ‖∫ p in Q, E p * (coordKernel x A k p.1 p.2 - (M_k : ℂ) * gevreySieveKernel p.1 p.2)‖ ≤
        M_k * (1 / 3) * (log x) ^ (-(7 : ℝ) / 10) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ p ∈ Q,
        ‖E p * (coordKernel x A k p.1 p.2 - (M_k : ℂ) * gevreySieveKernel p.1 p.2)‖ ≤
          (M_k * (C_R * (log x) ^ (-(3 / 4 : ℝ)))) * ‖gevreySieveKernel p.1 p.2‖ := fun p hp ↦ by
      rw [norm_mul]; exact (mul_le_mul (hE_le p) (hbox_x k hk p.1 p.2 hp.1 hp.2) (norm_nonneg _)
        zero_le_one).trans_eq (by ring)
    have hadd : (log x) ^ (-(1 / 20 : ℝ)) * (log x) ^ (-(7 : ℝ) / 10) =
        (log x) ^ (-(3 / 4 : ℝ)) := by rw [← rpow_add hL0]; congr 1; norm_num
    have h1 := ((setIntegral_mono_on hint_diff.norm.integrableOn
      (integrable_norm_gevreySieveKernel.const_mul _).integrableOn (measurableSet_box B)
      hpt).trans_eq (integral_const_mul _ _)).trans
        (mul_le_mul_of_nonneg_left (setIntegral_le_integral integrable_norm_gevreySieveKernel
          (Eventually.of_forall fun _ ↦ norm_nonneg _)) (by positivity))
    dsimp only [Function.uncurry] at h1
    calc ∫ p in Q, ‖E p * (coordKernel x A k p.1 p.2 - (M_k : ℂ) * gevreySieveKernel p.1 p.2)‖
        ≤ M_k * (I_K * C_R * (log x) ^ (-(1 / 20 : ℝ))) * (log x) ^ (-(7 : ℝ) / 10) :=
          h1.trans_eq (by dsimp only [I_K]; rw [← hadd]; ring)
      _ ≤ M_k * (1 / 3) * (log x) ^ (-(7 : ℝ) / 10) := by gcongr
  have hQc_bound :
      ‖∫ p in Qᶜ, E p * (coordKernel x A k p.1 p.2 - (M_k : ℂ) * gevreySieveKernel p.1 p.2)‖ ≤
        M_k * (2 / 3) * (log x) ^ (-(7 : ℝ) / 10) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_k : Integrable (fun p : ℝ × ℝ ↦ ‖coordKernel x A k p.1 p.2‖) :=
      (integrable_coordKernel_of_log_pos hLk_pos).norm
    have hint_g2 : Integrable (fun p : ℝ × ℝ ↦ M_k * (((1 + |p.1|) * gevreyAutoconvFourier p.1) *
        ((1 + |p.2|) * gevreyAutoconvFourier p.2))) := by
      rw [Measure.volume_eq_prod]
      exact (integrable_one_add_abs_mul_gevreyAutoconvFourier.mul_prod
        integrable_one_add_abs_mul_gevreyAutoconvFourier).const_mul _
    have hpt : ∀ p ∈ Qᶜ,
        ‖E p * (coordKernel x A k p.1 p.2 - (M_k : ℂ) * gevreySieveKernel p.1 p.2)‖ ≤
          ‖coordKernel x A k p.1 p.2‖ + M_k * (((1 + |p.1|) * gevreyAutoconvFourier p.1) *
            ((1 + |p.2|) * gevreyAutoconvFourier p.2)) := fun p _ ↦ by
      rw [norm_mul]
      have htri : ‖coordKernel x A k p.1 p.2 - (M_k : ℂ) * gevreySieveKernel p.1 p.2‖ ≤
          ‖coordKernel x A k p.1 p.2‖ + M_k * ‖gevreySieveKernel p.1 p.2‖ :=
        (norm_sub_le _ _).trans_eq
          (by rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos hMk_pos])
      have h2 : ‖gevreySieveKernel p.1 p.2‖ ≤ ((1 + |p.1|) * gevreyAutoconvFourier p.1) *
          ((1 + |p.2|) * gevreyAutoconvFourier p.2) := by
        have := norm_gevreySieveKernel_le p.1 p.2
        have hnn := mul_nonneg (mul_nonneg (by positivity : 0 ≤ (1 + |p.1|) * (1 + |p.2|))
          (gevreyAutoconvFourier_nonneg p.1)) (gevreyAutoconvFourier_nonneg p.2)
        nlinarith
      exact (mul_le_mul (hE_le p) htri (norm_nonneg _) zero_le_one).trans (by nlinarith)
    have hmono := setIntegral_mono_on hint_diff.norm.integrableOn
      (hint_k.add hint_g2).integrableOn (measurableSet_box B).compl hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add hint_k.integrableOn hint_g2.integrableOn, integral_const_mul] at hmono
    have hinv_le : (log x)⁻¹ ≤ (log x) ^ (-(7 : ℝ) / 10) := by
      rw [← rpow_neg_one (log x)]; exact rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have htail_g1 : ∫ p in Qᶜ, ‖coordKernel x A k p.1 p.2‖ ≤
        M_k * (1 / 3) * (log x) ^ (-(7 : ℝ) / 10) := by
      have h1d := (htail B (rpow_nonneg hL0.le _)).2; rw [hsqrtB] at h1d
      have hker := setIntegral_compl_box_norm_coordKernel_le hL1 hLk_pos hLk_le hWlog hC_t h1d
      have hMk_lo : ((log x) ^ 2)⁻¹ ≤ M_k * (log x) ^ (-(7 : ℝ) / 10) := by
        rw [sq, mul_inv]; exact mul_le_mul hMk_ge hinv_le (by positivity) hMk_pos.le
      have hprod_le :
          16 * (I₀ + 1) * C_t * (log x) ^ 6 * exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ)) ≤
            (1 / 3) * ((log x) ^ 2)⁻¹ := by
        rw [le_mul_inv_iff₀ (pow_pos hL0 2)]; linarith [show 16 * (I₀ + 1) * C_t * (log x) ^ 6 *
          exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ)) * (log x) ^ 2 = (1 / 3) *
          (48 * (I₀ + 1) * C_t * (log x) ^ 8 * exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ))) by ring]
      exact (hker.trans hprod_le).trans (by linarith)
    have htail_g2 : M_k * ∫ p in Qᶜ, ((1 + |p.1|) * gevreyAutoconvFourier p.1) *
        ((1 + |p.2|) * gevreyAutoconvFourier p.2) ≤ M_k * (1 / 3) * (log x) ^ (-(7 : ℝ) / 10) := by
      have h1d := (htail B (rpow_nonneg hL0.le _)).1; rw [hsqrtB] at h1d
      have hinner : 2 * I₁ * (C_t * exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ))) ≤
          (1 / 3) * (log x)⁻¹ := by
        rw [le_mul_inv_iff₀ hL0]
        have hnn : 0 ≤ C_t * log x * exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ)) := by positivity
        rw [pow_one] at ht2; nlinarith
      calc _ ≤ M_k * (2 * I₁ * (C_t * exp (-(c / 2) * (log x) ^ (1 / 10 : ℝ)))) :=
            mul_le_mul_of_nonneg_left ((setIntegral_compl_box_mul_le
              integrable_one_add_abs_mul_gevreyAutoconvFourier
              (fun t ↦ mul_nonneg (by positivity) (gevreyAutoconvFourier_nonneg t))).trans
              (by gcongr)) hMk_pos.le
        _ ≤ M_k * ((1 / 3) * (log x) ^ (-(7 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_left (hinner.trans (by gcongr)) hMk_pos.le
        _ = M_k * (1 / 3) * (log x) ^ (-(7 : ℝ) / 10) := by ring
    linarith
  have htot := (norm_add_le _ _).trans (add_le_add hQ_bound hQc_bound)
  nlinarith [one_le_gevreySieveConst, show 0 ≤ M_k * (log x) ^ (-(7 : ℝ) / 10) by positivity]

/-- Uniform upper bound for `‖coordIntegral x A k m m'‖` over all `k ∈ [1, K(x)]` and
`1 ≤ m, m'`, with `C₀` independent of `A`. -/
theorem eventually_norm_coordIntegral_le :
    ∃ C₀ > 0, ∀ {A : ℝ}, 0 ≤ A → ∀ᶠ x : ℝ in Filter.atTop,
      ∀ k ∈ Finset.Icc 1 (KParam x), ∀ m m' : ℕ, 1 ≤ m → 1 ≤ m' →
        ‖coordIntegral x A k m m'‖ ≤
          ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k))) *
            gevreySieveConst * (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) := by
  refine ⟨1, zero_lt_one, fun {A} hA ↦ ?_⟩
  filter_upwards [eventually_coordIntegral_sub_sieveKernel_le hA, eventually_log_RParam_ge hA,
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
    x hdiff hRge hL1 k hk m m' hm hm'
  have hLk_pos : 0 < log (RParam x A k) :=
    lt_of_lt_of_le (mul_pos (by positivity) (rpow_pos_of_pos (zero_lt_one.trans_le hL1) _))
      (hRge k hk)
  let M_k : ℝ := (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * log (RParam x A k))
  let S_int : ℂ := ∫ t : ℝ, ∫ t' : ℝ,
    Complex.exp (-(1 + Complex.I * (t : ℂ)) * ((log (m : ℝ) / log (RParam x A k) : ℝ) : ℂ)) *
    Complex.exp (-(1 + Complex.I * (t' : ℂ)) * ((log (m' : ℝ) / log (RParam x A k) : ℝ) : ℂ)) *
    gevreySieveKernel t t'
  have hS_le : ‖S_int‖ ≤ gevreySieveConst :=
    norm_integral_exp_mul_gevreySieveKernel_le
      (div_nonneg (log_nonneg (by exact_mod_cast hm)) hLk_pos.le)
      (div_nonneg (log_nonneg (by exact_mod_cast hm')) hLk_pos.le)
  have hmain : ‖(M_k : ℂ) * S_int‖ ≤ M_k * gevreySieveConst := by
    rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hS_le (by positivity)
  linarith [norm_le_norm_sub_add (coordIntegral x A k m m') ((M_k : ℂ) * S_int),
    hdiff k hk m m' hm hm']

/-- Main-term asymptotic for `coordIntegral x A k 1 1` uniformly over `k ∈ [1, K(x)]`, with `C₀`
independent of `A`. -/
theorem eventually_norm_coordIntegral_one_sub_le :
    ∃ C₀ > 0, ∀ {A : ℝ}, 0 ≤ A → ∀ᶠ x : ℝ in Filter.atTop, ∀ k ∈ Finset.Icc 1 (KParam x),
      ‖coordIntegral x A k 1 1 -
        (((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k))) *
          gevreySieveConst : ℂ)‖ ≤
        ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k))) *
          gevreySieveConst * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) := by
  refine ⟨1, zero_lt_one, fun {A} hA ↦ ?_⟩
  filter_upwards [eventually_coordIntegral_sub_sieveKernel_le hA] with x hdiff k hk
  have h1 := hdiff k hk 1 1 le_rfl le_rfl
  simp only [Nat.cast_one, log_one, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul, integral_gevreySieveKernel_eq] at h1
  simpa only [one_mul, Complex.ofReal_div, Complex.ofReal_mul] using h1

end CoordIntegralEstimates

/-! ### 3. Medium-Prime 2D Integral Sum Bounds (`lem:sieve-small-primes`) -/

section MediumPrimeBound

private lemma eventually_sum_mediumPrimeAbsIntegral_core :
    ∃ C₃ : ℝ, 3 ≤ C₃ ∧ ∃ C_C > 0, ∀ {A_R A_s : ℝ}, 0 ≤ A_R → 0 < A_s →
      ∀ᶠ x : ℝ in Filter.atTop, ∀ k ∈ Finset.Icc 1 (KParam x),
        ∀ s j : ℕ, 3 ≤ s → j ≤ s → (s : ℝ) ≤ A_s * Real.log (Real.log x) →
          ∑ P ∈ ((Finset.Icc 1 ⌊RParam x A_R k⌋₊).filter
              (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))).powersetCard j,
            (j.factorial : ℝ) * mediumPrimeAbsIntegral x A_R k P ≤
          C_C * (C₃ * Real.log s) ^ s *
            ((modulusW x : ℝ) /
              ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A_R k))) := by
  obtain ⟨C_η, hC_η, c, hc0, hc1, hdecay⟩ := exists_gevreyAutoconvFourier_decay
  obtain ⟨C_t, hC_t, c', hc'0, _, htail⟩ := exists_gevrey_tail_decay
  obtain ⟨C_M, hC_M, hmert_min⟩ := exists_mertens_min_sum_bound
  let D₁ : ℝ := 6 + 4 * log (2 / c)
  have hD₁_ge : 6 ≤ D₁ := by
    dsimp only [D₁]; linarith [log_nonneg (by rw [one_le_div hc0]; linarith : 1 ≤ 2 / c)]
  let C₃ : ℝ := C_M * D₁; have hC₃_ge : 3 ≤ C₃ := by dsimp only [C₃]; nlinarith
  let I₀ : ℝ := ∫ t : ℝ, gevreyAutoconvFourier t
  let I₁ : ℝ := ∫ t : ℝ, (1 + |t|) * gevreyAutoconvFourier t
  let J : ℝ := ∫ t : ℝ, (1 + |t|) * exp (-(c / 2) * sqrt |t|)
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg gevreyAutoconvFourier_nonneg
  have hI₁_nn : 0 ≤ I₁ :=
    integral_nonneg fun t ↦ mul_nonneg (by positivity) (gevreyAutoconvFourier_nonneg t)
  have hJ_nn : 0 ≤ J := integral_nonneg fun _ ↦ by positivity
  have hmert_loglog : ∀ᶠ x : ℝ in atTop, EulerProduct.mertensSecondSum x ≤ 2 * log (log x) ∧
      1 ≤ 8 * log (log x) ∧ 8 * log (log x) ≤ log x := by
    let B_MM : ℝ := |EulerProduct.meisselMertensConstant| + 30
    have hlittle := (isLittleO_log_rpow_atTop zero_lt_one).bound (by norm_num : (0 : ℝ) < 1 / 8)
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (max B_MM 1)),
      tendsto_log_atTop.eventually hlittle,
      tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx2 hll h8 hL1
    simp only [Function.comp_apply] at hll; have hL0 : 0 < log x := zero_lt_one.trans_le hL1
    have hm := (abs_le.mp
      (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx2)).2
    rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (log_nonneg hL1), rpow_one, abs_of_pos hL0] at h8
    exact ⟨by dsimp only [B_MM] at hll; linarith [fifteen_div_log_le_thirty hx2, le_max_left B_MM 1,
        le_abs_self EulerProduct.meisselMertensConstant],
      by linarith [le_max_right B_MM 1], by linarith⟩
  refine ⟨C₃, hC₃_ge, I₁ * C_η * J + 1, by positivity, fun {A_R A_s} hA_R hA_s ↦ ?_⟩
  obtain ⟨C_R, hC_R, hbox⟩ := eventually_norm_coordKernel_box_approx hA_R
  filter_upwards [hbox,
    eventually_mul_rpow_neg_le (by norm_num : (0 : ℝ) < 3 / 4) C_R zero_lt_one,
    eventually_log_log_sq_le_rpow (by norm_num : (0 : ℝ) < 1 / 10)
      (div_pos (by linarith : 0 < c' / 4) hA_s),
    eventually_pow_mul_exp_neg_log_tenth (a := c' / 4) (C := 16 * (I₀ + 1) * C_t) (by positivity) 7,
    hmert_loglog, eventually_log_RParam_ge hA_R, eventually_totient_ratio_le_log,
    eventually_two_le_wParam, eventually_wParam_le_RParam hA_R,
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)), eventually_ge_atTop (exp 1)] with
    x hbox_x hCR1 hsq hp7 hmll hRge hWlog hw2 hwR hL1 hx_exp k hk1 s j hs hjs hs_ll
  have hx1 : 1 < x := (one_lt_exp_iff.mpr zero_lt_one).trans_le hx_exp
  have hL0 : 0 < log x := zero_lt_one.trans_le hL1; let B : ℝ := (log x) ^ (1 / 5 : ℝ)
  have hsqrtB : sqrt B = (log x) ^ (1 / 10 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_mul hL0.le]; congr 1; norm_num
  let Q : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1| ≤ B ∧ |q.2| ≤ B}
  obtain ⟨hLk_pos, hRk_le_x, hLk_le, hMk_pos, hMk_ge⟩ :=
    log_RParam_and_Mk_bounds hA_R hx_exp hk1 (hRge k hk1)
  have hRk_ge2 : 2 ≤ RParam x A_R k := hw2.trans (hwR k (mem_Icc.mp hk1).1)
  let M_k : ℝ := (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * log (RParam x A_R k))
  set S := (Icc 1 ⌊RParam x A_R k⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
  let G : Finset ℕ → ℝ × ℝ → ℝ := fun P q ↦
    (∏ p ∈ P, ‖mediumPrimeLocalFactor x A_R k p q.1 q.2‖) * ‖coordKernel x A_R k q.1 q.2‖
  have hP1 : ∀ P ∈ S.powersetCard j, ∀ p ∈ P, 1 ≤ p := fun P hP p hp ↦
    (mem_filter.mp ((mem_powersetCard.mp hP).1 hp)).2.1.one_le
  have hG_int : ∀ P ∈ S.powersetCard j, Integrable (G P) := fun P hP ↦
    integrable_mediumPrimeAbs_of_log_pos hLk_pos P (hP1 P hP)
  have hsplit_sum :
      ∑ P ∈ S.powersetCard j, (j.factorial : ℝ) * mediumPrimeAbsIntegral x A_R k P =
        (∫ q in Q, ∑ P ∈ S.powersetCard j, (j.factorial : ℝ) * G P q) +
        (∑ P ∈ S.powersetCard j, (j.factorial : ℝ) * ∫ q in Qᶜ, G P q) := by
    rw [integral_finsetSum _ fun P hP ↦ ((hG_int P hP).const_mul _).integrableOn]
    simp_rw [integral_const_mul]
    rw [← sum_add_distrib]; refine sum_congr rfl fun P hP ↦ ?_
    rw [← mul_add, mediumPrimeAbsIntegral_def,
      ← integral_add_compl (measurableSet_box B) (hG_int P hP)]
  have hbox_le : ∫ q in Q, ∑ P ∈ S.powersetCard j, (j.factorial : ℝ) * G P q ≤
      (I₁ * C_η * J) * (C₃ * log (s : ℝ)) ^ s * M_k := by
    let g_up : ℝ × ℝ → ℝ := fun q ↦ (M_k * C_η * (C₃ * log (s : ℝ)) ^ s) *
      (((1 + |q.1|) * exp (-(c / 2) * sqrt |q.1|)) * ((1 + |q.2|) * gevreyAutoconvFourier q.2))
    have hint_up : Integrable g_up := by
      rw [Measure.volume_eq_prod]
      exact ((integrable_one_add_abs_mul_exp_neg_sqrt (half_pos hc0)).mul_prod
        integrable_one_add_abs_mul_gevreyAutoconvFourier).const_mul _
    have hpt : ∀ q ∈ Q, ∑ P ∈ S.powersetCard j, (j.factorial : ℝ) * G P q ≤ g_up q :=
      fun q hq ↦ by
      let f : ℕ → ℝ := fun p ↦
        (2 / (p : ℝ)) * min 2 ((1 + |q.1|) * log (p : ℝ) / log (RParam x A_R k))
      have hf_nn : ∀ p, 0 ≤ f p := fun p ↦ mul_nonneg (by positivity) (le_min (by norm_num)
        (div_nonneg (mul_nonneg (by positivity) (log_natCast_nonneg p)) hLk_pos.le))
      have hker : ‖coordKernel x A_R k q.1 q.2‖ ≤ M_k * (((1 + |q.1|) * gevreyAutoconvFourier q.1) *
          ((1 + |q.2|) * gevreyAutoconvFourier q.2)) := by
        have htri := norm_le_norm_sub_add (coordKernel x A_R k q.1 q.2)
          ((M_k : ℂ) * gevreySieveKernel q.1 q.2)
        rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos hMk_pos] at htri
        have h2M : ‖coordKernel x A_R k q.1 q.2‖ ≤ 2 * M_k * ‖gevreySieveKernel q.1 q.2‖ := by
          linarith [hbox_x k hk1 q.1 q.2 hq.1 hq.2,
            mul_le_mul_of_nonneg_left hCR1 (by positivity : 0 ≤ M_k * ‖gevreySieveKernel q.1 q.2‖)]
        exact (h2M.trans (mul_le_mul_of_nonneg_left (norm_gevreySieveKernel_le q.1 q.2)
          (by positivity))).trans_eq (by ring)
      have hG_bd : ∀ P ∈ S.powersetCard j,
          G P q ≤ (∏ p ∈ P, f p) * ‖coordKernel x A_R k q.1 q.2‖ :=
        fun P hP ↦ mul_le_mul_of_nonneg_right
          (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦
            norm_mediumPrimeLocalFactor_le hLk_pos (hP1 P hP p hp) q.1 q.2)
          (norm_nonneg _)
      have hstep1 : ∑ P ∈ S.powersetCard j, (j.factorial : ℝ) * G P q ≤
          (∑ P ∈ S.powersetCard j, (j.factorial : ℝ) * ∏ p ∈ P, f p) *
            (M_k * (((1 + |q.1|) * gevreyAutoconvFourier q.1) *
              ((1 + |q.2|) * gevreyAutoconvFourier q.2))) := by
        rw [sum_mul]; refine sum_le_sum fun P hP ↦ ?_; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hG_bd P hP).trans
          (mul_le_mul_of_nonneg_left hker (prod_nonneg fun p _ ↦ hf_nn p)))
          (Nat.cast_nonneg _)
      have hsum_f : ∑ p ∈ S, f p ≤ C_M * (1 + log (1 + |q.1|)) :=
        (sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
          rcases mem_filter.mp hp with ⟨hI, hpr, _⟩; exact mem_filter.mpr ⟨hI, hpr⟩)
          fun p _ _ ↦ hf_nn p).trans (hmert_min hRk_ge2 q.1)
      have hbase1 : 1 ≤ C_M * (1 + log (1 + |q.1|)) := by
        nlinarith [log_nonneg (by linarith [abs_nonneg q.1] : 1 ≤ 1 + |q.1|)]
      have hcomb := (sum_powersetCard_factorial_mul_prod_le S f (fun p _ ↦ hf_nn p) j).trans
        ((pow_le_pow_left₀ (sum_nonneg fun p _ ↦ hf_nn p) hsum_f j).trans
          (pow_le_pow_right₀ hbase1 hjs))
      have hpw := pointwise_log_pow_mul_exp_neg_sqrt_le hc0 hc1 hs (abs_nonneg q.1)
      have hfourier : gevreyAutoconvFourier q.1 ≤ C_η * exp (-c * sqrt |q.1|) :=
        (abs_of_nonneg (gevreyAutoconvFourier_nonneg q.1)) ▸ hdecay q.1
      have hmul_pow : (C_M * (1 + log (1 + |q.1|))) ^ s * gevreyAutoconvFourier q.1 ≤
          C_η * (C₃ * log (s : ℝ)) ^ s * exp (-(c / 2) * sqrt |q.1|) := by
        calc _ ≤ C_η * C_M ^ s * ((1 + log (1 + |q.1|)) ^ s * exp (-(c / 2) * sqrt |q.1|)) *
                exp (-(c / 2) * sqrt |q.1|) :=
              (mul_le_mul_of_nonneg_left hfourier (by positivity)).trans_eq (by
                rw [mul_pow, show exp (-c * sqrt |q.1|) =
                  exp (-(c / 2) * sqrt |q.1|) * exp (-(c / 2) * sqrt |q.1|) by
                    rw [← exp_add]; congr 1; ring]; ring)
          _ ≤ C_η * C_M ^ s * (D₁ * log (s : ℝ)) ^ s * exp (-(c / 2) * sqrt |q.1|) := by gcongr
          _ = C_η * (C₃ * log (s : ℝ)) ^ s * exp (-(c / 2) * sqrt |q.1|) := by
              dsimp only [C₃]; rw [mul_pow, mul_pow, mul_pow]; ring
      have hg_nn : 0 ≤ M_k * (((1 + |q.1|) * gevreyAutoconvFourier q.1) *
          ((1 + |q.2|) * gevreyAutoconvFourier q.2)) := mul_nonneg hMk_pos.le
        (mul_nonneg (mul_nonneg (by positivity) (gevreyAutoconvFourier_nonneg q.1))
          (mul_nonneg (by positivity) (gevreyAutoconvFourier_nonneg q.2)))
      have h12_nn : 0 ≤ M_k * (1 + |q.1|) * ((1 + |q.2|) * gevreyAutoconvFourier q.2) :=
        mul_nonneg (mul_nonneg hMk_pos.le (by positivity))
          (mul_nonneg (by positivity) (gevreyAutoconvFourier_nonneg q.2))
      exact hstep1.trans (((mul_le_mul_of_nonneg_right hcomb hg_nn).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hmul_pow h12_nn).trans_eq (by dsimp only [g_up]; ring)))
    calc _ ≤ ∫ q : ℝ × ℝ, g_up q :=
          (setIntegral_mono_on
            (integrable_finsetSum _ fun P hP ↦ ((hG_int P hP).const_mul _).integrableOn)
            hint_up.integrableOn (measurableSet_box B) hpt).trans
            (setIntegral_le_integral hint_up (Eventually.of_forall fun q ↦ by
              dsimp only [g_up]
              have hlogs : 0 ≤ log (s : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ s))
              exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
                (mul_nonneg (by positivity) (gevreyAutoconvFourier_nonneg q.2)))))
      _ = (I₁ * C_η * J) * (C₃ * log (s : ℝ)) ^ s * M_k := by
          dsimp only [g_up, I₁, J]
          rw [integral_const_mul, Measure.volume_eq_prod,
            integral_prod_mul (f := fun t : ℝ ↦ (1 + |t|) * exp (-(c / 2) * sqrt |t|))
              (g := fun t : ℝ ↦ (1 + |t|) * gevreyAutoconvFourier t)]; ring
  have htail_term : ∑ P ∈ S.powersetCard j, (j.factorial : ℝ) * ∫ q in Qᶜ, G P q ≤
      (C₃ * log (s : ℝ)) ^ s * M_k := by
    have h1d := (htail B (rpow_nonneg hL0.le _)).2; rw [hsqrtB] at h1d
    have hker_tail := setIntegral_compl_box_norm_coordKernel_le hL1 hLk_pos hLk_le hWlog hC_t h1d
    have hP_tail : ∀ P ∈ S.powersetCard j,
        ∫ q in Qᶜ, G P q ≤
          (∏ p ∈ P, (4 / (p : ℝ))) * ∫ q in Qᶜ, ‖coordKernel x A_R k q.1 q.2‖ :=
      fun P hP ↦ by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hG_int P hP).integrableOn
        ((integrable_coordKernel_of_log_pos hLk_pos).norm.const_mul _).integrableOn
        (measurableSet_box B).compl fun q _ ↦ mul_le_mul_of_nonneg_right
          (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦
            norm_mediumPrimeLocalFactor_le_four_div hLk_pos (hP1 P hP p hp) q.1 q.2)
          (norm_nonneg _)
    have hsum_S : ∑ p ∈ S, (4 / (p : ℝ)) ≤ 8 * log (log x) := by
      rw [show ∑ p ∈ S, (4 / (p : ℝ)) = 4 * ∑ p ∈ S, (1 / (p : ℝ)) by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
      have h2 : ∑ p ∈ S, (1 / (p : ℝ)) ≤ EulerProduct.mertensSecondSum x := by
        rw [EulerProduct.mertensSecondSum_eq]
        exact sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
          rcases mem_filter.mp hp with ⟨hI, hpr, _⟩
          exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hI).2.trans (Nat.floor_mono hRk_le_x), hpr⟩)
          fun _ _ _ ↦ by positivity
      linarith [hmll.1]
    have hpow_tail : (∑ p ∈ S, (4 / (p : ℝ))) ^ j ≤ exp (A_s * (log (log x)) ^ 2) := by
      calc (∑ p ∈ S, (4 / (p : ℝ))) ^ j
          ≤ (8 * log (log x)) ^ s :=
            (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) hsum_S j).trans
              (pow_le_pow_right₀ hmll.2.1 hjs)
        _ = exp ((s : ℝ) * log (8 * log (log x))) := by
            rw [exp_nat_mul, exp_log (by linarith [hmll.2.1])]
        _ ≤ exp (A_s * (log (log x)) ^ 2) := exp_le_exp.mpr <|
            (mul_le_mul hs_ll (log_le_log (by linarith [hmll.2.1]) hmll.2.2)
              (log_nonneg hmll.2.1) (mul_nonneg hA_s.le (log_nonneg hL1))).trans_eq (by ring)
    have hle_inv : exp (A_s * (log (log x)) ^ 2) *
        (16 * (I₀ + 1) * C_t * (log x) ^ 6 * exp (-(c' / 2) * (log x) ^ (1 / 10 : ℝ))) ≤
          (log x)⁻¹ := by
      rw [← one_mul (log x)⁻¹, le_mul_inv_iff₀ hL0]
      have hsqA : A_s * (log (log x)) ^ 2 ≤ (c' / 4) * (log x) ^ (1 / 10 : ℝ) :=
        (mul_le_mul_of_nonneg_left hsq hA_s.le).trans_eq (by field_simp [hA_s.ne'])
      have hexp_mul :
          exp (A_s * (log (log x)) ^ 2) * exp (-(c' / 2) * (log x) ^ (1 / 10 : ℝ)) ≤
            exp (-(c' / 4) * (log x) ^ (1 / 10 : ℝ)) := by
        rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
      exact ((by ring : _ = (16 * (I₀ + 1) * C_t * (log x) ^ 7) *
        (exp (A_s * (log (log x)) ^ 2) * exp (-(c' / 2) * (log x) ^ (1 / 10 : ℝ)))).trans_le
        (mul_le_mul_of_nonneg_left hexp_mul (by positivity))).trans hp7
    have hsum_le : ∑ P ∈ S.powersetCard j, (j.factorial : ℝ) * ∫ q in Qᶜ, G P q ≤
        (∑ P ∈ S.powersetCard j, (j.factorial : ℝ) * ∏ p ∈ P, (4 / (p : ℝ))) *
          ∫ q in Qᶜ, ‖coordKernel x A_R k q.1 q.2‖ := by
      rw [sum_mul]; exact sum_le_sum fun P hP ↦ by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hP_tail P hP) (Nat.cast_nonneg _)
    have hs3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hlogs1 : 1 ≤ log (s : ℝ) :=
      (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_d9])
    have hpow_ge1 : 1 ≤ (C₃ * log (s : ℝ)) ^ s :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith [hC₃_ge]) hlogs1)
    have hprod_bound : (∑ P ∈ S.powersetCard j, (j.factorial : ℝ) * ∏ p ∈ P, (4 / (p : ℝ))) *
        ∫ q in Qᶜ, ‖coordKernel x A_R k q.1 q.2‖ ≤ M_k :=
      (mul_le_mul ((sum_powersetCard_factorial_mul_prod_le S (fun p ↦ 4 / (p : ℝ))
        (fun _ _ ↦ by positivity) j).trans hpow_tail) hker_tail
        (integral_nonneg fun _ ↦ norm_nonneg _) (exp_pos _).le).trans (hle_inv.trans hMk_ge)
    exact (hsum_le.trans hprod_bound).trans (le_mul_of_one_le_left hMk_pos.le hpow_ge1)
  rw [hsplit_sum]
  exact (add_le_add hbox_le htail_term).trans_eq (by ring)

/-- Uniform factorial-weighted sum bound for `mediumPrimeAbsIntegral x A k P` over `j`-element
subsets of medium primes `w(x) < p ≤ R_k(x, A)` for all `0 ≤ j ≤ s ≤ A log k` (`3 ≤ s`,
`2 ≤ k ≤ K(x)`). -/
theorem eventually_sum_mediumPrimeAbsIntegral_le :
    ∃ C₃ : ℝ, 3 ≤ C₃ ∧ ∃ C_C > 0, ∀ {A : ℝ}, 1 ≤ A →
      ∀ᶠ x : ℝ in Filter.atTop, ∀ k ∈ Finset.Icc 2 (KParam x),
        ∀ s j : ℕ, 3 ≤ s → j ≤ s → (s : ℝ) ≤ A * Real.log k →
          ∑ P ∈ ((Finset.Icc 1 ⌊RParam x A k⌋₊).filter
              (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))).powersetCard j,
            (j.factorial : ℝ) * mediumPrimeAbsIntegral x A k P ≤
          C_C * (C₃ * Real.log s) ^ s *
            ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k))) := by
  obtain ⟨C₃, hC₃, C_C, hC_C, hcore⟩ := eventually_sum_mediumPrimeAbsIntegral_core
  refine ⟨C₃, hC₃, C_C, hC_C, fun {A} hA ↦ ?_⟩
  filter_upwards [hcore (by linarith : 0 ≤ A) (by linarith : 0 < A),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (exp 1)] with x hcore_x hL1 hx_exp k hk s j hs hjs hs_le
  have hk1 : k ∈ Icc 1 (KParam x) :=
    mem_Icc.mpr ⟨by have := (mem_Icc.mp hk).1; omega, (mem_Icc.mp hk).2⟩
  have hx1 : 1 < x := (one_lt_exp_iff.mpr zero_lt_one).trans_le hx_exp
  have hL0 : 0 < log x := zero_lt_one.trans_le hL1
  have hlogk_le : log (k : ℝ) ≤ (1 / 1000 : ℝ) * log (log x) :=
    (log_le_log (by exact_mod_cast (by have := (mem_Icc.mp hk1).1; omega : 0 < k))
      ((Nat.cast_le.mpr (mem_Icc.mp hk).2).trans (KParam_cast_le hx1.le))).trans_eq
      (log_rpow hL0 _)
  exact hcore_x k hk1 s j hs hjs (by nlinarith [log_nonneg hL1])

/-- Uniform factorial-weighted sum bound over `j`-element subsets of medium primes
`w(x) < p ≤ R_k(x, A)` for `2 ≤ k ≤ K(x)`, `3 ≤ s`, `0 ≤ j ≤ s ≤ A log k`, and `1 ≤ m, m'`. -/
theorem eventually_sum_norm_mediumPrimeCoordIntegral_le :
    ∃ C₃ : ℝ, 3 ≤ C₃ ∧ ∃ C_C > 0, ∀ {A : ℝ}, 1 ≤ A →
      ∀ᶠ x : ℝ in Filter.atTop, ∀ k ∈ Finset.Icc 2 (KParam x),
        ∀ s j : ℕ, 3 ≤ s → j ≤ s → (s : ℝ) ≤ A * Real.log k →
        ∀ m m' : ℕ, 1 ≤ m → 1 ≤ m' →
          ∑ P ∈ ((Finset.Icc 1 ⌊RParam x A k⌋₊).filter
              (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))).powersetCard j,
            (j.factorial : ℝ) * ‖mediumPrimeCoordIntegral x A k m m' P‖ ≤
          C_C * (C₃ * Real.log s) ^ s *
            ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k))) := by
  obtain ⟨C₃, hC₃, C_C, hC_C, habs⟩ := eventually_sum_mediumPrimeAbsIntegral_le
  refine ⟨C₃, hC₃, C_C, hC_C, fun {A} hA ↦ ?_⟩
  filter_upwards [habs hA, eventually_log_RParam_ge (by linarith : 0 ≤ A),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
    x habs_x hRge hL1 k hk s j hs hjs hs_le m m' hm hm'
  have hk1 : k ∈ Icc 1 (KParam x) :=
    mem_Icc.mpr ⟨by have := (mem_Icc.mp hk).1; omega, (mem_Icc.mp hk).2⟩
  have hLk_pos : 0 < log (RParam x A k) :=
    lt_of_lt_of_le (mul_pos (by positivity) (rpow_pos_of_pos (zero_lt_one.trans_le hL1) _))
      (hRge k hk1)
  refine (sum_le_sum fun P hP ↦ mul_le_mul_of_nonneg_left
    (norm_mediumPrimeCoordIntegral_le_abs hLk_pos hm hm' P fun p hp ↦
      (mem_filter.mp ((mem_powersetCard.mp hP).1 hp)).2.1.one_le)
    (Nat.cast_nonneg _)).trans (habs_x k hk s j hs hjs hs_le)

/-- Uniform sum bound for singleton medium-prime coordinate integrals at shift `k = 1`, for all
`1 ≤ m, m'`. -/
theorem eventually_sum_norm_mediumPrimeCoordIntegral_one_le :
    ∃ C_one > 0, ∀ {A : ℝ}, 0 ≤ A → ∀ᶠ x : ℝ in Filter.atTop, ∀ m m' : ℕ, 1 ≤ m → 1 ≤ m' →
      ∑ p ∈ (Finset.Icc 1 ⌊RParam x A 1⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
        ‖mediumPrimeCoordIntegral x A 1 m m' {p}‖ ≤
      C_one * ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A 1))) := by
  obtain ⟨C₃, hC₃, C_C, hC_C, hcore⟩ := eventually_sum_mediumPrimeAbsIntegral_core
  have hlog3_pos : 0 < Real.log (3 : ℕ) := by
    simpa using Real.log_pos (by norm_num : (1 : ℝ) < 3)
  refine ⟨C_C * (C₃ * Real.log (3 : ℕ)) ^ 3, by positivity, fun {A} hA ↦ ?_⟩
  filter_upwards [hcore (A_R := A) (A_s := 1) hA zero_lt_one, eventually_one_le_KParam,
    eventually_log_RParam_ge hA,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (3 : ℝ)),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
    x hx hK1 hRge hll3 hL1 m m' hm hm'
  simp only [Function.comp_apply] at hll3
  have hk1 : (1 : ℕ) ∈ Icc 1 (KParam x) := mem_Icc.mpr ⟨le_rfl, hK1⟩
  have hLk_pos : 0 < log (RParam x A 1) :=
    lt_of_lt_of_le (mul_pos (by positivity) (rpow_pos_of_pos (zero_lt_one.trans_le hL1) _))
      (hRge 1 hk1)
  set S := (Icc 1 ⌊RParam x A 1⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
  have hsum_eq :
      ∑ p ∈ S, ‖mediumPrimeCoordIntegral x A 1 m m' {p}‖ =
        ∑ P ∈ S.powersetCard 1,
          ((1 : ℕ).factorial : ℝ) * ‖mediumPrimeCoordIntegral x A 1 m m' P‖ := by
    refine Finset.sum_bij (fun p _ ↦ ({p} : Finset ℕ)) ?_ ?_ ?_ (fun _ _ ↦ by simp)
    · intro p hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hp, by simp⟩
    · intro _ _ _ _ h
      exact Finset.singleton_injective h
    · intro P hP
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hP).2
      exact ⟨p, (Finset.mem_powersetCard.mp hP).1 (Finset.mem_singleton_self p), rfl⟩
  rw [hsum_eq]
  refine (Finset.sum_le_sum fun P hP ↦ mul_le_mul_of_nonneg_left
    (norm_mediumPrimeCoordIntegral_le_abs hLk_pos hm hm' P fun p hp ↦
      (mem_filter.mp ((mem_powersetCard.mp hP).1 hp)).2.1.one_le)
    (Nat.cast_nonneg _)).trans (hx 1 hk1 3 1 le_rfl (by omega) (by norm_num; linarith))

end MediumPrimeBound

end Papers.arxiv_2604_15042
