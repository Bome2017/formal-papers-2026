module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "On the series expansion of
   k-free Dirichlet series and its analytical continuation", arXiv:2603.22775,
   https://arxiv.org/abs/2603.22775v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_22775.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Positivity
import Papers.arxiv_2603_22775.AnalyticContinuation

/-!
# Stieltjes-Type Expansion and Proof of Theorem 1 for $k$-Free Dirichlet Series

This module proves Section 2 (Eqs. (30)–(46)), Theorem 1 (Eq. (5)), the derivative limit
characterization (Eq. (21)), and the $n = 0$ / squarefree corollaries (Eqs. (10)–(13)) of
`arXiv:2603.22775v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_22775.integral_log_pow_div_self`: elementary logarithmic integral
  $\int_1^x t^{-1} \log^m t\,dt = (\log x)^{m+1}/(m+1)$.
- `Papers.arxiv_2603_22775.kFreePartialLogSum_eq`: Abel summation formula for
  $S_{k,m}(x) = \sum_{j \le x} \mu^{(k)}(j) (\log j)^m / j$.
- `Papers.arxiv_2603_22775.integrableOn_log_pow_div_sq_mul_powerFreeError`,
  `Papers.arxiv_2603_22775.integrableOn_stieltjesKernel_mul_powerFreeError`,
  `Papers.arxiv_2603_22775.isBigO_kFreePartialLogSum_sub_of_isBigO`,
  `Papers.arxiv_2603_22775.tendsto_kFreePartialLogSum_sub`: convergence and error bounds.
- `Papers.arxiv_2603_22775.hasSum_integral_cpow_powerFreeError`,
  `Papers.arxiv_2603_22775.hasSum_mul_integral_cpow_powerFreeError`,
  `Papers.arxiv_2603_22775.hasSum_kFreeRegularPart_at_one`,
  `Papers.arxiv_2603_22775.gammaMK_eq_constB_add_stieltjesCoeffY`: power series at $s = 1$
  identifying $\gamma_m^{M,k} = B_m + y_m$.
- `Papers.arxiv_2603_22775.theorem1_gammaMKReal`, `Papers.arxiv_2603_22775.theorem1_gammaMK`,
  `Papers.arxiv_2603_22775.theorem1_gammaMKReal_nat`: Theorem 1 limit representation.
- `Papers.arxiv_2603_22775.eq13_gammaMK_zero`, `Papers.arxiv_2603_22775.eq11_wolf_sqfree`,
  `Papers.arxiv_2603_22775.eq12_repaired_isBigO`,
  `Papers.arxiv_2603_22775.eq10_repaired_isBigO`: $n = 0$ and squarefree corollaries.

## Source correspondence

- `k_free_mu_v1_22mar26_final2.tex`:
  - Section 1, Theorem 1 (Eq. (5)), Eqs. (10)–(13), Eq. (21).
  - Section 2 (Proof of Theorem 1), Eqs. (30)–(46).
-/

public section

namespace Papers.arxiv_2603_22775

open Filter Finset MeasureTheory PaperLib
open scoped ArithmeticFunction Topology

/-! ### Elementary logarithmic integrals and integrability helpers -/

/-- Elementary logarithmic integral: $\int_1^x \frac{(\log t)^m}{t}\,dt =
\frac{(\log x)^{m+1}}{m+1}$ for $m \in \mathbb{N}$ and $x \ge 1$. -/
theorem integral_log_pow_div_self (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, (Real.log t) ^ m / t = (Real.log x) ^ (m + 1) / (m + 1 : ℝ) := by
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  have hF : ∀ t ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ (m + 1) / (m + 1 : ℝ))
        ((Real.log t) ^ m / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have htpos : 0 < t := zero_lt_one.trans_le ht.1
    have hlog := Real.hasDerivAt_log htpos.ne'
    have hpow := (hlog.pow (m + 1)).div_const (m + 1 : ℝ)
    convert hpow using 1
    push_cast
    field_simp [hm1, htpos.ne']
  have hcont : ContinuousOn (fun t : ℝ ↦ (Real.log t) ^ m / t) (Set.uIcc (1 : ℝ) x) := by
    rw [Set.uIcc_of_le hx]
    refine (ContinuousOn.pow (Real.continuousOn_log.mono ?_) m).div continuousOn_id ?_
    · intro t ht; exact (zero_lt_one.trans_le ht.1).ne'
    · intro t ht; exact (zero_lt_one.trans_le ht.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
  simp

private lemma measurable_kFreeCount' (k : ℕ) :
    Measurable (fun t : ℝ ↦ (Nat.kFreeCount k t : ℝ)) := by
  have hfun : (fun t : ℝ ↦ (Nat.kFreeCount k t : ℝ)) =
      (fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 n, (ArithmeticFunction.powerFreeInd k m : ℝ)) ∘
        fun t : ℝ ↦ ⌊t⌋₊ := by
    ext t; exact Nat.cast_kFreeCount_eq_sum_powerFreeInd k t
  rw [hfun]
  exact measurable_from_top.comp Nat.measurable_floor

private lemma measurable_powerFreeError' (k : ℕ) :
    Measurable (Nat.powerFreeError k) := by
  have hfun : Nat.powerFreeError k =
      fun t : ℝ ↦ (Nat.kFreeCount k t : ℝ) - t / (riemannZeta (k : ℂ)).re := by
    ext t; exact Nat.powerFreeError_def k t
  rw [hfun]
  exact (measurable_kFreeCount' k).sub (measurable_id.div_const _)

private lemma log_le_rpow_div {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Real.log t ≤ t ^ c / c := by
  have h1 : Real.log (t ^ c) ≤ t ^ c - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht c)
  rw [Real.log_rpow ht] at h1
  rw [le_div_iff₀ hc, mul_comm]
  linarith

private lemma log_pow_le_const_mul_rpow (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → (Real.log t) ^ j ≤ C * t ^ δ := by
  let c : ℝ := δ / (j + 1 : ℝ)
  have hc : 0 < c := div_pos hδ (by positivity)
  refine ⟨(1 / c) ^ j, by positivity, fun t ht ↦ ?_⟩
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 : Real.log t ≤ (1 / c) * t ^ c := by
    simpa [one_div, div_eq_inv_mul] using log_le_rpow_div hc htpos
  calc (Real.log t) ^ j
      ≤ ((1 / c) * t ^ c) ^ j := pow_le_pow_left₀ hlog_nn h1 j
    _ = (1 / c) ^ j * (t ^ c) ^ j := mul_pow _ _ _
    _ = (1 / c) ^ j * t ^ (c * j) := by rw [← Real.rpow_natCast (t ^ c), ← Real.rpow_mul htpos.le]
    _ ≤ (1 / c) ^ j * t ^ δ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht ?_) (by positivity)
        have hle : (j : ℝ) ≤ j + 1 := by linarith
        calc c * j = δ * ((j : ℝ) / (j + 1 : ℝ)) := by simp [c]; ring
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hle) hδ.le
          _ = δ := mul_one δ

private lemma tendsto_rpow_neg_mul_log_pow_zero {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ (-a) * (Real.log t) ^ j) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := log_pow_le_const_mul_rpow j (half_pos ha)
  have hpow : Tendsto (fun t : ℝ ↦ C * t ^ (-(a / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (half_pos ha)).const_mul C
  refine squeeze_zero_norm' ?_ hpow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hnn : 0 ≤ t ^ (-a) * (Real.log t) ^ j :=
    mul_nonneg (Real.rpow_nonneg htpos.le _) (pow_nonneg (Real.log_nonneg ht) _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc t ^ (-a) * (Real.log t) ^ j
      ≤ t ^ (-a) * (C * t ^ (a / 2)) :=
        mul_le_mul_of_nonneg_left (hC t ht) (Real.rpow_nonneg htpos.le _)
    _ = C * (t ^ (-a) * t ^ (a / 2)) := by ring
    _ = C * t ^ (-(a / 2)) := by
        rw [← Real.rpow_add htpos, show -a + a / 2 = -(a / 2) by ring]

private lemma integrableOn_rpow_mul_log_pow_Ioi {α a : ℝ} (hα : α < -1) (ha : 1 ≤ a) (j : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ α * (Real.log t) ^ j) (Set.Ioi a) := by
  let δ : ℝ := (-1 - α) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  obtain ⟨C, _, hC⟩ := log_pow_le_const_mul_rpow j hδ
  have hdom : IntegrableOn (fun t : ℝ ↦ C * t ^ (α + δ)) (Set.Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by simp only [δ]; linarith)
      (zero_lt_one.trans_le ha)).const_mul C
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ α * (Real.log t) ^ j)
      (volume.restrict (Set.Ioi a)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
      Or.inl (zero_lt_one.trans_le (ha.trans (Set.mem_Ioi.mp ht).le)).ne').mul ?_
    exact (Real.continuousOn_log.mono fun t ht ↦
      (zero_lt_one.trans_le (ha.trans (Set.mem_Ioi.mp ht).le)).ne').pow j
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := ha.trans (Set.mem_Ioi.mp ht).le
  have htpos : 0 < t := zero_lt_one.trans_le ht1
  have hnn : 0 ≤ t ^ α * (Real.log t) ^ j :=
    mul_nonneg (Real.rpow_nonneg htpos.le _) (pow_nonneg (Real.log_nonneg ht1) _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc t ^ α * (Real.log t) ^ j
      ≤ t ^ α * (C * t ^ δ) := mul_le_mul_of_nonneg_left (hC t ht1) (Real.rpow_nonneg htpos.le _)
    _ = C * (t ^ α * t ^ δ) := by ring
    _ = C * t ^ (α + δ) := by rw [← Real.rpow_add htpos]

/-- Integrability of $\frac{(\log t)^j}{t^2} f_k(t)$ on $(1, \infty)$ for $k \ge 2$ and all
$j \in \mathbb{N}$. -/
theorem integrableOn_log_pow_div_sq_mul_powerFreeError {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ j / t ^ 2 * Nat.powerFreeError k t)
      (Set.Ioi (1 : ℝ)) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα : (1 : ℝ) / (k : ℝ) - 2 < -1 := by
    have : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    linarith
  let C : ℝ := 1 + (k : ℝ) / ((k : ℝ) - 1)
  have hdom : IntegrableOn (fun t : ℝ ↦ C * (t ^ ((1 : ℝ) / k - 2) * (Real.log t) ^ j))
      (Set.Ioi (1 : ℝ)) :=
    (integrableOn_rpow_mul_log_pow_Ioi hα le_rfl j).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (Real.log t) ^ j / t ^ 2 * Nat.powerFreeError k t)
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi).mul
      (measurable_powerFreeError' k).aestronglyMeasurable
    refine ((Real.continuousOn_log.mono fun t ht ↦
      (zero_lt_one.trans (Set.mem_Ioi.mp ht)).ne').pow j).div (continuousOn_pow 2) ?_
    intro t ht
    exact pow_ne_zero 2 (zero_lt_one.trans (Set.mem_Ioi.mp ht)).ne'
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
  have htpos : 0 < t := zero_lt_one.trans_le ht1
  have hlog_nn : 0 ≤ (Real.log t) ^ j := pow_nonneg (Real.log_nonneg ht1) j
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hlog_nn, abs_of_pos (sq_pos_of_pos htpos)]
  have herr := Nat.abs_powerFreeError_le hk ht1
  have hpow : t ^ ((1 : ℝ) / k) / t ^ 2 = t ^ ((1 : ℝ) / k - 2) := by
    rw [← Real.rpow_two t, ← Real.rpow_sub htpos]
  calc (Real.log t) ^ j / t ^ 2 * |Nat.powerFreeError k t|
      ≤ (Real.log t) ^ j / t ^ 2 * (C * t ^ ((1 : ℝ) / k)) :=
        mul_le_mul_of_nonneg_left herr (div_nonneg hlog_nn (sq_nonneg t))
    _ = C * ((t ^ ((1 : ℝ) / k) / t ^ 2) * (Real.log t) ^ j) := by ring
    _ = C * (t ^ ((1 : ℝ) / k - 2) * (Real.log t) ^ j) := by rw [hpow]

/-- Integrability of the Stieltjes kernel $\frac{(\log t)^m - m (\log t)^{m-1}}{t^2} f_k(t)$ on
$(1, \infty)$ for $k \ge 2$ and all $m \in \mathbb{N}$. -/
theorem integrableOn_stieltjesKernel_mul_powerFreeError {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    IntegrableOn
      (fun t : ℝ ↦
        ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 *
          Nat.powerFreeError k t)
      (Set.Ioi (1 : ℝ)) := by
  have h1 := integrableOn_log_pow_div_sq_mul_powerFreeError hk m
  have h2 := (integrableOn_log_pow_div_sq_mul_powerFreeError hk (m - 1)).const_mul (m : ℝ)
  refine (h1.sub h2).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply]
  ring

/-! ### Abel summation identity for $S_{k,m}(x)$ (Eqs. (30)–(33)) -/

private lemma hasDerivAt_log_pow_div_self (m : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ m / y)
      (-(((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2)) t := by
  cases m with
  | zero =>
    have hfun : (fun y : ℝ ↦ (Real.log y) ^ 0 / y) = fun y : ℝ ↦ y⁻¹ := by
      ext y; simp [one_div]
    rw [hfun]
    convert hasDerivAt_inv ht.ne' using 1
    simp
  | succ m =>
    have hlog := Real.hasDerivAt_log ht.ne'
    have hpow := hlog.pow (m + 1)
    have hdiv := hpow.div (hasDerivAt_id t) ht.ne'
    convert hdiv using 1
    · ext y; simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, id_eq, Pi.pow_apply]
      field_simp [ht.ne']
      ring

/-- Abel summation identity for the weighted $k$-free logarithmic partial sum $S_{k,m}(x)$
(Eqs. (30)–(33)): for $k \ge 2$, $m \in \mathbb{N}$, and $x \ge 1$,
$$S_{k,m}(x) = \frac{(\log x)^{m+1}}{\Re(\zeta(k))(m+1)} + \frac{(\log x)^m}{x} f_k(x) + B_m +
\int_1^x \frac{(\log t)^m - m (\log t)^{m-1}}{t^2} f_k(t)\,dt.$$ -/
theorem kFreePartialLogSum_eq {k : ℕ} (hk : 2 ≤ k) (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    kFreePartialLogSum k m x =
      (Real.log x) ^ (m + 1) / ((riemannZeta (k : ℂ)).re * (m + 1 : ℝ)) +
        (Real.log x) ^ m / x * Nat.powerFreeError k x +
        constB k m +
        ∫ t in Set.Ioc (1 : ℝ) x,
          ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 *
            Nat.powerFreeError k t := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hζpos : 0 < (riemannZeta (k : ℂ)).re :=
    zero_lt_one.trans (Nat.riemannZeta_natCast_re_gt_one hk)
  let c : ℕ → ℝ := fun n ↦ (ArithmeticFunction.powerFreeInd k n : ℝ)
  let g : ℝ → ℝ := fun t ↦ (Real.log t) ^ m / t
  let K : ℝ → ℝ := fun t ↦ ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2
  have hc0 : c 0 = 0 := by simp [c]
  have hg_diff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ g t := fun t ht ↦
    (hasDerivAt_log_pow_div_self m (zero_lt_one.trans_le ht.1)).differentiableAt
  have hg_deriv : ∀ t ∈ Set.Icc (1 : ℝ) x, deriv g t = -K t := fun t ht ↦
    (hasDerivAt_log_pow_div_self m (zero_lt_one.trans_le ht.1)).deriv
  have hlog_cont : ContinuousOn Real.log (Set.Icc (1 : ℝ) x) :=
    Real.continuousOn_log.mono fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'
  have hK_cont : ContinuousOn K (Set.Icc (1 : ℝ) x) := by
    refine ((hlog_cont.pow m).sub (continuousOn_const.mul (hlog_cont.pow (m - 1)))).div
      (continuousOn_pow 2) fun t ht ↦ pow_ne_zero 2 (zero_lt_one.trans_le ht.1).ne'
  have hg_int : IntegrableOn (deriv g) (Set.Icc (1 : ℝ) x) :=
    hK_cont.neg.integrableOn_Icc.congr_fun (fun t ht ↦ (hg_deriv t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₀ c hc0 x hg_diff hg_int
  have hsum_eq : ∀ y : ℝ, ∑ n ∈ Finset.Icc 0 ⌊y⌋₊, c n = (Nat.kFreeCount k y : ℝ) := by
    intro y
    rw [Nat.cast_kFreeCount_eq_sum_powerFreeInd]
    have hIcc : Finset.Icc 0 ⌊y⌋₊ = insert 0 (Finset.Icc 1 ⌊y⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hc0, zero_add]
  have hlhs_eq : ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, g n * c n = kFreePartialLogSum k m x := by
    rw [kFreePartialLogSum_def]
    have hIcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hc0, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [g, c]
    ring
  rw [hlhs_eq, hsum_eq x] at habel
  have hint_congr : ∫ t in Set.Ioc (1 : ℝ) x, deriv g t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n =
      -(∫ t in Set.Ioc (1 : ℝ) x, K t * (Nat.kFreeCount k t : ℝ)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hg_deriv t (Set.Ioc_subset_Icc_self ht), hsum_eq t, neg_mul]
  rw [hint_congr, sub_neg_eq_add] at habel
  have hQ_eq : ∀ t : ℝ,
      (Nat.kFreeCount k t : ℝ) = t / (riemannZeta (k : ℂ)).re + Nat.powerFreeError k t := by
    intro t; linarith [Nat.powerFreeError_def k t]
  have hmain_int_int : IntegrableOn (fun t : ℝ ↦ K t * (t / (riemannZeta (k : ℂ)).re))
      (Set.Ioc (1 : ℝ) x) :=
    (hK_cont.mul (continuousOn_id.div_const _)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have herr_int : IntegrableOn (fun t : ℝ ↦ K t * Nat.powerFreeError k t) (Set.Ioc (1 : ℝ) x) :=
    (integrableOn_stieltjesKernel_mul_powerFreeError hk m).mono_set Set.Ioc_subset_Ioi_self
  have hsplit : ∫ t in Set.Ioc (1 : ℝ) x, K t * (Nat.kFreeCount k t : ℝ) =
      (∫ t in Set.Ioc (1 : ℝ) x, K t * (t / (riemannZeta (k : ℂ)).re)) +
        ∫ t in Set.Ioc (1 : ℝ) x, K t * Nat.powerFreeError k t := by
    rw [← integral_add hmain_int_int herr_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [hQ_eq t, mul_add]
  have hmain_eval :
      ∫ t in Set.Ioc (1 : ℝ) x, K t * (t / (riemannZeta (k : ℂ)).re) =
        ((Real.log x) ^ (m + 1) / (m + 1 : ℝ) -
          if m = 0 then 0 else (Real.log x) ^ m) / (riemannZeta (k : ℂ)).re := by
    have hcongr : ∫ t in Set.Ioc (1 : ℝ) x, K t * (t / (riemannZeta (k : ℂ)).re) =
        (∫ t in (1 : ℝ)..x,
          ((Real.log t) ^ m / t - (m : ℝ) * ((Real.log t) ^ (m - 1) / t))) /
          (riemannZeta (k : ℂ)).re := by
      rw [intervalIntegral.integral_of_le hx, ← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have htne : t ≠ 0 := (zero_lt_one.trans ht.1).ne'
      dsimp only [K]
      field_simp [htne]
    rw [hcongr]
    congr 1
    have hci : ∀ j : ℕ, IntervalIntegrable (fun t : ℝ ↦ (Real.log t) ^ j / t) volume 1 x := by
      intro j
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hx]
      exact (hlog_cont.pow j).div continuousOn_id
        fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'
    rw [intervalIntegral.integral_sub (hci m) ((hci (m - 1)).const_mul (m : ℝ)),
      intervalIntegral.integral_const_mul, integral_log_pow_div_self m hx,
      integral_log_pow_div_self (m - 1) hx]
    cases m with
    | zero => simp
    | succ m =>
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [mul_div_cancel₀ _ hm1]
  rw [habel, hsplit, hmain_eval, hQ_eq x]
  dsimp only [g, K]
  cases m with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, ↓reduceIte, sub_zero, Nat.cast_zero, constB_zero]
    field_simp [hxpos.ne', hζpos.ne']
    ring
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, constB_succ]
    have hm2 : ((m + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hxpos.ne', hζpos.ne', hm2]
    ring

/-! ### Tail integral asymptotics and convergence (Eqs. (35)–(36)) -/

private lemma integral_Ioi_rpow_mul_log_pow_le {α : ℝ} (hα : α < -1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, Real.exp 1 ≤ x →
      ∫ t in Set.Ioi x, t ^ α * (Real.log t) ^ m ≤ C * (x ^ (α + 1) * (Real.log x) ^ m) := by
  let a : ℝ := -(α + 1)
  have ha : 0 < a := by simp only [a]; linarith
  have hstep : ∀ j : ℕ, ∀ x : ℝ, 1 ≤ x →
      ∫ t in Set.Ioi x, t ^ α * (Real.log t) ^ j =
        x ^ (α + 1) * (Real.log x) ^ j / a +
          if j = 0 then 0 else
            ((j : ℝ) / a) * ∫ t in Set.Ioi x, t ^ α * (Real.log t) ^ (j - 1) := by
    intro j x hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    have hF_deriv : ∀ t : ℝ, 1 ≤ t →
        HasDerivAt (fun y : ℝ ↦ -(y ^ (α + 1) * (Real.log y) ^ j / a))
          (t ^ α * (Real.log t) ^ j -
            if j = 0 then 0 else ((j : ℝ) / a) * (t ^ α * (Real.log t) ^ (j - 1))) t := by
      intro t ht
      have htpos : 0 < t := zero_lt_one.trans_le ht
      have hrp : HasDerivAt (fun y : ℝ ↦ y ^ (α + 1)) ((α + 1) * t ^ α) t := by
        simpa [add_sub_cancel_right] using
          Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl htpos.ne')
      cases j with
      | zero =>
        simp only [pow_zero, mul_one, ↓reduceIte, sub_zero]
        convert (hrp.div_const a).neg using 1
        rw [show α + 1 = -a by simp [a]]
        field_simp [ha.ne']
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hlogp : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ (j + 1))
            (((j + 1 : ℕ) : ℝ) * (Real.log t) ^ j * t⁻¹) t :=
          (Real.hasDerivAt_log htpos.ne').pow (j + 1)
        have hmul := ((hrp.mul hlogp).div_const a).neg
        convert hmul using 1
        have hpow_t : t ^ (α + 1) * t⁻¹ = t ^ α := by
          rw [Real.rpow_add htpos, Real.rpow_one, mul_assoc, mul_inv_cancel₀ htpos.ne', mul_one]
        have hαa : α + 1 = -a := by simp [a]
        symm
        calc -(((α + 1) * t ^ α * Real.log t ^ (j + 1) +
                t ^ (α + 1) * (((j + 1 : ℕ) : ℝ) * Real.log t ^ j * t⁻¹)) / a)
            = -((-a * t ^ α * Real.log t ^ (j + 1) +
                ((j + 1 : ℕ) : ℝ) * (t ^ (α + 1) * t⁻¹) * Real.log t ^ j) / a) := by
              rw [hαa]; ring
          _ = -((-a * t ^ α * Real.log t ^ (j + 1) +
                ((j + 1 : ℕ) : ℝ) * t ^ α * Real.log t ^ j) / a) := by rw [hpow_t]
          _ = t ^ α * Real.log t ^ (j + 1) -
                ((j + 1 : ℕ) : ℝ) / a * (t ^ α * Real.log t ^ j) := by
              field_simp [ha.ne']; ring
    have hlim_rhs : Tendsto (fun y : ℝ ↦ -(y ^ (α + 1) * (Real.log y) ^ j / a) -
        -(x ^ (α + 1) * (Real.log x) ^ j / a)) atTop
        (𝓝 (x ^ (α + 1) * (Real.log x) ^ j / a)) := by
      have h0 : Tendsto (fun y : ℝ ↦ -(y ^ (α + 1) * (Real.log y) ^ j / a)) atTop (𝓝 0) := by
        have ht0 := ((tendsto_rpow_neg_mul_log_pow_zero ha j).div_const a).neg
        simpa [a, neg_neg] using ht0
      simpa using h0.sub_const (-(x ^ (α + 1) * (Real.log x) ^ j / a))
    have hlim_lhs : Tendsto
        (fun y : ℝ ↦ ∫ t in x..y, (t ^ α * (Real.log t) ^ j -
          if j = 0 then 0 else ((j : ℝ) / a) * (t ^ α * (Real.log t) ^ (j - 1)))) atTop
        (𝓝 (∫ t in Set.Ioi x, (t ^ α * (Real.log t) ^ j -
          if j = 0 then 0 else ((j : ℝ) / a) * (t ^ α * (Real.log t) ^ (j - 1))))) := by
      refine intervalIntegral_tendsto_integral_Ioi x ?_ tendsto_id
      have hi1 := integrableOn_rpow_mul_log_pow_Ioi hα hx j
      cases j with
      | zero => simpa using hi1
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact hi1.sub ((integrableOn_rpow_mul_log_pow_Ioi hα hx j).const_mul _)
    have heq_ev : (fun y : ℝ ↦ ∫ t in x..y, (t ^ α * (Real.log t) ^ j -
        if j = 0 then 0 else ((j : ℝ) / a) * (t ^ α * (Real.log t) ^ (j - 1)))) =ᶠ[atTop]
        fun y : ℝ ↦ -(y ^ (α + 1) * (Real.log y) ^ j / a) -
          -(x ^ (α + 1) * (Real.log x) ^ j / a) := by
      filter_upwards [eventually_ge_atTop x] with y hxy
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun z : ℝ ↦ -(z ^ (α + 1) * (Real.log z) ^ j / a)) ?_ ?_
      · intro t ht
        rw [Set.uIcc_of_le hxy] at ht
        exact hF_deriv t (hx.trans ht.1)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hxy]
        have hcont_p : ∀ r : ℕ, ContinuousOn (fun t : ℝ ↦ t ^ α * (Real.log t) ^ r) (Set.Icc x y) :=
          fun r ↦ by
            have hpos : ∀ t ∈ Set.Icc x y, t ≠ 0 :=
              fun t ht ↦ (zero_lt_one.trans_le (hx.trans ht.1)).ne'
            have h1 : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc x y) :=
              ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hpos t ht)
            have h2 : ContinuousOn Real.log (Set.Icc x y) := Real.continuousOn_log.mono hpos
            exact h1.mul (h2.pow r)
        cases j with
        | zero => simpa using hcont_p 0
        | succ j =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          exact (hcont_p (j + 1)).sub (continuousOn_const.mul (hcont_p j))
    have hval := tendsto_nhds_unique (hlim_lhs.congr' heq_ev) hlim_rhs
    cases j with
    | zero => simpa using hval
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hval ⊢
      have hi1 := integrableOn_rpow_mul_log_pow_Ioi hα hx (j + 1)
      have hi2 := (integrableOn_rpow_mul_log_pow_Ioi hα hx j).const_mul ((j + 1 : ℕ) / a : ℝ)
      rw [integral_sub hi1 hi2, integral_const_mul] at hval
      linarith
  induction m with
  | zero =>
    refine ⟨1 / a, div_pos one_pos ha, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hx
    rw [hstep 0 x hx1]
    simp only [pow_zero, mul_one, ↓reduceIte, add_zero, div_eq_inv_mul]
    exact le_rfl
  | succ m ih =>
    obtain ⟨Cm, hCm_pos, hCm⟩ := ih
    refine ⟨1 / a + ((m + 1 : ℕ) : ℝ) / a * Cm, by positivity, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hx
    have hlog1 : 1 ≤ Real.log x := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx
    have hlog_mono : (Real.log x) ^ m ≤ (Real.log x) ^ (m + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hlog1) m) hlog1
    rw [hstep (m + 1) x hx1]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hbound := hCm x hx
    have hcoeff_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) / a := by positivity
    have h1 := mul_le_mul_of_nonneg_left hbound hcoeff_nn
    have h2 : ((m + 1 : ℕ) : ℝ) / a * (Cm * (x ^ (α + 1) * (Real.log x) ^ m)) ≤
        ((m + 1 : ℕ) : ℝ) / a * (Cm * (x ^ (α + 1) * (Real.log x) ^ (m + 1))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCm_pos.le) hcoeff_nn
      exact mul_le_mul_of_nonneg_left hlog_mono (Real.rpow_nonneg (zero_lt_one.trans_le hx1).le _)
    calc x ^ (α + 1) * (Real.log x) ^ (m + 1) / a +
          ((m + 1 : ℕ) : ℝ) / a * ∫ t in Set.Ioi x, t ^ α * (Real.log t) ^ m
        ≤ x ^ (α + 1) * (Real.log x) ^ (m + 1) / a +
          ((m + 1 : ℕ) : ℝ) / a * (Cm * (x ^ (α + 1) * (Real.log x) ^ (m + 1))) := by
          linarith
      _ = (1 / a + ((m + 1 : ℕ) : ℝ) / a * Cm) * (x ^ (α + 1) * (Real.log x) ^ (m + 1)) := by
          ring

/-- Asymptotic error bound for $S_{k,m}(x)$ under any power-saving bound $f_k(t) = O(t^\theta)$
with $\theta < 1$: the difference from the main term plus Stieltjes limit is
$O(x^{\theta - 1} (\log x)^m)$. -/
theorem isBigO_kFreePartialLogSum_sub_of_isBigO {k : ℕ} (hk : 2 ≤ k) (m : ℕ) {θ : ℝ}
    (hθ : θ < 1) (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ) :
    (fun x : ℝ ↦
      kFreePartialLogSum k m x -
        (Real.log x) ^ (m + 1) / ((riemannZeta (k : ℂ)).re * (m + 1 : ℝ)) -
        (constB k m + ∫ t in Set.Ioi (1 : ℝ),
          ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 *
            Nat.powerFreeError k t)) =O[atTop]
      fun x : ℝ ↦ x ^ (θ - 1) * (Real.log x) ^ m := by
  rw [Asymptotics.isBigO_iff] at hO ⊢
  obtain ⟨C0, hC0⟩ := hO
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hC0
  have hC0_nn : 0 ≤ max C0 0 := le_max_right C0 0
  let C0' : ℝ := max C0 0
  obtain ⟨Cm, hCm_pos, hCm⟩ :=
    integral_Ioi_rpow_mul_log_pow_le (α := θ - 2) (by linarith) m
  let M : ℝ := C0' + (1 + (m : ℝ)) * C0' * Cm
  refine ⟨M, Filter.eventually_atTop.mpr ⟨max (max T (Real.exp 1)) 1, fun x hx ↦ ?_⟩⟩
  have hxT : T ≤ x := (le_max_left T (Real.exp 1)).trans ((le_max_left _ 1).trans hx)
  have hxe : Real.exp 1 ≤ x := (le_max_right T (Real.exp 1)).trans ((le_max_left _ 1).trans hx)
  have hx1 : 1 ≤ x := (le_max_right _ 1).trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  let K : ℝ → ℝ := fun t ↦
    ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 * Nat.powerFreeError k t
  have hint_all : IntegrableOn K (Set.Ioi (1 : ℝ)) :=
    integrableOn_stieltjesKernel_mul_powerFreeError hk m
  have hsplit : ∫ t in Set.Ioi (1 : ℝ), K t =
      (∫ t in Set.Ioc (1 : ℝ) x, K t) + ∫ t in Set.Ioi x, K t := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self)
      (hint_all.mono_set (Set.Ioi_subset_Ioi hx1)), Set.Ioc_union_Ioi_eq_Ioi hx1]
  have hdiff :
      kFreePartialLogSum k m x -
        (Real.log x) ^ (m + 1) / ((riemannZeta (k : ℂ)).re * (m + 1 : ℝ)) -
        (constB k m + ∫ t in Set.Ioi (1 : ℝ), K t) =
      (Real.log x) ^ m / x * Nat.powerFreeError k x - ∫ t in Set.Ioi x, K t := by
    rw [kFreePartialLogSum_eq hk m hx1, hsplit]
    ring
  rw [hdiff]
  have hf_bound : ∀ t : ℝ, T ≤ t → 0 < t → |Nat.powerFreeError k t| ≤ C0' * t ^ θ := by
    intro t ht htpos
    have h1 := hT t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos htpos θ)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C0 0) (Real.rpow_nonneg htpos.le θ))
  have hterm1 : |(Real.log x) ^ m / x * Nat.powerFreeError k x| ≤
      C0' * (x ^ (θ - 1) * (Real.log x) ^ m) := by
    rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg hlogx_nn m), abs_of_pos hxpos]
    have hpow : x ^ θ / x = x ^ (θ - 1) := by
      rw [Real.rpow_sub hxpos, Real.rpow_one]
    calc (Real.log x) ^ m / x * |Nat.powerFreeError k x|
        ≤ (Real.log x) ^ m / x * (C0' * x ^ θ) :=
          mul_le_mul_of_nonneg_left (hf_bound x hxT hxpos)
            (div_nonneg (pow_nonneg hlogx_nn m) hxpos.le)
      _ = C0' * ((x ^ θ / x) * (Real.log x) ^ m) := by ring
      _ = C0' * (x ^ (θ - 1) * (Real.log x) ^ m) := by rw [hpow]
  have hterm2 : |∫ t in Set.Ioi x, K t| ≤
      ((1 + (m : ℝ)) * C0' * Cm) * (x ^ (θ - 1) * (Real.log x) ^ m) := by
    have hpt : ∀ t ∈ Set.Ioi x,
        |K t| ≤ ((1 + (m : ℝ)) * C0') * (t ^ (θ - 2) * (Real.log t) ^ m) := by
      intro t ht
      have hxt : x < t := Set.mem_Ioi.mp ht
      have htT : T ≤ t := hxT.trans hxt.le
      have hte : Real.exp 1 ≤ t := hxe.trans hxt.le
      have ht1 : 1 ≤ t := hx1.trans hxt.le
      have htpos : 0 < t := zero_lt_one.trans_le ht1
      have hlogt1 : 1 ≤ Real.log t := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) hte
      have hlog_pow : (Real.log t) ^ (m - 1) ≤ (Real.log t) ^ m :=
        pow_le_pow_right₀ hlogt1 (Nat.sub_le m 1)
      have hnum : |(Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)| ≤
          (1 + (m : ℝ)) * (Real.log t) ^ m := by
        calc |(Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)|
            ≤ |(Real.log t) ^ m| + |(m : ℝ) * (Real.log t) ^ (m - 1)| := abs_sub _ _
          _ = (Real.log t) ^ m + (m : ℝ) * (Real.log t) ^ (m - 1) := by
              rw [abs_of_nonneg (pow_nonneg (zero_le_one.trans hlogt1) m),
                abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
                abs_of_nonneg (pow_nonneg (zero_le_one.trans hlogt1) (m - 1))]
          _ ≤ (Real.log t) ^ m + (m : ℝ) * (Real.log t) ^ m := by
              linarith [mul_le_mul_of_nonneg_left hlog_pow (Nat.cast_nonneg m)]
          _ = (1 + (m : ℝ)) * (Real.log t) ^ m := by ring
      have hpow : t ^ θ / t ^ 2 = t ^ (θ - 2) := by
        rw [← Real.rpow_two t, ← Real.rpow_sub htpos]
      dsimp only [K]
      rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos htpos)]
      calc |(Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)| / t ^ 2 *
              |Nat.powerFreeError k t|
          ≤ ((1 + (m : ℝ)) * (Real.log t) ^ m) / t ^ 2 * (C0' * t ^ θ) := by
            refine mul_le_mul (div_le_div_of_nonneg_right hnum (sq_nonneg t))
              (hf_bound t htT htpos) (abs_nonneg _) (by positivity)
        _ = ((1 + (m : ℝ)) * C0') * ((t ^ θ / t ^ 2) * (Real.log t) ^ m) := by ring
        _ = ((1 + (m : ℝ)) * C0') * (t ^ (θ - 2) * (Real.log t) ^ m) := by rw [hpow]
    have hnorm_le : |∫ t in Set.Ioi x, K t| ≤ ∫ t in Set.Ioi x, |K t| := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (f := K) (μ := volume.restrict (Set.Ioi x))
    have hdom_int : IntegrableOn (fun t : ℝ ↦ ((1 + (m : ℝ)) * C0') *
        (t ^ (θ - 2) * (Real.log t) ^ m)) (Set.Ioi x) :=
      (integrableOn_rpow_mul_log_pow_Ioi (by linarith) hx1 m).const_mul _
    have hmono : ∫ t in Set.Ioi x, |K t| ≤
        ∫ t in Set.Ioi x, ((1 + (m : ℝ)) * C0') * (t ^ (θ - 2) * (Real.log t) ^ m) := by
      refine setIntegral_mono_on (hint_all.mono_set (Set.Ioi_subset_Ioi hx1)).norm hdom_int
        measurableSet_Ioi hpt
    rw [integral_const_mul] at hmono
    have htail := hCm x hxe
    rw [show θ - 2 + 1 = θ - 1 by ring] at htail
    calc |∫ t in Set.Ioi x, K t|
        ≤ ((1 + (m : ℝ)) * C0') * ∫ t in Set.Ioi x, t ^ (θ - 2) * (Real.log t) ^ m :=
          hnorm_le.trans hmono
      _ ≤ ((1 + (m : ℝ)) * C0') * (Cm * (x ^ (θ - 1) * (Real.log x) ^ m)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = ((1 + (m : ℝ)) * C0' * Cm) * (x ^ (θ - 1) * (Real.log x) ^ m) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hxpos.le _) (pow_nonneg hlogx_nn m))]
  calc |(Real.log x) ^ m / x * Nat.powerFreeError k x - ∫ t in Set.Ioi x, K t|
      ≤ |(Real.log x) ^ m / x * Nat.powerFreeError k x| + |∫ t in Set.Ioi x, K t| := abs_sub _ _
    _ ≤ C0' * (x ^ (θ - 1) * (Real.log x) ^ m) +
          ((1 + (m : ℝ)) * C0' * Cm) * (x ^ (θ - 1) * (Real.log x) ^ m) :=
        add_le_add hterm1 hterm2
    _ = M * (x ^ (θ - 1) * (Real.log x) ^ m) := by simp only [M]; ring

/-- Unconditional error bound for $S_{k,m}(x)$: $O(x^{1/k - 1} (\log x)^m)$ for $k \ge 2$. -/
theorem isBigO_kFreePartialLogSum_sub_unconditional {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (fun x : ℝ ↦
      kFreePartialLogSum k m x -
        (Real.log x) ^ (m + 1) / ((riemannZeta (k : ℂ)).re * (m + 1 : ℝ)) -
        (constB k m + ∫ t in Set.Ioi (1 : ℝ),
          ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 *
            Nat.powerFreeError k t)) =O[atTop]
      fun x : ℝ ↦ x ^ ((1 : ℝ) / k - 1) * (Real.log x) ^ m := by
  have hk1 : (1 : ℝ) / (k : ℝ) < 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    linarith
  exact isBigO_kFreePartialLogSum_sub_of_isBigO hk m hk1 (Nat.isBigO_powerFreeError hk)

/-- Conditional error bound for $S_{k,m}(x)$ under `Nat.PowerFreeErrorConjecture k`:
$O(x^{1/(2k) + \varepsilon - 1} (\log x)^m)$ for every $\varepsilon > 0$. -/
theorem isBigO_kFreePartialLogSum_sub_of_powerFreeErrorConjecture {k : ℕ} (hk : 2 ≤ k) (m : ℕ)
    (hC : Nat.PowerFreeErrorConjecture k) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦
      kFreePartialLogSum k m x -
        (Real.log x) ^ (m + 1) / ((riemannZeta (k : ℂ)).re * (m + 1 : ℝ)) -
        (constB k m + ∫ t in Set.Ioi (1 : ℝ),
          ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 *
            Nat.powerFreeError k t)) =O[atTop]
      fun x : ℝ ↦ x ^ ((1 : ℝ) / (2 * k) + ε - 1) * (Real.log x) ^ m := by
  by_cases hlt : (1 : ℝ) / (2 * k) + ε < 1
  · exact isBigO_kFreePartialLogSum_sub_of_isBigO hk m hlt
      (Nat.powerFreeErrorConjecture_iff.mp hC ε hε)
  · have hunc := isBigO_kFreePartialLogSum_sub_unconditional hk m
    refine hunc.trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    have hlog_nn : 0 ≤ (Real.log x) ^ m := pow_nonneg (Real.log_nonneg hx) m
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hle : (1 : ℝ) / (k : ℝ) - 1 ≤ (1 : ℝ) / (2 * k) + ε - 1 := by
      have : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hxpos.le _) hlog_nn),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hxpos.le _) hlog_nn)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx hle) hlog_nn

/-- Existence and integral formula for the Stieltjes limit of $S_{k,m}(x)$ (Eqs. (35)–(36)). -/
theorem tendsto_kFreePartialLogSum_sub {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    Tendsto
      (fun x : ℝ ↦
        kFreePartialLogSum k m x -
          (Real.log x) ^ (m + 1) / ((riemannZeta (k : ℂ)).re * (m + 1 : ℝ)))
      atTop
      (𝓝 (constB k m + ∫ t in Set.Ioi (1 : ℝ),
        ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 *
          Nat.powerFreeError k t)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hO := isBigO_kFreePartialLogSum_sub_unconditional hk m
  have ha : 0 < 1 - (1 : ℝ) / (k : ℝ) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    linarith
  have hlim : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / k - 1) * (Real.log x) ^ m) atTop (𝓝 0) := by
    simpa [neg_sub] using tendsto_rpow_neg_mul_log_pow_zero ha m
  exact hO.trans_tendsto hlim

/-! ### Power series expansion of the Mellin integral at $s = 1$ (Eqs. (38)–(46)) -/

/-- Term-by-term Taylor expansion of $\int_1^\infty t^{-s-1} f_k(t)\,dt$ around $s = 1$
(Eqs. (38)–(40)) for $\|s - 1\| < 1 - 1/k$. -/
theorem hasSum_integral_cpow_powerFreeError {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs : ‖s - 1‖ < 1 - (1 : ℝ) / k) :
    HasSum (fun j : ℕ ↦ (stieltjesCoeffC k j : ℂ) * (s - 1) ^ j / (j.factorial : ℂ))
      (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ)) := by
  let F : ℕ → ℝ → ℂ := fun j t ↦
    ((-(s - 1)) ^ j / (j.factorial : ℂ)) *
      (((Real.log t) ^ j / t ^ 2 * Nat.powerFreeError k t : ℝ) : ℂ)
  let C : ℝ := 1 + (k : ℝ) / ((k : ℝ) - 1)
  let bound : ℝ → ℝ := fun t ↦ C * t ^ (‖s - 1‖ + (1 : ℝ) / k - 2)
  have hF_int : ∀ j : ℕ, IntegrableOn (F j) (Set.Ioi (1 : ℝ)) := fun j ↦
    ((integrableOn_log_pow_div_sq_mul_powerFreeError hk j).ofReal).const_mul _
  have hF_eval : ∀ j : ℕ, ∫ t in Set.Ioi (1 : ℝ), F j t =
      (stieltjesCoeffC k j : ℂ) * (s - 1) ^ j / (j.factorial : ℂ) := by
    intro j
    dsimp only [F]
    have hof : ∫ t in Set.Ioi (1 : ℝ),
        (((Real.log t) ^ j / t ^ 2 * Nat.powerFreeError k t : ℝ) : ℂ) =
        ((∫ t in Set.Ioi (1 : ℝ), (Real.log t) ^ j / t ^ 2 * Nat.powerFreeError k t : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.integral_comp_comm (integrableOn_log_pow_div_sq_mul_powerFreeError hk j)
    rw [integral_const_mul, hof, stieltjesCoeffC_def]
    push_cast
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  have hbound_int : IntegrableOn bound (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
  have hnorm_sum_le : ∀ (S : Finset ℕ) (t : ℝ), 1 < t →
      ∑ j ∈ S, ‖F j t‖ ≤ bound t := by
    intro S t ht
    have htpos : 0 < t := zero_lt_one.trans ht
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
    let N : ℕ := (S.sup id) + 1
    have hS_sub : S ⊆ Finset.range N := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    have hterm_norm : ∀ j : ℕ, ‖F j t‖ =
        ((‖s - 1‖ * Real.log t) ^ j / (j.factorial : ℝ)) *
          (|Nat.powerFreeError k t| / t ^ 2) := by
      intro j
      dsimp only [F]
      rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_nonneg (pow_nonneg hlog_nn j), abs_of_pos (sq_pos_of_pos htpos), mul_pow]
      ring
    calc ∑ j ∈ S, ‖F j t‖
        ≤ ∑ j ∈ Finset.range N, ‖F j t‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ norm_nonneg _
      _ = (∑ j ∈ Finset.range N, (‖s - 1‖ * Real.log t) ^ j / (j.factorial : ℝ)) *
            (|Nat.powerFreeError k t| / t ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ hterm_norm j
      _ ≤ Real.exp (‖s - 1‖ * Real.log t) * (|Nat.powerFreeError k t| / t ^ 2) :=
          mul_le_mul_of_nonneg_right
            (Real.sum_le_exp_of_nonneg (mul_nonneg (norm_nonneg _) hlog_nn) N) (by positivity)
      _ = t ^ ‖s - 1‖ * (|Nat.powerFreeError k t| / t ^ 2) := by
          rw [mul_comm ‖s - 1‖, ← Real.rpow_def_of_pos htpos]
      _ ≤ t ^ ‖s - 1‖ * ((C * t ^ ((1 : ℝ) / k)) / t ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (Nat.abs_powerFreeError_le hk ht.le) (sq_nonneg t))
            (Real.rpow_nonneg htpos.le _)
      _ = C * (t ^ ‖s - 1‖ * t ^ ((1 : ℝ) / k) / t ^ 2) := by ring
      _ = bound t := by
          dsimp only [bound]
          rw [← Real.rpow_add htpos, ← Real.rpow_two t, ← Real.rpow_sub htpos]
  have hs_norm : Summable (fun j : ℕ ↦ ‖∫ t in Set.Ioi (1 : ℝ), F j t‖) := by
    refine summable_of_sum_le (fun j ↦ norm_nonneg _) (c := ∫ t in Set.Ioi (1 : ℝ), bound t)
      fun S ↦ ?_
    calc ∑ j ∈ S, ‖∫ t in Set.Ioi (1 : ℝ), F j t‖
        ≤ ∑ j ∈ S, ∫ t in Set.Ioi (1 : ℝ), ‖F j t‖ :=
          Finset.sum_le_sum fun j _ ↦ norm_integral_le_integral_norm _
      _ = ∫ t in Set.Ioi (1 : ℝ), ∑ j ∈ S, ‖F j t‖ :=
          (integral_finsetSum S fun j _ ↦ (hF_int j).norm).symm
      _ ≤ ∫ t in Set.Ioi (1 : ℝ), bound t :=
          setIntegral_mono_on (integrable_finsetSum S fun j _ ↦ (hF_int j).norm) hbound_int
            measurableSet_Ioi fun t ht ↦ hnorm_sum_le S t (Set.mem_Ioi.mp ht)
  have hpt_lim : ∀ t ∈ Set.Ioi (1 : ℝ),
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, F j t) atTop
        (𝓝 ((t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ))) := by
    intro t ht
    have htpos : 0 < t := zero_lt_one.trans (Set.mem_Ioi.mp ht)
    have htne : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
    have hexp : HasSum (fun j : ℕ ↦ (-(s - 1) * (Real.log t : ℂ)) ^ j / (j.factorial : ℂ))
        (Complex.exp (-(s - 1) * (Real.log t : ℂ))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (-(s - 1) * (Real.log t : ℂ))
    have hmul := hexp.mul_right ((Nat.powerFreeError k t : ℂ) / (t : ℂ) ^ 2)
    have hval : Complex.exp (-(s - 1) * (Real.log t : ℂ)) *
        ((Nat.powerFreeError k t : ℂ) / (t : ℂ) ^ 2) =
        (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ) := by
      have hcpow : (t : ℂ) ^ (-s - 1) =
          Complex.exp (-(s - 1) * (Real.log t : ℂ)) / (t : ℂ) ^ 2 := by
        rw [Complex.cpow_def_of_ne_zero htne, ← Complex.ofReal_log htpos.le,
          show (Real.log t : ℂ) * (-s - 1) = -(s - 1) * (Real.log t : ℂ) + (-2 * (Real.log t : ℂ))
            by ring, Complex.exp_add]
        have h2 : Complex.exp (-2 * (Real.log t : ℂ)) = ((t : ℂ) ^ 2)⁻¹ := by
          rw [show (-2 : ℂ) * (Real.log t : ℂ) = -((2 : ℕ) * (Real.log t : ℂ)) by push_cast; ring,
            Complex.exp_neg, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log htpos]
        rw [h2, div_eq_mul_inv]
      rw [hcpow]
      ring
    rw [hval] at hmul
    refine hmul.tendsto_sum_nat.congr fun N ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [F]
    push_cast
    rw [mul_pow]
    ring
  have hdom_lim : Tendsto
      (fun N : ℕ ↦ ∫ t in Set.Ioi (1 : ℝ), ∑ j ∈ Finset.range N, F j t) atTop
      (𝓝 (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro N
      exact (integrable_finsetSum (Finset.range N) fun j _ ↦ hF_int j).aestronglyMeasurable
    · intro N
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (norm_sum_le _ _).trans (hnorm_sum_le (Finset.range N) t (Set.mem_Ioi.mp ht))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hpt_lim t ht
  have hdom_lim' : Tendsto
      (fun N : ℕ ↦
        ∑ j ∈ Finset.range N, (stieltjesCoeffC k j : ℂ) * (s - 1) ^ j / (j.factorial : ℂ))
      atTop (𝓝 (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ))) := by
    refine hdom_lim.congr fun N ↦ ?_
    rw [integral_finsetSum (Finset.range N) fun j _ ↦ hF_int j]
    exact Finset.sum_congr rfl fun j _ ↦ hF_eval j
  have hsumm : Summable (fun j : ℕ ↦ (stieltjesCoeffC k j : ℂ) * (s - 1) ^ j / (j.factorial : ℂ)) :=
    (hs_norm.congr fun j ↦ by rw [hF_eval j]).of_norm
  have hEq := tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hdom_lim'
  rw [← hEq]
  exact hsumm.hasSum

/-- Term-by-term Taylor expansion of $s \int_1^\infty t^{-s-1} f_k(t)\,dt$ around $s = 1$
(Eqs. (41)–(43)) for $\|s - 1\| < 1 - 1/k$. -/
theorem hasSum_mul_integral_cpow_powerFreeError {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs : ‖s - 1‖ < 1 - (1 : ℝ) / k) :
    HasSum (fun m : ℕ ↦ (stieltjesCoeffY k m : ℂ) * (s - 1) ^ m / (m.factorial : ℂ))
      (s * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ)) := by
  let I : ℂ := ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ)
  have h1 : HasSum (fun j : ℕ ↦ (stieltjesCoeffC k j : ℂ) * (s - 1) ^ j / (j.factorial : ℂ)) I :=
    hasSum_integral_cpow_powerFreeError hk hs
  have h2 : HasSum
      (fun j : ℕ ↦ (s - 1) * ((stieltjesCoeffC k j : ℂ) * (s - 1) ^ j / (j.factorial : ℂ)))
      ((s - 1) * I) := h1.mul_left (s - 1)
  let g : ℕ → ℂ := fun m ↦ match m with
    | 0 => 0
    | m + 1 => (s - 1) * ((stieltjesCoeffC k m : ℂ) * (s - 1) ^ m / (m.factorial : ℂ))
  have hg : HasSum g ((s - 1) * I) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [g] using h2
  have hadd := hg.add h1
  have hsum_val : (s - 1) * I + I = s * I := by ring
  rw [hsum_val] at hadd
  refine hadd.congr_fun fun m ↦ ?_
  cases m with
  | zero => simp [g]
  | succ m =>
    dsimp only [g]
    rw [stieltjesCoeffY_succ]
    have hfac : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ m
    rw [hfac, pow_succ']
    push_cast
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp [hm1]

/-- Integral formula for the combined Taylor coefficients $y_m$ (Eqs. (44)–(45)). -/
theorem stieltjesCoeffY_eq_integral {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    stieltjesCoeffY k m =
      (-1 : ℝ) ^ m * ∫ t in Set.Ioi (1 : ℝ),
        ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 *
          Nat.powerFreeError k t := by
  cases m with
  | zero =>
    simp [stieltjesCoeffY_zero, stieltjesCoeffC_def]
  | succ m =>
    rw [stieltjesCoeffY_succ, stieltjesCoeffC_def, stieltjesCoeffC_def]
    have h1 := integrableOn_log_pow_div_sq_mul_powerFreeError hk (m + 1)
    have h2 := (integrableOn_log_pow_div_sq_mul_powerFreeError hk m).const_mul ((m + 1 : ℕ) : ℝ)
    have hsub : ∫ t in Set.Ioi (1 : ℝ),
        ((Real.log t) ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * (Real.log t) ^ m) / t ^ 2 *
          Nat.powerFreeError k t =
        (∫ t in Set.Ioi (1 : ℝ), (Real.log t) ^ (m + 1) / t ^ 2 * Nat.powerFreeError k t) -
          ((m + 1 : ℕ) : ℝ) *
            ∫ t in Set.Ioi (1 : ℝ), (Real.log t) ^ m / t ^ 2 * Nat.powerFreeError k t := by
      rw [← integral_const_mul, ← integral_sub h1 h2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
    simp only [Nat.add_sub_cancel]
    rw [hsub, pow_succ]
    ring

private lemma kFreeRegularPart_eq_inv_zeta_add_integral {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs : ‖s - 1‖ < 1 - (1 : ℝ) / k) :
    kFreeRegularPart k s =
      1 / riemannZeta (k : ℂ) +
        s * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hθ : (1 : ℝ) / (k : ℝ) < 1 := by
    have : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    linarith
  have hO := Nat.isBigO_powerFreeError hk
  have hoff : ∀ z : ℂ, ‖z - 1‖ < 1 - (1 : ℝ) / k → z ≠ 1 →
      kFreeRegularPart k z =
        1 / riemannZeta (k : ℂ) +
          z * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-z - 1) * (Nat.powerFreeError k t : ℂ) := by
    intro z hz hz1
    have hre : (1 : ℝ) / k < z.re := by
      have h1 : 1 - z.re ≤ ‖z - 1‖ := by
        have hre_sub : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm (z - 1)
        rw [Complex.sub_re, Complex.one_re] at hre_sub
        linarith [neg_abs_le (z.re - 1)]
      linarith
    have hzk : z ≠ 1 / (k : ℂ) := by
      intro h
      have h1 := congrArg Complex.re h
      have h1k : ((1 : ℂ) / (k : ℂ)).re = 1 / (k : ℝ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          Complex.ofReal_re]
      rw [h1k] at h1
      linarith
    have hζkz : riemannZeta ((k : ℂ) * z) ≠ 0 := by
      refine riemannZeta_ne_zero_of_one_lt_re ?_
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      have hkpos : (0 : ℝ) < k := by positivity
      have := mul_lt_mul_of_pos_left hre hkpos
      rwa [mul_one_div_cancel hkpos.ne'] at this
    have hext := kFreeZetaRatioExt_eq_pole_add_integral_of_isBigO hk hθ hO hre hz1 (Or.inr hζkz)
    rw [kFreeZetaRatioExt_of_ne_inv hzk] at hext
    rw [kFreeRegularPart_of_ne_one hz1, hext]
    ring
  by_cases hs1 : s = 1
  · subst hs1
    have hlimL : Tendsto (kFreeRegularPart k) (𝓝[≠] (1 : ℂ)) (𝓝 (kFreeRegularPart k 1)) :=
      (analyticAt_kFreeRegularPart hk).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hdiff : HasDerivAt
        (fun z : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-z - 1) * (Nat.powerFreeError k t : ℂ))
        (-(∫ t in Set.Ioi (1 : ℝ),
          (Real.log t : ℂ) * (t : ℂ) ^ (-(1 : ℂ) - 1) * (Nat.powerFreeError k t : ℂ))) 1 :=
      hasDerivAt_integral_Ioi_powerFreeError_of_isBigO zero_lt_one hO (by simpa using hθ)
    have hcontR : ContinuousAt (fun z : ℂ ↦ 1 / riemannZeta (k : ℂ) +
        z * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-z - 1) * (Nat.powerFreeError k t : ℂ)) 1 :=
      continuousAt_const.add (continuousAt_id.mul hdiff.continuousAt)
    have hlimR : Tendsto (fun z : ℂ ↦ 1 / riemannZeta (k : ℂ) +
        z * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-z - 1) * (Nat.powerFreeError k t : ℂ))
        (𝓝[≠] (1 : ℂ))
        (𝓝 (1 / riemannZeta (k : ℂ) +
          1 * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-(1 : ℂ) - 1) * (Nat.powerFreeError k t : ℂ))) :=
      hcontR.tendsto.mono_left nhdsWithin_le_nhds
    have hmem : Metric.ball (1 : ℂ) (1 - (1 : ℝ) / k) ∈ 𝓝[≠] (1 : ℂ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 (by linarith))
    have hev : kFreeRegularPart k =ᶠ[𝓝[≠] (1 : ℂ)] fun z : ℂ ↦ 1 / riemannZeta (k : ℂ) +
        z * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-z - 1) * (Nat.powerFreeError k t : ℂ) := by
      filter_upwards [hmem, self_mem_nhdsWithin] with z hz hz1
      exact hoff z (by simpa [Metric.mem_ball, dist_eq_norm] using hz) hz1
    exact tendsto_nhds_unique hlimL (hlimR.congr' hev.symm)
  · exact hoff s hs hs1

/-- Convergent Taylor expansion of `kFreeRegularPart k` around $s = 1$ with coefficients
$B_m + y_m$ on the disk $\|s - 1\| < 1 - 1/k$. -/
theorem hasSum_kFreeRegularPart_at_one {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs : ‖s - 1‖ < 1 - (1 : ℝ) / k) :
    HasSum
      (fun m : ℕ ↦ ((constB k m + stieltjesCoeffY k m : ℝ) : ℂ) * (s - 1) ^ m / (m.factorial : ℂ))
      (kFreeRegularPart k s) := by
  have hB : HasSum (fun m : ℕ ↦ (constB k m : ℂ) * (s - 1) ^ m / (m.factorial : ℂ))
      (1 / riemannZeta (k : ℂ)) := by
    have h0 : (constB k 0 : ℂ) * (s - 1) ^ 0 / ((0 : ℕ).factorial : ℂ) =
        1 / riemannZeta (k : ℂ) := by
      rw [constB_zero, Complex.ofReal_div, Complex.ofReal_one,
        ← Nat.riemannZeta_natCast_eq_ofReal_re hk]
      simp
    rw [← h0]
    refine hasSum_single 0 fun m hm ↦ ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp [constB_succ]
  have hY := hasSum_mul_integral_cpow_powerFreeError hk hs
  rw [kFreeRegularPart_eq_inv_zeta_add_integral hk hs]
  refine (hB.add hY).congr_fun fun m ↦ ?_
  push_cast
  ring

/-- Identification of the Laurent coefficients $\gamma_m^{M,k} = B_m + y_m$ (Eqs. (43)–(46)). -/
theorem gammaMK_eq_constB_add_stieltjesCoeffY {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    gammaMK k m = ((constB k m + stieltjesCoeffY k m : ℝ) : ℂ) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hrpos : 0 < (1 - (1 : ℝ) / k) / 2 := by
    have : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    linarith
  let r : ℝ := (1 - (1 : ℝ) / k) / 2
  let coeff : ℕ → ℂ := fun n ↦
    ((constB k n + stieltjesCoeffY k n : ℝ) : ℂ) / (n.factorial : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ coeff
  have hp_apply : ∀ (n : ℕ) (y : ℂ),
      p n (fun _ ↦ y) =
        ((constB k n + stieltjesCoeffY k n : ℝ) : ℂ) * y ^ n / (n.factorial : ℂ) := by
    intro n y
    simp only [p, coeff, FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hp_norm : ∀ n : ℕ, ‖p n‖ = ‖coeff n‖ := fun n ↦ by
    simp [p]
  have hr_lt : r < 1 - (1 : ℝ) / k := by simp only [r]; linarith
  have hrad : ENNReal.ofReal r ≤ p.radius := by
    have hs_r : HasSum (fun n : ℕ ↦ coeff n * (r : ℂ) ^ n) (kFreeRegularPart k (1 + (r : ℂ))) := by
      have h1 := hasSum_kFreeRegularPart_at_one hk (s := 1 + (r : ℂ)) (by
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
        exact hr_lt)
      refine h1.congr_fun fun n ↦ ?_
      simp only [coeff, add_sub_cancel_left]
      ring
    have htend : Tendsto (fun n : ℕ ↦ ‖p n‖ * r ^ n) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ‖coeff n * (r : ℂ) ^ n‖) atTop (𝓝 0) := by
        simpa [Nat.cofinite_eq_atTop] using hs_r.summable.tendsto_cofinite_zero.norm
      refine h0.congr fun n ↦ ?_
      rw [hp_norm, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
    rw [ENNReal.ofReal_eq_coe_nnreal hrpos.le]
    exact p.le_radius_of_tendsto (r := ⟨r, hrpos.le⟩) (l := 0) htend
  have hfps_ball : HasFPowerSeriesOnBall (kFreeRegularPart k) p 1 (ENNReal.ofReal r) :=
    { r_le := hrad
      r_pos := ENNReal.ofReal_pos.mpr hrpos
      hasSum := fun {y} hy ↦ by
        have hy_norm : ‖y‖ < 1 - (1 : ℝ) / k := by
          have hy' : ‖y‖ < r := by
            rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_lt_ofReal_iff hrpos] at hy
            exact hy
          exact hy'.trans hr_lt
        have h1 := hasSum_kFreeRegularPart_at_one hk (s := 1 + y) (by simpa using hy_norm)
        refine h1.congr_fun fun n ↦ ?_
        rw [hp_apply, add_sub_cancel_left] }
  have hfps1 := hfps_ball.hasFPowerSeriesAt
  have hfps2 := (analyticAt_kFreeRegularPart hk).hasFPowerSeriesAt
  have hpeq := hfps1.eq_formalMultilinearSeries hfps2
  have hval := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q m (fun _ ↦ (1 : ℂ))) hpeq
  simp only [hp_apply, one_pow, mul_one, FormalMultilinearSeries.ofScalars,
    smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
    List.prod_ofFn, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hval
  have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [gammaMK_def]
  exact (div_left_inj₀ hfac_ne).mp hval.symm

/-- Every Laurent coefficient $\gamma_m^{M,k}$ ($k \ge 2$) is real. -/
theorem gammaMK_im_eq_zero {k : ℕ} (hk : 2 ≤ k) (m : ℕ) : (gammaMK k m).im = 0 := by
  rw [gammaMK_eq_constB_add_stieltjesCoeffY hk m, Complex.ofReal_im]

/-- Real identity $\gamma_m^{M,k} = B_m + y_m$ for $k \ge 2$ and all $m \in \mathbb{N}$. -/
theorem gammaMKReal_eq_constB_add_stieltjesCoeffY {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    gammaMKReal k m = constB k m + stieltjesCoeffY k m := by
  rw [gammaMKReal_def, gammaMK_eq_constB_add_stieltjesCoeffY hk m, Complex.ofReal_re]

/-- Integral representation of $\gamma_0^{M,k}$ (Eq. (46)):
$\gamma_0^{M,k} = \frac{1}{\Re(\zeta(k))} + \int_1^\infty \frac{f_k(t)}{t^2}\,dt$. -/
theorem gammaMKReal_zero_eq_integral {k : ℕ} (hk : 2 ≤ k) :
    gammaMKReal k 0 =
      1 / (riemannZeta (k : ℂ)).re + ∫ t in Set.Ioi (1 : ℝ), Nat.powerFreeError k t / t ^ 2 := by
  rw [gammaMKReal_eq_constB_add_stieltjesCoeffY hk 0, constB_zero, stieltjesCoeffY_zero,
    stieltjesCoeffC_def]
  simp only [pow_zero, one_mul, one_div_mul_eq_div]

/-- For $m \ge 1$, $\gamma_m^{M,k} = y_m$. -/
theorem gammaMKReal_succ_eq_stieltjesCoeffY {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    gammaMKReal k (m + 1) = stieltjesCoeffY k (m + 1) := by
  rw [gammaMKReal_eq_constB_add_stieltjesCoeffY hk (m + 1), constB_succ, zero_add]

/-- Integral formula for $(-1)^m \gamma_m^{M,k}$ (Eq. (36)). -/
theorem gammaMKReal_eq_neg_one_pow_mul_integral {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (-1 : ℝ) ^ m * gammaMKReal k m =
      constB k m + ∫ t in Set.Ioi (1 : ℝ),
        ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 *
          Nat.powerFreeError k t := by
  rw [gammaMKReal_eq_constB_add_stieltjesCoeffY hk m, stieltjesCoeffY_eq_integral hk m, mul_add,
    ← mul_assoc, ← mul_pow]
  have hsq : ((-1 : ℝ) * (-1 : ℝ)) ^ m = 1 := by norm_num
  rw [hsq, one_mul]
  congr 1
  cases m with
  | zero => simp
  | succ m => simp [constB_succ]

/-- Derivative limit formula Eq. (21):
$\lim_{s \to 1} \frac{d^n}{ds^n}\bigl(\frac{\zeta(s)}{\zeta(ks)} - \frac{1}{\zeta(k)(s-1)}\bigr)
= \gamma_n^{M,k}$. -/
theorem tendsto_iteratedDeriv_kFreeZetaRatio_sub_pole {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Tendsto
      (iteratedDeriv n (fun s : ℂ ↦ kFreeZetaRatio k s - 1 / (riemannZeta (k : ℂ) * (s - 1))))
      (𝓝[≠] (1 : ℂ)) (𝓝 (gammaMK k n)) := by
  have hana : ∀ m : ℕ, AnalyticAt ℂ (iteratedDeriv m (kFreeRegularPart k)) 1 := by
    intro m
    induction m with
    | zero => simpa using analyticAt_kFreeRegularPart hk
    | succ m ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  have hcont : ContinuousAt (iteratedDeriv n (kFreeRegularPart k)) 1 :=
    (hana n).continuousAt
  have hlim : Tendsto (iteratedDeriv n (kFreeRegularPart k)) (𝓝[≠] (1 : ℂ)) (𝓝 (gammaMK k n)) := by
    rw [gammaMK_def]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s ≠ 1 := hs
  have hev : kFreeRegularPart k =ᶠ[𝓝 s]
      fun z : ℂ ↦ kFreeZetaRatio k z - 1 / (riemannZeta (k : ℂ) * (z - 1)) := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
    exact kFreeRegularPart_of_ne_one hz
  exact hev.iteratedDeriv_eq n

/-! ### Theorem 1 (Eq. (5)) and Corollaries (Eqs. (10)–(13)) -/

/-- Theorem 1 (Eq. (5), real form): for $k \ge 2$ and $n \in \mathbb{N}$,
$$\lim_{x \to \infty} (-1)^n \left( \sum_{j=1}^{\lfloor x \rfloor}
\frac{\mu^{(k)}(j) (\log j)^n}{j} - \frac{(\log x)^{n+1}}{\Re(\zeta(k))(n+1)} \right)
= \gamma_n^{M,k}.$$ -/
theorem theorem1_gammaMKReal {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Tendsto
      (fun x : ℝ ↦
        (-1 : ℝ) ^ n *
          (kFreePartialLogSum k n x -
            (Real.log x) ^ (n + 1) / ((riemannZeta (k : ℂ)).re * (n + 1 : ℝ))))
      atTop (𝓝 (gammaMKReal k n)) := by
  have h := (tendsto_kFreePartialLogSum_sub hk n).const_mul ((-1 : ℝ) ^ n)
  rw [← gammaMKReal_eq_neg_one_pow_mul_integral hk n, ← mul_assoc, ← mul_pow] at h
  have hsq : ((-1 : ℝ) * (-1 : ℝ)) ^ n = 1 := by norm_num
  simpa [hsq] using h

/-- Theorem 1 (Eq. (5), complex form): for $k \ge 2$ and $n \in \mathbb{N}$, the limit equals
the complex Laurent coefficient $\gamma_n^{M,k}$. -/
theorem theorem1_gammaMK {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Tendsto
      (fun x : ℝ ↦
        (-1 : ℂ) ^ n *
          ((kFreePartialLogSum k n x : ℂ) -
            (Real.log x : ℂ) ^ (n + 1) / (riemannZeta (k : ℂ) * (n + 1 : ℂ))))
      atTop (𝓝 (gammaMK k n)) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (theorem1_gammaMKReal hk n)
  have hgamma : (gammaMKReal k n : ℂ) = gammaMK k n := by
    apply Complex.ext
    · simp [gammaMKReal_def]
    · simp [gammaMK_im_eq_zero hk n]
  rw [hgamma] at h
  refine h.congr fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Nat.riemannZeta_natCast_eq_ofReal_re hk]
  push_cast
  rfl

/-- Theorem 1 (Eq. (5), integer-limit form): limit along $N \to \infty$ in $\mathbb{N}$. -/
theorem theorem1_gammaMKReal_nat {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Tendsto
      (fun N : ℕ ↦
        (-1 : ℝ) ^ n *
          ((∑ j ∈ Finset.Icc 1 N,
              (ArithmeticFunction.powerFreeInd k j : ℝ) * (Real.log j) ^ n / (j : ℝ)) -
            (Real.log N) ^ (n + 1) / ((riemannZeta (k : ℂ)).re * (n + 1 : ℝ))))
      atTop (𝓝 (gammaMKReal k n)) := by
  refine ((theorem1_gammaMKReal hk n).comp tendsto_natCast_atTop_atTop).congr fun N ↦ ?_
  simp only [Function.comp_apply, kFreePartialLogSum_def, Nat.floor_natCast]

/-- Corollary Eq. (13): $n = 0$ limit for general $k \ge 2$. -/
theorem eq13_gammaMK_zero {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun x : ℝ ↦ kFreePartialLogSum k 0 x - Real.log x / (riemannZeta (k : ℂ)).re)
      atTop (𝓝 (gammaMKReal k 0)) := by
  simpa using theorem1_gammaMKReal hk 0

private lemma riemannZeta_two_re : (riemannZeta (2 : ℂ)).re = Real.pi ^ 2 / 6 := by
  rw [riemannZeta_two]
  norm_cast

private lemma kFreePartialLogSum_two_zero (x : ℝ) :
    kFreePartialLogSum 2 0 x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (|ArithmeticFunction.moebius n| : ℝ) / (n : ℝ) := by
  rw [kFreePartialLogSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h2 : (ArithmeticFunction.powerFreeInd 2 n : ℝ) =
      (|ArithmeticFunction.moebius n| : ℝ) := by
    exact_mod_cast ArithmeticFunction.intCast_powerFreeInd_two_eq_abs_moebius n
  simp [h2]

/-- Corollary Eq. (11) (Wolf's squarefree constant limit, $k = 2$):
$\lim_{x \to \infty} \left(\sum_{n \le x} \frac{|\mu(n)|}{n} - \frac{6}{\pi^2}\log x\right)
= \gamma_0^{M,2}$. -/
theorem eq11_wolf_sqfree :
    Tendsto
      (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (|ArithmeticFunction.moebius n| : ℝ) / (n : ℝ)) -
          (6 / Real.pi ^ 2) * Real.log x)
      atTop (𝓝 (gammaMKReal 2 0)) := by
  refine (eq13_gammaMK_zero (k := 2) le_rfl).congr fun x ↦ ?_
  rw [kFreePartialLogSum_two_zero x]
  have h2 : (riemannZeta ((2 : ℕ) : ℂ)).re = Real.pi ^ 2 / 6 := by
    simpa using riemannZeta_two_re
  rw [h2]
  ring

/-- Sharp unconditional error bound repairing Eq. (12) for $k \ge 2$:
$\sum_{n \le x} \frac{\mu^{(k)}(n)}{n} - \frac{\log x}{\Re(\zeta(k))} - \gamma_0^{M,k}
= O(x^{1/k - 1})$. -/
theorem eq12_repaired_isBigO {k : ℕ} (hk : 2 ≤ k) :
    (fun x : ℝ ↦
      kFreePartialLogSum k 0 x - Real.log x / (riemannZeta (k : ℂ)).re - gammaMKReal k 0) =O[atTop]
      fun x : ℝ ↦ x ^ ((1 : ℝ) / k - 1) := by
  have h := isBigO_kFreePartialLogSum_sub_unconditional hk 0
  have hg := gammaMKReal_eq_neg_one_pow_mul_integral hk 0
  simp only [pow_zero, one_mul] at hg
  simpa [hg] using h

/-- Sharp unconditional error bound repairing Eq. (10) for squarefree numbers ($k = 2$):
$\sum_{n \le x} \frac{|\mu(n)|}{n} - \frac{6}{\pi^2}\log x - \gamma_0^{M,2} = O(x^{-1/2})$. -/
theorem eq10_repaired_isBigO :
    (fun x : ℝ ↦
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (|ArithmeticFunction.moebius n| : ℝ) / (n : ℝ)) -
        (6 / Real.pi ^ 2) * Real.log x - gammaMKReal 2 0) =O[atTop]
      fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) := by
  refine (eq12_repaired_isBigO (k := 2) le_rfl).congr'
    (Filter.Eventually.of_forall fun x ↦ ?_) (Filter.Eventually.of_forall fun x ↦ ?_)
  · dsimp only
    rw [kFreePartialLogSum_two_zero x]
    have h2 : (riemannZeta ((2 : ℕ) : ℂ)).re = Real.pi ^ 2 / 6 := by
      simpa using riemannZeta_two_re
    rw [h2]
    ring
  · dsimp only
    norm_num

end Papers.arxiv_2603_22775
