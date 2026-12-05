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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_22775.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Positivity

/-!
# Analytic Continuation of $k$-Free Dirichlet Series

This module establishes the core analytic-continuation infrastructure for Sections 2–4 of
`arXiv:2603.22775v1`:

- the meromorphic extension `kFreeZetaRatioExt` of $\zeta(s)/\zeta(ks)$ across the removable zero
  $s = 1/k$ together with its derivative $k \zeta(1/k)$ at $s = 1/k$ (Eq. (54)),
- the exact finite Abel-summation identity for `kFreePartialDirichlet`,
- Mellin integrability and complex differentiability of $\int_x^\infty t^{-s-1} f_k(t)\,dt$ under
  any counting error bound $f_k(x) = O(x^\theta)$, and
- analytic continuation of $\zeta(s)/\zeta(ks)$ to $\Re(s) > \theta$ ($\theta < 1$, Eq. (37)).

## Main declarations

- `Papers.arxiv_2603_22775.kFreeZetaRatioExt`: extension of $\zeta(s)/\zeta(ks)$ across $s = 1/k$.
- `Papers.arxiv_2603_22775.hasDerivAt_kFreeZetaRatioExt_inv`: derivative $k\zeta(1/k)$ at
  $s = 1/k$.
- `Papers.arxiv_2603_22775.kFreePartialDirichlet_sub_main_eq`: exact Abel-summation formula for
  partial $k$-free Dirichlet sums.
- `Papers.arxiv_2603_22775.integrableOn_cpow_powerFreeError_Ioi_of_isBigO` and
  `Papers.arxiv_2603_22775.hasDerivAt_integral_Ioi_powerFreeError_of_isBigO`: tail Mellin
  integrability and differentiability.
- `Papers.arxiv_2603_22775.riemannZeta₁_eq_mul_continuation_of_isBigO` and
  `Papers.arxiv_2603_22775.kFreeZetaRatioExt_eq_pole_add_integral_of_isBigO`: analytic
  continuation from $f_k(x) = O(x^\theta)$ (Eq. (37)).

## Source correspondence

- `k_free_mu_v1_22mar26_final2.tex`:
  - Section 2, Eq. (37) (analytic continuation integral representation).
  - Section 3, Eqs. (47)–(48) (Abel-summation setup).
  - Section 4, Eq. (54) (first-order Taylor coefficient $k \zeta(1/k)$ at $s = 1/k$).
-/

public section

namespace Papers.arxiv_2603_22775

open Filter Finset MeasureTheory PaperLib
open scoped ArithmeticFunction Topology

/-! ### Continuous/meromorphic extension across the removable zero $s = 1/k$ -/

/-- Continuous/meromorphic extension of $\zeta(s)/\zeta(ks)$ across the removable zero
$s = 1/k$ (where $\zeta(ks)$ has a simple pole). -/
noncomputable def kFreeZetaRatioExt (k : ℕ) (s : ℂ) : ℂ :=
  if s = 1 / (k : ℂ) then 0 else kFreeZetaRatio k s

theorem kFreeZetaRatioExt_def (k : ℕ) (s : ℂ) :
    kFreeZetaRatioExt k s = if s = 1 / (k : ℂ) then 0 else kFreeZetaRatio k s := by rfl

theorem kFreeZetaRatioExt_inv (k : ℕ) : kFreeZetaRatioExt k (1 / (k : ℂ)) = 0 := by
  simp [kFreeZetaRatioExt]

@[simp]
theorem kFreeZetaRatioExt_natCast_inv (k : ℕ) : kFreeZetaRatioExt k (k : ℂ)⁻¹ = 0 := by
  rw [← one_div, kFreeZetaRatioExt_inv]

theorem kFreeZetaRatioExt_of_ne_inv {k : ℕ} {s : ℂ} (hs : s ≠ 1 / (k : ℂ)) :
    kFreeZetaRatioExt k s = kFreeZetaRatio k s := by
  rw [kFreeZetaRatioExt]
  split_ifs with h
  · exact absurd h hs
  · rfl

private lemma natCast_ne_zero_of_two_le {k : ℕ} (hk : 2 ≤ k) : (k : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by omega)

private lemma inv_natCast_ne_one {k : ℕ} (hk : 2 ≤ k) : (1 : ℂ) / (k : ℂ) ≠ 1 := by
  intro h
  have hk0 : (k : ℂ) ≠ 0 := natCast_ne_zero_of_two_le hk
  have hk1 : (k : ℂ) = 1 := by
    have := congrArg (· * (k : ℂ)) h
    rw [div_mul_cancel₀ _ hk0, one_mul] at this
    exact this.symm
  have hre := congrArg Complex.re hk1
  rw [Complex.natCast_re, Complex.one_re] at hre
  have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private lemma mul_ne_one_of_ne_inv {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : s ≠ 1 / (k : ℂ)) :
    (k : ℂ) * s ≠ 1 := by
  intro h
  apply hs
  have hk0 : (k : ℂ) ≠ 0 := natCast_ne_zero_of_two_le hk
  exact eq_div_of_mul_eq hk0 (by rwa [mul_comm])

private lemma riemannZeta_natCast_ne_zero' {k : ℕ} (hk : 2 ≤ k) :
    riemannZeta (k : ℂ) ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re (by rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < k))

/-- Factorization of `kFreeZetaRatioExt k s` via the entire function `riemannZeta₁`:
for $k \ge 2$ and all $s \in \mathbb{C}$,
`kFreeZetaRatioExt k s = riemannZeta s * (k * s - 1) * (riemannZeta₁ (k * s))⁻¹`. -/
theorem kFreeZetaRatioExt_eq_mul_inv_riemannZeta₁ {k : ℕ} (hk : 2 ≤ k) (s : ℂ) :
    kFreeZetaRatioExt k s =
      riemannZeta s * ((k : ℂ) * s - 1) * (riemannZeta₁ ((k : ℂ) * s))⁻¹ := by
  have hk0 : (k : ℂ) ≠ 0 := natCast_ne_zero_of_two_le hk
  by_cases hs : s = 1 / (k : ℂ)
  · subst hs
    rw [kFreeZetaRatioExt_inv, mul_one_div_cancel hk0, sub_self, mul_zero, zero_mul]
  · rw [kFreeZetaRatioExt_of_ne_inv hs, kFreeZetaRatio_def, div_eq_mul_inv,
      inv_riemannZeta_eq_sub_mul_of_ne_one (mul_ne_one_of_ne_inv hk hs), mul_assoc]

/-- Derivative of the extended $k$-free zeta ratio at the removable zero $s = 1/k$:
$\left.\frac{d}{ds}\frac{\zeta(s)}{\zeta(ks)}\right|_{s=1/k} = k \zeta(1/k)$ (Eq. (54)). -/
theorem hasDerivAt_kFreeZetaRatioExt_inv {k : ℕ} (hk : 2 ≤ k) :
    HasDerivAt (kFreeZetaRatioExt k) ((k : ℂ) * riemannZeta (1 / (k : ℂ))) (1 / (k : ℂ)) := by
  have hk0 : (k : ℂ) ≠ 0 := natCast_ne_zero_of_two_le hk
  have hfun : kFreeZetaRatioExt k =
      fun s : ℂ ↦ riemannZeta s * ((k : ℂ) * s - 1) * (riemannZeta₁ ((k : ℂ) * s))⁻¹ :=
    funext (kFreeZetaRatioExt_eq_mul_inv_riemannZeta₁ hk)
  rw [hfun]
  have h1 : HasDerivAt riemannZeta (deriv riemannZeta (1 / (k : ℂ))) (1 / (k : ℂ)) :=
    (differentiableAt_riemannZeta (inv_natCast_ne_one hk)).hasDerivAt
  have h2 : HasDerivAt (fun s : ℂ ↦ (k : ℂ) * s - 1) (k : ℂ) (1 / (k : ℂ)) := by
    simpa using ((hasDerivAt_id (1 / (k : ℂ))).const_mul (k : ℂ)).sub_const 1
  have h3_inner : HasDerivAt (fun s : ℂ ↦ riemannZeta₁ ((k : ℂ) * s))
      (deriv riemannZeta₁ ((k : ℂ) * (1 / (k : ℂ))) * (k : ℂ)) (1 / (k : ℂ)) :=
    (differentiable_riemannZeta₁.differentiableAt.hasDerivAt).comp (1 / (k : ℂ))
      (by simpa using (hasDerivAt_id (1 / (k : ℂ))).const_mul (k : ℂ))
  have hval : riemannZeta₁ ((k : ℂ) * (1 / (k : ℂ))) = 1 := by
    rw [mul_one_div_cancel hk0, riemannZeta₁_one]
  have h3 := h3_inner.inv (by rw [hval]; exact one_ne_zero)
  have hprod := (h1.mul h2).mul h3
  convert hprod using 1
  simp only [Pi.mul_apply, Pi.inv_apply, mul_one_div_cancel hk0, sub_self, mul_zero,
    zero_mul, zero_add, riemannZeta₁_one, inv_one, mul_one]
  ring

/-! ### Exact finite Abel-summation identity for partial $k$-free Dirichlet sums -/

private lemma hasDerivAt_ofReal_cpow_neg (s : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
  by_cases hs : s = 0
  · subst hs
    have hconst : (fun y : ℝ ↦ (y : ℂ) ^ (-(0 : ℂ))) = fun _ ↦ (1 : ℂ) := by
      ext y; simp
    rw [hconst, neg_zero, zero_mul]
    exact hasDerivAt_const t (1 : ℂ)
  · exact hasDerivAt_ofReal_cpow_const ht.ne' (neg_ne_zero.mpr hs)

/-- Evaluation of $\int_a^b t^{-s}\,dt = (b^{1-s} - a^{1-s})/(1-s)$ for $s \ne 1$, $0 < a \le b$. -/
theorem integral_Icc_cpow_neg {s : ℂ} (hs1 : s ≠ 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (t : ℂ) ^ (-s) = ((b : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s) := by
  have hne : -s ≠ -1 := fun h ↦ hs1 (by linear_combination -h)
  have hF : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (1 - s) / (1 - s)) ((t : ℂ) ^ (-s)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    simpa only [show -s + 1 = 1 - s by ring] using
      hasDerivAt_ofReal_cpow_const' ht_pos.ne' hne
  have hci : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-s)) volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    exact (Complex.continuousAt_ofReal_cpow_const t (-s)
      (Or.inr (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci, sub_div]

private lemma measurable_kFreeCount (k : ℕ) :
    Measurable (fun t : ℝ ↦ (Nat.kFreeCount k t : ℝ)) := by
  have hfun : (fun t : ℝ ↦ (Nat.kFreeCount k t : ℝ)) =
      (fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 n, (ArithmeticFunction.powerFreeInd k m : ℝ)) ∘
        fun t : ℝ ↦ ⌊t⌋₊ := by
    ext t; exact Nat.cast_kFreeCount_eq_sum_powerFreeInd k t
  rw [hfun]
  exact measurable_from_top.comp Nat.measurable_floor

private lemma measurable_powerFreeError (k : ℕ) :
    Measurable (Nat.powerFreeError k) := by
  have hfun : Nat.powerFreeError k =
      fun t : ℝ ↦ (Nat.kFreeCount k t : ℝ) - t / (riemannZeta (k : ℂ)).re := by
    ext t; exact Nat.powerFreeError_def k t
  rw [hfun]
  exact (measurable_kFreeCount k).sub (measurable_id.div_const _)

private lemma abs_kFreeCount_le (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |(Nat.kFreeCount k t : ℝ)| ≤ t := by
  rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_kFreeCount_eq_sum_powerFreeInd]
  calc ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.powerFreeInd k n : ℝ)
      ≤ ∑ _n ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ by exact_mod_cast ArithmeticFunction.powerFreeInd_le_one k n
    _ = (⌊t⌋₊ : ℝ) := by simp
    _ ≤ t := Nat.floor_le ht

/-- Complex decomposition $Q_k(t) = t / \zeta(k) + f_k(t)$ for $k \ge 2$. -/
theorem ofReal_kFreeCount_eq {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    (Nat.kFreeCount k t : ℂ) =
      (t : ℂ) / riemannZeta (k : ℂ) + (Nat.powerFreeError k t : ℂ) := by
  have hdef := Nat.powerFreeError_def k t
  have hre := Nat.riemannZeta_natCast_eq_ofReal_re hk
  have h1 : (Nat.kFreeCount k t : ℝ) = t / (riemannZeta (k : ℂ)).re + Nat.powerFreeError k t := by
    linarith
  rw [← Complex.ofReal_natCast, h1, Complex.ofReal_add, Complex.ofReal_div, ← hre]

private lemma integrableOn_cpow_mul_powerFreeError_Ioc (k : ℕ) (s : ℂ) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ))
      (Set.Ioc 1 x) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ))
      (volume.restrict (Set.Ioc 1 x)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc |>.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_powerFreeError k)).aestronglyMeasurable
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const t (-s - 1)
      (Or.inr (zero_lt_one.trans ht.1).ne')).continuousWithinAt
  let M : ℝ := (1 + 1 / |(riemannZeta (k : ℂ)).re|) * max 1 (x ^ (-s.re))
  refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht1 : 1 < t := ht.1
  have htpos : 0 < t := zero_lt_one.trans ht1
  have htx : t ≤ x := ht.2
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos, Complex.norm_real, Real.norm_eq_abs]
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
  have herr : |Nat.powerFreeError k t| ≤ (1 + 1 / |(riemannZeta (k : ℂ)).re|) * t := by
    rw [Nat.powerFreeError_def]
    calc |(Nat.kFreeCount k t : ℝ) - t / (riemannZeta (k : ℂ)).re|
        ≤ |(Nat.kFreeCount k t : ℝ)| + |t / (riemannZeta (k : ℂ)).re| := abs_sub _ _
      _ ≤ t + t / |(riemannZeta (k : ℂ)).re| := by
          rw [abs_div, abs_of_pos htpos]
          linarith [abs_kFreeCount_le k htpos.le]
      _ = (1 + 1 / |(riemannZeta (k : ℂ)).re|) * t := by ring
  have hpow : t ^ (-s.re - 1) * t = t ^ (-s.re) := by
    rw [show -s.re - 1 = -s.re + (-1) by ring, Real.rpow_add htpos, Real.rpow_neg_one,
      mul_assoc, inv_mul_cancel₀ htpos.ne', mul_one]
  have hpow_le : t ^ (-s.re) ≤ max 1 (x ^ (-s.re)) := by
    rcases le_or_gt 0 (-s.re) with hnn | hneg
    · exact (Real.rpow_le_rpow htpos.le htx hnn).trans (le_max_right _ _)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos ht1.le hneg.le).trans (le_max_left _ _)
  calc t ^ (-s.re - 1) * |Nat.powerFreeError k t|
      ≤ t ^ (-s.re - 1) * ((1 + 1 / |(riemannZeta (k : ℂ)).re|) * t) :=
        mul_le_mul_of_nonneg_left herr (Real.rpow_nonneg htpos.le _)
    _ = (1 + 1 / |(riemannZeta (k : ℂ)).re|) * (t ^ (-s.re - 1) * t) := by ring
    _ = (1 + 1 / |(riemannZeta (k : ℂ)).re|) * t ^ (-s.re) := by rw [hpow]
    _ ≤ M := mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-- Exact finite Abel-summation identity for partial $k$-free Dirichlet sums:
for $k \ge 2$, $s \ne 1$, and $x \ge 1$,
$\sum_{n \le x} \mu^{(k)}(n) n^{-s} - \frac{x^{1-s}}{\zeta(k)(1-s)}
 = \frac{1}{\zeta(k)(s-1)} + \frac{1}{\zeta(k)} + \frac{f_k(x)}{x^s}
 + s \int_1^x t^{-s-1} f_k(t)\,dt$. -/
theorem kFreePartialDirichlet_sub_main_eq {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs1 : s ≠ 1)
    {x : ℝ} (hx : 1 ≤ x) :
    kFreePartialDirichlet k s x - (x : ℂ) ^ (1 - s) / (riemannZeta (k : ℂ) * (1 - s)) =
      1 / (riemannZeta (k : ℂ) * (s - 1)) + 1 / riemannZeta (k : ℂ) +
        (Nat.powerFreeError k x : ℂ) / (x : ℂ) ^ s +
        s * ∫ t in (1 : ℝ)..x, (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ) := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have hζk : riemannZeta (k : ℂ) ≠ 0 := riemannZeta_natCast_ne_zero' hk
  have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs1'' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  let c : ℕ → ℂ := fun n ↦ (ArithmeticFunction.powerFreeInd k n : ℂ)
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-s)
  have hc0 : c 0 = 0 := by simp [c]
  have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ f t := fun t ht ↦
    (hasDerivAt_ofReal_cpow_neg s (zero_lt_one.trans_le ht.1)).differentiableAt
  have hf_deriv : ∀ t ∈ Set.Icc (1 : ℝ) x, deriv f t = (-s) * (t : ℂ) ^ (-s - 1) := fun t ht ↦
    (hasDerivAt_ofReal_cpow_neg s (zero_lt_one.trans_le ht.1)).deriv
  have hf_int : IntegrableOn (deriv f) (Set.Icc (1 : ℝ) x) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) x) := by
      refine continuousOn_const.mul fun t ht ↦ ?_
      exact (Complex.continuousAt_ofReal_cpow_const t (-s - 1)
        (Or.inr (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
    exact hcont.integrableOn_Icc.congr_fun (fun t ht ↦ (hf_deriv t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₀ c hc0 x hf_diff hf_int
  have hsum_eq : ∀ y : ℝ, ∑ n ∈ Finset.Icc 0 ⌊y⌋₊, c n = (Nat.kFreeCount k y : ℂ) := by
    intro y
    rw [← Complex.ofReal_natCast, Nat.cast_kFreeCount_eq_sum_powerFreeInd, Complex.ofReal_sum]
    have hIcc : Finset.Icc 0 ⌊y⌋₊ = insert 0 (Finset.Icc 1 ⌊y⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hc0, zero_add]
    refine Finset.sum_congr rfl fun n _ ↦ by simp [c]
  have hlhs_eq : ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, f n * c n = kFreePartialDirichlet k s x := by
    rw [kFreePartialDirichlet_def]
    have hIcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hc0, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [f, c, Complex.ofReal_natCast, Complex.cpow_neg, div_eq_mul_inv, mul_comm]
  rw [hlhs_eq, hsum_eq x] at habel
  have hint_congr : ∫ t in Set.Ioc (1 : ℝ) x, deriv f t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n =
      (-s) * ∫ t in (1 : ℝ)..x, (t : ℂ) ^ (-s - 1) * (Nat.kFreeCount k t : ℂ) := by
    rw [intervalIntegral.integral_of_le hx, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hf_deriv t (Set.Ioc_subset_Icc_self ht), hsum_eq t, mul_assoc]
  rw [hint_congr] at habel
  have hstep1 : kFreePartialDirichlet k s x =
      (Nat.kFreeCount k x : ℂ) / (x : ℂ) ^ s +
        s * ∫ t in (1 : ℝ)..x, (t : ℂ) ^ (-s - 1) * (Nat.kFreeCount k t : ℂ) := by
    rw [habel]
    simp only [f, Complex.cpow_neg, div_eq_mul_inv]
    ring
  have hsplit_int :
      ∫ t in (1 : ℝ)..x, (t : ℂ) ^ (-s - 1) * (Nat.kFreeCount k t : ℂ) =
        (1 / riemannZeta (k : ℂ)) * (∫ t in (1 : ℝ)..x, (t : ℂ) ^ (-s)) +
          ∫ t in (1 : ℝ)..x, (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ) := by
    have hfun : Set.EqOn
        (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (Nat.kFreeCount k t : ℂ))
        (fun t : ℝ ↦ (1 / riemannZeta (k : ℂ)) * (t : ℂ) ^ (-s) +
          (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ)) (Set.Ioc 1 x) := by
      intro t ht
      dsimp only
      have htne : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht.1).ne'
      have hpow : (t : ℂ) ^ (-s - 1) * (t : ℂ) = (t : ℂ) ^ (-s) := by
        rw [show (-s : ℂ) = (-s - 1) + 1 by ring, Complex.cpow_add _ _ htne, Complex.cpow_one]
        ring_nf
      rw [ofReal_kFreeCount_eq hk t, mul_add]
      congr 1
      calc (t : ℂ) ^ (-s - 1) * ((t : ℂ) / riemannZeta (k : ℂ))
          = (1 / riemannZeta (k : ℂ)) * ((t : ℂ) ^ (-s - 1) * (t : ℂ)) := by ring
        _ = (1 / riemannZeta (k : ℂ)) * (t : ℂ) ^ (-s) := by rw [hpow]
    have hint1 : IntervalIntegrable
        (fun t : ℝ ↦ (1 / riemannZeta (k : ℂ)) * (t : ℂ) ^ (-s)) volume 1 x := by
      refine ContinuousOn.intervalIntegrable (continuousOn_const.mul fun t ht ↦ ?_)
      rw [Set.uIcc_of_le hx] at ht
      exact (Complex.continuousAt_ofReal_cpow_const t (-s)
        (Or.inr (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ)) volume 1 x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
        (integrableOn_cpow_mul_powerFreeError_Ioc k s x)
    rw [intervalIntegral.integral_of_le hx, setIntegral_congr_fun measurableSet_Ioc hfun,
      ← intervalIntegral.integral_of_le hx, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul]
  have hxpow : (x : ℂ) / (x : ℂ) ^ s = (x : ℂ) ^ (1 - s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hxne, Complex.cpow_one, Complex.cpow_neg,
      div_eq_mul_inv]
  rw [hstep1, ofReal_kFreeCount_eq hk x, add_div, div_right_comm, hxpow,
    hsplit_int, integral_Icc_cpow_neg hs1 zero_lt_one hx, Complex.ofReal_one, Complex.one_cpow]
  field_simp [hζk, hs1', hs1'']
  ring

/-! ### Mellin integrability, differentiability, and analytic continuation -/

private noncomputable def errorTail (k : ℕ) (x t : ℝ) : ℂ :=
  if x < t then (Nat.powerFreeError k t : ℂ) else 0

private lemma measurable_errorTail (k : ℕ) (x : ℝ) : Measurable (errorTail k x) :=
  Measurable.ite (measurableSet_Ioi (a := x))
    (Complex.continuous_ofReal.measurable.comp (measurable_powerFreeError k)) measurable_const

private lemma locallyIntegrableOn_errorTail (k : ℕ) (x : ℝ) :
    LocallyIntegrableOn (errorTail k x) (Set.Ioi 0) volume := by
  let g : ℝ → ℝ := fun t ↦ (1 + 1 / |(riemannZeta (k : ℂ)).re|) * |t|
  have hg : LocallyIntegrableOn g (Set.Ioi 0) volume :=
    (Continuous.locallyIntegrable (by fun_prop)).locallyIntegrableOn _
  refine hg.mono (measurable_errorTail k x).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  dsimp only [errorTail, g]
  split_ifs with hxt
  · rw [Complex.norm_real, Real.norm_eq_abs, Nat.powerFreeError_def,
      Real.norm_of_nonneg (by positivity)]
    have hQ : |(Nat.kFreeCount k t : ℝ)| ≤ |t| := by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]; exact abs_kFreeCount_le k ht
      · rw [Nat.kFreeCount_eq_zero_of_lt_one (ht.trans zero_lt_one), Nat.cast_zero, abs_zero]
        exact abs_nonneg t
    calc |(Nat.kFreeCount k t : ℝ) - t / (riemannZeta (k : ℂ)).re|
        ≤ |(Nat.kFreeCount k t : ℝ)| + |t / (riemannZeta (k : ℂ)).re| := abs_sub _ _
      _ ≤ |t| + |t| / |(riemannZeta (k : ℂ)).re| := by rw [abs_div]; linarith
      _ = (1 + 1 / |(riemannZeta (k : ℂ)).re|) * |t| := by ring
  · rw [norm_zero, Real.norm_of_nonneg (by positivity)]
    positivity

private lemma errorTail_isBigO_atTop {k : ℕ} {θ : ℝ} (x : ℝ)
    (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ) :
    errorTail k x =O[atTop] fun t : ℝ ↦ t ^ (-(-θ)) := by
  rw [Asymptotics.isBigO_iff] at hO ⊢
  obtain ⟨C, hC⟩ := hO
  refine ⟨C, ?_⟩
  filter_upwards [hC] with t ht
  rw [neg_neg]
  dsimp only [errorTail]
  split_ifs
  · simpa [Complex.norm_real] using ht
  · rw [norm_zero]
    exact le_trans (norm_nonneg _) ht

private lemma errorTail_isBigO_nhdsGT_zero (k : ℕ) {x : ℝ} (hx : 0 < x) (b : ℝ) :
    errorTail k x =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-b) := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with t ht
  have hnot : ¬ x < t := not_lt.mpr ht.2.le
  simp [errorTail, hnot]

private lemma mellin_errorTail_eq (k : ℕ) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    mellin (errorTail k x) (-s) =
      ∫ t in Set.Ioi x, (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ) := by
  have hEq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) • errorTail k x t)
      ((Set.Ioi x).indicator fun t ↦ (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ))
      (Set.Ioi 0) := by
    intro t _
    dsimp only [errorTail]
    by_cases h : x < t
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr h), h, ↓reduceIte, smul_eq_mul]
    · simp only [Set.indicator_of_notMem (show t ∉ Set.Ioi x from h), h, ↓reduceIte, smul_zero]
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hEq,
    setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hx.le)]

private lemma mellin_log_errorTail_eq (k : ℕ) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    mellin (fun t : ℝ ↦ Real.log t • errorTail k x t) (-s) =
      ∫ t in Set.Ioi x,
        (Real.log t : ℂ) * (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ) := by
  have hEq : Set.EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) • (Real.log t • errorTail k x t))
      ((Set.Ioi x).indicator fun t ↦
        (Real.log t : ℂ) * (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ))
      (Set.Ioi 0) := by
    intro t _
    dsimp only [errorTail]
    by_cases h : x < t
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr h), h, ↓reduceIte, smul_eq_mul,
        Complex.real_smul]
      ring
    · simp only [Set.indicator_of_notMem (show t ∉ Set.Ioi x from h), h, ↓reduceIte, smul_zero]
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hEq,
    setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hx.le)]

/-- Tail integrability of $t^{-s-1} f_k(t)$ on $(x, \infty)$ for any $x > 0$ under
$f_k(t) = O(t^\theta)$ and $\Re(s) > \theta$. -/
theorem integrableOn_cpow_powerFreeError_Ioi_of_isBigO {k : ℕ} {θ x : ℝ} (hx : 0 < x)
    (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ) {s : ℂ} (hs : θ < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ))
      (Set.Ioi x) := by
  have hconv : MellinConvergent (errorTail k x) (-s) :=
    mellinConvergent_of_isBigO_rpow (a := -θ) (b := -s.re - 1)
      (locallyIntegrableOn_errorTail k x)
      (errorTail_isBigO_atTop x hO) (by simp only [Complex.neg_re]; linarith)
      (errorTail_isBigO_nhdsGT_zero k hx _) (by simp only [Complex.neg_re]; linarith)
  have hsub : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) • errorTail k x t) (Set.Ioi x) :=
    hconv.mono_set (Set.Ioi_subset_Ioi hx.le)
  refine hsub.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [errorTail, Set.mem_Ioi.mp ht, ↓reduceIte, smul_eq_mul]

/-- Integrability of $t^{-s-1} f_k(t)$ on $(1, \infty)$ under $f_k(t) = O(t^\theta)$ and
$\Re(s) > \theta$. -/
theorem integrableOn_cpow_powerFreeError_of_isBigO {k : ℕ} {θ : ℝ}
    (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ) {s : ℂ} (hs : θ < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ))
      (Set.Ioi (1 : ℝ)) :=
  integrableOn_cpow_powerFreeError_Ioi_of_isBigO zero_lt_one hO hs

/-- Complex derivative of the tail Mellin integral
$s \mapsto \int_x^\infty t^{-s-1} f_k(t)\,dt$ for any $x > 0$ and $\Re(s) > \theta$ under
$f_k(t) = O(t^\theta)$. -/
theorem hasDerivAt_integral_Ioi_powerFreeError_of_isBigO {k : ℕ} {θ x : ℝ} (hx : 0 < x)
    (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ) {s : ℂ} (hs : θ < s.re) :
    HasDerivAt
      (fun z : ℂ ↦ ∫ t in Set.Ioi x, (t : ℂ) ^ (-z - 1) * (Nat.powerFreeError k t : ℂ))
      (-(∫ t in Set.Ioi x,
        (Real.log t : ℂ) * (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ))) s := by
  have hm := (mellin_hasDerivAt_of_isBigO_rpow (a := -θ) (b := -s.re - 1) (s := -s)
    (locallyIntegrableOn_errorTail k x)
    (errorTail_isBigO_atTop x hO) (by simp only [Complex.neg_re]; linarith)
    (errorTail_isBigO_nhdsGT_zero k hx _) (by simp only [Complex.neg_re]; linarith)).2
  have hcomp := hm.comp s (hasDerivAt_id s).neg
  have hfun : (fun z : ℂ ↦ mellin (errorTail k x) (-z)) =
      fun z : ℂ ↦ ∫ t in Set.Ioi x, (t : ℂ) ^ (-z - 1) * (Nat.powerFreeError k t : ℂ) :=
    funext (mellin_errorTail_eq k hx)
  change HasDerivAt (fun z : ℂ ↦ mellin (errorTail k x) (-z)) _ s at hcomp
  rw [hfun, mellin_log_errorTail_eq k hx s, mul_neg_one] at hcomp
  exact hcomp

open scoped LSeries.notation in
private lemma tendsto_kFreePartialDirichlet_of_one_lt_re {k : ℕ} (hk : 2 ≤ k)
    {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun x : ℝ ↦ kFreePartialDirichlet k s x) atTop
      (𝓝 (riemannZeta s / riemannZeta ((k : ℂ) * s))) := by
  have hsum : LSeriesSummable ↗(ArithmeticFunction.powerFreeInd k) s :=
    (ArithmeticFunction.LSeriesSummable_powerFreeInd_iff hk).mpr hs
  have hnat : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
        LSeries.term ↗(ArithmeticFunction.powerFreeInd k) s n)
      atTop (𝓝 (LSeries ↗(ArithmeticFunction.powerFreeInd k) s)) :=
    (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hcomp := hnat.comp (tendsto_nat_floor_atTop (α := ℝ))
  rw [ArithmeticFunction.LSeries_powerFreeInd hk hs] at hcomp
  refine hcomp.congr fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [kFreePartialDirichlet_def, Finset.range_eq_Ico]
  have hIco : Finset.Ico 0 (⌊x⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIco, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  simp [LSeries.term, hn0]

/-- Decay $f_k(x)/x^s \to 0$ as $x \to \infty$ whenever $f_k(x) = O(x^\theta)$ and
$\Re(s) > \theta$. -/
theorem tendsto_powerFreeError_div_cpow_zero {k : ℕ} {θ : ℝ}
    (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ) {s : ℂ} (hs : θ < s.re) :
    Tendsto (fun x : ℝ ↦ (Nat.powerFreeError k x : ℂ) / (x : ℂ) ^ s) atTop (𝓝 0) := by
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  have hpow : Tendsto (fun x : ℝ ↦ C * x ^ (-(s.re - θ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).const_mul C
  refine squeeze_zero_norm' ?_ hpow
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with x hx hxpos
  rw [norm_div, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
  have hx' : ‖Nat.powerFreeError k x‖ ≤ C * x ^ θ := by
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le θ)] using hx
  calc ‖Nat.powerFreeError k x‖ / x ^ s.re
      ≤ (C * x ^ θ) / x ^ s.re := div_le_div_of_nonneg_right hx' (Real.rpow_pos_of_pos hxpos _).le
    _ = C * (x ^ θ / x ^ s.re) := by ring
    _ = C * x ^ (-(s.re - θ)) := by
        rw [← Real.rpow_sub hxpos, show θ - s.re = -(s.re - θ) by ring]

/-- Unpunctured holomorphic continuation identity on $\Re(s) > \theta$:
if $k \ge 2$, $\theta < 1$, and $f_k(x) = O(x^\theta)$, then for every $s$ with $\Re(s) > \theta$,
$(ks - 1)\zeta_1(s) = \zeta_1(ks)\bigl(\zeta(k)^{-1} + (s - 1)(\zeta(k)^{-1} +
s \int_1^\infty t^{-s-1} f_k(t)\,dt)\bigr)$. -/
theorem mul_riemannZeta₁_eq_riemannZeta₁_mul_continuation_of_isBigO {k : ℕ} (hk : 2 ≤ k)
    {θ : ℝ} (hθ : θ < 1) (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ)
    {s : ℂ} (hs : θ < s.re) :
    ((k : ℂ) * s - 1) * riemannZeta₁ s =
      riemannZeta₁ ((k : ℂ) * s) *
        (1 / riemannZeta (k : ℂ) +
          (s - 1) * (1 / riemannZeta (k : ℂ) +
            s * ∫ t in Set.Ioi (1 : ℝ),
              (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ))) := by
  let U : Set ℂ := {z : ℂ | θ < z.re}
  let LHS : ℂ → ℂ := fun z ↦ ((k : ℂ) * z - 1) * riemannZeta₁ z
  let RHS : ℂ → ℂ := fun z ↦
    riemannZeta₁ ((k : ℂ) * z) *
      (1 / riemannZeta (k : ℂ) +
        (z - 1) * (1 / riemannZeta (k : ℂ) +
          z * ∫ t in Set.Ioi (1 : ℝ),
            (t : ℂ) ^ (-z - 1) * (Nat.powerFreeError k t : ℂ)))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hLHS_an : AnalyticOnNhd ℂ LHS U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    exact (((differentiable_id.const_mul (k : ℂ)).sub_const 1).mul
      differentiable_riemannZeta₁).differentiableOn
  have hRHS_an : AnalyticOnNhd ℂ RHS U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    have hdiff_int : DifferentiableOn ℂ
        (fun z : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ),
          (t : ℂ) ^ (-z - 1) * (Nat.powerFreeError k t : ℂ)) U := fun z hz ↦
      (hasDerivAt_integral_Ioi_powerFreeError_of_isBigO zero_lt_one hO hz).differentiableAt
        |>.differentiableWithinAt
    have hζ1k : DifferentiableOn ℂ (fun z : ℂ ↦ riemannZeta₁ ((k : ℂ) * z)) U :=
      (differentiable_riemannZeta₁.comp (differentiable_id.const_mul (k : ℂ))).differentiableOn
    exact hζ1k.mul (differentiableOn_const _ |>.add
      ((differentiable_id.sub_const 1).differentiableOn.mul
        (differentiableOn_const _ |>.add (differentiableOn_id.mul hdiff_int))))
  have heq : LHS =ᶠ[𝓝 (2 : ℂ)] RHS := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hzk : z ≠ 1 / (k : ℂ) := by
      intro h
      have hre := congrArg Complex.re h
      have h1k : ((1 : ℂ) / (k : ℂ)).re = 1 / (k : ℝ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          Complex.ofReal_re]
      rw [h1k] at hre
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have : (1 : ℝ) / k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
      linarith
    have hkz1 : (k : ℂ) * z ≠ 1 := mul_ne_one_of_ne_inv hk hzk
    have hθz : θ < z.re := hθ.trans hz
    have hlimL : Tendsto
        (fun x : ℝ ↦ kFreePartialDirichlet k z x -
          (x : ℂ) ^ (1 - z) / (riemannZeta (k : ℂ) * (1 - z)))
        atTop (𝓝 (riemannZeta z / riemannZeta ((k : ℂ) * z))) := by
      have hmain : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (1 - z) / (riemannZeta (k : ℂ) * (1 - z)))
          atTop (𝓝 0) := by
        have hpow : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine (tendsto_rpow_neg_atTop (sub_pos.mpr hz)).congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re, neg_sub]
        simpa using hpow.div_const (riemannZeta (k : ℂ) * (1 - z))
      simpa using (tendsto_kFreePartialDirichlet_of_one_lt_re hk hz).sub hmain
    have hlimR : Tendsto
        (fun x : ℝ ↦ 1 / (riemannZeta (k : ℂ) * (z - 1)) + 1 / riemannZeta (k : ℂ) +
          (Nat.powerFreeError k x : ℂ) / (x : ℂ) ^ z +
          z * ∫ t in (1 : ℝ)..x, (t : ℂ) ^ (-z - 1) * (Nat.powerFreeError k t : ℂ))
        atTop
        (𝓝 (1 / (riemannZeta (k : ℂ) * (z - 1)) + 1 / riemannZeta (k : ℂ) +
          z * ∫ t in Set.Ioi (1 : ℝ),
            (t : ℂ) ^ (-z - 1) * (Nat.powerFreeError k t : ℂ))) := by
      have hint := intervalIntegral_tendsto_integral_Ioi (1 : ℝ)
        (integrableOn_cpow_powerFreeError_of_isBigO hO hθz) tendsto_id
      have h1 := ((tendsto_const_nhds
        (x := 1 / (riemannZeta (k : ℂ) * (z - 1)) + 1 / riemannZeta (k : ℂ))).add
        (tendsto_powerFreeError_div_cpow_zero hO hθz)).add (hint.const_mul z)
      simpa only [add_zero, id_eq] using h1
    have heval : riemannZeta z / riemannZeta ((k : ℂ) * z) =
        1 / (riemannZeta (k : ℂ) * (z - 1)) + 1 / riemannZeta (k : ℂ) +
          z * ∫ t in Set.Ioi (1 : ℝ),
            (t : ℂ) ^ (-z - 1) * (Nat.powerFreeError k t : ℂ) := by
      refine tendsto_nhds_unique hlimL (hlimR.congr' ?_)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact (kFreePartialDirichlet_sub_main_eq hk hz1 hx).symm
    have hζkz_ne : riemannZeta ((k : ℂ) * z) ≠ 0 := by
      refine riemannZeta_ne_zero_of_one_lt_re ?_
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hζ1z : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp [sub_ne_zero.mpr hz1]
    have hζ1kz : riemannZeta₁ ((k : ℂ) * z) = ((k : ℂ) * z - 1) * riemannZeta ((k : ℂ) * z) := by
      rw [riemannZeta_eq_inv_sub_mul hkz1]; field_simp [sub_ne_zero.mpr hkz1]
    dsimp only [LHS, RHS]
    rw [hζ1z, hζ1kz]
    have hmul := congrArg (fun w ↦ ((k : ℂ) * z - 1) * (z - 1) * riemannZeta ((k : ℂ) * z) * w)
      heval
    have hζk : riemannZeta (k : ℂ) ≠ 0 := riemannZeta_natCast_ne_zero' hk
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hLHS_simp :
        ((k : ℂ) * z - 1) * (z - 1) * riemannZeta ((k : ℂ) * z) *
          (riemannZeta z / riemannZeta ((k : ℂ) * z)) =
        ((k : ℂ) * z - 1) * ((z - 1) * riemannZeta z) := by
      field_simp [hζkz_ne]
    rw [hLHS_simp] at hmul
    rw [hmul]
    field_simp [hζk, hz1']
    ring
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an
    (convex_halfSpace_re_gt θ).isPreconnected
    (show θ < (2 : ℂ).re by simp only [Complex.re_ofNat]; linarith) heq hs

/-- Analytic continuation identity for `riemannZeta₁` from $f_k(x) = O(x^\theta)$ ($\theta < 1$):
for $\Re(s) > \theta$ and $s \ne 1/k$,
$\zeta_1(s) = \zeta(ks)\bigl(\zeta(k)^{-1} + (s - 1)(\zeta(k)^{-1} +
s \int_1^\infty t^{-s-1} f_k(t)\,dt)\bigr)$. -/
theorem riemannZeta₁_eq_mul_continuation_of_isBigO {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : θ < 1)
    (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ)
    {s : ℂ} (hs : θ < s.re) (hsk : s ≠ 1 / (k : ℂ)) :
    riemannZeta₁ s =
      riemannZeta ((k : ℂ) * s) *
        (1 / riemannZeta (k : ℂ) +
          (s - 1) * (1 / riemannZeta (k : ℂ) +
            s * ∫ t in Set.Ioi (1 : ℝ),
              (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ))) := by
  have h := mul_riemannZeta₁_eq_riemannZeta₁_mul_continuation_of_isBigO hk hθ hO hs
  have hks1 : (k : ℂ) * s ≠ 1 := mul_ne_one_of_ne_inv hk hsk
  have hks1' : (k : ℂ) * s - 1 ≠ 0 := sub_ne_zero.mpr hks1
  have hζ1 : riemannZeta₁ ((k : ℂ) * s) = ((k : ℂ) * s - 1) * riemannZeta ((k : ℂ) * s) := by
    rw [riemannZeta_eq_inv_sub_mul hks1]; field_simp [hks1']
  rw [hζ1, mul_assoc] at h
  exact mul_left_cancel₀ hks1' h

/-- Analytic continuation of `kFreeZetaRatioExt k s` as pole plus Mellin integral of $f_k$,
valid for $\Re(s) > \theta$, $s \ne 1$, and either $s = 1/k$ or $\zeta(ks) \ne 0$. -/
theorem kFreeZetaRatioExt_eq_pole_add_integral_of_isBigO {k : ℕ} (hk : 2 ≤ k) {θ : ℝ}
    (hθ : θ < 1) (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ)
    {s : ℂ} (hs : θ < s.re) (hs1 : s ≠ 1)
    (hζks : s = 1 / (k : ℂ) ∨ riemannZeta ((k : ℂ) * s) ≠ 0) :
    kFreeZetaRatioExt k s =
      1 / (riemannZeta (k : ℂ) * (s - 1)) + 1 / riemannZeta (k : ℂ) +
        s * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ) := by
  have hζk : riemannZeta (k : ℂ) ≠ 0 := riemannZeta_natCast_ne_zero' hk
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  by_cases hsk : s = 1 / (k : ℂ)
  · subst hsk
    have h := mul_riemannZeta₁_eq_riemannZeta₁_mul_continuation_of_isBigO hk hθ hO hs
    have hk0 : (k : ℂ) ≠ 0 := natCast_ne_zero_of_two_le hk
    rw [mul_one_div_cancel hk0, sub_self, zero_mul, riemannZeta₁_one, one_mul] at h
    rw [kFreeZetaRatioExt_inv]
    have h0 : (1 / (k : ℂ) - 1) *
        (1 / (riemannZeta (k : ℂ) * (1 / (k : ℂ) - 1)) + 1 / riemannZeta (k : ℂ) +
          (1 / (k : ℂ)) * ∫ t in Set.Ioi (1 : ℝ),
            (t : ℂ) ^ (-(1 / (k : ℂ)) - 1) * (Nat.powerFreeError k t : ℂ)) = 0 := by
      have hrw : (1 / (k : ℂ) - 1) *
          (1 / (riemannZeta (k : ℂ) * (1 / (k : ℂ) - 1)) + 1 / riemannZeta (k : ℂ) +
            (1 / (k : ℂ)) * ∫ t in Set.Ioi (1 : ℝ),
              (t : ℂ) ^ (-(1 / (k : ℂ)) - 1) * (Nat.powerFreeError k t : ℂ)) =
          1 / riemannZeta (k : ℂ) +
            (1 / (k : ℂ) - 1) * (1 / riemannZeta (k : ℂ) +
              (1 / (k : ℂ)) * ∫ t in Set.Ioi (1 : ℝ),
                (t : ℂ) ^ (-(1 / (k : ℂ)) - 1) * (Nat.powerFreeError k t : ℂ)) := by
        rw [add_assoc, mul_add]
        congr 1
        rw [mul_one_div, mul_comm (riemannZeta (k : ℂ)), div_mul_eq_div_div, div_self hs1']
      rw [hrw, ← h]
    exact ((mul_eq_zero.mp h0).resolve_left hs1').symm
  · have hne : riemannZeta ((k : ℂ) * s) ≠ 0 := hζks.resolve_left hsk
    have h := riemannZeta₁_eq_mul_continuation_of_isBigO hk hθ hO hs hsk
    rw [kFreeZetaRatioExt_of_ne_inv hsk, kFreeZetaRatio_def, riemannZeta_eq_inv_sub_mul hs1, h,
      mul_comm (s - 1)⁻¹, mul_assoc, mul_div_cancel_left₀ _ hne, add_mul,
      mul_comm (s - 1), mul_assoc, mul_inv_cancel₀ hs1', mul_one, ← add_assoc]
    congr 2
    rw [one_div, one_div, mul_inv]

end Papers.arxiv_2603_22775
