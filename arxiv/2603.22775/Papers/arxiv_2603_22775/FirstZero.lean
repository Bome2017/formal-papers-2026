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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2603_22775.DirichletLimits

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Positivity

/-!
# Section 4: First Zero Asymptotics and Limit Formulas for $\zeta(1/k)$

This module formalizes Section 4 of Kawalec (arXiv:2603.22775), covering:
- Nontrivial zeros of $\zeta(s)$ in the half-plane $\Re(s) > 1/(2k)$ under
  `Nat.PowerFreeErrorConjecture k` (line 555);
- Unconditional asymptotic at the removable zero $s = 1/k$ (Eq. (52)) and the repaired
  unconditional extraction of $1/\zeta(k)$ (Eq. (53));
- Unconditional analyticity and first-order Taylor expansion of $\zeta(s)/\zeta(ks)$ about
  $s = 1/k$ (Eq. (54));
- Limit representations of $\zeta(1/k)$ obtained by differentiating the analytic continuation
  identity at $s = 1/k$ (Eqs. (55)–(56)), both under a general error bound $f_k(t) = O(t^\theta)$
  with $\theta < 1/k$ and specialized to `Nat.PowerFreeErrorConjecture k`;
- Explicit special cases $k = 2, 3, 4, 5$ (Eqs. (57)–(60)).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_22775

open Filter Topology MeasureTheory PaperLib
open scoped Asymptotics

/-! ### Local arithmetic and analytic helpers -/

private lemma natCast_ne_zero {k : ℕ} (hk : 2 ≤ k) : (k : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by omega)

private lemma natCast_real_pos {k : ℕ} (hk : 2 ≤ k) : (0 : ℝ) < (k : ℝ) := by
  exact_mod_cast (by omega : 0 < k)

private lemma natCast_real_sub_one_pos {k : ℕ} (hk : 2 ≤ k) : (0 : ℝ) < (k : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private lemma natCast_sub_one_ne_zero {k : ℕ} (hk : 2 ≤ k) : (k : ℂ) - 1 ≠ 0 := by
  have : (0 : ℝ) < (k : ℝ) - 1 := natCast_real_sub_one_pos hk
  exact_mod_cast this.ne'

private lemma inv_natCast_ne_one {k : ℕ} (hk : 2 ≤ k) : (1 : ℂ) / (k : ℂ) ≠ 1 := by
  intro h
  have hk0 : (k : ℂ) ≠ 0 := natCast_ne_zero hk
  have h1 : (1 : ℂ) = (k : ℂ) := by
    have := congrArg (· * (k : ℂ)) h
    rwa [div_mul_cancel₀ _ hk0, one_mul] at this
  have hre := congrArg Complex.re h1
  rw [Complex.one_re, Complex.natCast_re] at hre
  have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private lemma inv_natCast_re (k : ℕ) : ((1 : ℂ) / (k : ℂ)).re = (1 : ℝ) / (k : ℝ) := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma inv_natCast_lt_one {k : ℕ} (hk : 2 ≤ k) : (1 : ℝ) / (k : ℝ) < 1 := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact (div_lt_one (by linarith)).mpr (by linarith)

private lemma riemannZeta_natCast_ne_zero {k : ℕ} (hk : 2 ≤ k) : riemannZeta (k : ℂ) ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re
    (by rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < k))

private lemma riemannZeta_natCast_re_pos {k : ℕ} (hk : 2 ≤ k) : 0 < (riemannZeta (k : ℂ)).re :=
  zero_lt_one.trans (Nat.riemannZeta_natCast_re_gt_one hk)

private lemma ofReal_kFreePartialDirichlet_inv (k : ℕ) (x : ℝ) :
    ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.powerFreeInd k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k) : ℝ) : ℂ) =
      kFreePartialDirichlet k (1 / (k : ℂ)) x := by
  rw [kFreePartialDirichlet_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  simp

private lemma ofReal_mainTerm_inv {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    (((k : ℝ) / (((k : ℝ) - 1) * (riemannZeta (k : ℂ)).re) *
      x ^ (1 - (1 : ℝ) / k) : ℝ) : ℂ) =
      (x : ℂ) ^ (1 - 1 / (k : ℂ)) / (riemannZeta (k : ℂ) * (1 - 1 / (k : ℂ))) := by
  have hk0 : (k : ℂ) ≠ 0 := natCast_ne_zero hk
  have hk1 : (k : ℂ) - 1 ≠ 0 := natCast_sub_one_ne_zero hk
  have hζ : riemannZeta (k : ℂ) ≠ 0 := riemannZeta_natCast_ne_zero hk
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_one, ← Nat.riemannZeta_natCast_eq_ofReal_re hk,
    Complex.ofReal_cpow hx]
  push_cast
  field_simp [hk0, hk1, hζ]

private lemma powerFreeErrorConjecture_isBigO_three_quarters {k : ℕ} (hk : 2 ≤ k)
    (hC : Nat.PowerFreeErrorConjecture k) :
    Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ ((3 : ℝ) / (4 * k)) := by
  have hkpos : (0 : ℝ) < k := natCast_real_pos hk
  have hε : (0 : ℝ) < 1 / (4 * (k : ℝ)) := by positivity
  have hO := Nat.powerFreeErrorConjecture_iff.mp hC (1 / (4 * (k : ℝ))) hε
  have hexp : (1 : ℝ) / (2 * k) + 1 / (4 * k) = 3 / (4 * k) := by
    field_simp [hkpos.ne']
    ring
  simpa only [hexp] using hO

/-! ### Nontrivial zeros remark (Section 4, line 555) -/

/-- Section 4 (line 555): at any zero $s \ne 1$ of $\zeta(s)$ with $\Re(s) > 1/(2k)$, under
`Nat.PowerFreeErrorConjecture k`, the regularized $k$-free partial Dirichlet sum tends to $0$. -/
theorem tendsto_kFreePartialDirichlet_sub_zero_of_riemannZeta_eq_zero {k : ℕ} (hk : 2 ≤ k)
    (hC : Nat.PowerFreeErrorConjecture k) {s : ℂ} (hs : (1 : ℝ) / (2 * k) < s.re)
    (hs1 : s ≠ 1) (hζ : riemannZeta s = 0) :
    Tendsto (fun x : ℝ ↦ kFreePartialDirichlet k s x -
      (x : ℂ) ^ (1 - s) / (riemannZeta (k : ℂ) * (1 - s))) atTop (𝓝 0) := by
  have hlim := tendsto_kFreePartialDirichlet_sub_of_powerFreeErrorConjecture hk hC hs hs1
  have hzero : kFreeZetaRatioExt k s = 0 := by
    rw [kFreeZetaRatioExt_eq_mul_inv_riemannZeta₁ hk s, hζ, zero_mul, zero_mul]
  rwa [hzero] at hlim

/-! ### Eqs. (52)–(53): Unconditional asymptotic at $s = 1/k$ and repaired extraction -/

/-- Section 4, Eq. (52) (unconditional): for every $k \ge 2$,
$\sum_{n \le x} \mu^{(k)}(n)/n^{1/k} \sim \frac{k}{(k - 1)\zeta(k)} x^{1 - 1/k}$
as $x \to \infty$. -/
theorem isEquivalent_kFreePartialDirichlet_inv {k : ℕ} (hk : 2 ≤ k) :
    (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.powerFreeInd k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k)) ~[atTop]
    (fun x : ℝ ↦ (k : ℝ) / (((k : ℝ) - 1) * (riemannZeta (k : ℂ)).re) *
      x ^ (1 - (1 : ℝ) / k)) := by
  set S : ℝ → ℝ := fun x ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    (ArithmeticFunction.powerFreeInd k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k)
  set c : ℝ := (k : ℝ) / (((k : ℝ) - 1) * (riemannZeta (k : ℂ)).re)
  set M : ℝ → ℝ := fun x ↦ c * x ^ (1 - (1 : ℝ) / k)
  have hkpos : (0 : ℝ) < k := natCast_real_pos hk
  have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := natCast_real_sub_one_pos hk
  have hζpos : 0 < (riemannZeta (k : ℂ)).re := riemannZeta_natCast_re_pos hk
  have hcpos : 0 < c := by positivity
  have hα : (0 : ℝ) < 1 - (1 : ℝ) / k := sub_pos.mpr (inv_natCast_lt_one hk)
  set C : ℝ := 1 + (k : ℝ) / ((k : ℝ) - 1)
  have hCnn : 0 ≤ C := by positivity
  set A : ℝ := ‖1 / (riemannZeta (k : ℂ) * (1 / (k : ℂ) - 1)) + 1 / riemannZeta (k : ℂ)‖
  have hdiff_bound : ∀ x : ℝ, 1 ≤ x → |S x - M x| ≤ A + C + (C / k) * Real.log x := by
    intro x hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    have hEq := kFreePartialDirichlet_sub_main_eq hk (inv_natCast_ne_one hk) hx
    have hcast : ((S x - M x : ℝ) : ℂ) =
        kFreePartialDirichlet k (1 / (k : ℂ)) x -
          (x : ℂ) ^ (1 - 1 / (k : ℂ)) / (riemannZeta (k : ℂ) * (1 - 1 / (k : ℂ))) := by
      rw [Complex.ofReal_sub, ofReal_kFreePartialDirichlet_inv, ofReal_mainTerm_inv hk hxpos.le]
    have hnorm : |S x - M x| = ‖((S x - M x : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hcast, hEq]
    have hterm3 : ‖(Nat.powerFreeError k x : ℂ) / (x : ℂ) ^ (1 / (k : ℂ))‖ ≤ C := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hxpos, inv_natCast_re]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hxpos _)).mpr (Nat.abs_powerFreeError_le hk hx)
    have hterm4 : ‖(1 / (k : ℂ)) * ∫ t in (1 : ℝ)..x,
        (t : ℂ) ^ (-(1 / (k : ℂ)) - 1) * (Nat.powerFreeError k t : ℂ)‖ ≤
        (C / k) * Real.log x := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have hint_bound : ‖∫ t in (1 : ℝ)..x,
          (t : ℂ) ^ (-(1 / (k : ℂ)) - 1) * (Nat.powerFreeError k t : ℂ)‖ ≤
          ∫ t in (1 : ℝ)..x, C * t⁻¹ := by
        refine intervalIntegral.norm_integral_le_of_norm_le hx ?_ ?_
        · filter_upwards with t ht
          have ht1 : 1 ≤ t := ht.1.le
          have htpos : 0 < t := zero_lt_one.trans_le ht1
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos,
            Complex.norm_real, Real.norm_eq_abs]
          simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, inv_natCast_re]
          calc t ^ (-(1 / (k : ℝ)) - 1) * |Nat.powerFreeError k t|
              ≤ t ^ (-(1 / (k : ℝ)) - 1) * (C * t ^ ((1 : ℝ) / k)) :=
                mul_le_mul_of_nonneg_left (Nat.abs_powerFreeError_le hk ht1)
                  (Real.rpow_nonneg htpos.le _)
            _ = C * (t ^ (-(1 / (k : ℝ)) - 1) * t ^ ((1 : ℝ) / k)) := by ring
            _ = C * t ^ (-1 : ℝ) := by
                rw [← Real.rpow_add htpos, show -(1 / (k : ℝ)) - 1 + 1 / (k : ℝ) = -1 by ring]
            _ = C * t⁻¹ := by rw [Real.rpow_neg_one]
        · refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hx]
          exact continuousOn_const.mul
            (continuousOn_inv₀.mono fun t ht ↦ (zero_lt_one.trans_le ht.1).ne')
      have heval : ∫ t in (1 : ℝ)..x, C * t⁻¹ = C * Real.log x := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hxpos, div_one]
      calc (1 / (k : ℝ)) * ‖∫ t in (1 : ℝ)..x,
            (t : ℂ) ^ (-(1 / (k : ℂ)) - 1) * (Nat.powerFreeError k t : ℂ)‖
          ≤ (1 / (k : ℝ)) * (∫ t in (1 : ℝ)..x, C * t⁻¹) :=
            mul_le_mul_of_nonneg_left hint_bound (by positivity)
        _ = (C / k) * Real.log x := by rw [heval]; ring
    calc ‖1 / (riemannZeta (k : ℂ) * (1 / (k : ℂ) - 1)) + 1 / riemannZeta (k : ℂ) +
            (Nat.powerFreeError k x : ℂ) / (x : ℂ) ^ (1 / (k : ℂ)) +
            (1 / (k : ℂ)) * ∫ t in (1 : ℝ)..x,
              (t : ℂ) ^ (-(1 / (k : ℂ)) - 1) * (Nat.powerFreeError k t : ℂ)‖
        ≤ ‖1 / (riemannZeta (k : ℂ) * (1 / (k : ℂ) - 1)) + 1 / riemannZeta (k : ℂ)‖ +
            ‖(Nat.powerFreeError k x : ℂ) / (x : ℂ) ^ (1 / (k : ℂ))‖ +
            ‖(1 / (k : ℂ)) * ∫ t in (1 : ℝ)..x,
              (t : ℂ) ^ (-(1 / (k : ℂ)) - 1) * (Nat.powerFreeError k t : ℂ)‖ := by
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ A + C + (C / k) * Real.log x := by linarith
  have hratio_zero : Tendsto (fun x : ℝ ↦ (S x - M x) / M x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ ((A + C) / c) * x ^ (-(1 - (1 : ℝ) / k))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα).const_mul ((A + C) / c)
    have h2 : Tendsto (fun x : ℝ ↦ ((C / k) / c) * (Real.log x / x ^ (1 - (1 : ℝ) / k)))
        atTop (𝓝 0) := by
      have hlog := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
      simpa using hlog.const_mul ((C / k) / c)
    have hrhs : Tendsto (fun x : ℝ ↦ ((A + C) / c) * x ^ (-(1 - (1 : ℝ) / k)) +
        ((C / k) / c) * (Real.log x / x ^ (1 - (1 : ℝ) / k))) atTop (𝓝 0) := by
      simpa using h1.add h2
    refine squeeze_zero_norm' ?_ hrhs
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    have hMpos : 0 < M x := mul_pos hcpos (Real.rpow_pos_of_pos hxpos _)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hMpos]
    calc |S x - M x| / M x
        ≤ (A + C + (C / k) * Real.log x) / (c * x ^ (1 - (1 : ℝ) / k)) :=
          div_le_div_of_nonneg_right (hdiff_bound x hx) hMpos.le
      _ = ((A + C) / c) * x ^ (-(1 - (1 : ℝ) / k)) +
            ((C / k) / c) * (Real.log x / x ^ (1 - (1 : ℝ) / k)) := by
          rw [Real.rpow_neg hxpos.le]
          have hxp : x ^ (1 - (1 : ℝ) / k) ≠ 0 := (Real.rpow_pos_of_pos hxpos _).ne'
          field_simp [hcpos.ne', hxp]
  have hone : Tendsto (fun x : ℝ ↦ S x / M x) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hratio_zero
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hMne : M x ≠ 0 := (mul_pos hcpos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)).ne'
    field_simp [hMne]
    ring
  exact (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (mul_pos hcpos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)).ne')).mpr hone

/-- Section 4, repaired Eq. (53) (unconditional): restoring the missing minus sign in the
exponent of $x$ yields the limit $1/\zeta(k)$ for all $k \ge 2$. -/
theorem tendsto_eq53_repaired {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun x : ℝ ↦
      (1 - (1 : ℝ) / k) * x ^ (-(1 - (1 : ℝ) / k)) *
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (ArithmeticFunction.powerFreeInd k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k))
      atTop (𝓝 (1 / (riemannZeta (k : ℂ)).re)) := by
  have hkpos : (0 : ℝ) < k := natCast_real_pos hk
  have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := natCast_real_sub_one_pos hk
  have hζpos : 0 < (riemannZeta (k : ℂ)).re := riemannZeta_natCast_re_pos hk
  have heq := isEquivalent_kFreePartialDirichlet_inv hk
  have hdiv : Tendsto (fun x : ℝ ↦
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.powerFreeInd k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / k)) /
      ((k : ℝ) / (((k : ℝ) - 1) * (riemannZeta (k : ℂ)).re) * x ^ (1 - (1 : ℝ) / k)))
      atTop (𝓝 1) := by
    exact (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hxpos : 0 < x := zero_lt_one.trans_le hx
      exact (mul_pos (by positivity) (Real.rpow_pos_of_pos hxpos _)).ne')).mp heq
  have hscaled := hdiv.const_mul (1 / (riemannZeta (k : ℂ)).re)
  rw [mul_one] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hxp : x ^ (1 - (1 : ℝ) / k) ≠ 0 := (Real.rpow_pos_of_pos hxpos _).ne'
  rw [Real.rpow_neg hxpos.le]
  field_simp [hkpos.ne', hk1pos.ne', hζpos.ne', hxp]

/-! ### Eq. (54): Analyticity and Taylor expansion at $s = 1/k$ -/

/-- Section 4, Eq. (54) (analyticity): for $k \ge 2$, the extended zeta ratio
`kFreeZetaRatioExt k` is complex analytic at the removable zero $s = 1/k$. -/
theorem analyticAt_kFreeZetaRatioExt_inv {k : ℕ} (hk : 2 ≤ k) :
    AnalyticAt ℂ (kFreeZetaRatioExt k) (1 / (k : ℂ)) := by
  have hk0 : (k : ℂ) ≠ 0 := natCast_ne_zero hk
  have hfun : kFreeZetaRatioExt k =
      fun s : ℂ ↦ riemannZeta s * ((k : ℂ) * s - 1) * (riemannZeta₁ ((k : ℂ) * s))⁻¹ :=
    funext (kFreeZetaRatioExt_eq_mul_inv_riemannZeta₁ hk)
  rw [hfun]
  have hζ : AnalyticAt ℂ riemannZeta (1 / (k : ℂ)) := by
    have hdiff : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz ↦
      (differentiableAt_riemannZeta hz).differentiableWithinAt
    exact hdiff.analyticAt (isOpen_compl_singleton.mem_nhds (inv_natCast_ne_one hk))
  have hlin : AnalyticAt ℂ (fun s : ℂ ↦ (k : ℂ) * s - 1) (1 / (k : ℂ)) :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  have hζ₁ : AnalyticAt ℂ (fun s : ℂ ↦ riemannZeta₁ ((k : ℂ) * s)) (1 / (k : ℂ)) := by
    have h1 : AnalyticAt ℂ riemannZeta₁ ((k : ℂ) * (1 / (k : ℂ))) :=
      differentiable_riemannZeta₁.analyticAt _
    exact h1.comp (analyticAt_const.mul analyticAt_id)
  have hval : riemannZeta₁ ((k : ℂ) * (1 / (k : ℂ))) ≠ 0 := by
    rw [mul_one_div_cancel hk0, riemannZeta₁_one]
    exact one_ne_zero
  exact (hζ.mul hlin).mul (hζ₁.inv hval)

/-- Section 4, Eq. (54) (Taylor expansion): about $s = 1/k$,
$\zeta(s)/\zeta(ks) = k \zeta(1/k)(s - 1/k) + O((s - 1/k)^2)$. -/
theorem kFreeZetaRatioExt_taylor_inv_isBigO {k : ℕ} (hk : 2 ≤ k) :
    (fun s : ℂ ↦
      kFreeZetaRatioExt k s -
        (k : ℂ) * riemannZeta (1 / (k : ℂ)) * (s - 1 / (k : ℂ))) =O[𝓝 (1 / (k : ℂ))]
      fun s : ℂ ↦ (s - 1 / (k : ℂ)) ^ 2 := by
  set z₀ : ℂ := 1 / (k : ℂ)
  set c : ℂ := (k : ℂ) * riemannZeta z₀
  set g : ℂ → ℂ := fun s ↦ kFreeZetaRatioExt k s - c * (s - z₀)
  have hg_an : AnalyticAt ℂ g z₀ :=
    (analyticAt_kFreeZetaRatioExt_inv hk).sub
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  have hg0 : g z₀ = 0 := by
    simp only [g, z₀, kFreeZetaRatioExt_inv, sub_self, mul_zero]
  have hgd : HasDerivAt g 0 z₀ := by
    have h1 := hasDerivAt_kFreeZetaRatioExt_inv hk
    have h2 : HasDerivAt (fun s : ℂ ↦ c * (s - z₀)) c z₀ := by
      simpa using ((hasDerivAt_id z₀).sub_const z₀).const_mul c
    have hsub : HasDerivAt g (c - c) z₀ := h1.fun_sub h2
    rwa [sub_self] at hsub
  have hd1_an : AnalyticAt ℂ (dslope g z₀) z₀ := hg_an.dslope z₀
  have hd1_0 : dslope g z₀ z₀ = 0 := by
    rw [dslope_same, hgd.deriv]
  have hd2_cont : ContinuousAt (dslope (dslope g z₀) z₀) z₀ :=
    (hd1_an.dslope z₀).continuousAt
  have hO1 : (dslope (dslope g z₀) z₀) =O[𝓝 z₀] (fun _ : ℂ ↦ (1 : ℂ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖dslope (dslope g z₀) z₀ z₀‖ + 1, ?_⟩
    filter_upwards [hd2_cont.norm.eventually (gt_mem_nhds (lt_add_one _))] with s hs
    simpa using hs.le
  have hEq : ∀ s : ℂ, g s = (s - z₀) ^ 2 * dslope (dslope g z₀) z₀ s := by
    intro s
    have h1 : (s - z₀) • dslope g z₀ s = g s := by
      simpa only [hg0, sub_zero] using sub_smul_dslope g z₀ s
    have h2 : (s - z₀) • dslope (dslope g z₀) z₀ s = dslope g z₀ s := by
      simpa only [hd1_0, sub_zero] using sub_smul_dslope (dslope g z₀) z₀ s
    rw [← h1, ← h2]
    simp only [smul_eq_mul]
    ring
  have hmul := (Asymptotics.isBigO_refl (fun s : ℂ ↦ (s - z₀) ^ 2) (𝓝 z₀)).mul hO1
  simpa only [mul_one, ← hEq] using hmul

/-! ### Eqs. (55)–(56): Limit formulas for $\zeta(1/k)$ -/

private lemma eventually_eq_partial_sub_integral_nhds_inv {k : ℕ} (hk : 2 ≤ k) {θ : ℝ}
    (hθ : θ < (1 : ℝ) / k) (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ)
    {x : ℝ} (hx : 1 ≤ x) :
    (kFreeZetaRatioExt k) =ᶠ[𝓝 (1 / (k : ℂ))]
      (fun s : ℂ ↦
        kFreePartialDirichlet k s x - (x : ℂ) ^ (1 - s) / (riemannZeta (k : ℂ) * (1 - s)) -
          (Nat.powerFreeError k x : ℂ) / (x : ℂ) ^ s +
          s * ∫ t in Set.Ioi x, (t : ℂ) ^ (-s - 1) * (Nat.powerFreeError k t : ℂ)) := by
  have hk0 : (k : ℂ) ≠ 0 := natCast_ne_zero hk
  have hθ1 : θ < 1 := hθ.trans (inv_natCast_lt_one hk)
  have hre_nhds : ∀ᶠ s : ℂ in 𝓝 (1 / (k : ℂ)), θ < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by change θ < ((1 : ℂ) / (k : ℂ)).re; rwa [inv_natCast_re])
  have hne1_nhds : ∀ᶠ s : ℂ in 𝓝 (1 / (k : ℂ)), s ≠ 1 :=
    isOpen_ne.mem_nhds (inv_natCast_ne_one hk)
  have hζ₁_nhds : ∀ᶠ s : ℂ in 𝓝 (1 / (k : ℂ)), riemannZeta₁ ((k : ℂ) * s) ≠ 0 := by
    have hcont : Continuous (fun s : ℂ ↦ riemannZeta₁ ((k : ℂ) * s)) :=
      differentiable_riemannZeta₁.continuous.comp (continuous_const.mul continuous_id)
    refine (hcont.isOpen_preimage {0}ᶜ isOpen_compl_singleton).mem_nhds ?_
    change riemannZeta₁ ((k : ℂ) * (1 / (k : ℂ))) ≠ 0
    rw [mul_one_div_cancel hk0, riemannZeta₁_one]
    exact one_ne_zero
  filter_upwards [hre_nhds, hne1_nhds, hζ₁_nhds] with s hre hs1 hζ₁
  have hζks : s = 1 / (k : ℂ) ∨ riemannZeta ((k : ℂ) * s) ≠ 0 := by
    by_cases hsk : s = 1 / (k : ℂ)
    · exact Or.inl hsk
    · right
      intro hzero
      have hks1 : (k : ℂ) * s ≠ 1 := by
        intro h1
        apply hsk
        exact eq_div_of_mul_eq hk0 (by rwa [mul_comm])
      have hrel := inv_riemannZeta_eq_sub_mul_of_ne_one hks1
      rw [hzero, inv_zero] at hrel
      exact mul_ne_zero (sub_ne_zero.mpr hks1) (inv_ne_zero hζ₁) hrel.symm
  exact kFreeZetaRatioExt_eq_partial_sub_integral_of_isBigO hk hθ1 hO hre hs1 hζks hx

private lemma hasDerivAt_ofReal_cpow_neg_var {a : ℝ} (ha : 0 < a) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (a : ℂ) ^ (-z)) (-(Real.log a : ℂ) * (a : ℂ) ^ (-s)) s := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hcomp := ((hasDerivAt_id' s).fun_neg).const_cpow (Or.inl ha0)
  convert hcomp using 1
  rw [Complex.ofReal_log ha.le]
  ring

private lemma hasDerivAt_kFreePartialDirichlet (k : ℕ) (x : ℝ) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ kFreePartialDirichlet k z x)
      (-(∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.powerFreeInd k n : ℂ) * (Real.log n : ℂ) / (n : ℂ) ^ s)) s := by
  have hfun : (fun z : ℂ ↦ kFreePartialDirichlet k z x) =
      fun z : ℂ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.powerFreeInd k n : ℂ) * (n : ℂ) ^ (-z) := by
    ext z
    rw [kFreePartialDirichlet_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.cpow_neg, div_eq_mul_inv]
  rw [hfun]
  have hsum : HasDerivAt (fun z : ℂ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.powerFreeInd k n : ℂ) * (n : ℂ) ^ (-z))
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.powerFreeInd k n : ℂ) * (-(Real.log n : ℂ) * (n : ℂ) ^ (-s))) s := by
    refine HasDerivAt.fun_sum fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (by omega : 0 < n)
    have hd := (hasDerivAt_ofReal_cpow_neg_var hn_pos s).const_mul
      (ArithmeticFunction.powerFreeInd k n : ℂ)
    simpa only [Complex.ofReal_natCast] using hd
  convert hsum using 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.cpow_neg, div_eq_mul_inv]
  ring

private lemma hasDerivAt_mainTerm_inv {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ (1 - z) / (riemannZeta (k : ℂ) * (1 - z)))
      ((k : ℂ) / (riemannZeta (k : ℂ) * ((k : ℂ) - 1)) * (x : ℂ) ^ (1 - 1 / (k : ℂ)) *
        ((k : ℂ) / ((k : ℂ) - 1) - (Real.log x : ℂ)))
      (1 / (k : ℂ)) := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have hk0 : (k : ℂ) ≠ 0 := natCast_ne_zero hk
  have hk1 : (k : ℂ) - 1 ≠ 0 := natCast_sub_one_ne_zero hk
  have hζ : riemannZeta (k : ℂ) ≠ 0 := riemannZeta_natCast_ne_zero hk
  have h1s : (1 : ℂ) - 1 / (k : ℂ) ≠ 0 := sub_ne_zero.mpr (inv_natCast_ne_one hk).symm
  have hu : HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ (1 - z))
      (-(Real.log x : ℂ) * (x : ℂ) ^ (1 - 1 / (k : ℂ))) (1 / (k : ℂ)) := by
    have hcp := ((hasDerivAt_id' (1 / (k : ℂ))).const_sub (1 : ℂ)).const_cpow (Or.inl hx0)
    convert hcp using 1
    rw [Complex.ofReal_log hxpos.le]
    ring
  have hv : HasDerivAt (fun z : ℂ ↦ riemannZeta (k : ℂ) * (1 - z))
      (-riemannZeta (k : ℂ)) (1 / (k : ℂ)) := by
    have h := ((hasDerivAt_id (1 / (k : ℂ))).const_sub (1 : ℂ)).const_mul (riemannZeta (k : ℂ))
    simpa using h
  have hq := hu.div hv (mul_ne_zero hζ h1s)
  convert hq using 1
  field_simp [hk0, hk1, hζ, h1s]
  ring

private lemma tendsto_error_log_div_cpow_zero {k : ℕ} {θ : ℝ}
    (hθ : θ < (1 : ℝ) / k) (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ) :
    Tendsto (fun x : ℝ ↦
      (Nat.powerFreeError k x : ℂ) * (Real.log x : ℂ) / (x : ℂ) ^ (1 / (k : ℂ)))
      atTop (𝓝 0) := by
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  have hα : (0 : ℝ) < 1 / (k : ℝ) - θ := sub_pos.mpr hθ
  have hlog := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  have hrhs : Tendsto (fun x : ℝ ↦ C * (Real.log x / x ^ (1 / (k : ℝ) - θ))) atTop (𝓝 0) := by
    simpa using hlog.const_mul C
  refine squeeze_zero_norm' ?_ hrhs
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with x hxC hx1
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, inv_natCast_re,
    abs_of_nonneg (Real.log_nonneg hx1)]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le θ)] at hxC
  calc |Nat.powerFreeError k x| * Real.log x / x ^ ((1 : ℝ) / k)
      ≤ (C * x ^ θ) * Real.log x / x ^ ((1 : ℝ) / k) := by
        gcongr
        exact Real.log_nonneg hx1
    _ = C * (Real.log x / x ^ (1 / (k : ℝ) - θ)) := by
        rw [Real.rpow_sub hxpos]
        have hxp1 : x ^ ((1 : ℝ) / k) ≠ 0 := (Real.rpow_pos_of_pos hxpos _).ne'
        have hxp2 : x ^ θ ≠ 0 := (Real.rpow_pos_of_pos hxpos _).ne'
        field_simp [hxp1, hxp2]

private lemma tendsto_integral_Ioi_powerFreeError_zero {k : ℕ} {θ : ℝ}
    (hθ : θ < (1 : ℝ) / k) (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ) :
    Tendsto (fun x : ℝ ↦
      ∫ t in Set.Ioi x, (t : ℂ) ^ (-(1 / (k : ℂ)) - 1) * (Nat.powerFreeError k t : ℂ))
      atTop (𝓝 0) := by
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [eventually_atTop] at hC
  obtain ⟨x₀, hx₀⟩ := hC
  have hα : (0 : ℝ) < 1 / (k : ℝ) - θ := sub_pos.mpr hθ
  have hrhs : Tendsto (fun x : ℝ ↦ (C / (1 / (k : ℝ) - θ)) * x ^ (-(1 / (k : ℝ) - θ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hα).const_mul (C / (1 / (k : ℝ) - θ))
  refine squeeze_zero_norm' ?_ hrhs
  filter_upwards [eventually_ge_atTop (max 1 x₀)] with x hx
  have hx1 : 1 ≤ x := (le_max_left 1 x₀).trans hx
  have hx0 : x₀ ≤ x := (le_max_right 1 x₀).trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  have hdom : IntegrableOn (fun t : ℝ ↦ C * t ^ (θ - 1 / (k : ℝ) - 1)) (Set.Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hxpos).const_mul C
  have hle : ‖∫ t in Set.Ioi x,
      (t : ℂ) ^ (-(1 / (k : ℂ)) - 1) * (Nat.powerFreeError k t : ℂ)‖ ≤
      ∫ t in Set.Ioi x, C * t ^ (θ - 1 / (k : ℝ) - 1) := by
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := hxpos.trans ht
    have htC := hx₀ t (hx0.trans ht.le)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg htpos.le θ)] at htC
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos, Complex.norm_real, Real.norm_eq_abs]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, inv_natCast_re]
    calc t ^ (-(1 / (k : ℝ)) - 1) * |Nat.powerFreeError k t|
        ≤ t ^ (-(1 / (k : ℝ)) - 1) * (C * t ^ θ) :=
          mul_le_mul_of_nonneg_left htC (Real.rpow_nonneg htpos.le _)
      _ = C * (t ^ (-(1 / (k : ℝ)) - 1) * t ^ θ) := by ring
      _ = C * t ^ (θ - 1 / (k : ℝ) - 1) := by
          rw [← Real.rpow_add htpos, show -(1 / (k : ℝ)) - 1 + θ = θ - 1 / (k : ℝ) - 1 by ring]
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hxpos]
  have h1 : θ - 1 / (k : ℝ) - 1 + 1 = -(1 / (k : ℝ) - θ) := by ring
  rw [h1]
  have hdiff : 1 / (k : ℝ) - θ ≠ 0 := hα.ne'
  field_simp [hdiff]

private lemma tendsto_integral_Ioi_log_powerFreeError_zero {k : ℕ} {θ : ℝ}
    (hθ : θ < (1 : ℝ) / k) (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ) :
    Tendsto (fun x : ℝ ↦
      ∫ t in Set.Ioi x,
        (Real.log t : ℂ) * (t : ℂ) ^ (-(1 / (k : ℂ)) - 1) * (Nat.powerFreeError k t : ℂ))
      atTop (𝓝 0) := by
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [eventually_atTop] at hC
  obtain ⟨x₀, hx₀⟩ := hC
  set δ : ℝ := (1 / (k : ℝ) - θ) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hCnn : 0 ≤ C := by
    have h0 := hx₀ (max 1 x₀) (le_max_right 1 x₀)
    have hpos : 0 < (max 1 x₀) ^ θ :=
      Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left 1 x₀)) θ
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hpos.le] at h0
    nlinarith [abs_nonneg (Nat.powerFreeError k (max 1 x₀))]
  have hrhs : Tendsto (fun x : ℝ ↦ ((δ⁻¹ * C) / δ) * x ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul ((δ⁻¹ * C) / δ)
  refine squeeze_zero_norm' ?_ hrhs
  filter_upwards [eventually_ge_atTop (max 1 x₀)] with x hx
  have hx1 : 1 ≤ x := (le_max_left 1 x₀).trans hx
  have hx0 : x₀ ≤ x := (le_max_right 1 x₀).trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  have hdom : IntegrableOn (fun t : ℝ ↦ (δ⁻¹ * C) * t ^ (-δ - 1)) (Set.Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hxpos).const_mul (δ⁻¹ * C)
  have hle : ‖∫ t in Set.Ioi x,
      (Real.log t : ℂ) * (t : ℂ) ^ (-(1 / (k : ℂ)) - 1) * (Nat.powerFreeError k t : ℂ)‖ ≤
      ∫ t in Set.Ioi x, (δ⁻¹ * C) * t ^ (-δ - 1) := by
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := hx1.trans ht.le
    have htpos : 0 < t := zero_lt_one.trans_le ht1
    have htC := hx₀ t (hx0.trans ht.le)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg htpos.le θ)] at htC
    have hlog_le : Real.log t ≤ δ⁻¹ * t ^ δ := by
      have h1 : Real.log (t ^ δ) ≤ t ^ δ :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos htpos δ)).trans (by linarith)
      rw [Real.log_rpow htpos] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] at h2
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos htpos,
      abs_of_nonneg (Real.log_nonneg ht1)]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, inv_natCast_re]
    calc Real.log t * t ^ (-(1 / (k : ℝ)) - 1) * |Nat.powerFreeError k t|
        ≤ (δ⁻¹ * t ^ δ) * t ^ (-(1 / (k : ℝ)) - 1) * (C * t ^ θ) := by
          gcongr
      _ = (δ⁻¹ * C) * (t ^ δ * t ^ (-(1 / (k : ℝ)) - 1) * t ^ θ) := by ring
      _ = (δ⁻¹ * C) * t ^ (-δ - 1) := by
          rw [← Real.rpow_add htpos, ← Real.rpow_add htpos]
          congr 2
          ring
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hxpos]
  have h1 : -δ - 1 + 1 = -δ := by ring
  rw [h1]
  field_simp [hδ.ne']

/-- Section 4, Eq. (55) (complex-valued form under a general counting error bound
$f_k(t) = O(t^\theta)$ with $\theta < 1/k$). -/
theorem tendsto_zeta_inv_type1_complex_of_isBigO {k : ℕ} (hk : 2 ≤ k) {θ : ℝ}
    (hθ : θ < (1 : ℝ) / k) (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ) :
    Tendsto (fun x : ℝ ↦
      -(1 / (k : ℂ)) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd k n : ℂ) * (Real.log n : ℂ) /
              (n : ℂ) ^ (1 / (k : ℂ))) -
        1 / (riemannZeta (k : ℂ) * ((k : ℂ) - 1)) * (x : ℂ) ^ (1 - 1 / (k : ℂ)) *
          ((k : ℂ) / ((k : ℂ) - 1) - (Real.log x : ℂ)))
      atTop (𝓝 (riemannZeta (1 / (k : ℂ)))) := by
  have hk0 : (k : ℂ) ≠ 0 := natCast_ne_zero hk
  have hrem1 := (tendsto_error_log_div_cpow_zero hθ hO).const_mul (1 / (k : ℂ))
  have hrem2 := (tendsto_integral_Ioi_powerFreeError_zero hθ hO).const_mul (1 / (k : ℂ))
  have hrem3 := (tendsto_integral_Ioi_log_powerFreeError_zero hθ hO).const_mul
    ((1 / (k : ℂ)) * (1 / (k : ℂ)))
  have hlim :=
    (((tendsto_const_nhds (x := riemannZeta (1 / (k : ℂ)))).sub hrem1).sub hrem2).add hrem3
  simp only [mul_zero, sub_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hsre : θ < ((1 : ℂ) / (k : ℂ)).re := by rwa [inv_natCast_re]
  have hL := hasDerivAt_kFreeZetaRatioExt_inv hk
  have h1 := hasDerivAt_kFreePartialDirichlet k x (1 / (k : ℂ))
  have h2 := hasDerivAt_mainTerm_inv hk hx
  have h3 : HasDerivAt (fun z : ℂ ↦ (Nat.powerFreeError k x : ℂ) / (x : ℂ) ^ z)
      (-((Nat.powerFreeError k x : ℂ) * (Real.log x : ℂ) / (x : ℂ) ^ (1 / (k : ℂ))))
      (1 / (k : ℂ)) := by
    have hfun : (fun z : ℂ ↦ (Nat.powerFreeError k x : ℂ) / (x : ℂ) ^ z) =
        fun z : ℂ ↦ (Nat.powerFreeError k x : ℂ) * (x : ℂ) ^ (-z) := by
      ext z; rw [Complex.cpow_neg, div_eq_mul_inv]
    rw [hfun]
    have hd := (hasDerivAt_ofReal_cpow_neg_var hxpos (1 / (k : ℂ))).const_mul
      (Nat.powerFreeError k x : ℂ)
    convert hd using 1
    rw [Complex.cpow_neg, div_eq_mul_inv]
    ring
  have h4 := (hasDerivAt_id (1 / (k : ℂ))).mul
    (hasDerivAt_integral_Ioi_powerFreeError_of_isBigO hxpos hO hsre)
  have hR := ((h1.sub h2).sub h3).add h4
  have hR' := hR.congr_of_eventuallyEq (eventually_eq_partial_sub_integral_nhds_inv hk hθ hO hx)
  have heq := hL.unique hR'
  have hdiv := congrArg ((1 / (k : ℂ)) * ·) heq
  simp only [one_mul, id_eq] at hdiv
  calc riemannZeta (1 / (k : ℂ)) -
        1 / (k : ℂ) *
          ((Nat.powerFreeError k x : ℂ) * (Real.log x : ℂ) / (x : ℂ) ^ (1 / (k : ℂ))) -
        1 / (k : ℂ) *
          (∫ t in Set.Ioi x, (t : ℂ) ^ (-(1 / (k : ℂ)) - 1) * (Nat.powerFreeError k t : ℂ)) +
        1 / (k : ℂ) * (1 / (k : ℂ)) *
          (∫ t in Set.Ioi x,
            (Real.log t : ℂ) * (t : ℂ) ^ (-(1 / (k : ℂ)) - 1) * (Nat.powerFreeError k t : ℂ))
      = -(1 / (k : ℂ)) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd k n : ℂ) * (Real.log n : ℂ) /
              (n : ℂ) ^ (1 / (k : ℂ))) -
        1 / (riemannZeta (k : ℂ) * ((k : ℂ) - 1)) * (x : ℂ) ^ (1 - 1 / (k : ℂ)) *
          ((k : ℂ) / ((k : ℂ) - 1) - (Real.log x : ℂ)) := by
        have hmul : (1 / (k : ℂ)) * ((k : ℂ) * riemannZeta (1 / (k : ℂ))) =
            riemannZeta (1 / (k : ℂ)) := by
          field_simp [hk0]
        rw [← hmul, hdiv]
        field_simp [hk0]
        ring

/-- Section 4, Eq. (55) (real-valued form under $f_k(t) = O(t^\theta)$, $\theta < 1/k$):
type-1 limit formula for $\zeta(1/k)$. -/
theorem tendsto_zeta_inv_type1_of_isBigO {k : ℕ} (hk : 2 ≤ k) {θ : ℝ}
    (hθ : θ < (1 : ℝ) / k) (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ) :
    Tendsto (fun x : ℝ ↦
      -(1 / (k : ℝ)) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd k n : ℝ) * Real.log n /
              (n : ℝ) ^ ((1 : ℝ) / k)) -
        1 / ((riemannZeta (k : ℂ)).re * ((k : ℝ) - 1)) * x ^ (1 - (1 : ℝ) / k) *
          ((k : ℝ) / ((k : ℝ) - 1) - Real.log x))
      atTop (𝓝 (riemannZeta (1 / (k : ℂ))).re) := by
  have hc := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_zeta_inv_type1_complex_of_isBigO hk hθ hO)
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  dsimp only [Function.comp_apply]
  have hcast :
      ((-(1 / (k : ℝ)) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd k n : ℝ) * Real.log n /
              (n : ℝ) ^ ((1 : ℝ) / k)) -
        1 / ((riemannZeta (k : ℂ)).re * ((k : ℝ) - 1)) * x ^ (1 - (1 : ℝ) / k) *
          ((k : ℝ) / ((k : ℝ) - 1) - Real.log x) : ℝ) : ℂ) =
      -(1 / (k : ℂ)) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd k n : ℂ) * (Real.log n : ℂ) /
              (n : ℂ) ^ (1 / (k : ℂ))) -
        1 / (riemannZeta (k : ℂ) * ((k : ℂ) - 1)) * (x : ℂ) ^ (1 - 1 / (k : ℂ)) *
          ((k : ℂ) / ((k : ℂ) - 1) - (Real.log x : ℂ)) := by
    push_cast
    rw [← Nat.riemannZeta_natCast_eq_ofReal_re hk, Complex.ofReal_cpow hxpos.le]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
      push_cast
      rfl
    · push_cast
      rfl
  rw [← hcast, Complex.ofReal_re]

/-- Section 4, Eq. (55) under `Nat.PowerFreeErrorConjecture k`: type-1 limit formula for
$\zeta(1/k)$. -/
theorem tendsto_zeta_inv_type1_of_powerFreeErrorConjecture {k : ℕ} (hk : 2 ≤ k)
    (hC : Nat.PowerFreeErrorConjecture k) :
    Tendsto (fun x : ℝ ↦
      -(1 / (k : ℝ)) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd k n : ℝ) * Real.log n /
              (n : ℝ) ^ ((1 : ℝ) / k)) -
        1 / ((riemannZeta (k : ℂ)).re * ((k : ℝ) - 1)) * x ^ (1 - (1 : ℝ) / k) *
          ((k : ℝ) / ((k : ℝ) - 1) - Real.log x))
      atTop (𝓝 (riemannZeta (1 / (k : ℂ))).re) := by
  have hkpos : (0 : ℝ) < k := natCast_real_pos hk
  have hθ : (3 : ℝ) / (4 * k) < (1 : ℝ) / k := by
    rw [div_lt_div_iff₀ (by positivity) hkpos]
    linarith
  exact tendsto_zeta_inv_type1_of_isBigO hk hθ
    (powerFreeErrorConjecture_isBigO_three_quarters hk hC)

/-- Section 4, Eq. (56) (complex-valued form under $f_k(t) = O(t^\theta)$, $\theta < 1/k$). -/
theorem tendsto_zeta_inv_type2_complex_of_isBigO {k : ℕ} (hk : 2 ≤ k) {θ : ℝ}
    (hθ : θ < (1 : ℝ) / k) (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ) :
    Tendsto (fun x : ℝ ↦
      -(1 / (k : ℂ)) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd k n : ℂ) *
              ((Real.log n : ℂ) + (k : ℂ) / ((k : ℂ) - 1)) /
              (n : ℂ) ^ (1 / (k : ℂ))) +
        1 / (riemannZeta (k : ℂ) * ((k : ℂ) - 1)) * (x : ℂ) ^ (1 - 1 / (k : ℂ)) *
          (Real.log x : ℂ))
      atTop (𝓝 (riemannZeta (1 / (k : ℂ)))) := by
  have hk0 : (k : ℂ) ≠ 0 := natCast_ne_zero hk
  have hk1 : (k : ℂ) - 1 ≠ 0 := natCast_sub_one_ne_zero hk
  have hζ : riemannZeta (k : ℂ) ≠ 0 := riemannZeta_natCast_ne_zero hk
  have h1 := tendsto_zeta_inv_type1_complex_of_isBigO hk hθ hO
  have h2_base : Tendsto (fun x : ℝ ↦ kFreePartialDirichlet k (1 / (k : ℂ)) x -
      (x : ℂ) ^ (1 - 1 / (k : ℂ)) / (riemannZeta (k : ℂ) * (1 - 1 / (k : ℂ))))
      atTop (𝓝 0) := by
    simpa only [kFreeZetaRatioExt_inv] using
      tendsto_kFreePartialDirichlet_sub_of_isBigO hk (hθ.trans (inv_natCast_lt_one hk)) hO
        (by rwa [inv_natCast_re]) (inv_natCast_ne_one hk) (Or.inl rfl)
  have h2 := h2_base.const_mul (-(1 / ((k : ℂ) - 1)))
  rw [mul_zero] at h2
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr fun x ↦ ?_
  rw [kFreePartialDirichlet_def]
  have hsplit : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.powerFreeInd k n : ℂ) *
        ((Real.log n : ℂ) + (k : ℂ) / ((k : ℂ) - 1)) / (n : ℂ) ^ (1 / (k : ℂ))) =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.powerFreeInd k n : ℂ) * (Real.log n : ℂ) / (n : ℂ) ^ (1 / (k : ℂ))) +
      ((k : ℂ) / ((k : ℂ) - 1)) *
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (ArithmeticFunction.powerFreeInd k n : ℂ) / (n : ℂ) ^ (1 / (k : ℂ))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hsplit]
  field_simp [hk0, hk1, hζ]
  ring

/-- Section 4, Eq. (56) (real-valued form under $f_k(t) = O(t^\theta)$, $\theta < 1/k$):
type-2 limit formula for $\zeta(1/k)$. -/
theorem tendsto_zeta_inv_type2_of_isBigO {k : ℕ} (hk : 2 ≤ k) {θ : ℝ}
    (hθ : θ < (1 : ℝ) / k) (hO : Nat.powerFreeError k =O[atTop] fun t : ℝ ↦ t ^ θ) :
    Tendsto (fun x : ℝ ↦
      -(1 / (k : ℝ)) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd k n : ℝ) *
              (Real.log n + (k : ℝ) / ((k : ℝ) - 1)) /
              (n : ℝ) ^ ((1 : ℝ) / k)) +
        1 / ((riemannZeta (k : ℂ)).re * ((k : ℝ) - 1)) * x ^ (1 - (1 : ℝ) / k) * Real.log x)
      atTop (𝓝 (riemannZeta (1 / (k : ℂ))).re) := by
  have hc := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_zeta_inv_type2_complex_of_isBigO hk hθ hO)
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  dsimp only [Function.comp_apply]
  have hcast :
      ((-(1 / (k : ℝ)) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd k n : ℝ) *
              (Real.log n + (k : ℝ) / ((k : ℝ) - 1)) /
              (n : ℝ) ^ ((1 : ℝ) / k)) +
        1 / ((riemannZeta (k : ℂ)).re * ((k : ℝ) - 1)) * x ^ (1 - (1 : ℝ) / k) * Real.log x : ℝ)
        : ℂ) =
      -(1 / (k : ℂ)) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd k n : ℂ) *
              ((Real.log n : ℂ) + (k : ℂ) / ((k : ℂ) - 1)) /
              (n : ℂ) ^ (1 / (k : ℂ))) +
        1 / (riemannZeta (k : ℂ) * ((k : ℂ) - 1)) * (x : ℂ) ^ (1 - 1 / (k : ℂ)) *
          (Real.log x : ℂ) := by
    push_cast
    rw [← Nat.riemannZeta_natCast_eq_ofReal_re hk, Complex.ofReal_cpow hxpos.le]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
      push_cast
      rfl
    · push_cast
      rfl
  rw [← hcast, Complex.ofReal_re]

/-- Section 4, Eq. (56) under `Nat.PowerFreeErrorConjecture k`: type-2 limit formula for
$\zeta(1/k)$. -/
theorem tendsto_zeta_inv_type2_of_powerFreeErrorConjecture {k : ℕ} (hk : 2 ≤ k)
    (hC : Nat.PowerFreeErrorConjecture k) :
    Tendsto (fun x : ℝ ↦
      -(1 / (k : ℝ)) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd k n : ℝ) *
              (Real.log n + (k : ℝ) / ((k : ℝ) - 1)) /
              (n : ℝ) ^ ((1 : ℝ) / k)) +
        1 / ((riemannZeta (k : ℂ)).re * ((k : ℝ) - 1)) * x ^ (1 - (1 : ℝ) / k) * Real.log x)
      atTop (𝓝 (riemannZeta (1 / (k : ℂ))).re) := by
  have hkpos : (0 : ℝ) < k := natCast_real_pos hk
  have hθ : (3 : ℝ) / (4 * k) < (1 : ℝ) / k := by
    rw [div_lt_div_iff₀ (by positivity) hkpos]
    linarith
  exact tendsto_zeta_inv_type2_of_isBigO hk hθ
    (powerFreeErrorConjecture_isBigO_three_quarters hk hC)

/-! ### Eqs. (57)–(60): Explicit special cases $k = 2, 3, 4, 5$ -/

/-- Section 4, Eq. (57): explicit limit formula for $\zeta(1/2)$ under
`Nat.PowerFreeErrorConjecture 2`. -/
theorem eq57_zeta_half (hC : Nat.PowerFreeErrorConjecture 2) :
    Tendsto (fun x : ℝ ↦
      -(1 / 2 : ℝ) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd 2 n : ℝ) * (Real.log n + 2) / Real.sqrt n) +
        (6 / Real.pi ^ 2) * Real.sqrt x * Real.log x)
      atTop (𝓝 (riemannZeta (1 / 2 : ℂ)).re) := by
  have h := tendsto_zeta_inv_type2_of_powerFreeErrorConjecture (k := 2) (by norm_num) hC
  have hζ2 : (riemannZeta (2 : ℂ)).re = Real.pi ^ 2 / 6 := by
    rw [riemannZeta_two]
    have hcast : ((Real.pi ^ 2 / 6 : ℝ) : ℂ) = (Real.pi : ℂ) ^ 2 / 6 := by push_cast; rfl
    rw [← hcast, Complex.ofReal_re]
  have h12 : (1 / ((2 : ℕ) : ℂ)) = (1 / 2 : ℂ) := by norm_num
  rw [h12] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have h2c : ((2 : ℕ) : ℂ) = 2 := by norm_num
  rw [h2, h2c, hζ2]
  have hcoeff1 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  have hcoeff2 : 1 / (Real.pi ^ 2 / 6 * (2 - 1)) = 6 / Real.pi ^ 2 := by
    field_simp [Real.pi_ne_zero]
    ring
  have hexp : 1 - (1 : ℝ) / 2 = 1 / 2 := by norm_num
  rw [hcoeff1, hcoeff2, hexp, ← Real.sqrt_eq_rpow]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Real.sqrt_eq_rpow]

/-- Section 4, Eq. (58): explicit limit formula for $\zeta(1/3)$ under
`Nat.PowerFreeErrorConjecture 3`. -/
theorem eq58_zeta_one_third (hC : Nat.PowerFreeErrorConjecture 3) :
    Tendsto (fun x : ℝ ↦
      -(1 / 3 : ℝ) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd 3 n : ℝ) * (Real.log n + 3 / 2) /
              (n : ℝ) ^ ((1 : ℝ) / 3)) +
        1 / (2 * (riemannZeta (3 : ℂ)).re) * x ^ ((2 : ℝ) / 3) * Real.log x)
      atTop (𝓝 (riemannZeta (1 / 3 : ℂ)).re) := by
  have h := tendsto_zeta_inv_type2_of_powerFreeErrorConjecture (k := 3) (by norm_num) hC
  have h13 : (1 / ((3 : ℕ) : ℂ)) = (1 / 3 : ℂ) := by norm_num
  rw [h13] at h
  refine h.congr fun x ↦ ?_
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have h3c : ((3 : ℕ) : ℂ) = 3 := by norm_num
  rw [h3, h3c]
  norm_num [mul_comm]

/-- Section 4, Eq. (59): explicit limit formula for $\zeta(1/4)$ under
`Nat.PowerFreeErrorConjecture 4` (with the exponent $1/4$ in place of the print typo $1/k$). -/
theorem eq59_zeta_one_fourth (hC : Nat.PowerFreeErrorConjecture 4) :
    Tendsto (fun x : ℝ ↦
      -(1 / 4 : ℝ) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd 4 n : ℝ) * (Real.log n + 4 / 3) /
              (n : ℝ) ^ ((1 : ℝ) / 4)) +
        1 / (3 * (riemannZeta (4 : ℂ)).re) * x ^ ((3 : ℝ) / 4) * Real.log x)
      atTop (𝓝 (riemannZeta (1 / 4 : ℂ)).re) := by
  have h := tendsto_zeta_inv_type2_of_powerFreeErrorConjecture (k := 4) (by norm_num) hC
  have h14 : (1 / ((4 : ℕ) : ℂ)) = (1 / 4 : ℂ) := by norm_num
  rw [h14] at h
  refine h.congr fun x ↦ ?_
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  have h4c : ((4 : ℕ) : ℂ) = 4 := by norm_num
  rw [h4, h4c]
  norm_num [mul_comm]

/-- Section 4, Eq. (60): explicit limit formula for $\zeta(1/5)$ under
`Nat.PowerFreeErrorConjecture 5`. -/
theorem eq60_zeta_one_fifth (hC : Nat.PowerFreeErrorConjecture 5) :
    Tendsto (fun x : ℝ ↦
      -(1 / 5 : ℝ) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.powerFreeInd 5 n : ℝ) * (Real.log n + 5 / 4) /
              (n : ℝ) ^ ((1 : ℝ) / 5)) +
        1 / (4 * (riemannZeta (5 : ℂ)).re) * x ^ ((4 : ℝ) / 5) * Real.log x)
      atTop (𝓝 (riemannZeta (1 / 5 : ℂ)).re) := by
  have h := tendsto_zeta_inv_type2_of_powerFreeErrorConjecture (k := 5) (by norm_num) hC
  have h15 : (1 / ((5 : ℕ) : ℂ)) = (1 / 5 : ℂ) := by norm_num
  rw [h15] at h
  refine h.congr fun x ↦ ?_
  have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  have h5c : ((5 : ℕ) : ℂ) = 5 := by norm_num
  rw [h5, h5c]
  norm_num [mul_comm]

end Papers.arxiv_2603_22775
