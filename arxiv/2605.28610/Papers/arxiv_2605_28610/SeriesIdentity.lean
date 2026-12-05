module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Valtancoli, "On the analytic
   continuation of the Riemann zeta function", arXiv:2605.28610,
   https://arxiv.org/abs/2605.28610. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28610.IntegralContinuation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Repeated Integration by Parts and Master Series Identities for `\zeta(s)`

This module completes the general analytic derivation of
Paolo Valtancoli, *On the analytic continuation of the Riemann zeta function* (`arXiv:2605.28610`).
Starting from the order-`p` analytic continuation `riemannZeta_eq_integral_continuation` on
`\mathrm{Re}\, s > -(p - 1)`, we perform repeated integration by parts on `[0, 1]` using the
iterated Bernoulli antiderivatives `G_{p, m}`, prove that the `M`-th remainder vanishes as
`M \to \infty`, and establish the master series identity for all `p \ge 1`, its automatic
odd-to-even extension for odd `p \ge 3`, term-by-term differentiation, and evaluation at
non-positive integers.

## Main declarations

* `tsum_one_div_nat_add_two_cpow`: `\sum_{n=0}^\infty (n + 2)^{-w} = \zeta(w) - 1` for
  `\mathrm{Re}\, w > 1`.
* `ibp_iteratedBernoulli_step`: single `[0, 1]` integration by parts for
  `G_{p, m}(t) / (t + n + 1)^{s + p + m}`.
* `ibp_finite_tsum_eq`: exact `M`-step integration-by-parts expansion summed over `n \ge 0`.
* `summable_zetaSeriesTerm`: absolute summability of the order-`p` Gamma-zeta series on
  `\mathrm{Re}\, s > -(p - 1)`.
* `riemannZeta_master_series_identity`: general order-`p` series identity for `\zeta(s)` on
  `\mathrm{Re}\, s > -(p - 1)`, `s \neq 1`.
* `riemannZeta_master_series_identity_odd_ext`: automatic extension of odd-order (`p \ge 3`)
  identities to `\mathrm{Re}\, s > -p`, `s \neq 1`, starting at `k = p + 1`.
* `hasSum_deriv_zetaSeries`: term-by-term complex differentiation of the master series on
  `\mathrm{Re}\, s > -(p - 1)`.
* `deriv_riemannZeta_zero_series`: explicit series representation of `\zeta'(0)` for all `p \ge 2`.
* `riemannZeta_neg_nat_of_master_series`: vanishing of the series at non-positive integers
  `s = -m` inside the half-plane of convergence.

## Source correspondence

Formalizes the repeated integration-by-parts method and general-`p` series, odd-to-even extension,
derivative, and non-positive-integer evaluation arguments underlying Sections 3–10 of
`Riemann.tex` (`arXiv:2605.28610`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

public section

namespace Papers.arxiv_2605_28610

open scoped Nat BigOperators Topology
open MeasureTheory Set Filter Complex intervalIntegral

/-! ### Part 1: Shifted Dirichlet series `\zeta(w) - 1` and ratio-test decay -/

/-- For `\mathrm{Re}\, w > 1`, the tail Dirichlet series starting at `n = 2` equals
`\zeta(w) - 1`. -/
theorem tsum_one_div_nat_add_two_cpow {w : ℂ} (hw : 1 < w.re) :
    ∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℂ) ^ w = riemannZeta w - 1 := by
  have hsum_nat : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ w) := by
    have h0 : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ w) :=
      Complex.summable_one_div_nat_cpow.mpr hw
    have h1 := h0.comp_injective Nat.succ_injective
    refine h1.congr fun n ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hw
  rw [hsum_nat.tsum_eq_zero_add] at hz
  simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one] at hz
  have hz' : riemannZeta w = 1 + ∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℂ) ^ w := by
    rw [hz]
    congr 1
    refine tsum_congr fun n ↦ ?_
    push_cast
    ring_nf
  linear_combination -hz'

private lemma summable_nat_add_two_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ (-σ)) := by
  have h1 := (Real.summable_nat_rpow_inv.mpr hσ).comp_injective (add_left_injective 2)
  refine h1.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Real.rpow_neg (Nat.cast_nonneg _)]

/-- Uniform exponential-decay bound for `\zeta(w + m) - 1` when `\mathrm{Re}\, w \ge \sigma > 1`:
`\|\zeta(w + m) - 1\| \le 2^{-m} \sum_{n=0}^\infty (n + 2)^{-\sigma}`. -/
lemma norm_riemannZeta_add_nat_sub_one_le {w : ℂ} {σ : ℝ} (hσ : 1 < σ) (hw : σ ≤ w.re) (m : ℕ) :
    ‖riemannZeta (w + (m : ℂ)) - 1‖ ≤
      ((2 : ℝ) ^ m)⁻¹ * ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-σ) := by
  have hwm : 1 < (w + (m : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [← tsum_one_div_nat_add_two_cpow hwm]
  have hsum_dom : Summable (fun n : ℕ ↦ ((2 : ℝ) ^ m)⁻¹ * ((n + 2 : ℕ) : ℝ) ^ (-σ)) :=
    (summable_nat_add_two_rpow_neg hσ).mul_left _
  have hterm : ∀ n : ℕ,
      ‖1 / ((n + 2 : ℕ) : ℂ) ^ (w + (m : ℂ))‖ ≤
        ((2 : ℝ) ^ m)⁻¹ * ((n + 2 : ℕ) : ℝ) ^ (-σ) := by
    intro n
    have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hge2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
    have hge1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by linarith
    rw [norm_div, norm_one, show (((n + 2 : ℕ) : ℂ)) = (((n + 2 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hre : (w + (m : ℂ)).re = w.re + (m : ℝ) := by simp
    rw [hre, Real.rpow_add hpos, Real.rpow_natCast, one_div, mul_inv,
      ← Real.rpow_neg (le_of_lt hpos), mul_comm]
    have h1 : (((n + 2 : ℕ) : ℝ) ^ m)⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hge2 m)
    have h2 : ((n + 2 : ℕ) : ℝ) ^ (-w.re) ≤ ((n + 2 : ℕ) : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
    exact mul_le_mul h1 h2 (Real.rpow_nonneg (le_of_lt hpos) _) (by positivity)
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖1 / ((n + 2 : ℕ) : ℂ) ^ (w + (m : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_dom
  calc
    ‖∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℂ) ^ (w + (m : ℂ))‖
      ≤ ∑' n : ℕ, ‖1 / ((n + 2 : ℕ) : ℂ) ^ (w + (m : ℂ))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ((2 : ℝ) ^ m)⁻¹ * ((n + 2 : ℕ) : ℝ) ^ (-σ) :=
        hnorm_sum.tsum_le_tsum hterm hsum_dom
    _ = ((2 : ℝ) ^ m)⁻¹ * ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-σ) :=
        tsum_mul_left

/-- Rising-product majorant `\prod_{j=0}^{p + m - 1} (R + j) / (m! \cdot 2^m)` is summable in `m`
(by ratio comparison with `3 / 4 < 1`). -/
private lemma summable_rising_div_factorial_two_pow {R : ℝ} (hR : 0 ≤ R) (p : ℕ) :
    Summable (fun m : ℕ ↦ (∏ j ∈ Finset.range (p + m), (R + (j : ℝ))) /
      ((m ! : ℝ) * (2 : ℝ) ^ m)) := by
  let u : ℕ → ℝ := fun m ↦
    (∏ j ∈ Finset.range (p + m), (R + (j : ℝ))) / ((m ! : ℝ) * (2 : ℝ) ^ m)
  have hu_nn : ∀ m : ℕ, 0 ≤ u m := by
    intro m
    exact div_nonneg (Finset.prod_nonneg fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
      (by positivity)
  let M₀ : ℕ := ⌈2 * (R + (p : ℝ))⌉₊
  have hstep : ∀ m : ℕ, M₀ ≤ m → u (m + 1) ≤ (3 / 4 : ℝ) * u m := by
    intro m hm
    have hM₀ : 2 * (R + (p : ℝ)) ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hm)
    have hratio : u (m + 1) = ((R + ((p + m : ℕ) : ℝ)) / (2 * ((m + 1 : ℕ) : ℝ))) * u m := by
      simp only [u, ← add_assoc, Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
      have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      push_cast
      field_simp [hmf, hm1, h2m]
    rw [hratio]
    refine mul_le_mul_of_nonneg_right ?_ (hu_nn m)
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have hgeom : ∀ k : ℕ, u (M₀ + k) ≤ u M₀ * (3 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hle : M₀ ≤ M₀ + k := Nat.le_add_right M₀ k
      have h1 := hstep (M₀ + k) hle
      rw [← add_assoc]
      calc
        u (M₀ + k + 1) ≤ (3 / 4 : ℝ) * u (M₀ + k) := h1
        _ ≤ (3 / 4 : ℝ) * (u M₀ * (3 / 4 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = u M₀ * (3 / 4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hsum_shift : Summable (fun k : ℕ ↦ u (M₀ + k)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ hu_nn (M₀ + k)) hgeom ?_
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (u M₀)
  exact (summable_nat_add_iff M₀).mp (by simpa [add_comm] using hsum_shift)

private lemma norm_ascPochhammer_eval_le (k : ℕ) (s : ℂ) :
    ‖(ascPochhammer ℂ k).eval s‖ ≤ ∏ j ∈ Finset.range k, (‖s‖ + (j : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, norm_mul, Finset.prod_range_succ]
    refine mul_le_mul ih ?_ (norm_nonneg _)
      (Finset.prod_nonneg fun j _ ↦ by linarith [norm_nonneg s, Nat.cast_nonneg (α := ℝ) j])
    calc
      ‖s + (k : ℂ)‖ ≤ ‖s‖ + ‖(k : ℂ)‖ := norm_add_le s (k : ℂ)
      _ = ‖s‖ + (k : ℝ) := by simp

/-! ### Part 2: Repeated integration by parts on `[0, 1]` -/

/-- Single integration-by-parts step on `[0, 1]` for the iterated Bernoulli antiderivatives:
`\int_0^1 G_{p, m}(t) / (t + n + 1)^{s + p + m} dt = G_{p, m+1}(1) / (n + 2)^{s + p + m} +`
`(s + p + m) \int_0^1 G_{p, m+1}(t) / (t + n + 1)^{s + p + m + 1} dt`. -/
theorem ibp_iteratedBernoulli_step (p m n : ℕ) (s : ℂ) :
    ∫ t in (0 : ℝ)..1,
        (iteratedBernoulliAntideriv p m t : ℂ) /
          ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + m : ℕ) : ℂ)) =
      (iteratedBernoulliAntideriv p (m + 1) 1 : ℂ) /
          (((n + 2 : ℕ) : ℂ)) ^ (s + ((p + m : ℕ) : ℂ)) +
      (s + ((p + m : ℕ) : ℂ)) *
        ∫ t in (0 : ℝ)..1,
          (iteratedBernoulliAntideriv p (m + 1) t : ℂ) /
            ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + (m + 1) : ℕ) : ℂ)) := by
  let w : ℂ := s + ((p + m : ℕ) : ℂ)
  let F : ℝ → ℂ := fun t ↦
    (iteratedBernoulliAntideriv p (m + 1) t : ℂ) / ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ w
  let f1 : ℝ → ℂ := fun t ↦
    (iteratedBernoulliAntideriv p m t : ℂ) / ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ w
  let f2 : ℝ → ℂ := fun t ↦
    w * ((iteratedBernoulliAntideriv p (m + 1) t : ℂ) /
      ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + (m + 1) : ℕ) : ℂ)))
  have hcont_pow : ∀ (z : ℂ), ContinuousOn
      (fun t : ℝ ↦ ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ z) (Icc (0 : ℝ) 1) := by
    intro z t ht
    have hpos : 0 < t + ((n + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      linarith [ht.1]
    have hslit : ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by simpa using hpos)
    have hadd : ContinuousAt (fun u : ℝ ↦ ((u + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuous_id.add continuous_const).continuousAt)
    have hcp : ContinuousAt (fun u : ℝ ↦ ((u + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ z) t :=
      ContinuousAt.comp (g := fun y : ℂ ↦ y ^ z)
        (f := fun u : ℝ ↦ ((u + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))
        (continuousAt_cpow_const hslit) hadd
    exact hcp.continuousWithinAt
  have hne_pow : ∀ (z : ℂ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ z ≠ 0 := by
    intro z t ht
    have hpos : 0 < t + ((n + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      linarith [ht.1]
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f1 t - f2 t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < t + ((n + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      linarith [ht.1]
    have hslit : ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by simpa using hpos)
    have hd1 : HasDerivAt (fun u : ℝ ↦ (iteratedBernoulliAntideriv p (m + 1) u : ℂ))
        (iteratedBernoulliAntideriv p m t : ℂ) t :=
      (hasDerivAt_iteratedBernoulliAntideriv p m t).ofReal_comp
    have hlin : HasDerivAt (fun u : ℝ ↦ ((u + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) 1 t := by
      simpa using ((hasDerivAt_id t).add_const ((n + 1 : ℕ) : ℝ)).ofReal_comp
    have hd2_base : HasDerivAt (fun y : ℂ ↦ y ^ (-w))
        ((-w) * ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-w - 1))
        ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      simpa [id_eq] using
        (hasDerivAt_id ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)).cpow_const (c := -w) hslit
    have hd2 : HasDerivAt (fun u : ℝ ↦ ((u + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-w))
        ((-w) * ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-w - 1)) t := by
      have hcomp := hd2_base.comp t hlin
      simpa [Function.comp_def] using hcomp
    have hF_rw : F = fun u : ℝ ↦
        (iteratedBernoulliAntideriv p (m + 1) u : ℂ) *
          ((u + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-w) := by
      ext u; simp only [F, Complex.cpow_neg, div_eq_mul_inv]
    rw [hF_rw]
    have hprod := hd1.mul hd2
    convert hprod using 1
    have hcp1 : ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-w) =
        (((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ w)⁻¹ := Complex.cpow_neg _ _
    have hcp2 : ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-w - 1) =
        (((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + (m + 1) : ℕ) : ℂ)))⁻¹ := by
      rw [← Complex.cpow_neg]
      congr 1
      simp only [w]
      push_cast
      ring
    simp only [f1, f2, div_eq_mul_inv]
    rw [hcp1, hcp2]
    ring
  have hint1 : IntervalIntegrable f1 volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.div
      (Complex.continuous_ofReal.comp (continuous_iteratedBernoulliAntideriv p m)).continuousOn
      (hcont_pow w) (hne_pow w)
  have hint2 : IntervalIntegrable f2 volume 0 1 := by
    refine (ContinuousOn.intervalIntegrable ?_).const_mul w
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.div
      (Complex.continuous_ofReal.comp
        (continuous_iteratedBernoulliAntideriv p (m + 1))).continuousOn
      (hcont_pow _) (hne_pow _)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hFTC
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = (iteratedBernoulliAntideriv p (m + 1) 1 : ℂ) /
      (((n + 2 : ℕ) : ℂ)) ^ (s + ((p + m : ℕ) : ℂ)) := by
    simp only [F, w]
    congr 2
    push_cast
    ring
  rw [hF0, hF1, sub_zero] at hFTC
  have hmul : ∫ t in (0 : ℝ)..1, f2 t =
      w * ∫ t in (0 : ℝ)..1,
        (iteratedBernoulliAntideriv p (m + 1) t : ℂ) /
          ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + (m + 1) : ℕ) : ℂ)) :=
    intervalIntegral.integral_const_mul _ _
  linear_combination hFTC + hmul

/-- Uniform norm bound on `[0, 1]` for the `m`-th IBP remainder integrand:
if `|G_{p, 0}(t)| \le C` on `[0, 1]` and `\mathrm{Re}\, s > -(p - 1)`, then
`\|\int_0^1 G_{p, m}(t) / (t + n + 1)^{s + p + m} dt\| \le (C / (m! 2^m)) (n + 1)^{-(s.re + p)}`. -/
private lemma norm_ibp_remainder_term_le {p : ℕ} (hp : 1 ≤ p) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedBernoulliAntideriv p 0 t| ≤ C)
    (m n : ℕ) {s : ℂ} (hs : -((p - 1 : ℕ) : ℝ) < s.re) :
    ‖∫ t in (0 : ℝ)..1,
        (iteratedBernoulliAntideriv p m t : ℂ) /
          ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + m : ℕ) : ℂ))‖ ≤
      (C / ((m ! : ℝ) * (2 : ℝ) ^ m)) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + (p : ℝ))) := by
  have hsp_pos : 1 < s.re + (p : ℝ) := by
    have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
    linarith
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(iteratedBernoulliAntideriv p m t : ℂ) /
        ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + m : ℕ) : ℂ))‖ ≤
        (C / ((m ! : ℝ) * (2 : ℝ) ^ m)) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + (p : ℝ))) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, ht.2⟩
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hpos : 0 < t + ((n + 1 : ℕ) : ℝ) := by linarith [ht.1]
    have hge_n : ((n + 1 : ℕ) : ℝ) ≤ t + ((n + 1 : ℕ) : ℝ) := by linarith [ht.1]
    have hfrac : t / (t + ((n + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ hpos]
      linarith [ht.2]
    have hfrac_nn : 0 ≤ t / (t + ((n + 1 : ℕ) : ℝ)) := div_nonneg (le_of_lt ht.1) (le_of_lt hpos)
    have hGm := abs_iteratedBernoulliAntideriv_le hC m t htIcc
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hre : (s + ((p + m : ℕ) : ℂ)).re = (s.re + (p : ℝ)) + (m : ℝ) := by
      simp [add_assoc]
    rw [hre, Real.rpow_add hpos, Real.rpow_natCast]
    have hpow_le : (t / (t + ((n + 1 : ℕ) : ℝ))) ^ m ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_left₀ hfrac_nn hfrac m
    have hrpow_le : ((n + 1 : ℕ) : ℝ) ^ (s.re + (p : ℝ)) ≤
        (t + ((n + 1 : ℕ) : ℝ)) ^ (s.re + (p : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hge_n (by linarith)
    have hinv_le : ((t + ((n + 1 : ℕ) : ℝ)) ^ (s.re + (p : ℝ)))⁻¹ ≤
        ((n + 1 : ℕ) : ℝ) ^ (-(s.re + (p : ℝ))) := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hrpow_le
    calc
      |iteratedBernoulliAntideriv p m t| /
          ((t + ((n + 1 : ℕ) : ℝ)) ^ (s.re + (p : ℝ)) * (t + ((n + 1 : ℕ) : ℝ)) ^ m)
        ≤ (C * t ^ m / (m ! : ℝ)) /
            ((t + ((n + 1 : ℕ) : ℝ)) ^ (s.re + (p : ℝ)) * (t + ((n + 1 : ℕ) : ℝ)) ^ m) := by
          exact div_le_div_of_nonneg_right hGm (by positivity)
      _ = (C / (m ! : ℝ)) * (t / (t + ((n + 1 : ℕ) : ℝ))) ^ m *
            ((t + ((n + 1 : ℕ) : ℝ)) ^ (s.re + (p : ℝ)))⁻¹ := by
          rw [div_pow]
          ring
      _ ≤ (C / (m ! : ℝ)) * (1 / 2 : ℝ) ^ m *
            ((n + 1 : ℕ) : ℝ) ^ (-(s.re + (p : ℝ))) := by
          refine mul_le_mul ?_ hinv_le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (C / ((m ! : ℝ) * (2 : ℝ) ^ m)) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + (p : ℝ))) := by
          rw [one_div_pow]
          ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt

private lemma summable_ibp_remainder_nat {p : ℕ} (hp : 1 ≤ p) (m : ℕ) {s : ℂ}
    (hs : -((p - 1 : ℕ) : ℝ) < s.re) :
    Summable (fun n : ℕ ↦ ∫ t in (0 : ℝ)..1,
      (iteratedBernoulliAntideriv p m t : ℂ) /
        ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + m : ℕ) : ℂ))) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedBernoulliAntideriv_zero p
  have hsp : 1 < s.re + (p : ℝ) := by
    have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
    linarith
  have hsum_r : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(s.re + (p : ℝ)))) := by
    have h1 := (Real.summable_nat_rpow_inv.mpr hsp).comp_injective Nat.succ_injective
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
  exact Summable.of_norm_bounded (hsum_r.mul_left (C / ((m ! : ℝ) * (2 : ℝ) ^ m)))
    fun n ↦ norm_ibp_remainder_term_le hp hC0 hC m n hs

/-- Exact `M`-step integration-by-parts expansion summed over `n \ge 0` on
`\mathrm{Re}\, s > -(p - 1)`. -/
theorem ibp_finite_tsum_eq {p : ℕ} (hp : 1 ≤ p) {s : ℂ}
    (hs : -((p - 1 : ℕ) : ℝ) < s.re) (M : ℕ) :
    (ascPochhammer ℂ p).eval s / (p ! : ℂ) *
      ∑' n : ℕ, ∫ t in (0 : ℝ)..1,
        (iteratedBernoulliAntideriv p 0 t : ℂ) /
          ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ)) =
    (∑ m ∈ Finset.range M,
      ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio s (p + m) *
        (riemannZeta (s + ((p + m : ℕ) : ℂ)) - 1)) +
    (ascPochhammer ℂ (p + M)).eval s / (p ! : ℂ) *
      ∑' n : ℕ, ∫ t in (0 : ℝ)..1,
        (iteratedBernoulliAntideriv p M t : ℂ) /
          ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + M : ℕ) : ℂ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have hstep_n : ∀ n : ℕ,
        ∫ t in (0 : ℝ)..1,
            (iteratedBernoulliAntideriv p M t : ℂ) /
              ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + M : ℕ) : ℂ)) =
          (iteratedBernoulliAntideriv p (M + 1) 1 : ℂ) *
            (1 / (((n + 2 : ℕ) : ℂ)) ^ (s + ((p + M : ℕ) : ℂ))) +
          (s + ((p + M : ℕ) : ℂ)) *
            ∫ t in (0 : ℝ)..1,
              (iteratedBernoulliAntideriv p (M + 1) t : ℂ) /
                ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + (M + 1) : ℕ) : ℂ)) := by
      intro n
      have h := ibp_iteratedBernoulli_step p M n s
      rwa [mul_one_div]
    simp_rw [hstep_n]
    have hw : 1 < (s + ((p + M : ℕ) : ℂ)).re := by
      have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
      simp only [Complex.add_re, Complex.natCast_re]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) M]
    have hsum1 : Summable (fun n : ℕ ↦
        (iteratedBernoulliAntideriv p (M + 1) 1 : ℂ) *
          (1 / (((n + 2 : ℕ) : ℂ)) ^ (s + ((p + M : ℕ) : ℂ)))) := by
      have h0 : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) ^ (s + ((p + M : ℕ) : ℂ)))) :=
        Complex.summable_one_div_nat_cpow.mpr hw
      exact (h0.comp_injective (add_left_injective 2)).mul_left _
    have hsum2 : Summable (fun n : ℕ ↦ (s + ((p + M : ℕ) : ℂ)) *
        ∫ t in (0 : ℝ)..1,
          (iteratedBernoulliAntideriv p (M + 1) t : ℂ) /
            ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + (M + 1) : ℕ) : ℂ))) :=
      (summable_ibp_remainder_nat hp (M + 1) hs).mul_left _
    rw [hsum1.tsum_add hsum2, tsum_mul_left, tsum_mul_left,
      tsum_one_div_nat_add_two_cpow hw, mul_add]
    congr 1
    · have hpm_re : -((p + M : ℕ) : ℝ) < s.re := by
        have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) M]
      rw [gammaPochhammerRatio_eq_ascPochhammer_div hpm_re]
      have heval := iteratedBernoulliAntideriv_eval_one p M
      have hevalC : (((p + M + 1)! : ℂ) / (p ! : ℂ)) *
          (iteratedBernoulliAntideriv p (M + 1) 1 : ℂ) =
          ((zetaSeriesCoeff p (p + M) : ℚ) : ℂ) := by
        have := congr_arg ((↑) : ℝ → ℂ) heval
        simpa [Complex.ofReal_mul, Complex.ofReal_div] using this
      have hp_ne : (p ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hpm1_ne : ((p + M + 1)! : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p + M + 1))
      have hcoeff : (ascPochhammer ℂ (p + M)).eval s / (p ! : ℂ) *
          (iteratedBernoulliAntideriv p (M + 1) 1 : ℂ) =
          ((zetaSeriesCoeff p (p + M) : ℚ) : ℂ) *
            ((ascPochhammer ℂ (p + M)).eval s / ((p + M + 1)! : ℂ)) := by
        rw [← hevalC]
        field_simp [hp_ne, hpm1_ne]
      rw [← mul_assoc, hcoeff]
    · rw [← mul_assoc]
      congr 1
      have hpoch : (ascPochhammer ℂ (p + (M + 1))).eval s =
          (ascPochhammer ℂ (p + M)).eval s * (s + ((p + M : ℕ) : ℂ)) := by
        rw [← add_assoc, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_natCast]
      rw [hpoch]
      ring

/-! ### Part 3: Uniform summability, master series identity, and odd-to-even extension -/

/-- Uniform summable majorant on a closed/open ball strictly inside `\mathrm{Re}\, s > -(p - 1)`. -/
private lemma exists_summable_bound_zetaSeriesTerm_ball {p : ℕ} (hp : 1 ≤ p) {s₀ : ℂ}
    (hs₀ : -((p - 1 : ℕ) : ℝ) < s₀.re) :
    ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      (∀ w ∈ Metric.ball s₀ r, -((p - 1 : ℕ) : ℝ) < w.re) ∧
      ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball s₀ r →
        ‖((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio w (p + m) *
          (riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1)‖ ≤ u m := by
  let δ : ℝ := (s₀.re + ((p - 1 : ℕ) : ℝ)) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let r : ℝ := δ / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hball_re : ∀ w ∈ Metric.ball s₀ r, -((p - 1 : ℕ) : ℝ) + δ < w.re := by
    intro w hw
    have hdist : ‖w - s₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hre : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
    have h1 := (abs_le.mp hre).1
    dsimp only [δ, r] at hdist ⊢
    linarith
  have hball_half : ∀ w ∈ Metric.ball s₀ r, -((p - 1 : ℕ) : ℝ) < w.re := fun w hw ↦ by
    linarith [hball_re w hw]
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedBernoulliAntideriv_zero p
  let R : ℝ := ‖s₀‖ + r
  have hR : 0 ≤ R := by positivity
  let σ : ℝ := 1 + δ
  have hσ : 1 < σ := by dsimp only [σ]; linarith
  let Z : ℝ := ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-σ)
  have hZ0 : 0 ≤ Z := tsum_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  let u : ℕ → ℝ := fun m ↦
    (C / (p ! : ℝ) * Z) *
      ((∏ j ∈ Finset.range (p + m), (R + (j : ℝ))) / ((m ! : ℝ) * (2 : ℝ) ^ m))
  refine ⟨r, hr, u, (summable_rising_div_factorial_two_pow hR p).mul_left _, hball_half, ?_⟩
  intro m w hw
  have hw_re := hball_re w hw
  have hpm_re : -((p + m : ℕ) : ℝ) < w.re := by
    have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [gammaPochhammerRatio_eq_ascPochhammer_div hpm_re]
  have hcoeff_bd :
      ‖((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) / ((p + m + 1)! : ℂ)‖ ≤
        C / ((p ! : ℝ) * (m ! : ℝ)) := by
    have heval := iteratedBernoulliAntideriv_eval_one p m
    have hp_ne : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hpm1_ne : ((p + m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrat : (zetaSeriesCoeff p (p + m) : ℝ) / ((p + m + 1)! : ℝ) =
        iteratedBernoulliAntideriv p (m + 1) 1 / (p ! : ℝ) := by
      rw [← heval]
      field_simp [hp_ne, hpm1_ne]
    have hCcast : (((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) / ((p + m + 1)! : ℂ)) =
        (((zetaSeriesCoeff p (p + m) : ℝ) / ((p + m + 1)! : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hCcast, Complex.norm_real, Real.norm_eq_abs, hrat, abs_div,
      show |(p ! : ℝ)| = (p ! : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
    have hG := abs_iteratedBernoulliAntideriv_le hC (m + 1) 1 ⟨zero_le_one, le_refl 1⟩
    simp only [one_pow, mul_one] at hG
    have hfact_le : (m ! : ℝ) ≤ ((m + 1)! : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ m))
    have hG2 : |iteratedBernoulliAntideriv p (m + 1) 1| ≤ C / (m ! : ℝ) :=
      le_trans hG (div_le_div_of_nonneg_left hC0 (by positivity) hfact_le)
    calc
      |iteratedBernoulliAntideriv p (m + 1) 1| / (p ! : ℝ)
        ≤ (C / (m ! : ℝ)) / (p ! : ℝ) :=
          div_le_div_of_nonneg_right hG2 (Nat.cast_nonneg _)
      _ = C / ((p ! : ℝ) * (m ! : ℝ)) := by rw [div_div, mul_comm (m ! : ℝ)]
  have hw_norm : ‖w‖ ≤ R := by
    have hdist : ‖w - s₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have := norm_sub_norm_le w s₀
    dsimp only [R]
    linarith
  have hpoch_bd : ‖(ascPochhammer ℂ (p + m)).eval w‖ ≤
      ∏ j ∈ Finset.range (p + m), (R + (j : ℝ)) := by
    refine le_trans (norm_ascPochhammer_eval_le (p + m) w) ?_
    induction (p + m) with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (by linarith) (by linarith [norm_nonneg w, Nat.cast_nonneg (α := ℝ) k])
        (Finset.prod_nonneg fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hwp_re : σ ≤ (w + (p : ℂ)).re := by
    have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
    simp only [Complex.add_re, Complex.natCast_re, σ]
    linarith
  have hzeta_bd : ‖riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1‖ ≤ ((2 : ℝ) ^ m)⁻¹ * Z := by
    have harg : w + ((p + m : ℕ) : ℂ) = (w + (p : ℂ)) + (m : ℂ) := by push_cast; ring
    rw [harg]
    exact norm_riemannZeta_add_nat_sub_one_le hσ hwp_re m
  have hrearr :
      ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) *
        ((ascPochhammer ℂ (p + m)).eval w / ((p + m + 1)! : ℂ)) *
        (riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1) =
      (((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) / ((p + m + 1)! : ℂ)) *
        (ascPochhammer ℂ (p + m)).eval w *
        (riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1) := by ring
  rw [hrearr, norm_mul, norm_mul]
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.range (p + m), (R + (j : ℝ)) :=
    Finset.prod_nonneg fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  calc
    ‖((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) / ((p + m + 1)! : ℂ)‖ *
        ‖(ascPochhammer ℂ (p + m)).eval w‖ *
        ‖riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1‖
      ≤ (C / ((p ! : ℝ) * (m ! : ℝ))) *
          (∏ j ∈ Finset.range (p + m), (R + (j : ℝ))) *
          (((2 : ℝ) ^ m)⁻¹ * Z) := by
        refine mul_le_mul ?_ hzeta_bd (norm_nonneg _) (by positivity)
        exact mul_le_mul hcoeff_bd hpoch_bd (norm_nonneg _) (by positivity)
    _ = u m := by
        simp only [u]
        ring

/-- Absolute summability of the order-`p` Gamma-zeta series for all `\mathrm{Re}\, s > -(p - 1)`. -/
theorem summable_zetaSeriesTerm {p : ℕ} (hp : 1 ≤ p) {s : ℂ}
    (hs : -((p - 1 : ℕ) : ℝ) < s.re) :
    Summable (fun m : ℕ ↦
      ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio s (p + m) *
        (riemannZeta (s + ((p + m : ℕ) : ℂ)) - 1)) := by
  obtain ⟨r, hr, u, hu, _, hbd⟩ := exists_summable_bound_zetaSeriesTerm_ball hp hs
  exact Summable.of_norm_bounded hu fun m ↦ hbd m s (Metric.mem_ball_self hr)

/-- The `M`-th integration-by-parts remainder vanishes as `M \to \infty` on
`\mathrm{Re}\, s > -(p - 1)`. -/
private lemma tendsto_ibp_remainder_zero {p : ℕ} (hp : 1 ≤ p) {s : ℂ}
    (hs : -((p - 1 : ℕ) : ℝ) < s.re) :
    Tendsto (fun M : ℕ ↦
      (ascPochhammer ℂ (p + M)).eval s / (p ! : ℂ) *
        ∑' n : ℕ, ∫ t in (0 : ℝ)..1,
          (iteratedBernoulliAntideriv p M t : ℂ) /
            ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + M : ℕ) : ℂ)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedBernoulliAntideriv_zero p
  have hsp : 1 < s.re + (p : ℝ) := by
    have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
    linarith
  have hsum_r : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(s.re + (p : ℝ)))) := by
    have h1 := (Real.summable_nat_rpow_inv.mpr hsp).comp_injective Nat.succ_injective
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
  let S : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(s.re + (p : ℝ)))
  have hS0 : 0 ≤ S := tsum_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmajor : Tendsto (fun M : ℕ ↦
      (C / (p ! : ℝ) * S) *
        ((∏ j ∈ Finset.range (p + M), (‖s‖ + (j : ℝ))) / ((M ! : ℝ) * (2 : ℝ) ^ M)))
      atTop (𝓝 0) := by
    have h0 := (summable_rising_div_factorial_two_pow (norm_nonneg s) p).tendsto_atTop_zero
    simpa using h0.const_mul (C / (p ! : ℝ) * S)
  refine squeeze_zero_norm (fun M ↦ ?_) hmajor
  rw [norm_mul, norm_div, Complex.norm_natCast]
  have hsum_bd :
      ‖∑' n : ℕ, ∫ t in (0 : ℝ)..1,
        (iteratedBernoulliAntideriv p M t : ℂ) /
          ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + M : ℕ) : ℂ))‖ ≤
        (C / ((M ! : ℝ) * (2 : ℝ) ^ M)) * S := by
    have hterm := fun n ↦ norm_ibp_remainder_term_le hp hC0 hC M n hs
    have hnsum : Summable (fun n : ℕ ↦ ‖∫ t in (0 : ℝ)..1,
        (iteratedBernoulliAntideriv p M t : ℂ) /
          ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + M : ℕ) : ℂ))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hsum_r.mul_left _)
    calc
      ‖∑' n : ℕ, ∫ t in (0 : ℝ)..1,
          (iteratedBernoulliAntideriv p M t : ℂ) /
            ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + M : ℕ) : ℂ))‖
        ≤ ∑' n : ℕ, ‖∫ t in (0 : ℝ)..1,
            (iteratedBernoulliAntideriv p M t : ℂ) /
              ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + M : ℕ) : ℂ))‖ :=
          norm_tsum_le_tsum_norm hnsum
      _ ≤ ∑' n : ℕ, (C / ((M ! : ℝ) * (2 : ℝ) ^ M)) *
            ((n + 1 : ℕ) : ℝ) ^ (-(s.re + (p : ℝ))) :=
          hnsum.tsum_le_tsum hterm (hsum_r.mul_left _)
      _ = (C / ((M ! : ℝ) * (2 : ℝ) ^ M)) * S := tsum_mul_left
  have hpoch := norm_ascPochhammer_eval_le (p + M) s
  calc
    ‖(ascPochhammer ℂ (p + M)).eval s‖ / (p ! : ℝ) *
        ‖∑' n : ℕ, ∫ t in (0 : ℝ)..1,
          (iteratedBernoulliAntideriv p M t : ℂ) /
            ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + M : ℕ) : ℂ))‖
      ≤ ((∏ j ∈ Finset.range (p + M), (‖s‖ + (j : ℝ))) / (p ! : ℝ)) *
          ((C / ((M ! : ℝ) * (2 : ℝ) ^ M)) * S) := by
        refine mul_le_mul (div_le_div_of_nonneg_right hpoch (Nat.cast_nonneg _)) hsum_bd
          (norm_nonneg _) (by positivity)
    _ = (C / (p ! : ℝ) * S) *
          ((∏ j ∈ Finset.range (p + M), (‖s‖ + (j : ℝ))) / ((M ! : ℝ) * (2 : ℝ) ^ M)) := by
        ring

/-- **Master Series Identity for `\zeta(s)`** (general order `p \ge 1`):
for all `s \in \mathbb{C}` with `\mathrm{Re}\, s > -(p - 1)` and `s \neq 1`,
`\zeta(s) = 1 / (s - 1) + Q_p(s) + \sum_{m=0}^\infty A_{p, p + m}`
`\frac{\Gamma(s + p + m)}{\Gamma(p + m + 2)\Gamma(s)} (\zeta(s + p + m) - 1)`. -/
theorem riemannZeta_master_series_identity {p : ℕ} (hp : 1 ≤ p) {s : ℂ}
    (hs : -((p - 1 : ℕ) : ℝ) < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 / (s - 1) + zetaRationalPoly p s +
        ∑' m : ℕ, ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio s (p + m) *
          (riemannZeta (s + ((p + m : ℕ) : ℂ)) - 1) := by
  rw [riemannZeta_eq_integral_continuation hp hs hs1]
  congr 1
  have hconst : Tendsto (fun _ : ℕ ↦
      (ascPochhammer ℂ p).eval s / (p ! : ℂ) *
        ∑' n : ℕ, ∫ t in (0 : ℝ)..1,
          (iteratedBernoulliAntideriv p 0 t : ℂ) /
            ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ)))
      atTop (𝓝 ((ascPochhammer ℂ p).eval s / (p ! : ℂ) *
        ∑' n : ℕ, ∫ t in (0 : ℝ)..1,
          (iteratedBernoulliAntideriv p 0 t : ℂ) /
            ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ)))) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun M : ℕ ↦
      (∑ m ∈ Finset.range M,
        ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio s (p + m) *
          (riemannZeta (s + ((p + m : ℕ) : ℂ)) - 1)) +
      (ascPochhammer ℂ (p + M)).eval s / (p ! : ℂ) *
        ∑' n : ℕ, ∫ t in (0 : ℝ)..1,
          (iteratedBernoulliAntideriv p M t : ℂ) /
            ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + ((p + M : ℕ) : ℂ)))
      atTop (𝓝 ((∑' m : ℕ,
        ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio s (p + m) *
          (riemannZeta (s + ((p + m : ℕ) : ℂ)) - 1)) + 0)) :=
    ((summable_zetaSeriesTerm hp hs).hasSum.tendsto_sum_nat).add (tendsto_ibp_remainder_zero hp hs)
  have hlim' : Tendsto (fun _ : ℕ ↦
      (ascPochhammer ℂ p).eval s / (p ! : ℂ) *
        ∑' n : ℕ, ∫ t in (0 : ℝ)..1,
          (iteratedBernoulliAntideriv p 0 t : ℂ) /
            ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ)))
      atTop (𝓝 (∑' m : ℕ,
        ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio s (p + m) *
          (riemannZeta (s + ((p + m : ℕ) : ℂ)) - 1))) := by
    rw [add_zero] at hlim
    refine hlim.congr fun M ↦ (ibp_finite_tsum_eq hp hs M).symm
  have heq := tendsto_nhds_unique hconst hlim'
  simpa [iteratedBernoulliAntideriv_zero] using heq

/-- **Automatic Odd-to-Even Extension Theorem**:
for odd `p \ge 3`, the order-`p` series coincides with the order-`(p + 1)` series (since `B_p = 0`),
starts at `k = p + 1`, and extends automatically to `\mathrm{Re}\, s > -p` (`s \neq 1`). -/
theorem riemannZeta_master_series_identity_odd_ext {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    {s : ℂ} (hs : -(p : ℝ) < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 / (s - 1) + zetaRationalPoly p s +
        ∑' m : ℕ, ((zetaSeriesCoeff p (p + 1 + m) : ℚ) : ℂ) *
          gammaPochhammerRatio s (p + 1 + m) *
          (riemannZeta (s + ((p + 1 + m : ℕ) : ℂ)) - 1) := by
  have hs' : -((p + 1 - 1 : ℕ) : ℝ) < s.re := by simpa using hs
  have h := riemannZeta_master_series_identity (p := p + 1) (by omega) hs' hs1
  rw [zetaRationalPoly_succ_of_odd hp hodd] at h
  refine h.trans ?_
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [zetaSeriesCoeff_succ_of_odd hp hodd]

/-- Summability of the shifted series for odd `p \ge 3` on the extended half-plane
`\mathrm{Re}\, s > -p`. -/
theorem summable_zetaSeriesTerm_odd_ext {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    {s : ℂ} (hs : -(p : ℝ) < s.re) :
    Summable (fun m : ℕ ↦
      ((zetaSeriesCoeff p (p + 1 + m) : ℚ) : ℂ) * gammaPochhammerRatio s (p + 1 + m) *
        (riemannZeta (s + ((p + 1 + m : ℕ) : ℂ)) - 1)) := by
  have hs' : -((p + 1 - 1 : ℕ) : ℝ) < s.re := by simpa using hs
  have h := summable_zetaSeriesTerm (p := p + 1) (by omega) hs'
  refine h.congr fun m ↦ ?_
  rw [zetaSeriesCoeff_succ_of_odd hp hodd]

/-! ### Part 4: Term-by-term differentiation and non-positive integer evaluations -/

/-- Term-by-term complex derivative of the order-`p` series on `\mathrm{Re}\, s > -(p - 1)`. -/
theorem hasSum_deriv_zetaSeries {p : ℕ} (hp : 1 ≤ p) {s : ℂ}
    (hs : -((p - 1 : ℕ) : ℝ) < s.re) :
    HasSum
      (fun m : ℕ ↦ deriv (fun w : ℂ ↦
        ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio w (p + m) *
          (riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1)) s)
      (deriv (fun w : ℂ ↦ ∑' m : ℕ,
        ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio w (p + m) *
          (riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1)) s) := by
  obtain ⟨r, hr, u, hu, hball_half, hbd⟩ := exists_summable_bound_zetaSeriesTerm_ball hp hs
  have hdiff : ∀ m : ℕ, DifferentiableOn ℂ (fun w : ℂ ↦
      ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio w (p + m) *
        (riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1)) (Metric.ball s r) := by
    intro m w hw
    have hw_half := hball_half w hw
    have hpm_re : -((p + m : ℕ) : ℝ) < w.re := by
      have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hev : (fun z : ℂ ↦ gammaPochhammerRatio z (p + m)) =ᶠ[𝓝 w]
        fun z : ℂ ↦ (ascPochhammer ℂ (p + m)).eval z / ((p + m + 1)! : ℂ) := by
      have hopen : IsOpen {z : ℂ | -((p + m : ℕ) : ℝ) < z.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds hpm_re] with z hz
      exact gammaPochhammerRatio_eq_ascPochhammer_div hz
    have hd_gam : DifferentiableAt ℂ (fun z : ℂ ↦ gammaPochhammerRatio z (p + m)) w :=
      (((Polynomial.differentiable _ w).div_const _).congr_of_eventuallyEq hev)
    have hne1 : w + ((p + m : ℕ) : ℂ) ≠ 1 := by
      intro h1
      have hre := congr_arg Complex.re h1
      have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
      push_cast at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd_zeta : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (z + ((p + m : ℕ) : ℂ)) - 1) w :=
      ((differentiableAt_riemannZeta hne1).comp w
        (differentiableAt_id.add (differentiableAt_const _))).sub (differentiableAt_const 1)
    exact (((differentiableAt_const _).mul hd_gam).mul hd_zeta).differentiableWithinAt
  exact Complex.hasSum_deriv_of_summable_norm hu hdiff Metric.isOpen_ball hbd
    (Metric.mem_ball_self hr)

/-- General series representation for `\zeta'(0)` of order `p \ge 2`:
`\zeta'(0) = -1 + Q_p'(0) + \sum_{m=0}^\infty \frac{A_{p, p + m}}{(p + m)(p + m + 1)}`
`(\zeta(p + m) - 1)`. -/
theorem deriv_riemannZeta_zero_series {p : ℕ} (hp : 2 ≤ p) :
    deriv riemannZeta 0 =
      -1 + deriv (zetaRationalPoly p) 0 +
        ∑' m : ℕ, ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) /
          (((p + m : ℕ) : ℂ) * (((p + m : ℕ) : ℂ) + 1)) *
          (riemannZeta ((p + m : ℕ) : ℂ) - 1) := by
  have h0_half : -((p - 1 : ℕ) : ℝ) < (0 : ℂ).re := by
    have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    simp only [Complex.zero_re]
    linarith
  have hev : riemannZeta =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ ↦
      1 / (w - 1) + zetaRationalPoly p w +
        ∑' m : ℕ, ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio w (p + m) *
          (riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1) := by
    have hopen : IsOpen {w : ℂ | -((p - 1 : ℕ) : ℝ) < w.re ∧ w ≠ 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
    filter_upwards [hopen.mem_nhds ⟨h0_half, by norm_num⟩] with w hw
    exact riemannZeta_master_series_identity (by omega) hw.1 hw.2
  rw [hev.deriv_eq]
  have hd_pole : HasDerivAt (fun w : ℂ ↦ 1 / (w - 1)) (-1) 0 := by
    have hsub : HasDerivAt (fun w : ℂ ↦ w - 1) 1 (0 : ℂ) := (hasDerivAt_id (0 : ℂ)).sub_const 1
    have hinv := hsub.inv (by norm_num : (0 : ℂ) - 1 ≠ 0)
    convert hinv using 1
    · ext w; simp [one_div]
    · norm_num
  have hd_poly : DifferentiableAt ℂ (zetaRationalPoly p) 0 := differentiable_zetaRationalPoly p 0
  have hd_ser_diff : DifferentiableAt ℂ (fun w : ℂ ↦
      ∑' m : ℕ, ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio w (p + m) *
        (riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1)) 0 := by
    obtain ⟨r, hr, u, hu, hball_half, hbd⟩ :=
      exists_summable_bound_zetaSeriesTerm_ball (by omega) h0_half
    have hdiff_m : ∀ m : ℕ, DifferentiableOn ℂ (fun w : ℂ ↦
        ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio w (p + m) *
          (riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1)) (Metric.ball 0 r) := by
      intro m w hw
      have hw_half := hball_half w hw
      have hpm_re : -((p + m : ℕ) : ℝ) < w.re := by
        have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hev_g : (fun z : ℂ ↦ gammaPochhammerRatio z (p + m)) =ᶠ[𝓝 w]
          fun z : ℂ ↦ (ascPochhammer ℂ (p + m)).eval z / ((p + m + 1)! : ℂ) := by
        have hopen : IsOpen {z : ℂ | -((p + m : ℕ) : ℝ) < z.re} :=
          isOpen_lt continuous_const Complex.continuous_re
        filter_upwards [hopen.mem_nhds hpm_re] with z hz
        exact gammaPochhammerRatio_eq_ascPochhammer_div hz
      have hd_gam : DifferentiableAt ℂ (fun z : ℂ ↦ gammaPochhammerRatio z (p + m)) w :=
        (((Polynomial.differentiable _ w).div_const _).congr_of_eventuallyEq hev_g)
      have hne1 : w + ((p + m : ℕ) : ℂ) ≠ 1 := by
        intro h1
        have hre := congr_arg Complex.re h1
        have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
        push_cast at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hd_zeta : DifferentiableAt ℂ
          (fun z : ℂ ↦ riemannZeta (z + ((p + m : ℕ) : ℂ)) - 1) w :=
        ((differentiableAt_riemannZeta hne1).comp w
          (differentiableAt_id.add (differentiableAt_const _))).sub (differentiableAt_const 1)
      exact (((differentiableAt_const _).mul hd_gam).mul hd_zeta).differentiableWithinAt
    exact (Complex.differentiableOn_tsum_of_summable_norm hu hdiff_m Metric.isOpen_ball
      hbd).differentiableAt (Metric.ball_mem_nhds 0 hr)
  have hd_sum : deriv (fun w : ℂ ↦ 1 / (w - 1) + zetaRationalPoly p w +
      ∑' m : ℕ, ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio w (p + m) *
        (riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1)) 0 =
      -1 + deriv (zetaRationalPoly p) 0 +
        deriv (fun w : ℂ ↦ ∑' m : ℕ, ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) *
          gammaPochhammerRatio w (p + m) * (riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1)) 0 := by
    have h := ((hd_pole.add hd_poly.hasDerivAt).add hd_ser_diff.hasDerivAt).deriv
    exact h
  rw [hd_sum]
  congr 1
  have hhs := hasSum_deriv_zetaSeries (by omega) h0_half
  rw [← hhs.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have hd_gam := hasDerivAt_gammaPochhammerRatio_zero (k := p + m) (by omega)
  have hgam0 : gammaPochhammerRatio 0 (p + m) = 0 := by
    rw [gammaPochhammerRatio_eq_ascPochhammer_div (by
      simp only [Complex.zero_re, Left.neg_neg_iff]
      exact_mod_cast (show 0 < p + m by omega)),
      show p + m = (p + m - 1) + 1 by omega, ascPochhammer_succ_left]
    simp
  have hne1 : (0 : ℂ) + ((p + m : ℕ) : ℂ) ≠ 1 := by
    rw [zero_add]
    exact_mod_cast (show p + m ≠ 1 by omega)
  have hd_zeta : DifferentiableAt ℂ (fun w : ℂ ↦ riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1) 0 :=
    ((differentiableAt_riemannZeta hne1).comp (0 : ℂ)
      (differentiableAt_id.add (differentiableAt_const _))).sub (differentiableAt_const 1)
  have hd_term : deriv (fun w : ℂ ↦ ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) *
      gammaPochhammerRatio w (p + m) * (riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1)) 0 =
      ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * (1 / (((p + m : ℕ) : ℂ) * (((p + m : ℕ) : ℂ) + 1))) *
        (riemannZeta (0 + ((p + m : ℕ) : ℂ)) - 1) +
      ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio 0 (p + m) *
        deriv (fun w : ℂ ↦ riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1) 0 :=
    ((hd_gam.const_mul ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ)).mul hd_zeta.hasDerivAt).deriv
  rw [hd_term, hgam0, mul_zero, zero_mul, add_zero, zero_add]
  ring

/-- Summability of the order-`p` series for `\zeta'(0)` when `p \ge 2`. -/
theorem summable_deriv_riemannZeta_zero_series {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun m : ℕ ↦ ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) /
      (((p + m : ℕ) : ℂ) * (((p + m : ℕ) : ℂ) + 1)) *
      (riemannZeta ((p + m : ℕ) : ℂ) - 1)) := by
  have h0_half : -((p - 1 : ℕ) : ℝ) < (0 : ℂ).re := by
    have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    simp only [Complex.zero_re]
    linarith
  have hsum := (hasSum_deriv_zetaSeries (by omega) h0_half).summable
  refine hsum.congr fun m ↦ ?_
  have hd_gam := hasDerivAt_gammaPochhammerRatio_zero (k := p + m) (by omega)
  have hgam0 : gammaPochhammerRatio 0 (p + m) = 0 := by
    rw [gammaPochhammerRatio_eq_ascPochhammer_div (by
      simp only [Complex.zero_re, Left.neg_neg_iff]
      exact_mod_cast (show 0 < p + m by omega)),
      show p + m = (p + m - 1) + 1 by omega, ascPochhammer_succ_left]
    simp
  have hne1 : (0 : ℂ) + ((p + m : ℕ) : ℂ) ≠ 1 := by
    rw [zero_add]
    exact_mod_cast (show p + m ≠ 1 by omega)
  have hd_zeta : DifferentiableAt ℂ (fun w : ℂ ↦ riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1) 0 :=
    ((differentiableAt_riemannZeta hne1).comp (0 : ℂ)
      (differentiableAt_id.add (differentiableAt_const _))).sub (differentiableAt_const 1)
  have hd_term : deriv (fun w : ℂ ↦ ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) *
      gammaPochhammerRatio w (p + m) * (riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1)) 0 =
      ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * (1 / (((p + m : ℕ) : ℂ) * (((p + m : ℕ) : ℂ) + 1))) *
        (riemannZeta (0 + ((p + m : ℕ) : ℂ)) - 1) +
      ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio 0 (p + m) *
        deriv (fun w : ℂ ↦ riemannZeta (w + ((p + m : ℕ) : ℂ)) - 1) 0 :=
    ((hd_gam.const_mul ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ)).mul hd_zeta.hasDerivAt).deriv
  rw [hd_term, hgam0, mul_zero, zero_mul, add_zero, zero_add]
  ring

/-- Evaluation of the order-`p` master series at any non-positive integer `s = -n` inside
`\mathrm{Re}\, s > -(p - 1)` (`n + 1 < p`): the infinite series vanishes identically, leaving
`\zeta(-n) = 1 / (-n - 1) + Q_p(-n)`. -/
theorem riemannZeta_neg_nat_of_master_series {p n : ℕ} (hn : n + 1 < p) :
    riemannZeta (-(n : ℂ)) = 1 / (-(n : ℂ) - 1) + zetaRationalPoly p (-(n : ℂ)) := by
  have hs : -((p - 1 : ℕ) : ℝ) < (-(n : ℂ)).re := by
    simp only [Complex.neg_re, Complex.natCast_re, neg_lt_neg_iff, Nat.cast_lt]
    omega
  have hs1 : -(n : ℂ) ≠ 1 := by
    intro h1
    have hre := congr_arg Complex.re h1
    simp only [Complex.neg_re, Complex.natCast_re, Complex.one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [riemannZeta_master_series_identity (by omega : 1 ≤ p) hs hs1]
  have hzero : ∀ m : ℕ,
      ((zetaSeriesCoeff p (p + m) : ℚ) : ℂ) * gammaPochhammerRatio (-(n : ℂ)) (p + m) *
        (riemannZeta (-(n : ℂ) + ((p + m : ℕ) : ℂ)) - 1) = 0 := by
    intro m
    have hre : -((p + m : ℕ) : ℝ) < (-(n : ℂ)).re := by
      simp only [Complex.neg_re, Complex.natCast_re, neg_lt_neg_iff, Nat.cast_lt]
      omega
    rw [gammaPochhammerRatio_eq_ascPochhammer_div hre,
      ascPochhammer_eval_neg_natCast_of_lt (by omega : n < p + m), zero_div, mul_zero, zero_mul]
  simp_rw [hzero]
  simp

end Papers.arxiv_2605_28610
