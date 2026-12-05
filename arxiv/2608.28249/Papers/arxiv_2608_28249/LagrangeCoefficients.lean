module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dymowski, "Lattice points in
   high-dimensional $\ell^q$ balls with small radii", arXiv:2608.28249,
   https://arxiv.org/abs/2608.28249. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Papers.arxiv_2608_28249.LagrangeInversionBounds

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Exact Lagrange–Bürmann Coefficients, First-Order Approximation, and Errata Counterexamples

Exact initial Taylor coefficients $a_{1,q} = \dots = a_{2^q-1,q} = 1/2$ and
$a_{2^q,q} = 1/2 - 2^{q - 2^q}$ via `PowerSeries.lagrangeSeries`, the first-order approximation
$r_q(\alpha) = \alpha/2 + O(\alpha^2)$ and bounds $\alpha/4 < r < \alpha < 1/4$ (`rem_r_approx`),
and formal counterexamples for two source discrepancies in `thm:3.6` and `rem_r_function`.

## Main declarations

- `Papers.arxiv_2608_28249.isUnit_constantCoeff_hq_mul_inv_deriv`,
  `Papers.arxiv_2608_28249.rSeries_eq_lagrangeSeries`: algebraic bridge identifying
  `rSeries q` with `PowerSeries.lagrangeSeries (hqSeries q * (d⁄dX (hqSeries q))⁻¹)`.
- `Papers.arxiv_2608_28249.rCoeff_eq_half`, `Papers.arxiv_2608_28249.rCoeff_one`,
  `Papers.arxiv_2608_28249.rCoeff_two_pow`: exact Taylor coefficients of $r_q(\alpha)$ up to
  order $2^q$.
- `Papers.arxiv_2608_28249.norm_invHq_sub_half_le`,
  `Papers.arxiv_2608_28249.invHq_bounds_of_pos`: first-order approximation and
  $\alpha/4 < r < \alpha$.
- `Papers.arxiv_2608_28249.thm_3_6_nonpos_alpha_counterexample`,
  `Papers.arxiv_2608_28249.rem_r_function_cauchy_power_counterexample`:
  counterexamples for $\alpha \le 0$ and the $z^{-(k+1)}$ integrand exponent.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.28249`, Section 3):
- `\label{thm:3.6}` (lines 291–314): `rSeries_eq_lagrangeSeries`, `rCoeff_eq_half`, `rCoeff_one`,
  `rCoeff_two_pow`.
- `\label{rem_r_approx}` (lines 335–344): `norm_invHq_sub_half_le`, `invHq_bounds_of_pos`.

## Formalization Notes

- Proposition `\label{thm:3.6}` (`main.tex:293-297`) writes `|\alpha| < c_1` for a solution
  `r \in (0, 1)`; formalized in repaired form for `0 < \alpha` while refuting `\alpha \le 0` in
  `thm_3_6_nonpos_alpha_counterexample`.
- Remark `\label{rem_r_function}` (`main.tex:328`) writes `z^{-(k+1)}` in the Cauchy integral for
  the `(k-1)`-th derivative; repaired to `z^{-k}` in `rCoeff_eq_circleIntegral` and refuted for
  `q = 2, k = 1` in `rem_r_function_cauchy_power_counterexample`.
-/

public section

open Filter Finset Metric Set Topology
open scoped BigOperators ENNReal PowerSeries Real

namespace Papers.arxiv_2608_28249

/-! ### 1. Exact Taylor Coefficients via `PowerSeries.lagrangeSeries` -/

section ExactCoefficients

/-- Unit constant coefficient property for `hqSeries q * (d⁄dX (hqSeries q))⁻¹` (`1 ≤ q`). -/
theorem isUnit_constantCoeff_hq_mul_inv_deriv {q : ℕ} (hq1 : 1 ≤ q) :
    IsUnit (PowerSeries.constantCoeff (hqSeries q * (d⁄dX (hqSeries q))⁻¹)) := by
  rw [map_mul, constantCoeff_hqSeries, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h0 : PowerSeries.constantCoeff (d⁄dX (hqSeries q)) = 2 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative, zero_add,
      Nat.cast_zero, zero_add, mul_one, coeff_one_hqSeries hq1]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, h0]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

private lemma coeff_rSeries_eq_lagrangeSeries {q : ℕ} (hq2 : 2 ≤ q) (k : ℕ) :
    rCoeff q k =
      PowerSeries.coeff k (PowerSeries.lagrangeSeries (hqSeries q * (d⁄dX (hqSeries q))⁻¹)
        (isUnit_constantCoeff_hq_mul_inv_deriv (by omega : 1 ≤ q))) := by
  have hq1 : 1 ≤ q := by omega
  let Φ : ℝ⟦X⟧ := hqSeries q * (d⁄dX (hqSeries q))⁻¹
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [rCoeff_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_lagrangeSeries]
  · let g : ℂ → ℂ := fun z ↦ hq q z / deriv (hq q) z
    let G : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
    have hsub1 : Metric.ball (0 : ℂ) (1 / 16) ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.ball_subset_ball (by norm_num)
    have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (1 / 16)) := fun z hz ↦ by
      have hzn : ‖z‖ ≤ 1 / 16 := by
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact hz.le
      exact ((hq_analyticOnNhd q).mono hsub1 z hz).div
        ((hq_analyticOnNhd q).deriv.mono hsub1 z hz) (deriv_hq_ne_zero hq2 hzn)
    have hG_disc : G.OnOpenDisc (1 / 16) :=
      PowerSeries.onOpenDisc_of_le_radius (PowerSeries.le_radius_taylorMk (by norm_num) hg_an)
    have hG_ev : ∀ {z : ℂ}, ‖z‖ < 1 / 16 → G.evalAt z = g z := fun {z} hz ↦ by
      have hs1 := PowerSeries.hasSum_taylorMk hg_an
        (by simpa [Metric.mem_ball, dist_zero_right] using hz)
      have hs2 : HasSum (fun n : ℕ ↦ PowerSeries.coeff n G * z ^ n) (G.evalAt z) :=
        (hG_disc.hasSum_evalAt hz).congr_fun fun n ↦ by simp [smul_eq_mul]
      have hs1' : HasSum (fun n : ℕ ↦ PowerSeries.coeff n G * z ^ n) (g z) :=
        hs1.congr_fun fun n ↦ by simp [G]
      exact hs2.unique hs1'
    let H : ℂ⟦X⟧ := (hqSeries q).map (algebraMap ℝ ℂ)
    let D : ℂ⟦X⟧ := (d⁄dX (hqSeries q)).map (algebraMap ℝ ℂ)
    have hH_disc : H.OnOpenDisc (1 / 16) := ((hqSeries_onOpenDisc q).map_ofReal).mono (by norm_num)
    have hD_disc : D.OnOpenDisc (1 / 16) :=
      ((hqSeries_onOpenDisc q).derivative.map_ofReal).mono (by norm_num)
    have hGD_eq_H : G * D = H := by
      have hcongr : (G * D).evalAt =ᶠ[𝓝 (0 : ℂ)] H.evalAt :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 16))
          fun z hz ↦ by
            have hz' : ‖z‖ < 1 / 16 := by simpa [Metric.mem_ball, dist_zero_right] using hz
            rw [hG_disc.evalAt_mul hD_disc hz', hG_ev hz', PowerSeries.evalAt_map_algebraMap,
              PowerSeries.evalAt_map_algebraMap]
            dsimp [g, D, H]
            rw [← (hasDerivAt_hq q (hz'.trans (by norm_num))).deriv, ← hq_def]
            exact div_mul_cancel₀ _ (deriv_hq_ne_zero hq2 hz'.le)
      have hser := ((PowerSeries.hasFPowerSeriesOnBall_evalAt_of_onOpenDisc
        (by norm_num : (0 : ℝ) < 1 / 16) (hG_disc.mul hD_disc)).hasFPowerSeriesAt.congr
        hcongr).eq_formalMultilinearSeries (PowerSeries.hasFPowerSeriesOnBall_evalAt_of_onOpenDisc
          (by norm_num : (0 : ℝ) < 1 / 16) hH_disc).hasFPowerSeriesAt
      ext n
      exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hser) n
    have hD_inv : D * ((d⁄dX (hqSeries q))⁻¹).map (algebraMap ℝ ℂ) = 1 := by
      have hD0 : PowerSeries.constantCoeff (d⁄dX (hqSeries q)) ≠ 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative, zero_add,
          Nat.cast_zero, zero_add, mul_one, coeff_one_hqSeries hq1]
        norm_num
      simpa [D] using congrArg (PowerSeries.map (algebraMap ℝ ℂ))
        (PowerSeries.mul_inv_cancel (d⁄dX (hqSeries q)) hD0)
    have hG_eq : G = Φ.map (algebraMap ℝ ℂ) := by
      calc
        G = G * (D * ((d⁄dX (hqSeries q))⁻¹).map (algebraMap ℝ ℂ)) := by rw [hD_inv, mul_one]
        _ = (G * D) * ((d⁄dX (hqSeries q))⁻¹).map (algebraMap ℝ ℂ) := (mul_assoc _ _ _).symm
        _ = Φ.map (algebraMap ℝ ℂ) := by rw [hGD_eq_H]; dsimp [Φ]; rw [map_mul]
    have hGk_coeff : PowerSeries.coeff (k - 1) (G ^ k) =
        ((k - 1).factorial : ℂ)⁻¹ * iteratedDeriv (k - 1) (fun z ↦ g z ^ k) 0 := by
      have hfps_gk := PowerSeries.hasFPowerSeriesOnBall_evalAt_of_onOpenDisc
        (by norm_num : (0 : ℝ) < 1 / 16) (hG_disc.pow k)
      have heval : ∀ (m : ℕ) {z : ℂ}, ‖z‖ < 1 / 16 → (G ^ m).evalAt z = (G.evalAt z) ^ m := by
        intro m z hz
        induction m with
        | zero => simp
        | succ m ihm => rw [pow_succ, (hG_disc.pow m).evalAt_mul hG_disc hz, ihm, pow_succ]
      have heq_fn : (G ^ k).evalAt =ᶠ[𝓝 (0 : ℂ)] fun z ↦ g z ^ k :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 16))
          fun z hz ↦ by
            have hz' : ‖z‖ < 1 / 16 := by simpa [Metric.mem_ball, dist_zero_right] using hz
            rw [heval k hz', hG_ev hz']
      have hfps_pow := hfps_gk.hasFPowerSeriesAt.congr heq_fn
      have hcoeff_pow : PowerSeries.coeff (k - 1) (G ^ k) =
          ((k - 1).factorial : ℂ)⁻¹ * iteratedDeriv (k - 1) (G ^ k).evalAt 0 :=
        (PowerSeries.coeff_taylorMk_eq_of_hasFPowerSeriesOnBall hfps_gk (k - 1)).symm
      rw [hcoeff_pow, Filter.EventuallyEq.iteratedDeriv_eq (k - 1) heq_fn]
    have hcm := congrArg (PowerSeries.coeff (k - 1)) (show G ^ k = (Φ ^ k).map (algebraMap ℝ ℂ) by
      rw [hG_eq, map_pow])
    rw [PowerSeries.coeff_map, hGk_coeff] at hcm
    have hfac : k.factorial = k * (k - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hk]
      rw [Nat.factorial_succ, Nat.sub_add_cancel hk]
    have hcoeff_real :
        ((rCoeff q k : ℝ) : ℂ) = (((k : ℝ)⁻¹ * PowerSeries.coeff (k - 1) (Φ ^ k) : ℝ) : ℂ) := by
      rw [coe_rCoeff_eq_iteratedDeriv hq2 hk, hfac, Nat.cast_mul, mul_inv, mul_assoc]
      change (k : ℂ)⁻¹ * (((k - 1).factorial : ℂ)⁻¹ *
        iteratedDeriv (k - 1) (fun z : ℂ ↦ g z ^ k) 0) = _
      rw [hcm]
      simp [Complex.coe_algebraMap]
    have hreal := Complex.ofReal_injective hcoeff_real
    have hlag := PowerSeries.coeff_succ_lagrangeSeries Φ
      (isUnit_constantCoeff_hq_mul_inv_deriv hq1) (k - 1)
    have hrat : (algebraMap ℚ ℝ) (1 / (((k - 1 : ℕ) : ℚ) + 1)) = (k : ℝ)⁻¹ := by
      rw [show (((k - 1 : ℕ) : ℚ) + 1) = (k : ℚ) by exact_mod_cast Nat.sub_add_cancel hk]
      simp [one_div]
    rw [Nat.sub_add_cancel hk, hrat] at hlag
    exact hreal.trans hlag.symm

/-- Bridge equating `rSeries q` with `PowerSeries.lagrangeSeries` of
`hqSeries q * (d⁄dX (hqSeries q))⁻¹`. -/
theorem rSeries_eq_lagrangeSeries {q : ℕ} (hq2 : 2 ≤ q) :
    rSeries q = PowerSeries.lagrangeSeries (hqSeries q * (d⁄dX (hqSeries q))⁻¹)
      (isUnit_constantCoeff_hq_mul_inv_deriv (by omega : 1 ≤ q)) := by
  ext k
  rw [coeff_rSeries, coeff_rSeries_eq_lagrangeSeries hq2 k]

private lemma trunc_hqSeries_eq {q : ℕ} (hq2 : 2 ≤ q) :
    PowerSeries.trunc (2 ^ q) (hqSeries q) =
      PowerSeries.trunc (2 ^ q) (1 + 2 * PowerSeries.X) := by
  rw [PowerSeries.trunc_eq_trunc_iff]
  intro n hn
  rw [coeff_hqSeries]
  rcases n with _ | _ | n
  · simp [hqCoeff_zero]
  · simp [hqCoeff_one (by omega : 1 ≤ q)]
  · have hnot : ¬∃ k : ℕ, k ^ q = n + 2 := by
      rintro ⟨k, hk⟩
      rcases k with _ | _ | k
      · rw [Nat.zero_pow (by omega : 0 < q)] at hk; omega
      · rw [Nat.one_pow] at hk; omega
      · have hle : 2 ^ q ≤ (k + 2) ^ q := Nat.pow_le_pow_left (by omega) q
        rw [show k + 1 + 1 = k + 2 by omega] at hk
        omega
    rw [hqCoeff_eq_zero_of_not_pow (by omega : 1 ≤ q) hnot]
    simp [PowerSeries.coeff_X]

private lemma trunc_deriv_hqSeries_eq {q : ℕ} (hq2 : 2 ≤ q) :
    PowerSeries.trunc (2 ^ q) (d⁄dX (hqSeries q)) =
      PowerSeries.trunc (2 ^ q)
        (2 * (1 + PowerSeries.C ((2 ^ q : ℕ) : ℝ) * PowerSeries.X ^ (2 ^ q - 1))) := by
  have hN4 : 4 ≤ 2 ^ q :=
    (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hq2)
  rw [PowerSeries.trunc_eq_trunc_iff]
  intro m hm
  rw [PowerSeries.coeff_derivative, coeff_hqSeries,
    show (2 : ℝ⟦X⟧) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2),
    PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [zero_add, Nat.cast_zero, zero_add, mul_one, hqCoeff_one (by omega : 1 ≤ q)]
    simp [show (0 : ℕ) ≠ 2 ^ q - 1 by omega]
  · by_cases hmN : m = 2 ^ q - 1
    · subst hmN
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ q), hqCoeff_pow q 2 (by omega : 1 ≤ q)]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
      rw [ite_eq_right (by omega)]
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ q)]
      push_cast
      ring
    · have hnot : ¬∃ k : ℕ, k ^ q = m + 1 := by
        rintro ⟨k, hk⟩
        rcases k with _ | _ | k
        · rw [Nat.zero_pow (by omega : 0 < q)] at hk; omega
        · rw [Nat.one_pow] at hk; omega
        · have hle : 2 ^ q ≤ (k + 2) ^ q := Nat.pow_le_pow_left (by omega) q
          rw [show k + 1 + 1 = k + 2 by omega] at hk
          omega
      rw [hqCoeff_eq_zero_of_not_pow (by omega : 1 ≤ q) hnot]
      simp [hm0.ne', hmN]

private lemma trunc_hqPhiSeries_eq {q : ℕ} (hq2 : 2 ≤ q) :
    PowerSeries.trunc (2 ^ q) (hqSeries q * (d⁄dX (hqSeries q))⁻¹) =
      PowerSeries.trunc (2 ^ q)
        (PowerSeries.C (1 / 2 : ℝ) + PowerSeries.X -
          PowerSeries.C (((2 ^ q : ℕ) : ℝ) / 2) * PowerSeries.X ^ (2 ^ q - 1)) := by
  let N := 2 ^ q
  have hN4 : 4 ≤ N := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hq2)
  let A : ℝ⟦X⟧ := 2 * (1 + PowerSeries.C (N : ℝ) * PowerSeries.X ^ (N - 1))
  let B : ℝ⟦X⟧ := PowerSeries.C (1 / 2 : ℝ) * (1 - PowerSeries.C (N : ℝ) * PowerSeries.X ^ (N - 1))
  have h2 : (2 : ℝ⟦X⟧) * PowerSeries.C (1 / 2 : ℝ) = 1 := by
    ext n; rcases n with _ | n <;> simp [PowerSeries.coeff_C]
  have hAB : PowerSeries.trunc N (A * B) = PowerSeries.trunc N (1 : ℝ⟦X⟧) := by
    have hmul : A * B = 1 - PowerSeries.C ((N : ℝ) ^ 2) * PowerSeries.X ^ (2 * (N - 1)) := by
      dsimp [A, B]
      calc
        2 * (1 + PowerSeries.C (N : ℝ) * PowerSeries.X ^ (N - 1)) *
            (PowerSeries.C (1 / 2 : ℝ) * (1 - PowerSeries.C (N : ℝ) * PowerSeries.X ^ (N - 1)))
          = (2 * PowerSeries.C (1 / 2 : ℝ)) *
              ((1 + PowerSeries.C (N : ℝ) * PowerSeries.X ^ (N - 1)) *
                (1 - PowerSeries.C (N : ℝ) * PowerSeries.X ^ (N - 1))) := by ring
        _ = 1 - PowerSeries.C ((N : ℝ) ^ 2) * PowerSeries.X ^ (2 * (N - 1)) := by
            rw [h2, one_mul, ← sq_sub_sq, one_pow, mul_pow, ← map_pow, ← pow_mul,
              mul_comm (N - 1) 2]
    rw [hmul, PowerSeries.trunc_eq_trunc_iff]
    intro m hm
    rw [map_sub, PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega), sub_zero]
  have hAinv : PowerSeries.trunc N A⁻¹ = PowerSeries.trunc N B := by
    have hB_eq : PowerSeries.trunc N (B * (A * A⁻¹)) = PowerSeries.trunc N B := by
      have hA0 : PowerSeries.constantCoeff A ≠ 0 := by
        dsimp [A]
        rw [map_mul, map_add, map_one, map_ofNat, map_mul, PowerSeries.constantCoeff_C, map_pow,
          PowerSeries.constantCoeff_X, zero_pow (by omega)]
        norm_num
      rw [PowerSeries.mul_inv_cancel A hA0, mul_one]
    have hBA_eq : PowerSeries.trunc N ((B * A) * A⁻¹) = PowerSeries.trunc N A⁻¹ := by
      rw [← PowerSeries.trunc_trunc_mul (f := B * A) (g := A⁻¹), mul_comm B A, hAB,
        PowerSeries.trunc_trunc_mul, one_mul]
    rw [← mul_assoc] at hB_eq
    exact hBA_eq.symm.trans hB_eq
  have hd_inv : PowerSeries.trunc N ((d⁄dX (hqSeries q))⁻¹) = PowerSeries.trunc N B :=
    (PowerSeries.trunc_inv_eq_of_trunc_eq (trunc_deriv_hqSeries_eq hq2)).trans hAinv
  have hphi := PowerSeries.trunc_mul_eq_of_trunc_eq (trunc_hqSeries_eq hq2) hd_inv
  have hprod : (1 + 2 * PowerSeries.X) * B =
      (PowerSeries.C (1 / 2 : ℝ) + PowerSeries.X -
        PowerSeries.C ((N : ℝ) / 2) * PowerSeries.X ^ (N - 1)) -
        PowerSeries.C (N : ℝ) * PowerSeries.X ^ N := by
    dsimp [B]
    have hCX : (1 + 2 * PowerSeries.X) * PowerSeries.C (1 / 2 : ℝ) =
        PowerSeries.C (1 / 2 : ℝ) + PowerSeries.X := by
      ext n; rcases n with _ | _ | n <;> simp [PowerSeries.coeff_X]
    have hN2 : PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C (N : ℝ) =
        PowerSeries.C ((N : ℝ) / 2) := by
      rw [← map_mul]; congr 1; ring
    have hXN : (PowerSeries.X : ℝ⟦X⟧) * PowerSeries.X ^ (N - 1) = PowerSeries.X ^ N := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ N), pow_succ']
    calc
      (1 + 2 * PowerSeries.X) *
          (PowerSeries.C (1 / 2 : ℝ) * (1 - PowerSeries.C (N : ℝ) * PowerSeries.X ^ (N - 1)))
        = ((1 + 2 * PowerSeries.X) * PowerSeries.C (1 / 2 : ℝ)) *
            (1 - PowerSeries.C (N : ℝ) * PowerSeries.X ^ (N - 1)) := by ring
      _ = (PowerSeries.C (1 / 2 : ℝ) + PowerSeries.X) -
            (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C (N : ℝ)) * PowerSeries.X ^ (N - 1) -
            PowerSeries.C (N : ℝ) * (PowerSeries.X * PowerSeries.X ^ (N - 1)) := by rw [hCX]; ring
      _ = _ := by rw [hN2, hXN]
  rw [hphi, hprod, PowerSeries.trunc_eq_trunc_iff]
  intro m hm
  rw [map_sub, PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega), sub_zero]

private lemma coeff_sub_one_pow_psi {N k : ℕ} (hN4 : 4 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    PowerSeries.coeff (k - 1)
      ((PowerSeries.C (1 / 2 : ℝ) + PowerSeries.X -
        PowerSeries.C ((N : ℝ) / 2) * PowerSeries.X ^ (N - 1)) ^ k) =
      if k < N then (k : ℝ) / 2 else (N : ℝ) / 2 - (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ N := by
  let L : ℝ⟦X⟧ := PowerSeries.C (1 / 2 : ℝ) + PowerSeries.X
  let E : ℝ⟦X⟧ := -(PowerSeries.C ((N : ℝ) / 2) * PowerSeries.X ^ (N - 1))
  change PowerSeries.coeff (k - 1) ((L + E) ^ k) = _
  rw [add_comm L E, add_pow, map_sum]
  have h_ge2 : ∀ j ∈ Finset.range (k + 1), 2 ≤ j →
      PowerSeries.coeff (k - 1) (E ^ j * L ^ (k - j) * (k.choose j : ℝ⟦X⟧)) = 0 := by
    intro j _ hj2
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj2
    have hE2 : E ^ (j' + 2) = PowerSeries.X ^ (2 * (N - 1)) *
        ((-1 : ℝ⟦X⟧) ^ (j' + 2) * PowerSeries.C ((N : ℝ) / 2) ^ (j' + 2) *
          PowerSeries.X ^ (j' * (N - 1))) := by
      dsimp [E]
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow, pow_add _ j' 2, pow_mul, ← pow_mul, mul_comm j' _]
      ring
    have hfac : E ^ (j' + 2) * L ^ (k - (j' + 2)) * (k.choose (j' + 2) : ℝ⟦X⟧) =
        PowerSeries.X ^ (2 * (N - 1)) *
          ((-1 : ℝ⟦X⟧) ^ (j' + 2) * PowerSeries.C ((N : ℝ) / 2) ^ (j' + 2) *
            PowerSeries.X ^ (j' * (N - 1)) * L ^ (k - (j' + 2)) *
            (k.choose (j' + 2) : ℝ⟦X⟧)) := by
      rw [hE2]; ring
    rw [hfac, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have hL_pow : ∀ m i : ℕ,
      PowerSeries.coeff i (L ^ m) = (m.choose i : ℝ) * (1 / 2 : ℝ) ^ (m - i) := by
    intro m i
    dsimp [L]
    rw [add_comm (PowerSeries.C (1 / 2 : ℝ)) PowerSeries.X, add_pow, map_sum]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        PowerSeries.coeff i (PowerSeries.X ^ j * PowerSeries.C (1 / 2 : ℝ) ^ (m - j) *
          (m.choose j : ℝ⟦X⟧)) =
          if i = j then (1 / 2 : ℝ) ^ (m - j) * (m.choose j : ℝ) else 0 := fun j _ ↦ by
      have hcast : (m.choose j : ℝ⟦X⟧) = PowerSeries.C (m.choose j : ℝ) :=
        (map_natCast (PowerSeries.C : ℝ →+* ℝ⟦X⟧) (m.choose j)).symm
      rw [← map_pow, mul_assoc, hcast, ← map_mul, mul_comm (PowerSeries.X ^ j) _,
        PowerSeries.coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    split_ifs with him
    · ring
    · rw [Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using him), Nat.cast_zero, zero_mul]
  have hk_range : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Ico 2 (k + 1))) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hk_range, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hrest : ∑ j ∈ Finset.Ico 2 (k + 1),
      PowerSeries.coeff (k - 1) (E ^ j * L ^ (k - j) * (k.choose j : ℝ⟦X⟧)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ h_ge2 j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      (Finset.mem_Ico.mp hj).1
  have hj0 : PowerSeries.coeff (k - 1) (E ^ 0 * L ^ (k - 0) * (k.choose 0 : ℝ⟦X⟧)) =
      (k : ℝ) / 2 := by
    have hk_choose : k.choose (k - 1) = k := by
      conv_lhs => arg 1; rw [← Nat.sub_add_cancel hk1]
      rw [Nat.choose_succ_self_right, Nat.sub_add_cancel hk1]
    rw [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
      hL_pow k (k - 1), show k - (k - 1) = 1 by omega, pow_one, hk_choose]
    ring
  have hj1 : PowerSeries.coeff (k - 1) (E ^ 1 * L ^ (k - 1) * (k.choose 1 : ℝ⟦X⟧)) =
      if k < N then 0 else -(N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ N := by
    rw [pow_one, Nat.choose_one_right]
    have hk_cast : (k : ℝ⟦X⟧) = PowerSeries.C (k : ℝ) :=
      (map_natCast (PowerSeries.C : ℝ →+* ℝ⟦X⟧) k).symm
    have hre : E * L ^ (k - 1) * (k : ℝ⟦X⟧) =
        PowerSeries.X ^ (N - 1) * (PowerSeries.C (-((k : ℝ) * (N : ℝ) / 2)) * L ^ (k - 1)) := by
      dsimp [E]
      rw [hk_cast]
      have hC_neg : -(PowerSeries.C ((N : ℝ) / 2) * PowerSeries.X ^ (N - 1)) * L ^ (k - 1) *
          PowerSeries.C (k : ℝ) =
          PowerSeries.X ^ (N - 1) * ((-(PowerSeries.C (k : ℝ) * PowerSeries.C ((N : ℝ) / 2))) *
            L ^ (k - 1)) := by ring
      rw [hC_neg, ← map_mul, ← map_neg, mul_div_assoc]
    rw [hre, PowerSeries.coeff_X_pow_mul']
    by_cases hklt : k < N
    · rw [ite_eq_right (by omega), ite_eq_left hklt]
    · obtain rfl : k = N := le_antisymm hkN (not_lt.mp hklt)
      rw [ite_eq_left (le_rfl), ite_eq_right (lt_irrefl _),
        Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        hL_pow (k - 1) 0, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul,
        show (1 / 2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
          ring]
      ring
  rw [hrest, add_zero, hj0, hj1]
  by_cases hklt : k < N
  · rw [ite_eq_left hklt, ite_eq_left hklt, add_zero]
  · obtain rfl : k = N := le_antisymm hkN (not_lt.mp hklt)
    rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    ring

/-- Exact first $2^q - 1$ Taylor coefficients of $r_q(\alpha)$ (`thm:3.6`): $a_{k,q} = 1/2$ for
$1 \le k \le 2^q - 1$. -/
theorem rCoeff_eq_half {q k : ℕ} (hq2 : 2 ≤ q) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ q - 1) :
    rCoeff q k = 1 / 2 := by
  have hN4 : 4 ≤ 2 ^ q := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hq2)
  have hk_lt : k < 2 ^ q := by omega
  have hlag := PowerSeries.coeff_succ_lagrangeSeries (hqSeries q * (d⁄dX (hqSeries q))⁻¹)
    (isUnit_constantCoeff_hq_mul_inv_deriv (by omega : 1 ≤ q)) (k - 1)
  have hrat : (algebraMap ℚ ℝ) (1 / (((k - 1 : ℕ) : ℚ) + 1)) = (k : ℝ)⁻¹ := by
    rw [show (((k - 1 : ℕ) : ℚ) + 1) = (k : ℚ) by exact_mod_cast Nat.sub_add_cancel hk1]
    simp [one_div]
  rw [Nat.sub_add_cancel hk1, hrat] at hlag
  have hcoeff := PowerSeries.coeff_eq_of_trunc_eq
    (PowerSeries.trunc_pow_eq_of_trunc_eq (trunc_hqPhiSeries_eq hq2) k) (by omega : k - 1 < 2 ^ q)
  have hc := coeff_sub_one_pow_psi hN4 hk1 hk_lt.le
  rw [ite_eq_left hk_lt] at hc
  rw [coeff_rSeries_eq_lagrangeSeries hq2 k, hlag, hcoeff, hc]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]

/-- Coefficient $a_{1,q} = 1/2$ for `2 ≤ q`. -/
@[simp, grind =]
theorem rCoeff_one {q : ℕ} (hq2 : 2 ≤ q) : rCoeff q 1 = 1 / 2 :=
  rCoeff_eq_half hq2 le_rfl (by
    have h4 : 4 ≤ 2 ^ q := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hq2)
    omega)

/-- Exact $2^q$-th Taylor coefficient of $r_q(\alpha)$ (`thm:3.6`):
$a_{2^q, q} = 1/2 - 2^{q - 2^q}$. -/
theorem rCoeff_two_pow {q : ℕ} (hq2 : 2 ≤ q) :
    rCoeff q (2 ^ q) = 1 / 2 - (2 : ℝ) ^ ((q : ℤ) - (2 ^ q : ℤ)) := by
  have hN4 : 4 ≤ 2 ^ q := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hq2)
  have hlag := PowerSeries.coeff_succ_lagrangeSeries (hqSeries q * (d⁄dX (hqSeries q))⁻¹)
    (isUnit_constantCoeff_hq_mul_inv_deriv (by omega : 1 ≤ q)) (2 ^ q - 1)
  have hrat : (algebraMap ℚ ℝ) (1 / (((2 ^ q - 1 : ℕ) : ℚ) + 1)) = ((2 ^ q : ℕ) : ℝ)⁻¹ := by
    rw [show (((2 ^ q - 1 : ℕ) : ℚ) + 1) = ((2 ^ q : ℕ) : ℚ) by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ q)]
    simp [one_div]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ q), hrat] at hlag
  have hcoeff := PowerSeries.coeff_eq_of_trunc_eq
    (PowerSeries.trunc_pow_eq_of_trunc_eq (trunc_hqPhiSeries_eq hq2) (2 ^ q))
    (by omega : 2 ^ q - 1 < 2 ^ q)
  have hc := coeff_sub_one_pow_psi hN4 (by omega : 1 ≤ 2 ^ q) le_rfl
  rw [ite_eq_right (lt_irrefl _)] at hc
  rw [coeff_rSeries_eq_lagrangeSeries hq2 (2 ^ q), hlag, hcoeff, hc]
  have hN0 : ((2 ^ q : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow_eq : (2 : ℝ) ^ ((q : ℤ) - (2 ^ q : ℤ)) = ((2 ^ q : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 ^ q) := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast,
      show (2 : ℤ) ^ q = ((2 ^ q : ℕ) : ℤ) from by norm_cast,
      zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
    push_cast
    ring
  rw [hpow_eq]
  field_simp [hN0]

end ExactCoefficients

/-! ### 2. First-Order Approximation (`rem_r_approx`) -/

section FirstOrderApprox

private lemma norm_invHq_sub_half_le_sharp {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ} (hα : ‖α‖ ≤ 1 / 128) :
    ‖invHq q α - α / 2‖ ≤ 10 * ‖α‖ ^ 2 := by
  have hsum := hasSum_rCoeff_mul_pow_invHq hq2 (hα.trans_lt (by norm_num))
  rw [← hasSum_nat_add_iff' 2, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  simp only [rCoeff_zero, Complex.ofReal_zero, pow_zero, mul_one, zero_add, rCoeff_one hq2,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, pow_one] at hsum
  rw [← show α / 2 = (1 / 2 : ℂ) * α by ring] at hsum
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 32 : ℝ) * (16 * ‖α‖) ^ 2 * (16 * ‖α‖) ^ k)
      ((1 / 32 : ℝ) * (16 * ‖α‖) ^ 2 / (1 - 16 * ‖α‖)) := by
    have h16 : ‖(16 * ‖α‖ : ℝ)‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]; linarith
    simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one h16).mul_left ((1 / 32 : ℝ) * (16 * ‖α‖) ^ 2)
  have hbd : ∀ k : ℕ, ‖(rCoeff q (k + 2) : ℂ) * α ^ (k + 2)‖ ≤
      (1 / 32 : ℝ) * (16 * ‖α‖) ^ 2 * (16 * ‖α‖) ^ k := fun k ↦ by
    have hrc := abs_rCoeff_le_inv_mul hq2 (by omega : 1 ≤ k + 2)
    have hrc_le : |rCoeff q (k + 2)| ≤ (1 / 32 : ℝ) * 16 ^ (k + 2) := by
      have hk2' : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      have hinv_le : ((k + 2 : ℕ) : ℝ)⁻¹ ≤ 1 / 2 :=
        (inv_anti₀ (by norm_num) hk2').trans_eq (one_div 2).symm
      calc
        |rCoeff q (k + 2)| ≤ ((k + 2 : ℕ) : ℝ)⁻¹ * 16 ^ (k + 1) := hrc
        _ ≤ (1 / 2 : ℝ) * 16 ^ (k + 1) := by gcongr
        _ = (1 / 32 : ℝ) * 16 ^ (k + 2) := by rw [pow_succ']; ring
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc
      |rCoeff q (k + 2)| * ‖α‖ ^ (k + 2)
        ≤ ((1 / 32 : ℝ) * 16 ^ (k + 2)) * ‖α‖ ^ (k + 2) :=
          mul_le_mul_of_nonneg_right hrc_le (pow_nonneg (norm_nonneg _) _)
      _ = (1 / 32 : ℝ) * (16 * ‖α‖) ^ 2 * (16 * ‖α‖) ^ k := by
          rw [mul_pow, mul_pow, pow_add _ k 2]; ring
  have hs_norm : Summable (fun k : ℕ ↦ ‖(rCoeff q (k + 2) : ℂ) * α ^ (k + 2)‖) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  have htsum_le :
      ‖invHq q α - α / 2‖ ≤ (1 / 32 : ℝ) * (16 * ‖α‖) ^ 2 / (1 - 16 * ‖α‖) := by
    rw [← hsum.tsum_eq]
    exact (norm_tsum_le_tsum_norm hs_norm).trans
      ((hs_norm.tsum_le_tsum hbd hgeom.summable).trans_eq hgeom.tsum_eq)
  have hden : (7 / 8 : ℝ) ≤ 1 - 16 * ‖α‖ := by linarith
  calc
    ‖invHq q α - α / 2‖ ≤ (1 / 32 : ℝ) * (16 * ‖α‖) ^ 2 / (1 - 16 * ‖α‖) := htsum_le
    _ ≤ (1 / 32 : ℝ) * (16 * ‖α‖) ^ 2 / (7 / 8) := by gcongr
    _ = (64 / 7 : ℝ) * ‖α‖ ^ 2 := by ring
    _ ≤ 10 * ‖α‖ ^ 2 := by gcongr; norm_num

/-- First-order quadratic error estimate `‖invHq q α - α / 2‖ ≤ 3072 * ‖α‖ ^ 2` for `2 ≤ q`
and `‖α‖ ≤ 1 / 128` (`rem_r_approx`). -/
theorem norm_invHq_sub_half_le {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ} (hα : ‖α‖ ≤ 1 / 128) :
    ‖invHq q α - α / 2‖ ≤ 3072 * ‖α‖ ^ 2 :=
  (norm_invHq_sub_half_le_sharp hq2 hα).trans (by gcongr; norm_num)

/-- Positivity and comparison bounds `α / 4 < (invHq q α).re < α < 1 / 4` for real
`0 < α ≤ 1 / 128` (`rem_r_approx`). -/
theorem invHq_bounds_of_pos {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 128) :
    α / 4 < (invHq q (α : ℂ)).re ∧ (invHq q (α : ℂ)).re < α ∧ α < 1 / 4 := by
  have hαc : ‖(α : ℂ)‖ ≤ 1 / 128 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hα0.le]; exact hα1
  have hsharp := norm_invHq_sub_half_le_sharp hq2 hαc
  rw [Complex.norm_real, Real.norm_of_nonneg hα0.le] at hsharp
  have hre : |(invHq q (α : ℂ)).re - α / 2| ≤ 10 * α ^ 2 := by
    have h1 : |(invHq q (α : ℂ)).re - α / 2| ≤ ‖invHq q (α : ℂ) - (α : ℂ) / 2‖ := by
      simpa using Complex.abs_re_le_norm (invHq q (α : ℂ) - (α : ℂ) / 2)
    exact h1.trans hsharp
  have hquad : 10 * α ^ 2 < α / 4 := by nlinarith
  have hbounds := abs_le.mp hre
  exact ⟨by linarith, by linarith, by linarith⟩

end FirstOrderApprox

/-! ### 3. Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Counterexample refuting Proposition `thm:3.6` (`main.tex:293-297`) for nonpositive `α ≤ 0`:
there is no `r ∈ (0, 1)` solving `r * h'_q(r) / h_q(r) = α`. -/
theorem thm_3_6_nonpos_alpha_counterexample {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα : α ≤ 0) :
    ¬ ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      r * (d⁄dX (hqSeries q)).evalAt r / (hqSeries q).evalAt r = α := by
  rintro ⟨r, hr, heq⟩
  have hr_norm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr.1.le]; exact hr.2
  have hh_pos : 0 < (hqSeries q).evalAt r := by
    have hs := (hqSeries_onOpenDisc q).hasSum_evalAt hr_norm
    simp_rw [smul_eq_mul] at hs
    rw [← hs.tsum_eq]
    have hle := hs.summable.le_tsum 0 fun n _ ↦ by
      rw [coeff_hqSeries]
      exact mul_nonneg (hqCoeff_nonneg q n) (pow_nonneg hr.1.le n)
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_hqSeries,
      pow_zero, mul_one] at hle
    linarith
  have hd_pos : 0 < (d⁄dX (hqSeries q)).evalAt r := by
    have hs := (hqSeries_onOpenDisc q).derivative.hasSum_evalAt hr_norm
    simp_rw [smul_eq_mul] at hs
    rw [← hs.tsum_eq]
    have hle := hs.summable.le_tsum 0 fun n _ ↦ by
      rw [PowerSeries.coeff_derivative, coeff_hqSeries]
      exact mul_nonneg (mul_nonneg (hqCoeff_nonneg q (n + 1)) (by positivity))
        (pow_nonneg hr.1.le n)
    exact (by norm_num : (0 : ℝ) < 2).trans_le
      (by simpa [PowerSeries.coeff_derivative, coeff_one_hqSeries (by omega : 1 ≤ q)] using hle)
  have hpos : 0 < r * (d⁄dX (hqSeries q)).evalAt r / (hqSeries q).evalAt r :=
    div_pos (mul_pos hr.1 hd_pos) hh_pos
  linarith

/-- Counterexample refuting Remark `rem_r_function` (`main.tex:327-328`) for `q = 2, k = 1`:
the literal Cauchy integral with `z ^ (k + 1)` has norm `2π`, giving normed ratio
`1 ≠ 1 / 2 = |a_{1,2}|` (and complex ratio `1 ≠ 1 / 2`). -/
theorem rem_r_function_cauchy_power_counterexample :
    (2 * Real.pi * (1 : ℝ))⁻¹ *
        ‖∮ z in C(0, (1 / 16 : ℝ)), (hq 2 z / deriv (hq 2) z) ^ 1 / z ^ (1 + 1)‖ ≠
      |rCoeff 2 1| ∧
    (2 * Real.pi * Complex.I * (1 : ℂ))⁻¹ *
        ∮ z in C(0, (1 / 16 : ℝ)), (hq 2 z / deriv (hq 2) z) ^ 1 / z ^ (1 + 1) ≠
      ((rCoeff 2 1 : ℝ) : ℂ) := by
  have hsub : Metric.closedBall (0 : ℂ) (1 / 16) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  let g : ℂ → ℂ := fun z ↦ hq 2 z / deriv (hq 2) z
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) (1 / 16)) := fun z hz ↦ by
    have hzn : ‖z‖ ≤ 1 / 16 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact ((hq_analyticOnNhd 2 z (hsub hz)).div ((hq_analyticOnNhd 2).deriv z (hsub hz))
      (deriv_hq_ne_zero (by norm_num) hzn)).differentiableAt.differentiableWithinAt
  have hcauchy := hg_diff.deriv_eq_smul_circleIntegral (by norm_num : (0 : ℝ) < 1 / 16)
  have hcongr :
      (∮ z in C(0, (1 / 16 : ℝ)), (1 / (z - 0) ^ 2) • g z) =
        ∮ z in C(0, (1 / 16 : ℝ)), (hq 2 z / deriv (hq 2) z) ^ 1 / z ^ (1 + 1) :=
    circleIntegral.integral_congr (by norm_num) fun z _ ↦ by
      simp only [g, sub_zero, smul_eq_mul, pow_one, one_div]; ring
  rw [hcongr] at hcauchy
  have hderiv_hq2 : deriv (deriv (hq 2)) 0 = 0 := by
    have hfps : HasFPowerSeriesOnBall (hq 2)
        (FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((hqCoeff 2 n : ℝ) : ℂ))
        0 (ENNReal.ofReal 1) := by
      convert PowerSeries.hasFPowerSeriesOnBall_evalAt_of_onOpenDisc one_pos
        (hqSeries_onOpenDisc 2).map_ofReal using 1
      · ext z; exact hq_eq_map_evalAt 2 z
      · simp
    have h2 := PowerSeries.coeff_taylorMk_eq_of_hasFPowerSeriesOnBall hfps 2
    have hnot : ¬∃ k : ℕ, k ^ 2 = 2 := by
      rintro ⟨k, hk⟩
      rcases k with _ | _ | k
      · norm_num at hk
      · norm_num at hk
      · have : 2 ^ 2 ≤ (k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        rw [show k + 1 + 1 = k + 2 by omega] at hk
        omega
    rw [hqCoeff_eq_zero_of_not_pow (by norm_num) hnot, Complex.ofReal_zero] at h2
    have h2' : iteratedDeriv 2 (hq 2) 0 = 0 := by
      simpa using (mul_eq_zero.mp h2).resolve_left (by norm_num)
    simpa [iteratedDeriv_succ'] using h2'
  have hderiv_g0 : deriv g 0 = 1 := by
    have h_hq := (hq_analyticOnNhd 2 0 (Metric.mem_ball_self one_pos)).differentiableAt
    have h_dhq := ((hq_analyticOnNhd 2).deriv 0 (Metric.mem_ball_self one_pos)).differentiableAt
    have hquo := h_hq.hasDerivAt.div h_dhq.hasDerivAt (deriv_hq_ne_zero (by norm_num) (by norm_num))
    rw [show g = hq 2 / deriv (hq 2) from rfl, hquo.deriv, hq_zero, deriv_hq_zero (by norm_num),
      hderiv_hq2]
    norm_num
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hLHS :
      (2 * Real.pi * Complex.I * (1 : ℂ))⁻¹ *
          ∮ z in C(0, (1 / 16 : ℝ)), (hq 2 z / deriv (hq 2) z) ^ 1 / z ^ (1 + 1) = 1 := by
    simp only [mul_one]
    rw [hcauchy, smul_eq_mul, hderiv_g0, mul_one]
    exact inv_mul_cancel₀ h2pi
  have hint_eq :
      ∮ z in C(0, (1 / 16 : ℝ)), (hq 2 z / deriv (hq 2) z) ^ 1 / z ^ (1 + 1) =
        2 * Real.pi * Complex.I := by
    have h := congrArg ((2 * (Real.pi : ℂ) * Complex.I) * ·) hLHS
    simp only [mul_one] at h
    rwa [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul] at h
  have hnorm_LHS :
      (2 * Real.pi * (1 : ℝ))⁻¹ *
          ‖∮ z in C(0, (1 / 16 : ℝ)), (hq 2 z / deriv (hq 2) z) ^ 1 / z ^ (1 + 1)‖ = 1 := by
    rw [hint_eq, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  refine ⟨?_, ?_⟩
  · rw [hnorm_LHS, rCoeff_one (by norm_num)]
    norm_num
  · rw [hLHS, rCoeff_one (by norm_num)]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2608_28249
