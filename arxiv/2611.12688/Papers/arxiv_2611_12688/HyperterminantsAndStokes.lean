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

public import Papers.arxiv_2611_12688.AppendixTheta
public import Papers.arxiv_2611_12688.HyperterminantKernels
public import Papers.arxiv_2611_12688.ResummationAndErrorBounds

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# $q$-Hyperterminants, Exact Resummations, Stokes Connection Formulas, and Error Bounds

This module formalizes §1.2–1.3 (`\eqref{Bqest}`, `\eqref{connectionsimple}`), §6
(`\eqref{vnmqrecurrence}`, `\eqref{yvnexpression}`, `\eqref{BorelLaplace}`, `\eqref{573}`,
`\eqref{connection}`, `\eqref{exactresummation}`, `\eqref{vnrecurrence}`, `\eqref{RNresummation}`),
and §7 Theorem 7.1 (`\eqref{RNbound0}`, `\eqref{RNboundC}` for $e = E$, and half-plane case for
$e = \theta$) of `arXiv:2611.12688v1` ("Second-Order Linear $q$-Difference Equations" by Daniel
Meikle and Adri Olde Daalhuis).
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

/-! ### Section 6: Hyperterminant Identities (`\eqref{vnmqrecurrence}`, `\eqref{vnequation}`,
  `\eqref{vnrecurrence}`) -/

section HyperterminantIdentities

private lemma vHyper_mul_pow_q_exp {q : ℂ} (hq_ne : q ≠ 0) (n m : ℕ) :
    q ^ (-((m : ℤ) ^ 2) - ((n : ℤ) - 1) * (m : ℤ)) *
      q ^ ((((n + m : ℕ) : ℤ) * (((n + m : ℕ) : ℤ) - 5)) / 2) *
      (q ^ m * q ^ ((-(m : ℤ)) * (-(m : ℤ) - 1) / 2)) =
      q ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) := by
  rw [← zpow_natCast q m, ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
  congr 1
  rw [show ((n : ℤ) - 5) = (n : ℤ) - (2 * 2 + 1) by ring,
    show (((n + m : ℕ) : ℤ) - 5) = ((n + m : ℕ) : ℤ) - (2 * 2 + 1) by ring,
    int_mul_sub_odd_div_two, int_mul_sub_odd_div_two]
  obtain ⟨a1, ha1⟩ := Int.even_mul_pred_self (n : ℤ)
  obtain ⟨a2, ha2⟩ := Int.even_mul_pred_self ((n + m : ℕ) : ℤ)
  obtain ⟨a3, ha3⟩ := Int.even_mul_pred_self (-(m : ℤ))
  have h1 : (n : ℤ) * ((n : ℤ) - 1) / 2 = a1 := by omega
  have h2 : ((n + m : ℕ) : ℤ) * (((n + m : ℕ) : ℤ) - 1) / 2 = a2 := by omega
  have h3 : -(m : ℤ) * (-(m : ℤ) - 1) / 2 = a3 := by omega
  have ha_rel : a2 = a1 + a3 + (n : ℤ) * m - m := by
    have h2m : 2 * a2 = 2 * (a1 + a3 + (n : ℤ) * m - m) := by push_cast at ha2; linarith
    omega
  rw [h1, h2, h3, ha_rel]; push_cast; linarith

/-- Scaling relation `\eqref{vnmqrecurrence}` for `vHyperE`:
$z^m v_{n,E}(z) = q^{-m^2 - (n-1)m} v_{n+m,E}(z q^m)$. -/
theorem vHyperE_mul_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z ^ m * vHyperE q n z =
      (q : ℂ) ^ (-((m : ℤ) ^ 2) - ((n : ℤ) - 1) * (m : ℤ)) *
        vHyperE q (n + m) (z * (q : ℂ) ^ m) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [vHyperE_def, vHyperE_def, ← mul_assoc (z ^ m), ← mul_assoc ((q : ℂ) ^ _),
    ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
  have harg : (t : ℂ) / ((q : ℂ) * (z * (q : ℂ) ^ m)) =
      (q : ℂ) ^ (-(m : ℤ)) * ((t : ℂ) / ((q : ℂ) * z)) := by
    rw [zpow_neg, zpow_natCast]; field_simp [hq_ne, hz]
  rw [harg, kappaE_qpow_mul hq0 hq1 (-(m : ℤ)) (div_ne_zero ht0 (mul_ne_zero hq_ne hz)),
    div_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have hexp_t : (t : ℂ) ^ (((n + m : ℕ) : ℤ) - 1) * ((t : ℂ) ^ m)⁻¹ =
      (t : ℂ) ^ ((n : ℤ) - 1) := by
    rw [← zpow_natCast (t : ℂ) m, ← zpow_neg, ← zpow_add₀ ht0]; congr 1; push_cast; omega
  calc z ^ m * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
          ((t : ℂ) ^ ((n : ℤ) - 1) * kappaE q ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ)))
      = z ^ m * ((q : ℂ) ^ (-((m : ℤ) ^ 2) - ((n : ℤ) - 1) * (m : ℤ)) *
          (q : ℂ) ^ ((((n + m : ℕ) : ℤ) * (((n + m : ℕ) : ℤ) - 5)) / 2) *
          ((q : ℂ) ^ m * (q : ℂ) ^ ((-(m : ℤ)) * (-(m : ℤ) - 1) / 2))) *
          (((t : ℂ) ^ (((n + m : ℕ) : ℤ) - 1) * ((t : ℂ) ^ m)⁻¹) *
            kappaE q ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ))) := by
        rw [vHyper_mul_pow_q_exp hq_ne n m, hexp_t]
    _ = _ := by field_simp [hq_ne, hz, ht0]; ring

/-- Scaling relation `\eqref{vnmqrecurrence}` for `vHyperTheta`:
$z^m v_{n,\theta}(z) = q^{-m^2 - (n-1)m} v_{n+m,\theta}(z q^m)$ for
$z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem vHyperTheta_mul_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n m : ℕ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    z ^ m * vHyperTheta q n z =
      (q : ℂ) ^ (-((m : ℤ) ^ 2) - ((n : ℤ) - 1) * (m : ℤ)) *
        vHyperTheta q (n + m) (z * (q : ℂ) ^ m) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [vHyperTheta_def, vHyperTheta_def, ← mul_assoc (z ^ m), ← mul_assoc ((q : ℂ) ^ _),
    ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
  have harg : (t : ℂ) / ((q : ℂ) * (z * (q : ℂ) ^ m)) =
      (q : ℂ) ^ (-(m : ℤ)) * ((t : ℂ) / ((q : ℂ) * z)) := by
    rw [zpow_neg, zpow_natCast]; field_simp [hq_ne, hz0]
  rw [harg, kappaTheta_qpow_mul hq0 hq1 (-(m : ℤ)) (div_ne_zero ht0 (mul_ne_zero hq_ne hz0)),
    div_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have hexp_t : (t : ℂ) ^ (((n + m : ℕ) : ℤ) - 1) * ((t : ℂ) ^ m)⁻¹ =
      (t : ℂ) ^ ((n : ℤ) - 1) := by
    rw [← zpow_natCast (t : ℂ) m, ← zpow_neg, ← zpow_add₀ ht0]; congr 1; push_cast; omega
  calc z ^ m * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
          ((t : ℂ) ^ ((n : ℤ) - 1) * kappaTheta q ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ)))
      = z ^ m * ((q : ℂ) ^ (-((m : ℤ) ^ 2) - ((n : ℤ) - 1) * (m : ℤ)) *
          (q : ℂ) ^ ((((n + m : ℕ) : ℤ) * (((n + m : ℕ) : ℤ) - 5)) / 2) *
          ((q : ℂ) ^ m * (q : ℂ) ^ ((-(m : ℤ)) * (-(m : ℤ) - 1) / 2))) *
          (((t : ℂ) ^ (((n + m : ℕ) : ℤ) - 1) * ((t : ℂ) ^ m)⁻¹) *
            kappaTheta q ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ))) := by
        rw [vHyper_mul_pow_q_exp hq_ne n m, hexp_t]
    _ = _ := by field_simp [hq_ne, hz0, ht0]; ring

/-- Scaling relation `\eqref{vnmqrecurrence}` for `vHyperDiscrete`:
$z^m v_{n,\lambda}(z) = q^{-m^2 - (n-1)m} v_{n+m,\lambda}(z q^m)$ away from the poles
$\lambda \ne -q^k$ and $\lambda / z \ne -q^k$. -/
theorem vHyperDiscrete_mul_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam : ℂ} (hlam : lam ≠ 0)
    (_hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k)) (n m : ℕ) {z : ℂ} (hz : z ≠ 0)
    (_hz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k)) :
    z ^ m * vHyperDiscrete q lam n z =
      (q : ℂ) ^ (-((m : ℤ) ^ 2) - ((n : ℤ) - 1) * (m : ℤ)) *
        vHyperDiscrete q lam (n + m) (z * (q : ℂ) ^ m) := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [vHyperDiscrete_def, vHyperDiscrete_def, ← mul_assoc (z ^ m), ← mul_assoc ((q : ℂ) ^ _),
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have harg : lam * (q : ℂ) ^ k / ((q : ℂ) * (z * (q : ℂ) ^ m)) =
      (q : ℂ) ^ (-(m : ℤ)) * (lam * (q : ℂ) ^ k / ((q : ℂ) * z)) := by
    rw [zpow_neg, zpow_natCast]; field_simp [hq_ne, hz]
  have hmu_ne : lam * (q : ℂ) ^ k / ((q : ℂ) * z) ≠ 0 :=
    div_ne_zero (mul_ne_zero hlam (zpow_ne_zero _ hq_ne)) (mul_ne_zero hq_ne hz)
  rw [harg, qThetaFn_qpow_mul hqnorm hq_ne (-(m : ℤ)) hmu_ne, neg_neg, zpow_natCast, div_pow,
    zpow_neg]
  have hexp_q : (q : ℂ) ^ (-((m : ℤ) ^ 2) - ((n : ℤ) - 1) * (m : ℤ)) *
      (q : ℂ) ^ ((((n + m : ℕ) : ℤ) * (((n + m : ℕ) : ℤ) - 5)) / 2) *
      (q : ℂ) ^ (-(m : ℤ) * (-(m : ℤ) - 1) / 2) * (q : ℂ) ^ m =
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) := by
    calc (q : ℂ) ^ (-((m : ℤ) ^ 2) - ((n : ℤ) - 1) * (m : ℤ)) *
          (q : ℂ) ^ ((((n + m : ℕ) : ℤ) * (((n + m : ℕ) : ℤ) - 5)) / 2) *
          (q : ℂ) ^ (-(m : ℤ) * (-(m : ℤ) - 1) / 2) * (q : ℂ) ^ m
        = (q : ℂ) ^ (-((m : ℤ) ^ 2) - ((n : ℤ) - 1) * (m : ℤ)) *
            (q : ℂ) ^ ((((n + m : ℕ) : ℤ) * (((n + m : ℕ) : ℤ) - 5)) / 2) *
            ((q : ℂ) ^ m * (q : ℂ) ^ ((-(m : ℤ)) * (-(m : ℤ) - 1) / 2)) := by ring
      _ = (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) := vHyper_mul_pow_q_exp hq_ne n m
  have hterm_q : (q : ℂ) ^ (k * ((n + m : ℕ) : ℤ)) =
      (q : ℂ) ^ (k * (n : ℤ)) * ((q : ℂ) ^ k) ^ m := by
    rw [← zpow_natCast ((q : ℂ) ^ k) m, ← zpow_mul, ← zpow_add₀ hq_ne]; congr 1; push_cast; ring
  rw [pow_add, hterm_q]
  have hqk_ne : (q : ℂ) ^ k ≠ 0 := zpow_ne_zero _ hq_ne
  calc z ^ m * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
          (lam ^ n * (q : ℂ) ^ (k * (n : ℤ)) /
            ((1 + lam * (q : ℂ) ^ k) * qThetaFn (q : ℂ) (lam * (q : ℂ) ^ k / ((q : ℂ) * z))))
      = z ^ m * ((q : ℂ) ^ (-((m : ℤ) ^ 2) - ((n : ℤ) - 1) * (m : ℤ)) *
          (q : ℂ) ^ ((((n + m : ℕ) : ℤ) * (((n + m : ℕ) : ℤ) - 5)) / 2) *
          (q : ℂ) ^ (-(m : ℤ) * (-(m : ℤ) - 1) / 2) * (q : ℂ) ^ m) *
          (lam ^ n * (q : ℂ) ^ (k * (n : ℤ)) /
            ((1 + lam * (q : ℂ) ^ k) * qThetaFn (q : ℂ) (lam * (q : ℂ) ^ k / ((q : ℂ) * z)))) := by
        rw [hexp_q]
    _ = _ := by field_simp [hlam, hq_ne, hz, hqk_ne]; ring

private lemma vHyper_succ_of_kappa {q : ℝ} (hq0 : 0 < q) {κ : ℂ → ℂ}
    (hκ_diff : DifferentiableOn ℂ κ Complex.slitPlane)
    (hκ_bd : ∀ {θ : ℝ}, 0 < θ → θ < Real.pi → ∀ k : ℤ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector θ, ‖w ^ k * κ w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (hκ_mom : ∀ m : ℤ, (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (m - 1) * κ (t : ℂ)) =
      (q : ℂ) ^ (-(m * (m - 1) / 2)))
    (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (q : ℂ) ^ ((((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 5)) / 2) *
        (∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (((n + 1 : ℕ) : ℤ) - 1) * κ ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ))) =
      (q : ℂ) ^ (-2 : ℤ) * z ^ n -
        (q : ℂ) ^ ((n : ℤ) - 2) *
          ((q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
            (∫ t in Set.Ioi (0 : ℝ),
              (t : ℂ) ^ ((n : ℤ) - 1) * κ ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ)))) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h_sum :
      (q : ℂ) ^ ((((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 5)) / 2) *
          (∫ t in Set.Ioi (0 : ℝ),
            (t : ℂ) ^ (((n + 1 : ℕ) : ℤ) - 1) * κ ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ))) +
        (q : ℂ) ^ ((n : ℤ) - 2) *
          ((q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
            (∫ t in Set.Ioi (0 : ℝ),
              (t : ℂ) ^ ((n : ℤ) - 1) * κ ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ)))) =
        (q : ℂ) ^ (-2 : ℤ) * z ^ n := by
    rw [zpow_mul_kappa_div_one_add_eq hq0 hκ_diff hκ_bd (n + 1) hz,
      zpow_mul_kappa_div_one_add_eq hq0 hκ_diff hκ_bd n hz]
    have hq_exp : (q : ℂ) ^ ((((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 3)) / 2) =
        (q : ℂ) ^ ((n : ℤ) - 2) * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * (q : ℂ) := by
      rw [← zpow_add₀ hq_ne, ← zpow_add_one₀ hq_ne]
      congr 1
      rw [show ((n : ℤ) - 3) = (n : ℤ) - (2 * 1 + 1) by ring,
        show (((n + 1 : ℕ) : ℤ) - 3) = ((n + 1 : ℕ) : ℤ) - (2 * 1 + 1) by ring,
        int_mul_sub_odd_div_two, int_mul_sub_odd_div_two]
      obtain ⟨m, hm⟩ := Int.even_mul_pred_self (n : ℤ)
      obtain ⟨m1, hm1⟩ := Int.even_mul_pred_self ((n + 1 : ℕ) : ℤ)
      have h1 : (n : ℤ) * ((n : ℤ) - 1) / 2 = m := by omega
      have h2 : ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) / 2 = m1 := by omega
      have hm_rel : m1 = m + n := by
        have : 2 * m1 = 2 * (m + n) := by push_cast at hm1; linarith
        omega
      rw [h1, h2, hm_rel]; push_cast; ring
    have h_int1 := integrableOn_Ioi_zpow_kappa_div_one_add hq0 hκ_diff
      (hκ_bd (θ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) (((n + 1 : ℕ) : ℤ) - 1))
      hz
    have h_int2 := integrableOn_Ioi_zpow_kappa_div_one_add hq0 hκ_diff
      (hκ_bd (θ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) ((n : ℤ) - 1)) hz
    have h_split :
        (q : ℂ) ^ ((((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 3)) / 2) * z ^ (n + 1) *
            (∫ τ in Set.Ioi (0 : ℝ),
              (τ : ℂ) ^ (((n + 1 : ℕ) : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z)) +
          (q : ℂ) ^ ((n : ℤ) - 2) * ((q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * z ^ n *
            (∫ τ in Set.Ioi (0 : ℝ),
              (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z))) =
        (q : ℂ) ^ ((n : ℤ) - 2) * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * z ^ n *
          ∫ τ in Set.Ioi (0 : ℝ),
            (((q : ℂ) * z) * ((τ : ℂ) ^ (((n + 1 : ℕ) : ℤ) - 1) * κ (τ : ℂ) /
                (1 + (τ : ℂ) * (q : ℂ) * z)) +
              (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z)) := by
      have hint_eq : (∫ τ in Set.Ioi (0 : ℝ),
          (((q : ℂ) * z) * ((τ : ℂ) ^ (((n + 1 : ℕ) : ℤ) - 1) * κ (τ : ℂ) /
              (1 + (τ : ℂ) * (q : ℂ) * z)) +
            (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z))) =
          ((q : ℂ) * z) * (∫ τ in Set.Ioi (0 : ℝ),
            (τ : ℂ) ^ (((n + 1 : ℕ) : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z)) +
          ∫ τ in Set.Ioi (0 : ℝ),
            (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z) := by
        rw [MeasureTheory.integral_add (h_int1.const_mul ((q : ℂ) * z)) h_int2,
          MeasureTheory.integral_const_mul]
      rw [hint_eq, mul_add, hq_exp, pow_succ]
      ring
    rw [h_split]
    have h_canc :
        (∫ τ in Set.Ioi (0 : ℝ),
          (((q : ℂ) * z) * ((τ : ℂ) ^ (((n + 1 : ℕ) : ℤ) - 1) * κ (τ : ℂ) /
              (1 + (τ : ℂ) * (q : ℂ) * z)) +
            (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z))) =
          ∫ τ in Set.Ioi (0 : ℝ), (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      have hτ_pos : 0 < τ := Set.mem_Ioi.mp hτ
      have hτ0 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
      have hτ_pow : (τ : ℂ) ^ (((n + 1 : ℕ) : ℤ) - 1) = (τ : ℂ) * (τ : ℂ) ^ ((n : ℤ) - 1) := by
        rw [← zpow_one_add₀ hτ0]; congr 1; push_cast; omega
      have hden_ne : 1 + (τ : ℂ) * (q : ℂ) * z ≠ 0 := by
        have hqz : (q : ℂ) * z ∈ Complex.slitPlane := by
          rcases hz with h | h
          · left; simpa using mul_pos hq0 h
          · right; simpa [hq0.ne'] using h
        have hτqz : (τ : ℂ) * ((q : ℂ) * z) ∈ Complex.slitPlane := by
          rcases hqz with h | h
          · left; simpa using mul_pos hτ_pos h
          · right; simpa [hτ_pos.ne'] using h
        intro h0
        have hneg1 : (τ : ℂ) * ((q : ℂ) * z) = -1 :=
          eq_neg_of_add_eq_zero_right (by linear_combination h0)
        rw [hneg1] at hτqz
        rcases hτqz with h | h
        · simp at h; linarith
        · simp at h
      rw [hτ_pow]
      calc ((q : ℂ) * z) * ((τ : ℂ) * (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) /
              (1 + (τ : ℂ) * (q : ℂ) * z)) +
            (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z)
          = ((1 + (τ : ℂ) * (q : ℂ) * z) / (1 + (τ : ℂ) * (q : ℂ) * z)) *
              ((τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ)) := by ring
        _ = (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) := by rw [div_self hden_ne, one_mul]
    rw [h_canc, hκ_mom (n : ℤ)]
    have hq_final : (q : ℂ) ^ ((n : ℤ) - 2) * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) *
        (q : ℂ) ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2)) = (q : ℂ) ^ (-2 : ℤ) := by
      rw [← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
      congr 1
      rw [show ((n : ℤ) - 3) = (n : ℤ) - (2 * 1 + 1) by ring, int_mul_sub_odd_div_two]
      ring
    calc (q : ℂ) ^ ((n : ℤ) - 2) * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * z ^ n *
          (q : ℂ) ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2))
        = ((q : ℂ) ^ ((n : ℤ) - 2) * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) *
            (q : ℂ) ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2))) * z ^ n := by ring
      _ = (q : ℂ) ^ (-2 : ℤ) * z ^ n := by rw [hq_final]
  exact eq_sub_of_add_eq h_sum

private lemma integral_kappaE_moment_int {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℤ) :
    (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (m - 1) * kappaE q (t : ℂ)) =
      (q : ℂ) ^ (-(m * (m - 1) / 2)) := by
  have hmom := integral_kappaE_moment hq0 hq1 (m : ℂ)
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self m
  have hdiv : m * (m - 1) / 2 = k := by omega
  have hmk : (m : ℂ) * ((m : ℂ) - 1) = 2 * (k : ℂ) := by
    exact_mod_cast (by linarith : m * (m - 1) = 2 * k)
  have hq_cpow : (q : ℂ) ^ (-((m : ℂ) * ((m : ℂ) - 1) / 2)) = (q : ℂ) ^ (-(m * (m - 1) / 2)) := by
    rw [hdiv, show -((m : ℂ) * ((m : ℂ) - 1) / 2) = ((-k : ℤ) : ℂ) by
      rw [hmk]; push_cast; ring, Complex.cpow_intCast]
  rw [← hq_cpow, ← hmom]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hpow : (t : ℂ) ^ (m - 1) = (t : ℂ) ^ ((m : ℂ) - 1) := by
    rw [show (m : ℂ) - 1 = ((m - 1 : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast]
  rw [hpow]

/-- Recurrence relation `\eqref{vnrecurrence}` (L604) for `vHyperE`:
$v_{n+1,E}(z) = q^{-2} z^n - q^{n-2} v_{n,E}(z)$. -/
theorem vHyperE_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    vHyperE q (n + 1) z =
      (q : ℂ) ^ (-2 : ℤ) * z ^ n - (q : ℂ) ^ ((n : ℤ) - 2) * vHyperE q n z := by
  simpa only [vHyperE_def] using
    vHyper_succ_of_kappa hq0 (differentiableOn_kappaE_slitPlane hq0 hq1)
      (fun hθ0 hθ k ↦ kappaE_superpoly_bound hq0 hq1 hθ0.le hθ k)
      (integral_kappaE_moment_int hq0 hq1) n hz

/-- Recurrence relation `\eqref{vnrecurrence}` (L604) for `vHyperTheta`:
$v_{n+1,\theta}(z) = q^{-2} z^n - q^{n-2} v_{n,\theta}(z)$. -/
theorem vHyperTheta_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    vHyperTheta q (n + 1) z =
      (q : ℂ) ^ (-2 : ℤ) * z ^ n - (q : ℂ) ^ ((n : ℤ) - 2) * vHyperTheta q n z := by
  simpa only [vHyperTheta_def] using
    vHyper_succ_of_kappa hq0 (differentiableOn_kappaTheta_slitPlane hq0 hq1)
      (fun hθ0 hθ k ↦ kappaTheta_superpoly_bound hq0 hq1 hθ0 hθ k)
      (integral_kappaTheta_moment hq0 hq1) n hz

private lemma summable_int_qpow_mul_self_local {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a : ℂ) :
    Summable fun m : ℤ ↦ (q : ℂ) ^ (m * (m - 1) / 2) * a ^ m := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 * (‖a‖ + 1))) hq1
    have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have htail : Summable fun m : ℕ ↦
        ‖(q : ℂ) ^ (((m : ℤ) * ((m : ℤ) - 1)) / 2) * a ^ (m : ℤ)‖ := by
      refine (summable_nat_add_iff (2 * N + 2)).mp ?_
      refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      set m : ℕ := k + (2 * N + 2)
      have hm_ge : 2 * N + 2 ≤ m := Nat.le_add_left _ _
      obtain ⟨p, hp⟩ := Int.even_mul_pred_self (m : ℤ)
      have hdiv : (m : ℤ) * ((m : ℤ) - 1) / 2 = p := by omega
      have hp_ge : ((N * m : ℕ) : ℤ) ≤ p := by
        have h1 : (2 * (N : ℤ) + 1) * (m : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) := by
          have : (2 * (N : ℤ) + 1) ≤ (m : ℤ) - 1 := by omega
          linarith [mul_le_mul_of_nonneg_right this (Int.natCast_nonneg m)]
        have h2 : 2 * ((N : ℤ) * (m : ℤ)) ≤ (2 * (N : ℤ) + 1) * (m : ℤ) := by
          nlinarith [Int.natCast_nonneg m]
        push_cast; linarith
      have hq_bd : q ^ p ≤ q ^ (N * m) := by
        rw [← zpow_natCast q (N * m)]
        exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hp_ge
      have hpow_bd : q ^ (N * m) * ‖a‖ ^ m ≤ (1 / 2 : ℝ) ^ k := by
        have h1 : q ^ (N * m) * ‖a‖ ^ m = (q ^ N * ‖a‖) ^ m := by
          rw [pow_mul, mul_pow]
        have hqN : q ^ N * ‖a‖ ≤ 1 / 2 := by
          calc q ^ N * ‖a‖ ≤ (1 / (2 * (‖a‖ + 1))) * (‖a‖ + 1) := by gcongr; linarith
            _ = 1 / 2 := by field_simp [(by positivity : ‖a‖ + 1 ≠ 0)]
        rw [h1]
        calc (q ^ N * ‖a‖) ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hqN m
          _ ≤ (1 / 2 : ℝ) ^ k :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right k _)
      rw [norm_mul, norm_zpow, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
        hdiv, zpow_natCast]
      calc q ^ p * ‖a‖ ^ m ≤ q ^ (N * m) * ‖a‖ ^ m := by gcongr
        _ ≤ (1 / 2 : ℝ) ^ k := hpow_bd
    exact htail.of_norm
  · obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 * (‖a⁻¹‖ + 1))) hq1
    have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have htail : Summable fun m : ℕ ↦
        ‖(q : ℂ) ^ ((-(m : ℤ) * (-(m : ℤ) - 1)) / 2) * a ^ (-(m : ℤ))‖ := by
      refine (summable_nat_add_iff (2 * N + 2)).mp ?_
      refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      set m : ℕ := k + (2 * N + 2)
      have hm_ge : 2 * N + 2 ≤ m := Nat.le_add_left _ _
      obtain ⟨p, hp⟩ := Int.even_mul_pred_self (-(m : ℤ))
      have hdiv : -(m : ℤ) * (-(m : ℤ) - 1) / 2 = p := by omega
      have hp_ge : ((N * m : ℕ) : ℤ) ≤ p := by
        have h1 : (2 * (N : ℤ) + 1) * (m : ℤ) ≤ -(m : ℤ) * (-(m : ℤ) - 1) := by
          have h2 : -(m : ℤ) * (-(m : ℤ) - 1) = (m : ℤ) * ((m : ℤ) + 1) := by ring
          rw [h2]
          have : (2 * (N : ℤ) + 1) ≤ (m : ℤ) + 1 := by omega
          linarith [mul_le_mul_of_nonneg_right this (Int.natCast_nonneg m)]
        have h2 : 2 * ((N : ℤ) * (m : ℤ)) ≤ (2 * (N : ℤ) + 1) * (m : ℤ) := by
          nlinarith [Int.natCast_nonneg m]
        push_cast; linarith
      have hq_bd : q ^ p ≤ q ^ (N * m) := by
        rw [← zpow_natCast q (N * m)]
        exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hp_ge
      have hpow_bd : q ^ (N * m) * ‖a⁻¹‖ ^ m ≤ (1 / 2 : ℝ) ^ k := by
        have h1 : q ^ (N * m) * ‖a⁻¹‖ ^ m = (q ^ N * ‖a⁻¹‖) ^ m := by
          rw [pow_mul, mul_pow]
        have hqN : q ^ N * ‖a⁻¹‖ ≤ 1 / 2 := by
          calc q ^ N * ‖a⁻¹‖ ≤ (1 / (2 * (‖a⁻¹‖ + 1))) * (‖a⁻¹‖ + 1) := by gcongr; linarith
            _ = 1 / 2 := by field_simp [(by positivity : ‖a⁻¹‖ + 1 ≠ 0)]
        rw [h1]
        calc (q ^ N * ‖a⁻¹‖) ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hqN m
          _ ≤ (1 / 2 : ℝ) ^ k :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right k _)
      rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le, hdiv, zpow_neg,
        norm_inv, norm_zpow, zpow_natCast, ← inv_pow, ← norm_inv]
      calc q ^ p * ‖a⁻¹‖ ^ m ≤ q ^ (N * m) * ‖a⁻¹‖ ^ m := by gcongr
        _ ≤ (1 / 2 : ℝ) ^ k := hpow_bd
    exact htail.of_norm

private lemma inv_one_add_mul_qpow_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam : ℂ}
    (hlam_pole : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℤ, ‖(1 + lam * (q : ℂ) ^ m)⁻¹‖ ≤ C := by
  rcases eq_or_ne lam 0 with rfl | hlam0
  · refine ⟨2, by norm_num, fun m ↦ by simp⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ‖lam‖ * q ^ N₁ ≤ 1 / 2 := by
    obtain ⟨N₁, hN₁⟩ :=
      exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 * (‖lam‖ + 1))) hq1
    refine ⟨N₁, ?_⟩
    calc ‖lam‖ * q ^ N₁ ≤ (‖lam‖ + 1) * q ^ N₁ := by gcongr; linarith
      _ ≤ (‖lam‖ + 1) * (1 / (2 * (‖lam‖ + 1))) := by gcongr
      _ = 1 / 2 := by field_simp [(by positivity : ‖lam‖ + 1 ≠ 0)]
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, 2 ≤ ‖lam‖ * q ^ (-(N₂ : ℤ)) := by
    have hnorm_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
    obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ‖lam‖ / 2) hq1
    refine ⟨N₂, ?_⟩
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hq0 N₂)]
    linarith
  let N : ℕ := max N₁ N₂
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let C : ℝ := max 2 (S.sup' ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    fun m ↦ ‖(1 + lam * (q : ℂ) ^ m)⁻¹‖)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun m ↦ ?_⟩
  by_cases hm : m ∈ S
  · exact (Finset.le_sup' (fun m ↦ ‖(1 + lam * (q : ℂ) ^ m)⁻¹‖) hm).trans (le_max_right _ _)
  · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
    rcases hm with hm_neg | hm_pos
    · have hle : (N₂ : ℤ) ≤ -m := by omega
      have hq_pow : q ^ (-(N₂ : ℤ)) ≤ q ^ m :=
        zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
      have hnorm_mul : 2 ≤ ‖lam * (q : ℂ) ^ m‖ := by
        rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        exact hN₂.trans (mul_le_mul_of_nonneg_left hq_pow (norm_nonneg _))
      have hlow : 1 ≤ ‖1 + lam * (q : ℂ) ^ m‖ := by
        have htri := norm_sub_norm_le (lam * (q : ℂ) ^ m) (-1 : ℂ)
        have hsub : lam * (q : ℂ) ^ m - (-1 : ℂ) = 1 + lam * (q : ℂ) ^ m := by ring
        rw [hsub, norm_neg, norm_one] at htri
        linarith
      rw [norm_inv]
      exact (inv_le_one_of_one_le₀ hlow).trans (by norm_num [C])
    · have hle : (N₁ : ℤ) ≤ m := by omega
      have hq_pow : q ^ m ≤ q ^ N₁ := by
        rw [← zpow_natCast q N₁]
        exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hle
      have hnorm_mul : ‖lam * (q : ℂ) ^ m‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        exact (mul_le_mul_of_nonneg_left hq_pow (norm_nonneg _)).trans hN₁
      have hlow : 1 / 2 ≤ ‖1 + lam * (q : ℂ) ^ m‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (-(lam * (q : ℂ) ^ m))
        have hsub : (1 : ℂ) - -(lam * (q : ℂ) ^ m) = 1 + lam * (q : ℂ) ^ m := by ring
        rw [hsub, norm_neg, norm_one] at htri
        linarith
      rw [norm_inv]
      exact (inv_anti₀ (by norm_num) hlow).trans (by norm_num [C])

private lemma summable_vHyperDiscrete_term {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam z : ℂ}
    (hlam : lam ≠ 0) (hz : z ≠ 0) (hlam_pole : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m))
    (hz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k)) (n : ℕ) :
    Summable fun m : ℤ ↦
      lam ^ n * (q : ℂ) ^ (m * (n : ℤ)) /
        ((1 + lam * (q : ℂ) ^ m) * qThetaFn (q : ℂ) (lam * (q : ℂ) ^ m / ((q : ℂ) * z))) := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  set μ : ℂ := lam / ((q : ℂ) * z)
  have hμ0 : μ ≠ 0 := div_ne_zero hlam (mul_ne_zero hq_ne hz)
  have hμ_pole : ∀ k : ℤ, μ ≠ -((q : ℂ) ^ k) := fun k h0 ↦ by
    apply hz_pole (k + 1)
    have hq_inv : (q : ℂ) * μ = lam / z := by dsimp [μ]; field_simp [hq_ne]
    rw [← hq_inv, h0, mul_neg, mul_comm (q : ℂ), zpow_add_one₀ hq_ne]
  have hth_ne : qThetaFn (q : ℂ) μ ≠ 0 := qThetaFn_ne_zero hqnorm hμ0 hμ_pole
  obtain ⟨C, _, hC⟩ := inv_one_add_mul_qpow_bound hq0 hq1 hlam_pole
  have hmaj := (summable_int_qpow_mul_self_local hq0 hq1 ((q : ℂ) ^ n * μ)).norm.mul_left
    (C * ‖lam ^ n / qThetaFn (q : ℂ) μ‖)
  refine hmaj.of_norm_bounded fun m ↦ ?_
  have harg : lam * (q : ℂ) ^ m / ((q : ℂ) * z) = (q : ℂ) ^ m * μ := by dsimp [μ]; ring
  rw [harg, qThetaFn_qpow_mul hqnorm hq_ne m hμ0]
  have hterm : lam ^ n * (q : ℂ) ^ (m * (n : ℤ)) /
      ((1 + lam * (q : ℂ) ^ m) *
        (μ ^ (-m) * (q : ℂ) ^ (-(m * (m - 1) / 2)) * qThetaFn (q : ℂ) μ)) =
      (1 + lam * (q : ℂ) ^ m)⁻¹ * (lam ^ n / qThetaFn (q : ℂ) μ) *
        ((q : ℂ) ^ (m * (m - 1) / 2) * ((q : ℂ) ^ n * μ) ^ m) := by
    have hm1 : (q : ℂ) ^ (m * (n : ℤ)) * μ ^ m = ((q : ℂ) ^ n * μ) ^ m := by
      rw [mul_zpow, ← zpow_natCast (q : ℂ) n, ← zpow_mul, mul_comm (n : ℤ) m]
    rw [← hm1, zpow_neg, zpow_neg]
    field_simp [hth_ne, hμ0, zpow_ne_zero _ hq_ne]
  rw [hterm, norm_mul, norm_mul]
  calc ‖(1 + lam * (q : ℂ) ^ m)⁻¹‖ * ‖lam ^ n / qThetaFn (q : ℂ) μ‖ *
        ‖(q : ℂ) ^ (m * (m - 1) / 2) * ((q : ℂ) ^ n * μ) ^ m‖
      ≤ C * ‖lam ^ n / qThetaFn (q : ℂ) μ‖ *
          ‖(q : ℂ) ^ (m * (m - 1) / 2) * ((q : ℂ) ^ n * μ) ^ m‖ := by gcongr; exact hC m

/-- Recurrence relation `\eqref{vnrecurrence}` (L604) for `vHyperDiscrete`:
$v_{n+1,\lambda}(z) = q^{-2} z^n - q^{n-2} v_{n,\lambda}(z)$. -/
theorem vHyperDiscrete_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam z : ℂ}
    (hlam : lam ≠ 0) (hz : z ≠ 0) (hlam_pole : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m))
    (hz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k)) (n : ℕ) :
    vHyperDiscrete q lam (n + 1) z =
      (q : ℂ) ^ (-2 : ℤ) * z ^ n - (q : ℂ) ^ ((n : ℤ) - 2) * vHyperDiscrete q lam n z := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  set μ : ℂ := lam / ((q : ℂ) * z)
  have hμ0 : μ ≠ 0 := div_ne_zero hlam (mul_ne_zero hq_ne hz)
  have hμ_pole : ∀ k : ℤ, μ ≠ -((q : ℂ) ^ k) := fun k h0 ↦ by
    apply hz_pole (k + 1)
    have hq_inv : (q : ℂ) * μ = lam / z := by dsimp [μ]; field_simp [hq_ne]
    rw [← hq_inv, h0, mul_neg, mul_comm (q : ℂ), zpow_add_one₀ hq_ne]
  have hth_ne : qThetaFn (q : ℂ) μ ≠ 0 := qThetaFn_ne_zero hqnorm hμ0 hμ_pole
  have hs1 := summable_vHyperDiscrete_term hq0 hq1 hlam hz hlam_pole hz_pole (n + 1)
  have hs2 := summable_vHyperDiscrete_term hq0 hq1 hlam hz hlam_pole hz_pole n
  have h_sum : vHyperDiscrete q lam (n + 1) z +
      (q : ℂ) ^ ((n : ℤ) - 2) * vHyperDiscrete q lam n z = (q : ℂ) ^ (-2 : ℤ) * z ^ n := by
    have hq_exp : (q : ℂ) ^ ((n : ℤ) - 2) * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) =
        (q : ℂ) ^ ((((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 5)) / 2) := by
      rw [← zpow_add₀ hq_ne]
      congr 1
      rw [show ((n : ℤ) - 5) = (n : ℤ) - (2 * 2 + 1) by ring,
        show (((n + 1 : ℕ) : ℤ) - 5) = ((n + 1 : ℕ) : ℤ) - (2 * 2 + 1) by ring,
        int_mul_sub_odd_div_two, int_mul_sub_odd_div_two]
      obtain ⟨m, hm⟩ := Int.even_mul_pred_self (n : ℤ)
      obtain ⟨m1, hm1⟩ := Int.even_mul_pred_self ((n + 1 : ℕ) : ℤ)
      have h1 : (n : ℤ) * ((n : ℤ) - 1) / 2 = m := by omega
      have h2 : ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) / 2 = m1 := by omega
      have hm_rel : m1 = m + n := by
        have : 2 * m1 = 2 * (m + n) := by push_cast at hm1; linarith
        omega
      rw [h1, h2, hm_rel]; push_cast; ring
    rw [vHyperDiscrete_def, vHyperDiscrete_def, ← mul_assoc ((q : ℂ) ^ ((n : ℤ) - 2)), hq_exp,
      ← mul_add, ← hs1.tsum_add hs2]
    have hterm_add : (∑' m : ℤ,
        (lam ^ (n + 1) * (q : ℂ) ^ (m * ((n + 1 : ℕ) : ℤ)) /
            ((1 + lam * (q : ℂ) ^ m) * qThetaFn (q : ℂ) (lam * (q : ℂ) ^ m / ((q : ℂ) * z))) +
          lam ^ n * (q : ℂ) ^ (m * (n : ℤ)) /
            ((1 + lam * (q : ℂ) ^ m) * qThetaFn (q : ℂ) (lam * (q : ℂ) ^ m / ((q : ℂ) * z))))) =
        (lam ^ n / qThetaFn (q : ℂ) μ) *
          ∑' m : ℤ, (q : ℂ) ^ (m * (m - 1) / 2) * ((q : ℂ) ^ n * μ) ^ m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hne_1 : 1 + lam * (q : ℂ) ^ m ≠ 0 := fun h0 ↦ by
        have hm : lam * (q : ℂ) ^ m = -1 := eq_neg_of_add_eq_zero_right h0
        exact hlam_pole (-m) (by
          rw [zpow_neg, ← inv_neg]
          exact eq_inv_of_mul_eq_one_left (by linear_combination -hm))
      have harg : lam * (q : ℂ) ^ m / ((q : ℂ) * z) = (q : ℂ) ^ m * μ := by dsimp [μ]; ring
      have hqm_ne : (q : ℂ) ^ m ≠ 0 := zpow_ne_zero _ hq_ne
      have hexp_m : (q : ℂ) ^ (m * ((n + 1 : ℕ) : ℤ)) = (q : ℂ) ^ (m * (n : ℤ)) * (q : ℂ) ^ m := by
        rw [← zpow_add₀ hq_ne]; congr 1; push_cast; ring
      have hm1 : (q : ℂ) ^ (m * (n : ℤ)) * μ ^ m = ((q : ℂ) ^ n * μ) ^ m := by
        rw [mul_zpow, ← zpow_natCast (q : ℂ) n, ← zpow_mul, mul_comm (n : ℤ) m]
      rw [harg, qThetaFn_qpow_mul hqnorm hq_ne m hμ0, hexp_m, pow_succ]
      calc lam ^ n * lam * ((q : ℂ) ^ (m * (n : ℤ)) * (q : ℂ) ^ m) /
              ((1 + lam * (q : ℂ) ^ m) * (μ ^ (-m) * (q : ℂ) ^ (-(m * (m - 1) / 2)) *
                qThetaFn (q : ℂ) μ)) +
            lam ^ n * (q : ℂ) ^ (m * (n : ℤ)) /
              ((1 + lam * (q : ℂ) ^ m) * (μ ^ (-m) * (q : ℂ) ^ (-(m * (m - 1) / 2)) *
                qThetaFn (q : ℂ) μ))
          = (1 + lam * (q : ℂ) ^ m) * (lam ^ n * (q : ℂ) ^ (m * (n : ℤ))) /
              ((1 + lam * (q : ℂ) ^ m) * (μ ^ (-m) * (q : ℂ) ^ (-(m * (m - 1) / 2)) *
                qThetaFn (q : ℂ) μ)) := by ring
        _ = lam ^ n * (q : ℂ) ^ (m * (n : ℤ)) /
              (μ ^ (-m) * (q : ℂ) ^ (-(m * (m - 1) / 2)) * qThetaFn (q : ℂ) μ) := by
            field_simp [hne_1]
        _ = (lam ^ n / qThetaFn (q : ℂ) μ) *
              ((q : ℂ) ^ (m * (m - 1) / 2) * ((q : ℂ) ^ n * μ) ^ m) := by
            rw [← hm1, zpow_neg, zpow_neg]
            field_simp [hth_ne, hμ0, zpow_ne_zero _ hq_ne]
    rw [hterm_add, ← qThetaFn_eq_tsum hqnorm (mul_ne_zero (pow_ne_zero _ hq_ne) hμ0),
      ← zpow_natCast (q : ℂ) n, qThetaFn_qpow_mul hqnorm hq_ne (n : ℤ) hμ0,
      zpow_neg, zpow_natCast]
    have hlam_pow : lam ^ n / qThetaFn (q : ℂ) μ *
        ((μ ^ n)⁻¹ * (q : ℂ) ^ (-((n : ℤ) * ((n : ℤ) - 1) / 2)) * qThetaFn (q : ℂ) μ) =
        (q : ℂ) ^ n * z ^ n * (q : ℂ) ^ (-((n : ℤ) * ((n : ℤ) - 1) / 2)) := by
      dsimp [μ]; rw [div_pow, mul_pow]; field_simp [hth_ne, hlam, hq_ne, hz]; exact div_self hth_ne
    rw [hlam_pow]
    have hq_fin : (q : ℂ) ^ ((((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 5)) / 2) *
        (q : ℂ) ^ n * (q : ℂ) ^ (-((n : ℤ) * ((n : ℤ) - 1) / 2)) = (q : ℂ) ^ (-2 : ℤ) := by
      rw [← zpow_natCast (q : ℂ) n, ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
      congr 1
      rw [show (((n + 1 : ℕ) : ℤ) - 5) = ((n + 1 : ℕ) : ℤ) - (2 * 2 + 1) by ring,
        int_mul_sub_odd_div_two]
      obtain ⟨m, hm⟩ := Int.even_mul_pred_self (n : ℤ)
      obtain ⟨m1, hm1⟩ := Int.even_mul_pred_self ((n + 1 : ℕ) : ℤ)
      have h1 : (n : ℤ) * ((n : ℤ) - 1) / 2 = m := by omega
      have h2 : ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) / 2 = m1 := by omega
      have hm_rel : m1 = m + n := by
        have : 2 * m1 = 2 * (m + n) := by push_cast at hm1; linarith
        omega
      rw [h1, h2, hm_rel]; push_cast; ring
    calc (q : ℂ) ^ ((((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 5)) / 2) *
          ((q : ℂ) ^ n * z ^ n * (q : ℂ) ^ (-((n : ℤ) * ((n : ℤ) - 1) / 2)))
        = ((q : ℂ) ^ ((((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 5)) / 2) *
            (q : ℂ) ^ n * (q : ℂ) ^ (-((n : ℤ) * ((n : ℤ) - 1) / 2))) * z ^ n := by ring
      _ = (q : ℂ) ^ (-2 : ℤ) * z ^ n := by rw [hq_fin]
  exact eq_sub_of_add_eq h_sum

private lemma q_difference_of_mul_pow_and_succ {q : ℝ} (hq0 : 0 < q) (v : ℕ → ℂ → ℂ) {z : ℂ}
    (n : ℕ)
    (hmul : z ^ 1 * v n z = (q : ℂ) ^ (-((1 : ℤ) ^ 2) - ((n : ℤ) - 1) * (1 : ℤ)) *
      v (n + 1) (z * (q : ℂ) ^ 1))
    (hsucc : v (n + 1) ((q : ℂ) * z) =
      (q : ℂ) ^ (-2 : ℤ) * ((q : ℂ) * z) ^ n - (q : ℂ) ^ ((n : ℤ) - 2) * v n ((q : ℂ) * z)) :
    v n ((q : ℂ) * z) + z * (q : ℂ) ^ 2 * v n z = z ^ n := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [pow_one, pow_one, mul_comm z (q : ℂ)] at hmul
  have h1 : z * (q : ℂ) ^ 2 * v n z = (q : ℂ) ^ (2 - (n : ℤ)) * v (n + 1) ((q : ℂ) * z) := by
    calc z * (q : ℂ) ^ 2 * v n z = (q : ℂ) ^ 2 * (z * v n z) := by ring
      _ = (q : ℂ) ^ 2 * ((q : ℂ) ^ (-((1 : ℤ) ^ 2) - ((n : ℤ) - 1) * (1 : ℤ)) *
            v (n + 1) ((q : ℂ) * z)) := by rw [hmul]
      _ = ((q : ℂ) ^ (2 : ℤ) * (q : ℂ) ^ (-((1 : ℤ) ^ 2) - ((n : ℤ) - 1) * (1 : ℤ))) *
            v (n + 1) ((q : ℂ) * z) := by rw [← zpow_ofNat (q : ℂ) 2]; ring
      _ = (q : ℂ) ^ (2 - (n : ℤ)) * v (n + 1) ((q : ℂ) * z) := by
            rw [← zpow_add₀ hq_ne]; congr 2; ring
  rw [h1, hsucc, mul_sub, mul_pow, ← mul_assoc ((q : ℂ) ^ (2 - (n : ℤ))),
    ← mul_assoc ((q : ℂ) ^ (2 - (n : ℤ)) * _), ← zpow_add₀ hq_ne,
    ← zpow_natCast (q : ℂ) n, ← zpow_add₀ hq_ne, ← mul_assoc ((q : ℂ) ^ (2 - (n : ℤ))),
    ← zpow_add₀ hq_ne]
  have hexp1 : (2 - (n : ℤ)) + (-2 : ℤ) + (n : ℤ) = 0 := by ring
  have hexp2 : (2 - (n : ℤ)) + ((n : ℤ) - 2) = 0 := by ring
  rw [hexp1, hexp2, zpow_zero]
  ring

/-- The $q$-difference equation `\eqref{vnequation}` for `vHyperE`:
$v_{n,E}(qz) + z q^2 v_{n,E}(z) = z^n$. -/
theorem vHyperE_q_difference {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    vHyperE q n ((q : ℂ) * z) + z * (q : ℂ) ^ 2 * vHyperE q n z = z ^ n := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hqz : (q : ℂ) * z ∈ Complex.slitPlane := by
    rcases hz with h | h
    · left; simpa using mul_pos hq0 h
    · right; simpa [hq0.ne'] using h
  exact q_difference_of_mul_pow_and_succ hq0 (vHyperE q) n
    (vHyperE_mul_pow hq0 hq1 n 1 hz0) (vHyperE_succ hq0 hq1 n hqz)

/-- The $q$-difference equation `\eqref{vnequation}` for `vHyperTheta`:
$v_{n,\theta}(qz) + z q^2 v_{n,\theta}(z) = z^n$. -/
theorem vHyperTheta_q_difference {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    vHyperTheta q n ((q : ℂ) * z) + z * (q : ℂ) ^ 2 * vHyperTheta q n z = z ^ n := by
  have hqz : (q : ℂ) * z ∈ Complex.slitPlane := by
    rcases hz with h | h
    · left; simpa using mul_pos hq0 h
    · right; simpa [hq0.ne'] using h
  exact q_difference_of_mul_pow_and_succ hq0 (vHyperTheta q) n
    (vHyperTheta_mul_pow hq0 hq1 n 1 hz) (vHyperTheta_succ hq0 hq1 n hqz)

/-- The $q$-difference equation `\eqref{vnequation}` for `vHyperDiscrete`:
$v_{n,\lambda}(qz) + z q^2 v_{n,\lambda}(z) = z^n$. -/
theorem vHyperDiscrete_q_difference {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam z : ℂ}
    (hlam : lam ≠ 0) (hz : z ≠ 0) (hlam_pole : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m))
    (hz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k)) (n : ℕ) :
    vHyperDiscrete q lam n ((q : ℂ) * z) + z * (q : ℂ) ^ 2 * vHyperDiscrete q lam n z = z ^ n := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqz_pole : ∀ k : ℤ, lam / ((q : ℂ) * z) ≠ -((q : ℂ) ^ k) := fun k h0 ↦ by
    apply hz_pole (k + 1)
    have hq_inv : (q : ℂ) * (lam / ((q : ℂ) * z)) = lam / z := by field_simp [hq_ne]
    rw [← hq_inv, h0, mul_neg, mul_comm (q : ℂ), zpow_add_one₀ hq_ne]
  exact q_difference_of_mul_pow_and_succ hq0 (vHyperDiscrete q lam) n
    (vHyperDiscrete_mul_pow hq0 hq1 hlam hlam_pole n 1 hz hz_pole)
    (vHyperDiscrete_succ hq0 hq1 hlam (mul_ne_zero hq_ne hz) hlam_pole hqz_pole n)

private lemma v_zero_add_v_one_of_succ {q : ℝ} (hq0 : 0 < q) {v : ℕ → ℂ}
    (hsucc0 : v 1 = (q : ℂ) ^ (-2 : ℤ) * 1 - (q : ℂ) ^ ((0 : ℤ) - 2) * v 0) :
    v 0 + (q : ℂ) ^ 2 * v 1 = 1 := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h2 : (q : ℂ) ^ 2 * (q : ℂ) ^ (-2 : ℤ) = 1 := by
    rw [← zpow_ofNat (q : ℂ) 2, ← zpow_add₀ hq_ne, add_neg_cancel, zpow_zero]
  rw [hsucc0, show ((0 : ℤ) - 2 : ℤ) = -2 by rfl]
  calc v 0 + (q : ℂ) ^ 2 * ((q : ℂ) ^ (-2 : ℤ) * 1 - (q : ℂ) ^ (-2 : ℤ) * v 0)
      = v 0 + ((q : ℂ) ^ 2 * (q : ℂ) ^ (-2 : ℤ)) * (1 - v 0) := by ring
    _ = 1 := by rw [h2]; ring

private lemma v_eq_v_one_add_sum_of_succ {q : ℝ} (hq0 : 0 < q) (z : ℂ) {v : ℕ → ℂ}
    (hsucc : ∀ n : ℕ, v (n + 1) = (q : ℂ) ^ (-2 : ℤ) * z ^ n - (q : ℂ) ^ ((n : ℤ) - 2) * v n) :
    ∀ n : ℕ, 1 ≤ n →
      (-1 : ℂ) ^ (n - 1) * (q : ℂ) ^ (((n : ℤ) * (5 - (n : ℤ))) / 2) * v n =
        (q : ℂ) ^ 2 * v 1 +
          ∑ m ∈ Finset.Ico 1 n, (-(q : ℂ) * z) ^ m * (q : ℂ) ^ (-(m.choose 2 : ℤ)) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Nat.add_sub_cancel, hsucc k, mul_sub]
    have hk_sub : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    have hexp_prev : ((k + 1 : ℕ) : ℤ) * (5 - ((k + 1 : ℕ) : ℤ)) / 2 + ((k : ℤ) - 2) =
        (k : ℤ) * (5 - (k : ℤ)) / 2 := by
      obtain ⟨m1, hm1⟩ := Int.even_mul_pred_self (k : ℤ)
      obtain ⟨m2, hm2⟩ := Int.even_mul_pred_self ((k + 1 : ℕ) : ℤ)
      have hm_rel : m2 = m1 + k := by
        have : 2 * m2 = 2 * (m1 + k) := by push_cast at hm2; linarith
        omega
      have ha : (k : ℤ) * (5 - (k : ℤ)) = 2 * (2 * (k : ℤ) - m1) := by linarith
      have hb : ((k + 1 : ℕ) : ℤ) * (5 - ((k + 1 : ℕ) : ℤ)) =
          2 * (2 * ((k : ℤ) + 1) - m2) := by
        have hsq : ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) = m2 + m2 := hm2
        push_cast at hsq ⊢; linarith
      have hdiv1 : (k : ℤ) * (5 - (k : ℤ)) / 2 = 2 * (k : ℤ) - m1 := by omega
      have hdiv2 : ((k + 1 : ℕ) : ℤ) * (5 - ((k + 1 : ℕ) : ℤ)) / 2 = 2 * ((k : ℤ) + 1) - m2 := by
        omega
      omega
    have hexp_term : ((k + 1 : ℕ) : ℤ) * (5 - ((k + 1 : ℕ) : ℤ)) / 2 + (-2 : ℤ) =
        (k : ℤ) - ((k.choose 2 : ℕ) : ℤ) := by
      obtain ⟨m2, hm2⟩ := Int.even_mul_pred_self ((k + 1 : ℕ) : ℤ)
      obtain ⟨m1, hm1⟩ := Int.even_mul_pred_self (k : ℤ)
      have hb : ((k + 1 : ℕ) : ℤ) * (5 - ((k + 1 : ℕ) : ℤ)) =
          2 * (2 * ((k : ℤ) + 1) - m2) := by
        have hsq : ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) = m2 + m2 := hm2
        push_cast at hsq ⊢; linarith
      have hm_rel : m2 = m1 + k := by
        have : 2 * m2 = 2 * (m1 + k) := by push_cast at hm2; linarith
        omega
      have hdiv2 : ((k + 1 : ℕ) : ℤ) * (5 - ((k + 1 : ℕ) : ℤ)) / 2 = 2 * ((k : ℤ) + 1) - m2 := by
        omega
      have hc2 : ((k.choose 2 : ℕ) : ℤ) = m1 := by
        have hdiv : ((k.choose 2 : ℕ) : ℤ) * 2 = (k : ℤ) * ((k : ℤ) - 1) := by
          have : k * (k - 1) = (k.choose 2) * 2 := by
            rw [Nat.choose_two_right]
            exact (Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd).symm
          zify [hk] at this
          exact this.symm
        omega
      omega
    have ht1 : (-1 : ℂ) ^ k * (q : ℂ) ^ (((k + 1 : ℕ) : ℤ) * (5 - ((k + 1 : ℕ) : ℤ)) / 2) *
        ((q : ℂ) ^ (-2 : ℤ) * z ^ k) =
        (-(q : ℂ) * z) ^ k * (q : ℂ) ^ (-(k.choose 2 : ℤ)) := by
      rw [show (-1 : ℂ) ^ k * (q : ℂ) ^ (((k + 1 : ℕ) : ℤ) * (5 - ((k + 1 : ℕ) : ℤ)) / 2) *
          ((q : ℂ) ^ (-2 : ℤ) * z ^ k) =
          (-1 : ℂ) ^ k * ((q : ℂ) ^ (((k + 1 : ℕ) : ℤ) * (5 - ((k + 1 : ℕ) : ℤ)) / 2) *
            (q : ℂ) ^ (-2 : ℤ)) * z ^ k by ring,
        ← zpow_add₀ hq_ne, hexp_term, zpow_sub₀ hq_ne, zpow_natCast, div_eq_mul_inv,
        ← zpow_neg, neg_mul, neg_eq_neg_one_mul ((q : ℂ) * z), mul_pow, mul_pow]
      ring
    have ht2 : (-1 : ℂ) ^ k * (q : ℂ) ^ (((k + 1 : ℕ) : ℤ) * (5 - ((k + 1 : ℕ) : ℤ)) / 2) *
        ((q : ℂ) ^ ((k : ℤ) - 2) * v k) =
        -((-1 : ℂ) ^ (k - 1) * (q : ℂ) ^ ((k : ℤ) * (5 - (k : ℤ)) / 2) * v k) := by
      rw [show (-1 : ℂ) ^ k = -((-1 : ℂ) ^ (k - 1)) by
          conv_lhs => rw [hk_sub, pow_succ]
          ring,
        show -((-1 : ℂ) ^ (k - 1)) *
            (q : ℂ) ^ (((k + 1 : ℕ) : ℤ) * (5 - ((k + 1 : ℕ) : ℤ)) / 2) *
            ((q : ℂ) ^ ((k : ℤ) - 2) * v k) =
          -((-1 : ℂ) ^ (k - 1) *
            ((q : ℂ) ^ (((k + 1 : ℕ) : ℤ) * (5 - ((k + 1 : ℕ) : ℤ)) / 2) *
              (q : ℂ) ^ ((k : ℤ) - 2)) * v k) by ring,
        ← zpow_add₀ hq_ne, hexp_prev]
    rw [ht1, ht2, sub_neg_eq_add, ih, Finset.sum_Ico_succ_top hk]
    ring

/-- Relation L747 for `vHyperE`: $v_{0,E}(z) + q^2 v_{1,E}(z) = 1$. -/
theorem vHyperE_zero_add_vHyperE_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    vHyperE q 0 z + (q : ℂ) ^ 2 * vHyperE q 1 z = 1 :=
  v_zero_add_v_one_of_succ hq0 (v := fun m ↦ vHyperE q m z)
    (by simpa [pow_zero, mul_one] using vHyperE_succ hq0 hq1 0 hz)

/-- Relation L747 for `vHyperTheta`: $v_{0,\theta}(z) + q^2 v_{1,\theta}(z) = 1$. -/
theorem vHyperTheta_zero_add_vHyperTheta_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    vHyperTheta q 0 z + (q : ℂ) ^ 2 * vHyperTheta q 1 z = 1 :=
  v_zero_add_v_one_of_succ hq0 (v := fun m ↦ vHyperTheta q m z)
    (by simpa [pow_zero, mul_one] using vHyperTheta_succ hq0 hq1 0 hz)

/-- Relation L747 for `vHyperDiscrete`: $v_{0,\lambda}(z) + q^2 v_{1,\lambda}(z) = 1$. -/
theorem vHyperDiscrete_zero_add_vHyperDiscrete_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam z : ℂ} (hlam : lam ≠ 0) (hz : z ≠ 0) (hlam_pole : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m))
    (hz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k)) :
    vHyperDiscrete q lam 0 z + (q : ℂ) ^ 2 * vHyperDiscrete q lam 1 z = 1 :=
  v_zero_add_v_one_of_succ hq0 (v := fun m ↦ vHyperDiscrete q lam m z)
    (by simpa [pow_zero, mul_one] using vHyperDiscrete_succ hq0 hq1 hlam hz hlam_pole hz_pole 0)

/-- Relation L749 for `vHyperE`:
$(-1)^{n-1} q^{\frac{1}{2} n (5 - n)} v_{n,E}(z) =
  q^2 v_{1,E}(z) + \sum_{m=1}^{n-1} (-qz)^m q^{-\binom{m}{2}}$. -/
theorem vHyperE_eq_vHyperE_one_add_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℂ) ^ (n - 1) * (q : ℂ) ^ (((n : ℤ) * (5 - (n : ℤ))) / 2) * vHyperE q n z =
      (q : ℂ) ^ 2 * vHyperE q 1 z +
        ∑ m ∈ Finset.Ico 1 n, (-(q : ℂ) * z) ^ m * (q : ℂ) ^ (-(m.choose 2 : ℤ)) :=
  v_eq_v_one_add_sum_of_succ hq0 z (v := fun m ↦ vHyperE q m z)
    (fun m ↦ vHyperE_succ hq0 hq1 m hz) n hn

/-- Relation L749 for `vHyperTheta`:
$(-1)^{n-1} q^{\frac{1}{2} n (5 - n)} v_{n,\theta}(z) =
  q^2 v_{1,\theta}(z) + \sum_{m=1}^{n-1} (-qz)^m q^{-\binom{m}{2}}$. -/
theorem vHyperTheta_eq_vHyperTheta_one_add_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℂ) ^ (n - 1) * (q : ℂ) ^ (((n : ℤ) * (5 - (n : ℤ))) / 2) * vHyperTheta q n z =
      (q : ℂ) ^ 2 * vHyperTheta q 1 z +
        ∑ m ∈ Finset.Ico 1 n, (-(q : ℂ) * z) ^ m * (q : ℂ) ^ (-(m.choose 2 : ℤ)) :=
  v_eq_v_one_add_sum_of_succ hq0 z (v := fun m ↦ vHyperTheta q m z)
    (fun m ↦ vHyperTheta_succ hq0 hq1 m hz) n hn

/-- Relation L749 for `vHyperDiscrete`:
$(-1)^{n-1} q^{\frac{1}{2} n (5 - n)} v_{n,\lambda}(z) =
  q^2 v_{1,\lambda}(z) + \sum_{m=1}^{n-1} (-qz)^m q^{-\binom{m}{2}}$. -/
theorem vHyperDiscrete_eq_vHyperDiscrete_one_add_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam z : ℂ} (hlam : lam ≠ 0) (hz : z ≠ 0) (hlam_pole : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m))
    (hz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k)) {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℂ) ^ (n - 1) * (q : ℂ) ^ (((n : ℤ) * (5 - (n : ℤ))) / 2) * vHyperDiscrete q lam n z =
      (q : ℂ) ^ 2 * vHyperDiscrete q lam 1 z +
        ∑ m ∈ Finset.Ico 1 n, (-(q : ℂ) * z) ^ m * (q : ℂ) ^ (-(m.choose 2 : ℤ)) :=
  v_eq_v_one_add_sum_of_succ hq0 z (v := fun m ↦ vHyperDiscrete q lam m z)
    (fun m ↦ vHyperDiscrete_succ hq0 hq1 hlam hz hlam_pole hz_pole m) n hn

end HyperterminantIdentities

/-! ### Hyperterminant Estimates for Theorem 7.1 (`E` and half-plane `θ`) -/

section HyperterminantBounds

private lemma norm_vHyper_le_of_re_nonneg_of_kappa {q : ℝ} (hq0 : 0 < q) {κ : ℂ → ℂ}
    (hκ_diff : DifferentiableOn ℂ κ Complex.slitPlane)
    (hκ_bd : ∀ {θ : ℝ}, 0 < θ → θ < Real.pi → ∀ k : ℤ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector θ, ‖w ^ k * κ w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (hκ_pos : ∀ {t : ℝ}, 0 < t → 0 ≤ (κ (t : ℂ)).re ∧ (κ (t : ℂ)).im = 0)
    (hκ_mom : ∀ m : ℤ, (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (m - 1) * κ (t : ℂ)) =
      (q : ℂ) ^ (-(m * (m - 1) / 2)))
    (n : ℕ) {z : ℂ} (hz_re : 0 ≤ z.re) (hz0 : z ≠ 0) :
    ‖(q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℤ) - 1) * κ ((t : ℂ) / ((q : ℂ) * z)) /
          (1 + (t : ℂ)))‖ ≤ q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
  have hz_slit : z ∈ Complex.slitPlane := by
    rcases lt_or_eq_of_le hz_re with h | h
    · exact Or.inl h
    · refine Or.inr (fun him ↦ hz0 (Complex.ext h.symm him))
  rw [zpow_mul_kappa_div_one_add_eq hq0 hκ_diff hκ_bd n hz_slit, norm_mul, norm_mul, norm_zpow,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have hint_bd : ‖∫ τ in Set.Ioi (0 : ℝ),
        (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z)‖ ≤
      q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2)) := by
    have h_int_re : IntegrableOn (fun τ : ℝ ↦ ((τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ)).re)
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_Ioi_zpow_kappa hκ_diff
        (hκ_bd (θ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) ((n : ℤ) - 1))).re
    have h_mom_re : (∫ τ in Set.Ioi (0 : ℝ), ((τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ)).re) =
        q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2)) := by
      have hre := congrArg Complex.re (hκ_mom (n : ℤ))
      have hint_re : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℤ) - 1) * κ (t : ℂ)).re =
          ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ ((n : ℤ) - 1) * κ (t : ℂ)).re :=
        (integral_re (integrableOn_Ioi_zpow_kappa hκ_diff
          (hκ_bd (θ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos])
            ((n : ℤ) - 1)))).symm
      have hrhs : ((q : ℂ) ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2))).re =
          q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2)) := by
        rw [← Complex.ofReal_zpow, Complex.ofReal_re]
      rw [hint_re, hrhs] at hre
      exact hre
    rw [← h_mom_re]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.setIntegral_mono_on ?_ h_int_re measurableSet_Ioi fun τ hτ ↦ ?_)
    · exact (integrableOn_Ioi_zpow_kappa_div_one_add hq0 hκ_diff
        (hκ_bd (θ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) ((n : ℤ) - 1))
        hz_slit).norm
    · have hτ : 0 < τ := Set.mem_Ioi.mp hτ
      have hτ_pow : (τ : ℂ) ^ ((n : ℤ) - 1) = ((τ ^ ((n : ℤ) - 1) : ℝ) : ℂ) := by
        push_cast; rfl
      have hκp := hκ_pos hτ
      have h_eq : (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) =
          ((τ ^ ((n : ℤ) - 1) * (κ (τ : ℂ)).re : ℝ) : ℂ) := by
        apply Complex.ext
        · rw [hτ_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.ofReal_re]
        · rw [hτ_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im,
            hκp.2]
          ring
      have h_re_nn : 0 ≤ ((τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ)).re := by
        rw [h_eq, Complex.ofReal_re]
        exact mul_nonneg (zpow_nonneg hτ.le _) hκp.1
      have hnorm_eq : ‖(τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ)‖ =
          ((τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ)).re := by
        rw [h_eq, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by
          rw [h_eq, Complex.ofReal_re] at h_re_nn; exact h_re_nn)]
      have hden : ‖1 + (τ : ℂ) * (q : ℂ) * z‖⁻¹ ≤ 1 := by
        simpa [mul_assoc, ← Complex.ofReal_mul] using
          norm_one_add_mul_inv_le_of_re_nonneg (mul_nonneg hτ.le hq0.le) hz_re
      rw [norm_div, div_eq_mul_inv, hnorm_eq]
      exact mul_le_of_le_one_right h_re_nn hden
  calc q ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * ‖z‖ ^ n *
        ‖∫ τ in Set.Ioi (0 : ℝ),
          (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z)‖
      ≤ q ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * ‖z‖ ^ n *
          q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2)) := by gcongr
    _ = (q ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2))) *
          ‖z‖ ^ n := by ring
    _ = q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
        rw [← zpow_add₀ hq0.ne', show ((n : ℤ) - 3) = (n : ℤ) - (2 * 1 + 1) by ring,
          int_mul_sub_odd_div_two]
        congr 2; ring

/-- Half-plane bound `\eqref{RNbound0}` on `vHyperE`:
for $\mathrm{Re}(z) \ge 0$, $z \ne 0$, $|v_{n,E}(z)| \le q^{-n} |z|^n$. -/
theorem norm_vHyperE_le_of_re_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {z : ℂ} (hz_re : 0 ≤ z.re) (hz0 : z ≠ 0) :
    ‖vHyperE q n z‖ ≤ q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
  simpa only [vHyperE_def] using
    norm_vHyper_le_of_re_nonneg_of_kappa hq0 (differentiableOn_kappaE_slitPlane hq0 hq1)
      (fun hθ0 hθ k ↦ kappaE_superpoly_bound hq0 hq1 hθ0.le hθ k)
      (fun ht ↦ kappaE_ofReal_pos_re_nonneg hq0 hq1 ht)
      (integral_kappaE_moment_int hq0 hq1) n hz_re hz0

/-- Half-plane bound `\eqref{RNbound0}` on `vHyperTheta`:
for $\mathrm{Re}(z) \ge 0$, $z \ne 0$, $|v_{n,\theta}(z)| \le q^{-n} |z|^n$. -/
theorem norm_vHyperTheta_le_of_re_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {z : ℂ} (hz_re : 0 ≤ z.re) (hz0 : z ≠ 0) :
    ‖vHyperTheta q n z‖ ≤ q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
  simpa only [vHyperTheta_def] using
    norm_vHyper_le_of_re_nonneg_of_kappa hq0 (differentiableOn_kappaTheta_slitPlane hq0 hq1)
      (fun hθ0 hθ k ↦ kappaTheta_superpoly_bound hq0 hq1 hθ0 hθ k)
      (fun ht ↦ kappaTheta_ofReal_pos_re_nonneg hq0 hq1 ht)
      (integral_kappaTheta_moment hq0 hq1) n hz_re hz0

/-- Sector bound `\eqref{RNboundC}` on `vHyperE` for $|\arg z| \in (\pi/2, \pi)$:
with $\zeta = |\arg z| - \pi/2$, $|v_{n,E}(z)| \le \exp(-\zeta^2 / (2 \ln q)) q^{-n} |z|^n$. -/
theorem norm_vHyperE_le_of_sector {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {z : ℂ} (hz_lo : Real.pi / 2 < |z.arg|) (hz_hi : |z.arg| < Real.pi) :
    ‖vHyperE q n z‖ ≤
      Real.exp (-((|z.arg| - Real.pi / 2) ^ 2) / (2 * Real.log q)) * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_lo; linarith [Real.pi_pos]
  have hz_slit : z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun hpi ↦ ?_, hz0⟩
    rw [hpi, abs_of_pos Real.pi_pos] at hz_hi
    exact lt_irrefl _ hz_hi
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  set ζ : ℝ := |z.arg| - Real.pi / 2
  have hζ0 : 0 < ζ := sub_pos.mpr hz_lo
  have hζ_hi : ζ < Real.pi / 2 := by dsimp [ζ]; linarith
  have hcauchy_rot :
      (∫ τ in Set.Ioi (0 : ℝ),
        (τ : ℂ) ^ ((n : ℤ) - 1) * kappaE q (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z)) =
      Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) *
        ∫ r in Set.Ioi (0 : ℝ),
          (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) * (r : ℂ)) ^
              ((n : ℤ) - 1) *
            kappaE q (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) *
              (r : ℂ)) /
            (1 + (q : ℂ) * z *
              (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) * (r : ℂ))) := by
    set sgn : ℝ := if 0 < z.arg then -1 else 1
    have hsgn : (if 0 < z.arg then -ζ else ζ) = sgn * ζ := by
      dsimp [sgn]; split_ifs <;> ring
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    let u₀ : ℂ := Complex.exp (((sgn * (ζ / 2) : ℝ) : ℂ) * Complex.I)
    let w₁ : ℂ := Complex.exp ((((-sgn) * (ζ / 2) : ℝ) : ℂ) * Complex.I)
    let w₂ : ℂ := Complex.exp (((sgn * (ζ / 2) : ℝ) : ℂ) * Complex.I)
    let g : ℂ → ℂ := fun w ↦ (u₀ * w) ^ ((n : ℤ) - 1) * kappaE q (u₀ * w) /
      (1 + (q : ℂ) * z * (u₀ * w))
    set θ : ℝ := Real.pi / 4
    have hθ0 : 0 < θ := by dsimp [θ]; positivity
    have hθ_lt : θ < Real.pi / 2 := by dsimp [θ]; linarith [Real.pi_pos]
    have hθ_pi : θ < Real.pi := by dsimp [θ]; linarith [Real.pi_pos]
    have hw₁_mem : w₁ ∈ Complex.openSector θ :=
      Complex.exp_mul_I_mem_openSector (by
        dsimp [sgn, θ]; split_ifs
        · rw [neg_neg, one_mul, abs_of_pos (half_pos hζ0)]; linarith
        · rw [neg_one_mul, abs_neg, abs_of_pos (half_pos hζ0)]; linarith)
    have hw₂_mem : w₂ ∈ Complex.openSector θ :=
      Complex.exp_mul_I_mem_openSector (by
        dsimp [sgn, θ]; split_ifs
        · rw [neg_one_mul, abs_neg, abs_of_pos (half_pos hζ0)]; linarith
        · rw [one_mul, abs_of_pos (half_pos hζ0)]; linarith)
    have hu₀w_mem : ∀ w ∈ Complex.openSector θ,
        u₀ * w ∈ Complex.openSector (Real.pi / 2) := fun w hw ↦ by
      obtain ⟨hw0, hw_arg⟩ := Complex.mem_openSector_iff.mp hw
      have hu₀_arg : u₀.arg = sgn * (ζ / 2) := by
        have hmem : sgn * (ζ / 2) ∈ Set.Ioc (-Real.pi) Real.pi := by
          dsimp [sgn]; split_ifs <;> constructor <;> linarith [Real.pi_pos]
        dsimp [u₀]; rw [Complex.exp_mul_I]; exact Complex.arg_cos_add_sin_mul_I hmem
      have harg_bd : |u₀.arg + w.arg| < Real.pi / 2 := by
        rw [hu₀_arg]
        have habs : |sgn * (ζ / 2)| = ζ / 2 := by
          dsimp [sgn]; split_ifs
          · rw [neg_one_mul, abs_neg, abs_of_pos (half_pos hζ0)]
          · rw [one_mul, abs_of_pos (half_pos hζ0)]
        calc |sgn * (ζ / 2) + w.arg| ≤ |sgn * (ζ / 2)| + |w.arg| := abs_add_le _ _
          _ < ζ / 2 + θ := by linarith
          _ < Real.pi / 2 := by dsimp [θ]; linarith
      have h' := abs_lt.mp (harg_bd.trans (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi))
      refine Complex.mem_openSector_iff.mpr ⟨mul_ne_zero (Complex.exp_ne_zero _) hw0, ?_⟩
      rwa [Complex.arg_mul (Complex.exp_ne_zero _) hw0 ⟨h'.1, h'.2.le⟩]
    set δ₀ : ℝ := Real.pi / 4 - ζ / 2
    have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
    have hδ₀_lt : δ₀ < Real.pi := by dsimp [δ₀]; linarith [Real.pi_pos]
    have hqz_mul_bd : ∀ w ∈ Complex.openSector θ,
        (q : ℂ) * z * (u₀ * w) ∈ Complex.openSector (Real.pi - δ₀) := fun w hw ↦ by
      obtain ⟨hw0, hw_arg⟩ := Complex.mem_openSector_iff.mp hw
      have hu₀_arg : u₀.arg = sgn * (ζ / 2) := by
        have hmem : sgn * (ζ / 2) ∈ Set.Ioc (-Real.pi) Real.pi := by
          dsimp [sgn]; split_ifs <;> constructor <;> linarith [Real.pi_pos]
        dsimp [u₀]; rw [Complex.exp_mul_I]; exact Complex.arg_cos_add_sin_mul_I hmem
      have hqz_arg : ((q : ℂ) * z).arg = z.arg := Complex.arg_real_mul _ hq0
      have huw_sum : |u₀.arg + w.arg| < Real.pi := by
        have habs : |u₀.arg| = ζ / 2 := by
          rw [hu₀_arg]; dsimp [sgn]; split_ifs
          · rw [neg_one_mul, abs_neg, abs_of_pos (half_pos hζ0)]
          · rw [one_mul, abs_of_pos (half_pos hζ0)]
        calc |u₀.arg + w.arg| ≤ |u₀.arg| + |w.arg| := abs_add_le _ _
          _ < ζ / 2 + θ := by linarith
          _ < Real.pi := by dsimp [θ]; linarith [Real.pi_pos]
      have huw_arg : (u₀ * w).arg = u₀.arg + w.arg := by
        have h' := abs_lt.mp huw_sum
        exact Complex.arg_mul (Complex.exp_ne_zero _) hw0 ⟨h'.1, h'.2.le⟩
      have hsum_bd : |((q : ℂ) * z).arg + (u₀ * w).arg| < Real.pi - δ₀ := by
        rw [hqz_arg, huw_arg, hu₀_arg]
        dsimp [sgn, θ, ζ, δ₀] at *
        split_ifs with hpos
        · have hz_pos : z.arg = |z.arg| := (abs_of_pos hpos).symm
          have hw_abs := abs_lt.mp hw_arg
          rw [abs_lt]; constructor <;> linarith
        · have hz_neg : z.arg = -|z.arg| := by
            rw [abs_of_nonpos (not_lt.mp hpos), neg_neg]
          have hw_abs := abs_lt.mp hw_arg
          rw [abs_lt]; constructor <;> linarith
      have h' := abs_lt.mp (hsum_bd.trans_le (sub_le_self Real.pi hδ₀_pos.le))
      refine Complex.mem_openSector_iff.mpr
        ⟨mul_ne_zero (mul_ne_zero hq_ne hz0) (mul_ne_zero (Complex.exp_ne_zero _) hw0), ?_⟩
      rwa [Complex.arg_mul (mul_ne_zero hq_ne hz0) (mul_ne_zero (Complex.exp_ne_zero _) hw0)
        ⟨h'.1, h'.2.le⟩]
    have hsin_pos : 0 < Real.sin (δ₀ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hg_diff : DifferentiableOn ℂ g (Complex.openSector θ) := by
      intro w hw
      have huw_mem := hu₀w_mem w hw
      have huw_slit : u₀ * w ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane (by linarith [Real.pi_pos]) huw_mem
      have huw0 : u₀ * w ≠ 0 := Complex.slitPlane_ne_zero huw_slit
      have hd_mul : DifferentiableAt ℂ (fun x : ℂ ↦ u₀ * x) w :=
        (differentiableAt_fun_id : DifferentiableAt ℂ (fun u : ℂ ↦ u) w).const_mul u₀
      have hpow : DifferentiableAt ℂ (fun x : ℂ ↦ (u₀ * x) ^ ((n : ℤ) - 1)) w :=
        hd_mul.zpow (Or.inl huw0)
      have hkap : DifferentiableAt ℂ (fun x : ℂ ↦ kappaE q (u₀ * x)) w :=
        ((differentiableOn_kappaE_slitPlane hq0 hq1).differentiableAt
          (Complex.isOpen_slitPlane.mem_nhds huw_slit)).comp w hd_mul
      have hden_ne : 1 + (q : ℂ) * z * (u₀ * w) ≠ 0 := by
        have hlow := one_add_mul_lower_bound_of_mem_openSector hδ₀_pos hδ₀_lt (hqz_mul_bd w hw)
        intro h0; rw [h0, norm_zero] at hlow; linarith
      have hden : DifferentiableAt ℂ (fun x : ℂ ↦ 1 + (q : ℂ) * z * (u₀ * x)) w :=
        (hd_mul.const_mul ((q : ℂ) * z)).const_add 1
      exact ((hpow.mul hkap).div hden hden_ne).differentiableWithinAt
    have hg_bd : ∃ C : ℝ, ∀ w ∈ Complex.openSector θ, ‖g w‖ ≤ C / (1 + ‖w‖) ^ 2 := by
      obtain ⟨C₁, _, hE⟩ := kappaE_superpoly_bound (θ := Real.pi / 2) hq0 hq1
        (by positivity) (by linarith [Real.pi_pos]) ((n : ℤ) - 1)
      refine ⟨C₁ / Real.sin (δ₀ / 2), fun w hw ↦ ?_⟩
      have huw_mem := hu₀w_mem w hw
      have hnorm_uw : ‖u₀ * w‖ = ‖w‖ := by
        rw [norm_mul]; dsimp [u₀]; rw [Complex.norm_exp_ofReal_mul_I, one_mul]
      have hden_low := one_add_mul_lower_bound_of_mem_openSector hδ₀_pos hδ₀_lt (hqz_mul_bd w hw)
      dsimp [g]; rw [norm_div]
      calc ‖(u₀ * w) ^ ((n : ℤ) - 1) * kappaE q (u₀ * w)‖ / ‖1 + (q : ℂ) * z * (u₀ * w)‖
          ≤ (C₁ / (1 + ‖u₀ * w‖) ^ 2) / Real.sin (δ₀ / 2) :=
            div_le_div₀ (by positivity) (hE (u₀ * w) huw_mem) hsin_pos hden_low
        _ = C₁ / Real.sin (δ₀ / 2) / (1 + ‖w‖) ^ 2 := by rw [hnorm_uw]; ring
    have hc1 := Complex.setIntegral_Ioi_mul_eq_inv_mul hθ0 hg_diff hg_bd hw₁_mem
    have hc2 := Complex.setIntegral_Ioi_mul_eq_inv_mul hθ0 hg_diff hg_bd hw₂_mem
    have hu₀w₁ : u₀ * w₁ = 1 := by
      dsimp [u₀, w₁]; rw [← Complex.exp_add]
      rw [show (((sgn * (ζ / 2) : ℝ) : ℂ) * Complex.I +
        ((-sgn * (ζ / 2) : ℝ) : ℂ) * Complex.I) = 0 by push_cast; ring, Complex.exp_zero]
    have hu₀w₂ : u₀ * w₂ = Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) := by
      rw [hsgn]; dsimp [u₀, w₂]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hlhs1 : (∫ x in Set.Ioi (0 : ℝ), g (w₁ * (x : ℂ))) =
        ∫ τ in Set.Ioi (0 : ℝ),
          (τ : ℂ) ^ ((n : ℤ) - 1) * kappaE q (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      dsimp [g]; rw [← mul_assoc, hu₀w₁, one_mul]; ring
    have hlhs2 : (∫ r in Set.Ioi (0 : ℝ), g (w₂ * (r : ℂ))) =
        ∫ r in Set.Ioi (0 : ℝ),
          (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) * (r : ℂ)) ^
              ((n : ℤ) - 1) *
            kappaE q (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) *
              (r : ℂ)) /
            (1 + (q : ℂ) * z *
              (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) * (r : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp [g]; rw [← mul_assoc, hu₀w₂]
    rw [hlhs1] at hc1
    rw [hlhs2] at hc2
    have hw_prod :
        w₁⁻¹ * w₂ = Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) := by
      rw [hsgn]; dsimp [w₁, w₂]; rw [← Complex.exp_neg, ← Complex.exp_add]
      congr 1; push_cast; ring
    have h_g_eq : (∫ x in Set.Ioi (0 : ℝ), g (x : ℂ)) =
        w₂ * ∫ r in Set.Ioi (0 : ℝ),
          (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) * (r : ℂ)) ^
              ((n : ℤ) - 1) *
            kappaE q (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) *
              (r : ℂ)) /
            (1 + (q : ℂ) * z *
              (Complex.exp (((if 0 < z.arg then -ζ else ζ : ℝ) : ℂ) * Complex.I) * (r : ℂ))) := by
      rw [hc2, ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
    rw [hc1, h_g_eq, ← mul_assoc, hw_prod]
  rw [vHyperE_def, zpow_mul_kappa_div_one_add_eq hq0 (differentiableOn_kappaE_slitPlane hq0 hq1)
    (fun hθ0 hθ k ↦ kappaE_superpoly_bound hq0 hq1 hθ0.le hθ k) n hz_slit, hcauchy_rot,
    norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_zpow, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hq0.le]
  set α : ℝ := if 0 < z.arg then -ζ else ζ
  have hα_abs : |α| = ζ := by dsimp [α]; split_ifs <;> simp [abs_of_pos hζ0]
  have hα_lt : |α| < Real.pi := by rw [hα_abs]; linarith [Real.pi_pos]
  have h_int_bd :
      ‖∫ r in Set.Ioi (0 : ℝ),
        (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) ^ ((n : ℤ) - 1) *
          kappaE q (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) /
          (1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)))‖ ≤
      Real.exp (-(ζ ^ 2) / (2 * Real.log q)) * q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2)) := by
    have h_int_re : IntegrableOn (fun r : ℝ ↦ Real.exp (-(ζ ^ 2) / (2 * Real.log q)) *
        ((r : ℂ) ^ ((n : ℤ) - 1) * kappaE q (r : ℂ)).re) (Set.Ioi (0 : ℝ)) := by
      change IntegrableOn (fun r : ℝ ↦ Real.exp (-(ζ ^ 2) / (2 * Real.log q)) *
          RCLike.re ((r : ℂ) ^ ((n : ℤ) - 1) * kappaE q (r : ℂ))) (Set.Ioi (0 : ℝ))
      exact ((integrableOn_Ioi_zpow_kappa (differentiableOn_kappaE_slitPlane hq0 hq1)
        (kappaE_superpoly_bound (θ := Real.pi / 2) hq0 hq1 (by positivity)
          (by linarith [Real.pi_pos]) ((n : ℤ) - 1))).re).const_mul _
    have h_mom_re : (∫ r in Set.Ioi (0 : ℝ), Real.exp (-(ζ ^ 2) / (2 * Real.log q)) *
        ((r : ℂ) ^ ((n : ℤ) - 1) * kappaE q (r : ℂ)).re) =
        Real.exp (-(ζ ^ 2) / (2 * Real.log q)) * q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2)) := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      have hre := congrArg Complex.re (integral_kappaE_moment_int hq0 hq1 (n : ℤ))
      have hint_re : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℤ) - 1) * kappaE q (t : ℂ)).re =
          ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ ((n : ℤ) - 1) * kappaE q (t : ℂ)).re :=
        (integral_re (integrableOn_Ioi_zpow_kappa (differentiableOn_kappaE_slitPlane hq0 hq1)
          (kappaE_superpoly_bound (θ := Real.pi / 2) hq0 hq1 (by positivity)
            (by linarith [Real.pi_pos]) ((n : ℤ) - 1)))).symm
      have hrhs : ((q : ℂ) ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2))).re =
          q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2)) := by
        rw [← Complex.ofReal_zpow, Complex.ofReal_re]
      rw [hint_re, hrhs] at hre
      exact hre
    rw [← h_mom_re]
    have hmeas_lhs : AEStronglyMeasurable
        (fun r : ℝ ↦ (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) ^ ((n : ℤ) - 1) *
          kappaE q (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) /
          (1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ))))
        (volume.restrict (Set.Ioi 0)) := by
      have hcont : ContinuousOn
          (fun r : ℝ ↦ (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) ^ ((n : ℤ) - 1) *
            kappaE q (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) /
            (1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ))))
          (Set.Ioi 0) := by
        intro r hr
        have hr_pos : 0 < r := Set.mem_Ioi.mp hr
        set e : ℂ := Complex.exp ((α : ℂ) * Complex.I)
        have her_slit : e * (r : ℂ) ∈ Complex.slitPlane :=
          Complex.openSector_subset_slitPlane le_rfl (by
            rw [mul_comm, Complex.ofReal_mul_mem_openSector_iff hr_pos]
            exact Complex.exp_mul_I_mem_openSector hα_lt)
        have her0 : e * (r : ℂ) ≠ 0 := Complex.slitPlane_ne_zero her_slit
        have hden_ne : 1 + (q : ℂ) * z * (e * (r : ℂ)) ≠ 0 := by
          have hz_re_eq : (z * e).re = 0 := by
            have hz_eq : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
              (Complex.norm_mul_exp_arg_mul_I z).symm
            have hadd : (z.arg : ℂ) * Complex.I + (α : ℂ) * Complex.I =
                (((if 0 < z.arg then Real.pi / 2 else -(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
              dsimp [α, ζ]
              split_ifs with hpos
              · rw [abs_of_pos hpos]; push_cast; ring
              · rw [abs_of_nonpos (not_lt.mp hpos)]; push_cast; ring
            dsimp [e]
            rw [hz_eq, mul_assoc, ← Complex.exp_add, hadd, Complex.exp_mul_I]
            split_ifs <;> simp
          have hmul_re : ((q : ℂ) * z * (e * (r : ℂ))).re = 0 := by
            have heq : (q : ℂ) * z * (e * (r : ℂ)) = ((q * r : ℝ) : ℂ) * (z * e) := by
              push_cast; ring
            rw [heq, Complex.re_ofReal_mul, hz_re_eq, mul_zero]
          intro h0
          have hre0 := congrArg Complex.re h0
          simp [hmul_re] at hre0
        have hd_mul : DifferentiableAt ℂ (fun x : ℂ ↦ e * x) (r : ℂ) :=
          (differentiableAt_fun_id : DifferentiableAt ℂ (fun u : ℂ ↦ u) (r : ℂ)).const_mul e
        have hd_pow : DifferentiableAt ℂ (fun x : ℂ ↦ (e * x) ^ ((n : ℤ) - 1)) (r : ℂ) :=
          hd_mul.zpow (Or.inl her0)
        have hd_kap : DifferentiableAt ℂ (fun x : ℂ ↦ kappaE q (e * x)) (r : ℂ) :=
          ((differentiableOn_kappaE_slitPlane hq0 hq1).differentiableAt
            (Complex.isOpen_slitPlane.mem_nhds her_slit)).comp (r : ℂ) hd_mul
        have hd_den : DifferentiableAt ℂ (fun x : ℂ ↦ 1 + (q : ℂ) * z * (e * x)) (r : ℂ) :=
          (hd_mul.const_mul ((q : ℂ) * z)).const_add 1
        exact ((hd_pow.mul hd_kap).div hd_den hden_ne).continuousAt.comp_continuousWithinAt
          Complex.continuous_ofReal.continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.setIntegral_mono_on ?_ h_int_re measurableSet_Ioi fun r hr ↦ ?_)
    · refine h_int_re.mono' hmeas_lhs.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := Set.mem_Ioi.mp hr
      have hz_re_eq : (z * Complex.exp ((α : ℂ) * Complex.I)).re = 0 := by
        have hz_eq : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I z).symm
        have hadd : (z.arg : ℂ) * Complex.I + (α : ℂ) * Complex.I =
            (((if 0 < z.arg then Real.pi / 2 else -(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
          dsimp [α, ζ]; split_ifs with hpos
          · rw [abs_of_pos hpos]; push_cast; ring
          · rw [abs_of_nonpos (not_lt.mp hpos)]; push_cast; ring
        rw [hz_eq, mul_assoc, ← Complex.exp_add, hadd, Complex.exp_mul_I]
        split_ifs <;> simp
      have hden_ge : 1 ≤ ‖1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ))‖ := by
        have hre : (1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ))).re = 1 := by
          have heq : (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) =
              ((q * r : ℝ) : ℂ) * (z * Complex.exp ((α : ℂ) * Complex.I)) := by push_cast; ring
          rw [Complex.add_re, Complex.one_re, heq, Complex.re_ofReal_mul, hz_re_eq, mul_zero,
            add_zero]
        exact hre ▸ Complex.re_le_norm _
      have hnorm_pow : ‖(Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) ^ ((n : ℤ) - 1)‖ =
          r ^ ((n : ℤ) - 1) := by
        rw [norm_zpow, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]
      have hnorm_kap := norm_kappaE_mul_exp_I_of_pos hq0 hq1 hr_pos hα_lt
      rw [norm_norm, norm_div, norm_mul, hnorm_pow, hnorm_kap, ← sq_abs α, hα_abs, div_eq_mul_inv]
      have hκ_pos := kappaE_ofReal_pos_re_nonneg hq0 hq1 hr_pos
      have hr_pow : (r : ℂ) ^ ((n : ℤ) - 1) = ((r ^ ((n : ℤ) - 1) : ℝ) : ℂ) := by push_cast; rfl
      have h_eq : ((r : ℂ) ^ ((n : ℤ) - 1) * kappaE q (r : ℂ)).re =
          r ^ ((n : ℤ) - 1) * (kappaE q (r : ℂ)).re := by
        rw [hr_pow, Complex.re_ofReal_mul]
      rw [h_eq]
      have hnn : 0 ≤ Real.exp (-(ζ ^ 2) / (2 * Real.log q)) *
          (r ^ ((n : ℤ) - 1) * (kappaE q (r : ℂ)).re) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (zpow_nonneg hr_pos.le _) hκ_pos.1)
      calc r ^ ((n : ℤ) - 1) * (Real.exp (-(ζ ^ 2) / (2 * Real.log q)) * (kappaE q (r : ℂ)).re) *
            ‖1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ))‖⁻¹
          = Real.exp (-(ζ ^ 2) / (2 * Real.log q)) *
              (r ^ ((n : ℤ) - 1) * (kappaE q (r : ℂ)).re) *
              ‖1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ))‖⁻¹ := by ring
        _ ≤ Real.exp (-(ζ ^ 2) / (2 * Real.log q)) *
              (r ^ ((n : ℤ) - 1) * (kappaE q (r : ℂ)).re) * 1 :=
            mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hden_ge) hnn
        _ = Real.exp (-(ζ ^ 2) / (2 * Real.log q)) *
              (r ^ ((n : ℤ) - 1) * (kappaE q (r : ℂ)).re) := mul_one _
    · have hr_pos : 0 < r := Set.mem_Ioi.mp hr
      have hz_re_eq : (z * Complex.exp ((α : ℂ) * Complex.I)).re = 0 := by
        have hz_eq : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I z).symm
        have hadd : (z.arg : ℂ) * Complex.I + (α : ℂ) * Complex.I =
            (((if 0 < z.arg then Real.pi / 2 else -(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
          dsimp [α, ζ]; split_ifs with hpos
          · rw [abs_of_pos hpos]; push_cast; ring
          · rw [abs_of_nonpos (not_lt.mp hpos)]; push_cast; ring
        rw [hz_eq, mul_assoc, ← Complex.exp_add, hadd, Complex.exp_mul_I]
        split_ifs <;> simp
      have hden_ge : 1 ≤ ‖1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ))‖ := by
        have hre : (1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ))).re = 1 := by
          have heq : (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) =
              ((q * r : ℝ) : ℂ) * (z * Complex.exp ((α : ℂ) * Complex.I)) := by push_cast; ring
          rw [Complex.add_re, Complex.one_re, heq, Complex.re_ofReal_mul, hz_re_eq, mul_zero,
            add_zero]
        exact hre ▸ Complex.re_le_norm _
      have hnorm_pow : ‖(Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ)) ^ ((n : ℤ) - 1)‖ =
          r ^ ((n : ℤ) - 1) := by
        rw [norm_zpow, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]
      have hnorm_kap := norm_kappaE_mul_exp_I_of_pos hq0 hq1 hr_pos hα_lt
      rw [norm_div, norm_mul, hnorm_pow, hnorm_kap, ← sq_abs α, hα_abs, div_eq_mul_inv]
      have hκ_pos := kappaE_ofReal_pos_re_nonneg hq0 hq1 hr_pos
      have hr_pow : (r : ℂ) ^ ((n : ℤ) - 1) = ((r ^ ((n : ℤ) - 1) : ℝ) : ℂ) := by push_cast; rfl
      have h_eq : ((r : ℂ) ^ ((n : ℤ) - 1) * kappaE q (r : ℂ)).re =
          r ^ ((n : ℤ) - 1) * (kappaE q (r : ℂ)).re := by
        rw [hr_pow, Complex.re_ofReal_mul]
      rw [h_eq]
      have hnn : 0 ≤ Real.exp (-(ζ ^ 2) / (2 * Real.log q)) *
          (r ^ ((n : ℤ) - 1) * (kappaE q (r : ℂ)).re) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (zpow_nonneg hr_pos.le _) hκ_pos.1)
      calc r ^ ((n : ℤ) - 1) * (Real.exp (-(ζ ^ 2) / (2 * Real.log q)) * (kappaE q (r : ℂ)).re) *
            ‖1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ))‖⁻¹
          = Real.exp (-(ζ ^ 2) / (2 * Real.log q)) *
              (r ^ ((n : ℤ) - 1) * (kappaE q (r : ℂ)).re) *
              ‖1 + (q : ℂ) * z * (Complex.exp ((α : ℂ) * Complex.I) * (r : ℂ))‖⁻¹ := by ring
        _ ≤ Real.exp (-(ζ ^ 2) / (2 * Real.log q)) *
              (r ^ ((n : ℤ) - 1) * (kappaE q (r : ℂ)).re) * 1 :=
            mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hden_ge) hnn
        _ = Real.exp (-(ζ ^ 2) / (2 * Real.log q)) *
              (r ^ ((n : ℤ) - 1) * (kappaE q (r : ℂ)).re) := mul_one _
  calc q ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * ‖z‖ ^ n *
        ‖∫ r in Set.Ioi (0 : ℝ), _‖
      ≤ q ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * ‖z‖ ^ n *
          (Real.exp (-(ζ ^ 2) / (2 * Real.log q)) * q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2))) := by
        gcongr
    _ = Real.exp (-(ζ ^ 2) / (2 * Real.log q)) *
          (q ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2))) *
          ‖z‖ ^ n := by ring
    _ = Real.exp (-(ζ ^ 2) / (2 * Real.log q)) * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
        rw [← zpow_add₀ hq0.ne', show ((n : ℤ) - 3) = (n : ℤ) - (2 * 1 + 1) by ring,
          int_mul_sub_odd_div_two]
        congr 2; ring

end HyperterminantBounds

end Papers.arxiv_2611_12688
