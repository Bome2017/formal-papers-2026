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

public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.UniversalPeriodic

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2611_12688.AppendixTheta
import Papers.arxiv_2611_12688.ExactDiscreteSolutions
import Papers.arxiv_2611_12688.ExactSolutions
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.HyperterminantsAndStokes
import Papers.arxiv_2611_12688.LaplaceTable
import Papers.arxiv_2611_12688.PartialFractions
import Papers.arxiv_2611_12688.ResummationAndErrorBounds
import Papers.arxiv_2611_12688.ThetaIdentities
import Papers.arxiv_2611_12688.ThetaLogDerivAndReciprocal
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Differences of the $q$-Laplace Transforms (§1.3, §8)

This module formalizes the hyperterminant and full solution difference formulas of §8
(`\eqref{v1diff}`, `\eqref{820}`) and §1.3 (`\eqref{fulldifference}`) in `arXiv:2611.12688v1`
("Second-Order Linear $q$-Difference Equations" by Daniel Meikle and Adri Olde Daalhuis):

* Hyperterminant differences `vHyperTheta - vHyperDiscrete` and `vHyperTheta - vHyperE`
  for $n = 1$, $n = 0$, and general $n \ge 1$.
* Full solution differences `ySolTheta - ySolE` and `ySolTheta - ySolDiscrete`.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

/-! ### Hyperterminant Differences (`\eqref{v1diff}` and `\eqref{820}`) -/

section HyperterminantDifferences

private lemma q_norm_lt_one_d {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1

private lemma q_ne_zero_d {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

private lemma log_q_ne_zero_d {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (Real.log q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne

private lemma summable_int_qpow_mul_self_d {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a : ℂ) :
    Summable fun m : ℤ ↦ ‖(q : ℂ) ^ (m * (m - 1) / 2) * a ^ m‖ := by
  have ht : Tendsto (fun m : ℕ ↦ q ^ m * max ‖a‖ ‖a⁻¹‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const (max ‖a‖ ‖a⁻¹‖)
  obtain ⟨N, hN⟩ := (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).exists_forall_of_atTop
  have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + (2 * N + 1)) :=
    (summable_nat_add_iff (2 * N + 1)).mpr
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨(summable_nat_add_iff (2 * N + 1)).mp (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) hgeom), (summable_nat_add_iff (2 * N + 1)).mp (Summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom)⟩
  · set m := k + (2 * N + 1)
    have hmul : (N : ℤ) * m ≤ (m : ℤ) * ((m : ℤ) - 1) / 2 := by
      have hm_ge : (2 * (N : ℤ) + 1) ≤ m := by omega
      have : 2 * ((N : ℤ) * m) ≤ (m : ℤ) * ((m : ℤ) - 1) := by nlinarith
      omega
    rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le, zpow_natCast, norm_pow]
    calc q ^ ((m : ℤ) * ((m : ℤ) - 1) / 2) * ‖a‖ ^ m
        ≤ q ^ ((N : ℤ) * m) * (max ‖a‖ ‖a⁻¹‖) ^ m :=
          mul_le_mul ((zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hmul)
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _) (by positivity) (by positivity)
      _ = (q ^ N * max ‖a‖ ‖a⁻¹‖) ^ m := by
          rw [show (N : ℤ) * m = ((N * m : ℕ) : ℤ) by push_cast; rfl,
            zpow_natCast, pow_mul, mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (hN N le_rfl).le _
  · set m := k + (2 * N + 1)
    have hmul : (N : ℤ) * m ≤ (-(m : ℤ)) * (-(m : ℤ) - 1) / 2 := by
      have hm_ge : (2 * (N : ℤ) + 1) ≤ m := by omega
      have : 2 * ((N : ℤ) * m) ≤ (-(m : ℤ)) * (-(m : ℤ) - 1) := by nlinarith
      omega
    rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le, norm_zpow, zpow_neg,
      zpow_natCast, ← inv_pow, ← norm_inv]
    calc q ^ ((-(m : ℤ)) * (-(m : ℤ) - 1) / 2) * ‖a⁻¹‖ ^ m
        ≤ q ^ ((N : ℤ) * m) * (max ‖a‖ ‖a⁻¹‖) ^ m :=
          mul_le_mul ((zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mpr hmul)
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _) (by positivity) (by positivity)
      _ = (q ^ N * max ‖a‖ ‖a⁻¹‖) ^ m := by
          rw [show (N : ℤ) * m = ((N * m : ℕ) : ℤ) by push_cast; rfl,
            zpow_natCast, pow_mul, mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (hN N le_rfl).le _

private lemma bdd_inv_add_zpow_d {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a : ℂ}
    (ha0 : a ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℤ, ‖a * (q : ℂ) ^ n / (1 + a * (q : ℂ) ^ n)‖ ≤ B := by
  have hq_ne := q_ne_zero_d hq0
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).eventually_lt_const
    (lt_min (div_pos one_pos (by positivity : 0 < 2 * (‖a‖ + 1)))
      (half_pos (norm_pos_iff.mpr ha0)))).exists_forall_of_atTop
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  let B : ℝ := max (2 * ‖a‖ + 2)
    (S.sup' ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      fun n ↦ ‖a * (q : ℂ) ^ n / (1 + a * (q : ℂ) ^ n)‖)
  refine ⟨B, le_max_of_le_left (by positivity), fun n ↦ ?_⟩
  rcases le_or_gt (-(N : ℤ)) n with hlo | hlo
  · rcases le_or_gt n N with hhi | hhi
    · exact le_max_of_le_right (Finset.le_sup' (fun k ↦ ‖a * (q : ℂ) ^ k / (1 + a * (q : ℂ) ^ k)‖)
        (Finset.mem_Icc.mpr ⟨hlo, hhi⟩))
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
      have hqm : q ^ m < 1 / (2 * (‖a‖ + 1)) := (hN m (by omega)).trans_le (min_le_left _ _)
      have h1 : 1 / 2 ≤ ‖1 + a * (q : ℂ) ^ (m : ℤ)‖ := by
        have h := norm_sub_norm_le 1 (-(a * (q : ℂ) ^ (m : ℤ)))
        rw [norm_one, norm_neg, sub_neg_eq_add, norm_mul, zpow_natCast, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hq0.le] at h
        have : ‖a‖ * q ^ m ≤ 1 / 2 := by
          calc ‖a‖ * q ^ m ≤ ‖a‖ * (1 / (2 * (‖a‖ + 1))) := by gcongr
            _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
        rw [zpow_natCast]; linarith
      rw [zpow_natCast] at h1
      rw [norm_div, norm_mul, zpow_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      calc ‖a‖ * q ^ m / ‖1 + a * (q : ℂ) ^ m‖
          ≤ ‖a‖ * 1 / (1 / 2) := div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le hq1.le) (norm_nonneg _))
              (by norm_num) h1
        _ ≤ B := le_max_of_le_left (by linarith)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    have hqm : q ^ m < ‖a‖ / 2 := (hN m (by omega)).trans_le (min_le_right _ _)
    have h1 : ‖a‖ / 2 ≤ ‖a + (q : ℂ) ^ m‖ := by
      have h := norm_sub_norm_le a (-((q : ℂ) ^ m))
      rw [norm_neg, sub_neg_eq_add, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at h
      linarith
    have heq : a * (q : ℂ) ^ (-(m : ℤ)) / (1 + a * (q : ℂ) ^ (-(m : ℤ))) =
        a / (a + (q : ℂ) ^ m) := by
      rw [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero m hq_ne]; ring
    rw [heq, norm_div]
    calc ‖a‖ / ‖a + (q : ℂ) ^ m‖ ≤ ‖a‖ / (‖a‖ / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg a) (half_pos (norm_pos_iff.mpr ha0)) h1
      _ = 2 := by field_simp [norm_ne_zero_iff.mpr ha0]
      _ ≤ B := le_max_of_le_left (by linarith [norm_nonneg a])

private lemma summable_vHyperDiscrete_term_d {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z u : ℂ} (hz0 : z ≠ 0) (hu0 : u ≠ 0) (huz : ∀ k : ℤ, u / z ≠ -((q : ℂ) ^ k)) :
    Summable fun n : ℤ ↦
      u * (q : ℂ) ^ n /
        ((1 + u * (q : ℂ) ^ n) * qThetaFn (q : ℂ) (u * (q : ℂ) ^ n / ((q : ℂ) * z))) := by
  have hq_ne := q_ne_zero_d hq0
  have hqnorm := q_norm_lt_one_d hq0 hq1
  obtain ⟨B, _, hB⟩ := bdd_inv_add_zpow_d hq0 hq1 hu0
  let y : ℂ := u / ((q : ℂ) * z)
  have hy0 : y ≠ 0 := div_ne_zero hu0 (mul_ne_zero hq_ne hz0)
  have hy_pole : ∀ k : ℤ, y ≠ -((q : ℂ) ^ k) := fun k hk ↦ huz (k + 1) <| by
    calc u / z = (q : ℂ) * y := by dsimp [y]; field_simp [hq_ne, hz0]
      _ = -((q : ℂ) ^ (k + 1)) := by rw [hk, mul_neg, ← zpow_one_add₀ hq_ne, add_comm]
  have hθy0 : qThetaFn (q : ℂ) y ≠ 0 := qThetaFn_ne_zero hqnorm hy0 hy_pole
  refine ((summable_int_qpow_mul_self_d hq0 hq1 y).mul_left
    (B * ‖(qThetaFn (q : ℂ) y)⁻¹‖)).of_norm_bounded fun n ↦ ?_
  have hrew : u * (q : ℂ) ^ n /
        ((1 + u * (q : ℂ) ^ n) * qThetaFn (q : ℂ) (u * (q : ℂ) ^ n / ((q : ℂ) * z))) =
      (u * (q : ℂ) ^ n / (1 + u * (q : ℂ) ^ n)) * (qThetaFn (q : ℂ) y)⁻¹ *
        ((q : ℂ) ^ (n * (n - 1) / 2) * y ^ n) := by
    rw [show u * (q : ℂ) ^ n / ((q : ℂ) * z) = (q : ℂ) ^ n * y by dsimp [y]; ring,
      qThetaFn_qpow_mul hqnorm hq_ne n hy0,
      show (q : ℂ) ^ (-(n * (n - 1) / 2)) = ((q : ℂ) ^ (n * (n - 1) / 2))⁻¹ by rw [zpow_neg],
      show y ^ (-n) = (y ^ n)⁻¹ by rw [zpow_neg]]
    field_simp [hθy0, zpow_ne_zero _ hq_ne, zpow_ne_zero n hy0]
  rw [hrew, norm_mul, norm_mul]; gcongr; exact hB n

private lemma summable_norm_sub_inv_add_qpow_d {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x y : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : ∀ k : ℤ, x ≠ -((q : ℂ) ^ k)) (hy : ∀ k : ℤ, y ≠ -((q : ℂ) ^ k)) :
    Summable fun n : ℤ ↦ ‖x / (x + (q : ℂ) ^ (-n)) - y / (y + (q : ℂ) ^ (-n))‖ := by
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).eventually_lt_const
    (lt_min (div_pos one_pos (by positivity : 0 < 2 * (‖x‖ + ‖y‖ + 1)))
      (half_pos (lt_min (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hy0))))).exists_forall_of_atTop
  have hgeom := (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one hq0.le hq1)
  have hadd_ne : ∀ w : ℂ, (∀ j : ℤ, w ≠ -((q : ℂ) ^ j)) → ∀ j : ℤ, w + (q : ℂ) ^ j ≠ 0 :=
    fun w hw j h ↦ hw j (eq_neg_of_add_eq_zero_left h)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨(summable_nat_add_iff N).mp ((hgeom.mul_left (4 * ‖x - y‖)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_),
    (summable_nat_add_iff N).mp ((hgeom.mul_left (4 * ‖x - y‖ / (‖x‖ * ‖y‖))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_)⟩
  · set m := k + N
    have hqm_pos : 0 < q ^ m := pow_pos hq0 m
    have hqm_le : q ^ m ≤ 1 / (2 * (‖x‖ + ‖y‖ + 1)) := (hN m (by omega)).le.trans (min_le_left _ _)
    have hrew : x / (x + (q : ℂ) ^ (-(m : ℤ))) - y / (y + (q : ℂ) ^ (-(m : ℤ))) =
        (x - y) * (q : ℂ) ^ (-(m : ℤ)) /
          ((x + (q : ℂ) ^ (-(m : ℤ))) * (y + (q : ℂ) ^ (-(m : ℤ)))) := by
      rw [div_sub_div _ _ (hadd_ne x hx _) (hadd_ne y hy _)]; ring
    have hlb : ∀ w : ℂ, ‖w‖ ≤ ‖x‖ + ‖y‖ → (q ^ m)⁻¹ / 2 ≤ ‖w + (q : ℂ) ^ (-(m : ℤ))‖ :=
      fun w hw ↦ by
      have h := norm_sub_norm_le ((q : ℂ) ^ (-(m : ℤ))) (-w)
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_zpow, zpow_neg, zpow_natCast, Complex.norm_real,
        Real.norm_of_nonneg hq0.le] at h
      have h1 : ‖w‖ ≤ (q ^ m)⁻¹ / 2 := by
        calc ‖w‖ ≤ ‖x‖ + ‖y‖ + 1 := hw.trans (le_add_of_nonneg_right zero_le_one)
          _ ≤ (2 * q ^ m)⁻¹ := by
              rw [le_inv_comm₀ (by positivity) (by positivity)]
              calc 2 * q ^ m ≤ 2 * (1 / (2 * (‖x‖ + ‖y‖ + 1))) := by gcongr
                _ = (‖x‖ + ‖y‖ + 1)⁻¹ := by field_simp
          _ = (q ^ m)⁻¹ / 2 := by ring
      linarith
    rw [hrew, norm_div, norm_mul, norm_mul, norm_zpow, zpow_neg, zpow_natCast, Complex.norm_real,
      Real.norm_of_nonneg hq0.le]
    calc ‖x - y‖ * (q ^ m)⁻¹ / (‖x + (q : ℂ) ^ (-(m : ℤ))‖ * ‖y + (q : ℂ) ^ (-(m : ℤ))‖)
        ≤ ‖x - y‖ * (q ^ m)⁻¹ / (((q ^ m)⁻¹ / 2) * ((q ^ m)⁻¹ / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul (hlb x (le_add_of_nonneg_right (norm_nonneg _)))
              (hlb y (le_add_of_nonneg_left (norm_nonneg _))) (by positivity) (by positivity))
      _ = 4 * ‖x - y‖ * q ^ m := by field_simp [hqm_pos.ne']; ring
  · set m := k + N
    have hqm_le : q ^ m ≤ min ‖x‖ ‖y‖ / 2 := (hN m (by omega)).le.trans (min_le_right _ _)
    have hrew : x / (x + (q : ℂ) ^ (-(-(m : ℤ)))) - y / (y + (q : ℂ) ^ (-(-(m : ℤ)))) =
        (x - y) * (q : ℂ) ^ (m : ℤ) / ((x + (q : ℂ) ^ (m : ℤ)) * (y + (q : ℂ) ^ (m : ℤ))) := by
      simp only [neg_neg]; rw [div_sub_div _ _ (hadd_ne x hx _) (hadd_ne y hy _)]; ring
    have hlb : ∀ w : ℂ, min ‖x‖ ‖y‖ ≤ ‖w‖ → ‖w‖ / 2 ≤ ‖w + (q : ℂ) ^ (m : ℤ)‖ :=
      fun w hw ↦ by
      have h := norm_sub_norm_le w (-((q : ℂ) ^ (m : ℤ)))
      rw [norm_neg, sub_neg_eq_add, zpow_natCast, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hq0.le] at h
      rw [zpow_natCast]
      linarith [hqm_le.trans (div_le_div_of_nonneg_right hw two_pos.le)]
    rw [hrew, norm_div, norm_mul, norm_mul, zpow_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hq0.le]
    calc ‖x - y‖ * q ^ m / (‖x + (q : ℂ) ^ m‖ * ‖y + (q : ℂ) ^ m‖)
        ≤ ‖x - y‖ * q ^ m / ((‖x‖ / 2) * (‖y‖ / 2)) :=
          div_le_div_of_nonneg_left (by positivity)
            (mul_pos (half_pos (norm_pos_iff.mpr hx0)) (half_pos (norm_pos_iff.mpr hy0)))
            (mul_le_mul (by simpa [zpow_natCast] using hlb x (min_le_left _ _))
              (by simpa [zpow_natCast] using hlb y (min_le_right _ _))
              (by positivity) (by positivity))
      _ = 4 * ‖x - y‖ / (‖x‖ * ‖y‖) * q ^ m := by ring

private lemma vHyperDiscrete_sub_vHyperDiscrete_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z w lam : ℂ} (hz : z ∈ Complex.slitPlane) (hz_q : ∀ k : ℤ, z ≠ (q : ℂ) ^ k)
    (hw0 : w ≠ 0) (hw_pole : ∀ k : ℤ, w ≠ -((q : ℂ) ^ k))
    (hwz_pole : ∀ k : ℤ, w / z ≠ -((q : ℂ) ^ k))
    (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k))
    (hlamz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k)) :
    (q : ℂ) ^ 2 * (vHyperDiscrete q w 1 z - vHyperDiscrete q lam 1 z) =
      (pUniversalD q z w - pUniversalD q z lam) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z) := by
  have hq_ne := q_ne_zero_d hq0
  have hqnorm := q_norm_lt_one_d hq0 hq1
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have h1z_ne : (-1 / ((q : ℂ) * z)) ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero hq_ne hz0)
  have h1z_pole : ∀ k : ℤ, (-1 / ((q : ℂ) * z)) ≠ -((q : ℂ) ^ k) := fun k hk ↦ by
    refine hz_q (-(k + 1)) ?_
    have hqn : (q : ℂ) ^ k ≠ 0 := zpow_ne_zero k hq_ne
    calc z = ((q : ℂ) * (-(-1 / ((q : ℂ) * z))))⁻¹ := by field_simp [hq_ne, hz0]
      _ = ((q : ℂ) * (-(-((q : ℂ) ^ k))))⁻¹ := by rw [hk]
      _ = (q : ℂ) ^ (-(k + 1)) := by
          rw [neg_neg, zpow_neg, zpow_add₀ hq_ne, zpow_one]; field_simp [hq_ne, hqn]
  have hw_qz0 : w / ((q : ℂ) * z) ≠ 0 := div_ne_zero hw0 (mul_ne_zero hq_ne hz0)
  have hlam_qz0 : lam / ((q : ℂ) * z) ≠ 0 := div_ne_zero hlam0 (mul_ne_zero hq_ne hz0)
  have hqz_pole : ∀ {u : ℂ}, (∀ k : ℤ, u / z ≠ -((q : ℂ) ^ k)) →
      ∀ k : ℤ, u / ((q : ℂ) * z) ≠ -((q : ℂ) ^ k) := fun {u} huz k hk ↦ huz (k + 1) <| by
    calc u / z = (q : ℂ) * (u / ((q : ℂ) * z)) := by field_simp [hq_ne, hz0]
      _ = -((q : ℂ) ^ (k + 1)) := by rw [hk, mul_neg, ← zpow_one_add₀ hq_ne, add_comm]
  have hw_qz_pole := hqz_pole hwz_pole
  have hlam_qz_pole := hqz_pole hlamz_pole
  let c₀ : ℂ := TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3
  have hc₀_ne : c₀ ≠ 0 :=
    pow_ne_zero 3 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqnorm hqnorm)
  let c : ℤ → ℂ := fun m ↦
    (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) / ((q : ℂ) ^ (-m) - 1 / ((q : ℂ) * z))
  have hc_sum : Summable fun m : ℤ ↦ ‖c m‖ := by
    simpa only [c, sub_eq_add_neg, neg_div, add_comm ((q : ℂ) ^ (-_ : ℤ))] using
      summable_norm_inv_qThetaFn_term hq0 hq1 h1z_ne h1z_pole
  let Δ₁ : ℤ → ℂ := fun n ↦ w / (w + (q : ℂ) ^ (-n)) - lam / (lam + (q : ℂ) ^ (-n))
  let Δ₂ : ℤ → ℂ := fun k ↦
    (w / ((q : ℂ) * z)) / (w / ((q : ℂ) * z) + (q : ℂ) ^ (-k)) -
      (lam / ((q : ℂ) * z)) / (lam / ((q : ℂ) * z) + (q : ℂ) ^ (-k))
  have hΔ₁_sum : Summable fun n : ℤ ↦ ‖Δ₁ n‖ :=
    summable_norm_sub_inv_add_qpow_d hq0 hq1 hw0 hlam0 hw_pole hlam_pole
  have hΔ₂_sum : Summable fun k : ℤ ↦ ‖Δ₂ k‖ :=
    summable_norm_sub_inv_add_qpow_d hq0 hq1 hw_qz0 hlam_qz0 hw_qz_pole hlam_qz_pole
  have hexp_u_term : ∀ {u : ℂ}, u ≠ 0 → (∀ k : ℤ, u ≠ -((q : ℂ) ^ k)) →
      (∀ k : ℤ, u / z ≠ -((q : ℂ) ^ k)) → ∀ n : ℤ,
      c₀ * (u * (q : ℂ) ^ n /
          ((1 + u * (q : ℂ) ^ n) * qThetaFn (q : ℂ) (u * (q : ℂ) ^ n / ((q : ℂ) * z)))) =
        ∑' m : ℤ, c m * (u / (u + (q : ℂ) ^ (-n)) - u / (u + z * (q : ℂ) ^ (1 - m - n))) := by
    intro u hu0 hu hu_z n
    have hn_pole : ∀ k : ℤ, u * (q : ℂ) ^ n / ((q : ℂ) * z) ≠ -((q : ℂ) ^ k) := fun k hk ↦
      hu_z (k + 1 - n) <| by
        have hqn : (q : ℂ) ^ n ≠ 0 := zpow_ne_zero n hq_ne
        calc u / z = (u * (q : ℂ) ^ n / ((q : ℂ) * z)) * (q : ℂ) ^ (1 - n) := by
              rw [zpow_sub₀ hq_ne, zpow_one]; field_simp [hq_ne, hz0, hqn]
          _ = -((q : ℂ) ^ (k + 1 - n)) := by
              rw [hk, neg_mul, ← zpow_add₀ hq_ne]; congr 2; omega
    have hinv_θ := inv_qThetaFn_eq_tsum hq0 hq1
      (div_ne_zero (mul_ne_zero hu0 (zpow_ne_zero n hq_ne)) (mul_ne_zero hq_ne hz0)) hn_pole
    rw [show u * (q : ℂ) ^ n /
          ((1 + u * (q : ℂ) ^ n) * qThetaFn (q : ℂ) (u * (q : ℂ) ^ n / ((q : ℂ) * z))) =
        (u * (q : ℂ) ^ n / (1 + u * (q : ℂ) ^ n)) *
          (1 / qThetaFn (q : ℂ) (u * (q : ℂ) ^ n / ((q : ℂ) * z))) by
        rw [div_mul_div_comm, mul_one],
      hinv_θ, one_div,
      show c₀ * ((u * (q : ℂ) ^ n / (1 + u * (q : ℂ) ^ n)) * (c₀⁻¹ * ∑' n_1 : ℤ,
          (-1 : ℂ) ^ n_1 * (q : ℂ) ^ (n_1 * (n_1 - 1) / 2) /
            (u * (q : ℂ) ^ n / ((q : ℂ) * z) + (q : ℂ) ^ (-n_1)))) =
        (c₀ * c₀⁻¹) * ((u * (q : ℂ) ^ n / (1 + u * (q : ℂ) ^ n)) * ∑' n_1 : ℤ,
          (-1 : ℂ) ^ n_1 * (q : ℂ) ^ (n_1 * (n_1 - 1) / 2) /
            (u * (q : ℂ) ^ n / ((q : ℂ) * z) + (q : ℂ) ^ (-n_1))) by ring,
      mul_inv_cancel₀ hc₀_ne, one_mul, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hd1 : 1 + u * (q : ℂ) ^ n ≠ 0 := fun h ↦ hu (-n) <| by
      have h1 := eq_neg_of_add_eq_zero_right h
      rw [zpow_neg]; field_simp [zpow_ne_zero n hq_ne]; linear_combination h1
    have hd2 : u * (q : ℂ) ^ n / ((q : ℂ) * z) + (q : ℂ) ^ (-m) ≠ 0 := by
      rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr (hn_pole (-m))
    have hd3 : (q : ℂ) ^ (-m) - 1 / ((q : ℂ) * z) ≠ 0 := by
      rw [show (q : ℂ) ^ (-m) - 1 / ((q : ℂ) * z) = (-1 / ((q : ℂ) * z)) - (-((q : ℂ) ^ (-m))) by
        ring]; exact sub_ne_zero.mpr (h1z_pole (-m))
    have hd4 : u + ((q : ℂ) ^ n)⁻¹ ≠ 0 := by
      rw [← zpow_neg, ← sub_neg_eq_add]; exact sub_ne_zero.mpr (hu (-n))
    have hd5 : u + z * (q : ℂ) ^ (1 - m - n) ≠ 0 := fun h ↦ hu_z (1 - m - n) <| by
      rw [eq_neg_of_add_eq_zero_left h]; field_simp [hz0]
    have hqpow_id : (q : ℂ) ^ (1 - m - n) = (q : ℂ) * (q : ℂ) ^ (-m) * ((q : ℂ) ^ n)⁻¹ := by
      rw [zpow_sub₀ hq_ne, zpow_sub₀ hq_ne, zpow_one, zpow_neg]; ring
    have hd2' : u * (q : ℂ) ^ n + (q : ℂ) * z * (q : ℂ) ^ (-m) ≠ 0 := by
      intro h; apply hd2
      calc u * (q : ℂ) ^ n / ((q : ℂ) * z) + (q : ℂ) ^ (-m)
          = (u * (q : ℂ) ^ n + (q : ℂ) * z * (q : ℂ) ^ (-m)) / ((q : ℂ) * z) := by
              field_simp [hq_ne, hz0]
        _ = 0 := by rw [h, zero_div]
    have hd3' : -1 + (q : ℂ) * z * (q : ℂ) ^ (-m) ≠ 0 := by
      intro h; apply hd3
      calc (q : ℂ) ^ (-m) - 1 / ((q : ℂ) * z)
          = (-1 + (q : ℂ) * z * (q : ℂ) ^ (-m)) / ((q : ℂ) * z) := by
              field_simp [hq_ne, hz0]; ring
        _ = 0 := by rw [h, zero_div]
    have hd5' : u + z * ((q : ℂ) * (q : ℂ) ^ (-m) * ((q : ℂ) ^ n)⁻¹) ≠ 0 := by rwa [← hqpow_id]
    have h_l : (u * (q : ℂ) ^ n / (1 + u * (q : ℂ) ^ n)) /
          (u * (q : ℂ) ^ n / ((q : ℂ) * z) + (q : ℂ) ^ (-m)) =
        u * (q : ℂ) ^ n * ((q : ℂ) * z) /
          ((1 + u * (q : ℂ) ^ n) * (u * (q : ℂ) ^ n + (q : ℂ) * z * (q : ℂ) ^ (-m))) := by
      rw [div_div, div_eq_div_iff (mul_ne_zero hd1 hd2) (mul_ne_zero hd1 hd2')]
      field_simp [hq_ne, hz0]
    have h_r : (u / (u + ((q : ℂ) ^ n)⁻¹) -
          u / (u + z * ((q : ℂ) * (q : ℂ) ^ (-m) * ((q : ℂ) ^ n)⁻¹))) /
          ((q : ℂ) ^ (-m) - 1 / ((q : ℂ) * z)) =
        u * (q : ℂ) ^ n * ((q : ℂ) * z) /
          ((1 + u * (q : ℂ) ^ n) * (u * (q : ℂ) ^ n + (q : ℂ) * z * (q : ℂ) ^ (-m))) := by
      rw [div_sub_div _ _ hd4 hd5', div_div,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hd4 hd5') hd3) (mul_ne_zero hd1 hd2')]
      field_simp [hq_ne, hz0, zpow_ne_zero n hq_ne]; ring
    dsimp [c]; rw [hqpow_id, zpow_neg (q : ℂ) n]
    calc (u * (q : ℂ) ^ n / (1 + u * (q : ℂ) ^ n)) *
          ((-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) /
            (u * (q : ℂ) ^ n / ((q : ℂ) * z) + (q : ℂ) ^ (-m)))
        = ((-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2)) *
            ((u * (q : ℂ) ^ n / (1 + u * (q : ℂ) ^ n)) /
              (u * (q : ℂ) ^ n / ((q : ℂ) * z) + (q : ℂ) ^ (-m))) := by ring
      _ = ((-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2)) *
            ((u / (u + ((q : ℂ) ^ n)⁻¹) -
              u / (u + z * ((q : ℂ) * (q : ℂ) ^ (-m) * ((q : ℂ) ^ n)⁻¹))) /
              ((q : ℂ) ^ (-m) - 1 / ((q : ℂ) * z))) := by rw [h_l, ← h_r]
      _ = _ := by ring
  have hs_n : ∀ {u : ℂ}, u ≠ 0 → (∀ k : ℤ, u ≠ -((q : ℂ) ^ k)) →
      (∀ k : ℤ, u / z ≠ -((q : ℂ) ^ k)) →
      Summable fun n : ℤ ↦ ∑' m : ℤ,
        c m * (u / (u + (q : ℂ) ^ (-n)) - u / (u + z * (q : ℂ) ^ (1 - m - n))) :=
    fun hu0 _ hu_z ↦ (summable_vHyperDiscrete_term_d hq0 hq1 hz0 hu0 hu_z |>.mul_left c₀).congr
      (hexp_u_term hu0 ‹_› hu_z)
  have hexp_u : ∀ {u : ℂ}, u ≠ 0 → (∀ k : ℤ, u ≠ -((q : ℂ) ^ k)) →
      (∀ k : ℤ, u / z ≠ -((q : ℂ) ^ k)) →
      (q : ℂ) ^ 2 * vHyperDiscrete q u 1 z =
        c₀⁻¹ * ∑' n : ℤ, ∑' m : ℤ,
          c m * (u / (u + (q : ℂ) ^ (-n)) - u / (u + z * (q : ℂ) ^ (1 - m - n))) := by
    intro u hu0 hu hu_z
    rw [vHyperDiscrete_def, ← mul_assoc,
      show (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) - 5)) / 2 = (-2 : ℤ) by norm_num,
      show (q : ℂ) ^ 2 * (q : ℂ) ^ (-2 : ℤ) = 1 by
        rw [← zpow_natCast, ← zpow_add₀ hq_ne]; simp, one_mul,
      show ∑' n : ℤ, u ^ 1 * (q : ℂ) ^ (n * ((1 : ℕ) : ℤ)) /
          ((1 + u * (q : ℂ) ^ n) * qThetaFn (q : ℂ) (u * (q : ℂ) ^ n / ((q : ℂ) * z))) =
        c₀⁻¹ * ∑' n : ℤ, c₀ * (u * (q : ℂ) ^ n /
          ((1 + u * (q : ℂ) ^ n) * qThetaFn (q : ℂ) (u * (q : ℂ) ^ n / ((q : ℂ) * z)))) by
        rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
        rw [pow_one, show n * ((1 : ℕ) : ℤ) = n by simp, ← mul_assoc,
          inv_mul_cancel₀ hc₀_ne, one_mul]]
    congr 1; exact tsum_congr (hexp_u_term hu0 hu hu_z)
  rw [mul_sub, hexp_u hw0 hw_pole hwz_pole, hexp_u hlam0 hlam_pole hlamz_pole, ← mul_sub,
    ← Summable.tsum_sub (hs_n hw0 hw_pole hwz_pole) (hs_n hlam0 hlam_pole hlamz_pole)]
  let F₁ : ℤ × ℤ → ℂ := fun nm ↦ c nm.2 * Δ₁ nm.1
  let F₂ : ℤ × ℤ → ℂ := fun nm ↦ c nm.2 * Δ₂ (nm.2 + nm.1)
  have hF₁_sum : Summable F₁ :=
    (((hc_sum.mul_of_nonneg hΔ₁_sum (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).comp_injective Prod.swap_injective).congr
      fun ⟨_, _⟩ ↦ (norm_mul _ _).symm).of_norm
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.2, p.1 + p.2), fun p ↦ (p.2 - p.1, p.1), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  have hg₂_sum : Summable fun p : ℤ × ℤ ↦ c p.1 * Δ₂ p.2 :=
    ((hc_sum.mul_of_nonneg hΔ₂_sum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun ⟨_, _⟩ ↦ (norm_mul _ _).symm).of_norm
  have hF₂_sum : Summable F₂ :=
    (e.summable_iff.mpr hg₂_sum).congr fun ⟨_, _⟩ ↦ by simp [F₂, e, add_comm]
  have hs_inner : ∀ {u : ℂ}, u ≠ 0 → (∀ k : ℤ, u ≠ -((q : ℂ) ^ k)) →
      (∀ k : ℤ, u / z ≠ -((q : ℂ) ^ k)) → ∀ n : ℤ,
      Summable fun m : ℤ ↦
        c m * (u / (u + (q : ℂ) ^ (-n)) - u / (u + z * (q : ℂ) ^ (1 - m - n))) := by
    intro u hu0 _ hu_z n
    obtain ⟨Bu, _, hBu⟩ := bdd_inv_add_zpow_d hq0 hq1 (div_ne_zero hu0 (mul_ne_zero hq_ne hz0))
    refine ((hc_sum.mul_left (‖u / (u + (q : ℂ) ^ (-n))‖ + Bu)).of_norm_bounded fun m ↦ ?_)
    have hrew : u / (u + z * (q : ℂ) ^ (1 - m - n)) =
        (u / ((q : ℂ) * z)) * (q : ℂ) ^ (m + n) /
          (1 + (u / ((q : ℂ) * z)) * (q : ℂ) ^ (m + n)) := by
      have hd1 : u + z * (q : ℂ) ^ (1 - m - n) ≠ 0 := fun h ↦ hu_z (1 - m - n) <| by
        rw [eq_neg_of_add_eq_zero_left h]; field_simp [hz0]
      have hd2 : 1 + u / ((q : ℂ) * z) * (q : ℂ) ^ (m + n) ≠ 0 :=
        fun h ↦ hqz_pole hu_z (-(m + n)) <| by
          have h1 := eq_neg_of_add_eq_zero_right h
          rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hq_ne hz0)] at h1
          rw [zpow_neg]; field_simp [zpow_ne_zero (m + n) hq_ne]; linear_combination h1
      have hqpow : (q : ℂ) ^ (1 - m - n) = (q : ℂ) * ((q : ℂ) ^ (m + n))⁻¹ := by
        rw [zpow_sub₀ hq_ne, zpow_sub₀ hq_ne, zpow_one, zpow_add₀ hq_ne]; ring
      rw [hqpow]; field_simp [hq_ne, hz0, zpow_ne_zero (m + n) hq_ne, hd1, hd2]; ring
    rw [norm_mul, mul_comm ‖c m‖]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    gcongr; rw [hrew]; exact hBu (m + n)
  have hsplit_inner : ∀ n : ℤ,
      ((∑' m : ℤ, c m * (w / (w + (q : ℂ) ^ (-n)) - w / (w + z * (q : ℂ) ^ (1 - m - n)))) -
        ∑' m : ℤ, c m * (lam / (lam + (q : ℂ) ^ (-n)) - lam / (lam + z * (q : ℂ) ^ (1 - m - n)))) =
        (∑' m : ℤ, F₁ (n, m)) - ∑' m : ℤ, F₂ (n, m) := fun n ↦ by
    rw [← Summable.tsum_sub (hs_inner hw0 hw_pole hwz_pole n)
        (hs_inner hlam0 hlam_pole hlamz_pole n),
      ← Summable.tsum_sub (hF₁_sum.prod_factor n) (hF₂_sum.prod_factor n)]
    refine tsum_congr fun m ↦ ?_
    have hd_w : w + z * (q : ℂ) ^ (1 - m - n) ≠ 0 := fun h ↦ hwz_pole (1 - m - n) <| by
      rw [eq_neg_of_add_eq_zero_left h]; field_simp [hz0]
    have hd_l : lam + z * (q : ℂ) ^ (1 - m - n) ≠ 0 := fun h ↦ hlamz_pole (1 - m - n) <| by
      rw [eq_neg_of_add_eq_zero_left h]; field_simp [hz0]
    have hd_w2 : w / ((q : ℂ) * z) + (q : ℂ) ^ (-(m + n)) ≠ 0 := by
      rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr (hw_qz_pole (-(m + n)))
    have hd_l2 : lam / ((q : ℂ) * z) + (q : ℂ) ^ (-(m + n)) ≠ 0 := by
      rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr (hlam_qz_pole (-(m + n)))
    have hqpow : (q : ℂ) ^ (1 - m - n) = (q : ℂ) * (q : ℂ) ^ (-(m + n)) := by
      rw [zpow_sub₀ hq_ne, zpow_sub₀ hq_ne, zpow_one, zpow_neg, zpow_add₀ hq_ne]; ring
    dsimp [F₁, F₂, Δ₁, Δ₂]; rw [hqpow]; field_simp [hq_ne, hz0, hd_w, hd_l, hd_w2, hd_l2]; ring
  have hs_diff : Summable fun n : ℤ ↦ (∑' m : ℤ, F₁ (n, m)) - ∑' m : ℤ, F₂ (n, m) :=
    ((hs_n hw0 hw_pole hwz_pole).sub (hs_n hlam0 hlam_pole hlamz_pole)).congr hsplit_inner
  have hs_F₁_outer : Summable fun n : ℤ ↦ ∑' m : ℤ, F₁ (n, m) := by
    simp_rw [F₁, tsum_mul_right]; exact hΔ₁_sum.of_norm.mul_left _
  have hs_F₂_outer : Summable fun n : ℤ ↦ ∑' m : ℤ, F₂ (n, m) :=
    (hs_F₁_outer.sub hs_diff).congr fun n ↦ by ring
  simp_rw [hsplit_inner]
  rw [Summable.tsum_sub hs_F₁_outer hs_F₂_outer]
  have hF₁_eq : (∑' n : ℤ, ∑' m : ℤ, F₁ (n, m)) = (∑' m : ℤ, c m) * (∑' n : ℤ, Δ₁ n) := by
    simp_rw [F₁, tsum_mul_right]; exact tsum_mul_left
  have hF₂_eq : (∑' n : ℤ, ∑' m : ℤ, F₂ (n, m)) = (∑' m : ℤ, c m) * (∑' k : ℤ, Δ₂ k) := by
    rw [← hF₂_sum.tsum_prod' (fun n ↦ hF₂_sum.prod_factor n),
      show (∑' nm : ℤ × ℤ, F₂ nm) = ∑' p : ℤ × ℤ, c p.1 * Δ₂ p.2 from
        (tsum_congr fun ⟨a, b⟩ ↦ by simp [F₂, e, add_comm]).trans
          (e.tsum_eq (fun p : ℤ × ℤ ↦ c p.1 * Δ₂ p.2)),
      hg₂_sum.tsum_prod' (fun m ↦ hg₂_sum.prod_factor m)]
    simp_rw [tsum_mul_left]; exact tsum_mul_right
  have hc_tsum : ∑' m : ℤ, c m = c₀ / qThetaFn (q : ℂ) (-1 / ((q : ℂ) * z)) := by
    have hinv := inv_qThetaFn_eq_tsum hq0 hq1 h1z_ne h1z_pole
    rw [show ∑' m : ℤ, c m = ∑' m : ℤ, (-1 : ℂ) ^ m * (q : ℂ) ^ (m * (m - 1) / 2) /
        (-1 / ((q : ℂ) * z) + (q : ℂ) ^ (-m)) from tsum_congr fun m ↦ by dsimp [c]; ring]
    have hmul := congrArg (c₀ * ·) hinv
    rw [mul_one_div, ← mul_assoc, mul_div_cancel₀ _ hc₀_ne, one_mul] at hmul; exact hmul.symm
  have hΔ₁_eq : ∑' n : ℤ, Δ₁ n =
      w * deriv (qThetaFn (q : ℂ)) w / qThetaFn (q : ℂ) w -
        lam * deriv (qThetaFn (q : ℂ)) lam / qThetaFn (q : ℂ) lam := by
    rw [logDeriv_qThetaFn_sub hq0 hq1 hw0 hlam0 hw_pole hlam_pole]
    simpa [Δ₁] using (Equiv.neg ℤ).tsum_eq
      (fun n : ℤ ↦ w / (w + (q : ℂ) ^ n) - lam / (lam + (q : ℂ) ^ n))
  have hΔ₂_eq : ∑' k : ℤ, Δ₂ k =
      (w / ((q : ℂ) * z)) * deriv (qThetaFn (q : ℂ)) (w / ((q : ℂ) * z)) /
          qThetaFn (q : ℂ) (w / ((q : ℂ) * z)) -
        (lam / ((q : ℂ) * z)) * deriv (qThetaFn (q : ℂ)) (lam / ((q : ℂ) * z)) /
          qThetaFn (q : ℂ) (lam / ((q : ℂ) * z)) := by
    rw [logDeriv_qThetaFn_sub hq0 hq1 hw_qz0 hlam_qz0 hw_qz_pole hlam_qz_pole]
    simpa [Δ₂] using (Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦
      (w / ((q : ℂ) * z)) / (w / ((q : ℂ) * z) + (q : ℂ) ^ k) -
        (lam / ((q : ℂ) * z)) / (lam / ((q : ℂ) * z) + (q : ℂ) ^ k))
  have hqθ_div : qThetaFn (q : ℂ) (-1 / ((q : ℂ) * z)) = qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z) := by
    rw [show -1 / ((q : ℂ) * z) = (q : ℂ) / (-(q : ℂ) ^ 2 * z) by field_simp [hq_ne, hz0]]
    exact qThetaFn_q_div hqnorm hq_ne (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hq_ne)) hz0)
  have hmul_w := mul_logDeriv_qThetaFn_q_mul hq0 hq1 hw_qz0 hw_qz_pole
  have hmul_l := mul_logDeriv_qThetaFn_q_mul hq0 hq1 hlam_qz0 hlam_qz_pole
  rw [show (q : ℂ) * (w / ((q : ℂ) * z)) = w / z by field_simp [hq_ne, hz0]] at hmul_w
  rw [show (q : ℂ) * (lam / ((q : ℂ) * z)) = lam / z by field_simp [hq_ne, hz0]] at hmul_l
  rw [hF₁_eq, hF₂_eq, ← mul_sub, hc_tsum, hΔ₁_eq, hΔ₂_eq, hqθ_div,
    ← mul_assoc, mul_div_assoc', inv_mul_cancel₀ hc₀_ne, one_div, pUniversalD_def, pUniversalD_def,
    show w * deriv (qThetaFn (q : ℂ)) (w / z) / (z * qThetaFn (q : ℂ) (w / z)) =
      (w / z) * deriv (qThetaFn (q : ℂ)) (w / z) / qThetaFn (q : ℂ) (w / z) by ring,
    show lam * deriv (qThetaFn (q : ℂ)) (lam / z) / (z * qThetaFn (q : ℂ) (lam / z)) =
      (lam / z) * deriv (qThetaFn (q : ℂ)) (lam / z) / qThetaFn (q : ℂ) (lam / z) by ring,
    hmul_w, hmul_l]
  ring

private lemma integrableOn_vHyper_one_E_and_Theta {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    IntegrableOn
        (fun t : ℝ ↦ ((t : ℂ) / (1 + (t : ℂ))) * qExpKernel q ((t : ℂ) / ((q : ℂ) * z)) / (t : ℂ))
        (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn
        (fun t : ℝ ↦
          ((t : ℂ) / (1 + (t : ℂ))) / (qThetaFn (q : ℂ) ((t : ℂ) / ((q : ℂ) * z)) * (t : ℂ)))
        (Set.Ioi (0 : ℝ)) := by
  have hqz_eq : (q : ℂ) * z ∈ Complex.slitPlane := by
    simpa [zpow_one] using slitPlane_mul_qpow_mem hq0 1 hz
  have hL : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hnc_ne : (qNormConst q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    rw [qNormConst_def]
    exact div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (by nlinarith [Real.pi_pos])).ne')
  obtain ⟨hE_int, _⟩ := integrableOn_Ioi_zpow_kappaE_scaled hq0 hq1
    (mul_pos hq0 (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz))) 1
  have hκE_int :
      IntegrableOn (fun t : ℝ ↦ ‖kappaE q ((t : ℂ) / ((q : ℂ) * z))‖) (Set.Ioi (0 : ℝ)) := by
    refine MeasureTheory.IntegrableOn.congr_fun
      (hE_int.const_mul (Real.exp (-((q : ℂ) * z).arg ^ 2 / (2 * Real.log q))))
      (fun t ht ↦ ?_) measurableSet_Ioi
    simp [norm_kappaE_div_ofReal_pos hq0 hq1 ht hqz_eq, abs_of_pos hq0, mul_comm (q : ℝ)]
  have hE_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ ((t : ℂ) / (1 + (t : ℂ))) * qExpKernel q ((t : ℂ) / ((q : ℂ) * z)) / (t : ℂ))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
    have h1t : 1 + (t : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [Set.mem_Ioi.mp ht]
    have hd_kE := (differentiableOn_kappaE_slitPlane hq0 hq1).differentiableAt
      (Complex.isOpen_slitPlane.mem_nhds (slitPlane_ofReal_div_mem (Set.mem_Ioi.mp ht) hqz_eq))
    have hE_eq : ∀ u : ℝ, qExpKernel q ((u : ℂ) / ((q : ℂ) * z)) =
        (qNormConst q : ℂ)⁻¹ * kappaE q ((u : ℂ) / ((q : ℂ) * z)) := fun u ↦ by
      rw [kappaE_def, inv_mul_cancel_left₀ hnc_ne]
    simp_rw [hE_eq]
    exact (((Complex.continuous_ofReal.continuousWithinAt.div
        (continuousWithinAt_const.add Complex.continuous_ofReal.continuousWithinAt) h1t).mul
      (continuousWithinAt_const.mul (hd_kE.continuousAt.comp_continuousWithinAt
        (f := fun x : ℝ ↦ (x : ℂ) / ((q : ℂ) * z))
        (Complex.continuous_ofReal.continuousWithinAt.div_const ((q : ℂ) * z))))).div
      Complex.continuous_ofReal.continuousWithinAt ht0)
  have hE_res : IntegrableOn
      (fun t : ℝ ↦ ((t : ℂ) / (1 + (t : ℂ))) * qExpKernel q ((t : ℂ) / ((q : ℂ) * z)) / (t : ℂ))
      (Set.Ioi (0 : ℝ)) := by
    refine (hκE_int.const_mul ‖(qNormConst q : ℂ)⁻¹‖).mono' hE_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have h1 : 1 ≤ ‖1 + (t : ℂ)‖ := by
      have := Complex.abs_re_le_norm (1 + (t : ℂ))
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at this
      exact (le_abs_self (1 + t)).trans this |>.trans' (by linarith)
    rw [show ((t : ℂ) / (1 + (t : ℂ))) * qExpKernel q ((t : ℂ) / ((q : ℂ) * z)) / (t : ℂ) =
        (qNormConst q : ℂ)⁻¹ * kappaE q ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ)) by
      rw [kappaE_def]
      field_simp [Complex.ofReal_ne_zero.mpr ht_pos.ne', hnc_ne], norm_div, norm_mul]
    exact div_le_self (by positivity) h1
  refine ⟨hE_res, ?_⟩
  obtain ⟨C_P, _, hCP⟩ := inv_qPeriodicP_div_bound_ofReal_pos hq0 hq1 hqz_eq
  have hθ_eq : ∀ t : ℝ, 0 < t →
      ((t : ℂ) / (1 + (t : ℂ))) / (qThetaFn (q : ℂ) ((t : ℂ) / ((q : ℂ) * z)) * (t : ℂ)) =
      (-(Real.log q : ℂ) * (qNormConst q : ℂ)) * (qPeriodicP q ((t : ℂ) / ((q : ℂ) * z)))⁻¹ *
        (((t : ℂ) / (1 + (t : ℂ))) *
          qExpKernel q ((t : ℂ) / ((q : ℂ) * z)) / (t : ℂ)) := fun t ht ↦ by
    have htqz : (t : ℂ) / ((q : ℂ) * z) ∈ Complex.slitPlane :=
      slitPlane_ofReal_div_mem ht hqz_eq
    have hθ_ne := qThetaFn_ne_zero (q_norm_lt_one_d hq0 hq1)
      (Complex.slitPlane_ne_zero htqz) (slitPlane_ne_neg_qpow hq0 htqz)
    have hP_ne := qPeriodicP_ne_zero_of_slitPlane hq0 hq1 htqz
    have hlogq := log_q_ne_zero_d hq0 hq1
    have hkt := kappaE_eq_kappaTheta_mul_qPeriodicP hq0 hq1
      (Complex.slitPlane_ne_zero htqz) hθ_ne
    rw [kappaE_def, kappaTheta_def] at hkt
    have hkt' : qExpKernel q ((t : ℂ) / ((q : ℂ) * z)) =
        (-1 / (Real.log q : ℂ) / (qNormConst q : ℂ)) * qPeriodicP q ((t : ℂ) / ((q : ℂ) * z)) /
          qThetaFn (q : ℂ) ((t : ℂ) / ((q : ℂ) * z)) := by
      field_simp [hnc_ne, hlogq, hθ_ne] at hkt ⊢; exact hkt
    rw [hkt']; field_simp [Complex.ofReal_ne_zero.mpr ht.ne', hnc_ne, hlogq, hθ_ne, hP_ne]
  have hθ_meas : AEStronglyMeasurable
      (fun t : ℝ ↦
        ((t : ℂ) / (1 + (t : ℂ))) / (qThetaFn (q : ℂ) ((t : ℂ) / ((q : ℂ) * z)) * (t : ℂ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have h1t : 1 + (t : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have htqz : (t : ℂ) / ((q : ℂ) * z) ∈ Complex.slitPlane :=
      slitPlane_ofReal_div_mem ht_pos hqz_eq
    have hθ_ne := qThetaFn_ne_zero (q_norm_lt_one_d hq0 hq1)
      (Complex.slitPlane_ne_zero htqz) (slitPlane_ne_neg_qpow hq0 htqz)
    have hd_θ := (qThetaFn_differentiableAt_d hq0 hq1
      (Complex.slitPlane_ne_zero htqz)).continuousAt
    exact (Complex.continuous_ofReal.continuousWithinAt.div
        (continuousWithinAt_const.add Complex.continuous_ofReal.continuousWithinAt) h1t).div
      ((hd_θ.comp_continuousWithinAt (f := fun x : ℝ ↦ (x : ℂ) / ((q : ℂ) * z))
        (Complex.continuous_ofReal.continuousWithinAt.div_const ((q : ℂ) * z))).mul
        Complex.continuous_ofReal.continuousWithinAt) (mul_ne_zero hθ_ne ht0)
  refine (hE_res.norm.const_mul (‖-(Real.log q : ℂ) * (qNormConst q : ℂ)‖ * C_P)).mono' hθ_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [hθ_eq t (Set.mem_Ioi.mp ht), norm_mul, norm_mul]
  calc ‖-(Real.log q : ℂ) * (qNormConst q : ℂ)‖ * ‖(qPeriodicP q ((t : ℂ) / ((q : ℂ) * z)))⁻¹‖ *
        ‖((t : ℂ) / (1 + (t : ℂ))) * qExpKernel q ((t : ℂ) / ((q : ℂ) * z)) / (t : ℂ)‖
      ≤ ‖-(Real.log q : ℂ) * (qNormConst q : ℂ)‖ * C_P *
          ‖((t : ℂ) / (1 + (t : ℂ))) * qExpKernel q ((t : ℂ) / ((q : ℂ) * z)) / (t : ℂ)‖ := by
        gcongr; exact hCP t (Set.mem_Ioi.mp ht)
    _ = _ := by ring

private lemma integral_Ioc_logDeriv_qPeriodicP_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (-1 / (Real.log q : ℂ)) *
        ∫ t in Set.Ioc q 1,
          (((t : ℂ) / z) * deriv (qPeriodicP q) ((t : ℂ) / z) / qPeriodicP q ((t : ℂ) / z)) /
            (t : ℂ) = 0 := by
  let w : ℂ := Complex.log z / (Real.log q : ℂ)
  rw [integral_Ioc_q_one_change_var hq0 hq1]
  have hcon_u : ∫ u in Set.Ioc (0 : ℝ) 1,
      ((q ^ u : ℝ) : ℂ) / z * deriv (qPeriodicP q) (((q ^ u : ℝ) : ℂ) / z) /
        qPeriodicP q (((q ^ u : ℝ) : ℂ) / z) =
      (-2 * Real.pi / (Real.log q : ℂ)) *
        ∫ u in Set.Ioc (0 : ℝ) 1, ∑' n : ℕ,
          Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w)) /
            Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    rw [deriv_qPeriodicP_div hq0 hq1 (ofReal_div_slitPlane_mem (Real.rpow_pos_of_pos hq0 u) hz),
      (qpow_sub_clog_div_eq hq0 hq1 hz u).2]
  have hlint : (∑' n : ℕ, ∫⁻ u in Set.Ioc (0 : ℝ) 1,
      ‖Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w)) /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ))‖ₑ) ≠ ⊤ := by
    simpa only [one_mul] using lintegral_mul_sin_div_sinh_ne_top hq0 hq1 zero_le_one
      (fun _ ↦ (1 : ℂ)) (fun _ _ ↦ by norm_num) (w_im_lt_alpha hq0 hq1 hz)
  rw [hcon_u, MeasureTheory.integral_tsum (fun n ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
    hlint]
  have hzero : ∀ n : ℕ, ∫ u in Set.Ioc (0 : ℝ) 1,
      Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w)) /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)) = 0 := fun n ↦ by
    rw [integral_div, integral_Ioc_zero_one_sin_sub_eq_zero n w, zero_div]
  simp_rw [hzero, tsum_zero, mul_zero]

/-- Hyperterminant difference `\eqref{v1diff}` (§8) for $n = 1$:
for $0 < q < 1$, $z \in \mathbb{C} \setminus (-\infty, 0]$ with $z \notin q^{\mathbb{Z}}$, and
$\lambda \notin \{0, -q^k, -z q^k : k \in \mathbb{Z}\}$,
$$q^2 \bigl(v_{1,\theta}(z) - v_{1,\lambda}(z)\bigr) =
-\frac{P_q^{(d)}(z; \lambda)}{\theta_q(-q^2 z)}.$$ -/
theorem vHyperTheta_sub_vHyperDiscrete_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z lam : ℂ} (hz : z ∈ Complex.slitPlane) (hz_q : ∀ k : ℤ, z ≠ (q : ℂ) ^ k)
    (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k))
    (hlamz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k)) :
    (q : ℂ) ^ 2 * (vHyperTheta q 1 z - vHyperDiscrete q lam 1 z) =
      -(pUniversalD q z lam) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z) := by
  have hq_ne := q_ne_zero_d hq0
  have hlogq := log_q_ne_zero_d hq0 hq1
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have h1_slit : (1 : ℂ) ∈ Complex.slitPlane := Or.inl zero_lt_one
  have h1_pole : ∀ k : ℤ, (1 : ℂ) ≠ -((q : ℂ) ^ k) := slitPlane_ne_neg_qpow hq0 h1_slit
  have h1z_pole : ∀ k : ℤ, (1 : ℂ) / z ≠ -((q : ℂ) ^ k) := fun k ↦
    slitPlane_ne_neg_qpow hq0 (slitPlane_ofReal_div_mem zero_lt_one hz) k
  have hvθ_eq : (q : ℂ) ^ 2 * vHyperTheta q 1 z =
      (-1 / (Real.log q : ℂ)) *
        ∫ t in Set.Ioc q 1, ((q : ℂ) ^ 2 * vHyperDiscrete q (t : ℂ) 1 z) / (t : ℂ) := by
    have hqz_slit : (q : ℂ) * z ∈ Complex.slitPlane := by
      simpa [zpow_one] using slitPlane_mul_qpow_mem hq0 1 hz
    have hL := qLaplaceTheta_eq_integral_qLaplaceDiscrete hq0 hq1
      (B := fun w ↦ w / (1 + w)) (z := (q : ℂ) * z) hqz_slit
      (integrableOn_vHyper_one_E_and_Theta hq0 hq1 hz).2
    have hvθ_L : (q : ℂ) ^ 2 * vHyperTheta q 1 z =
        qLaplaceTheta q (fun w ↦ w / (1 + w)) ((q : ℂ) * z) := by
      rw [vHyperTheta_def, qLaplaceTheta_def, ← mul_assoc,
        show (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) - 5)) / 2 = (-2 : ℤ) by norm_num,
        show (q : ℂ) ^ 2 * (q : ℂ) ^ (-2 : ℤ) = 1 by
          rw [← zpow_natCast, ← zpow_add₀ hq_ne]; simp, one_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
      rw [kappaTheta_def, show (((1 : ℕ) : ℤ) - 1) = 0 by norm_num, zpow_zero, one_mul]
      field_simp [ht0, hlogq]
    rw [hvθ_L, hL]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [vHyperDiscrete_def, qLaplaceDiscrete_def, ← mul_assoc,
      show (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) - 5)) / 2 = (-2 : ℤ) by norm_num,
      show (q : ℂ) ^ 2 * (q : ℂ) ^ (-2 : ℤ) = 1 by
        rw [← zpow_natCast, ← zpow_add₀ hq_ne]; simp, one_mul]
    rw [show (∑' n : ℤ, (t : ℂ) ^ 1 * (q : ℂ) ^ (n * ((1 : ℕ) : ℤ)) /
          ((1 + (t : ℂ) * (q : ℂ) ^ n) *
            qThetaFn (q : ℂ) ((t : ℂ) * (q : ℂ) ^ n / ((q : ℂ) * z)))) =
        ∑' n : ℤ, ((q : ℂ) ^ n * (t : ℂ) / (1 + (q : ℂ) ^ n * (t : ℂ))) /
          qThetaFn (q : ℂ) ((q : ℂ) ^ n * (t : ℂ) / ((q : ℂ) * z)) from
        tsum_congr fun n ↦ by
          rw [pow_one, show n * ((1 : ℕ) : ℤ) = n by simp, mul_comm (t : ℂ) ((q : ℂ) ^ n),
            div_div, mul_comm (1 + (q : ℂ) ^ n * (t : ℂ))]]
  have h_inv_int : (-1 / (Real.log q : ℂ)) * ∫ t in Set.Ioc q 1, (1 : ℂ) / (t : ℂ) = 1 := by
    rw [integral_Ioc_q_one_change_var hq0 hq1 (fun _ ↦ 1)]; simp
  have h1_int : (-1 / (Real.log q : ℂ)) *
      ∫ t in Set.Ioc q 1, ((q : ℂ) ^ 2 * vHyperDiscrete q lam 1 z) / (t : ℂ) =
      (q : ℂ) ^ 2 * vHyperDiscrete q lam 1 z := by
    rw [show (-1 / (Real.log q : ℂ)) *
          ∫ t in Set.Ioc q 1, ((q : ℂ) ^ 2 * vHyperDiscrete q lam 1 z) / (t : ℂ) =
        ((q : ℂ) ^ 2 * vHyperDiscrete q lam 1 z) *
          ((-1 / (Real.log q : ℂ)) * ∫ t in Set.Ioc q 1, (1 : ℂ) / (t : ℂ)) by
        have hcon1 : ∫ t in Set.Ioc q 1, ((q : ℂ) ^ 2 * vHyperDiscrete q lam 1 z) / (t : ℂ) =
            ((q : ℂ) ^ 2 * vHyperDiscrete q lam 1 z) * ∫ t in Set.Ioc q 1, (1 : ℂ) / (t : ℂ) := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
        rw [hcon1]; ring,
      h_inv_int, mul_one]
  have hpD_int_zero : (-1 / (Real.log q : ℂ)) *
      ∫ t in Set.Ioc q 1, pUniversalD q z (t : ℂ) / (t : ℂ) = 0 := by
    have hP_diffOn := qPeriodicP_differentiableOn_slitPlane hq0 hq1
    have hcont1 := hP_diffOn.continuousOn
    have hcont2 := (hP_diffOn.deriv Complex.isOpen_slitPlane).continuousOn
    have hI1 := integral_Ioc_logDeriv_qPeriodicP_eq_zero hq0 hq1 h1_slit
    have hIz := integral_Ioc_logDeriv_qPeriodicP_eq_zero hq0 hq1 hz
    have hint1 : IntegrableOn
        (fun t : ℝ ↦ ((t : ℂ) * deriv (qPeriodicP q) (t : ℂ) / qPeriodicP q (t : ℂ)) / (t : ℂ))
        (Set.Ioc q 1) :=
      ((((Complex.continuous_ofReal.continuousOn.mul (hcont2.comp
        Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
          Or.inl (by simpa using hq0.trans_le ht.1))).div
        (hcont1.comp Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
          Or.inl (by simpa using hq0.trans_le ht.1)) fun t (ht : t ∈ Set.Icc q 1) ↦
        qPeriodicP_ne_zero_of_slitPlane hq0 hq1 (Or.inl (by simpa using hq0.trans_le ht.1))).div
        Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
        Complex.ofReal_ne_zero.mpr (hq0.trans_le ht.1).ne').integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hintz : IntegrableOn
        (fun t : ℝ ↦ (((t : ℂ) / z) * deriv (qPeriodicP q) ((t : ℂ) / z) /
          qPeriodicP q ((t : ℂ) / z)) / (t : ℂ)) (Set.Ioc q 1) :=
      (((((Complex.continuous_ofReal.div_const z).continuousOn.mul (hcont2.comp
        (Complex.continuous_ofReal.div_const z).continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
        ofReal_div_slitPlane_mem (hq0.trans_le ht.1) hz)).div
        (hcont1.comp (Complex.continuous_ofReal.div_const z).continuousOn
          fun t (ht : t ∈ Set.Icc q 1) ↦
            ofReal_div_slitPlane_mem (hq0.trans_le ht.1) hz) fun t (ht : t ∈ Set.Icc q 1) ↦
        qPeriodicP_ne_zero_of_slitPlane hq0 hq1
          (ofReal_div_slitPlane_mem (hq0.trans_le ht.1) hz)).div
        Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
        Complex.ofReal_ne_zero.mpr (hq0.trans_le ht.1).ne').integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hcon : (fun t : ℝ ↦ pUniversalD q z (t : ℂ) / (t : ℂ)) =ᶠ[
        ae (volume.restrict (Set.Ioc q 1))]
        fun t : ℝ ↦ ((t : ℂ) * deriv (qPeriodicP q) (t : ℂ) / qPeriodicP q (t : ℂ)) / (t : ℂ) -
          (((t : ℂ) / z) * deriv (qPeriodicP q) ((t : ℂ) / z) /
            qPeriodicP q ((t : ℂ) / z)) / (t : ℂ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [pUniversalD_ofReal_eq_qPeriodicP hq0 hq1 (hq0.trans ht.1) hz]
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq0.trans ht.1).ne'
      field_simp [ht0, hz0]
    have hI1' : (-1 / (Real.log q : ℂ)) * ∫ t in Set.Ioc q 1,
        ((t : ℂ) * deriv (qPeriodicP q) (t : ℂ) / qPeriodicP q (t : ℂ)) / (t : ℂ) = 0 := by
      simpa only [div_one] using hI1
    rw [integral_congr_ae hcon, integral_sub hint1 hintz, mul_sub, hI1', hIz, sub_zero]
  have hint_const : IntegrableOn
      (fun t : ℝ ↦ ((q : ℂ) ^ 2 * vHyperDiscrete q 1 1 z -
        pUniversalD q z 1 / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) / (t : ℂ)) (Set.Ioc q 1) :=
    ((continuousOn_const.div Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
      Complex.ofReal_ne_zero.mpr (hq0.trans_le ht.1).ne').integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hint_pD : IntegrableOn
      (fun t : ℝ ↦ (pUniversalD q z (t : ℂ) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) / (t : ℂ))
      (Set.Ioc q 1) := by
    have hP_diffOn := qPeriodicP_differentiableOn_slitPlane hq0 hq1
    have hcont1 := hP_diffOn.continuousOn
    have hcont2 := (hP_diffOn.deriv Complex.isOpen_slitPlane).continuousOn
    have hcont_pD : ContinuousOn (fun t : ℝ ↦ pUniversalD q z (t : ℂ)) (Set.Icc q 1) := by
      refine ContinuousOn.congr ?_ fun t (ht : t ∈ Set.Icc q 1) ↦
        pUniversalD_ofReal_eq_qPeriodicP hq0 hq1 (hq0.trans_le ht.1) hz
      exact (((Complex.continuous_ofReal.continuousOn.mul (hcont2.comp
        Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
          Or.inl (by simpa using hq0.trans_le ht.1))).div
        (hcont1.comp Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
          Or.inl (by simpa using hq0.trans_le ht.1)) fun t (ht : t ∈ Set.Icc q 1) ↦
        qPeriodicP_ne_zero_of_slitPlane hq0 hq1 (Or.inl (by simpa using hq0.trans_le ht.1))).sub
        ((Complex.continuous_ofReal.continuousOn.mul (hcont2.comp
          (Complex.continuous_ofReal.div_const z).continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
          ofReal_div_slitPlane_mem (hq0.trans_le ht.1) hz)).div
          (continuousOn_const.mul (hcont1.comp (Complex.continuous_ofReal.div_const z).continuousOn
            fun t (ht : t ∈ Set.Icc q 1) ↦
              ofReal_div_slitPlane_mem (hq0.trans_le ht.1) hz)) fun t (ht : t ∈ Set.Icc q 1) ↦
          mul_ne_zero hz0 (qPeriodicP_ne_zero_of_slitPlane hq0 hq1
            (ofReal_div_slitPlane_mem (hq0.trans_le ht.1) hz))))
    exact ((hcont_pD.div_const _).div Complex.continuous_ofReal.continuousOn
      fun t (ht : t ∈ Set.Icc q 1) ↦
        Complex.ofReal_ne_zero.mpr (hq0.trans_le ht.1).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hcon_vt : (fun t : ℝ ↦ ((q : ℂ) ^ 2 * vHyperDiscrete q (t : ℂ) 1 z) / (t : ℂ)) =ᶠ[
      ae (volume.restrict (Set.Ioc q 1))]
      fun t : ℝ ↦ ((q : ℂ) ^ 2 * vHyperDiscrete q 1 1 z -
          pUniversalD q z 1 / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) / (t : ℂ) +
        (pUniversalD q z (t : ℂ) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) / (t : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := hq0.trans ht.1
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hd := vHyperDiscrete_sub_vHyperDiscrete_one hq0 hq1 hz hz_q ht0
      (slitPlane_ne_neg_qpow hq0 (Or.inl (by simpa using ht_pos)))
      (slitPlane_ne_neg_qpow hq0 (slitPlane_ofReal_div_mem ht_pos hz))
      one_ne_zero h1_pole h1z_pole
    rw [show (q : ℂ) ^ 2 * vHyperDiscrete q (t : ℂ) 1 z =
        (q : ℂ) ^ 2 * vHyperDiscrete q 1 1 z +
          (pUniversalD q z (t : ℂ) - pUniversalD q z 1) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z) by
        linear_combination hd]
    ring
  have hint_vt : IntegrableOn (fun t : ℝ ↦ ((q : ℂ) ^ 2 * vHyperDiscrete q (t : ℂ) 1 z) / (t : ℂ))
      (Set.Ioc q 1) := (hint_const.add hint_pD).congr hcon_vt.symm
  have hint_lam : IntegrableOn
      (fun t : ℝ ↦ ((q : ℂ) ^ 2 * vHyperDiscrete q lam 1 z) / (t : ℂ)) (Set.Ioc q 1) :=
    ((continuousOn_const.div Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
      Complex.ofReal_ne_zero.mpr (hq0.trans_le ht.1).ne').integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  rw [mul_sub, hvθ_eq, ← h1_int, ← mul_sub, ← integral_sub hint_vt hint_lam]
  have hcon_diff : (fun t : ℝ ↦ ((q : ℂ) ^ 2 * vHyperDiscrete q (t : ℂ) 1 z) / (t : ℂ) -
        ((q : ℂ) ^ 2 * vHyperDiscrete q lam 1 z) / (t : ℂ)) =ᶠ[
      ae (volume.restrict (Set.Ioc q 1))]
      fun t : ℝ ↦ (pUniversalD q z (t : ℂ) / (t : ℂ)) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z) -
        (pUniversalD q z lam / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) / (t : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := hq0.trans ht.1
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hd := vHyperDiscrete_sub_vHyperDiscrete_one hq0 hq1 hz hz_q ht0
      (slitPlane_ne_neg_qpow hq0 (Or.inl (by simpa using ht_pos)))
      (slitPlane_ne_neg_qpow hq0 (slitPlane_ofReal_div_mem ht_pos hz))
      hlam0 hlam_pole hlamz_pole
    rw [show ((q : ℂ) ^ 2 * vHyperDiscrete q (t : ℂ) 1 z) / (t : ℂ) -
          ((q : ℂ) ^ 2 * vHyperDiscrete q lam 1 z) / (t : ℂ) =
        ((q : ℂ) ^ 2 * (vHyperDiscrete q (t : ℂ) 1 z - vHyperDiscrete q lam 1 z)) / (t : ℂ) by ring,
      hd]
    ring
  have hint_l : IntegrableOn
      (fun t : ℝ ↦ (pUniversalD q z lam / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) / (t : ℂ))
      (Set.Ioc q 1) :=
    ((continuousOn_const.div Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
      Complex.ofReal_ne_zero.mpr (hq0.trans_le ht.1).ne').integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hint_pD' : IntegrableOn
      (fun t : ℝ ↦ (pUniversalD q z (t : ℂ) / (t : ℂ)) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z))
      (Set.Ioc q 1) := hint_pD.congr_fun (fun t _ ↦ by ring) measurableSet_Ioc
  rw [integral_congr_ae hcon_diff, integral_sub hint_pD' hint_l,
    mul_sub, show (-1 / (Real.log q : ℂ)) * ∫ t in Set.Ioc q 1,
        (pUniversalD q z (t : ℂ) / (t : ℂ)) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z) =
      ((-1 / (Real.log q : ℂ)) * ∫ t in Set.Ioc q 1, pUniversalD q z (t : ℂ) / (t : ℂ)) /
        qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z) by rw [integral_div]; ring,
    hpD_int_zero, zero_div, zero_sub]
  have h_inv_int : (-1 / (Real.log q : ℂ)) * ∫ t in Set.Ioc q 1, (1 : ℂ) / (t : ℂ) = 1 := by
    rw [integral_Ioc_q_one_change_var hq0 hq1 (fun _ ↦ 1)]; simp
  rw [show (-1 / (Real.log q : ℂ)) *
        ∫ t in Set.Ioc q 1, (pUniversalD q z lam / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) / (t : ℂ) =
      (pUniversalD q z lam / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) *
        ((-1 / (Real.log q : ℂ)) * ∫ t in Set.Ioc q 1, (1 : ℂ) / (t : ℂ)) by
      have hcon1 : ∫ t in Set.Ioc q 1,
          (pUniversalD q z lam / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) / (t : ℂ) =
          (pUniversalD q z lam / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) *
            ∫ t in Set.Ioc q 1, (1 : ℂ) / (t : ℂ) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
      rw [hcon1]; ring,
    h_inv_int, mul_one, neg_div]

private lemma qpow_half_mul_neg_eq_one_d {q : ℂ} (hq : q ≠ 0) (n : ℕ) :
    q ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) * q ^ (((n : ℤ) * (5 - (n : ℤ))) / 2) = 1 := by
  have heven : (2 : ℤ) ∣ (n : ℤ) * ((n : ℤ) - 5) := by
    rcases Int.emod_two_eq_zero_or_one (n : ℤ) with h | h
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h) _
    · exact dvd_mul_of_dvd_right (by omega : (2 : ℤ) ∣ (n : ℤ) - 5) _
  obtain ⟨k, hk⟩ := heven
  have hk' : (n : ℤ) * (5 - (n : ℤ)) = 2 * (-k) := by linarith
  rw [hk, hk', Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero,
    ← zpow_add₀ hq, add_neg_cancel, zpow_zero]

/-- General-$n$ hyperterminant difference `\eqref{v1diff}` (§8): for all $n \ge 1$,
$$(-1)^{n-1} q^{\frac{1}{2} n (5 - n)} \bigl(v_{n,\theta}(z) - v_{n,\lambda}(z)\bigr) =
-\frac{P_q^{(d)}(z; \lambda)}{\theta_q(-q^2 z)}.$$ -/
theorem vHyperTheta_sub_vHyperDiscrete_of_one_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z lam : ℂ} (hz : z ∈ Complex.slitPlane) (hz_q : ∀ k : ℤ, z ≠ (q : ℂ) ^ k)
    (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k))
    (hlamz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k)) {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℂ) ^ (n - 1) * (q : ℂ) ^ (((n : ℤ) * (5 - (n : ℤ))) / 2) *
        (vHyperTheta q n z - vHyperDiscrete q lam n z) =
      -(pUniversalD q z lam) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z) := by
  have h1 := vHyperTheta_eq_vHyperTheta_one_add_sum hq0 hq1 hz hn
  have h2 := vHyperDiscrete_eq_vHyperDiscrete_one_add_sum hq0 hq1 hlam0
    (Complex.slitPlane_ne_zero hz) hlam_pole hlamz_pole hn
  rw [mul_sub, h1, h2, add_sub_add_right_eq_sub, ← mul_sub]
  exact vHyperTheta_sub_vHyperDiscrete_one hq0 hq1 hz hz_q hlam0 hlam_pole hlamz_pole

/-- Explicit hyperterminant difference for all $n \in \mathbb{N}$:
$$v_{n,\theta}(z) - v_{n,\lambda}(z) =
(-1)^n q^{\frac{1}{2} n (n - 5)} \frac{P_q^{(d)}(z; \lambda)}{\theta_q(-q^2 z)}.$$ -/
theorem vHyperTheta_sub_vHyperDiscrete {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z lam : ℂ} (hz : z ∈ Complex.slitPlane) (hz_q : ∀ k : ℤ, z ≠ (q : ℂ) ^ k)
    (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k))
    (hlamz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k)) (n : ℕ) :
    vHyperTheta q n z - vHyperDiscrete q lam n z =
      (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        (pUniversalD q z lam / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 := vHyperTheta_zero_add_vHyperTheta_one hq0 hq1 hz
    have h2 := vHyperDiscrete_zero_add_vHyperDiscrete_one hq0 hq1 hlam0
      (Complex.slitPlane_ne_zero hz) hlam_pole hlamz_pole
    have h3 := vHyperTheta_sub_vHyperDiscrete_one hq0 hq1 hz hz_q hlam0 hlam_pole hlamz_pole
    simp only [pow_zero, CharP.cast_eq_zero, zero_sub, zero_mul, Int.zero_ediv, zpow_zero, one_mul]
    linear_combination h1 - h2 - h3
  · have h3 :=
      vHyperTheta_sub_vHyperDiscrete_of_one_le hq0 hq1 hz hz_q hlam0 hlam_pole hlamz_pole hn
    have hmul := congrArg (((-1 : ℂ) ^ (n - 1) * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2)) * ·) h3
    have hpow1 : (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (n - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hpow2 : -((-1 : ℂ) ^ (n - 1)) = (-1 : ℂ) ^ n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp [pow_succ']
    calc vHyperTheta q n z - vHyperDiscrete q lam n z
        = ((-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (n - 1)) *
            ((q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
              (q : ℂ) ^ (((n : ℤ) * (5 - (n : ℤ))) / 2)) *
            (vHyperTheta q n z - vHyperDiscrete q lam n z) := by
          rw [hpow1, qpow_half_mul_neg_eq_one_d (q_ne_zero_d hq0) n, mul_one, one_mul]
      _ = ((-1 : ℂ) ^ (n - 1) * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2)) *
            ((-1 : ℂ) ^ (n - 1) * (q : ℂ) ^ (((n : ℤ) * (5 - (n : ℤ))) / 2) *
              (vHyperTheta q n z - vHyperDiscrete q lam n z)) := by ring
      _ = (-1 : ℂ) ^ (n - 1) * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
            (-(pUniversalD q z lam) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) := hmul
      _ = _ := by rw [← hpow2]; ring

/-- Hyperterminant difference `\eqref{820}` (§8) for $n = 1$: for $0 < q < 1$ and
$z \in \mathbb{C} \setminus (-\infty, 0]$ with $z \notin q^{\mathbb{Z}}$,
$$q^2 \bigl(v_{1,\theta}(z) - v_{1,E}(z)\bigr) = -\frac{P_q^{(c)}(z)}{\theta_q(-q^2 z)}.$$ -/
theorem vHyperTheta_sub_vHyperE_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_q : ∀ k : ℤ, z ≠ (q : ℂ) ^ k) :
    (q : ℂ) ^ 2 * (vHyperTheta q 1 z - vHyperE q 1 z) =
      -(pUniversalC q z) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z) := by
  have hq_ne := q_ne_zero_d hq0
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hqz : (q : ℂ) * z ∈ Complex.slitPlane := by
    simpa [zpow_one] using slitPlane_mul_qpow_mem hq0 1 hz
  have hvE_eq : (q : ℂ) ^ 2 * vHyperE q 1 z =
      (-1 / (Real.log q : ℂ)) *
        ∫ t in Set.Ioc q 1,
          ((q : ℂ) ^ 2 * vHyperDiscrete q (t : ℂ) 1 z) * qPeriodicP q ((t : ℂ) / z) / (t : ℂ) := by
    have hL := qLaplaceE_eq_integral_qLaplaceDiscrete hq0 hq1 hqz
      (B := fun w ↦ w / (1 + w)) (integrableOn_vHyper_one_E_and_Theta hq0 hq1 hz).1
    have hvE_L : (q : ℂ) ^ 2 * vHyperE q 1 z =
        qLaplaceE q (fun w ↦ w / (1 + w)) ((q : ℂ) * z) := by
      rw [vHyperE_def, qLaplaceE_def, ← mul_assoc,
        show (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) - 5)) / 2 = (-2 : ℤ) by norm_num,
        show (q : ℂ) ^ 2 * (q : ℂ) ^ (-2 : ℤ) = 1 by
          rw [← zpow_natCast, ← zpow_add₀ hq_ne]; simp, one_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
      rw [kappaE_def, show (((1 : ℕ) : ℤ) - 1) = 0 by norm_num, zpow_zero, one_mul]
      field_simp [ht0]
    rw [hvE_L, hL]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq0.trans ht.1).ne'
    have hP : qPeriodicP q ((t : ℂ) / ((q : ℂ) * z)) = qPeriodicP q ((t : ℂ) / z) := by
      rw [show (t : ℂ) / ((q : ℂ) * z) = (q : ℂ) ^ (-1 : ℤ) * ((t : ℂ) / z) by
        rw [zpow_neg_one]; ring]
      exact qPeriodicP_qpow_mul hq0 hq1 (-1) (div_ne_zero ht0 hz0)
    rw [vHyperDiscrete_def, qLaplaceDiscrete_def, hP, ← mul_assoc,
      show (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) - 5)) / 2 = (-2 : ℤ) by norm_num,
      show (q : ℂ) ^ 2 * (q : ℂ) ^ (-2 : ℤ) = 1 by
        rw [← zpow_natCast, ← zpow_add₀ hq_ne]; simp, one_mul]
    rw [show (∑' n : ℤ, (t : ℂ) ^ 1 * (q : ℂ) ^ (n * ((1 : ℕ) : ℤ)) /
          ((1 + (t : ℂ) * (q : ℂ) ^ n) *
            qThetaFn (q : ℂ) ((t : ℂ) * (q : ℂ) ^ n / ((q : ℂ) * z)))) =
        ∑' n : ℤ, ((q : ℂ) ^ n * (t : ℂ) / (1 + (q : ℂ) ^ n * (t : ℂ))) /
          qThetaFn (q : ℂ) ((q : ℂ) ^ n * (t : ℂ) / ((q : ℂ) * z)) from
        tsum_congr fun n ↦ by
          rw [pow_one, show n * ((1 : ℕ) : ℤ) = n by simp, mul_comm (t : ℂ) ((q : ℂ) ^ n),
            div_div, mul_comm (1 + (q : ℂ) ^ n * (t : ℂ))]]
  have hvθ_int : (q : ℂ) ^ 2 * vHyperTheta q 1 z =
      (-1 / (Real.log q : ℂ)) *
        ∫ t in Set.Ioc q 1,
          ((q : ℂ) ^ 2 * vHyperTheta q 1 z) * qPeriodicP q ((t : ℂ) / z) / (t : ℂ) := by
    have h1 := integral_qPeriodicP_eq_one hq0 hq1 (inv_ne_zero hz0)
    rw [show (-1 / (Real.log q : ℂ)) * ∫ t in Set.Ioc q 1,
          ((q : ℂ) ^ 2 * vHyperTheta q 1 z) * qPeriodicP q ((t : ℂ) / z) / (t : ℂ) =
        ((q : ℂ) ^ 2 * vHyperTheta q 1 z) *
          ((-(Real.log q : ℂ))⁻¹ * ∫ t in Set.Ioc q 1, qPeriodicP q (z⁻¹ * (t : ℂ)) / (t : ℂ)) by
        have hcon : ∫ t in Set.Ioc q 1,
            ((q : ℂ) ^ 2 * vHyperTheta q 1 z) * qPeriodicP q ((t : ℂ) / z) / (t : ℂ) =
            ((q : ℂ) ^ 2 * vHyperTheta q 1 z) *
              ∫ t in Set.Ioc q 1, qPeriodicP q (z⁻¹ * (t : ℂ)) / (t : ℂ) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
          rw [show (t : ℂ) / z = z⁻¹ * (t : ℂ) by rw [div_eq_mul_inv, mul_comm], mul_div_assoc]
        rw [hcon]; ring,
      h1, mul_one]
  have hP_diffOn := qPeriodicP_differentiableOn_slitPlane hq0 hq1
  have hcont1 := hP_diffOn.continuousOn
  have hcont2 := (hP_diffOn.deriv Complex.isOpen_slitPlane).continuousOn
  have hcontP : ContinuousOn (fun t : ℝ ↦ qPeriodicP q ((t : ℂ) / z)) (Set.Icc q 1) :=
    hcont1.comp (Complex.continuous_ofReal.div_const z).continuousOn
      fun t ht ↦ ofReal_div_slitPlane_mem (hq0.trans_le ht.1) hz
  have hint_constP : IntegrableOn
      (fun t : ℝ ↦ ((q : ℂ) ^ 2 * vHyperTheta q 1 z) * qPeriodicP q ((t : ℂ) / z) / (t : ℂ))
      (Set.Ioc q 1) :=
    ((continuousOn_const.mul hcontP).div Complex.continuous_ofReal.continuousOn
      fun t (ht : t ∈ Set.Icc q 1) ↦
        Complex.ofReal_ne_zero.mpr (hq0.trans_le ht.1).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hcont_pD : ContinuousOn (fun t : ℝ ↦ pUniversalD q z (t : ℂ)) (Set.Icc q 1) := by
    refine ContinuousOn.congr ?_ fun t (ht : t ∈ Set.Icc q 1) ↦
      pUniversalD_ofReal_eq_qPeriodicP hq0 hq1 (hq0.trans_le ht.1) hz
    exact (((Complex.continuous_ofReal.continuousOn.mul (hcont2.comp
      Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
        Or.inl (by simpa using hq0.trans_le ht.1))).div
      (hcont1.comp Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
        Or.inl (by simpa using hq0.trans_le ht.1)) fun t (ht : t ∈ Set.Icc q 1) ↦
      qPeriodicP_ne_zero_of_slitPlane hq0 hq1 (Or.inl (by simpa using hq0.trans_le ht.1))).sub
      ((Complex.continuous_ofReal.continuousOn.mul (hcont2.comp
        (Complex.continuous_ofReal.div_const z).continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
        ofReal_div_slitPlane_mem (hq0.trans_le ht.1) hz)).div
        (continuousOn_const.mul (hcont1.comp (Complex.continuous_ofReal.div_const z).continuousOn
          fun t (ht : t ∈ Set.Icc q 1) ↦
            ofReal_div_slitPlane_mem (hq0.trans_le ht.1) hz)) fun t (ht : t ∈ Set.Icc q 1) ↦
        mul_ne_zero hz0 (qPeriodicP_ne_zero_of_slitPlane hq0 hq1
          (ofReal_div_slitPlane_mem (hq0.trans_le ht.1) hz))))
  have hint_pDP : IntegrableOn
      (fun t : ℝ ↦ (pUniversalD q z (t : ℂ) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) *
        qPeriodicP q ((t : ℂ) / z) / (t : ℂ)) (Set.Ioc q 1) :=
    (((hcont_pD.div_const _).mul hcontP).div Complex.continuous_ofReal.continuousOn
      fun t (ht : t ∈ Set.Icc q 1) ↦
        Complex.ofReal_ne_zero.mpr (hq0.trans_le ht.1).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hcon_vtP : (fun t : ℝ ↦ ((q : ℂ) ^ 2 * vHyperDiscrete q (t : ℂ) 1 z) *
        qPeriodicP q ((t : ℂ) / z) / (t : ℂ)) =ᶠ[ae (volume.restrict (Set.Ioc q 1))]
      fun t : ℝ ↦ ((q : ℂ) ^ 2 * vHyperTheta q 1 z) * qPeriodicP q ((t : ℂ) / z) / (t : ℂ) +
        (pUniversalD q z (t : ℂ) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) *
          qPeriodicP q ((t : ℂ) / z) / (t : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := hq0.trans ht.1
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hd := vHyperTheta_sub_vHyperDiscrete_one hq0 hq1 hz hz_q ht0
      (slitPlane_ne_neg_qpow hq0 (Or.inl (by simpa using ht_pos)))
      (slitPlane_ne_neg_qpow hq0 (slitPlane_ofReal_div_mem ht_pos hz))
    rw [show (q : ℂ) ^ 2 * vHyperDiscrete q (t : ℂ) 1 z =
        (q : ℂ) ^ 2 * vHyperTheta q 1 z +
          pUniversalD q z (t : ℂ) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z) by
        linear_combination -hd]
    ring
  have hint_vtP : IntegrableOn
      (fun t : ℝ ↦ ((q : ℂ) ^ 2 * vHyperDiscrete q (t : ℂ) 1 z) *
        qPeriodicP q ((t : ℂ) / z) / (t : ℂ)) (Set.Ioc q 1) :=
    (hint_constP.add hint_pDP).congr hcon_vtP.symm
  rw [mul_sub, hvθ_int, hvE_eq, ← mul_sub, ← integral_sub hint_constP hint_vtP]
  have hcon_diff : (fun t : ℝ ↦ ((q : ℂ) ^ 2 * vHyperTheta q 1 z) *
        qPeriodicP q ((t : ℂ) / z) / (t : ℂ) -
        ((q : ℂ) ^ 2 * vHyperDiscrete q (t : ℂ) 1 z) * qPeriodicP q ((t : ℂ) / z) / (t : ℂ)) =ᶠ[
      ae (volume.restrict (Set.Ioc q 1))]
      fun t : ℝ ↦ (-(qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z))⁻¹) *
        (qPeriodicP q ((t : ℂ) / z) * pUniversalD q z (t : ℂ) / (t : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := hq0.trans ht.1
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hd := vHyperTheta_sub_vHyperDiscrete_one hq0 hq1 hz hz_q ht0
      (slitPlane_ne_neg_qpow hq0 (Or.inl (by simpa using ht_pos)))
      (slitPlane_ne_neg_qpow hq0 (slitPlane_ofReal_div_mem ht_pos hz))
    rw [show ((q : ℂ) ^ 2 * vHyperTheta q 1 z) * qPeriodicP q ((t : ℂ) / z) / (t : ℂ) -
          ((q : ℂ) ^ 2 * vHyperDiscrete q (t : ℂ) 1 z) * qPeriodicP q ((t : ℂ) / z) / (t : ℂ) =
        ((q : ℂ) ^ 2 * (vHyperTheta q 1 z - vHyperDiscrete q (t : ℂ) 1 z)) *
          qPeriodicP q ((t : ℂ) / z) / (t : ℂ) by ring,
      hd]
    ring
  rw [integral_congr_ae hcon_diff, integral_const_mul, mul_left_comm,
    ← (pUniversalC_eq_integral_pUniversalD hq0 hq1 hz).1]
  ring

/-- General-$n$ hyperterminant difference `\eqref{820}` (§8) for all $n \ge 1$:
$$(-1)^{n-1} q^{\frac{1}{2} n (5 - n)} \bigl(v_{n,\theta}(z) - v_{n,E}(z)\bigr) =
-\frac{P_q^{(c)}(z)}{\theta_q(-q^2 z)}.$$ -/
theorem vHyperTheta_sub_vHyperE_of_one_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_q : ∀ k : ℤ, z ≠ (q : ℂ) ^ k)
    {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℂ) ^ (n - 1) * (q : ℂ) ^ (((n : ℤ) * (5 - (n : ℤ))) / 2) *
        (vHyperTheta q n z - vHyperE q n z) =
      -(pUniversalC q z) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z) := by
  have h1 := vHyperTheta_eq_vHyperTheta_one_add_sum hq0 hq1 hz hn
  have h2 := vHyperE_eq_vHyperE_one_add_sum hq0 hq1 hz hn
  rw [mul_sub, h1, h2, add_sub_add_right_eq_sub, ← mul_sub]
  exact vHyperTheta_sub_vHyperE_one hq0 hq1 hz hz_q

/-- Explicit hyperterminant difference between $v_{n,\theta}(z)$ and $v_{n,E}(z)$ for all
$n \in \mathbb{N}$:
$$v_{n,\theta}(z) - v_{n,E}(z) =
(-1)^n q^{\frac{1}{2} n (n - 5)} \frac{P_q^{(c)}(z)}{\theta_q(-q^2 z)}.$$ -/
theorem vHyperTheta_sub_vHyperE {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_q : ∀ k : ℤ, z ≠ (q : ℂ) ^ k) (n : ℕ) :
    vHyperTheta q n z - vHyperE q n z =
      (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        (pUniversalC q z / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 := vHyperTheta_zero_add_vHyperTheta_one hq0 hq1 hz
    have h2 := vHyperE_zero_add_vHyperE_one hq0 hq1 hz
    have h3 := vHyperTheta_sub_vHyperE_one hq0 hq1 hz hz_q
    simp only [pow_zero, CharP.cast_eq_zero, zero_sub, zero_mul, Int.zero_ediv, zpow_zero, one_mul]
    linear_combination h1 - h2 - h3
  · have h3 := vHyperTheta_sub_vHyperE_of_one_le hq0 hq1 hz hz_q hn
    have hmul := congrArg (((-1 : ℂ) ^ (n - 1) * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2)) * ·) h3
    have hpow1 : (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (n - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hpow2 : -((-1 : ℂ) ^ (n - 1)) = (-1 : ℂ) ^ n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp [pow_succ']
    calc vHyperTheta q n z - vHyperE q n z
        = ((-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (n - 1)) *
            ((q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
              (q : ℂ) ^ (((n : ℤ) * (5 - (n : ℤ))) / 2)) *
            (vHyperTheta q n z - vHyperE q n z) := by
          rw [hpow1, qpow_half_mul_neg_eq_one_d (q_ne_zero_d hq0) n, mul_one, one_mul]
      _ = ((-1 : ℂ) ^ (n - 1) * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2)) *
            ((-1 : ℂ) ^ (n - 1) * (q : ℂ) ^ (((n : ℤ) * (5 - (n : ℤ))) / 2) *
              (vHyperTheta q n z - vHyperE q n z)) := by ring
      _ = (-1 : ℂ) ^ (n - 1) * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
            (-(pUniversalC q z) / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) := hmul
      _ = _ := by rw [← hpow2]; ring

end HyperterminantDifferences

/-! ### Full Solution Differences (`\eqref{fulldifference}`) -/

section SolutionDifferences

private lemma summable_alpha_mul_vHyper_d {q M D C_v : ℝ} (hq0 : 0 < q) (hM : 0 ≤ M) (hD : 0 < D)
    (_hC_v : 0 ≤ C_v) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz_rad : ‖z‖ < q / D) (v : ℕ → ℂ → ℂ)
    (hv : ∀ n : ℕ, ‖v n z‖ ≤ C_v * q ^ (-(n : ℤ)) * ‖z‖ ^ n) :
    Summable fun n : ℕ ↦ alphaCoeff (q : ℂ) a b n * v n z := by
  have hr_lt : D * ‖z‖ / q < 1 := by
    rw [div_lt_one hq0]; exact (lt_div_iff₀' hD).mp hz_rad
  refine ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left (M * C_v)).of_norm_bounded
    fun n ↦ ?_
  rw [norm_mul]
  calc ‖alphaCoeff (q : ℂ) a b n‖ * ‖v n z‖
      ≤ (M * D ^ n) * (C_v * q ^ (-(n : ℤ)) * ‖z‖ ^ n) :=
        mul_le_mul (norm_alphaCoeff_le_of_sum_bound hD.le hsum n) (hv n) (norm_nonneg _)
          (by positivity)
    _ = M * C_v * (D * ‖z‖ / q) ^ n := by
        rw [zpow_neg, zpow_natCast, div_pow, mul_pow]; ring

/-- Full solution difference `\eqref{fulldifference}` (§1.3, §8): for $0 < q < 1$,
$z \in \mathbb{C} \setminus (-\infty, 0]$ with $\|z\| < q / D$ and $z \notin q^{\mathbb{Z}}$,
$$y_\theta(z) - y_E(z) = K(q) \frac{u(z)}{\theta_q(-q^2 z)} P_q^{(c)}(z).$$ -/
theorem ySolTheta_sub_ySolE {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M) (hD : 0 < D)
    {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_q : ∀ k : ℤ, z ≠ (q : ℂ) ^ k)
    (hz_rad : ‖z‖ < q / D) :
    ySolTheta q a b z - ySolE q a b z =
      stokesMult (q : ℂ) a b * (uSol (q : ℂ) a b z / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) *
        pUniversalC q z := by
  obtain ⟨C_θ, hCθ_pos, hCθ⟩ := vHyperTheta_bound_slitPlane hq0 hq1 hz
  have hs_θ : Summable fun n : ℕ ↦ alphaCoeff (q : ℂ) a b n * vHyperTheta q n z :=
    summable_alpha_mul_vHyper_d hq0 hM hD hCθ_pos.le hsum hz_rad (vHyperTheta q) hCθ
  have hs_E : Summable fun n : ℕ ↦ alphaCoeff (q : ℂ) a b n * vHyperE q n z := by
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
    rcases le_or_gt 0 z.re with hz_re | hz_re
    · exact summable_alpha_mul_vHyper_d hq0 hM hD zero_le_one hsum hz_rad (vHyperE q)
        fun n ↦ by simpa using norm_vHyperE_le_of_re_nonneg hq0 hq1 n hz_re hz0
    · have harg_lt : |z.arg| < Real.pi := slitPlane_abs_arg_lt_pi_d hz
      have harg_gt : Real.pi / 2 < |z.arg| := by
        by_contra hle; push Not at hle
        have := mul_nonneg (norm_nonneg z) (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩)
        rw [Complex.norm_mul_cos_arg z] at this; linarith
      exact summable_alpha_mul_vHyper_d hq0 hM hD (Real.exp_pos _).le hsum hz_rad (vHyperE q)
        fun n ↦ norm_vHyperE_le_of_sector hq0 hq1 n harg_gt harg_lt
  rw [ySolTheta_eq_uSol_mul_tsum_vHyperTheta hq0 hq1 hM hD hsum hz hz_rad,
    ySolE_eq_uSol_mul_tsum_vHyperE hq0 hq1 hM hD hsum hz hz_rad, ← mul_sub,
    ← Summable.tsum_sub hs_θ hs_E]
  have hterm : ∀ n : ℕ, alphaCoeff (q : ℂ) a b n * vHyperTheta q n z -
      alphaCoeff (q : ℂ) a b n * vHyperE q n z =
      (alphaCoeff (q : ℂ) a b n * (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2)) *
        (pUniversalC q z / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) := fun n ↦ by
    rw [← mul_sub, vHyperTheta_sub_vHyperE hq0 hq1 hz hz_q n]; ring
  simp_rw [hterm, tsum_mul_right, ← stokesMult_def]; ring

/-- Full solution difference `\eqref{fulldifference}` (§1.3, §8) for the discrete $\lambda$-type
solution: for $0 < q < 1$, $\lambda \in \mathbb{C} \setminus (\{0\} \cup -q^{\mathbb{Z}})$,
$z \in \mathbb{C} \setminus (-\infty, 0]$ with $\|z\| < q / D$, $z \notin q^{\mathbb{Z}}$, and
$\lambda / z \notin -q^{\mathbb{Z}}$,
$$y_\theta(z) - y_\lambda(z) = K(q) \frac{u(z)}{\theta_q(-q^2 z)} P_q^{(d)}(z; \lambda).$$ -/
theorem ySolTheta_sub_ySolDiscrete {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k))
    (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_q : ∀ k : ℤ, z ≠ (q : ℂ) ^ k)
    (hlamz_pole : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k)) (hz_rad : ‖z‖ < q / D) :
    ySolTheta q a b z - ySolDiscrete q lam a b z =
      stokesMult (q : ℂ) a b * (uSol (q : ℂ) a b z / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) *
        pUniversalD q z lam := by
  obtain ⟨C_θ, hCθ_pos, hCθ⟩ := vHyperTheta_bound_slitPlane hq0 hq1 hz
  obtain ⟨C_d, hCd_pos, hCd⟩ := vHyperDiscrete_bound_complex hq0 hq1 hlam0 hlam_pole
    (Complex.slitPlane_ne_zero hz) hlamz_pole
  have hs_θ := summable_alpha_mul_vHyper_d hq0 hM hD hCθ_pos.le hsum hz_rad (vHyperTheta q) hCθ
  have hs_d := summable_alpha_mul_vHyper_d hq0 hM hD hCd_pos.le hsum hz_rad
    (vHyperDiscrete q lam) hCd
  rw [ySolTheta_eq_uSol_mul_tsum_vHyperTheta hq0 hq1 hM hD hsum hz hz_rad,
    ySolDiscrete_eq_uSol_mul_tsum_vHyperDiscrete_complex hq0 hq1 hlam0 hlam_pole hM hD hsum
      (Complex.slitPlane_ne_zero hz) hlamz_pole hz_rad,
    ← mul_sub, ← Summable.tsum_sub hs_θ hs_d]
  have hterm : ∀ n : ℕ, alphaCoeff (q : ℂ) a b n * vHyperTheta q n z -
      alphaCoeff (q : ℂ) a b n * vHyperDiscrete q lam n z =
      (alphaCoeff (q : ℂ) a b n * (-1 : ℂ) ^ n * (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2)) *
        (pUniversalD q z lam / qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) := fun n ↦ by
    rw [← mul_sub, vHyperTheta_sub_vHyperDiscrete hq0 hq1 hz hz_q hlam0 hlam_pole hlamz_pole n]
    ring
  simp_rw [hterm, tsum_mul_right, ← stokesMult_def]; ring

end SolutionDifferences

end Papers.arxiv_2611_12688
