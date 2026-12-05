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
public import Papers.arxiv_2611_12688.CoeffBounds
public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.HyperterminantKernels
public import Papers.arxiv_2611_12688.HyperterminantsAndStokes
public import Papers.arxiv_2611_12688.PartialFractions
public import Papers.arxiv_2611_12688.ResummationAndErrorBounds
public import Papers.arxiv_2611_12688.SecondSolution
public import Papers.arxiv_2611_12688.ThetaIdentities
public import Papers.arxiv_2611_12688.Wronskian

import PaperLib.Analysis.Asymptotics.SectorCauchy
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Borel Growth Bound and Continuous Exact Resummations (§1.2, §6)

This module proves:
* `norm_qBorelMerom_asymptotic` (`\eqref{Bqest}`),
* `ySolE_eq_tsum_vHyperE` and `ySolTheta_eq_tsum_vHyperTheta` (`\eqref{yvnexpression}`,
  `\eqref{exactresummation}`),
* `vHyperTheta_bound_slitPlane`, and
* `ySolE_eq_uSol_mul_tsum_vHyperE` and `ySolTheta_eq_uSol_mul_tsum_vHyperTheta`
  (`\eqref{vnexpansion}`).
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

/-! ### Common Helpers -/

section Helpers

private lemma q_norm_lt_one_e {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1

private lemma q_ne_zero_e {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

private lemma log_q_ne_zero_e {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (Real.log q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne

lemma slitPlane_ne_neg_qpow {q : ℝ} (hq0 : 0 < q) {w : ℂ} (hw : w ∈ Complex.slitPlane)
    (k : ℤ) : w ≠ -((q : ℂ) ^ k) := fun hk ↦ by
  rcases hw with h | h
  · rw [hk, ← Complex.ofReal_zpow, Complex.neg_re, Complex.ofReal_re] at h
    linarith [zpow_pos hq0 k]
  · rw [hk, ← Complex.ofReal_zpow, Complex.neg_im, Complex.ofReal_im, neg_zero] at h
    exact h rfl

end Helpers

/-! ### §1.2 & §6 $q$-Borel Asymptotic Growth Bound (`\eqref{Bqest}`) -/

section BorelGrowth

private lemma qPochhammerInf_neg_nonneg {q R : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hR : 0 ≤ R) :
    0 ≤ TauCeti.qPochhammerInf (-R) q := by
  have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0] using hq1
  have hmul : Multipliable fun k : ℕ ↦ 1 - q ^ (k + 1) * (-R) :=
    TauCeti.multipliable_one_sub_pow_mul hq_norm (-R)
  have h2nn : 0 ≤ ∏' k : ℕ, (1 - q ^ (k + 1) * (-R)) := by
    refine ge_of_tendsto hmul.hasProd.tendsto_prod_nat (Eventually.of_forall fun N ↦ ?_)
    refine Finset.prod_nonneg fun k _ ↦ ?_
    ring_nf; positivity
  rw [TauCeti.qPochhammerInf_def]
  exact mul_nonneg (by linarith) h2nn

private lemma qPochhammerInf_neg_mul_le {q D r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hD : 0 < D) (hr : 1 ≤ D * r / q) :
    TauCeti.qPochhammerInf (-(D * r / q)) q ≤
      Real.exp (2 / (1 - q)) * q ^ (-9 / 8 : ℝ) * D ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) *
        Real.exp ((Real.log (D * r)) ^ 2 / (-2 * Real.log q)) := by
  have hR_pos : 0 < D * r / q := lt_of_lt_of_le zero_lt_one hr
  have hDR : 0 < D * r := by simpa using (lt_div_iff₀ hq0).mp hR_pos
  have hr_pos : 0 < r := pos_of_mul_pos_right hDR hD.le
  have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hL_pos : 0 < -Real.log q := neg_pos.mpr hlogq_neg
  have hlogR_nn : 0 ≤ Real.log (D * r / q) := Real.log_nonneg hr
  let N : ℕ := ⌊Real.log (D * r / q) / (-Real.log q)⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_lo : ((N - 1 : ℕ) : ℝ) ≤ Real.log (D * r / q) / (-Real.log q) := by
    simpa [N] using Nat.floor_le (div_nonneg hlogR_nn hL_pos.le)
  have hN_hi : Real.log (D * r / q) / (-Real.log q) < (N : ℝ) := by
    simpa [N, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (Real.log (D * r / q) / (-Real.log q))
  have hRN_lt : (D * r / q) * q ^ N ≤ 1 := by
    have hlog_lt : Real.log (D * r / q) + (N : ℝ) * Real.log q < 0 := by
      have h := (div_lt_iff₀ hL_pos).mp hN_hi
      linarith
    rw [← Real.exp_log hR_pos,
      show q ^ N = Real.exp ((N : ℝ) * Real.log q) by
        rw [← Real.rpow_natCast q N, Real.rpow_def_of_pos hq0, mul_comm],
      ← Real.exp_add, Real.exp_le_one_iff]
    exact hlog_lt.le
  have hRN1_ge : 1 ≤ (D * r / q) * q ^ (N - 1) := by
    have hlog_ge : 0 ≤ Real.log (D * r / q) + ((N - 1 : ℕ) : ℝ) * Real.log q := by
      have h := (le_div_iff₀ hL_pos).mp hN_lo
      linarith
    rw [← Real.exp_log hR_pos,
      show q ^ (N - 1) = Real.exp (((N - 1 : ℕ) : ℝ) * Real.log q) by
        rw [← Real.rpow_natCast q (N - 1), Real.rpow_def_of_pos hq0, mul_comm],
      ← Real.exp_add, Real.one_le_exp_iff]
    exact hlog_ge
  have hgeom_sum : ∀ M : ℕ, ∑ k ∈ Finset.range M, q ^ k ≤ 1 / (1 - q) := fun M ↦ by
    rw [geom_sum_eq hq1.ne]
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    calc (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) := by
          field_simp [h1q.ne, (sub_ne_zero.mpr hq1.ne)]; ring
      _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le M]) h1q.le
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_norm (-(D * r / q)) N]
  have htail_le : TauCeti.qPochhammerInf (-(D * r / q) * q ^ N) q ≤ Real.exp (1 / (1 - q)) := by
    have hmul : Multipliable fun k : ℕ ↦ 1 - q ^ (k + 1) * (-(D * r / q) * q ^ N) :=
      TauCeti.multipliable_one_sub_pow_mul hq_norm _
    have hfirst : 1 - -(D * r / q) * q ^ N ≤ Real.exp 1 := by
      have h1 : 1 - -(D * r / q) * q ^ N = 1 + (D * r / q) * q ^ N := by ring
      rw [h1]
      calc 1 + (D * r / q) * q ^ N ≤ 1 + 1 := by linarith
        _ ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hprod_le : ∏' k : ℕ, (1 - q ^ (k + 1) * (-(D * r / q) * q ^ N)) ≤
        Real.exp (q / (1 - q)) := by
      refine le_of_tendsto hmul.hasProd.tendsto_prod_nat (Eventually.of_forall fun M ↦ ?_)
      have hfac : ∀ k ∈ Finset.range M,
          1 - q ^ (k + 1) * (-(D * r / q) * q ^ N) ≤ Real.exp (q ^ (k + 1)) := fun k _ ↦ by
        have h1 : 1 - q ^ (k + 1) * (-(D * r / q) * q ^ N) =
            1 + q ^ (k + 1) * ((D * r / q) * q ^ N) := by ring
        rw [h1]
        have hle : q ^ (k + 1) * ((D * r / q) * q ^ N) ≤ q ^ (k + 1) :=
          mul_le_of_le_one_right (pow_nonneg hq0.le _) hRN_lt
        calc 1 + q ^ (k + 1) * ((D * r / q) * q ^ N) ≤ 1 + q ^ (k + 1) := by linarith
          _ ≤ Real.exp (q ^ (k + 1)) := by linarith [Real.add_one_le_exp (q ^ (k + 1))]
      have hsum_q : ∑ k ∈ Finset.range M, q ^ (k + 1) ≤ q / (1 - q) := by
        have h1 : ∑ k ∈ Finset.range M, q ^ (k + 1) = q * ∑ k ∈ Finset.range M, q ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
        rw [h1]
        exact (mul_le_mul_of_nonneg_left (hgeom_sum M) hq0.le).trans_eq (by ring)
      calc ∏ k ∈ Finset.range M, (1 - q ^ (k + 1) * (-(D * r / q) * q ^ N))
          ≤ ∏ k ∈ Finset.range M, Real.exp (q ^ (k + 1)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by ring_nf; positivity) hfac
        _ = Real.exp (∑ k ∈ Finset.range M, q ^ (k + 1)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (q / (1 - q)) := Real.exp_le_exp.mpr hsum_q
    have h2nn : 0 ≤ ∏' k : ℕ, (1 - q ^ (k + 1) * (-(D * r / q) * q ^ N)) := by
      refine ge_of_tendsto hmul.hasProd.tendsto_prod_nat (Eventually.of_forall fun M ↦ ?_)
      refine Finset.prod_nonneg fun k _ ↦ ?_
      ring_nf; positivity
    rw [TauCeti.qPochhammerInf_def]
    calc (1 - -(D * r / q) * q ^ N) * ∏' k : ℕ, (1 - q ^ (k + 1) * (-(D * r / q) * q ^ N))
        ≤ Real.exp 1 * Real.exp (q / (1 - q)) :=
          mul_le_mul hfirst hprod_le h2nn (Real.exp_pos _).le
      _ = Real.exp (1 + q / (1 - q)) := (Real.exp_add _ _).symm
      _ = Real.exp (1 / (1 - q)) := by
          congr 1; have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'; field_simp [h1q]; ring
  have hhead_eq : TauCeti.qPochhammer (-(D * r / q)) q N =
      ∏ n ∈ Finset.range N, (1 + (D * r / q) * q ^ n) := by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_congr rfl fun n _ ↦ by ring
  have hhead_split :
      ∏ n ∈ Finset.range N, (1 + (D * r / q) * q ^ n) =
        (∏ n ∈ Finset.range N, ((D * r / q) * q ^ n)) *
          ∏ n ∈ Finset.range N, (1 + ((D * r / q) * q ^ n)⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    have hne : (D * r / q) * q ^ n ≠ 0 := by positivity
    field_simp [hne]; ring
  have hhead_inv_le :
      ∏ n ∈ Finset.range N, (1 + ((D * r / q) * q ^ n)⁻¹) ≤ Real.exp (1 / (1 - q)) := by
    have hle : ∀ n ∈ Finset.range N,
        1 + ((D * r / q) * q ^ n)⁻¹ ≤ Real.exp (q ^ (N - 1 - n)) := by
      intro n hn
      have hn_lt : n < N := Finset.mem_range.mp hn
      have hqn_ge : 1 ≤ (D * r / q) * q ^ n * q ^ (N - 1 - n) := by
        have hadd : n + (N - 1 - n) = N - 1 := by omega
        rwa [mul_assoc, ← pow_add, hadd]
      have hinv_le : ((D * r / q) * q ^ n)⁻¹ ≤ q ^ (N - 1 - n) := by
        rw [inv_le_iff_one_le_mul₀' (by positivity)]
        linarith
      calc 1 + ((D * r / q) * q ^ n)⁻¹ ≤ 1 + q ^ (N - 1 - n) := by linarith
        _ ≤ Real.exp (q ^ (N - 1 - n)) := by linarith [Real.add_one_le_exp (q ^ (N - 1 - n))]
    calc ∏ n ∈ Finset.range N, (1 + ((D * r / q) * q ^ n)⁻¹)
        ≤ ∏ n ∈ Finset.range N, Real.exp (q ^ (N - 1 - n)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hle
      _ = Real.exp (∑ n ∈ Finset.range N, q ^ (N - 1 - n)) := (Real.exp_sum _ _).symm
      _ = Real.exp (∑ k ∈ Finset.range N, q ^ k) := by
          congr 1; exact Finset.sum_range_reflect (fun k ↦ q ^ k) N
      _ ≤ Real.exp (1 / (1 - q)) := Real.exp_le_exp.mpr (hgeom_sum N)
  have hhead_main_eq : ∏ n ∈ Finset.range N, ((D * r / q) * q ^ n) =
      (D * r / q) ^ N * q ^ (N * (N - 1) / 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
  have hhead_main_le : (D * r / q) ^ N * q ^ (N * (N - 1) / 2) ≤
      q ^ (-9 / 8 : ℝ) * D ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) *
        Real.exp ((Real.log (D * r)) ^ 2 / (-2 * Real.log q)) := by
    have hexp_lhs : (D * r / q) ^ N * q ^ (N * (N - 1) / 2) =
        Real.exp ((N : ℝ) * (Real.log (D * r) + (-Real.log q)) -
          (-Real.log q) * (((N * (N - 1) / 2 : ℕ) : ℝ))) := by
      have hR_eq : Real.log (D * r / q) = Real.log (D * r) + (-Real.log q) := by
        rw [Real.log_div hDR.ne' hq0.ne']; ring
      rw [← Real.exp_log (by positivity : 0 < (D * r / q) ^ N * q ^ (N * (N - 1) / 2)),
        Real.log_mul (pow_ne_zero N hR_pos.ne') (pow_ne_zero _ hq0.ne'),
        Real.log_pow, Real.log_pow, hR_eq]
      congr 1; ring
    have hnat_tri : ((N * (N - 1) / 2 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN_pos, Nat.cast_one]
      have heven : 2 ∣ N * (N - 1) := Nat.even_mul_pred_self N |>.two_dvd
      rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, hsub, Nat.cast_ofNat]
    have hquad : (N : ℝ) * (Real.log (D * r) + (-Real.log q)) -
          (-Real.log q) * (((N * (N - 1) / 2 : ℕ) : ℝ)) ≤
        Real.log (D * r) ^ 2 / (2 * (-Real.log q)) + (3 / 2 : ℝ) * Real.log (D * r) +
          (9 / 8 : ℝ) * (-Real.log q) := by
      rw [hnat_tri]
      have hsq : 0 ≤ (-Real.log q / 2) *
          ((N : ℝ) - (Real.log (D * r) + (3 / 2 : ℝ) * (-Real.log q)) / (-Real.log q)) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      have hid : (N : ℝ) * (Real.log (D * r) + (-Real.log q)) -
            (-Real.log q) * ((N : ℝ) * ((N : ℝ) - 1) / 2) =
          (Real.log (D * r) ^ 2 / (2 * (-Real.log q)) + (3 / 2 : ℝ) * Real.log (D * r) +
            (9 / 8 : ℝ) * (-Real.log q)) -
          (-Real.log q / 2) *
            ((N : ℝ) - (Real.log (D * r) + (3 / 2 : ℝ) * (-Real.log q)) / (-Real.log q)) ^ 2 := by
        field_simp [hlogq_neg.ne]
        ring
      linarith
    have hrhs_eq :
        Real.exp (Real.log (D * r) ^ 2 / (2 * (-Real.log q)) + (3 / 2 : ℝ) * Real.log (D * r) +
            (9 / 8 : ℝ) * (-Real.log q)) =
          q ^ (-9 / 8 : ℝ) * D ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) *
            Real.exp ((Real.log (D * r)) ^ 2 / (-2 * Real.log q)) := by
      rw [Real.exp_add, Real.exp_add]
      have h1 : Real.exp (Real.log (D * r) ^ 2 / (2 * (-Real.log q))) =
          Real.exp ((Real.log (D * r)) ^ 2 / (-2 * Real.log q)) := by
        congr 1; ring
      have h2 : Real.exp ((3 / 2 : ℝ) * Real.log (D * r)) =
          D ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) := by
        rw [mul_comm (3 / 2 : ℝ), ← Real.rpow_def_of_pos hDR, Real.mul_rpow hD.le hr_pos.le]
      have h3 : Real.exp ((9 / 8 : ℝ) * (-Real.log q)) = q ^ (-9 / 8 : ℝ) := by
        rw [Real.rpow_def_of_pos hq0]
        congr 1; ring
      rw [h1, h2, h3]; ring
    rw [hexp_lhs, ← hrhs_eq]
    exact Real.exp_le_exp.mpr hquad
  have hhead_le : TauCeti.qPochhammer (-(D * r / q)) q N ≤
      (q ^ (-9 / 8 : ℝ) * D ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) *
        Real.exp ((Real.log (D * r)) ^ 2 / (-2 * Real.log q))) *
        Real.exp (1 / (1 - q)) := by
    rw [hhead_eq, hhead_split, hhead_main_eq]
    exact mul_le_mul hhead_main_le hhead_inv_le (by positivity) (by positivity)
  have htail_nn : 0 ≤ TauCeti.qPochhammerInf (-(D * r / q) * q ^ N) q := by
    rw [show -(D * r / q) * q ^ N = -((D * r / q) * q ^ N) by ring]
    exact qPochhammerInf_neg_nonneg hq0.le hq1 (by positivity)
  have hexp_2 : Real.exp (1 / (1 - q)) * Real.exp (1 / (1 - q)) = Real.exp (2 / (1 - q)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc TauCeti.qPochhammer (-(D * r / q)) q N *
          TauCeti.qPochhammerInf (-(D * r / q) * q ^ N) q
      ≤ ((q ^ (-9 / 8 : ℝ) * D ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) *
          Real.exp ((Real.log (D * r)) ^ 2 / (-2 * Real.log q))) * Real.exp (1 / (1 - q))) *
          Real.exp (1 / (1 - q)) :=
        mul_le_mul hhead_le htail_le htail_nn (by positivity)
    _ = (Real.exp (1 / (1 - q)) * Real.exp (1 / (1 - q))) *
          q ^ (-9 / 8 : ℝ) * D ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) *
          Real.exp ((Real.log (D * r)) ^ 2 / (-2 * Real.log q)) := by ring
    _ = _ := by rw [hexp_2]

/-- Asymptotic growth bound `\eqref{Bqest}` on `qBorelMerom`:
for $0 < q < 1$, $M \ge 0$, $D > 0$, $\delta > 0$, there exists $C_{\mathrm{est}} > 0$ such that
whenever $D \|t\| / q \ge 1$ and $\|t + q^{-(m+1)}\| \ge \delta$ for all $m \in \mathbb{N}$,
$\|B_q(t)\| \le C_{\mathrm{est}} \|t\|^{3/2} \exp((\ln(D\|t\|))^2 / (-2 \ln q))$. -/
theorem norm_qBorelMerom_asymptotic {q M D delta : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) (hdelta : 0 < delta) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    ∃ C_est > (0 : ℝ), ∀ t : ℂ,
      1 ≤ D * ‖t‖ / q →
      (∀ m : ℕ, delta ≤ ‖t + (q : ℂ) ^ (-(m + 1 : ℤ))‖) →
      ‖qBorelMerom (q : ℂ) a b t‖ ≤
        C_est * ‖t‖ ^ (3 / 2 : ℝ) *
          Real.exp ((Real.log (D * ‖t‖)) ^ 2 / (-2 * Real.log q)) := by
  let C_est : ℝ :=
    (max M 1 / (q * delta)) * Real.exp (2 / (1 - q)) * q ^ (-9 / 8 : ℝ) * D ^ (3 / 2 : ℝ)
  have hC_pos : 0 < C_est := by positivity
  refine ⟨C_est, hC_pos, fun t ht hsep ↦ ?_⟩
  have h1 := norm_qBorelMerom_le hq0 hq1 hM hD.le hdelta hsum hsep
  have h2 := qPochhammerInf_neg_mul_le hq0 hq1 hD ht
  have hM_le : M ≤ max M 1 := le_max_left M 1
  have hpre : M / (q * delta) * TauCeti.qPochhammerInf (-(D * ‖t‖ / q)) q ≤
      (max M 1 / (q * delta)) *
        (Real.exp (2 / (1 - q)) * q ^ (-9 / 8 : ℝ) * D ^ (3 / 2 : ℝ) * ‖t‖ ^ (3 / 2 : ℝ) *
          Real.exp ((Real.log (D * ‖t‖)) ^ 2 / (-2 * Real.log q))) := by
    refine mul_le_mul (div_le_div_of_nonneg_right hM_le (by positivity)) h2 ?_ (by positivity)
    exact qPochhammerInf_neg_nonneg hq0.le hq1 (by positivity)
  refine h1.trans (hpre.trans_eq ?_)
  dsimp only [C_est]
  ring

end BorelGrowth

/-! ### §6 Exact Resummations (`\eqref{yvnexpression}`, `\eqref{BorelLaplace}`,
  `\eqref{exactresummation}`, `\eqref{vnexpansion}`) and $q$-Difference Equation -/

section ExactResummations

lemma norm_dCoeff_le_of_sum_bound {q M D : ℝ} (_hD : 0 ≤ D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (m : ℕ) : ‖dCoeff (q : ℂ) a b m‖ ≤ M * D ^ m := by
  have h1 := Finset.single_le_sum (fun k _ ↦ norm_nonneg
    (dCoeff (q : ℂ) a b k * alphaCoeff (q : ℂ) a b (m - k)))
    (Finset.mem_range.mpr (Nat.lt_succ_self m))
  rw [Nat.sub_self, alphaCoeff_zero, mul_one] at h1
  exact h1.trans (hsum m)

lemma norm_alphaCoeff_le_of_sum_bound {q M D : ℝ} (_hD : 0 ≤ D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (n : ℕ) : ‖alphaCoeff (q : ℂ) a b n‖ ≤ M * D ^ n := by
  have h1 := Finset.single_le_sum (fun k _ ↦ norm_nonneg
    (dCoeff (q : ℂ) a b k * alphaCoeff (q : ℂ) a b (n - k)))
    (Finset.mem_range.mpr (Nat.succ_pos n))
  rw [Nat.sub_zero, dCoeff_zero, one_mul] at h1
  exact h1.trans (hsum n)

lemma slitPlane_mul_qpow_mem {q : ℝ} (hq0 : 0 < q) (m : ℤ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : (q : ℂ) ^ m * z ∈ Complex.slitPlane := by
  have hqm : 0 < q ^ m := zpow_pos hq0 m
  rw [← Complex.ofReal_zpow]
  rcases hz with h | h
  · left; rw [Complex.re_ofReal_mul]; exact mul_pos hqm h
  · right; rw [Complex.im_ofReal_mul]; exact mul_ne_zero hqm.ne' h

lemma slitPlane_ofReal_div_mem {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : (t : ℂ) / z ∈ Complex.slitPlane := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hz_inv : z⁻¹ ∈ Complex.slitPlane := by
    rw [Complex.inv_def, mul_comm]
    rcases hz with h | h
    · left
      rw [Complex.re_ofReal_mul, Complex.conj_re]
      exact mul_pos (inv_pos.mpr (Complex.normSq_pos.mpr hz0)) h
    · right
      rw [Complex.im_ofReal_mul, Complex.conj_im]
      have hns : (0 : ℝ) < (Complex.normSq z)⁻¹ :=
        inv_pos.mpr (Complex.normSq_pos.mpr hz0)
      exact mul_ne_zero hns.ne' (neg_ne_zero.mpr h)
  rw [div_eq_mul_inv]
  rcases hz_inv with h | h
  · left; rw [Complex.re_ofReal_mul]; exact mul_pos ht h
  · right; rw [Complex.im_ofReal_mul]; exact mul_ne_zero ht.ne' h

lemma norm_kappaE_div_ofReal_pos {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖kappaE q ((t : ℂ) / z)‖ =
      Real.exp (-(z.arg ^ 2) / (2 * Real.log q)) *
        (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_eq : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have hdiv : (t : ℂ) / z =
      Complex.exp (((-z.arg : ℝ) : ℂ) * Complex.I) * (((t / ‖z‖ : ℝ) : ℂ)) := by
    conv_lhs => rw [hz_eq]
    rw [div_mul_eq_div_mul_one_div, one_div, ← Complex.exp_neg, Complex.ofReal_neg, neg_mul]
    push_cast
    ring
  have harg_lt : |-z.arg| < Real.pi := by
    rw [abs_neg, Complex.mem_slitPlane_iff_arg] at *
    exact lt_of_le_of_ne (Complex.abs_arg_le_pi z) fun h ↦ by
      rcases (abs_eq Real.pi_pos.le).mp h with h1 | h1
      · exact hz.1 h1
      · linarith [Complex.neg_pi_lt_arg z]
  rw [hdiv, norm_kappaE_mul_exp_I_of_pos hq0 hq1 (div_pos ht hzn) harg_lt]
  simp only [neg_sq]

lemma inv_qPeriodicP_div_bound_ofReal_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ t : ℝ, 0 < t →
      ‖(qPeriodicP q ((t : ℂ) / z))⁻¹‖ ≤ C_P := by
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hcont : ContinuousOn (fun u : ℝ ↦ ‖(qPeriodicP q ((u : ℂ) / z))⁻¹‖) (Set.Icc q 1) := by
    refine ContinuousOn.norm (ContinuousOn.inv₀ ?_ ?_)
    · intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hq0 hu.1
      have huz : (u : ℂ) / z ∈ Complex.slitPlane := slitPlane_ofReal_div_mem hu_pos hz
      have hd_ke : ContinuousAt (kappaE q) ((u : ℂ) / z) :=
        ((differentiableOn_kappaE_slitPlane hq0 hq1).differentiableAt
          (Complex.isOpen_slitPlane.mem_nhds huz)).continuousAt
      have hd_kt : ContinuousAt (kappaTheta q) ((u : ℂ) / z) :=
        ((differentiableOn_kappaTheta_slitPlane hq0 hq1).differentiableAt
          (Complex.isOpen_slitPlane.mem_nhds huz)).continuousAt
      have hth_ne : qThetaFn (q : ℂ) ((u : ℂ) / z) ≠ 0 :=
        qThetaFn_ne_zero (q_norm_lt_one_e hq0 hq1) (Complex.slitPlane_ne_zero huz)
          (slitPlane_ne_neg_qpow hq0 huz)
      have hkt_ne : kappaTheta q ((u : ℂ) / z) ≠ 0 := by
        rw [kappaTheta_def]
        exact div_ne_zero (div_ne_zero (by norm_num) (log_q_ne_zero_e hq0 hq1)) hth_ne
      have heq : ∀ᶠ w in 𝓝 ((u : ℂ) / z),
          kappaE q w / kappaTheta q w = qPeriodicP q w := by
        filter_upwards [Complex.isOpen_slitPlane.mem_nhds huz] with w hw
        have hth_w : qThetaFn (q : ℂ) w ≠ 0 :=
          qThetaFn_ne_zero (q_norm_lt_one_e hq0 hq1) (Complex.slitPlane_ne_zero hw)
            (slitPlane_ne_neg_qpow hq0 hw)
        have hkt_w : kappaTheta q w ≠ 0 := by
          rw [kappaTheta_def]
          exact div_ne_zero (div_ne_zero (by norm_num) (log_q_ne_zero_e hq0 hq1)) hth_w
        rw [kappaE_eq_kappaTheta_mul_qPeriodicP hq0 hq1 (Complex.slitPlane_ne_zero hw) hth_w,
          mul_div_cancel_left₀ _ hkt_w]
      have hc_p : ContinuousAt (qPeriodicP q) ((u : ℂ) / z) :=
        (hd_ke.div hd_kt hkt_ne).congr heq
      have h_div : ContinuousAt (fun x : ℝ ↦ (x : ℂ) / z) u :=
        (Complex.continuous_ofReal.div_const z).continuousAt
      exact (hc_p.comp (f := fun x : ℝ ↦ (x : ℂ) / z) h_div).continuousWithinAt
    · intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hq0 hu.1
      have huz : (u : ℂ) / z ∈ Complex.slitPlane := slitPlane_ofReal_div_mem hu_pos hz
      have hth_ne : qThetaFn (q : ℂ) ((u : ℂ) / z) ≠ 0 :=
        qThetaFn_ne_zero (q_norm_lt_one_e hq0 hq1) (Complex.slitPlane_ne_zero huz)
          (slitPlane_ne_neg_qpow hq0 huz)
      intro h0
      have hke := kappaE_eq_kappaTheta_mul_qPeriodicP hq0 hq1
        (Complex.slitPlane_ne_zero huz) hth_ne
      rw [h0, mul_zero] at hke
      exact kappaE_ne_zero hq0 hq1 (Complex.slitPlane_ne_zero huz) hke
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M₀ 1, by positivity, fun t ht ↦ ?_⟩
  let n : ℤ := ⌊Real.log t / Real.log q⌋
  have hn_lo : (n : ℝ) ≤ Real.log t / Real.log q := Int.floor_le _
  have hn_hi : Real.log t / Real.log q < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hlog_lo : ((n : ℝ) + 1) * Real.log q < Real.log t :=
    (div_lt_iff_of_neg hlogq).mp hn_hi
  have hlog_hi : Real.log t ≤ (n : ℝ) * Real.log q :=
    (le_div_iff_of_neg hlogq).mp hn_lo
  let u : ℝ := t * q ^ (-n)
  have hu_pos : 0 < u := mul_pos ht (zpow_pos hq0 (-n))
  have hqn_eq : Real.exp ((n : ℝ) * Real.log q) = q ^ n := by
    rw [← Real.rpow_intCast q n, Real.rpow_def_of_pos hq0, mul_comm]
  have hqn1_eq : Real.exp (((n : ℝ) + 1) * Real.log q) = q ^ (n + 1) := by
    rw [← Real.rpow_intCast q (n + 1), Real.rpow_def_of_pos hq0, mul_comm]; push_cast; rfl
  have hu_mem : u ∈ Set.Icc q 1 := by
    have ht_lo : q ^ (n + 1) < t := by
      rw [← hqn1_eq, ← Real.exp_log ht]
      exact Real.exp_lt_exp.mpr hlog_lo
    have ht_hi : t ≤ q ^ n := by
      rw [← hqn_eq, ← Real.exp_log ht]
      exact Real.exp_le_exp.mpr hlog_hi
    constructor
    · dsimp only [u]
      rw [zpow_neg, le_mul_inv_iff₀ (zpow_pos hq0 n), mul_comm q, ← zpow_add_one₀ hq0.ne']
      exact ht_lo.le
    · dsimp only [u]
      rw [zpow_neg, mul_inv_le_iff₀ (zpow_pos hq0 n), one_mul]
      exact ht_hi
  have ht_eq : (t : ℂ) / z = (q : ℂ) ^ n * ((u : ℂ) / z) := by
    dsimp only [u]
    push_cast
    rw [zpow_neg]
    have hqn_ne : (q : ℂ) ^ n ≠ 0 := zpow_ne_zero n (q_ne_zero_e hq0)
    field_simp [hqn_ne]
  rw [ht_eq, qPeriodicP_qpow_mul hq0 hq1 n (div_ne_zero (Complex.ofReal_ne_zero.mpr hu_pos.ne')
    (Complex.slitPlane_ne_zero hz))]
  simpa [Real.norm_eq_abs] using (hM₀ u hu_mem).trans (le_max_left M₀ 1)

lemma integrableOn_Ioi_comp_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : IntegrableOn g (Set.Ioi (0 : ℝ))) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ g (t / r)) (Set.Ioi (0 : ℝ)) ∧
      (∫ t in Set.Ioi (0 : ℝ), g (t / r)) = r • ∫ u in Set.Ioi (0 : ℝ), g u := by
  have hind : (fun t : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator g (t / r)) =
      (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ g (t / r)) := by
    ext t
    by_cases ht : 0 < t
    · have htr : 0 < t / r := div_pos ht hr
      simp [Set.mem_Ioi.mpr ht, Set.mem_Ioi.mpr htr]
    · have htr : ¬ (0 < t / r) := fun h ↦ ht (by
        have := mul_pos h hr
        rwa [div_mul_cancel₀ _ hr.ne'] at this)
      simp [Set.mem_Ioi, ht, htr]
  have hint_ind : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ g (t / r))) := by
    rw [← hind]
    exact (integrable_indicator_iff measurableSet_Ioi |>.mpr hg).comp_div hr.ne'
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp hint_ind, ?_⟩
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi, ← hind,
    MeasureTheory.Measure.integral_comp_div _ r, abs_of_pos hr]

lemma integrableOn_Ioi_zpow_kappaE_scaled {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {r : ℝ} (hr : 0 < r) (l : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℝ) ^ ((l : ℤ) - 1) *
        (kappaE q (((t / r : ℝ) : ℂ))).re) (Set.Ioi (0 : ℝ)) ∧
      (∫ t in Set.Ioi (0 : ℝ),
          (t : ℝ) ^ ((l : ℤ) - 1) * (kappaE q (((t / r : ℝ) : ℂ))).re) =
        r ^ l * q ^ (-(((l : ℤ) * ((l : ℤ) - 1)) / 2)) := by
  have hbase_c : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ ((l : ℤ) - 1) * kappaE q (u : ℂ))
      (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_zpow_kappa (differentiableOn_kappaE_slitPlane hq0 hq1)
      (kappaE_superpoly_bound hq0 hq1 (by positivity) (by linarith [Real.pi_pos]) ((l : ℤ) - 1))
  have hbase_re : IntegrableOn
      (fun u : ℝ ↦ (u : ℝ) ^ ((l : ℤ) - 1) * (kappaE q (u : ℂ)).re) (Set.Ioi (0 : ℝ)) := by
    refine hbase_c.re.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    change ((u : ℂ) ^ ((l : ℤ) - 1) * kappaE q (u : ℂ)).re = _
    rw [← Complex.ofReal_zpow, Complex.re_ofReal_mul]
  have hmom_re : (∫ u in Set.Ioi (0 : ℝ),
      (u : ℝ) ^ ((l : ℤ) - 1) * (kappaE q (u : ℂ)).re) =
      q ^ (-(((l : ℤ) * ((l : ℤ) - 1)) / 2)) := by
    have hmom := integral_kappaE_moment hq0 hq1 (l : ℂ)
    have hre := congrArg Complex.re hmom
    have hint_re : (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ ((l : ℤ) - 1) * kappaE q (u : ℂ)).re =
        ∫ u in Set.Ioi (0 : ℝ), (u : ℝ) ^ ((l : ℤ) - 1) * (kappaE q (u : ℂ)).re := by
      change RCLike.re (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ ((l : ℤ) - 1) * kappaE q (u : ℂ)) = _
      rw [← integral_re hbase_c]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      change ((u : ℂ) ^ ((l : ℤ) - 1) * kappaE q (u : ℂ)).re = _
      rw [← Complex.ofReal_zpow, Complex.re_ofReal_mul]
    have hlhs_eq : (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ ((l : ℤ) - 1) * kappaE q (u : ℂ)) =
        ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ ((l : ℂ) - 1) * kappaE q (u : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      have hc : (u : ℂ) ^ ((l : ℂ) - 1) = (u : ℂ) ^ ((l : ℤ) - 1) := by
        rw [← Complex.cpow_intCast (u : ℂ) ((l : ℤ) - 1)]
        push_cast; rfl
      rw [hc]
    have hrhs_c : (q : ℂ) ^ (-((l : ℂ) * ((l : ℂ) - 1) / 2)) =
        ((q ^ (-(((l : ℤ) * ((l : ℤ) - 1)) / 2)) : ℝ) : ℂ) := by
      have heven : (2 : ℤ) ∣ (l : ℤ) * ((l : ℤ) - 1) := Int.even_mul_pred_self (l : ℤ) |>.two_dvd
      obtain ⟨k, hk⟩ := heven
      have hk1 : ((l : ℤ) * ((l : ℤ) - 1) / 2 : ℤ) = k := by omega
      have hk2 : (l : ℂ) * ((l : ℂ) - 1) / 2 = (k : ℂ) := by
        have hkc : (l : ℂ) * ((l : ℂ) - 1) = 2 * (k : ℂ) := by exact_mod_cast hk
        rw [hkc]; ring
      rw [hk1, hk2, show -(k : ℂ) = ((-k : ℤ) : ℂ) by push_cast; rfl,
        Complex.cpow_intCast, Complex.ofReal_zpow]
    rw [← hlhs_eq] at hre
    rw [hint_re, hrhs_c, Complex.ofReal_re] at hre
    exact hre
  obtain ⟨hcomp_int, hcomp_val⟩ := integrableOn_Ioi_comp_div hbase_re hr
  have heq : Set.EqOn
      (fun t : ℝ ↦ (t : ℝ) ^ ((l : ℤ) - 1) * (kappaE q (((t / r : ℝ) : ℂ))).re)
      (fun t : ℝ ↦ r ^ ((l : ℤ) - 1) *
        ((t / r) ^ ((l : ℤ) - 1) * (kappaE q (((t / r : ℝ) : ℂ))).re))
      (Set.Ioi (0 : ℝ)) := fun t _ ↦ by
    dsimp only
    rw [div_zpow, ← mul_assoc, mul_div_cancel₀ _ (zpow_ne_zero _ hr.ne')]
  have hcm : IntegrableOn (fun t : ℝ ↦ r ^ ((l : ℤ) - 1) *
      ((t / r) ^ ((l : ℤ) - 1) * (kappaE q (((t / r : ℝ) : ℂ))).re)) (Set.Ioi (0 : ℝ)) :=
    hcomp_int.const_mul (r ^ ((l : ℤ) - 1))
  have hint_sc : IntegrableOn (fun t : ℝ ↦ (t : ℝ) ^ ((l : ℤ) - 1) *
      (kappaE q (((t / r : ℝ) : ℂ))).re) (Set.Ioi (0 : ℝ)) :=
    hcm.congr_fun heq.symm measurableSet_Ioi
  refine ⟨hint_sc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul,
    hcomp_val, smul_eq_mul, hmom_re]
  rw [← mul_assoc, mul_comm (r ^ ((l : ℤ) - 1)) r, ← zpow_one_add₀ hr.ne',
    show (1 : ℤ) + ((l : ℤ) - 1) = (l : ℤ) by ring, zpow_natCast]

lemma qExp_l_sub_three_helper (l : ℕ) :
    (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1 : ℤ) - ((l : ℤ) * ((l : ℤ) - 1)) / 2 + 1 =
      -(l : ℤ) := by
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self (l : ℤ)
  have h1 : (l : ℤ) * ((l : ℤ) - 1) / 2 = k := by omega
  have h2 : (l : ℤ) * ((l : ℤ) - 3) = 2 * (k - l) := by linarith
  have h3 : (l : ℤ) * ((l : ℤ) - 3) / 2 = k - l := by omega
  omega

lemma qExp_scale_vHyper_helper (l m : ℕ) (hm : m ≤ l) :
    (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1 : ℤ) + (-((m : ℤ) + 1)) * ((l : ℤ) - 1) =
      (-((m : ℤ) ^ 2) - (((l - m : ℕ) : ℤ) - 1) * (m : ℤ)) +
        (((l : ℤ) * ((l : ℤ) - 5)) / 2) := by
  have hsub : (((l - m : ℕ) : ℤ)) = (l : ℤ) - (m : ℤ) := by omega
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self (l : ℤ)
  have h3 : (l : ℤ) * ((l : ℤ) - 3) = 2 * (k - l) := by linarith
  have h5 : (l : ℤ) * ((l : ℤ) - 5) = 2 * (k - 2 * l) := by linarith
  have hd3 : (l : ℤ) * ((l : ℤ) - 3) / 2 = k - l := by omega
  have hd5 : (l : ℤ) * ((l : ℤ) - 5) / 2 = k - 2 * l := by omega
  rw [hsub, hd3, hd5]; ring

private lemma ySol_kappa_eq_tsum_vHyper {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_rad : ‖z‖ < q / D)
    {κ : ℂ → ℂ} (hκ_diff : DifferentiableOn ℂ κ Complex.slitPlane)
    (Cκ : ℝ) (hCκ : 0 ≤ Cκ)
    (hκ_z_bd : ∀ t : ℝ, 0 < t → ‖κ ((t : ℂ) / z)‖ ≤ Cκ * (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re)
    (v : ℕ → ℂ → ℂ)
    (hv_def : ∀ n w, v n w = (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
      ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ ((n : ℤ) - 1) * κ ((t : ℂ) / ((q : ℂ) * w)) / (1 + (t : ℂ)))
    (hv_mul : ∀ n m : ℕ, ∀ {w : ℂ}, w ∈ Complex.slitPlane →
      w ^ m * v n w =
        (q : ℂ) ^ (-((m : ℤ) ^ 2) - ((n : ℤ) - 1) * (m : ℤ)) * v (n + m) (w * (q : ℂ) ^ m)) :
    (∫ t in Set.Ioi (0 : ℝ), qBorelMerom (q : ℂ) a b (t : ℂ) * κ ((t : ℂ) / z) / (t : ℂ)) =
      ∑' l : ℕ, ∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (l - m) z := by
  have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero_e hq0
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let f : ℕ → ℝ → ℂ := fun l t ↦
    ((t : ℂ) ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
      ∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
          ((t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))) *
      κ ((t : ℂ) / z) / (t : ℂ)
  have hterm_hasSum : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun l : ℕ ↦ f l t) (qBorelMerom (q : ℂ) a b (t : ℂ) * κ ((t : ℂ) / z) / (t : ℂ)) :=
    fun t ht ↦ by
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have hsep : ∀ m : ℕ, (1 : ℝ) ≤ ‖(t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ))‖ := fun m ↦ by
        have hqm_ge : (1 : ℝ) ≤ q ^ (-(m + 1 : ℤ)) := by
          rw [show -((m : ℤ) + 1) = -(((m + 1 : ℕ) : ℤ)) by push_cast; rfl, zpow_neg,
            zpow_natCast]
          exact one_le_inv_iff₀.mpr ⟨pow_pos hq0 _, pow_le_one₀ hq0.le hq1.le⟩
        have hsum_pos : (0 : ℝ) ≤ t + q ^ (-(m + 1 : ℤ)) := by positivity
        have hnorm : ‖(t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ))‖ = t + q ^ (-(m + 1 : ℤ)) := by
          rw [← Complex.ofReal_zpow, ← Complex.ofReal_add, Complex.norm_real,
            Real.norm_of_nonneg hsum_pos]
        rw [hnorm]; linarith
      have hs := (summable_norm_qBorelMerom hq0 hq1 hM hD.le one_pos hsum hsep).of_norm
      rw [qBorelMerom_def]
      exact ((hs.hasSum.mul_right (κ ((t : ℂ) / z))).div_const (t : ℂ))
  have hcongr_lhs :
      (∫ t in Set.Ioi (0 : ℝ), qBorelMerom (q : ℂ) a b (t : ℂ) * κ ((t : ℂ) / z) / (t : ℂ)) =
        ∫ t in Set.Ioi (0 : ℝ), ∑' l : ℕ, f l t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    exact (hterm_hasSum t ht).tsum_eq.symm
  have hmeas_f : ∀ l : ℕ, AEStronglyMeasurable (f l) (volume.restrict (Set.Ioi 0)) := fun l ↦ by
    have hcont : ContinuousOn (f l) (Set.Ioi 0) := by
      intro t ht
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      have htz : (t : ℂ) / z ∈ Complex.slitPlane := slitPlane_ofReal_div_mem ht_pos hz
      have hd_kap : DifferentiableAt ℂ (fun x : ℂ ↦ κ (x / z)) (t : ℂ) :=
        ((hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds htz)).comp (t : ℂ)
          (differentiableAt_fun_id.div_const z))
      have hd_sum : DifferentiableAt ℂ (fun x : ℂ ↦ ∑ m ∈ Finset.range (l + 1),
          dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
            (x + (q : ℂ) ^ (-(m + 1 : ℤ)))) (t : ℂ) := by
        refine DifferentiableAt.fun_sum fun m _ ↦ ?_
        have hden_ne : (t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)) ≠ 0 := by
          have hpos : 0 < t + q ^ (-(m + 1 : ℤ)) := by positivity
          rw [← Complex.ofReal_zpow, ← Complex.ofReal_add]
          exact Complex.ofReal_ne_zero.mpr hpos.ne'
        exact (differentiableAt_const _).div (differentiableAt_fun_id.add_const _) hden_ne
      have hd_num : DifferentiableAt ℂ (fun x : ℂ ↦
          (x ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
            ∑ m ∈ Finset.range (l + 1),
              dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
                (x + (q : ℂ) ^ (-(m + 1 : ℤ)))) * κ (x / z)) (t : ℂ) :=
        (((differentiableAt_fun_id.pow l).mul_const _).mul hd_sum).mul hd_kap
      exact (hd_num.div differentiableAt_fun_id ht0).continuousAt.comp_continuousWithinAt
        Complex.continuous_ofReal.continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hterm_le : ∀ (l : ℕ) {t : ℝ}, 0 < t →
      ‖f l t‖ ≤ (Cκ * M * D ^ l * q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2)) *
        (t ^ ((l : ℤ) - 1) * (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re) := fun l t ht ↦ by
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hsum_bd : ‖∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
          ((t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))‖ ≤ M * D ^ l * q := by
      calc ‖∑ m ∈ Finset.range (l + 1), _‖
          ≤ ∑ m ∈ Finset.range (l + 1),
              ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
                ((t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range (l + 1),
              ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ * q := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [norm_div, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hnorm_den : ‖(t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ))‖ = t + q ^ (-(m + 1 : ℤ)) := by
              rw [← Complex.ofReal_zpow, ← Complex.ofReal_add, Complex.norm_real,
                Real.norm_of_nonneg (by positivity)]
            have hqinv : q⁻¹ ≤ t + q ^ (-(m + 1 : ℤ)) := by
              have hq1_le : q ^ (m + 1) ≤ q := by
                simpa using pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_left 1 m)
              have hle : q⁻¹ ≤ q ^ (-(m + 1 : ℤ)) := by
                rw [show -((m : ℤ) + 1) = -(((m + 1 : ℕ) : ℤ)) by push_cast; rfl, zpow_neg,
                  zpow_natCast]
                exact inv_anti₀ (pow_pos hq0 _) hq1_le
              linarith
            rw [hnorm_den]
            exact (inv_anti₀ (inv_pos.mpr hq0) hqinv).trans_eq (inv_inv q)
        _ = (∑ m ∈ Finset.range (l + 1),
              ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖) * q :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (M * D ^ l) * q := mul_le_mul_of_nonneg_right (hsum l) hq0.le
    have hre_nn : 0 ≤ (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re :=
      (kappaE_ofReal_pos_re_nonneg hq0 hq1 (div_pos ht hzn)).1
    have ht_pow : ‖(t : ℂ) ^ l‖ / ‖(t : ℂ)‖ = t ^ ((l : ℤ) - 1) := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
        ← zpow_natCast t l, div_eq_mul_inv, ← zpow_sub_one₀ ht.ne']
    have hq_norm : ‖(q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1)‖ =
        q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * q⁻¹ := by
      rw [zpow_sub_one₀ hq_ne, norm_mul, norm_inv, norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg hq0.le]
    dsimp only [f]
    rw [norm_div, norm_mul, norm_mul, norm_mul, hq_norm]
    calc ‖(t : ℂ) ^ l‖ * (q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * q⁻¹) *
          ‖∑ m ∈ Finset.range (l + 1), _‖ * ‖κ ((t : ℂ) / z)‖ / ‖(t : ℂ)‖
        = (‖(t : ℂ) ^ l‖ / ‖(t : ℂ)‖) * (q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * q⁻¹) *
            ‖∑ m ∈ Finset.range (l + 1), _‖ * ‖κ ((t : ℂ) / z)‖ := by ring
      _ ≤ t ^ ((l : ℤ) - 1) * (q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * q⁻¹) *
            (M * D ^ l * q) * (Cκ * (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re) := by
          rw [ht_pow]
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsum_bd (by positivity)) (hκ_z_bd t ht)
            (norm_nonneg _) (by positivity)
      _ = (Cκ * M * D ^ l * q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2)) *
            (t ^ ((l : ℤ) - 1) * (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re) := by
          field_simp [hq0.ne']
  have hl_int_norm : ∀ l : ℕ,
      (∫⁻ t in Set.Ioi (0 : ℝ), ‖f l t‖ₑ) ≤
        ENNReal.ofReal (Cκ * M * (D * ‖z‖ / q) ^ l) := fun l ↦ by
    obtain ⟨hker_int, hker_val⟩ := integrableOn_Ioi_zpow_kappaE_scaled hq0 hq1 hzn l
    let c_l : ℝ := Cκ * M * D ^ l * q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2)
    have hmaj_int : IntegrableOn
        (fun t : ℝ ↦ c_l * (t ^ ((l : ℤ) - 1) * (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re))
        (Set.Ioi (0 : ℝ)) :=
      hker_int.const_mul c_l
    have hf_int : IntegrableOn (f l) (Set.Ioi (0 : ℝ)) :=
      hmaj_int.mono' (hmeas_f l) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        exact hterm_le l (Set.mem_Ioi.mp ht))
    have hnorm_le : (∫ t in Set.Ioi (0 : ℝ), ‖f l t‖) ≤
        ∫ t in Set.Ioi (0 : ℝ), c_l * (t ^ ((l : ℤ) - 1) * (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re) :=
      MeasureTheory.setIntegral_mono_on hf_int.norm hmaj_int measurableSet_Ioi fun t ht ↦
        hterm_le l (Set.mem_Ioi.mp ht)
    have hrhs_eq : (∫ t in Set.Ioi (0 : ℝ),
        c_l * (t ^ ((l : ℤ) - 1) * (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re)) =
        Cκ * M * (D * ‖z‖ / q) ^ l := by
      rw [MeasureTheory.integral_const_mul, hker_val]
      dsimp only [c_l]
      have hq_exp : q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) *
          q ^ (-(((l : ℤ) * ((l : ℤ) - 1)) / 2)) = q ^ (-(l : ℤ)) := by
        rw [← zpow_add₀ hq0.ne']
        congr 1
        have h := qExp_l_sub_three_helper l
        omega
      rw [show (Cκ * M * D ^ l * q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2)) *
            (‖z‖ ^ l * q ^ (-(((l : ℤ) * ((l : ℤ) - 1)) / 2))) =
          Cκ * M * (D ^ l * ‖z‖ ^ l * (q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) *
            q ^ (-(((l : ℤ) * ((l : ℤ) - 1)) / 2)))) by ring,
        hq_exp, zpow_neg, zpow_natCast, div_pow, mul_pow]
      ring
    rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hf_int]
    exact ENNReal.ofReal_le_ofReal (hnorm_le.trans_eq hrhs_eq)
  have htsum_ne_top : (∑' l : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f l t‖ₑ) ≠ ⊤ := by
    have hDzq : D * ‖z‖ / q < 1 := (div_lt_one hq0).mpr (by
      calc D * ‖z‖ < D * (q / D) := mul_lt_mul_of_pos_left hz_rad hD
        _ = q := mul_div_cancel₀ q hD.ne')
    have hs_geom : Summable fun l : ℕ ↦ Cκ * M * (D * ‖z‖ / q) ^ l :=
      (summable_geometric_of_lt_one (by positivity) hDzq).mul_left (Cκ * M)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hl_int_norm)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by positivity) hs_geom]
    exact ENNReal.ofReal_ne_top
  have hint_tsum := MeasureTheory.integral_tsum hmeas_f htsum_ne_top
  rw [hcongr_lhs, hint_tsum]
  refine tsum_congr fun l ↦ ?_
  have hg_int : ∀ m ∈ Finset.range (l + 1), IntegrableOn (fun t : ℝ ↦
      (t : ℂ) ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
        (dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
          ((t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))) *
        κ ((t : ℂ) / z) / (t : ℂ)) (Set.Ioi (0 : ℝ)) := by
    intro m _
    obtain ⟨hker_int, _⟩ := integrableOn_Ioi_zpow_kappaE_scaled hq0 hq1 hzn l
    let d_m : ℝ := ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ *
      Cκ * q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2)
    have hmaj : IntegrableOn
        (fun t : ℝ ↦ d_m * (t ^ ((l : ℤ) - 1) * (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re))
        (Set.Ioi (0 : ℝ)) :=
      hker_int.const_mul d_m
    have hmeas_m : AEStronglyMeasurable (fun t : ℝ ↦
        (t : ℂ) ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
          (dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
            ((t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))) *
          κ ((t : ℂ) / z) / (t : ℂ)) (volume.restrict (Set.Ioi 0)) := by
      have hcont : ContinuousOn (fun t : ℝ ↦
          (t : ℂ) ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
            (dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
              ((t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))) *
            κ ((t : ℂ) / z) / (t : ℂ)) (Set.Ioi 0) := by
        intro t ht
        have ht_pos : 0 < t := Set.mem_Ioi.mp ht
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
        have htz : (t : ℂ) / z ∈ Complex.slitPlane := slitPlane_ofReal_div_mem ht_pos hz
        have hden_ne : (t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)) ≠ 0 := by
          have hpos : 0 < t + q ^ (-(m + 1 : ℤ)) := by positivity
          rw [← Complex.ofReal_zpow, ← Complex.ofReal_add]
          exact Complex.ofReal_ne_zero.mpr hpos.ne'
        have hd_kap : DifferentiableAt ℂ (fun x : ℂ ↦ κ (x / z)) (t : ℂ) :=
          ((hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds htz)).comp (t : ℂ)
            (differentiableAt_fun_id.div_const z))
        have hd_frac : DifferentiableAt ℂ (fun x : ℂ ↦
            dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
              (x + (q : ℂ) ^ (-(m + 1 : ℤ)))) (t : ℂ) :=
          (differentiableAt_const _).div (differentiableAt_fun_id.add_const _) hden_ne
        have hd_num : DifferentiableAt ℂ (fun x : ℂ ↦
            x ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
              (dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
                (x + (q : ℂ) ^ (-(m + 1 : ℤ)))) * κ (x / z)) (t : ℂ) :=
          (((differentiableAt_fun_id.pow l).mul_const _).mul hd_frac).mul hd_kap
        exact (hd_num.div differentiableAt_fun_id ht0).continuousAt.comp_continuousWithinAt
          Complex.continuous_ofReal.continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    refine hmaj.mono' hmeas_m (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hre_nn : 0 ≤ (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re :=
      (kappaE_ofReal_pos_re_nonneg hq0 hq1 (div_pos ht_pos hzn)).1
    have ht_pow : ‖(t : ℂ) ^ l‖ / ‖(t : ℂ)‖ = t ^ ((l : ℤ) - 1) := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
        ← zpow_natCast t l, div_eq_mul_inv, ← zpow_sub_one₀ ht_pos.ne']
    have hq_norm : ‖(q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1)‖ =
        q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * q⁻¹ := by
      rw [zpow_sub_one₀ hq_ne, norm_mul, norm_inv, norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg hq0.le]
    have hden_inv : ‖(t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ))‖⁻¹ ≤ q := by
      have hnorm_den : ‖(t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ))‖ = t + q ^ (-(m + 1 : ℤ)) := by
        rw [← Complex.ofReal_zpow, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have hq1_le : q ^ (m + 1) ≤ q := by
        simpa using pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_left 1 m)
      have hqinv : q⁻¹ ≤ t + q ^ (-(m + 1 : ℤ)) := by
        have hle : q⁻¹ ≤ q ^ (-(m + 1 : ℤ)) := by
          rw [show -((m : ℤ) + 1) = -(((m + 1 : ℕ) : ℤ)) by push_cast; rfl, zpow_neg,
            zpow_natCast]
          exact inv_anti₀ (pow_pos hq0 _) hq1_le
        linarith
      rw [hnorm_den]; exact (inv_anti₀ (inv_pos.mpr hq0) hqinv).trans_eq (inv_inv q)
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_div, hq_norm, div_eq_mul_inv]
    calc ‖(t : ℂ) ^ l‖ * (q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * q⁻¹) *
          (‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ *
            ‖(t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ))‖⁻¹) * ‖κ ((t : ℂ) / z)‖ * ‖(t : ℂ)‖⁻¹
        = (‖(t : ℂ) ^ l‖ / ‖(t : ℂ)‖) * (q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * q⁻¹) *
            (‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ *
              ‖(t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ))‖⁻¹) * ‖κ ((t : ℂ) / z)‖ := by
          rw [div_eq_mul_inv]; ring
      _ ≤ t ^ ((l : ℤ) - 1) * (q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2) * q⁻¹) *
            (‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ * q) *
            (Cκ * (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re) := by
          rw [ht_pow]
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hden_inv (norm_nonneg _)) (by positivity))
            (hκ_z_bd t ht_pos) (norm_nonneg _) (by positivity)
      _ = d_m * (t ^ ((l : ℤ) - 1) * (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re) := by
          dsimp only [d_m]; field_simp [hq0.ne']
  have hf_sum_eq : (fun t : ℝ ↦ f l t) = fun t : ℝ ↦ ∑ m ∈ Finset.range (l + 1),
      (t : ℂ) ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
        (dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
          ((t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))) *
        κ ((t : ℂ) / z) / (t : ℂ) := by
    ext t
    dsimp only [f]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [hf_sum_eq, MeasureTheory.integral_finsetSum _ hg_int]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hconst : (∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
        (dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
          ((t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))) *
        κ ((t : ℂ) / z) / (t : ℂ)) =
      (dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
        (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1)) *
      ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ ((l : ℤ) - 1) * κ ((t : ℂ) / z) / ((t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ))) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
    have htp : (t : ℂ) ^ l / (t : ℂ) = (t : ℂ) ^ ((l : ℤ) - 1) := by
      rw [← zpow_natCast (t : ℂ) l, div_eq_mul_inv, ← zpow_sub_one₀ ht0]
    calc (t : ℂ) ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
          (dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) /
            ((t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))) *
          κ ((t : ℂ) / z) / (t : ℂ)
        = (dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
            (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1)) *
            (((t : ℂ) ^ l / (t : ℂ)) * κ ((t : ℂ) / z) /
              ((t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))) := by ring
      _ = _ := by rw [htp]
  have hr_pos : 0 < q ^ (-(m + 1 : ℤ)) := zpow_pos hq0 _
  have hsub_int : (∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ ((l : ℤ) - 1) * κ ((t : ℂ) / z) / ((t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))) =
      (q : ℂ) ^ ((-(m + 1 : ℤ)) * ((l : ℤ) - 1)) *
        ∫ τ in Set.Ioi (0 : ℝ),
          (τ : ℂ) ^ ((l : ℤ) - 1) * κ ((τ : ℂ) / ((q : ℂ) * (z * (q : ℂ) ^ m))) /
            (1 + (τ : ℂ)) := by
    let f0 : ℝ → ℂ := fun t ↦
      (t : ℂ) ^ ((l : ℤ) - 1) * κ ((t : ℂ) / z) / ((t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))
    have hf0_int : IntegrableOn f0 (Set.Ioi (0 : ℝ)) := by
      obtain ⟨hker_int, _⟩ := integrableOn_Ioi_zpow_kappaE_scaled hq0 hq1 hzn l
      let c_0 : ℝ := Cκ * q
      have hmaj : IntegrableOn
          (fun t : ℝ ↦ c_0 * (t ^ ((l : ℤ) - 1) * (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re))
          (Set.Ioi (0 : ℝ)) := hker_int.const_mul c_0
      have hmeas0 : AEStronglyMeasurable f0 (volume.restrict (Set.Ioi 0)) := by
        have hcont : ContinuousOn f0 (Set.Ioi 0) := by
          intro t ht
          have ht_pos : 0 < t := Set.mem_Ioi.mp ht
          have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
          have htz : (t : ℂ) / z ∈ Complex.slitPlane := slitPlane_ofReal_div_mem ht_pos hz
          have hden_ne : (t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)) ≠ 0 := by
            have hpos : 0 < t + q ^ (-(m + 1 : ℤ)) := by positivity
            rw [← Complex.ofReal_zpow, ← Complex.ofReal_add]
            exact Complex.ofReal_ne_zero.mpr hpos.ne'
          have hd_pow : DifferentiableAt ℂ (fun x : ℂ ↦ x ^ ((l : ℤ) - 1)) (t : ℂ) :=
            differentiableAt_fun_id.zpow (Or.inl ht0)
          have hd_kap : DifferentiableAt ℂ (fun x : ℂ ↦ κ (x / z)) (t : ℂ) :=
            ((hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds htz)).comp (t : ℂ)
              (differentiableAt_fun_id.div_const z))
          exact (((hd_pow.mul hd_kap).div (differentiableAt_fun_id.add_const _)
            hden_ne).continuousAt).comp_continuousWithinAt
              Complex.continuous_ofReal.continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      refine hmaj.mono' hmeas0 (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have hden_inv : ‖(t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ))‖⁻¹ ≤ q := by
        have hnorm_den : ‖(t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ))‖ = t + q ^ (-(m + 1 : ℤ)) := by
          rw [← Complex.ofReal_zpow, ← Complex.ofReal_add, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        have hq1_le : q ^ (m + 1) ≤ q := by
          simpa using pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_left 1 m)
        have hqinv : q⁻¹ ≤ t + q ^ (-(m + 1 : ℤ)) := by
          have hle : q⁻¹ ≤ q ^ (-(m + 1 : ℤ)) := by
            rw [show -((m : ℤ) + 1) = -(((m + 1 : ℕ) : ℤ)) by push_cast; rfl, zpow_neg,
              zpow_natCast]
            exact inv_anti₀ (pow_pos hq0 _) hq1_le
          linarith
        rw [hnorm_den]; exact (inv_anti₀ (inv_pos.mpr hq0) hqinv).trans_eq (inv_inv q)
      dsimp only [f0]
      rw [norm_div, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
        div_eq_mul_inv]
      calc t ^ ((l : ℤ) - 1) * ‖κ ((t : ℂ) / z)‖ * ‖(t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ))‖⁻¹
          ≤ t ^ ((l : ℤ) - 1) * (Cκ * (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re) * q := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hκ_z_bd t ht_pos)
              (zpow_nonneg ht_pos.le _)) hden_inv (inv_nonneg.mpr (norm_nonneg _))
              (mul_nonneg (zpow_nonneg ht_pos.le _)
                (mul_nonneg hCκ (kappaE_ofReal_pos_re_nonneg hq0 hq1 (div_pos ht_pos hzn)).1))
        _ = c_0 * (t ^ ((l : ℤ) - 1) * (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re) := by
            dsimp only [c_0]; ring
    obtain ⟨_, hcomp_val⟩ := integrableOn_Ioi_comp_div hf0_int (pow_pos hq0 (m + 1))
    have hcomp_eq : (∫ τ in Set.Ioi (0 : ℝ), f0 (τ / q ^ (m + 1))) =
        (q : ℂ) ^ (-((m + 1 : ℤ) * ((l : ℤ) - 1)) + (m + 1 : ℤ)) *
          ∫ τ in Set.Ioi (0 : ℝ),
            (τ : ℂ) ^ ((l : ℤ) - 1) * κ ((τ : ℂ) / ((q : ℂ) * (z * (q : ℂ) ^ m))) /
              (1 + (τ : ℂ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      have hτ_pos : 0 < τ := Set.mem_Ioi.mp hτ
      have hτ0 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
      have hqm1_ne : (q : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ hq_ne
      have hdiv_arg : ((τ / q ^ (m + 1) : ℝ) : ℂ) / z =
          (τ : ℂ) / ((q : ℂ) * (z * (q : ℂ) ^ m)) := by
        push_cast; rw [pow_succ']; field_simp [hq_ne, hz0]
      have hdiv_pow : ((τ / q ^ (m + 1) : ℝ) : ℂ) ^ ((l : ℤ) - 1) =
          (q : ℂ) ^ (-((m + 1 : ℤ) * ((l : ℤ) - 1))) * (τ : ℂ) ^ ((l : ℤ) - 1) := by
        push_cast
        rw [div_zpow, div_eq_mul_inv, ← zpow_natCast (q : ℂ) (m + 1), ← zpow_mul,
          ← zpow_neg, Nat.cast_add, Nat.cast_one, mul_comm]
      have hdiv_den : ((τ / q ^ (m + 1) : ℝ) : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)) =
          (q : ℂ) ^ (-(m + 1 : ℤ)) * (1 + (τ : ℂ)) := by
        push_cast
        rw [div_eq_mul_inv, ← zpow_natCast (q : ℂ) (m + 1), ← zpow_neg, Nat.cast_add,
          Nat.cast_one]
        ring
      dsimp only [f0]
      rw [hdiv_arg, hdiv_pow, hdiv_den]
      have hq_exp : (q : ℂ) ^ (-((m + 1 : ℤ) * ((l : ℤ) - 1))) / (q : ℂ) ^ (-(m + 1 : ℤ)) =
          (q : ℂ) ^ (-((m + 1 : ℤ) * ((l : ℤ) - 1)) + (m + 1 : ℤ)) := by
        rw [div_eq_mul_inv, ← zpow_neg, neg_neg, ← zpow_add₀ hq_ne]
      calc (q : ℂ) ^ (-((m + 1 : ℤ) * ((l : ℤ) - 1))) * (τ : ℂ) ^ ((l : ℤ) - 1) *
              κ ((τ : ℂ) / ((q : ℂ) * (z * (q : ℂ) ^ m))) /
              ((q : ℂ) ^ (-(m + 1 : ℤ)) * (1 + (τ : ℂ)))
          = ((q : ℂ) ^ (-((m + 1 : ℤ) * ((l : ℤ) - 1))) / (q : ℂ) ^ (-(m + 1 : ℤ))) *
              ((τ : ℂ) ^ ((l : ℤ) - 1) * κ ((τ : ℂ) / ((q : ℂ) * (z * (q : ℂ) ^ m))) /
                (1 + (τ : ℂ))) := by
            rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = _ := by rw [hq_exp]
    have hsmul : (q ^ (m + 1) : ℝ) • ∫ t in Set.Ioi (0 : ℝ), f0 t =
        (q : ℂ) ^ ((m + 1 : ℤ)) * ∫ t in Set.Ioi (0 : ℝ), f0 t := by
      rw [Complex.real_smul, Complex.ofReal_pow, ← zpow_natCast (q : ℂ) (m + 1)]
      push_cast; rfl
    rw [hsmul, hcomp_eq] at hcomp_val
    have hmul_inv := congrArg ((q : ℂ) ^ (-((m + 1 : ℤ))) * ·) hcomp_val
    simp only [← mul_assoc] at hmul_inv
    rw [← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne,
      show -((m : ℤ) + 1) + ((m : ℤ) + 1) = 0 by ring, zpow_zero, one_mul,
      show -((m : ℤ) + 1) + (-(((m : ℤ) + 1) * ((l : ℤ) - 1)) + ((m : ℤ) + 1)) =
        (-((m : ℤ) + 1)) * ((l : ℤ) - 1) by ring] at hmul_inv
    simpa [f0, mul_assoc] using hmul_inv.symm
  rw [hconst, hsub_int]
  have hmul_v := hv_mul (l - m) m hz
  rw [Nat.sub_add_cancel hm_le] at hmul_v
  have hqm_eq : (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
      (q : ℂ) ^ ((-(m + 1 : ℤ)) * ((l : ℤ) - 1)) =
      (q : ℂ) ^ (-((m : ℤ) ^ 2) - (((l - m : ℕ) : ℤ) - 1) * (m : ℤ)) *
        (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) := by
    rw [← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
    congr 1
    exact qExp_scale_vHyper_helper l m hm_le
  calc (dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
          (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1)) *
        ((q : ℂ) ^ ((-(m + 1 : ℤ)) * ((l : ℤ) - 1)) *
          ∫ τ in Set.Ioi (0 : ℝ),
            (τ : ℂ) ^ ((l : ℤ) - 1) * κ ((τ : ℂ) / ((q : ℂ) * (z * (q : ℂ) ^ m))) /
              (1 + (τ : ℂ)))
      = dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) *
          ((q : ℂ) ^ (-((m : ℤ) ^ 2) - (((l - m : ℕ) : ℤ) - 1) * (m : ℤ)) *
            ((q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) *
              ∫ τ in Set.Ioi (0 : ℝ),
                (τ : ℂ) ^ ((l : ℤ) - 1) * κ ((τ : ℂ) / ((q : ℂ) * (z * (q : ℂ) ^ m))) /
                  (1 + (τ : ℂ)))) := by
        simp only [mul_assoc]; congr 2; rw [← mul_assoc, hqm_eq, mul_assoc]
    _ = dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * (z ^ m * v (l - m) z) := by
        rw [← hv_def l (z * (q : ℂ) ^ m), ← hmul_v]
    _ = dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (l - m) z := by ring

/-- Exact resummation `\eqref{yvnexpression}` / `\eqref{exactresummation}` for `ySolE`:
for $z \in \mathbb{C} \setminus (-\infty, 0]$ with $\|z\| < q / D$,
$y_E(z) = \sum_{\ell=0}^\infty \sum_{m=0}^\ell d_m \alpha_{\ell-m} z^m v_{\ell-m,E}(z)$. -/
theorem ySolE_eq_tsum_vHyperE {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_rad : ‖z‖ < q / D) :
    ySolE q a b z =
      ∑' l : ℕ, ∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * vHyperE q (l - m) z := by
  have hysol : ySolE q a b z = ∫ t in Set.Ioi (0 : ℝ),
      qBorelMerom (q : ℂ) a b (t : ℂ) * kappaE q ((t : ℂ) / z) / (t : ℂ) := by
    rw [ySolE_def, qLaplaceE_def, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [kappaE_def]; ring
  rw [hysol]
  refine ySol_kappa_eq_tsum_vHyper hq0 hq1 hM hD hsum hz hz_rad
    (differentiableOn_kappaE_slitPlane hq0 hq1)
    (Real.exp (-(z.arg ^ 2) / (2 * Real.log q))) (Real.exp_pos _).le
    (fun t ht ↦ ?_) (vHyperE q) (fun n w ↦ vHyperE_def q n w)
    (fun n m {w} hw ↦ vHyperE_mul_pow hq0 hq1 n m (Complex.slitPlane_ne_zero hw))
  rw [norm_kappaE_div_ofReal_pos hq0 hq1 ht hz]

/-- Exact resummation `\eqref{yvnexpression}` / `\eqref{exactresummation}` for `ySolTheta`:
for $z \in \mathbb{C} \setminus (-\infty, 0]$ with $\|z\| < q / D$,
$y_\theta(z) = \sum_{\ell=0}^\infty \sum_{m=0}^\ell d_m \alpha_{\ell-m} z^m
  v_{\ell-m,\theta}(z)$. -/
theorem ySolTheta_eq_tsum_vHyperTheta {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_rad : ‖z‖ < q / D) :
    ySolTheta q a b z =
      ∑' l : ℕ, ∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m *
          vHyperTheta q (l - m) z := by
  have hysol : ySolTheta q a b z = ∫ t in Set.Ioi (0 : ℝ),
      qBorelMerom (q : ℂ) a b (t : ℂ) * kappaTheta q ((t : ℂ) / z) / (t : ℂ) := by
    rw [ySolTheta_def, qLaplaceTheta_def, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [kappaTheta_def]; ring
  obtain ⟨C_P, hCP_pos, hCP⟩ := inv_qPeriodicP_div_bound_ofReal_pos hq0 hq1 hz
  rw [hysol]
  refine ySol_kappa_eq_tsum_vHyper hq0 hq1 hM hD hsum hz hz_rad
    (differentiableOn_kappaTheta_slitPlane hq0 hq1)
    (C_P * Real.exp (-(z.arg ^ 2) / (2 * Real.log q)))
    (mul_nonneg hCP_pos.le (Real.exp_pos _).le) (fun t ht ↦ ?_) (vHyperTheta q)
    (fun n w ↦ vHyperTheta_def q n w)
    (fun n m {w} hw ↦ vHyperTheta_mul_pow hq0 hq1 n m hw)
  have htz : (t : ℂ) / z ∈ Complex.slitPlane := slitPlane_ofReal_div_mem ht hz
  have hth_ne : qThetaFn (q : ℂ) ((t : ℂ) / z) ≠ 0 :=
    qThetaFn_ne_zero (q_norm_lt_one_e hq0 hq1) (Complex.slitPlane_ne_zero htz)
      (slitPlane_ne_neg_qpow hq0 htz)
  have hke := kappaE_eq_kappaTheta_mul_qPeriodicP hq0 hq1 (Complex.slitPlane_ne_zero htz) hth_ne
  have hp_ne : qPeriodicP q ((t : ℂ) / z) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hke
    exact kappaE_ne_zero hq0 hq1 (Complex.slitPlane_ne_zero htz) hke
  have hkt : kappaTheta q ((t : ℂ) / z) =
      (qPeriodicP q ((t : ℂ) / z))⁻¹ * kappaE q ((t : ℂ) / z) := by
    rw [hke]; field_simp [hp_ne]
  rw [hkt, norm_mul, norm_kappaE_div_ofReal_pos hq0 hq1 ht hz]
  calc ‖(qPeriodicP q ((t : ℂ) / z))⁻¹‖ *
        (Real.exp (-(z.arg ^ 2) / (2 * Real.log q)) *
          (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re)
      ≤ C_P * (Real.exp (-(z.arg ^ 2) / (2 * Real.log q)) *
          (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re) := by
        refine mul_le_mul_of_nonneg_right (hCP t ht) ?_
        exact mul_nonneg (Real.exp_pos _).le
          (kappaE_ofReal_pos_re_nonneg hq0 hq1 (div_pos ht (norm_pos_iff.mpr
            (Complex.slitPlane_ne_zero hz)))).1
    _ = (C_P * Real.exp (-(z.arg ^ 2) / (2 * Real.log q))) *
          (kappaE q (((t / ‖z‖ : ℝ) : ℂ))).re := by ring

/-- Uniform slit-plane bound on `vHyperTheta`: for any $z \in \mathbb{C} \setminus (-\infty, 0]$,
there exists $C > 0$ such that $\|v_{n,\theta}(z)\| \le C q^{-n} \|z\|^n$ for all $n$. -/
theorem vHyperTheta_bound_slitPlane {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, ‖vHyperTheta q n z‖ ≤ C * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hq_ne : (q : ℂ) ≠ 0 := q_ne_zero_e hq0
  obtain ⟨C_P, hCP_pos, hCP⟩ :=
    inv_qPeriodicP_div_bound_ofReal_pos hq0 hq1 (slitPlane_mul_qpow_mem hq0 1 hz)
  have hqz_slit : (q : ℂ) * z ∈ Complex.slitPlane := by
    simpa using slitPlane_mul_qpow_mem hq0 1 hz
  have hqz_norm : ‖(q : ℂ) * z‖ = q * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  let C : ℝ := C_P * Real.exp (-(((q : ℂ) * z).arg ^ 2) / (2 * Real.log q))
  refine ⟨C, mul_pos hCP_pos (Real.exp_pos _), fun n ↦ ?_⟩
  rw [vHyperTheta_def, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have hdom_int : IntegrableOn
      (fun t : ℝ ↦ C * (t ^ ((n : ℤ) - 1) * (kappaE q (((t / (q * ‖z‖) : ℝ) : ℂ))).re))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_zpow_kappaE_scaled hq0 hq1 (mul_pos hq0 hzn) n).1.const_mul C
  have h_int_val : (∫ t in Set.Ioi (0 : ℝ),
      C * (t ^ ((n : ℤ) - 1) * (kappaE q (((t / (q * ‖z‖) : ℝ) : ℂ))).re)) =
      C * ((q * ‖z‖) ^ n * q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2))) := by
    rw [MeasureTheory.integral_const_mul,
      (integrableOn_Ioi_zpow_kappaE_scaled hq0 hq1 (mul_pos hq0 hzn) n).2]
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      (t : ℂ) ^ ((n : ℤ) - 1) * kappaTheta q ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ)))
      (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦
        (t : ℂ) ^ ((n : ℤ) - 1) * kappaTheta q ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ)))
        (Set.Ioi 0) := by
      intro t ht
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      have htqz : (t : ℂ) / ((q : ℂ) * z) ∈ Complex.slitPlane :=
        slitPlane_ofReal_div_mem ht_pos hqz_slit
      have hden_ne : 1 + (t : ℂ) ≠ 0 := by
        have h1 : 0 < 1 + t := by linarith
        rw [← Complex.ofReal_one, ← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr h1.ne'
      have hd_pow : DifferentiableAt ℂ (fun x : ℂ ↦ x ^ ((n : ℤ) - 1)) (t : ℂ) :=
        differentiableAt_fun_id.zpow (Or.inl ht0)
      have hd_kap : DifferentiableAt ℂ (fun x : ℂ ↦ kappaTheta q (x / ((q : ℂ) * z))) (t : ℂ) :=
        ((differentiableOn_kappaTheta_slitPlane hq0 hq1).differentiableAt
          (Complex.isOpen_slitPlane.mem_nhds htqz)).comp (t : ℂ)
          (differentiableAt_fun_id.div_const _)
      exact (((hd_pow.mul hd_kap).div (differentiableAt_fun_id.const_add 1)
        hden_ne).continuousAt).comp_continuousWithinAt
          Complex.continuous_ofReal.continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hpt_bd : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖(t : ℂ) ^ ((n : ℤ) - 1) * kappaTheta q ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ))‖ ≤
        C * (t ^ ((n : ℤ) - 1) * (kappaE q (((t / (q * ‖z‖) : ℝ) : ℂ))).re) := by
    intro t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have htqz : (t : ℂ) / ((q : ℂ) * z) ∈ Complex.slitPlane :=
      slitPlane_ofReal_div_mem ht_pos hqz_slit
    have hth_ne : qThetaFn (q : ℂ) ((t : ℂ) / ((q : ℂ) * z)) ≠ 0 :=
      qThetaFn_ne_zero (q_norm_lt_one_e hq0 hq1) (Complex.slitPlane_ne_zero htqz)
        (slitPlane_ne_neg_qpow hq0 htqz)
    have hke := kappaE_eq_kappaTheta_mul_qPeriodicP hq0 hq1
      (Complex.slitPlane_ne_zero htqz) hth_ne
    have hp_ne : qPeriodicP q ((t : ℂ) / ((q : ℂ) * z)) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hke
      exact kappaE_ne_zero hq0 hq1 (Complex.slitPlane_ne_zero htqz) hke
    have hkt : kappaTheta q ((t : ℂ) / ((q : ℂ) * z)) =
        (qPeriodicP q ((t : ℂ) / ((q : ℂ) * z)))⁻¹ * kappaE q ((t : ℂ) / ((q : ℂ) * z)) := by
      rw [hke]; field_simp [hp_ne]
    have h1t : 1 ≤ ‖1 + (t : ℂ)‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have hkt_bd : ‖kappaTheta q ((t : ℂ) / ((q : ℂ) * z))‖ ≤
        C * (kappaE q (((t / (q * ‖z‖) : ℝ) : ℂ))).re := by
      rw [hkt, norm_mul, norm_kappaE_div_ofReal_pos hq0 hq1 ht_pos hqz_slit, hqz_norm]
      have hcp := hCP t ht_pos
      simp only [zpow_one] at hcp
      dsimp only [C]
      refine mul_le_mul hcp le_rfl (mul_nonneg (Real.exp_pos _).le
        (kappaE_ofReal_pos_re_nonneg hq0 hq1 (div_pos ht_pos (mul_pos hq0 hzn))).1)
        hCP_pos.le |>.trans_eq (by ring)
    rw [norm_div, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    calc t ^ ((n : ℤ) - 1) * ‖kappaTheta q ((t : ℂ) / ((q : ℂ) * z))‖ / ‖1 + (t : ℂ)‖
        ≤ t ^ ((n : ℤ) - 1) * ‖kappaTheta q ((t : ℂ) / ((q : ℂ) * z))‖ :=
          div_le_self (by positivity) h1t
      _ ≤ t ^ ((n : ℤ) - 1) * (C * (kappaE q (((t / (q * ‖z‖) : ℝ) : ℂ))).re) :=
          mul_le_mul_of_nonneg_left hkt_bd (zpow_nonneg ht_pos.le _)
      _ = C * (t ^ ((n : ℤ) - 1) * (kappaE q (((t / (q * ‖z‖) : ℝ) : ℂ))).re) := by ring
  have hnorm_int : IntegrableOn (fun t : ℝ ↦
      ‖(t : ℂ) ^ ((n : ℤ) - 1) * kappaTheta q ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ))‖)
      (Set.Ioi (0 : ℝ)) :=
    (hdom_int.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi hpt_bd)).norm
  have h_le := (MeasureTheory.norm_integral_le_integral_norm _).trans
    ((MeasureTheory.setIntegral_mono_on hnorm_int hdom_int measurableSet_Ioi hpt_bd).trans_eq
      h_int_val)
  calc q ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        ‖∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ ((n : ℤ) - 1) * kappaTheta q ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ))‖
      ≤ q ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
          (C * ((q * ‖z‖) ^ n * q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2)))) :=
        mul_le_mul_of_nonneg_left h_le (zpow_nonneg hq0.le _)
    _ = C * (q ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) * q ^ (n : ℤ) *
          q ^ (-(((n : ℤ) * ((n : ℤ) - 1)) / 2))) * ‖z‖ ^ n := by
        rw [mul_pow, zpow_natCast]; ring
    _ = C * q ^ (-(n : ℤ)) * ‖z‖ ^ n := by
        congr 2
        rw [← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']
        congr 1
        obtain ⟨k, hk⟩ := Int.even_mul_pred_self (n : ℤ)
        have h1 : (n : ℤ) * ((n : ℤ) - 1) / 2 = k := by omega
        have h5 : (n : ℤ) * ((n : ℤ) - 5) / 2 = k - 2 * (n : ℤ) := by
          have : (n : ℤ) * ((n : ℤ) - 5) = 2 * (k - 2 * (n : ℤ)) := by linarith
          omega
        omega

lemma ySol_tsum_double_to_uSol_mul {q M D C_v : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) (_hCv : 0 ≤ C_v) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz_rad : ‖z‖ < q / D) (v : ℕ → ℂ → ℂ)
    (hv_bd : ∀ n : ℕ, ‖v n z‖ ≤ C_v * q ^ (-(n : ℤ)) * ‖z‖ ^ n) :
    (∑' l : ℕ, ∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) * z ^ m * v (l - m) z) =
      uSol (q : ℂ) a b z * ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * v n z := by
  have hDz_lt : D * ‖z‖ < 1 := by
    have hq_le : q ≤ 1 := hq1.le
    calc D * ‖z‖ < D * (q / D) := mul_lt_mul_of_pos_left hz_rad hD
      _ = q := mul_div_cancel₀ q hD.ne'
      _ ≤ 1 := hq_le
  have hDzq_lt : D * ‖z‖ / q < 1 := (div_lt_one hq0).mpr (by
    calc D * ‖z‖ < D * (q / D) := mul_lt_mul_of_pos_left hz_rad hD
      _ = q := mul_div_cancel₀ q hD.ne')
  have hs_u : Summable fun m : ℕ ↦ ‖dCoeff (q : ℂ) a b m * z ^ m‖ := by
    refine ((summable_geometric_of_lt_one (by positivity) hDz_lt).mul_left M).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_dCoeff_le_of_sum_bound hD.le hsum m)
      (pow_nonneg (norm_nonneg z) m)
  have hs_v : Summable fun n : ℕ ↦ ‖alphaCoeff (q : ℂ) a b n * v n z‖ := by
    refine ((summable_geometric_of_lt_one (by positivity) hDzq_lt).mul_left
      (C_v * M)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul]
    calc ‖alphaCoeff (q : ℂ) a b n‖ * ‖v n z‖
        ≤ (M * D ^ n) * (C_v * q ^ (-(n : ℤ)) * ‖z‖ ^ n) :=
          mul_le_mul (norm_alphaCoeff_le_of_sum_bound hD.le hsum n) (hv_bd n) (norm_nonneg _)
            (by positivity)
      _ = C_v * M * (D * ‖z‖ / q) ^ n := by
          rw [div_pow, mul_pow, zpow_neg, zpow_natCast]; ring
  rw [uSol_def, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs_u hs_v]
  refine tsum_congr fun l ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- Double-series `vnexpansion` `\eqref{vnexpansion}` for `ySolE`:
for $z \in \mathbb{C} \setminus (-\infty, 0]$ with $\|z\| < q / D$,
$y_E(z) = u(z) \sum_{n=0}^\infty \alpha_n v_{n,E}(z)$. -/
theorem ySolE_eq_uSol_mul_tsum_vHyperE {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_rad : ‖z‖ < q / D) :
    ySolE q a b z = uSol (q : ℂ) a b z * ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * vHyperE q n z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  rw [ySolE_eq_tsum_vHyperE hq0 hq1 hM hD hsum hz hz_rad]
  rcases le_or_gt 0 z.re with hz_re | hz_re
  · exact ySol_tsum_double_to_uSol_mul hq0 hq1 hM hD zero_le_one hsum hz_rad (vHyperE q)
      fun n ↦ by simpa using norm_vHyperE_le_of_re_nonneg hq0 hq1 n hz_re hz0
  · have harg_lt : |z.arg| < Real.pi := by
      rw [Complex.mem_slitPlane_iff_arg] at hz
      exact lt_of_le_of_ne (Complex.abs_arg_le_pi z) fun h ↦ by
        rcases (abs_eq Real.pi_pos.le).mp h with h1 | h1
        · exact hz.1 h1
        · linarith [Complex.neg_pi_lt_arg z]
    have harg_gt : Real.pi / 2 < |z.arg| := by
      by_contra hle
      push Not at hle
      have hcos : 0 ≤ Real.cos z.arg :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩
      have hzre_nn : 0 ≤ z.re := by
        rw [← Complex.norm_mul_cos_arg z]
        exact mul_nonneg (norm_nonneg z) hcos
      linarith
    exact ySol_tsum_double_to_uSol_mul hq0 hq1 hM hD (Real.exp_pos _).le hsum hz_rad (vHyperE q)
      fun n ↦ norm_vHyperE_le_of_sector hq0 hq1 n harg_gt harg_lt

/-- Double-series `vnexpansion` `\eqref{vnexpansion}` for `ySolTheta`:
for $z \in \mathbb{C} \setminus (-\infty, 0]$ with $\|z\| < q / D$,
$y_\theta(z) = u(z) \sum_{n=0}^\infty \alpha_n v_{n,\theta}(z)$. -/
theorem ySolTheta_eq_uSol_mul_tsum_vHyperTheta {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz_rad : ‖z‖ < q / D) :
    ySolTheta q a b z =
      uSol (q : ℂ) a b z * ∑' n : ℕ, alphaCoeff (q : ℂ) a b n * vHyperTheta q n z := by
  obtain ⟨C, hC_pos, hC⟩ := vHyperTheta_bound_slitPlane hq0 hq1 hz
  rw [ySolTheta_eq_tsum_vHyperTheta hq0 hq1 hM hD hsum hz hz_rad]
  exact ySol_tsum_double_to_uSol_mul hq0 hq1 hM hD hC_pos.le hsum hz_rad (vHyperTheta q) hC


end ExactResummations

end Papers.arxiv_2611_12688
