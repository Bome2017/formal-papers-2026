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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2611_12688.CauchyHeine
public import Papers.arxiv_2611_12688.Defs

import PaperLib.Analysis.Asymptotics.SectorCauchy
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2611_12688.AsymptoticSectors
import Papers.arxiv_2611_12688.CoeffBounds
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.HyperterminantsAndStokes
import Papers.arxiv_2611_12688.RemainderAndStokes
import Papers.arxiv_2611_12688.ResummationAndErrorBounds
import Papers.arxiv_2611_12688.StokesMonodromy
import Papers.arxiv_2611_12688.ThetaIdentities
import Papers.arxiv_2611_12688.Wronskian

/-!
# Truncated Cauchy–Heine Remainders and Coefficient Contour Formulas (§9)

This module formalizes the remaining §9 results of `arXiv:2611.12688v1` ("Second-Order Linear
$q$-Difference Equations" by Daniel Meikle and Adri Olde Daalhuis):

* `remainderE_eq_cauchyHeine`, `remainderTheta_eq_cauchyHeine`: truncated Cauchy–Heine remainder
  formulas (`\eqref{truncated}`, `\eqref{RNz}`).
* `cCoeff_eq_cauchyHeine`, `cCoeff_eq_cauchyHeine_neg`, `cCoeff_eq_cauchyHeineTheta`,
  `cCoeff_eq_cauchyHeineTheta_neg`: integral representations `\eqref{cnCH}` for $c_n$ (with the
  corrected minus sign before the $(-t)^{-n-1}$ contour integral), together with
  `cCoeff_cauchyHeine_paper_sign_counterexample` proving the `+` sign in the preprint's
  `\eqref{cnCH}` fails at $n = 0$, $q = 1/2$, $a = b = \delta_0$.
* `cCoeff_asymptotic_prefix`, `cCoeff_tendsto_stokesMult`: late-coefficient asymptotics
  `\eqref{cnasymptotics}` and the limit $\lim_{n \to \infty} c_n = K(q)$ (§1.2).
* `remainder_level0_optimal_bound`, `remainderE_level1_expansion`, and
  `remainder_level1_term_tendsto_zero`: Level 0 optimal truncation bound
  $O(z^{3/2} \exp(\ln^2|z|/(2\ln q)))$ and Level 1 hyperterminant re-expansion
  `\eqref{RNzLevel1}` with $\lim_{N_o \to \infty} d_{N_o} z^{N_o} = 0$.
-/

public section

namespace Papers.arxiv_2611_12688

open Asymptotics Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

/-! ### §9 Truncated Cauchy–Heine Remainders and `\eqref{cnCH}` -/

section TruncatedCauchyHeine

private lemma inv_add_eq_sum_add_rem {z t : ℂ} (ht : t ≠ 0) (hzt : z + t ≠ 0) (N : ℕ) :
    (z + t)⁻¹ =
      (-z) ^ N * t ^ (-(N : ℤ)) / (z + t) +
        ∑ n ∈ Finset.range N, (-z) ^ n * t ^ (-(n : ℤ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, pow_succ (-z), Nat.cast_succ]
    have hstep : (-z) ^ N * t ^ (-(N : ℤ)) / (z + t) =
        (-z) ^ N * (-z) * t ^ (-((N : ℤ) + 1)) / (z + t) +
          (-z) ^ N * t ^ (-(N : ℤ) - 1) := by
      have hexp : t ^ (-((N : ℤ) + 1)) = t ^ (-(N : ℤ)) * t⁻¹ := by
        rw [neg_add, zpow_add₀ ht, zpow_neg_one]
      have hexp2 : t ^ (-(N : ℤ) - 1) = t ^ (-(N : ℤ)) * t⁻¹ := by
        rw [sub_eq_add_neg, zpow_add₀ ht, zpow_neg_one]
      rw [hexp, hexp2]
      field_simp [ht, hzt]
      ring
    rw [hstep]
    ring

private lemma inv_sub_eq_sum_add_rem {z t : ℂ} (ht : t ≠ 0) (htz : t - z ≠ 0) (N : ℕ) :
    (t - z)⁻¹ =
      z ^ N * t ^ (-(N : ℤ)) / (t - z) +
        ∑ n ∈ Finset.range N, z ^ n * t ^ (-(n : ℤ) - 1) := by
  have h := inv_add_eq_sum_add_rem ht
    (by simpa [sub_eq_add_neg, add_comm] using htz : -z + t ≠ 0) N
  simpa [sub_eq_add_neg, add_comm] using h

private lemma integrableOn_Ioo_kappa_uSol_zpow {q M D R : ℝ} (hq0 : 0 < q) (_hq1 : q < 1)
    (hD : 0 < D) (hR_pos : 0 < R) (hR : R < q / D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {κ : ℂ → ℂ} (hκ_cont : ContinuousOn κ Complex.slitPlane)
    (hκ_bd : ∀ k : ℤ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 < x → ‖(x : ℂ) ^ k * κ (x : ℂ)‖ ≤ C)
    (k : ℤ) :
    IntegrableOn
      (fun t : ℝ ↦ κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) * (t : ℂ) ^ k)
      (Set.Ioo (0 : ℝ) R) := by
  have hR_invD : R < 1 / D := lt_trans hR (by
    rw [div_lt_div_iff₀ hD hD]; nlinarith)
  have hu_diff : DifferentiableOn ℂ (uSol (q : ℂ) a b) (Metric.ball 0 (1 / D)) := by
    have hM0 : 0 ≤ M := by
      have h0 := hsum 0
      simpa using (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans h0
    have hd_bd : ∀ m : ℕ, ‖dCoeff (q : ℂ) a b m‖ ≤ M * D ^ m := fun m ↦ by
      have hm := hsum m
      have hterm := Finset.single_le_sum (f := fun j ↦
          ‖dCoeff (q : ℂ) a b j * alphaCoeff (q : ℂ) a b (m - j)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      simpa [Nat.sub_self, alphaCoeff_zero] using hterm.trans hm
    have hu_eq_fn : (fun w ↦ uSol (q : ℂ) a b w) =
        fun w ↦ ∑' n : ℕ, dCoeff (q : ℂ) a b n * w ^ n := funext (uSol_def (q : ℂ) a b)
    change DifferentiableOn ℂ (fun w ↦ uSol (q : ℂ) a b w) (Metric.ball 0 (1 / D))
    rw [hu_eq_fn]
    have han : AnalyticOnNhd ℂ (fun w ↦ ∑' n : ℕ, dCoeff (q : ℂ) a b n * w ^ n)
        (Metric.ball 0 (1 / D)) := by
      simpa [one_div] using analyticOnNhd_of_norm_le_geom hM0 hD hd_bd
    exact han.differentiableOn
  obtain ⟨C_u, hCu, hu_le⟩ : ∃ C_u : ℝ, 0 ≤ C_u ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ R → ‖uSol (q : ℂ) a b (-(t : ℂ))‖ ≤ C_u := by
    have hcont : ContinuousOn (fun t : ℝ ↦ uSol (q : ℂ) a b (-(t : ℂ))) (Set.Icc 0 R) :=
      fun t ht ↦ by
        have ht_ball : -(t : ℂ) ∈ Metric.ball (0 : ℂ) (1 / D) := by
          rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg ht.1]
          exact ht.2.trans_lt hR_invD
        have hda := (hu_diff.differentiableAt (Metric.isOpen_ball.mem_nhds ht_ball)).continuousAt
        exact (hda.comp (continuous_neg.continuousAt : ContinuousAt (fun w : ℂ ↦ -w) (t : ℂ))
          |>.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hR_pos.le⟩ hcont.norm
    refine ⟨‖uSol (q : ℂ) a b (-(t₀ : ℂ))‖, norm_nonneg _, fun t ht0 htR ↦ ht₀ ⟨ht0, htR⟩⟩
  obtain ⟨C_k, hCk, hk_bd⟩ := hκ_bd k
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) * (t : ℂ) ^ k)
      (volume.restrict (Set.Ioo (0 : ℝ) R)) := by
    have hcont : ContinuousOn
        (fun t : ℝ ↦ κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) * (t : ℂ) ^ k)
        (Set.Ioo (0 : ℝ) R) := fun t ht ↦ by
      have hqt_slit : (q : ℂ) ^ 2 * (t : ℂ) ∈ Complex.slitPlane :=
        Or.inl (by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
          exact mul_pos (sq_pos_of_pos hq0) ht.1)
      have hnt_ball : -(t : ℂ) ∈ Metric.ball (0 : ℂ) (1 / D) := by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le]
        exact ht.2.trans hR_invD
      have h1 : ContinuousAt (fun s : ℝ ↦ κ ((q : ℂ) ^ 2 * (s : ℂ))) t :=
        ((hκ_cont.continuousAt (Complex.isOpen_slitPlane.mem_nhds hqt_slit)).comp
          (continuousAt_const.mul continuousAt_id :
            ContinuousAt (fun w : ℂ ↦ (q : ℂ) ^ 2 * w) (t : ℂ))).comp
          Complex.continuous_ofReal.continuousAt
      have h2 : ContinuousAt (fun s : ℝ ↦ uSol (q : ℂ) a b (-(s : ℂ))) t :=
        ((hu_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hnt_ball)).continuousAt.comp
          (continuous_neg.continuousAt : ContinuousAt (fun w : ℂ ↦ -w) (t : ℂ))).comp
          Complex.continuous_ofReal.continuousAt
      have hzpow_c : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ k) (t : ℂ) :=
        differentiableAt_id.zpow (Or.inl (Complex.ofReal_ne_zero.mpr ht.1.ne'))
      have h3 : ContinuousAt (fun s : ℝ ↦ (s : ℂ) ^ k) t :=
        hzpow_c.continuousAt.comp Complex.continuous_ofReal.continuousAt
      exact ((h1.mul h2).mul h3).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) R,
      ‖κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) * (t : ℂ) ^ k‖ ≤
        C_k * (q ^ (-(2 * k)) * C_u) := fun t ht ↦ by
    have hqt_pos : 0 < q ^ 2 * t := mul_pos (sq_pos_of_pos hq0) ht.1
    have hpow_eq : (t : ℂ) ^ k = (q : ℂ) ^ (-(2 * k)) * ((q : ℂ) ^ 2 * (t : ℂ)) ^ k := by
      have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
      rw [mul_zpow, ← zpow_ofNat, ← zpow_mul, ← mul_assoc, ← zpow_add₀ hq_ne,
        show -(2 * k) + 2 * k = 0 by ring, zpow_zero, one_mul]
    have hnorm_kap : ‖((q : ℂ) ^ 2 * (t : ℂ)) ^ k * κ ((q : ℂ) ^ 2 * (t : ℂ))‖ ≤ C_k := by
      simpa [Complex.ofReal_pow, Complex.ofReal_mul] using hk_bd (q ^ 2 * t) hqt_pos
    have hq_norm : ‖(q : ℂ) ^ (-(2 * k))‖ = q ^ (-(2 * k)) := by
      rw [← Complex.ofReal_zpow, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hq0.le _)]
    calc ‖κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) * (t : ℂ) ^ k‖
        = ‖((q : ℂ) ^ 2 * (t : ℂ)) ^ k * κ ((q : ℂ) ^ 2 * (t : ℂ))‖ *
            ‖(q : ℂ) ^ (-(2 * k))‖ * ‖uSol (q : ℂ) a b (-(t : ℂ))‖ := by
          rw [hpow_eq, ← norm_mul, ← norm_mul]; congr 1; ring
      _ ≤ C_k * q ^ (-(2 * k)) * C_u := by
          gcongr
          · rw [hq_norm]
          · exact hu_le t ht.1.le ht.2.le
      _ = C_k * (q ^ (-(2 * k)) * C_u) := by ring
  refine (integrableOn_const (C := C_k * (q ^ (-(2 * k)) * C_u))
    (hs := by simp [Real.volume_Ioo])).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hbound t ht

/-- Positive lower bound on `‖z + t‖` for `t > 0` when `z ∈ Complex.slitPlane`. -/
lemma slitPlane_add_real_pos_norm_ge {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → c ≤ ‖z + (t : ℂ)‖ := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have harg_lt : |z.arg| < Real.pi := by
    rw [Complex.mem_slitPlane_iff_arg] at hz
    exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) hz.1⟩
  have hδ : 0 < (Real.pi - |z.arg|) / 2 := by linarith
  have hsin_pos : 0 < Real.sin ((Real.pi - |z.arg|) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [abs_nonneg z.arg, Real.pi_pos])
  refine ⟨‖z‖ * Real.sin ((Real.pi - |z.arg|) / 2),
    mul_pos (norm_pos_iff.mpr hz0) hsin_pos, fun t ht ↦ ?_⟩
  have him_z : |z.im| = ‖z‖ * |Real.sin z.arg| := by
    have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at h
    rw [← h, abs_mul, abs_of_nonneg (norm_nonneg _)]
  by_cases hpi2 : |z.arg| ≤ Real.pi / 2
  · have hcos_nn : 0 ≤ Real.cos z.arg := Real.cos_nonneg_of_mem_Icc (abs_le.mp hpi2)
    have hre_z : 0 ≤ z.re := by
      have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero] at h
      rw [← h]
      exact mul_nonneg (norm_nonneg _) hcos_nn
    have hsq : ‖z‖ ^ 2 ≤ ‖z + (t : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
      nlinarith
    have hle : ‖z‖ ≤ ‖z + (t : ℂ)‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    calc ‖z‖ * Real.sin ((Real.pi - |z.arg|) / 2)
        ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) (norm_nonneg _)
      _ = ‖z‖ := mul_one _
      _ ≤ ‖z + (t : ℂ)‖ := hle
  · push Not at hpi2
    have hsin_abs : Real.sin |z.arg| = |Real.sin z.arg| := by
      rcases le_total 0 z.arg with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
          (Complex.arg_le_pi z))]
      · rw [abs_of_nonpos h0, Real.sin_neg,
          abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h0
            (Complex.neg_pi_lt_arg z).le)]
    have hsin_arg' : Real.sin ((Real.pi - |z.arg|) / 2) ≤ |Real.sin z.arg| := by
      have h1 : Real.sin ((Real.pi - |z.arg|) / 2) ≤ Real.sin (Real.pi - |z.arg|) :=
        Real.monotoneOn_sin
          ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith, by linarith⟩
          (by linarith)
      rwa [Real.sin_pi_sub, hsin_abs] at h1
    calc ‖z‖ * Real.sin ((Real.pi - |z.arg|) / 2)
        ≤ ‖z‖ * |Real.sin z.arg| := mul_le_mul_of_nonneg_left hsin_arg' (norm_nonneg _)
      _ = |z.im| := him_z.symm
      _ = |(z + (t : ℂ)).im| := by simp
      _ ≤ ‖z + (t : ℂ)‖ := Complex.abs_im_le_norm _

/-- Integrability on `(0, R)` of `κ(q^2 t) u(-t) t^k / (z + t)` for `z ∈ Complex.slitPlane`. -/
lemma integrableOn_Ioo_kappa_uSol_zpow_div {q M D R : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hD : 0 < D) (hR_pos : 0 < R) (hR : R < q / D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {κ : ℂ → ℂ} (hκ_cont : ContinuousOn κ Complex.slitPlane)
    (hκ_bd : ∀ k : ℤ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 < x → ‖(x : ℂ) ^ k * κ (x : ℂ)‖ ≤ C)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (k : ℤ) :
    IntegrableOn
      (fun t : ℝ ↦
        κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) * (t : ℂ) ^ k / (z + (t : ℂ)))
      (Set.Ioo (0 : ℝ) R) := by
  obtain ⟨c, hc_pos, hlow⟩ := slitPlane_add_real_pos_norm_ge hz
  have hbase := integrableOn_Ioo_kappa_uSol_zpow hq0 hq1 hD hR_pos hR hsum hκ_cont hκ_bd k
  have hinv_meas : AEStronglyMeasurable (fun t : ℝ ↦ (z + (t : ℂ))⁻¹)
      (volume.restrict (Set.Ioo (0 : ℝ) R)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (z + (t : ℂ))⁻¹) (Set.Ioo (0 : ℝ) R) := fun t ht ↦ by
      have hden : z + (t : ℂ) ≠ 0 := fun h0 ↦ by
        have := hlow t ht.1; rw [h0, norm_zero] at this; linarith
      exact (continuousAt_const.add Complex.continuous_ofReal.continuousAt).inv₀
        hden |>.continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦
        κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) * (t : ℂ) ^ k / (z + (t : ℂ)))
      (volume.restrict (Set.Ioo (0 : ℝ) R)) :=
    (hbase.aestronglyMeasurable.mul hinv_meas).congr
      (ae_of_all _ fun t ↦ (div_eq_mul_inv _ _).symm)
  refine (hbase.norm.div_const c).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hc_pos (hlow t ht.1)

private lemma circleIntegrable_ySol_of_bounds {R ε C_y : ℝ} (hR_pos : 0 < R) (hε : 0 < ε)
    (_hCy : 0 ≤ C_y) {y : ℂ → ℂ}
    (hy_diff : DifferentiableOn ℂ y (Complex.slitPlane ∩ Metric.ball 0 (R + ε)))
    (hy_le : ∀ {w : ℂ}, w ∈ Complex.slitPlane → ‖w‖ ≤ R → ‖y w‖ ≤ C_y) :
    CircleIntegrable y 0 R := by
  rw [circleIntegrable_def]
  let F : ℝ → ℂ := fun θ ↦ y (circleMap 0 R θ)
  have hcm_per : ∀ θ : ℝ, circleMap 0 R (θ + 2 * Real.pi) = circleMap 0 R θ := fun θ ↦ by
    simp [circleMap, add_mul, Complex.exp_add]
  have hF_per : Function.Periodic F (2 * Real.pi) := fun θ ↦ by
    dsimp [F]; rw [hcm_per θ]
  have hmeas : AEStronglyMeasurable F (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
    have hcont : ContinuousOn F (Set.Ioo (-Real.pi) Real.pi) := fun θ hθ ↦ by
      have hθ_abs : |θ| < Real.pi := abs_lt.mpr hθ
      have hcm_slit : circleMap 0 R θ ∈ Complex.slitPlane := by
        rw [circleMap, zero_add]
        exact Complex.openSector_subset_slitPlane le_rfl
          ((Complex.ofReal_mul_mem_openSector_iff hR_pos).mpr
            (Complex.exp_mul_I_mem_openSector hθ_abs))
      have hcm_ball : circleMap 0 R θ ∈ Metric.ball (0 : ℂ) (R + ε) := by
        rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hR_pos]; linarith
      have hy_at : DifferentiableAt ℂ y (circleMap 0 R θ) :=
        hy_diff.differentiableAt
          ((Complex.isOpen_slitPlane.inter Metric.isOpen_ball).mem_nhds ⟨hcm_slit, hcm_ball⟩)
      have hcm_cont : ContinuousAt (fun s : ℝ ↦ circleMap 0 R s) θ := by
        dsimp [circleMap]; fun_prop
      exact (hy_at.continuousAt.comp hcm_cont).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hInt_pi : IntervalIntegrable F volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
    refine (integrableOn_const (C := C_y)
      (hs := by simp [Real.volume_Ioo])).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hcm_slit : circleMap 0 R θ ∈ Complex.slitPlane := by
      rw [circleMap, zero_add]
      exact Complex.openSector_subset_slitPlane le_rfl
        ((Complex.ofReal_mul_mem_openSector_iff hR_pos).mpr
          (Complex.exp_mul_I_mem_openSector (abs_lt.mpr hθ)))
    have hcm_norm : ‖circleMap 0 R θ‖ ≤ R := by
      rw [norm_circleMap_zero, abs_of_pos hR_pos]
    exact hy_le hcm_slit hcm_norm
  have hInt_pi' : IntervalIntegrable F volume (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hInt_pi
  have hInt_0 : IntervalIntegrable F volume 0 (0 + 2 * Real.pi) :=
    (hF_per.intervalIntegrable_iff (t₁ := 0) (t₂ := -Real.pi)).mpr hInt_pi'
  simpa [F] using hInt_0

private lemma cCoeff_and_remainder_cauchyHeine_of_components {q M D R : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (_hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ} (_ha0 : a 0 = 1) (_hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (hR_pos : 0 < R) (hR : R < q / D) (y κ : ℂ → ℂ)
    (hy_ch : ∀ {z : ℂ}, z ∈ Complex.slitPlane → ‖z‖ < R →
      y z = stokesMult (q : ℂ) a b *
          (∫ t in Set.Ioo (0 : ℝ) R,
            κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ))) +
        (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, R), y t / (t - z)))
    (hy_asymp : ∀ N : ℕ,
      (fun z : ℂ ↦
        y z - ∑ n ∈ Finset.range N,
          cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (-(q : ℂ) * z) ^ n) =O[
        𝓝[Complex.openSector (Real.pi / 2)] 0] (fun z : ℂ ↦ z ^ N))
    (hy_diff : DifferentiableOn ℂ y (Complex.slitPlane ∩ Metric.ball 0 (q / D)))
    (hy_le : ∃ C_y : ℝ, 0 ≤ C_y ∧ ∀ {w : ℂ}, w ∈ Complex.slitPlane → ‖w‖ ≤ R → ‖y w‖ ≤ C_y)
    (hκ_cont : ContinuousOn κ Complex.slitPlane)
    (hκ_bd : ∀ k : ℤ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 < x → ‖(x : ℂ) ^ k * κ (x : ℂ)‖ ≤ C) :
    (∀ n : ℕ,
      cCoeff (q : ℂ) a b n * (q : ℂ) ^ ((n : ℤ) - (n.choose 2 : ℤ)) =
        stokesMult (q : ℂ) a b *
            (∫ t in Set.Ioo (0 : ℝ) R,
              κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                (t : ℂ) ^ (-(n : ℤ) - 1)) +
          (-1 : ℂ) ^ n * (2 * Real.pi * Complex.I)⁻¹ *
            (∮ t in C(0, R), y t * t ^ (-(n : ℤ) - 1))) ∧
    (∀ (N : ℕ) {z : ℂ}, z ∈ Complex.slitPlane → ‖z‖ < R →
      y z - ∑ n ∈ Finset.range N,
          cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (-(q : ℂ) * z) ^ n =
        (-z) ^ N * stokesMult (q : ℂ) a b *
            (∫ t in Set.Ioo (0 : ℝ) R,
              κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                (t : ℂ) ^ (-(N : ℤ)) / (z + (t : ℂ))) +
          z ^ N * (2 * Real.pi * Complex.I)⁻¹ *
            (∮ t in C(0, R), y t * t ^ (-(N : ℤ)) / (t - z))) := by
  obtain ⟨C_y, hCy, hy_bd⟩ := hy_le
  have hy_ci : CircleIntegrable y 0 R := by
    refine circleIntegrable_ySol_of_bounds hR_pos (sub_pos.mpr hR) hCy ?_ hy_bd
    exact hy_diff.mono fun w ⟨hw1, hw2⟩ ↦ ⟨hw1, by
      rw [Metric.mem_ball, dist_zero_right] at hw2 ⊢
      linarith⟩
  have hI_int : ∀ k : ℤ, IntegrableOn
      (fun t : ℝ ↦ κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) * (t : ℂ) ^ k)
      (Set.Ioo (0 : ℝ) R) :=
    integrableOn_Ioo_kappa_uSol_zpow hq0 hq1 hD hR_pos hR hsum hκ_cont hκ_bd
  have hJ_ci : ∀ k : ℤ, CircleIntegrable (fun t : ℂ ↦ y t * t ^ k) 0 R := fun k ↦ by
    refine hy_ci.mul_continuousOn ?_
    intro t ht
    rw [mem_sphere_zero_iff_norm, abs_of_pos hR_pos] at ht
    have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ht; linarith
    have hzpow_c : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ k) t :=
      differentiableAt_id.zpow (Or.inl ht0)
    exact hzpow_c.continuousAt.continuousWithinAt
  have hJ_div_ci : ∀ (k : ℤ) {z : ℂ}, ‖z‖ < R →
      CircleIntegrable (fun t : ℂ ↦ y t * t ^ k / (t - z)) 0 R := fun k {z} hzR ↦ by
    have h1 : CircleIntegrable (fun t : ℂ ↦ (y t * t ^ k) * (t - z)⁻¹) 0 R := by
      refine (hJ_ci k).mul_continuousOn (g := fun t : ℂ ↦ (t - z)⁻¹) ?_
      intro t ht
      rw [mem_sphere_zero_iff_norm, abs_of_pos hR_pos] at ht
      have htz : t - z ≠ 0 := fun h0 ↦ by
        have : t = z := sub_eq_zero.mp h0
        rw [this] at ht; linarith
      exact (continuousAt_id.sub continuousAt_const).inv₀ htz |>.continuousWithinAt
    simpa only [div_eq_mul_inv] using h1
  let I_n : ℕ → ℂ := fun n ↦
    stokesMult (q : ℂ) a b *
      (∫ t in Set.Ioo (0 : ℝ) R,
        κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) * (t : ℂ) ^ (-(n : ℤ) - 1))
  let J_n : ℕ → ℂ := fun n ↦
    (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, R), y t * t ^ (-(n : ℤ) - 1))
  have hexpand : ∀ (N : ℕ) {z : ℂ}, z ∈ Complex.slitPlane → ‖z‖ < R →
      y z - ∑ n ∈ Finset.range N, ((-1 : ℂ) ^ n * I_n n + J_n n) * z ^ n =
        (-z) ^ N * stokesMult (q : ℂ) a b *
            (∫ t in Set.Ioo (0 : ℝ) R,
              κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                (t : ℂ) ^ (-(N : ℤ)) / (z + (t : ℂ))) +
          z ^ N * (2 * Real.pi * Complex.I)⁻¹ *
            (∮ t in C(0, R), y t * t ^ (-(N : ℤ)) / (t - z)) := by
    intro N z hz hzR
    have hI_split :
        stokesMult (q : ℂ) a b *
            (∫ t in Set.Ioo (0 : ℝ) R,
              κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ))) =
          (-z) ^ N * stokesMult (q : ℂ) a b *
              (∫ t in Set.Ioo (0 : ℝ) R,
                κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                  (t : ℂ) ^ (-(N : ℤ)) / (z + (t : ℂ))) +
            ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * I_n n * z ^ n := by
      have h_int_eq :
          (∫ t in Set.Ioo (0 : ℝ) R,
              κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ))) =
            ∫ t in Set.Ioo (0 : ℝ) R,
              ((-z) ^ N * (κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                (t : ℂ) ^ (-(N : ℤ)) / (z + (t : ℂ))) +
              ∑ n ∈ Finset.range N,
                (-z) ^ n * (κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                  (t : ℂ) ^ (-(n : ℤ) - 1))) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
        have hzt : z + (t : ℂ) ≠ 0 := fun h0 ↦ by
          have : z = -(t : ℂ) := eq_neg_of_add_eq_zero_left h0
          rw [this] at hz
          rcases hz with hre | him
          · simp at hre; linarith [ht.1]
          · simp at him
        have hgeom := inv_add_eq_sum_add_rem ht0 hzt N
        calc κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) / (z + (t : ℂ))
            = κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) * (z + (t : ℂ))⁻¹ :=
              div_eq_mul_inv _ _
          _ = κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                ((-z) ^ N * (t : ℂ) ^ (-(N : ℤ)) / (z + (t : ℂ)) +
                  ∑ n ∈ Finset.range N, (-z) ^ n * (t : ℂ) ^ (-(n : ℤ) - 1)) := by
              rw [hgeom]
          _ = _ := by
              rw [mul_add, Finset.mul_sum]; congr 1
              · ring
              · refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have h_term1 : IntegrableOn (fun t : ℝ ↦
          (-z) ^ N * (κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
            (t : ℂ) ^ (-(N : ℤ)) / (z + (t : ℂ)))) (Set.Ioo (0 : ℝ) R) :=
        (integrableOn_Ioo_kappa_uSol_zpow_div hq0 hq1 hD hR_pos hR hsum hκ_cont hκ_bd hz
          (-(N : ℤ))).const_mul _
      have h_term2 : IntegrableOn (fun t : ℝ ↦
          ∑ n ∈ Finset.range N, (-z) ^ n * (κ ((q : ℂ) ^ 2 * (t : ℂ)) *
            uSol (q : ℂ) a b (-(t : ℂ)) * (t : ℂ) ^ (-(n : ℤ) - 1))) (Set.Ioo (0 : ℝ) R) :=
        integrable_finsetSum _ fun n _ ↦ (hI_int (-(n : ℤ) - 1)).const_mul _
      have h_sum_int :
          (∫ t in Set.Ioo (0 : ℝ) R,
            ∑ n ∈ Finset.range N, (-z) ^ n * (κ ((q : ℂ) ^ 2 * (t : ℂ)) *
              uSol (q : ℂ) a b (-(t : ℂ)) * (t : ℂ) ^ (-(n : ℤ) - 1))) =
            ∑ n ∈ Finset.range N, ∫ t in Set.Ioo (0 : ℝ) R,
              (-z) ^ n * (κ ((q : ℂ) ^ 2 * (t : ℂ)) *
                uSol (q : ℂ) a b (-(t : ℂ)) * (t : ℂ) ^ (-(n : ℤ) - 1)) :=
        integral_finsetSum _ fun n _ ↦ (hI_int (-(n : ℤ) - 1)).const_mul _
      rw [h_int_eq, integral_add h_term1 h_term2, integral_const_mul, h_sum_int,
        mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_const_mul, neg_eq_neg_one_mul, mul_pow]
        dsimp [I_n]; ring
    have hJ_split :
        (2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, R), y t / (t - z)) =
          z ^ N * (2 * Real.pi * Complex.I)⁻¹ *
              (∮ t in C(0, R), y t * t ^ (-(N : ℤ)) / (t - z)) +
            ∑ n ∈ Finset.range N, J_n n * z ^ n := by
      have h_circ_eq : (∮ t in C(0, R), y t / (t - z)) =
          ∮ t in C(0, R),
            (z ^ N * (y t * t ^ (-(N : ℤ)) / (t - z)) +
              ∑ n ∈ Finset.range N, z ^ n * (y t * t ^ (-(n : ℤ) - 1))) := by
        refine circleIntegral.integral_congr hR_pos.le fun t ht ↦ ?_
        rw [mem_sphere_zero_iff_norm] at ht
        have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ht; linarith
        have htz : t - z ≠ 0 := fun h0 ↦ by
          have : t = z := sub_eq_zero.mp h0
          rw [this] at ht; linarith
        have hgeom := inv_sub_eq_sum_add_rem ht0 htz N
        calc y t / (t - z) = y t * (t - z)⁻¹ := div_eq_mul_inv _ _
          _ = y t * (z ^ N * t ^ (-(N : ℤ)) / (t - z) +
                ∑ n ∈ Finset.range N, z ^ n * t ^ (-(n : ℤ) - 1)) := by rw [hgeom]
          _ = _ := by
              rw [mul_add, Finset.mul_sum]; congr 1
              · ring
              · refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have h_c1 : CircleIntegrable (fun t : ℂ ↦ z ^ N * (y t * t ^ (-(N : ℤ)) / (t - z))) 0 R :=
        CircleIntegrable.const_smul (a := z ^ N) (hJ_div_ci (-(N : ℤ)) hzR)
      have h_c2 : CircleIntegrable
          (fun t : ℂ ↦ ∑ n ∈ Finset.range N, z ^ n * (y t * t ^ (-(n : ℤ) - 1))) 0 R := by
        have hsum_ci : CircleIntegrable
            (∑ n ∈ Finset.range N, z ^ n • fun t : ℂ ↦ y t * t ^ (-(n : ℤ) - 1)) 0 R :=
          CircleIntegrable.sum _ fun n _ ↦
            CircleIntegrable.const_smul (a := z ^ n) (hJ_ci (-(n : ℤ) - 1))
        have hfun_eq : (fun t : ℂ ↦ ∑ n ∈ Finset.range N, z ^ n * (y t * t ^ (-(n : ℤ) - 1))) =
            ∑ n ∈ Finset.range N, z ^ n • fun t : ℂ ↦ y t * t ^ (-(n : ℤ) - 1) := by
          ext t; simp [smul_eq_mul]
        rw [hfun_eq]
        exact hsum_ci
      have h_int_sum :
          (∮ t in C(0, R), ∑ n ∈ Finset.range N, z ^ n * (y t * t ^ (-(n : ℤ) - 1))) =
            ∑ n ∈ Finset.range N, ∮ t in C(0, R), z ^ n * (y t * t ^ (-(n : ℤ) - 1)) :=
        circleIntegral.integral_fun_sum fun n _ ↦
          CircleIntegrable.const_smul (a := z ^ n) (hJ_ci (-(n : ℤ) - 1))
      rw [h_circ_eq, circleIntegral.integral_add h_c1 h_c2,
        circleIntegral.integral_const_mul, h_int_sum, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [circleIntegral.integral_const_mul]
        dsimp [J_n]; ring
    rw [hy_ch hz hzR, hI_split, hJ_split]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    ring
  have hrem_O : ∀ N : ℕ,
      (fun z : ℂ ↦
        y z - ∑ n ∈ Finset.range N, ((-1 : ℂ) ^ n * I_n n + J_n n) * z ^ n) =O[
        𝓝[Complex.openSector (Real.pi / 2)] 0] (fun z : ℂ ↦ z ^ N) := fun N ↦ by
    let C_I : ℝ := ‖stokesMult (q : ℂ) a b‖ *
      ∫ t in Set.Ioo (0 : ℝ) R,
        ‖κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) * (t : ℂ) ^ (-(N : ℤ) - 1)‖
    let C_y' : ℝ := max C_y ‖y (-(R : ℂ))‖
    let C_J : ℝ := R * (C_y' * R ^ (-(N : ℤ)) / (R / 2))
    have hCI_nn : 0 ≤ C_I := mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
    have hCJ_nn : 0 ≤ C_J := by positivity
    have hint_norm : IntegrableOn
        (fun t : ℝ ↦
          ‖κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) * (t : ℂ) ^ (-(N : ℤ) - 1)‖)
        (Set.Ioo (0 : ℝ) R) := (hI_int (-(N : ℤ) - 1)).norm
    refine IsBigO.of_bound (C_I + C_J) ?_
    have hball : Metric.ball (0 : ℂ) (R / 2) ∈ 𝓝 (0 : ℂ) :=
      Metric.ball_mem_nhds 0 (half_pos hR_pos)
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with z hz_ball hz_sec
    rw [Metric.mem_ball, dist_zero_right] at hz_ball
    have hzR : ‖z‖ < R := lt_trans hz_ball (half_lt_self hR_pos)
    have hz_slit : z ∈ Complex.slitPlane :=
      Complex.openSector_subset_slitPlane (by linarith [Real.pi_pos]) hz_sec
    have hz_re_pos : 0 < z.re := by
      obtain ⟨hz0, harg⟩ := Complex.mem_openSector_iff.mp hz_sec
      have hcos : 0 < Real.cos z.arg := Real.cos_pos_of_mem_Ioo (abs_lt.mp harg)
      have hre : z.re = ‖z‖ * Real.cos z.arg := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
        simp
      rw [hre]; exact mul_pos (norm_pos_iff.mpr hz0) hcos
    have hI_le :
        ‖(-z) ^ N * stokesMult (q : ℂ) a b *
          (∫ t in Set.Ioo (0 : ℝ) R,
            κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
              (t : ℂ) ^ (-(N : ℤ)) / (z + (t : ℂ)))‖ ≤ C_I * ‖z‖ ^ N := by
      have hint_div_bd :
          ‖∫ t in Set.Ioo (0 : ℝ) R,
              κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                (t : ℂ) ^ (-(N : ℤ)) / (z + (t : ℂ))‖ ≤
            ∫ t in Set.Ioo (0 : ℝ) R,
              ‖κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                (t : ℂ) ^ (-(N : ℤ) - 1)‖ := by
        refine norm_integral_le_of_norm_le hint_norm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
        have htz_le : t ≤ ‖z + (t : ℂ)‖ := by
          have h1 : t ≤ (z + (t : ℂ)).re := by simp; linarith
          exact h1.trans (Complex.re_le_norm _)
        have hpow_sub : (t : ℂ) ^ (-(N : ℤ) - 1) = (t : ℂ) ^ (-(N : ℤ)) * (t : ℂ)⁻¹ := by
          rw [sub_eq_add_neg, zpow_add₀ ht0, zpow_neg_one]
        rw [norm_div, norm_mul, norm_mul, hpow_sub, ← mul_assoc, norm_mul, norm_mul, norm_mul,
          norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.1.le, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by positivity) ht.1 htz_le
      rw [norm_mul, norm_mul, norm_pow, norm_neg]
      calc ‖z‖ ^ N * ‖stokesMult (q : ℂ) a b‖ *
            ‖∫ t in Set.Ioo (0 : ℝ) R,
              κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                (t : ℂ) ^ (-(N : ℤ)) / (z + (t : ℂ))‖
          ≤ ‖z‖ ^ N * ‖stokesMult (q : ℂ) a b‖ *
              (∫ t in Set.Ioo (0 : ℝ) R,
                ‖κ ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                  (t : ℂ) ^ (-(N : ℤ) - 1)‖) := by gcongr
        _ = C_I * ‖z‖ ^ N := by dsimp [C_I]; ring
    have hJ_le :
        ‖z ^ N * (2 * Real.pi * Complex.I)⁻¹ *
          (∮ t in C(0, R), y t * t ^ (-(N : ℤ)) / (t - z))‖ ≤ C_J * ‖z‖ ^ N := by
      have hcirc_le :
          ‖(2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, R), y t * t ^ (-(N : ℤ)) / (t - z))‖ ≤
            C_J := by
        change ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ •
            (∮ t in C(0, R), y t * t ^ (-(N : ℤ)) / (t - z))‖ ≤ C_J
        refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR_pos.le
          fun t ht ↦ ?_
        rw [mem_sphere_zero_iff_norm] at ht
        have hy_t' : ‖y t‖ ≤ C_y' := by
          by_cases ht_slit : t ∈ Complex.slitPlane
          · exact (hy_bd ht_slit ht.le).trans (le_max_left _ _)
          · have ht_im : t.im = 0 := by by_contra him; exact ht_slit (Or.inr him)
            have ht_re : t.re ≤ 0 := by
              by_contra hre; push Not at hre; exact ht_slit (Or.inl hre)
            have hnorm_t : ‖t‖ = -t.re := by
              rw [Complex.norm_def, Complex.normSq_apply, ht_im, mul_zero, add_zero, ← sq,
                Real.sqrt_sq_eq_abs, abs_of_nonpos ht_re]
            have ht_eq : t = -(R : ℂ) := by
              apply Complex.ext
              · simp; linarith
              · simp [ht_im]
            rw [ht_eq]; exact le_max_right _ _
        have hden : R / 2 ≤ ‖t - z‖ := by
          have := norm_sub_norm_le t z
          linarith
        rw [norm_div, norm_mul, norm_zpow, ht]
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right hy_t' (zpow_nonneg hR_pos.le _)) (by positivity) hden
      rw [mul_assoc, norm_mul, norm_pow]
      calc ‖z‖ ^ N *
            ‖(2 * Real.pi * Complex.I)⁻¹ * (∮ t in C(0, R), y t * t ^ (-(N : ℤ)) / (t - z))‖
          ≤ ‖z‖ ^ N * C_J := mul_le_mul_of_nonneg_left hcirc_le (pow_nonneg (norm_nonneg _) _)
        _ = C_J * ‖z‖ ^ N := mul_comm _ _
    rw [hexpand N hz_slit hzR]
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ C_I * ‖z‖ ^ N + C_J * ‖z‖ ^ N := add_le_add hI_le hJ_le
      _ = (C_I + C_J) * ‖z ^ N‖ := by rw [norm_pow]; ring
  let diff : ℕ → ℂ := fun n ↦
    cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (-(q : ℂ)) ^ n -
      ((-1 : ℂ) ^ n * I_n n + J_n n)
  have hdiff_zero : ∀ n : ℕ, diff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hdiff_O : (fun z : ℂ ↦ ∑ k ∈ Finset.range (n + 1), diff k * z ^ k) =O[
          𝓝[Complex.openSector (Real.pi / 2)] 0] (fun z : ℂ ↦ z ^ (n + 1)) := by
        have hsub := (hrem_O (n + 1)).sub (hy_asymp (n + 1))
        refine hsub.congr' (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
        simp only [diff, Finset.sum_sub_distrib, sub_mul]
        have hmul_q : ∀ k : ℕ,
            cCoeff (q : ℂ) a b k * (q : ℂ) ^ (-(k.choose 2 : ℤ)) * (-(q : ℂ) * z) ^ k =
              cCoeff (q : ℂ) a b k * (q : ℂ) ^ (-(k.choose 2 : ℤ)) * (-(q : ℂ)) ^ k * z ^ k :=
          fun k ↦ by rw [mul_pow]; ring
        simp_rw [hmul_q]
        ring
      have hmono : (fun z : ℂ ↦ diff n * z ^ n) =O[
          𝓝[Complex.openSector (Real.pi / 2)] 0] (fun z : ℂ ↦ z ^ (n + 1)) := by
        refine hdiff_O.congr' (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
        dsimp only
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk ↦ by
          rw [ih k (Finset.mem_range.mp hk), zero_mul]), zero_add]
      obtain ⟨C, hC_nn, hC_bd⟩ := hmono.exists_nonneg
      rw [Asymptotics.isBigOWith_iff] at hC_bd
      have htend_sec : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[>] (0 : ℝ))
          (𝓝[Complex.openSector (Real.pi / 2)] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact Complex.ofReal_mem_openSector hr (by positivity)
      have hnorm_ev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ‖diff n‖ ≤ C * r := by
        filter_upwards [htend_sec.eventually hC_bd, self_mem_nhdsWithin] with r hr_bd hr_pos
        have hr_norm_pos : 0 < r ^ n := pow_pos hr_pos n
        rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          pow_succ, mul_comm (r ^ n) r, ← mul_assoc] at hr_bd
        exact le_of_mul_le_mul_right hr_bd hr_norm_pos
      have htend_zero : Tendsto (fun r : ℝ ↦ C * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := C)).mul
          ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
      have hle_zero : ‖diff n‖ ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds htend_zero hnorm_ev
      exact norm_le_zero_iff.mp hle_zero
  have hc_eq : ∀ n : ℕ,
      cCoeff (q : ℂ) a b n * (q : ℂ) ^ ((n : ℤ) - (n.choose 2 : ℤ)) =
        I_n n + (-1 : ℂ) ^ n * J_n n := fun n ↦ by
    have h0 := sub_eq_zero.mp (hdiff_zero n)
    have h1 := congrArg ((-1 : ℂ) ^ n * ·) h0
    have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
    have hsign_sq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hLHS : (-1 : ℂ) ^ n *
          (cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (-(q : ℂ)) ^ n) =
        cCoeff (q : ℂ) a b n * (q : ℂ) ^ ((n : ℤ) - (n.choose 2 : ℤ)) := by
      rw [neg_eq_neg_one_mul (q : ℂ), mul_pow, ← zpow_natCast (q : ℂ) n, sub_eq_add_neg,
        zpow_add₀ hq_ne]
      calc (-1 : ℂ) ^ n * (cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) *
              ((-1 : ℂ) ^ n * (q : ℂ) ^ (n : ℤ)))
          = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * cCoeff (q : ℂ) a b n *
              ((q : ℂ) ^ (n : ℤ) * (q : ℂ) ^ (-(n.choose 2 : ℤ))) := by ring
        _ = cCoeff (q : ℂ) a b n * ((q : ℂ) ^ (n : ℤ) * (q : ℂ) ^ (-(n.choose 2 : ℤ))) := by
            rw [hsign_sq, one_mul]
    have hRHS : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * I_n n + J_n n) = I_n n + (-1 : ℂ) ^ n * J_n n := by
      rw [mul_add, ← mul_assoc, hsign_sq, one_mul]
    rw [hLHS, hRHS] at h1
    exact h1
  refine ⟨fun n ↦ by simpa [I_n, J_n, mul_assoc] using hc_eq n, fun N z hz hzR ↦ ?_⟩
  have hsum_eq :
      ∑ n ∈ Finset.range N, ((-1 : ℂ) ^ n * I_n n + J_n n) * z ^ n =
        ∑ n ∈ Finset.range N,
          cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (-(q : ℂ) * z) ^ n := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h0 := (sub_eq_zero.mp (hdiff_zero n)).symm
    rw [h0, mul_pow]; ring
  rw [← hsum_eq]
  exact hexpand N hz hzR

private lemma cCoeff_and_remainderE_aux {q M D R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (hR_pos : 0 < R) (hR : R < q / D) :
    (∀ n : ℕ,
      cCoeff (q : ℂ) a b n * (q : ℂ) ^ ((n : ℤ) - (n.choose 2 : ℤ)) =
        stokesMult (q : ℂ) a b *
            (∫ t in Set.Ioo (0 : ℝ) R,
              kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                (t : ℂ) ^ (-(n : ℤ) - 1)) +
          (-1 : ℂ) ^ n * (2 * Real.pi * Complex.I)⁻¹ *
            (∮ t in C(0, R), ySolE q a b t * t ^ (-(n : ℤ) - 1))) ∧
    (∀ (N : ℕ) {z : ℂ}, z ∈ Complex.slitPlane → ‖z‖ < R →
      remainderE q a b N z =
        (-z) ^ N * stokesMult (q : ℂ) a b *
            (∫ t in Set.Ioo (0 : ℝ) R,
              kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                (t : ℂ) ^ (-(N : ℤ)) / (z + (t : ℂ))) +
          z ^ N * (2 * Real.pi * Complex.I)⁻¹ *
            (∮ t in C(0, R), ySolE q a b t * t ^ (-(N : ℤ)) / (t - z))) := by
  have hpi2_pos : (0 : ℝ) < Real.pi / 2 := by positivity
  have hpi2_lt : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have h := cCoeff_and_remainder_cauchyHeine_of_components hq0 hq1 hM hD ha0 hb0 hsum hR_pos hR
    (ySolE q a b) (kappaE q)
    (fun {z} hz hzR ↦ by
      rw [ySolE_eq_cauchyHeine hq0 hq1 hM hD hsum hz hzR hR, cauchyHeineE_def])
    (fun N ↦ by
      refine (ySolE_isBigO_remainder hq0 hq1 hM hD hpi2_pos hpi2_lt ha0 hb0 hsum N).congr'
        (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      rw [remainderE_def])
    (differentiableOn_ySolE_slitPlane hq0 hq1 hM hD hsum)
    (norm_ySolE_le_of_slitPlane hq0 hq1 hM hD hR_pos hR hsum)
    (differentiableOn_kappaE_slitPlane hq0 hq1).continuousOn
    (fun k ↦ by
      obtain ⟨C, hC, hbd⟩ := kappaE_superpoly_bound (θ := Real.pi / 2) hq0 hq1 hpi2_pos.le
        hpi2_lt k
      refine ⟨C, hC, fun x hx ↦ ?_⟩
      exact (hbd (x : ℂ) (Complex.ofReal_mem_openSector hx hpi2_pos)).trans
        (div_le_self hC (by have : 0 ≤ ‖(x : ℂ)‖ := norm_nonneg _; nlinarith)))
  refine ⟨h.1, fun N z hz hzR ↦ ?_⟩
  rw [remainderE_def]
  exact h.2 N hz hzR

private lemma cCoeff_and_remainderTheta_aux {q M D R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (hR_pos : 0 < R) (hR : R < q / D) :
    (∀ n : ℕ,
      cCoeff (q : ℂ) a b n * (q : ℂ) ^ ((n : ℤ) - (n.choose 2 : ℤ)) =
        stokesMult (q : ℂ) a b *
            (∫ t in Set.Ioo (0 : ℝ) R,
              kappaTheta q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                (t : ℂ) ^ (-(n : ℤ) - 1)) +
          (-1 : ℂ) ^ n * (2 * Real.pi * Complex.I)⁻¹ *
            (∮ t in C(0, R), ySolTheta q a b t * t ^ (-(n : ℤ) - 1))) ∧
    (∀ (N : ℕ) {z : ℂ}, z ∈ Complex.slitPlane → ‖z‖ < R →
      remainderTheta q a b N z =
        (-z) ^ N * stokesMult (q : ℂ) a b *
            (∫ t in Set.Ioo (0 : ℝ) R,
              kappaTheta q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                (t : ℂ) ^ (-(N : ℤ)) / (z + (t : ℂ))) +
          z ^ N * (2 * Real.pi * Complex.I)⁻¹ *
            (∮ t in C(0, R), ySolTheta q a b t * t ^ (-(N : ℤ)) / (t - z))) := by
  have hpi2_pos : (0 : ℝ) < Real.pi / 2 := by positivity
  have hpi2_lt : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have h := cCoeff_and_remainder_cauchyHeine_of_components hq0 hq1 hM hD ha0 hb0 hsum hR_pos hR
    (ySolTheta q a b) (kappaTheta q)
    (fun {z} hz hzR ↦ by
      rw [ySolTheta_eq_cauchyHeine hq0 hq1 hM hD hsum hz hzR hR, cauchyHeineTheta_def])
    (fun N ↦ by
      refine (ySolTheta_isBigO_remainder hq0 hq1 hM hD hpi2_pos hpi2_lt ha0 hb0 hsum N).congr'
        (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      rw [remainderTheta_def])
    (differentiableOn_ySolTheta_slitPlane hq0 hq1 hM hD hsum)
    (norm_ySolTheta_le_of_slitPlane hq0 hq1 hM hD hR_pos hR hsum)
    (differentiableOn_kappaTheta_slitPlane hq0 hq1).continuousOn
    (fun k ↦ by
      obtain ⟨C, hC, hbd⟩ := kappaTheta_superpoly_bound (θ := Real.pi / 2) hq0 hq1 hpi2_pos
        hpi2_lt k
      refine ⟨C, hC, fun x hx ↦ ?_⟩
      exact (hbd (x : ℂ) (Complex.ofReal_mem_openSector hx hpi2_pos)).trans
        (div_le_self hC (by have : 0 ≤ ‖(x : ℂ)‖ := norm_nonneg _; nlinarith)))
  refine ⟨h.1, fun N z hz hzR ↦ ?_⟩
  rw [remainderTheta_def]
  exact h.2 N hz hzR

/-- Truncated Cauchy–Heine remainder representation (`\eqref{truncated}`, `\eqref{RNz}`)
for $y_E(z)$ on $\{z \in \mathbb{C} \setminus (-\infty, 0] \mid \|z\| < R\}$ with
$0 < R < q / D$. -/
theorem remainderE_eq_cauchyHeine {q M D R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (hR_pos : 0 < R) (hR : R < q / D) (N : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (hzR : ‖z‖ < R) :
    remainderE q a b N z =
      (-z) ^ N * stokesMult (q : ℂ) a b *
          (∫ t in Set.Ioo (0 : ℝ) R,
            kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
              (t : ℂ) ^ (-(N : ℤ)) / (z + (t : ℂ))) +
        z ^ N * (2 * Real.pi * Complex.I)⁻¹ *
          (∮ t in C(0, R), ySolE q a b t * t ^ (-(N : ℤ)) / (t - z)) :=
  (cCoeff_and_remainderE_aux hq0 hq1 hM hD ha0 hb0 hsum hR_pos hR).2 N hz hzR

/-- Truncated Cauchy–Heine remainder representation (`\eqref{truncated}`, `\eqref{RNz}`)
for $y_\theta(z)$ on $\{z \in \mathbb{C} \setminus (-\infty, 0] \mid \|z\| < R\}$ with
$0 < R < q / D$. -/
theorem remainderTheta_eq_cauchyHeine {q M D R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (hR_pos : 0 < R) (hR : R < q / D) (N : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (hzR : ‖z‖ < R) :
    remainderTheta q a b N z =
      (-z) ^ N * stokesMult (q : ℂ) a b *
          (∫ t in Set.Ioo (0 : ℝ) R,
            kappaTheta q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
              (t : ℂ) ^ (-(N : ℤ)) / (z + (t : ℂ))) +
        z ^ N * (2 * Real.pi * Complex.I)⁻¹ *
          (∮ t in C(0, R), ySolTheta q a b t * t ^ (-(N : ℤ)) / (t - z)) :=
  (cCoeff_and_remainderTheta_aux hq0 hq1 hM hD ha0 hb0 hsum hR_pos hR).2 N hz hzR

/-- Cauchy–Heine integral representation (`\eqref{cnCH}`, corrected sign) for $c_n$ via $y_E$:
$$c_n q^{n - \binom{n}{2}} = K(q) \int_0^R \kappa_E(q^2 t)\, u(-t)\, t^{-n-1}\,dt
  + \frac{(-1)^n}{2\pi i} \oint_{|t|=R} y_E(t)\, t^{-n-1}\,dt.$$ -/
theorem cCoeff_eq_cauchyHeine {q M D R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (hR_pos : 0 < R) (hR : R < q / D) (n : ℕ) :
    cCoeff (q : ℂ) a b n * (q : ℂ) ^ ((n : ℤ) - (n.choose 2 : ℤ)) =
      stokesMult (q : ℂ) a b *
          (∫ t in Set.Ioo (0 : ℝ) R,
            kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
              (t : ℂ) ^ (-(n : ℤ) - 1)) +
        (-1 : ℂ) ^ n * (2 * Real.pi * Complex.I)⁻¹ *
          (∮ t in C(0, R), ySolE q a b t * t ^ (-(n : ℤ) - 1)) :=
  (cCoeff_and_remainderE_aux hq0 hq1 hM hD ha0 hb0 hsum hR_pos hR).1 n

private lemma neg_zpow_neg_sub_one {t : ℂ} (_ht : t ≠ 0) (n : ℕ) :
    (-t) ^ (-(n : ℤ) - 1) = -((-1 : ℂ) ^ n * t ^ (-(n : ℤ) - 1)) := by
  have hneg : -t = (-1 : ℂ) * t := neg_eq_neg_one_mul t
  rw [hneg, mul_zpow]
  have hpow : (-1 : ℂ) ^ (-(n : ℤ) - 1) = -((-1 : ℂ) ^ n) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one, inv_neg, inv_one, zpow_neg,
      zpow_natCast, neg_one_pow_eq_pow_mod_two]
    rcases Nat.mod_two_eq_zero_or_one n with h_even | h_odd
    · simp [h_even]
    · simp [h_odd]
  rw [hpow]; ring

/-- Cauchy–Heine integral representation (`\eqref{cnCH}`, corrected sign in $(-t)^{-n-1}$ form)
for $c_n$ via $y_E$:
$$c_n q^{n - \binom{n}{2}} = K(q) \int_0^R \kappa_E(q^2 t)\, u(-t)\, t^{-n-1}\,dt
  - \frac{1}{2\pi i} \oint_{|t|=R} y_E(t)\, (-t)^{-n-1}\,dt.$$ -/
theorem cCoeff_eq_cauchyHeine_neg {q M D R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (hR_pos : 0 < R) (hR : R < q / D) (n : ℕ) :
    cCoeff (q : ℂ) a b n * (q : ℂ) ^ ((n : ℤ) - (n.choose 2 : ℤ)) =
      stokesMult (q : ℂ) a b *
          (∫ t in Set.Ioo (0 : ℝ) R,
            kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
              (t : ℂ) ^ (-(n : ℤ) - 1)) -
        (2 * Real.pi * Complex.I)⁻¹ *
          (∮ t in C(0, R), ySolE q a b t * (-t) ^ (-(n : ℤ) - 1)) := by
  rw [cCoeff_eq_cauchyHeine hq0 hq1 hM hD ha0 hb0 hsum hR_pos hR n]
  have hcongr : (∮ t in C(0, R), ySolE q a b t * (-t) ^ (-(n : ℤ) - 1)) =
      ∮ t in C(0, R), (-1 : ℂ) * ((-1 : ℂ) ^ n * (ySolE q a b t * t ^ (-(n : ℤ) - 1))) := by
    refine circleIntegral.integral_congr hR_pos.le fun t ht ↦ ?_
    rw [mem_sphere_zero_iff_norm] at ht
    have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ht; linarith
    rw [neg_zpow_neg_sub_one ht0 n]; ring
  rw [hcongr, circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
  ring

/-- Cauchy–Heine integral representation (`\eqref{cnCH}`, corrected sign) for $c_n$ via
$y_\theta$. -/
theorem cCoeff_eq_cauchyHeineTheta {q M D R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (hR_pos : 0 < R) (hR : R < q / D) (n : ℕ) :
    cCoeff (q : ℂ) a b n * (q : ℂ) ^ ((n : ℤ) - (n.choose 2 : ℤ)) =
      stokesMult (q : ℂ) a b *
          (∫ t in Set.Ioo (0 : ℝ) R,
            kappaTheta q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
              (t : ℂ) ^ (-(n : ℤ) - 1)) +
        (-1 : ℂ) ^ n * (2 * Real.pi * Complex.I)⁻¹ *
          (∮ t in C(0, R), ySolTheta q a b t * t ^ (-(n : ℤ) - 1)) :=
  (cCoeff_and_remainderTheta_aux hq0 hq1 hM hD ha0 hb0 hsum hR_pos hR).1 n

/-- Cauchy–Heine integral representation (`\eqref{cnCH}`, corrected sign in $(-t)^{-n-1}$ form)
for $c_n$ via $y_\theta$. -/
theorem cCoeff_eq_cauchyHeineTheta_neg {q M D R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (hR_pos : 0 < R) (hR : R < q / D) (n : ℕ) :
    cCoeff (q : ℂ) a b n * (q : ℂ) ^ ((n : ℤ) - (n.choose 2 : ℤ)) =
      stokesMult (q : ℂ) a b *
          (∫ t in Set.Ioo (0 : ℝ) R,
            kappaTheta q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
              (t : ℂ) ^ (-(n : ℤ) - 1)) -
        (2 * Real.pi * Complex.I)⁻¹ *
          (∮ t in C(0, R), ySolTheta q a b t * (-t) ^ (-(n : ℤ) - 1)) := by
  rw [cCoeff_eq_cauchyHeineTheta hq0 hq1 hM hD ha0 hb0 hsum hR_pos hR n]
  have hcongr : (∮ t in C(0, R), ySolTheta q a b t * (-t) ^ (-(n : ℤ) - 1)) =
      ∮ t in C(0, R), (-1 : ℂ) * ((-1 : ℂ) ^ n * (ySolTheta q a b t * t ^ (-(n : ℤ) - 1))) := by
    refine circleIntegral.integral_congr hR_pos.le fun t ht ↦ ?_
    rw [mem_sphere_zero_iff_norm] at ht
    have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ht; linarith
    rw [neg_zpow_neg_sub_one ht0 n]; ring
  rw [hcongr, circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
  ring

/-- Counterexample to the `+` sign in the preprint's `\eqref{cnCH}` (L887):
at $n = 0$, $q = 1/2$, $a_m = b_m = \delta_{m,0}$, for all sufficiently small $R > 0$,
$$K(q)\int_0^R \kappa_E(q^2 t)\,u(-t)\,t^{-1}\,dt
  + \frac{1}{2\pi i}\oint_{|t|=R} y_E(t)(-t)^{-1}\,dt
  \neq 1 = c_0 q^{0 - \binom{0}{2}}.$$ -/
theorem cCoeff_cauchyHeine_paper_sign_counterexample :
    let q : ℝ := 1 / 2
    let a : ℕ → ℂ := fun m ↦ if m = 0 then 1 else 0
    let b : ℕ → ℂ := fun m ↦ if m = 0 then 1 else 0
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ∈ Set.Ioo (0 : ℝ) R₀,
      cCoeff (q : ℂ) a b 0 * (q : ℂ) ^ ((0 : ℤ) - (Nat.choose 0 2 : ℤ)) ≠
        stokesMult (q : ℂ) a b *
            (∫ t in Set.Ioo (0 : ℝ) R,
              kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) *
                (t : ℂ) ^ (-(0 : ℤ) - 1)) +
          (2 * Real.pi * Complex.I)⁻¹ *
            (∮ t in C(0, R), ySolE q a b t * (-t) ^ (-(0 : ℤ) - 1)) := by
  intro q a b
  have hq0 : (0 : ℝ) < q := by norm_num
  have hq1 : q < 1 := by norm_num
  have ha0 : a 0 = 1 := rfl
  have hb0 : b 0 = 1 := rfl
  have ha_bd : ∀ m : ℕ, ‖a m‖ ≤ (1 : ℝ) ^ m := fun m ↦ by
    dsimp [a]; split_ifs <;> simp
  have hb_bd : ∀ m : ℕ, ‖b m‖ ≤ (1 : ℝ) ^ m := fun m ↦ by
    dsimp [b]; split_ifs <;> simp
  obtain ⟨M, hM, D, hD, hsum⟩ :=
    exists_bound_sum_dCoeff_mul_alphaCoeff hq0 hq1 one_pos one_pos ha_bd hb_bd
  let R₁ : ℝ := q / (2 * D)
  have hR₁_pos : 0 < R₁ := div_pos hq0 (by positivity)
  have hR₁_lt : R₁ < q / D := by
    dsimp [R₁]; rw [div_lt_div_iff₀ (by positivity) hD]; nlinarith
  let f : ℝ → ℂ := fun t ↦
    kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * uSol (q : ℂ) a b (-(t : ℂ)) * (t : ℂ) ^ (-(0 : ℤ) - 1)
  have hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) R₁) := by
    have hpi2_pos : (0 : ℝ) < Real.pi / 2 := by positivity
    have hpi2_lt : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
    refine integrableOn_Ioo_kappa_uSol_zpow hq0 hq1 hD hR₁_pos hR₁_lt hsum
      (differentiableOn_kappaE_slitPlane hq0 hq1).continuousOn (fun k ↦ ?_) (-(0 : ℤ) - 1)
    obtain ⟨C, hC, hbd⟩ := kappaE_superpoly_bound (θ := Real.pi / 2) hq0 hq1 hpi2_pos.le
      hpi2_lt k
    refine ⟨C, hC, fun x hx ↦ (hbd (x : ℂ) (Complex.ofReal_mem_openSector hx hpi2_pos)).trans ?_⟩
    exact div_le_self hC (by have : 0 ≤ ‖(x : ℂ)‖ := norm_nonneg _; nlinarith)
  have htend_I : Tendsto
      (fun R : ℝ ↦ stokesMult (q : ℂ) a b * ∫ t in Set.Ioo (0 : ℝ) R, f t) (𝓝[>] 0) (𝓝 0) := by
    have hdom : Tendsto (fun R : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) R₁, (Set.Ioo (0 : ℝ) R).indicator f t)
        (𝓝[>] 0) (𝓝 (∫ _t in Set.Ioo (0 : ℝ) R₁, (0 : ℂ))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (bound := fun t ↦ ‖f t‖) ?_ ?_ hf_int.norm ?_
      · filter_upwards with R; exact hf_int.aestronglyMeasurable.indicator measurableSet_Ioo
      · filter_upwards with R
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
        by_cases hm : t ∈ Set.Ioo (0 : ℝ) R
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, norm_zero]; exact norm_nonneg _
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hmem_ev : ∀ᶠ R in 𝓝[>] (0 : ℝ), t ∉ Set.Ioo (0 : ℝ) R := by
          filter_upwards [Ioo_mem_nhdsGT ht.1] with R hR
          exact fun hmem ↦ hR.2.not_ge hmem.2.le
        exact tendsto_const_nhds.congr'
          (hmem_ev.mono fun R hnm ↦ (Set.indicator_of_notMem hnm f).symm)
    have hdom' : Tendsto (fun R : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) R, f t) (𝓝[>] 0) (𝓝 0) := by
      rw [integral_zero] at hdom
      refine hdom.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR₁_pos] with R hR
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hR.2.le)]
    simpa using (tendsto_const_nhds (x := stokesMult (q : ℂ) a b)).mul hdom'
  have hev : ∀ᶠ R : ℝ in 𝓝[>] 0,
      ‖stokesMult (q : ℂ) a b * ∫ t in Set.Ioo (0 : ℝ) R, f t‖ < 1 / 4 :=
    (Metric.tendsto_nhds.mp htend_I) (1 / 4) (by norm_num) |>.mono fun _ h ↦ by
      simpa [Real.dist_eq, sub_zero] using h
  have hev_all : ∀ᶠ R : ℝ in 𝓝[>] 0,
      R < R₁ ∧ ‖stokesMult (q : ℂ) a b * ∫ t in Set.Ioo (0 : ℝ) R, f t‖ < 1 / 4 :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hR₁_pos) hev).mono fun R ⟨hR1, hI⟩ ↦ ⟨hR1.2, hI⟩
  obtain ⟨ε, hε_pos, hε⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev_all
  refine ⟨min ε R₁, lt_min hε_pos hR₁_pos, fun R hR heq ↦ ?_⟩
  have hR_ball : R ∈ Metric.ball (0 : ℝ) ε ∩ Set.Ioi (0 : ℝ) := by
    refine ⟨?_, hR.1⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hR.1.le]
    exact hR.2.trans_le (min_le_left _ _)
  obtain ⟨hR_lt1, hI_small⟩ := hε hR_ball
  have hR_pos : 0 < R := hR.1
  have hR_lt : R < q / D := hR_lt1.trans hR₁_lt
  have htrue := cCoeff_eq_cauchyHeine_neg hq0 hq1 hM.le hD ha0 hb0 hsum hR_pos hR_lt 0
  have hLHS : cCoeff (q : ℂ) a b 0 * (q : ℂ) ^ ((0 : ℤ) - (Nat.choose 0 2 : ℤ)) = 1 := by
    rw [cCoeff_zero]; simp
  set I_val : ℂ := stokesMult (q : ℂ) a b * ∫ t in Set.Ioo (0 : ℝ) R, f t
  set J_val : ℂ := (2 * Real.pi * Complex.I)⁻¹ *
    (∮ t in C(0, R), ySolE q a b t * (-t) ^ (-(0 : ℤ) - 1))
  have h1 : (1 : ℂ) = I_val - J_val := by rw [← hLHS]; exact htrue
  have h2 : (1 : ℂ) = I_val + J_val := by rw [← hLHS]; exact heq
  have hI_eq : (2 : ℂ) * I_val = 2 := by
    rw [two_mul]
    calc I_val + I_val = (I_val - J_val) + (I_val + J_val) := by ring
      _ = 1 + 1 := by rw [← h1, ← h2]
      _ = 2 := by norm_num
  have hI_one : I_val = 1 :=
    mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by rw [mul_one]; exact hI_eq)
  have hnorm_one : (1 : ℝ) < 1 / 4 := by
    simpa [hI_one] using hI_small
  norm_num at hnorm_one

end TruncatedCauchyHeine

end Papers.arxiv_2611_12688
