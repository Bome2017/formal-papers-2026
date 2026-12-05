module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kozdoba, Shie Mannor, "How Deep Are
   Deep GPs, Really? A Sharp Threshold and a Non-Gaussian Limit for Compositional GPs",
   arXiv:2606.08218 (v1), https://arxiv.org/abs/2606.08218. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2606_08218.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerParamDeriv
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2606_08218.ChiSquaredLog
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Threshold Dimension Scaling, Stationary Log-Moments, and Independent Gaussian Comparison

This module formalizes Remark `rem:sync_d_scaling`, Proposition `cor:sync_log_stationary`,
Corollary `cor:sync_subcrit_d_scaling`, and Corollary `rem:sync_indep_gaussian_comparison` of
`arXiv:2606.08218v1`:

* `strictMonoOn_criticalRadius`, `criticalRadius_lt_sqrt`, `tendsto_criticalRadius_div_sqrt`
  (`rem:sync_d_scaling`): monotonicity, $r_c(d) < \sqrt{d}$, and $r_c(d) / \sqrt{d} \to 1$.
* `strictAnti_logDriftFn`, `strictConcaveOn_logDriftFn`, `integral_logDriftFn_of_invariant`,
  `integral_log_le_lStar_of_invariant`, `lStar_eq_log_two_mul_sq_mul_alpha`, `tendsto_lStar_atBot`,
  `stationary_log_moments` (`cor:sync_log_stationary`): stationary drift expectation, strict
  concavity and monotonicity of $H$, Jensen bound $\mathbb{E}_\pi[\log u] \le L_*(r, d)$, and
  divergence $L_*(r, d) \to -\infty$ as $r \uparrow r_c(d)$.
* `lStar_mul_criticalRadius`, `integral_log_le_subcrit_scaling` (`cor:sync_subcrit_d_scaling`):
  factorization $L_*(\lambda r_c(d), d) = \psi(d/2) + 2\log 2 + \log(\lambda^2 \alpha(\lambda))$.
* `map_sq_dist_prod_stdGaussian`, `integral_log_sq_dist_prod_stdGaussian`,
  `lStar_sub_indep_gaussian_log_dist`, `tendsto_log_mul_sq_alphaLambda_atBot`,
  `stationary_sqDist_ne_indep_gaussian` (`rem:sync_indep_gaussian_comparison`): independent
  Gaussian null law $2\chi^2_d$, benchmark log-moment, strict deficit
  $\log(\lambda^2\alpha(\lambda)) < 0$, divergence as $\lambda \uparrow 1$, and non-independence.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08218

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Dimension Monotonicity and Asymptotics of `criticalRadius` (`rem:sync_d_scaling`) -/

/-- Remark `rem:sync_d_scaling` (monotonicity): `criticalRadius` is strictly increasing on `d ≥ 1`.
-/
theorem strictMonoOn_criticalRadius : StrictMonoOn criticalRadius {d : ℕ | 1 ≤ d} := by
  intro d₁ hd₁ d₂ hd₂ hlt
  rw [criticalRadius_def, criticalRadius_def]
  have hx₁ : (d₁ : ℝ) / 2 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (half_pos (Nat.cast_pos.mpr hd₁))
  have hx₂ : (d₂ : ℝ) / 2 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (half_pos (Nat.cast_pos.mpr hd₂))
  have hdig := Real.strictMonoOn_digamma_Ioi hx₁ hx₂
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) two_pos)
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (Real.sqrt_pos.mpr zero_lt_two)

/-- Remark `rem:sync_d_scaling` (upper bound): for every `1 ≤ d`, `criticalRadius d < √d`. -/
theorem criticalRadius_lt_sqrt {d : ℕ} (hd : 1 ≤ d) : criticalRadius d < Real.sqrt d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hx : 0 < (d : ℝ) / 2 := half_pos hd_pos
  have hlt_log : Real.digamma ((d : ℝ) / 2) < Real.log ((d : ℝ) / 2) := by
    linarith [Real.digamma_lt_log_sub_inv_two_mul hx,
      show (0 : ℝ) < (2 * ((d : ℝ) / 2))⁻¹ by positivity]
  have hsq_lt : criticalRadius d ^ 2 < Real.sqrt d ^ 2 := by
    rw [criticalRadius_sq, Real.sq_sqrt hd_pos.le]
    linarith [show Real.exp (Real.digamma ((d : ℝ) / 2)) < (d : ℝ) / 2 by
      simpa only [Real.exp_log hx] using Real.exp_lt_exp.mpr hlt_log]
  exact (sq_lt_sq₀ (criticalRadius_pos d).le (Real.sqrt_nonneg d)).mp hsq_lt

/-- Remark `rem:sync_d_scaling` (asymptotics): `criticalRadius d / √d → 1` as `d → ∞`. -/
theorem tendsto_criticalRadius_div_sqrt :
    Tendsto (fun d : ℕ ↦ criticalRadius d / Real.sqrt d) atTop (nhds 1) := by
  have hdiff : Tendsto (fun d : ℕ ↦ (Real.digamma ((d : ℝ) / 2) - Real.log ((d : ℝ) / 2)) / 2)
      atTop (nhds 0) := by
    have hlo : Tendsto (fun d : ℕ ↦ -((1 : ℝ) / (d : ℝ))) atTop (nhds 0) := by
      simpa only [neg_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have h1 := Real.log_sub_inv_lt_digamma (half_pos hd_pos)
      have hinv : ((d : ℝ) / 2)⁻¹ = 2 * ((1 : ℝ) / (d : ℝ)) := by field_simp [hd_pos.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      linarith [Real.digamma_lt_log_sub_inv_two_mul (half_pos hd_pos),
        show (0 : ℝ) < (2 * ((d : ℝ) / 2))⁻¹ by positivity]
  have hexp : Tendsto
      (fun d : ℕ ↦ Real.exp ((Real.digamma ((d : ℝ) / 2) - Real.log ((d : ℝ) / 2)) / 2))
      atTop (nhds 1) := by
    have hc := (Real.continuous_exp.tendsto 0).comp hdiff
    rw [Real.exp_zero] at hc
    exact hc.congr fun _ ↦ rfl
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hx : 0 < (d : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hd)
  have hsqrt_eq : Real.sqrt d = Real.sqrt 2 * Real.exp (Real.log ((d : ℝ) / 2) / 2) := by
    have hrhs_pos : 0 < Real.sqrt 2 * Real.exp (Real.log ((d : ℝ) / 2) / 2) := by positivity
    rw [← Real.sqrt_sq hrhs_pos.le]; congr 1
    rw [mul_pow, Real.sq_sqrt zero_le_two, sq, ← Real.exp_add, add_halves, Real.exp_log hx]; ring
  rw [criticalRadius_def, hsqrt_eq, sub_div, Real.exp_sub]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.exp_pos _).ne']

/-! ### 2. Envelope, Monotonicity, Concavity, and Critical Root of `logDriftFn` -/

/-- Linear envelope bound `|H(L)| ≤ |L| + |log 2| + |2 * log r|` for `0 < r`. -/
theorem abs_logDriftFn_le {r : ℝ} (hr : 0 < r) (L : ℝ) :
    |logDriftFn r L| ≤ |L| + |Real.log 2| + |2 * Real.log r| := by
  have hup : logDriftFn r L ≤ |L| + |Real.log 2| + |2 * Real.log r| := by
    have h2 : -2 * Real.log r ≤ |2 * Real.log r| := by
      simpa only [neg_mul] using neg_le_abs (2 * Real.log r)
    linarith [logDriftFn_le hr L, abs_nonneg L, abs_nonneg (Real.log 2)]
  have hlo : -(|L| + |Real.log 2| + |2 * Real.log r|) ≤ logDriftFn r L := by
    rcases le_total (Real.exp L) (2 * r ^ 2) with hle | hge
    · have hsub : 1 / 2 ≤ 1 - Real.exp L / (4 * r ^ 2) := by
        have : Real.exp L / (4 * r ^ 2) ≤ 1 / 2 :=
          (div_le_div_iff₀ (by positivity) two_pos).mpr (by linarith)
        linarith
      have hF : Real.exp L / (2 * r ^ 2) ≤ rbfStepVariance r (Real.exp L) := by
        have hmul : Real.exp L / (2 * r ^ 2) ≤
            Real.exp L / r ^ 2 * (1 - Real.exp L / (4 * r ^ 2)) := by
          rw [show Real.exp L / (2 * r ^ 2) = (Real.exp L / r ^ 2) * (1 / 2) by ring]
          exact mul_le_mul_of_nonneg_left hsub (by positivity)
        exact hmul.trans (rbfStepVariance_ge_one_sub_sq hr (Real.exp_pos L).le)
      have hdiv : 1 / (2 * r ^ 2) ≤ rbfStepVariance r (Real.exp L) / Real.exp L := by
        rw [le_div_iff₀ (Real.exp_pos L)]
        linarith [show 1 / (2 * r ^ 2) * Real.exp L = Real.exp L / (2 * r ^ 2) by ring]
      have hlog := Real.log_le_log (by positivity) hdiv
      have hlog_val : Real.log (1 / (2 * r ^ 2)) = -Real.log 2 - 2 * Real.log r := by
        rw [one_div, Real.log_inv, Real.log_mul two_ne_zero (pow_ne_zero 2 hr.ne'),
          Real.log_pow, Nat.cast_ofNat]; ring
      rw [logDriftFn_def]
      linarith [le_abs_self (Real.log 2), le_abs_self (2 * Real.log r), abs_nonneg L]
    · have hF2 : 1 ≤ rbfStepVariance r (2 * r ^ 2) := by
        have hq := rbfStepVariance_ge_one_sub_sq hr (by positivity : 0 ≤ 2 * r ^ 2)
        rwa [show 2 * r ^ 2 / r ^ 2 * (1 - 2 * r ^ 2 / (4 * r ^ 2)) = 1 by
          field_simp [hr.ne']; ring] at hq
      have hlog0 := Real.log_nonneg (hF2.trans ((rbfStepVariance_strictMono hr).monotone hge))
      rw [logDriftFn_eq_log_sub hr L]
      linarith [le_abs_self L, abs_nonneg (Real.log 2), abs_nonneg (2 * Real.log r)]
  exact abs_le.mpr ⟨hlo, hup⟩

private theorem hasDerivAt_logDriftFn {r : ℝ} (hr : 0 < r) (L : ℝ) :
    HasDerivAt (logDriftFn r)
      ((Real.exp L / (2 * r ^ 2)) / (Real.exp (Real.exp L / (2 * r ^ 2)) - 1) - 1) L := by
  set x : ℝ := Real.exp L / (2 * r ^ 2)
  have hx_pos : 0 < x := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.exp t / (2 * r ^ 2)) (-x) L :=
    (((Real.hasDerivAt_exp L).neg).div_const (2 * r ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [x]; ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ rbfStepVariance r (Real.exp t))
      (2 * (Real.exp (-x) * x)) L := by
    refine (((hasDerivAt_const L (1 : ℝ)).sub h1.exp).const_mul 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    change 2 * (0 - Real.exp (-Real.exp L / (2 * r ^ 2)) * -x) = 2 * (Real.exp (-x) * x)
    rw [show -Real.exp L / (2 * r ^ 2) = -x by dsimp [x]; ring]; ring
  have hF_pos : 0 < rbfStepVariance r (Real.exp L) := rbfStepVariance_pos hr (Real.exp_pos L)
  refine (((h2.log hF_pos.ne').sub (hasDerivAt_id L)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp [logDriftFn_eq_log_sub hr t])).congr_deriv ?_
  have hden1 : 1 - Real.exp (-x) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos)).ne'
  have hden2 : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hx_pos).ne'
  rw [show rbfStepVariance r (Real.exp L) = 2 * (1 - Real.exp (-x)) by
    rw [rbfStepVariance_def]; congr 3; dsimp [x]; ring]
  have hfrac : 2 * (Real.exp (-x) * x) / (2 * (1 - Real.exp (-x))) = x / (Real.exp x - 1) := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hden1) hden2]
    calc
      2 * (Real.exp (-x) * x) * (Real.exp x - 1)
          = 2 * x * (Real.exp (-x) * Real.exp x - Real.exp (-x)) := by ring
      _ = 2 * x * (1 - Real.exp (-x)) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = x * (2 * (1 - Real.exp (-x))) := by ring
  simpa only [id_eq] using congrArg (· - 1) hfrac

private theorem strictAntiOn_bernoulliSlope :
    StrictAntiOn (fun x : ℝ ↦ x / (Real.exp x - 1) - 1) (Ioi 0) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x / (Real.exp x - 1) - 1) (Ioi 0) :=
    (ContinuousOn.div continuousOn_id (Real.continuous_exp.continuousOn.sub continuousOn_const)
      fun _ hx ↦ sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hx).ne').sub continuousOn_const
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun x hx ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hx
  have hden : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hd : HasDerivAt (fun t : ℝ ↦ t / (Real.exp t - 1) - 1)
      ((1 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2) x := by
    simpa using ((hasDerivAt_id x).div ((Real.hasDerivAt_exp x).sub_const 1) hden.ne').sub_const 1
  rw [hd.deriv]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hden)
  have hmul := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne'))
    (Real.exp_pos x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith

/-- Proposition `cor:sync_log_stationary`(b): `logDriftFn r` is strictly decreasing on `ℝ`. -/
theorem strictAnti_logDriftFn {r : ℝ} (hr : 0 < r) : StrictAnti (logDriftFn r) := by
  refine strictAnti_of_deriv_neg fun L ↦ ?_
  rw [(hasDerivAt_logDriftFn hr L).deriv]
  set x : ℝ := Real.exp L / (2 * r ^ 2)
  have hx : 0 < x := by positivity
  have hexp : x + 1 < Real.exp x := Real.add_one_lt_exp hx.ne'
  have hlt : x / (Real.exp x - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

/-- Proposition `cor:sync_log_stationary`(b): `logDriftFn r` is strictly concave on `ℝ`. -/
theorem strictConcaveOn_logDriftFn {r : ℝ} (hr : 0 < r) :
    StrictConcaveOn ℝ Set.univ (logDriftFn r) := by
  refine StrictAnti.strictConcaveOn_univ_of_deriv (continuous_logDriftFn hr) fun L₁ L₂ hlt ↦ ?_
  rw [(hasDerivAt_logDriftFn hr L₁).deriv, (hasDerivAt_logDriftFn hr L₂).deriv]
  exact strictAntiOn_bernoulliSlope (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))
    (div_lt_div_of_pos_right (Real.exp_lt_exp.mpr hlt) (by positivity))

/-- Explicit equation `eq:sync_L_star` linking `lStar r d` to `alphaParam r d`. -/
theorem lStar_eq_log_two_mul_sq_mul_alpha {r : ℝ} (hr : 0 < r) {d : ℕ}
    (hrc : r < criticalRadius d) :
    lStar r d = Real.log (2 * r ^ 2 * alphaParam r d) ∧ 0 < alphaParam r d ∧
      (1 - Real.exp (-alphaParam r d)) / alphaParam r d = (r / criticalRadius d) ^ 2 :=
  ⟨lStar_def r d, (alphaParam_spec hr hrc).1,
    by simpa [alphaRatio_def] using (alphaParam_spec hr hrc).2⟩

/-- `lStar r d` solves `H(L_*(r, d)) = -ψ(d / 2) - log 2` for `0 < r < criticalRadius d`. -/
theorem logDriftFn_lStar {r : ℝ} (hr : 0 < r) {d : ℕ} (hrc : r < criticalRadius d) :
    logDriftFn r (lStar r d) = -Real.digamma ((d : ℝ) / 2) - Real.log 2 := by
  obtain ⟨hα_pos, hα_eq⟩ := alphaParam_spec hr hrc
  rw [alphaRatio_def] at hα_eq
  rw [logDriftFn_def, lStar_def, Real.exp_log (by positivity), rbfStepVariance_def,
    show -(2 * r ^ 2 * alphaParam r d) / (2 * r ^ 2) = -alphaParam r d by field_simp [hr.ne']]
  have hquot : 2 * (1 - Real.exp (-alphaParam r d)) / (2 * r ^ 2 * alphaParam r d) =
      (criticalRadius d ^ 2)⁻¹ := by
    calc
      2 * (1 - Real.exp (-alphaParam r d)) / (2 * r ^ 2 * alphaParam r d)
          = ((1 - Real.exp (-alphaParam r d)) / alphaParam r d) / r ^ 2 := by ring
      _ = (r / criticalRadius d) ^ 2 / r ^ 2 := by rw [hα_eq]
      _ = (criticalRadius d ^ 2)⁻¹ := by field_simp [hr.ne', (criticalRadius_pos d).ne']
  rw [hquot, Real.log_inv, criticalRadius_sq,
    Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring

/-- `lStar r d` is the unique root of `H(L) = -ψ(d / 2) - log 2` when `0 < r < criticalRadius d`. -/
theorem logDriftFn_eq_neg_digamma_iff {r : ℝ} (hr : 0 < r) {d : ℕ}
    (hrc : r < criticalRadius d) (L : ℝ) :
    logDriftFn r L = -Real.digamma ((d : ℝ) / 2) - Real.log 2 ↔ L = lStar r d :=
  ⟨fun h ↦ (strictAnti_logDriftFn hr).injective (h.trans (logDriftFn_lStar hr hrc).symm),
    fun h ↦ h ▸ logDriftFn_lStar hr hrc⟩

/-- Identification `alphaParam r d = alphaLambda (r / criticalRadius d)` on `(0, r_c(d))`. -/
theorem alphaParam_eq_alphaLambda_div {r : ℝ} (hr : 0 < r) {d : ℕ}
    (hrc : r < criticalRadius d) :
    alphaParam r d = alphaLambda (r / criticalRadius d) := by
  obtain ⟨hα0, hαeq⟩ := alphaLambda_spec (div_pos hr (criticalRadius_pos d))
    ((div_lt_one (criticalRadius_pos d)).mpr hrc)
  exact (alphaParam_unique hr hrc hα0 hαeq).symm

/-- `alphaLambda λ → 0` as `λ ↑ 1`. -/
theorem tendsto_alphaLambda_nhdsWithin_one :
    Tendsto alphaLambda (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hev_Ioo : ∀ᶠ lam : ℝ in nhdsWithin 1 (Set.Iio 1), lam ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one),
      self_mem_nhdsWithin] with lam h0 h1 using ⟨h0, h1⟩
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hev_Ioo] with lam ⟨h0, h1⟩ using hb.trans (alphaLambda_spec h0 h1).1
  · have hsq : Tendsto (fun lam : ℝ ↦ lam ^ 2) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
      simpa using ((continuous_pow 2).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    filter_upwards [hev_Ioo, hsq.eventually (eventually_gt_nhds (alphaRatio_lt_one hε))] with
      lam ⟨h0, h1⟩ hgt
    obtain ⟨hα0, hαeq⟩ := alphaLambda_spec h0 h1
    rw [← hαeq] at hgt
    by_contra hge; push Not at hge
    rcases hge.eq_or_lt with rfl | hgt_α
    · exact lt_irrefl _ hgt
    · exact absurd (strictAntiOn_alphaRatio_Ioi hε hα0 hgt_α) (not_lt_of_gt hgt)

/-- Proposition `cor:sync_log_stationary`(b) (critical divergence): `lStar r d → -∞` as
`r ↑ criticalRadius d`. -/
theorem tendsto_lStar_atBot (d : ℕ) :
    Tendsto (fun r : ℝ ↦ lStar r d)
      (nhdsWithin (criticalRadius d) (Set.Iio (criticalRadius d))) atBot := by
  have hrc_pos : 0 < criticalRadius d := criticalRadius_pos d
  have hdiv : Tendsto (fun r : ℝ ↦ r / criticalRadius d)
      (nhdsWithin (criticalRadius d) (Set.Iio (criticalRadius d))) (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 := (continuous_id.div_const (criticalRadius d)).tendsto (criticalRadius d)
      rw [id_eq, div_self hrc_pos.ne'] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using (div_lt_one hrc_pos).mpr hr
  have hα : Tendsto (fun r : ℝ ↦ alphaParam r d)
      (nhdsWithin (criticalRadius d) (Set.Iio (criticalRadius d))) (nhds 0) := by
    refine (tendsto_alphaLambda_nhdsWithin_one.comp hdiv).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hrc_pos), self_mem_nhdsWithin] with r hr0 hr1
    exact (alphaParam_eq_alphaLambda_div hr0 hr1).symm
  have hprod0 : Tendsto (fun r : ℝ ↦ 2 * r ^ 2 * alphaParam r d)
      (nhdsWithin (criticalRadius d) (Set.Iio (criticalRadius d))) (nhds 0) := by
    have hpoly : Tendsto (fun r : ℝ ↦ 2 * r ^ 2)
        (nhdsWithin (criticalRadius d) (Set.Iio (criticalRadius d)))
        (nhds (2 * criticalRadius d ^ 2)) :=
      ((continuous_const.mul (continuous_pow 2)).tendsto _).mono_left nhdsWithin_le_nhds
    simpa using hpoly.mul hα
  have hprod_pos : Tendsto (fun r : ℝ ↦ 2 * r ^ 2 * alphaParam r d)
      (nhdsWithin (criticalRadius d) (Set.Iio (criticalRadius d))) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hprod0 ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hrc_pos), self_mem_nhdsWithin] with r hr0 hr1
    exact mem_Ioi.mpr (mul_pos (mul_pos two_pos (sq_pos_of_pos hr0)) (alphaParam_spec hr0 hr1).1)
  exact Real.tendsto_log_nhdsGT_zero.comp hprod_pos

/-! ### 3. Stationary Log-Moments and Jensen Upper Bound (`cor:sync_log_stationary`) -/

/-- Integrability of `u ↦ logDriftFn r (log u.1)` under any probability measure `π` on `PosReal`
with integrable `|log u.1|`. -/
theorem integrable_logDriftFn_of_integrable_abs_log {r : ℝ} (hr : 0 < r) {π : Measure PosReal}
    [IsProbabilityMeasure π] (hint : Integrable (fun u : PosReal ↦ |Real.log u.1|) π) :
    Integrable (fun u : PosReal ↦ logDriftFn r (Real.log u.1)) π := by
  refine (hint.add (integrable_const (|Real.log 2| + |2 * Real.log r|))).mono'
    (((measurable_logDriftFn hr).comp
      (Real.measurable_log.comp measurable_subtype_coe)).aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, ← add_assoc]
  exact abs_logDriftFn_le hr (Real.log u.1)

/-- Proposition `cor:sync_log_stationary`(a): stationary drift expectation `-ψ(d / 2) - log 2`. -/
theorem integral_logDriftFn_of_invariant {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {π : Measure PosReal} [IsProbabilityMeasure π]
    (hinv : (scalarChainKernel r d).Invariant π)
    (hint : Integrable (fun u : PosReal ↦ |Real.log u.1|) π) :
    ∫ u : PosReal, logDriftFn r (Real.log u.1) ∂π = -Real.digamma ((d : ℝ) / 2) - Real.log 2 := by
  have _ : IsProbabilityMeasure (chiSquaredPosMeasure d) :=
    isProbabilityMeasure_chiSquaredPosMeasure hd
  have hint_log : Integrable (fun u : PosReal ↦ Real.log u.1) π :=
    hint.mono' (Real.measurable_log.comp measurable_subtype_coe).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by simp)
  have hint_H := integrable_logDriftFn_of_integrable_abs_log hr hint
  have hint_sum : Integrable (fun u : PosReal ↦ Real.log u.1 + logDriftFn r (Real.log u.1)) π :=
    hint_log.add hint_H
  have hbind := Measure.integral_bind (scalarChainKernel r d).aemeasurable
    (hinv.def.symm ▸ hint_log)
  rw [hinv.def] at hbind
  have hinner (u : PosReal) : ∫ v : PosReal, Real.log v.1 ∂(scalarChainKernel r d u) =
      (Real.log u.1 + logDriftFn r (Real.log u.1)) + (Real.digamma ((d : ℝ) / 2) + Real.log 2) := by
    have hm_step : Measurable (fun x : PosReal ↦
        (⟨rbfStepVariance r u.1 * x.1, mul_pos (rbfStepVariance_pos hr u.2) x.2⟩ : PosReal)) :=
      (measurable_const.mul measurable_subtype_coe).subtype_mk
    rw [scalarChainKernel_apply hr d u,
      integral_map (f := fun v : PosReal ↦ Real.log v.1) hm_step.aemeasurable
        (Real.measurable_log.comp measurable_subtype_coe).aestronglyMeasurable]
    have hfun : (fun x : PosReal ↦ Real.log (rbfStepVariance r u.1 * x.1)) =
        fun x : PosReal ↦ (Real.log u.1 + logDriftFn r (Real.log u.1)) + Real.log x.1 := by
      funext x
      rw [Real.log_mul (rbfStepVariance_pos hr u.2).ne' x.2.ne',
        logDriftFn_eq_log_sub hr (Real.log u.1), Real.exp_log u.2]; ring
    change ∫ x : PosReal, Real.log (rbfStepVariance r u.1 * x.1) ∂(chiSquaredPosMeasure d) = _
    rw [hfun, integral_add (integrable_const _) (integrable_log_chiSquaredPosMeasure hd),
      integral_const, probReal_univ, one_smul, integral_log_chiSquaredPosMeasure hd]
  simp_rw [hinner] at hbind
  rw [integral_add hint_sum (integrable_const _),
    integral_add hint_log hint_H, integral_const, probReal_univ, one_smul] at hbind
  linarith

/-- Proposition `cor:sync_log_stationary`(b) (Jensen upper bound): `∫ u, log u.1 ∂π ≤ lStar r d`. -/
theorem integral_log_le_lStar_of_invariant {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    (hrc : r < criticalRadius d) {π : Measure PosReal} [IsProbabilityMeasure π]
    (hinv : (scalarChainKernel r d).Invariant π)
    (hint : Integrable (fun u : PosReal ↦ |Real.log u.1|) π) :
    ∫ u : PosReal, Real.log u.1 ∂π ≤ lStar r d := by
  have hint_log : Integrable (fun u : PosReal ↦ Real.log u.1) π :=
    hint.mono' (Real.measurable_log.comp measurable_subtype_coe).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by simp)
  have hjensen := (strictConcaveOn_logDriftFn hr).concaveOn.le_map_integral
    (continuous_logDriftFn hr).continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) hint_log
    (integrable_logDriftFn_of_integrable_abs_log hr hint)
  rw [integral_logDriftFn_of_invariant hd hr hinv hint, ← logDriftFn_lStar hr hrc] at hjensen
  by_contra hgt; push Not at hgt
  exact absurd (strictAnti_logDriftFn hr hgt) (not_lt_of_ge hjensen)

/-- Proposition `cor:sync_log_stationary` (combined stationary log-moments and Jensen bound). -/
theorem stationary_log_moments {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    (hrc : r < criticalRadius d) {π : Measure PosReal} [IsProbabilityMeasure π]
    (hinv : (scalarChainKernel r d).Invariant π)
    (hint : Integrable (fun u : PosReal ↦ |Real.log u.1|) π) :
    Integrable (fun u : PosReal ↦ logDriftFn r (Real.log u.1)) π ∧
      ∫ u : PosReal, logDriftFn r (Real.log u.1) ∂π =
        -Real.digamma ((d : ℝ) / 2) - Real.log 2 ∧
      ∫ u : PosReal, Real.log u.1 ∂π ≤ lStar r d :=
  ⟨integrable_logDriftFn_of_integrable_abs_log hr hint,
    integral_logDriftFn_of_invariant hd hr hinv hint,
    integral_log_le_lStar_of_invariant hd hr hrc hinv hint⟩

/-! ### 4. Dimension Factorization at Matched Subcriticality (`cor:sync_subcrit_d_scaling`) -/

/-- Corollary `cor:sync_subcrit_d_scaling`: dimension factorization of `lStar` at `r = λ r_c(d)`. -/
theorem lStar_mul_criticalRadius {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (d : ℕ) :
    lStar (lam * criticalRadius d) d =
      Real.digamma ((d : ℝ) / 2) + 2 * Real.log 2 + Real.log (lam ^ 2 * alphaLambda lam) := by
  obtain ⟨h0, h1⟩ := hlam
  have hrc_pos : 0 < criticalRadius d := criticalRadius_pos d
  have hα_eq : alphaParam (lam * criticalRadius d) d = alphaLambda lam := by
    rw [alphaParam_eq_alphaLambda_div (mul_pos h0 hrc_pos) (by nlinarith),
      mul_div_cancel_right₀ _ hrc_pos.ne']
  have hα_pos : 0 < alphaLambda lam := (alphaLambda_spec h0 h1).1
  rw [lStar_def, hα_eq, show 2 * (lam * criticalRadius d) ^ 2 * alphaLambda lam =
      (2 * criticalRadius d ^ 2) * (lam ^ 2 * alphaLambda lam) by ring,
    Real.log_mul (by positivity) (by positivity), criticalRadius_sq,
    Real.log_mul two_ne_zero (by positivity), Real.log_mul two_ne_zero (Real.exp_pos _).ne',
    Real.log_exp]; ring

/-- Stationary Jensen bound at `r = λ * criticalRadius d` (`cor:sync_subcrit_d_scaling`). -/
theorem integral_log_le_subcrit_scaling {d : ℕ} (hd : 1 ≤ d) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {π : Measure PosReal} [IsProbabilityMeasure π]
    (hinv : (scalarChainKernel (lam * criticalRadius d) d).Invariant π)
    (hint : Integrable (fun u : PosReal ↦ |Real.log u.1|) π) :
    ∫ u : PosReal, Real.log u.1 ∂π ≤
      Real.digamma ((d : ℝ) / 2) + 2 * Real.log 2 + Real.log (lam ^ 2 * alphaLambda lam) := by
  rw [← lStar_mul_criticalRadius hlam d]
  exact integral_log_le_lStar_of_invariant hd (mul_pos hlam.1 (criticalRadius_pos d))
    (by nlinarith [hlam.2, criticalRadius_pos d]) hinv hint

/-! ### 5. Independent Gaussian Null Comparison (`rem:sync_indep_gaussian_comparison`) -/

/-- Squared Euclidean norm of `stdGaussian (EuclideanSpace ℝ (Fin d))` has law `χ²_d`. -/
theorem map_norm_sq_stdGaussian (d : ℕ) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ ‖x‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure d := by
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable,
    show ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) ∘ WithLp.toLp 2) =
      fun y : Fin d → ℝ ↦ ∑ i : Fin d, y i ^ 2 from
      funext fun y ↦ EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 y)]
  simpa [Fintype.card_fin] using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin d) 1

private theorem map_sub_prod_stdGaussian (d : ℕ) :
    ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 - p.2) =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt 2 • x) := by
  set E := EuclideanSpace ℝ (Fin d)
  set μ := ProbabilityTheory.stdGaussian E
  have _ : IsProbabilityMeasure ((μ.prod μ).map (fun p : E × E ↦ p.1 - p.2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have _ : IsProbabilityMeasure (μ.map (fun x : E ↦ Real.sqrt 2 • x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  apply Measure.ext_of_charFun; funext t
  rw [MeasureTheory.charFun_map_smul, ProbabilityTheory.charFun_stdGaussian,
    MeasureTheory.charFun_apply,
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  have hsplit : (fun p : E × E ↦ Complex.exp ((⟪p.1 - p.2, t⟫ : ℝ) * Complex.I)) =
      fun p : E × E ↦ Complex.exp ((⟪p.1, t⟫ : ℝ) * Complex.I) *
        Complex.exp ((⟪p.2, -t⟫ : ℝ) * Complex.I) := by
    funext p; rw [← Complex.exp_add, inner_sub_left, inner_neg_right]; congr 1; push_cast; ring
  rw [hsplit, MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
    (fun x : E ↦ Complex.exp ((⟪x, t⟫ : ℝ) * Complex.I))
    (fun y : E ↦ Complex.exp ((⟪y, -t⟫ : ℝ) * Complex.I)),
    ← MeasureTheory.charFun_apply, ← MeasureTheory.charFun_apply,
    ProbabilityTheory.charFun_stdGaussian, ProbabilityTheory.charFun_stdGaussian,
    ← Complex.exp_add, norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hsq : (Real.sqrt 2 * ‖t‖) ^ 2 = 2 * ‖t‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  congr 1; rw [← Complex.ofReal_pow (Real.sqrt 2 * ‖t‖) 2, hsq]; push_cast; ring

/-- Corollary `rem:sync_indep_gaussian_comparison`: for independent `Z̃₁, Z̃₂ ~ 𝒩(0, I_d)`,
`‖Z̃₁ - Z̃₂‖ ^ 2` has law `2 χ²_d`. -/
theorem map_sq_dist_prod_stdGaussian (d : ℕ) :
    ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.1 - p.2‖ ^ 2) =
      (TauCeti.Probability.chiSquaredMeasure d).map (fun x : ℝ ↦ 2 * x) := by
  have hcomp : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.1 - p.2‖ ^ 2) =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) ∘ (fun p ↦ p.1 - p.2) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_sub_prod_stdGaussian d,
    Measure.map_map (by fun_prop) (by fun_prop), ← map_norm_sq_stdGaussian d,
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.map_congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, Real.sq_sqrt zero_le_two]

/-- Benchmark identity `ψ(d / 2) + 2 * log 2 = log (2 * criticalRadius d ^ 2)`
(`eq:sync_indep_gaussian_logv`). -/
theorem digamma_add_two_mul_log_two_eq_log_criticalRadius (d : ℕ) :
    Real.digamma ((d : ℝ) / 2) + 2 * Real.log 2 = Real.log (2 * criticalRadius d ^ 2) := by
  rw [criticalRadius_sq, Real.log_mul two_ne_zero (by positivity),
    Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring

/-- Corollary `rem:sync_indep_gaussian_comparison` (`eq:sync_indep_gaussian_logv`): for `1 ≤ d`,
`𝔼[log ‖Z̃₁ - Z̃₂‖ ^ 2] = ψ(d / 2) + 2 * log 2`. -/
theorem integral_log_sq_dist_prod_stdGaussian {d : ℕ} (hd : 1 ≤ d) :
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), Real.log (‖p.1 - p.2‖ ^ 2)
        ∂((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      Real.digamma ((d : ℝ) / 2) + 2 * Real.log 2 := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure d) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hd0.le
  have h1 := integral_map (μ := (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))))
    (φ := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.1 - p.2‖ ^ 2)
    (f := Real.log) (by fun_prop) Real.measurable_log.aestronglyMeasurable
  rw [← h1, map_sq_dist_prod_stdGaussian d,
    integral_map (by fun_prop) Real.measurable_log.aestronglyMeasurable]
  have hae : (fun x : ℝ ↦ Real.log (2 * x)) =ᵐ[TauCeti.Probability.chiSquaredMeasure d]
      fun x : ℝ ↦ Real.log 2 + Real.log x := by
    filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hd0] with x hx
    exact Real.log_mul two_ne_zero hx.ne'
  rw [integral_congr_ae hae,
    integral_add (integrable_const _) (integrable_log_chiSquaredMeasure hd),
    integral_const, probReal_univ, one_smul, integral_log_chiSquaredMeasure hd]; ring

/-- Equivalent form `𝔼[log ‖Z̃₁ - Z̃₂‖ ^ 2] = log (2 * criticalRadius d ^ 2)`. -/
theorem integral_log_sq_dist_prod_stdGaussian_eq_log_criticalRadius {d : ℕ} (hd : 1 ≤ d) :
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), Real.log (‖p.1 - p.2‖ ^ 2)
        ∂((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      Real.log (2 * criticalRadius d ^ 2) :=
  (integral_log_sq_dist_prod_stdGaussian hd).trans
    (digamma_add_two_mul_log_two_eq_log_criticalRadius d)

/-- Defining product identity `λ ^ 2 * alphaLambda λ = 1 - exp (-alphaLambda λ)` on `(0, 1)`. -/
theorem mul_sq_alphaLambda_eq_one_sub_exp {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    lam ^ 2 * alphaLambda lam = 1 - Real.exp (-alphaLambda lam) := by
  obtain ⟨hα0, hαeq⟩ := alphaLambda_spec hlam.1 hlam.2
  rw [alphaRatio_def, div_eq_iff hα0.ne'] at hαeq; exact hαeq.symm

/-- Strict negativity of the dimension-independent Jensen deficit `log (λ ^ 2 * alphaLambda λ) < 0`.
-/
theorem log_mul_sq_alphaLambda_neg {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (lam ^ 2 * alphaLambda lam) < 0 := by
  refine Real.log_neg (mul_pos (sq_pos_of_pos hlam.1) (alphaLambda_spec hlam.1 hlam.2).1) ?_
  rw [mul_sq_alphaLambda_eq_one_sub_exp hlam]; linarith [Real.exp_pos (-alphaLambda lam)]

/-- Corollary `rem:sync_indep_gaussian_comparison` (`eq:sync_indep_gaussian_deficit`): strict
dimension-independent deficit `log (λ ^ 2 * alphaLambda λ) < 0` below the independent benchmark. -/
theorem lStar_sub_indep_gaussian_log_dist {d : ℕ} (hd : 1 ≤ d) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    lStar (lam * criticalRadius d) d - (Real.digamma ((d : ℝ) / 2) + 2 * Real.log 2) =
        Real.log (lam ^ 2 * alphaLambda lam) ∧
      lStar (lam * criticalRadius d) d -
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), Real.log (‖p.1 - p.2‖ ^ 2)
            ∂((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).prod
              (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))) =
        Real.log (lam ^ 2 * alphaLambda lam) ∧
      Real.log (lam ^ 2 * alphaLambda lam) < 0 := by
  have hsub : lStar (lam * criticalRadius d) d - (Real.digamma ((d : ℝ) / 2) + 2 * Real.log 2) =
      Real.log (lam ^ 2 * alphaLambda lam) := by rw [lStar_mul_criticalRadius hlam d]; ring
  exact ⟨hsub, by rwa [integral_log_sq_dist_prod_stdGaussian hd], log_mul_sq_alphaLambda_neg hlam⟩

/-- Corollary `rem:sync_indep_gaussian_comparison`: `log (λ ^ 2 * alphaLambda λ) → -∞` as `λ ↑ 1`.
-/
theorem tendsto_log_mul_sq_alphaLambda_atBot :
    Tendsto (fun lam : ℝ ↦ Real.log (lam ^ 2 * alphaLambda lam))
      (nhdsWithin 1 (Set.Iio 1)) atBot := by
  have hprod0 : Tendsto (fun lam : ℝ ↦ lam ^ 2 * alphaLambda lam)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hsq : Tendsto (fun lam : ℝ ↦ lam ^ 2) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
      simpa using ((continuous_pow 2).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using hsq.mul tendsto_alphaLambda_nhdsWithin_one
  refine Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hprod0 ?_)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
    lam h0 h1 using mem_Ioi.mpr (mul_pos (sq_pos_of_pos h0) (alphaLambda_spec h0 h1).1)

/-- Corollary `rem:sync_indep_gaussian_comparison` (coupling persistence): at
`r = λ * criticalRadius d` (`1 ≤ d`, `λ ∈ (0, 1)`), no stationary law `π` of `scalarChainKernel`
with integrable `|log u|` can coincide with the independent Gaussian squared-distance law. -/
theorem stationary_sqDist_ne_indep_gaussian {d : ℕ} (hd : 1 ≤ d) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {π : Measure PosReal} [IsProbabilityMeasure π]
    (hinv : (scalarChainKernel (lam * criticalRadius d) d).Invariant π)
    (hint : Integrable (fun u : PosReal ↦ |Real.log u.1|) π) :
    π.map Subtype.val ≠
      ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))).map
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.1 - p.2‖ ^ 2) := by
  intro heq
  have hlhs : ∫ x : ℝ, Real.log x ∂(π.map Subtype.val) ≤
      Real.digamma ((d : ℝ) / 2) + 2 * Real.log 2 + Real.log (lam ^ 2 * alphaLambda lam) := by
    rw [integral_map measurable_subtype_coe.aemeasurable Real.measurable_log.aestronglyMeasurable]
    exact integral_log_le_subcrit_scaling hd hlam hinv hint
  have hrhs : ∫ x : ℝ, Real.log x ∂(π.map Subtype.val) =
      Real.digamma ((d : ℝ) / 2) + 2 * Real.log 2 := by
    rw [heq, integral_map (by fun_prop) Real.measurable_log.aestronglyMeasurable,
      integral_log_sq_dist_prod_stdGaussian hd]
  linarith [log_mul_sq_alphaLambda_neg hlam]

end Papers.arxiv_2606_08218
