module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_06182.PlanarCounterexample
public import Papers.arxiv_2608_06182.Setup

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Almost-Sure Divergence of Same-Sample SEG with DSEG Step Sizes

This module formalizes the counterexample showing that double step-size extragradient (`DSEG`)
step sizes fail to yield convergence for same-sample stochastic extragradient (`S-SEG`), even for
the planar skew rotation with a unique Minty variational inequality solution, uniform sample
Lipschitzness, and unbiased finite-sum sampling: both the last iterate `x_k` and the
`γ`-weighted averaged extrapolated iterate `weightedAvg γ xHat N` diverge in norm to `+∞` almost
surely.

## Main declarations

- `Papers.arxiv_2608_06182.same_sample_dseg_gamma_average_divergence`: existence, for every
  `0 < η < 1 / 10`, of a two-sample planar stochastic VIP (`planarSampleOp ρ 0` with mean `rotJ`)
  and `k0 > 1` whose DSEG step sizes `γHat k = 1 / Real.log (k + k0)` and
  `γ k = η / (k + k0)` satisfy all DSEG summability conditions while for every nonzero `x0`, both
  `‖x k ω‖ → ∞` and `‖weightedAvg γ (fun j ↦ xHat j ω) N‖ → ∞` almost surely under
  `iidBitMeasure`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2608.06182v1`):

- `\label{subsection:DSEG-fails-to-fix-S-SEG}` and
  `\label{theorem:same-sample-DSEG-gamma-average-divergence}` (lines 2201–2401):
  `Papers.arxiv_2608_06182.same_sample_dseg_gamma_average_divergence`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_06182

/-! ### Mean-Value Asymptotics for DSEG Step Sizes -/

section StepSizeAsymptotics

private lemma three_le_add_cast (k : ℕ) {k0 : ℕ} (hk0 : 3 ≤ k0) :
    (3 : ℝ) ≤ (k : ℝ) + (k0 : ℝ) := by
  exact_mod_cast (by omega : 3 ≤ k + k0)

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  have hlt : Real.exp 1 < x := Real.exp_one_lt_three.trans_le hx
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt

private lemma log_pos_of_three_le {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log x :=
  zero_lt_one.trans (one_lt_log_of_three_le hx)

private lemma log_gt_one_cast {k0 : ℕ} (hk0 : 3 ≤ k0) (k : ℕ) :
    1 < Real.log ((k : ℝ) + (k0 : ℝ)) :=
  one_lt_log_of_three_le (three_le_add_cast k hk0)

private lemma log_pos_cast {k0 : ℕ} (hk0 : 3 ≤ k0) (k : ℕ) :
    0 < Real.log ((k : ℝ) + (k0 : ℝ)) :=
  zero_lt_one.trans (log_gt_one_cast hk0 k)

private lemma mvt_step_bounds {F f : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Ici (3 : ℝ), HasDerivAt F (f x) x)
    (hanti : AntitoneOn f (Set.Ici (3 : ℝ))) {x : ℝ} (hx : 3 ≤ x) :
    f (x + 1) ≤ F (x + 1) - F x ∧ F (x + 1) - F x ≤ f x := by
  have hsub : Set.Icc x (x + 1) ⊆ Set.Ici (3 : ℝ) := fun y hy ↦ hx.trans hy.1
  have hcont : ContinuousOn F (Set.Icc x (x + 1)) :=
    fun y hy ↦ (hderiv y (hsub hy)).continuousAt.continuousWithinAt
  have hdiff : ∀ y ∈ Set.Ioo x (x + 1), HasDerivAt F (f y) y :=
    fun y hy ↦ hderiv y (hsub (Set.Ioo_subset_Icc_self hy))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F f (by linarith : x < x + 1) hcont hdiff
  have hfeq : f c = F (x + 1) - F x := by rw [hslope, add_sub_cancel_left, div_one]
  have hc_mem : c ∈ Set.Ici (3 : ℝ) := hsub (Set.Ioo_subset_Icc_self hc)
  rw [← hfeq]
  exact ⟨hanti hc_mem (by linarith : (3 : ℝ) ≤ x + 1) hc.2.le, hanti hx hc_mem hc.1.le⟩

private lemma exists_limit_sum_sub_of_mvt {F f : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Ici (3 : ℝ), HasDerivAt F (f x) x)
    (hanti : AntitoneOn f (Set.Ici (3 : ℝ))) (hf_nn : ∀ x ≥ (3 : ℝ), 0 ≤ f x)
    {k0 : ℕ} (hk0 : 3 ≤ k0) :
    ∃ c : ℝ, Tendsto (fun N ↦
      (∑ k ∈ Finset.range N, f ((k : ℝ) + (k0 : ℝ))) -
        (F ((N : ℝ) + (k0 : ℝ)) - F (k0 : ℝ))) atTop (𝓝 c) := by
  let d : ℕ → ℝ := fun N ↦
    (∑ k ∈ Finset.range N, f ((k : ℝ) + (k0 : ℝ))) - (F ((N : ℝ) + (k0 : ℝ)) - F (k0 : ℝ))
  have hstep : ∀ k : ℕ, 0 ≤ d (k + 1) - d k ∧
      d (k + 1) - d k ≤ f ((k : ℝ) + (k0 : ℝ)) - f (((k + 1 : ℕ) : ℝ) + (k0 : ℝ)) := by
    intro k
    have hm := mvt_step_bounds hderiv hanti (three_le_add_cast k hk0)
    have hcast : ((k + 1 : ℕ) : ℝ) + (k0 : ℝ) = ((k : ℝ) + (k0 : ℝ)) + 1 := by push_cast; ring
    have hdiff : d (k + 1) - d k =
        f ((k : ℝ) + (k0 : ℝ)) -
          (F (((k : ℝ) + (k0 : ℝ)) + 1) - F ((k : ℝ) + (k0 : ℝ))) := by
      dsimp only [d]; rw [Finset.sum_range_succ, ← hcast]; ring
    rw [hdiff, hcast]
    exact ⟨sub_nonneg.mpr hm.2, sub_le_sub_left hm.1 _⟩
  have hd_mono : Monotone d := monotone_nat_of_le_succ fun k ↦ sub_nonneg.mp (hstep k).1
  have hd_bdd : BddAbove (Set.range d) := by
    refine ⟨f (k0 : ℝ), ?_⟩
    rintro _ ⟨N, rfl⟩
    have htele_d : ∑ k ∈ Finset.range N, (d (k + 1) - d k) = d N - d 0 :=
      Finset.sum_range_sub d N
    have htele_f : ∑ k ∈ Finset.range N,
        (f ((k : ℝ) + (k0 : ℝ)) - f (((k + 1 : ℕ) : ℝ) + (k0 : ℝ))) =
        f (k0 : ℝ) - f ((N : ℝ) + (k0 : ℝ)) := by
      have h := congrArg Neg.neg (Finset.sum_range_sub (fun j : ℕ ↦ f ((j : ℝ) + (k0 : ℝ))) N)
      rw [← Finset.sum_neg_distrib, neg_sub, Nat.cast_zero, zero_add] at h
      simpa only [neg_sub] using h
    have h1 : d N - d 0 ≤ f (k0 : ℝ) - f ((N : ℝ) + (k0 : ℝ)) :=
      htele_d ▸ (Finset.sum_le_sum fun k _ ↦ (hstep k).2).trans_eq htele_f
    have hd0 : d 0 = 0 := by simp [d]
    have hfn_nn : 0 ≤ f ((N : ℝ) + (k0 : ℝ)) := hf_nn _ (three_le_add_cast N hk0)
    linarith
  exact ⟨⨆ N, d N, tendsto_atTop_ciSup hd_mono hd_bdd⟩

private lemma hasDerivAt_log_inv_neg {x : ℝ} (hx : 3 ≤ x) :
    HasDerivAt (fun t ↦ -(Real.log t)⁻¹) (1 / (x * (Real.log x) ^ 2)) x := by
  have hx_pos : (0 : ℝ) < x := by linarith
  have hd := ((Real.hasDerivAt_log hx_pos.ne').inv (log_pos_of_three_le hx).ne').neg
  exact hd.congr_deriv (by field_simp)

private lemma hasDerivAt_log_log {x : ℝ} (hx : 3 ≤ x) :
    HasDerivAt (fun t ↦ Real.log (Real.log t)) (1 / (x * Real.log x)) x := by
  have hx_pos : (0 : ℝ) < x := by linarith
  have hd := (Real.hasDerivAt_log (log_pos_of_three_le hx).ne').comp x
    (Real.hasDerivAt_log hx_pos.ne')
  exact hd.congr_deriv (by field_simp)

private lemma antitoneOn_inv : AntitoneOn (fun x : ℝ ↦ x⁻¹) (Set.Ici (3 : ℝ)) :=
  fun x hx _ _ hxy ↦ inv_anti₀ (by linarith [Set.mem_Ici.mp hx]) hxy

private lemma antitoneOn_inv_mul_log :
    AntitoneOn (fun x : ℝ ↦ 1 / (x * Real.log x)) (Set.Ici (3 : ℝ)) := by
  intro x hx y _ hxy
  have hx_pos : (0 : ℝ) < x := by linarith [Set.mem_Ici.mp hx]
  have hlogx : 0 < Real.log x := log_pos_of_three_le hx
  exact one_div_le_one_div_of_le (mul_pos hx_pos hlogx)
    (mul_le_mul hxy (Real.log_le_log hx_pos hxy) hlogx.le (hx_pos.trans_le hxy).le)

private lemma antitoneOn_inv_mul_log_sq :
    AntitoneOn (fun x : ℝ ↦ 1 / (x * (Real.log x) ^ 2)) (Set.Ici (3 : ℝ)) := by
  intro x hx y _ hxy
  have hx_pos : (0 : ℝ) < x := by linarith [Set.mem_Ici.mp hx]
  have hlogx : 0 < Real.log x := log_pos_of_three_le hx
  have hsq : (Real.log x) ^ 2 ≤ (Real.log y) ^ 2 :=
    pow_le_pow_left₀ hlogx.le (Real.log_le_log hx_pos hxy) 2
  exact one_div_le_one_div_of_le (mul_pos hx_pos (sq_pos_of_pos hlogx))
    (mul_le_mul hxy hsq (sq_nonneg _) (hx_pos.trans_le hxy).le)

private lemma log_add_one_le_two_mul_log {x : ℝ} (hx : 3 ≤ x) :
    Real.log (x + 1) ≤ 2 * Real.log x := by
  calc Real.log (x + 1) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
    _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num

private lemma tendsto_log_add_cast (k0 : ℕ) :
    Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + (k0 : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_log_succ_sub_log {k0 : ℕ} (hk0 : 3 ≤ k0) :
    Tendsto (fun N : ℕ ↦ Real.log (((N + 1 : ℕ) : ℝ) + (k0 : ℝ)) -
      Real.log ((N : ℝ) + (k0 : ℝ))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (k0 : ℝ))))) ?_ ?_
  · intro N
    dsimp only
    have hge := three_le_add_cast N hk0
    have hcast : ((N + 1 : ℕ) : ℝ) + (k0 : ℝ) = ((N : ℝ) + (k0 : ℝ)) + 1 := by push_cast; ring
    rw [hcast]
    exact sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  · intro N
    dsimp only
    have hge := three_le_add_cast N hk0
    have hm := mvt_step_bounds (fun x hx ↦ Real.hasDerivAt_log (by linarith [Set.mem_Ici.mp hx]))
      antitoneOn_inv hge
    have hcast : ((N + 1 : ℕ) : ℝ) + (k0 : ℝ) = ((N : ℝ) + (k0 : ℝ)) + 1 := by push_cast; ring
    rw [hcast, one_div]
    exact hm.2

private lemma tendsto_log_succ_div_log {k0 : ℕ} (hk0 : 3 ≤ k0) :
    Tendsto (fun N : ℕ ↦ Real.log (((N + 1 : ℕ) : ℝ) + (k0 : ℝ)) /
      Real.log ((N : ℝ) + (k0 : ℝ))) atTop (𝓝 1) := by
  have hq := (tendsto_log_succ_sub_log hk0).div_atTop (tendsto_log_add_cast k0)
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hq
  rw [add_zero] at h1
  refine h1.congr fun N ↦ ?_
  have hne := (log_pos_cast hk0 N).ne'
  field_simp [hne]
  ring

private lemma tendsto_sum_inv_sub_log {k0 : ℕ} (hk0 : 3 ≤ k0) :
    ∃ c : ℝ, Tendsto (fun N ↦
      (∑ k ∈ Finset.range N, 1 / ((k : ℝ) + (k0 : ℝ))) -
        Real.log ((N : ℝ) + (k0 : ℝ))) atTop (𝓝 c) := by
  obtain ⟨c', hc'⟩ := exists_limit_sum_sub_of_mvt
    (fun x hx ↦ Real.hasDerivAt_log (by linarith [Set.mem_Ici.mp hx]))
    antitoneOn_inv (fun x hx ↦ inv_nonneg.mpr (by linarith)) hk0
  refine ⟨c' - Real.log (k0 : ℝ), (hc'.sub_const (Real.log (k0 : ℝ))).congr fun N ↦ ?_⟩
  simp only [one_div]; ring

private lemma tendsto_sum_gammas_div_log {η : ℝ} {k0 : ℕ} (hk0 : 3 ≤ k0) :
    Tendsto (fun N ↦ (∑ k ∈ Finset.range (N + 1), η / ((k : ℝ) + (k0 : ℝ))) /
      Real.log ((N : ℝ) + (k0 : ℝ))) atTop (𝓝 η) := by
  obtain ⟨c, hc⟩ := tendsto_sum_inv_sub_log hk0
  have hdiv : Tendsto (fun N ↦
      ((∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + (k0 : ℝ))) -
        Real.log (((N + 1 : ℕ) : ℝ) + (k0 : ℝ))) /
        Real.log (((N + 1 : ℕ) : ℝ) + (k0 : ℝ))) atTop (𝓝 0) :=
    (hc.comp (tendsto_add_atTop_nat 1)).div_atTop
      ((tendsto_log_add_cast k0).comp (tendsto_add_atTop_nat 1))
  have hratio : Tendsto (fun N ↦
      (∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + (k0 : ℝ))) /
        Real.log (((N + 1 : ℕ) : ℝ) + (k0 : ℝ))) atTop (𝓝 1) := by
    have h2 := hdiv.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at h2
    refine h2.congr fun N ↦ ?_
    have hne := (log_pos_cast hk0 (N + 1)).ne'
    field_simp [hne]; ring
  have hmul := (hratio.mul (tendsto_log_succ_div_log hk0)).const_mul η
  rw [mul_one, mul_one] at hmul
  refine hmul.congr fun N ↦ ?_
  have hne := (log_pos_cast hk0 (N + 1)).ne'
  rw [show ∑ k ∈ Finset.range (N + 1), η / ((k : ℝ) + (k0 : ℝ)) =
      η * ∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + (k0 : ℝ)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
  field_simp [hne]

private lemma tendsto_sum_gamma_gammaHat_sub_log_log {η : ℝ} {k0 : ℕ} (hk0 : 3 ≤ k0) :
    ∃ c : ℝ, Tendsto (fun N ↦
      (∑ k ∈ Finset.range N, (η / ((k : ℝ) + (k0 : ℝ))) *
        (1 / Real.log ((k : ℝ) + (k0 : ℝ)))) -
        η * Real.log (Real.log ((N : ℝ) + (k0 : ℝ)))) atTop (𝓝 c) := by
  obtain ⟨c', hc'⟩ := exists_limit_sum_sub_of_mvt (fun x hx ↦ hasDerivAt_log_log hx)
    antitoneOn_inv_mul_log (fun x hx ↦ by
      have := log_pos_of_three_le hx; positivity) hk0
  refine ⟨η * (c' - Real.log (Real.log (k0 : ℝ))),
    ((hc'.sub_const (Real.log (Real.log (k0 : ℝ)))).const_mul η).congr fun N ↦ ?_⟩
  rw [mul_sub, mul_sub, Finset.mul_sum]
  have hsum : ∑ k ∈ Finset.range N, η * (1 / (((k : ℝ) + (k0 : ℝ)) *
      Real.log ((k : ℝ) + (k0 : ℝ)))) =
      ∑ k ∈ Finset.range N, (η / ((k : ℝ) + (k0 : ℝ))) *
        (1 / Real.log ((k : ℝ) + (k0 : ℝ))) :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [one_div]; rw [mul_inv]; ring
  rw [hsum]; ring

private lemma not_summable_gamma_gammaHat {η : ℝ} (hη₀ : 0 < η) {k0 : ℕ} (hk0 : 3 ≤ k0) :
    ¬ Summable (fun k : ℕ ↦ (η / ((k : ℝ) + (k0 : ℝ))) *
      (1 / Real.log ((k : ℝ) + (k0 : ℝ)))) := by
  obtain ⟨c, hc⟩ := tendsto_sum_gamma_gammaHat_sub_log_log (η := η) hk0
  intro hsum
  have hlog2_top : Tendsto (fun N : ℕ ↦ η * Real.log (Real.log ((N : ℝ) + (k0 : ℝ))))
      atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_log_add_cast k0)).const_mul_atTop hη₀
  have htop : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      (η / ((k : ℝ) + (k0 : ℝ))) * (1 / Real.log ((k : ℝ) + (k0 : ℝ)))) atTop atTop :=
    (hc.add_atTop hlog2_top).congr fun N ↦ by ring
  exact not_tendsto_nhds_of_tendsto_atTop htop _ hsum.hasSum.tendsto_sum_nat

private lemma summable_gamma_sq (η : ℝ) (k0 : ℕ) :
    Summable (fun k : ℕ ↦ (η / ((k : ℝ) + (k0 : ℝ))) ^ 2) := by
  have hbase : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
    simpa only [Real.rpow_two] using Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2)
  have hshift : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + (k0 : ℝ)) ^ 2) :=
    ((summable_nat_add_iff k0).mpr hbase).congr fun k ↦ by push_cast; rfl
  exact (hshift.mul_left (η ^ 2)).congr fun k ↦ by
    rw [div_pow, mul_one_div]

private lemma summable_gamma_gammaHat_sq {η : ℝ} {k0 : ℕ} (hk0 : 4 ≤ k0) :
    Summable (fun k : ℕ ↦ (η / ((k : ℝ) + (k0 : ℝ))) *
      (1 / Real.log ((k : ℝ) + (k0 : ℝ))) ^ 2) := by
  have hk0_3 : 3 ≤ k0 := by omega
  have hk0_cast : (4 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hk0
  let S : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + (k0 : ℝ)) * (Real.log ((k : ℝ) + (k0 : ℝ))) ^ 2)
  let g : ℕ → ℝ := fun j ↦ -(Real.log ((j : ℝ) + ((k0 : ℝ) - 1)))⁻¹
  have hS_nn : ∀ k, 0 ≤ S k := fun k ↦ by
    have := log_pos_cast hk0_3 k; positivity
  have hg_step : ∀ k : ℕ, S k ≤ g (k + 1) - g k := fun k ↦ by
    have hx : (3 : ℝ) ≤ (k : ℝ) + ((k0 : ℝ) - 1) := by
      linarith [show (0 : ℝ) ≤ k by positivity]
    have hm := (mvt_step_bounds (fun x hx' ↦ hasDerivAt_log_inv_neg hx')
      antitoneOn_inv_mul_log_sq hx).1
    have h1 : ((k + 1 : ℕ) : ℝ) + ((k0 : ℝ) - 1) = (k : ℝ) + (k0 : ℝ) := by push_cast; ring
    have h2 : (k : ℝ) + ((k0 : ℝ) - 1) + 1 = (k : ℝ) + (k0 : ℝ) := by ring
    dsimp only [S, g]
    rwa [h1, ← h2]
  have hS_sum : Summable S := by
    have hk0_sub : (3 : ℝ) ≤ (k0 : ℝ) - 1 := by linarith
    refine summable_of_sum_range_le (c := (Real.log ((k0 : ℝ) - 1))⁻¹) hS_nn fun N ↦ ?_
    have hlogN : 0 ≤ Real.log ((N : ℝ) + ((k0 : ℝ) - 1)) :=
      (log_pos_of_three_le (by linarith [show (0 : ℝ) ≤ N by positivity])).le
    have hgN : g N ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr hlogN)
    calc ∑ k ∈ Finset.range N, S k
        ≤ ∑ k ∈ Finset.range N, (g (k + 1) - g k) := Finset.sum_le_sum fun k _ ↦ hg_step k
      _ = g N - g 0 := Finset.sum_range_sub g N
      _ ≤ (Real.log ((k0 : ℝ) - 1))⁻¹ := by
          dsimp only [g]; rw [Nat.cast_zero, zero_add]; linarith
  exact (hS_sum.mul_left η).congr fun k ↦ by
    dsimp only [S]; rw [one_div_pow, div_mul_div_comm, mul_one, mul_one_div]

private lemma gammaHat_sub_succ_le {k0 : ℕ} (hk0 : 3 ≤ k0) (k : ℕ) :
    0 ≤ 1 / Real.log ((k : ℝ) + (k0 : ℝ)) - 1 / Real.log (((k + 1 : ℕ) : ℝ) + (k0 : ℝ)) ∧
      1 / Real.log ((k : ℝ) + (k0 : ℝ)) - 1 / Real.log (((k + 1 : ℕ) : ℝ) + (k0 : ℝ)) ≤
        1 / (((k : ℝ) + (k0 : ℝ)) * (Real.log ((k : ℝ) + (k0 : ℝ))) ^ 2) := by
  have hk_ge := three_le_add_cast k hk0
  have hlog1 := log_pos_cast hk0 k
  have hcast : ((k + 1 : ℕ) : ℝ) + (k0 : ℝ) = ((k : ℝ) + (k0 : ℝ)) + 1 := by push_cast; ring
  have hlog2 : Real.log ((k : ℝ) + (k0 : ℝ)) ≤ Real.log (((k : ℝ) + (k0 : ℝ)) + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hm := (mvt_step_bounds (fun x hx ↦ hasDerivAt_log_inv_neg hx)
    antitoneOn_inv_mul_log_sq hk_ge).2
  rw [hcast]
  refine ⟨sub_nonneg.mpr (one_div_le_one_div_of_le hlog1 hlog2), ?_⟩
  simp only [one_div] at hm ⊢; linarith

private lemma summable_log_rpow_div_sq {k0 : ℕ} (hk0 : 3 ≤ k0) {q : ℝ} (hq : 0 < q) :
    Summable (fun k : ℕ ↦ (Real.log ((k : ℝ) + (k0 : ℝ))) ^ (2 * q) /
      ((k : ℝ) + (k0 : ℝ)) ^ 2) := by
  have hlo := (isLittleO_log_rpow_atTop (r := 1 / (4 * q)) (by positivity)).bound
    (show (0 : ℝ) < 1 by norm_num)
  rw [eventually_atTop] at hlo
  obtain ⟨M, hM⟩ := hlo
  have hbase : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + (k0 : ℝ)) ^ (3 / 2 : ℝ)) := by
    have h1 := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    exact ((summable_nat_add_iff k0).mpr h1).congr fun k ↦ by push_cast; rfl
  refine Summable.of_norm_bounded_eventually_nat hbase ?_
  obtain ⟨N0, hN0⟩ := exists_nat_ge M
  rw [eventually_atTop]
  refine ⟨N0, fun k hk ↦ ?_⟩
  have hk_ge := three_le_add_cast k hk0
  have hx_ge_M : M ≤ (k : ℝ) + (k0 : ℝ) := by
    have h1 : (N0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2 : (0 : ℝ) ≤ (k0 : ℝ) := Nat.cast_nonneg k0
    linarith
  have hx_pos : (0 : ℝ) < (k : ℝ) + (k0 : ℝ) := by linarith
  have hlog_pos := log_pos_cast hk0 k
  have hbound := hM ((k : ℝ) + (k0 : ℝ)) hx_ge_M
  rw [one_mul, Real.norm_of_nonneg hlog_pos.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hbound
  have hpow : (Real.log ((k : ℝ) + (k0 : ℝ))) ^ (2 * q) ≤
      (((k : ℝ) + (k0 : ℝ)) ^ (1 / (4 * q))) ^ (2 * q) :=
    Real.rpow_le_rpow hlog_pos.le hbound (by positivity)
  have hpow_eq : (((k : ℝ) + (k0 : ℝ)) ^ (1 / (4 * q))) ^ (2 * q) =
      ((k : ℝ) + (k0 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul hx_pos.le]
    congr 1; field_simp; norm_num
  rw [hpow_eq] at hpow
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hlog_pos.le _) (sq_nonneg _))]
  calc (Real.log ((k : ℝ) + (k0 : ℝ))) ^ (2 * q) / ((k : ℝ) + (k0 : ℝ)) ^ 2
      ≤ ((k : ℝ) + (k0 : ℝ)) ^ (1 / 2 : ℝ) / ((k : ℝ) + (k0 : ℝ)) ^ 2 := by gcongr
    _ = 1 / ((k : ℝ) + (k0 : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_two, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le,
        ← Real.rpow_add hx_pos, show (1 / 2 + -(2 : ℝ)) = -(3 / 2 : ℝ) by norm_num,
        Real.rpow_neg hx_pos.le, one_div]

end StepSizeAsymptotics

/-! ### Same-Sample SEG on the Planar Counterexample -/

section PlanarDSEGProcess

private lemma meanOperator_planarSampleOp (ρ : ℝ) :
    meanOperator (planarSampleOp ρ 0) = rotJ := by
  funext x
  rw [meanOperator_apply, Fin.sum_univ_two, Nat.cast_ofNat, ← one_div]
  exact mean_planarSampleOp ρ 0 x

private lemma isMartingaleDifference_signOfIdx :
    IsMartingaleDifference (fun k (ω : ℕ → Fin 2) ↦ signOfIdx (ω k))
      iidBitFiltration iidBitMeasure := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ integrable_signOfIdx_iidBitMeasure k,
    fun k ↦ condExp_signOfIdx_iidBitFiltration k⟩
  exact ((measurable_of_finite signOfIdx).comp
    (measurable_iidBitFiltration_of_lt (Nat.lt_succ_self k))).stronglyMeasurable

private lemma stronglyAdapted_dsegIter (ρ : ℝ) (γHat γ : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin 2)) :
    let F_samp := planarSampleOp ρ 0
    let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    StronglyAdapted iidBitFiltration
      (segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        F_samp γHat γ iSeq iSeq (fun _ ↦ x0)) :=
  stronglyAdapted_segIter_of_adapted_succ Set.univ_nonempty isClosed_univ.isComplete convex_univ
    (fun i ↦ (lipschitzWith_planarSampleOp ρ 0 i).continuous.measurable) γHat γ
    (fun k ↦ measurable_iidBitFiltration_of_lt (Nat.lt_succ_self k))
    (fun k ↦ measurable_iidBitFiltration_of_lt (Nat.lt_succ_self k))
    stronglyMeasurable_const

private lemma dsegExtrap_eq_planar (ρ : ℝ) (γHat γ : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (ω : ℕ → Fin 2) :
    let F_samp := planarSampleOp ρ 0
    let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    let x := segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      F_samp γHat γ iSeq iSeq (fun _ ↦ x0)
    segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      F_samp γHat γ iSeq iSeq (fun _ ↦ x0) k ω =
      x k ω - γHat k • F_samp (ω k) (x k ω) :=
  GameTheory.hilbertProjection_eq_self Set.univ_nonempty isClosed_univ.isComplete
    convex_univ (Set.mem_univ _)

private lemma dsegIter_succ_eq_planar (ρ : ℝ) (γHat γ : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (ω : ℕ → Fin 2) :
    let F_samp := planarSampleOp ρ 0
    let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    let x := segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      F_samp γHat γ iSeq iSeq (fun _ ↦ x0)
    x (k + 1) ω = x k ω - γ k • F_samp (ω k) (x k ω - γHat k • F_samp (ω k) (x k ω)) := by
  dsimp only
  rw [segIter_succ, dsegExtrap_eq_planar]
  exact GameTheory.hilbertProjection_eq_self Set.univ_nonempty isClosed_univ.isComplete
    convex_univ (Set.mem_univ _)

private lemma isUnbiasedOracle_dseg {ρ : ℝ} {γHat γ : ℕ → ℝ}
    (hγHat_le : ∀ k, |γHat k| ≤ 1) {M_b : ℝ}
    (hMb : M_b = |ρ ^ 2 - 1| + |ρ| + 2 * |ρ| + 1)
    (hstep : ∀ k, M_b * |γ k| ≤ 1 / 2)
    (x0 : EuclideanSpace ℝ (Fin 2)) :
    let F_samp := planarSampleOp ρ 0
    let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    let x := segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      F_samp γHat γ iSeq iSeq (fun _ ↦ x0)
    IsUnbiasedOracle iidBitMeasure iidBitFiltration (meanOperator F_samp) F_samp x iSeq := by
  intro F_samp iSeq x
  have hx_adp := stronglyAdapted_dsegIter ρ γHat γ x0
  have hx_bdd : ∀ k ω, ‖x k ω‖ ≤ (3 / 2 : ℝ) ^ k * ‖x0‖ := by
    intro k ω
    induction k with
    | zero => simp [x]
    | succ m ih =>
      have hcomp : planarToComplex (x (m + 1) ω) =
          ssegFactor ρ 0 (signOfIdx (ω m)) (γ m) (γHat m) * planarToComplex (x m ω) := by
        dsimp only [x]
        rw [dsegIter_succ_eq_planar]
        exact planarToComplex_ssegStep ρ 0 (ω m) (γ m) (γHat m) (x m ω)
      have hfac_sub : ‖ssegFactor ρ 0 (signOfIdx (ω m)) (γ m) (γHat m) - 1‖ ≤ 1 / 2 :=
        (norm_ssegFactor_nu_zero_sub_one_le (signOfIdx_sq (ω m)) (hγHat_le m)).trans
          (hMb ▸ hstep m)
      have hfac : ‖ssegFactor ρ 0 (signOfIdx (ω m)) (γ m) (γHat m)‖ ≤ 3 / 2 := by
        have htri := norm_add_le (ssegFactor ρ 0 (signOfIdx (ω m)) (γ m) (γHat m) - 1) 1
        rw [sub_add_cancel, norm_one] at htri
        linarith
      rw [← norm_planarToComplex (x (m + 1) ω), hcomp, norm_mul, norm_planarToComplex]
      calc ‖ssegFactor ρ 0 (signOfIdx (ω m)) (γ m) (γHat m)‖ * ‖x m ω‖
          ≤ (3 / 2) * ((3 / 2 : ℝ) ^ m * ‖x0‖) :=
            mul_le_mul hfac ih (norm_nonneg _) (by norm_num)
        _ = (3 / 2 : ℝ) ^ (m + 1) * ‖x0‖ := by ring
  have hx_int : ∀ k, Integrable (x k) iidBitMeasure := fun k ↦
    (MemLp.of_bound ((hx_adp k).mono (iidBitFiltration.le k)).aestronglyMeasurable
      ((3 / 2 : ℝ) ^ k * ‖x0‖) (ae_of_all _ (hx_bdd k))).integrable one_le_two
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hmeas : AEStronglyMeasurable (fun ω ↦ F_samp (ω k) (x k ω)) iidBitMeasure := by
      have hm1 : Measurable (fun ω : ℕ → Fin 2 ↦ ω k) := measurable_pi_apply k
      have hm2 : Measurable (x k) := (hx_adp k).measurable.mono (iidBitFiltration.le k) le_rfl
      refine Measurable.aestronglyMeasurable fun s hs ↦ ?_
      have hpre : (fun ω ↦ F_samp (ω k) (x k ω)) ⁻¹' s =
          ⋃ i : Fin 2, ((fun ω ↦ ω k) ⁻¹' {i} ∩ x k ⁻¹' (F_samp i ⁻¹' s)) := by ext ω; simp
      rw [hpre]
      exact MeasurableSet.iUnion fun i ↦ (hm1 (measurableSet_singleton i)).inter
        (hm2 ((lipschitzWith_planarSampleOp ρ 0 i).continuous.measurable hs))
    refine (MemLp.of_bound hmeas
      (Real.sqrt (ρ ^ 2 + (1 + |(0 : ℝ)|) ^ 2) * ((3 / 2 : ℝ) ^ k * ‖x0‖))
      (ae_of_all _ fun ω ↦ ?_)).integrable one_le_two
    have hlip := lipschitz_planarSampleOp ρ 0 (ω k) (x k ω) 0
    rw [planarSampleOp_zero_vec, sub_zero, sub_zero] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (hx_bdd k ω) (Real.sqrt_nonneg _))
  · rw [meanOperator_planarSampleOp]
    have hmeas : AEStronglyMeasurable (fun ω ↦ rotJ (x k ω)) iidBitMeasure := by
      simp only [rotJ_def]
      exact GameTheory.lipschitzWith_one_planarSkew.continuous.comp_aestronglyMeasurable
        ((hx_adp k).mono (iidBitFiltration.le k)).aestronglyMeasurable
    refine (MemLp.of_bound hmeas ((3 / 2 : ℝ) ^ k * ‖x0‖) (ae_of_all _ fun ω ↦ ?_)).integrable
      one_le_two
    simpa only [norm_rotJ] using hx_bdd k ω
  · rw [meanOperator_planarSampleOp]
    exact condExp_planarSampleOp_iidBitFiltration (hx_adp k).measurable (hx_int k)

end PlanarDSEGProcess

/-! ### Complex Asymptotics, Martingale Series, and Divergence -/

section AsymptoticsAndDivergence

private lemma ae_exists_tendsto_complex_weighted_sign_sum
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ} (hd : IsMartingaleDifference d ℱ μ)
    (hd_L2 : ∀ k, MemLp (d k) 2 μ) (hd_sq : ∀ k, ∀ᵐ ω ∂μ, ‖d k ω‖ ^ 2 = 1)
    {z : ℕ → Ω → ℂ} (hz_adp : StronglyAdapted ℱ z) {k0 : ℕ} (hk0 : 3 ≤ k0) {q : ℝ} (hq : 0 < q)
    (hz_bdd : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ k, ‖z k ω‖ ≤ M * (Real.log ((k : ℝ) + (k0 : ℝ))) ^ q)
    {a : ℕ → ℝ} {C_a : ℝ} (ha : ∀ k, |a k| ≤ C_a / ((k : ℝ) + (k0 : ℝ))) :
    ∀ᵐ ω ∂μ, ∃ s : ℂ, Tendsto (fun N ↦
      ∑ k ∈ Finset.range N, (a k : ℂ) * (d k ω : ℂ) * z k ω) atTop (𝓝 s) := by
  let wRe : ℕ → Ω → ℝ := fun k ω ↦ ((a k : ℂ) * z k ω).re
  let wIm : ℕ → Ω → ℝ := fun k ω ↦ ((a k : ℂ) * z k ω).im
  have hwRe_adp : StronglyAdapted ℱ wRe := fun k ↦
    Complex.continuous_re.comp_stronglyMeasurable (stronglyMeasurable_const.mul (hz_adp k))
  have hwIm_adp : StronglyAdapted ℱ wIm := fun k ↦
    Complex.continuous_im.comp_stronglyMeasurable (stronglyMeasurable_const.mul (hz_adp k))
  have hsum_log := summable_log_rpow_div_sq hk0 hq
  have hcond_one : ∀ k, μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] =ᵐ[μ] fun _ ↦ (1 : ℝ) := fun k ↦
    (condExp_congr_ae (hd_sq k)).trans (Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_const (integrable_const 1)))
  filter_upwards [hd.ae_exists_tendsto_weightedNoiseSum_on_event hd_L2 hwRe_adp,
    hd.ae_exists_tendsto_weightedNoiseSum_on_event hd_L2 hwIm_adp,
    ae_all_iff.mpr hcond_one, hz_bdd] with ω hRe hIm h1 ⟨M, hM⟩
  have hsum_w : ∀ w : ℕ → Ω → ℝ, (∀ k, |w k ω| ≤ |C_a| * |M| *
      ((Real.log ((k : ℝ) + (k0 : ℝ))) ^ q / ((k : ℝ) + (k0 : ℝ)))) →
      Summable (fun k ↦ w k ω ^ 2 * μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] ω) := by
    intro w hw_le
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _)
      (by rw [h1 k]; norm_num)) (fun k ↦ ?_) (hsum_log.mul_left ((|C_a| * |M|) ^ 2))
    rw [h1 k, mul_one]
    have hlog_nn := (log_pos_cast hk0 k).le
    have hsq : w k ω ^ 2 ≤ (|C_a| * |M| *
        ((Real.log ((k : ℝ) + (k0 : ℝ))) ^ q / ((k : ℝ) + (k0 : ℝ)))) ^ 2 := by
      rw [← sq_abs (w k ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hw_le k) 2
    refine hsq.trans_eq ?_
    rw [mul_pow, div_pow, ← Real.rpow_natCast ((Real.log ((k : ℝ) + (k0 : ℝ))) ^ q) 2,
      ← Real.rpow_mul hlog_nn, Nat.cast_ofNat, mul_comm q 2]
  have hnorm_le : ∀ k, ‖(a k : ℂ) * z k ω‖ ≤
      |C_a| * |M| * ((Real.log ((k : ℝ) + (k0 : ℝ))) ^ q / ((k : ℝ) + (k0 : ℝ))) := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + (k0 : ℝ) := by positivity
    have ha' : |a k| ≤ |C_a| / ((k : ℝ) + (k0 : ℝ)) :=
      (ha k).trans (div_le_div_of_nonneg_right (le_abs_self C_a) hk_pos.le)
    have hz' : ‖z k ω‖ ≤ |M| * (Real.log ((k : ℝ) + (k0 : ℝ))) ^ q :=
      (hM k).trans (mul_le_mul_of_nonneg_right (le_abs_self M)
        (Real.rpow_nonneg (log_pos_cast hk0 k).le q))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |a k| * ‖z k ω‖
        ≤ (|C_a| / ((k : ℝ) + (k0 : ℝ))) * (|M| * (Real.log ((k : ℝ) + (k0 : ℝ))) ^ q) :=
          mul_le_mul ha' hz' (norm_nonneg _) (by positivity)
      _ = |C_a| * |M| * ((Real.log ((k : ℝ) + (k0 : ℝ))) ^ q / ((k : ℝ) + (k0 : ℝ))) := by ring
  obtain ⟨sRe, hsRe⟩ := hRe (hsum_w wRe fun k ↦ (Complex.abs_re_le_norm _).trans (hnorm_le k))
  obtain ⟨sIm, hsIm⟩ := hIm (hsum_w wIm fun k ↦ (Complex.abs_im_le_norm _).trans (hnorm_le k))
  refine ⟨(sRe : ℂ) + Complex.I * (sIm : ℂ), ?_⟩
  have hcomb := ((Complex.continuous_ofReal.tendsto sRe).comp hsRe).add
    (((Complex.continuous_ofReal.tendsto sIm).comp hsIm).const_mul Complex.I)
  refine hcomb.congr fun N ↦ ?_
  simp only [Function.comp_apply, weightedNoiseSum_def, smul_eq_mul, Complex.ofReal_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  apply Complex.ext <;>
    simp [wRe, wIm, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

private lemma complex_sum_by_parts (α : ℕ → ℝ) (z : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (α k : ℂ) * (z (k + 1) - z k) =
      (α N : ℂ) * z (N + 1) - (α 0 : ℂ) * z 0 +
        ∑ k ∈ Finset.range N, ((α k - α (k + 1) : ℝ) : ℂ) * z (k + 1) := by
  induction N with
  | zero => simp; ring
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Complex.ofReal_sub]; ring

private lemma exists_seq_mul_bound_of_tendsto_div {u g : ℕ → ℝ} {L : ℝ}
    (hg_pos : ∀ k, 0 < g k) (htend : Tendsto (fun k ↦ u k / g k) atTop (𝓝 L)) :
    ∃ M : ℝ, 0 < M ∧ ∀ k, |u k| ≤ M * g k := by
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let hne : (Finset.range (N0 + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N0)⟩
  let M0 : ℝ := Finset.sup' (Finset.range (N0 + 1)) hne (fun k ↦ |u k| / g k)
  refine ⟨max (|L| + 1) M0, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : k ≤ N0
  · exact (div_le_iff₀ (hg_pos k)).mp ((Finset.le_sup' (fun j ↦ |u j| / g j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _))
  · have hd := hN0 k (le_of_not_ge hk)
    rw [Real.dist_eq] at hd
    have h1 : |u k / g k| ≤ |L| + 1 := by
      have := abs_sub_abs_le_abs_sub (u k / g k) L; linarith
    rw [abs_div, abs_of_pos (hg_pos k)] at h1
    exact (div_le_iff₀ (hg_pos k)).mp (h1.trans (le_max_left _ _))

private lemma exists_norm_bound_of_tendsto {E : Type*} [NormedAddCommGroup E] {u : ℕ → E}
    {s : E} (h : Tendsto u atTop (𝓝 s)) : ∃ B : ℝ, 0 < B ∧ ∀ k, ‖u k‖ ≤ B := by
  obtain ⟨B, hB_pos, hB⟩ := exists_seq_mul_bound_of_tendsto_div
    (u := fun k ↦ ‖u k‖) (g := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    (((continuous_norm.tendsto s).comp h).congr fun k ↦ by simp)
  exact ⟨B, hB_pos, fun k ↦ by simpa only [abs_norm, mul_one] using hB k⟩

private lemma sum_log_rpow_sub_two_div_le {k0 : ℕ} (hk0 : 3 ≤ k0) {q : ℝ} (hq : 2 ≤ q) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ,
      ∑ k ∈ Finset.range (N + 1),
        (Real.log ((k : ℝ) + (k0 : ℝ))) ^ (q - 2) / ((k : ℝ) + (k0 : ℝ)) ≤
          B * (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 1) := by
  obtain ⟨c2, hc2⟩ := tendsto_sum_inv_sub_log hk0
  obtain ⟨B2, hB2_pos, hB2⟩ := exists_seq_mul_bound_of_tendsto_div
    (u := fun N ↦ (∑ k ∈ Finset.range N, 1 / ((k : ℝ) + (k0 : ℝ))) -
      Real.log ((N : ℝ) + (k0 : ℝ)))
    (g := fun k ↦ Real.log ((k : ℝ) + (k0 : ℝ)))
    (fun k ↦ log_pos_cast hk0 k) (hc2.div_atTop (tendsto_log_add_cast k0))
  have hsum_inv : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + (k0 : ℝ)) ≤
      2 * (B2 + 1) * Real.log ((N : ℝ) + (k0 : ℝ)) := fun N ↦ by
    have hdiff_le := hB2 (N + 1)
    have hlog_s : Real.log (((N + 1 : ℕ) : ℝ) + (k0 : ℝ)) ≤ 2 * Real.log ((N : ℝ) + (k0 : ℝ)) := by
      rw [show ((N + 1 : ℕ) : ℝ) + (k0 : ℝ) = ((N : ℝ) + (k0 : ℝ)) + 1 by push_cast; ring]
      exact log_add_one_le_two_mul_log (three_le_add_cast N hk0)
    calc ∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + (k0 : ℝ))
        ≤ (B2 + 1) * Real.log (((N + 1 : ℕ) : ℝ) + (k0 : ℝ)) := by
          linarith [(le_abs_self _).trans hdiff_le]
      _ ≤ (B2 + 1) * (2 * Real.log ((N : ℝ) + (k0 : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_s (by linarith)
      _ = 2 * (B2 + 1) * Real.log ((N : ℝ) + (k0 : ℝ)) := by ring
  refine ⟨2 * (B2 + 1), by positivity, fun N ↦ ?_⟩
  have hlog_N := log_pos_cast hk0 N
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (Real.log ((k : ℝ) + (k0 : ℝ))) ^ (q - 2) / ((k : ℝ) + (k0 : ℝ)) ≤
        (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 2) * (1 / ((k : ℝ) + (k0 : ℝ))) := fun k hk ↦ by
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (Real.log ((k : ℝ) + (k0 : ℝ))) ^ (q - 2) ≤
        (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 2) :=
      Real.rpow_le_rpow (log_pos_cast hk0 k).le
        (Real.log_le_log (by positivity) (by gcongr)) (sub_nonneg.mpr hq)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  calc ∑ k ∈ Finset.range (N + 1),
        (Real.log ((k : ℝ) + (k0 : ℝ))) ^ (q - 2) / ((k : ℝ) + (k0 : ℝ))
      ≤ ∑ k ∈ Finset.range (N + 1),
          (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 2) * (1 / ((k : ℝ) + (k0 : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 2) *
          ∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + (k0 : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 2) *
          (2 * (B2 + 1) * Real.log ((N : ℝ) + (k0 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hsum_inv N) (Real.rpow_nonneg hlog_N.le _)
    _ = 2 * (B2 + 1) * ((Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 2) *
          (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = 2 * (B2 + 1) * (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 1) := by
        rw [← Real.rpow_add hlog_N, show q - 2 + 1 = q - 1 by ring]

private lemma inv_sq_mul_rpow_eq {x : ℝ} (hx : 0 < x) (q : ℝ) :
    (x ^ 2)⁻¹ * x ^ q = x ^ (q - 2) := by
  rw [← Real.rpow_two, ← Real.rpow_neg hx.le, ← Real.rpow_add hx, neg_add_eq_sub]

private lemma tendsto_sum_by_parts_log_bound {k0 : ℕ} (hk0 : 3 ≤ k0) {q : ℝ} (hq : 2 ≤ q)
    {M : ℝ} (hM : 0 ≤ M) {z : ℕ → ℂ}
    (hz_bdd : ∀ k, ‖z k‖ ≤ M * (Real.log ((k : ℝ) + (k0 : ℝ))) ^ q) :
    ∃ C : ℝ, ∀ N : ℕ,
      ‖∑ k ∈ Finset.range (N + 1),
          ((1 / Real.log ((k : ℝ) + (k0 : ℝ)) : ℝ) : ℂ) * (z (k + 1) - z k)‖ ≤
        C * (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 1) := by
  let γHat : ℕ → ℝ := fun k ↦ 1 / Real.log ((k : ℝ) + (k0 : ℝ))
  obtain ⟨B, hB_pos, hB⟩ := sum_log_rpow_sub_two_div_le hk0 hq
  refine ⟨M * 2 ^ q + ‖z 0‖ + M * 2 ^ q * B, fun N ↦ ?_⟩
  rw [complex_sum_by_parts γHat z N]
  have hlog_N := log_pos_cast hk0 N
  have hL_pow_ge1 : 1 ≤ (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 1) :=
    Real.one_le_rpow (log_gt_one_cast hk0 N).le (by linarith)
  have hz_succ : ∀ k : ℕ, ‖z (k + 1)‖ ≤ M * (2 ^ q * (Real.log ((k : ℝ) + (k0 : ℝ))) ^ q) :=
    fun k ↦ by
      have hcast : ((k + 1 : ℕ) : ℝ) + (k0 : ℝ) = ((k : ℝ) + (k0 : ℝ)) + 1 := by push_cast; ring
      have hls : Real.log (((k + 1 : ℕ) : ℝ) + (k0 : ℝ)) ≤ 2 * Real.log ((k : ℝ) + (k0 : ℝ)) :=
        hcast ▸ log_add_one_le_two_mul_log (three_le_add_cast k hk0)
      have h1 := (hz_bdd (k + 1)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (log_pos_cast hk0 (k + 1)).le hls (by linarith)) hM)
      rwa [Real.mul_rpow (by norm_num) (log_pos_cast hk0 k).le] at h1
  have ht1 : ‖(γHat N : ℂ) * z (N + 1)‖ ≤
      M * 2 ^ q * (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hlog_N.le)]
    calc (1 / Real.log ((N : ℝ) + (k0 : ℝ))) * ‖z (N + 1)‖
        ≤ (1 / Real.log ((N : ℝ) + (k0 : ℝ))) *
            (M * (2 ^ q * (Real.log ((N : ℝ) + (k0 : ℝ))) ^ q)) :=
          mul_le_mul_of_nonneg_left (hz_succ N) (one_div_nonneg.mpr hlog_N.le)
      _ = M * 2 ^ q * ((Real.log ((N : ℝ) + (k0 : ℝ))) ^ q *
            (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
      _ = M * 2 ^ q * (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 1) := by
          rw [← Real.rpow_add hlog_N, sub_eq_add_neg]
  have ht2 : ‖(γHat 0 : ℂ) * z 0‖ ≤ ‖z 0‖ * (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 1) := by
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (one_div_nonneg.mpr (log_pos_cast hk0 0).le)]
    have h0 : γHat 0 ≤ 1 :=
      (one_div_le_one_div_of_le zero_lt_one (log_gt_one_cast hk0 0).le).trans_eq one_div_one
    calc γHat 0 * ‖z 0‖ ≤ 1 * ‖z 0‖ := mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
      _ ≤ ‖z 0‖ * (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 1) := by
          rw [one_mul]; exact le_mul_of_one_le_right (norm_nonneg (z 0)) hL_pow_ge1
  have ht3 : ‖∑ k ∈ Finset.range N, ((γHat k - γHat (k + 1) : ℝ) : ℂ) * z (k + 1)‖ ≤
      M * 2 ^ q * B * (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 1) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range N,
        ‖((γHat k - γHat (k + 1) : ℝ) : ℂ) * z (k + 1)‖ ≤
          M * 2 ^ q * ((Real.log ((k : ℝ) + (k0 : ℝ))) ^ (q - 2) / ((k : ℝ) + (k0 : ℝ))) := by
      intro k _
      have hd := gammaHat_sub_succ_le hk0 k
      have hlog_k := log_pos_cast hk0 k
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.1]
      have hcancel : (1 / (((k : ℝ) + (k0 : ℝ)) * (Real.log ((k : ℝ) + (k0 : ℝ))) ^ 2)) *
          (Real.log ((k : ℝ) + (k0 : ℝ))) ^ q =
          (Real.log ((k : ℝ) + (k0 : ℝ))) ^ (q - 2) / ((k : ℝ) + (k0 : ℝ)) := by
        rw [← inv_sq_mul_rpow_eq hlog_k q, one_div, mul_inv]; ring
      calc (γHat k - γHat (k + 1)) * ‖z (k + 1)‖
          ≤ (1 / (((k : ℝ) + (k0 : ℝ)) * (Real.log ((k : ℝ) + (k0 : ℝ))) ^ 2)) *
              (M * (2 ^ q * (Real.log ((k : ℝ) + (k0 : ℝ))) ^ q)) :=
            mul_le_mul hd.2 (hz_succ k) (norm_nonneg _) (by positivity)
        _ = M * 2 ^ q * ((1 / (((k : ℝ) + (k0 : ℝ)) * (Real.log ((k : ℝ) + (k0 : ℝ))) ^ 2)) *
              (Real.log ((k : ℝ) + (k0 : ℝ))) ^ q) := by ring
        _ = M * 2 ^ q * ((Real.log ((k : ℝ) + (k0 : ℝ))) ^ (q - 2) / ((k : ℝ) + (k0 : ℝ))) := by
            rw [hcancel]
    calc ∑ k ∈ Finset.range N, ‖((γHat k - γHat (k + 1) : ℝ) : ℂ) * z (k + 1)‖
        ≤ ∑ k ∈ Finset.range N,
            M * 2 ^ q * ((Real.log ((k : ℝ) + (k0 : ℝ))) ^ (q - 2) / ((k : ℝ) + (k0 : ℝ))) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            M * 2 ^ q * ((Real.log ((k : ℝ) + (k0 : ℝ))) ^ (q - 2) / ((k : ℝ) + (k0 : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
            (fun j _ _ ↦ mul_nonneg (by positivity)
              (div_nonneg (Real.rpow_nonneg (log_pos_cast hk0 j).le _) (by positivity)))
      _ = M * 2 ^ q * ∑ k ∈ Finset.range (N + 1),
            (Real.log ((k : ℝ) + (k0 : ℝ))) ^ (q - 2) / ((k : ℝ) + (k0 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ M * 2 ^ q * (B * (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 1)) :=
          mul_le_mul_of_nonneg_left (hB N) (by positivity)
      _ = M * 2 ^ q * B * (Real.log ((N : ℝ) + (k0 : ℝ))) ^ (q - 1) := by ring
  have htri1 := norm_add_le ((γHat N : ℂ) * z (N + 1) - (γHat 0 : ℂ) * z 0)
    (∑ k ∈ Finset.range N, ((γHat k - γHat (k + 1) : ℝ) : ℂ) * z (k + 1))
  have htri2 := norm_sub_le ((γHat N : ℂ) * z (N + 1)) ((γHat 0 : ℂ) * z 0)
  linarith

private lemma dseg_step_identities (ρ : ℝ) (γHat γ : ℕ → ℝ) (z zHat : ℕ → ℂ) (s : ℕ → ℝ)
    (hz_rec : ∀ k, z (k + 1) = ssegFactor ρ 0 (s k) (γ k) (γHat k) * z k)
    (hzHat_rec : ∀ k, zHat k = (1 - (γHat k : ℂ) * ((s k * ρ : ℂ) + Complex.I)) * z k)
    (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), (γ k * γHat k : ℂ) * z k =
      Complex.I * ∑ k ∈ Finset.range (N + 1), (γHat k : ℂ) * (z (k + 1) - z k) -
        Complex.I * ((ρ ^ 2 - 1 : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (N + 1), ((γ k * γHat k ^ 2 : ℝ) : ℂ) * z k +
        Complex.I * (ρ : ℂ) *
          ∑ k ∈ Finset.range (N + 1), ((γ k * γHat k : ℝ) : ℂ) * (s k : ℂ) * z k +
        (2 * ρ : ℂ) *
          ∑ k ∈ Finset.range (N + 1), ((γ k * γHat k ^ 2 : ℝ) : ℂ) * (s k : ℂ) * z k) ∧
    (∑ k ∈ Finset.range (N + 1), (γ k : ℂ) * z k =
      Complex.I * (z (N + 1) - z 0) -
        Complex.I * ((ρ ^ 2 - 1 : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (N + 1), (γ k * γHat k : ℂ) * z k +
        Complex.I * (ρ : ℂ) *
          ∑ k ∈ Finset.range (N + 1), (γ k : ℂ) * (s k : ℂ) * z k +
        (2 * ρ : ℂ) *
          ∑ k ∈ Finset.range (N + 1), ((γ k * γHat k : ℝ) : ℂ) * (s k : ℂ) * z k) ∧
    (∑ k ∈ Finset.range (N + 1), (γ k : ℂ) * zHat k =
      ∑ k ∈ Finset.range (N + 1), (γ k : ℂ) * z k -
        (ρ : ℂ) * ∑ k ∈ Finset.range (N + 1), ((γ k * γHat k : ℝ) : ℂ) * (s k : ℂ) * z k -
        Complex.I * ∑ k ∈ Finset.range (N + 1), (γ k * γHat k : ℂ) * z k) := by
  have hsingle : ∀ k, (γ k : ℂ) * z k =
      Complex.I * (z (k + 1) - z k) -
        Complex.I * ((ρ ^ 2 - 1 : ℝ) : ℂ) * ((γ k * γHat k : ℂ) * z k) +
        Complex.I * (ρ : ℂ) * ((γ k : ℂ) * (s k : ℂ) * z k) +
        (2 * ρ : ℂ) * ((γ k * γHat k : ℂ) * (s k : ℂ) * z k) := by
    intro k
    rw [hz_rec k, ssegFactor_def]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have hmul : ∀ k, (γ k * γHat k : ℂ) * z k =
        Complex.I * ((γHat k : ℂ) * (z (k + 1) - z k)) -
          Complex.I * ((ρ ^ 2 - 1 : ℝ) : ℂ) * (((γ k * γHat k ^ 2 : ℝ) : ℂ) * z k) +
          Complex.I * (ρ : ℂ) * (((γ k * γHat k : ℝ) : ℂ) * (s k : ℂ) * z k) +
          (2 * ρ : ℂ) * (((γ k * γHat k ^ 2 : ℝ) : ℂ) * (s k : ℂ) * z k) := by
      intro k
      have hk := congrArg ((γHat k : ℂ) * ·) (hsingle k)
      push_cast at hk ⊢; linear_combination hk
    simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  · have htele := Finset.sum_range_sub z (N + 1)
    calc ∑ k ∈ Finset.range (N + 1), (γ k : ℂ) * z k
        = ∑ k ∈ Finset.range (N + 1),
            (Complex.I * (z (k + 1) - z k) -
              Complex.I * ((ρ ^ 2 - 1 : ℝ) : ℂ) * ((γ k * γHat k : ℂ) * z k) +
              Complex.I * (ρ : ℂ) * ((γ k : ℂ) * (s k : ℂ) * z k) +
              (2 * ρ : ℂ) * ((γ k * γHat k : ℂ) * (s k : ℂ) * z k)) :=
          Finset.sum_congr rfl fun k _ ↦ hsingle k
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htele]
          push_cast; rfl
  · have hhat : ∀ k, (γ k : ℂ) * zHat k =
        (γ k : ℂ) * z k - (ρ : ℂ) * (((γ k * γHat k : ℝ) : ℂ) * (s k : ℂ) * z k) -
          Complex.I * ((γ k * γHat k : ℂ) * z k) := fun k ↦ by
      rw [hzHat_rec k]; push_cast; ring
    simp_rw [hhat, Finset.sum_sub_distrib, ← Finset.mul_sum]

private theorem dseg_ae_divergence {η : ℝ} (hη₀ : 0 < η) {ρ : ℝ}
    {k0 : ℕ} (hk0 : 4 ≤ k0) {q : ℝ} (hq_def : q = η * (ρ ^ 2 - 1)) (hq_ge : 2 ≤ q)
    {M_b : ℝ} (hMb : M_b = |ρ ^ 2 - 1| + |ρ| + 2 * |ρ| + 1)
    (hstep : ∀ k : ℕ, M_b * (η / ((k : ℝ) + (k0 : ℝ))) ≤ 1 / 2)
    (x0 : EuclideanSpace ℝ (Fin 2)) (hx0 : x0 ≠ 0) :
    let F_samp := planarSampleOp ρ 0
    let γHat : ℕ → ℝ := fun k ↦ 1 / Real.log ((k : ℝ) + (k0 : ℝ))
    let γ : ℕ → ℝ := fun k ↦ η / ((k : ℝ) + (k0 : ℝ))
    let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    let x := segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      F_samp γHat γ iSeq iSeq (fun _ ↦ x0)
    let xHat := segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      F_samp γHat γ iSeq iSeq (fun _ ↦ x0)
    ∀ᵐ ω ∂iidBitMeasure,
      Tendsto (fun k ↦ ‖x k ω‖) atTop atTop ∧
      Tendsto (fun N ↦ ‖weightedAvg γ (fun j ↦ xHat j ω) N‖) atTop atTop := by
  intro F_samp γHat γ iSeq x xHat
  have hk0_3 : 3 ≤ k0 := by omega
  have hq_pos : 0 < q := by linarith
  have hγHat_le : ∀ k, |γHat k| ≤ 1 := fun k ↦ by
    rw [abs_of_pos (one_div_pos.mpr (log_pos_cast hk0_3 k))]
    exact (one_div_le_one_div_of_le zero_lt_one (log_gt_one_cast hk0_3 k).le).trans_eq one_div_one
  let z : ℕ → (ℕ → Fin 2) → ℂ := fun k ω ↦ planarToComplex (x k ω)
  let zHat : ℕ → (ℕ → Fin 2) → ℂ := fun k ω ↦ planarToComplex (xHat k ω)
  let s : ℕ → (ℕ → Fin 2) → ℝ := fun k ω ↦ signOfIdx (ω k)
  let b : ℕ → (ℕ → Fin 2) → ℂ := fun k ω ↦ ssegFactor ρ 0 (s k ω) (γ k) (γHat k)
  have hz0_ne : planarToComplex x0 ≠ 0 := fun h ↦
    hx0 (norm_eq_zero.mp (by rw [← norm_planarToComplex, h, norm_zero]))
  have hz_rec : ∀ k ω, z (k + 1) ω = b k ω * z k ω := fun k ω ↦ by
    dsimp only [z, b, s, x]; rw [dsegIter_succ_eq_planar]
    exact planarToComplex_ssegStep ρ 0 (ω k) (γ k) (γHat k) (x k ω)
  have hzHat_rec : ∀ k ω,
      zHat k ω = (1 - (γHat k : ℂ) * ((s k ω * ρ : ℂ) + Complex.I)) * z k ω := fun k ω ↦ by
    dsimp only [zHat, z, s, xHat, x]; rw [dsegExtrap_eq_planar]
    have h1 := planarToComplex_extrapStep ρ 0 (ω k) (γHat k) (x k ω)
    simpa only [mul_zero, add_zero, Complex.ofReal_one, mul_one, Complex.ofReal_mul] using h1
  have hb_norm : ∀ k ω, ‖b k ω - 1‖ ≤ M_b * γ k := fun k ω ↦ by
    have h1 := norm_ssegFactor_nu_zero_sub_one_le (s := s k ω) (ρ := ρ) (γ := γ k) (γHat := γHat k)
      (signOfIdx_sq (ω k)) (hγHat_le k)
    have hγ_nn : 0 ≤ γ k := div_nonneg hη₀.le (by positivity)
    simpa only [hMb, abs_of_nonneg hγ_nn] using h1
  have hb_half : ∀ k ω, ‖b k ω - 1‖ ≤ 1 / 2 := fun k ω ↦ (hb_norm k ω).trans (hstep k)
  have hb_ne : ∀ k ω, b k ω ≠ 0 := fun k ω h ↦ by
    have h1 := hb_half k ω; rw [h, zero_sub, norm_neg, norm_one] at h1; norm_num at h1
  have hz_prod : ∀ N ω, z N ω =
      planarToComplex x0 * Complex.exp (∑ k ∈ Finset.range N, Complex.log (b k ω)) := by
    intro N ω
    induction N with
    | zero => simp [z, x]
    | succ m ih =>
      rw [hz_rec m ω, ih, Finset.sum_range_succ, Complex.exp_add, Complex.exp_log (hb_ne m ω)]
      ring
  let r : ℕ → (ℕ → Fin 2) → ℂ := fun k ω ↦ Complex.log (b k ω) - (b k ω - 1)
  have hr_conv : ∀ ω, ∃ s_r : ℂ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, r k ω) atTop (𝓝 s_r) :=
    fun ω ↦ by
      have hsum_r : Summable (fun k ↦ r k ω) :=
        Summable.of_norm_bounded (g := fun k ↦ M_b ^ 2 * (γ k) ^ 2)
          ((summable_gamma_sq η k0).mul_left (M_b ^ 2)) fun k ↦
            (norm_clog_ssegFactor_nu_zero_sub_le (hb_half k ω)).trans
              ((pow_le_pow_left₀ (norm_nonneg _) (hb_norm k ω) 2).trans_eq (by ring))
      exact ⟨∑' k, r k ω, hsum_r.hasSum.tendsto_sum_nat⟩
  have hd_md : IsMartingaleDifference (fun k (ω : ℕ → Fin 2) ↦ s k ω)
      iidBitFiltration iidBitMeasure := isMartingaleDifference_signOfIdx
  have hd_L2 : ∀ k, MemLp (fun ω : ℕ → Fin 2 ↦ s k ω) 2 iidBitMeasure := fun k ↦
    MemLp.of_bound
      (((measurable_of_finite signOfIdx).comp (measurable_pi_apply k)).aestronglyMeasurable)
      1 (ae_of_all _ fun ω ↦ by simp [s])
  have hd_sq : ∀ k, ∀ᵐ ω ∂iidBitMeasure, ‖s k ω‖ ^ 2 = 1 := fun k ↦
    ae_of_all _ fun ω ↦ by simp [s, Real.norm_eq_abs]
  have hcond_one : ∀ k, iidBitMeasure[fun ω' ↦ ‖s k ω'‖ ^ 2 | iidBitFiltration k] =ᵐ[iidBitMeasure]
      fun _ ↦ (1 : ℝ) := fun k ↦
    (condExp_congr_ae (hd_sq k)).trans (Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (iidBitFiltration.le k) stronglyMeasurable_const
        (integrable_const 1)))
  have hae_sign : ∀ (a : ℕ → ℝ), Summable (fun k ↦ (a k) ^ 2) →
      ∀ᵐ ω ∂iidBitMeasure, ∃ c : ℝ, Tendsto (fun N ↦ weightedNoiseSum (fun k _ ↦ a k) s N ω)
        atTop (𝓝 c) := fun a ha ↦ by
    filter_upwards [hd_md.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event hd_L2 a,
      ae_all_iff.mpr hcond_one] with ω hω h1
    exact hω (ha.congr fun k ↦ by rw [h1 k, mul_one])
  have hs1 := hae_sign γ (summable_gamma_sq η k0)
  have hs2 := hae_sign (fun k ↦ γ k * γHat k) (by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (summable_gamma_sq η k0)
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      rw [← sq_abs (γHat k)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hγHat_le k) 2).trans_eq (one_pow 2)))
  obtain ⟨c1, hc1⟩ := tendsto_sum_gamma_gammaHat_sub_log_log (η := η) hk0_3
  obtain ⟨c2, hc2⟩ := tendsto_sum_inv_sub_log hk0_3
  let Φ : ℕ → ℂ := fun N ↦
    ((Real.log ((N : ℝ) + (k0 : ℝ)) ^ q : ℝ) : ℂ) *
      (((N : ℝ) + (k0 : ℝ) : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ))
  have hΦ_eq : ∀ N : ℕ, Φ N = Complex.exp
      ((((q * Real.log (Real.log ((N : ℝ) + (k0 : ℝ)))) : ℝ) : ℂ) -
        Complex.I * ((η * Real.log ((N : ℝ) + (k0 : ℝ)) : ℝ) : ℂ)) := fun N ↦ by
    have hx_pos : (0 : ℝ) < (N : ℝ) + (k0 : ℝ) := by positivity
    have hlog_pos := log_pos_cast hk0_3 N
    dsimp only [Φ]
    rw [sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp, mul_comm q,
      ← Real.rpow_def_of_pos hlog_pos q]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
      ← Complex.ofReal_log hx_pos.le]
    congr 1; push_cast; ring
  have hΦ_norm : ∀ N : ℕ, ‖Φ N‖ = Real.log ((N : ℝ) + (k0 : ℝ)) ^ q := fun N ↦ by
    have hx_pos : (0 : ℝ) < (N : ℝ) + (k0 : ℝ) := by positivity
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (log_pos_cast hk0_3 N).le _),
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    simp
  have hΦ_ne : ∀ N : ℕ, Φ N ≠ 0 := fun N h ↦ by
    have h0 := hΦ_norm N; rw [h, norm_zero] at h0
    exact (Real.rpow_pos_of_pos (log_pos_cast hk0_3 N) q).ne' h0.symm
  have hΦ_ratio : Tendsto (fun N ↦ Φ (N + 1) / Φ N) atTop (𝓝 1) := by
    have hq_ratio : Tendsto (fun N : ℕ ↦
        ((Real.log (((N + 1 : ℕ) : ℝ) + (k0 : ℝ)) /
          Real.log ((N : ℝ) + (k0 : ℝ))) ^ q : ℝ)) atTop (𝓝 1) := by
      have hbase := (tendsto_log_succ_div_log hk0_3).rpow_const (Or.inl one_ne_zero) (p := q)
      rwa [Real.one_rpow] at hbase
    have h0 : Tendsto (fun N : ℕ ↦ -Complex.I * ((η * (Real.log (((N + 1 : ℕ) : ℝ) + (k0 : ℝ)) -
        Real.log ((N : ℝ) + (k0 : ℝ))) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hmul0 : Tendsto (fun N : ℕ ↦ η * (Real.log (((N + 1 : ℕ) : ℝ) + (k0 : ℝ)) -
          Real.log ((N : ℝ) + (k0 : ℝ)))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_log_succ_sub_log hk0_3).const_mul η
      simpa only [Complex.ofReal_zero, mul_zero, Function.comp_def] using
        ((Complex.continuous_ofReal.tendsto 0).comp hmul0).const_mul (-Complex.I)
    have hexp_ratio : Tendsto (fun N : ℕ ↦ Complex.exp (-Complex.I *
        ((η * (Real.log (((N + 1 : ℕ) : ℝ) + (k0 : ℝ)) -
          Real.log ((N : ℝ) + (k0 : ℝ))) : ℝ) : ℂ))) atTop (𝓝 1) := by
      simpa only [Complex.exp_zero, Function.comp_def] using
        (Complex.continuous_exp.tendsto 0).comp h0
    have hprod := ((Complex.continuous_ofReal.tendsto 1).comp hq_ratio).mul hexp_ratio
    rw [Complex.ofReal_one, one_mul] at hprod
    refine hprod.congr fun N ↦ ?_
    rw [hΦ_eq (N + 1), hΦ_eq N, ← Complex.exp_sub]
    have hlog1 := log_pos_cast hk0_3 N
    have hlog2 := log_pos_cast hk0_3 (N + 1)
    have heq_pow : (((Real.log (((N + 1 : ℕ) : ℝ) + (k0 : ℝ)) /
        Real.log ((N : ℝ) + (k0 : ℝ))) ^ q : ℝ) : ℂ) =
        Complex.exp (((q * Real.log (Real.log (((N + 1 : ℕ) : ℝ) + (k0 : ℝ))) : ℝ) : ℂ) -
          ((q * Real.log (Real.log ((N : ℝ) + (k0 : ℝ))) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_exp]
      congr 1
      rw [Real.rpow_def_of_pos (div_pos hlog2 hlog1), Real.log_div hlog2.ne' hlog1.ne']; ring
    simp only [Function.comp_apply]
    rw [heq_pow, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hz_norm_lim : ∀ᵐ ω ∂iidBitMeasure, ∃ C : ℂ, C ≠ 0 ∧
      Tendsto (fun N ↦ z N ω / Φ N) atTop (𝓝 C) := by
    filter_upwards [hs1, hs2] with ω ⟨w1, hw1⟩ ⟨w2, hw2⟩
    obtain ⟨sr, hsr⟩ := hr_conv ω
    let W : ℂ := ((ρ ^ 2 - 1 : ℝ) : ℂ) * (c1 : ℂ) - Complex.I * ((η * c2 : ℝ) : ℂ) -
      (ρ : ℂ) * (w1 : ℂ) + (2 * ρ : ℂ) * Complex.I * (w2 : ℂ) + sr
    refine ⟨planarToComplex x0 * Complex.exp W, mul_ne_zero hz0_ne (Complex.exp_ne_zero W), ?_⟩
    have hlog_sum : Tendsto (fun N ↦
        (∑ k ∈ Finset.range N, Complex.log (b k ω)) -
          ((((q * Real.log (Real.log ((N : ℝ) + (k0 : ℝ)))) : ℝ) : ℂ) -
            Complex.I * ((η * Real.log ((N : ℝ) + (k0 : ℝ)) : ℝ) : ℂ))) atTop (𝓝 W) := by
      have ht1 := ((Complex.continuous_ofReal.tendsto c1).comp hc1).const_mul
        ((ρ ^ 2 - 1 : ℝ) : ℂ)
      have ht2 := ((Complex.continuous_ofReal.tendsto (η * c2)).comp
        (hc2.const_mul η)).const_mul Complex.I
      have ht3 := ((Complex.continuous_ofReal.tendsto w1).comp hw1).const_mul (ρ : ℂ)
      have ht4 := ((Complex.continuous_ofReal.tendsto w2).comp hw2).const_mul
        ((2 * ρ : ℂ) * Complex.I)
      have hcomb := (((ht1.sub ht2).sub ht3).add ht4).add hsr
      refine hcomb.congr fun N ↦ ?_
      have hdecomp : ∑ k ∈ Finset.range N, Complex.log (b k ω) =
          ((ρ ^ 2 - 1 : ℝ) : ℂ) * ((∑ k ∈ Finset.range N, γ k * γHat k : ℝ) : ℂ) -
            Complex.I * ((∑ k ∈ Finset.range N, γ k : ℝ) : ℂ) -
            (ρ : ℂ) * ((weightedNoiseSum (fun k _ ↦ γ k) s N ω : ℝ) : ℂ) +
            (2 * ρ : ℂ) * Complex.I *
              ((weightedNoiseSum (fun k _ ↦ γ k * γHat k) s N ω : ℝ) : ℂ) +
            ∑ k ∈ Finset.range N, r k ω := by
        have hstep_b : ∀ k, Complex.log (b k ω) = (b k ω - 1) + r k ω := fun k ↦ by
          dsimp only [r]; ring
        simp_rw [hstep_b, Finset.sum_add_distrib]
        congr 1
        simp only [weightedNoiseSum_def, smul_eq_mul, Complex.ofReal_sum, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [b]
        rw [ssegFactor_def]
        push_cast; ring
      simp only [Function.comp_apply]
      rw [hdecomp]
      have hsum_g : ∑ k ∈ Finset.range N, η / ((k : ℝ) + (k0 : ℝ)) =
          η * ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + (k0 : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      dsimp only [γ, γHat]
      rw [hsum_g, hq_def]
      push_cast; ring
    have hexp := ((Complex.continuous_exp.tendsto W).comp hlog_sum).const_mul (planarToComplex x0)
    refine hexp.congr fun N ↦ ?_
    simp only [Function.comp_apply]
    rw [hz_prod N ω, hΦ_eq N, Complex.exp_sub, mul_div_assoc']
  have hz_growth : ∀ᵐ ω ∂iidBitMeasure, ∃ M : ℝ, 0 < M ∧
      ∀ k, ‖z k ω‖ ≤ M * Real.log ((k : ℝ) + (k0 : ℝ)) ^ q := by
    filter_upwards [hz_norm_lim] with ω ⟨C, _, hC⟩
    obtain ⟨M, hM_pos, hM⟩ := exists_seq_mul_bound_of_tendsto_div
      (u := fun k ↦ ‖z k ω‖) (g := fun k ↦ Real.log ((k : ℝ) + (k0 : ℝ)) ^ q)
      (fun k ↦ Real.rpow_pos_of_pos (log_pos_cast hk0_3 k) q)
      (((continuous_norm.tendsto C).comp hC).congr fun N ↦ by
        simp only [Function.comp_apply, norm_div, hΦ_norm N])
    exact ⟨M, hM_pos, fun k ↦ by simpa only [abs_norm] using hM k⟩
  have hz_adp : StronglyAdapted iidBitFiltration z := fun k ↦
    planarToComplex.continuous.comp_stronglyMeasurable (stronglyAdapted_dsegIter ρ γHat γ x0 k)
  have hS_conv_g := ae_exists_tendsto_complex_weighted_sign_sum hd_md hd_L2 hd_sq hz_adp hk0_3
    hq_pos (hz_growth.mono fun _ ⟨M, _, hM⟩ ↦ ⟨M, hM⟩) (a := γ) (C_a := η)
    (fun k ↦ by rw [abs_of_pos (div_pos hη₀ (by positivity))])
  have hS_conv_gg := ae_exists_tendsto_complex_weighted_sign_sum hd_md hd_L2 hd_sq hz_adp hk0_3
    hq_pos (hz_growth.mono fun _ ⟨M, _, hM⟩ ↦ ⟨M, hM⟩) (a := fun k ↦ γ k * γHat k) (C_a := η)
    (fun k ↦ by
      rw [abs_mul, abs_of_pos (div_pos hη₀ (by positivity))]
      exact mul_le_of_le_one_right (div_nonneg hη₀.le (by positivity)) (hγHat_le k))
  have hS_conv_gg2 := ae_exists_tendsto_complex_weighted_sign_sum hd_md hd_L2 hd_sq hz_adp hk0_3
    hq_pos (hz_growth.mono fun _ ⟨M, _, hM⟩ ↦ ⟨M, hM⟩)
    (a := fun k ↦ γ k * γHat k ^ 2) (C_a := η)
    (fun k ↦ by
      rw [abs_mul, abs_pow, abs_of_pos (div_pos hη₀ (by positivity))]
      exact mul_le_of_le_one_right (div_nonneg hη₀.le (by positivity))
        ((pow_le_pow_left₀ (abs_nonneg _) (hγHat_le k) 2).trans_eq (one_pow 2)))
  have hlog_q_top : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + (k0 : ℝ)) ^ q) atTop atTop :=
    (tendsto_rpow_atTop hq_pos).comp (tendsto_log_add_cast k0)
  have hlog_qm1_top : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1))
      atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < q - 1)).comp (tendsto_log_add_cast k0)
  have hΦ_div_top : ∀ {u : ℕ → ℂ}, (∃ C : ℝ, ∀ N, ‖u N‖ ≤ C) →
      Tendsto (fun N ↦ (Φ N)⁻¹ * u N) atTop (𝓝 0) := by
    intro u ⟨C, hC⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := max C 0)).div_atTop hlog_q_top) (fun _ ↦ norm_nonneg _)
      fun N ↦ ?_
    rw [norm_mul, norm_inv, hΦ_norm N, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right ((hC N).trans (le_max_left C 0))
      (Real.rpow_nonneg (log_pos_cast hk0_3 N).le q)
  filter_upwards [hz_norm_lim, hz_growth, hS_conv_g, hS_conv_gg, hS_conv_gg2] with
    ω ⟨C, hC_ne, hC_lim⟩ ⟨M, hM_pos, hM⟩ ⟨sg, hsg⟩ ⟨sgg, hsgg⟩ ⟨sgg2, hsgg2⟩
  refine ⟨?_, ?_⟩
  · have hnorm_z := (continuous_norm.tendsto C).comp hC_lim
    have hmul := Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr hC_ne) hnorm_z hlog_q_top
    refine hmul.congr fun N ↦ ?_
    have hΦ_pos := Real.rpow_pos_of_pos (log_pos_cast hk0_3 N) q
    simp only [Function.comp_apply, norm_div, hΦ_norm N, div_mul_cancel₀ _ hΦ_pos.ne']
    dsimp only [z]; rw [norm_planarToComplex]
  · obtain ⟨C_bp, hC_bp⟩ := tendsto_sum_by_parts_log_bound hk0_3 hq_ge hM_pos.le hM
    obtain ⟨B_gg2, _, hB_gg2_sum⟩ := sum_log_rpow_sub_two_div_le hk0_3 hq_ge
    obtain ⟨B_g, hB_g_pos, hB_g⟩ :=
      exists_norm_bound_of_tendsto (hsg.comp (tendsto_add_atTop_nat 1))
    obtain ⟨B_gg, hB_gg_pos, hB_gg⟩ :=
      exists_norm_bound_of_tendsto (hsgg.comp (tendsto_add_atTop_nat 1))
    obtain ⟨B_gg2', hB_gg2'_pos, hB_gg2'⟩ :=
      exists_norm_bound_of_tendsto (hsgg2.comp (tendsto_add_atTop_nat 1))
    have hC_gg2 : ∀ N : ℕ, ‖∑ k ∈ Finset.range (N + 1),
        ((γ k * γHat k ^ 2 : ℝ) : ℂ) * z k ω‖ ≤
        (η * M * B_gg2) * Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1) := fun N ↦ by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.range (N + 1),
          ‖((γ k * γHat k ^ 2 : ℝ) : ℂ) * z k ω‖ ≤ (η * M) *
            ((Real.log ((k : ℝ) + (k0 : ℝ))) ^ (q - 2) / ((k : ℝ) + (k0 : ℝ))) := fun k _ ↦ by
        have hlog_k := log_pos_cast hk0_3 k
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hcancel : (η / ((k : ℝ) + (k0 : ℝ))) * (1 / Real.log ((k : ℝ) + (k0 : ℝ))) ^ 2 *
            (Real.log ((k : ℝ) + (k0 : ℝ))) ^ q =
            η * ((Real.log ((k : ℝ) + (k0 : ℝ))) ^ (q - 2) / ((k : ℝ) + (k0 : ℝ))) := by
          rw [← inv_sq_mul_rpow_eq hlog_k q]; ring
        calc γ k * γHat k ^ 2 * ‖z k ω‖
            ≤ γ k * γHat k ^ 2 * (M * Real.log ((k : ℝ) + (k0 : ℝ)) ^ q) :=
              mul_le_mul_of_nonneg_left (hM k) (by positivity)
          _ = M * ((η / ((k : ℝ) + (k0 : ℝ))) * (1 / Real.log ((k : ℝ) + (k0 : ℝ))) ^ 2 *
                Real.log ((k : ℝ) + (k0 : ℝ)) ^ q) := by dsimp only [γ, γHat]; ring
          _ = η * M * ((Real.log ((k : ℝ) + (k0 : ℝ))) ^ (q - 2) / ((k : ℝ) + (k0 : ℝ))) := by
              rw [hcancel]; ring
      calc ∑ k ∈ Finset.range (N + 1), ‖((γ k * γHat k ^ 2 : ℝ) : ℂ) * z k ω‖
          ≤ ∑ k ∈ Finset.range (N + 1), (η * M) *
              ((Real.log ((k : ℝ) + (k0 : ℝ))) ^ (q - 2) / ((k : ℝ) + (k0 : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = (η * M) * ∑ k ∈ Finset.range (N + 1),
              (Real.log ((k : ℝ) + (k0 : ℝ))) ^ (q - 2) / ((k : ℝ) + (k0 : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (η * M) * (B_gg2 * Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1)) :=
            mul_le_mul_of_nonneg_left (hB_gg2_sum N) (by positivity)
        _ = (η * M * B_gg2) * Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1) := by ring
    let T : ℕ → ℂ := fun N ↦ ∑ k ∈ Finset.range (N + 1), (γ k * γHat k : ℂ) * z k ω
    have hT_div_zero : Tendsto (fun N ↦ (Φ N)⁻¹ * T N) atTop (𝓝 0) := by
      let C_T : ℝ := C_bp + |ρ ^ 2 - 1| * (η * M * B_gg2) + |ρ| * B_gg + 2 * |ρ| * B_gg2'
      have hT_bound : ∀ N, ‖T N‖ ≤ C_T * Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1) := fun N ↦ by
        have hid := (dseg_step_identities ρ γHat γ (fun k ↦ z k ω) (fun k ↦ zHat k ω)
          (fun k ↦ s k ω) (fun k ↦ hz_rec k ω) (fun k ↦ hzHat_rec k ω) N).1
        dsimp only [T]; rw [hid]
        have hL_ge1 : 1 ≤ Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1) :=
          Real.one_le_rpow (log_gt_one_cast hk0_3 N).le (by linarith)
        have hb1 : ‖Complex.I * ∑ k ∈ Finset.range (N + 1),
            (γHat k : ℂ) * (z (k + 1) ω - z k ω)‖ ≤
            C_bp * Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1) := by
          rw [norm_mul, Complex.norm_I, one_mul]; exact hC_bp N
        have hb2 : ‖Complex.I * ((ρ ^ 2 - 1 : ℝ) : ℂ) * ∑ k ∈ Finset.range (N + 1),
            ((γ k * γHat k ^ 2 : ℝ) : ℂ) * z k ω‖ ≤
            (|ρ ^ 2 - 1| * (η * M * B_gg2)) * Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1) := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            mul_assoc]
          exact mul_le_mul_of_nonneg_left (hC_gg2 N) (abs_nonneg _)
        have hb3 : ‖Complex.I * (ρ : ℂ) * ∑ k ∈ Finset.range (N + 1),
            ((γ k * γHat k : ℝ) : ℂ) * (s k ω : ℂ) * z k ω‖ ≤
            (|ρ| * B_gg) * Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1) := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |ρ| * ‖∑ k ∈ Finset.range (N + 1),
                  ((γ k * γHat k : ℝ) : ℂ) * (s k ω : ℂ) * z k ω‖
              ≤ |ρ| * B_gg := mul_le_mul_of_nonneg_left (hB_gg N) (abs_nonneg _)
            _ ≤ (|ρ| * B_gg) * Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1) := by
                simpa only [mul_one] using
                  mul_le_mul_of_nonneg_left hL_ge1 (mul_nonneg (abs_nonneg _) hB_gg_pos.le)
        have hb4 : ‖(2 * ρ : ℂ) * ∑ k ∈ Finset.range (N + 1),
            ((γ k * γHat k ^ 2 : ℝ) : ℂ) * (s k ω : ℂ) * z k ω‖ ≤
            (2 * |ρ| * B_gg2') * Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1) := by
          rw [norm_mul, show (2 * ρ : ℂ) = ((2 * ρ : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |ρ| * ‖∑ k ∈ Finset.range (N + 1),
                  ((γ k * γHat k ^ 2 : ℝ) : ℂ) * (s k ω : ℂ) * z k ω‖
              ≤ 2 * |ρ| * B_gg2' := mul_le_mul_of_nonneg_left (hB_gg2' N) (by positivity)
            _ ≤ (2 * |ρ| * B_gg2') * Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1) := by
                simpa only [mul_one] using
                  mul_le_mul_of_nonneg_left hL_ge1 (by positivity)
        calc ‖(Complex.I * ∑ k ∈ Finset.range (N + 1), (γHat k : ℂ) * (z (k + 1) ω - z k ω) -
                Complex.I * ((ρ ^ 2 - 1 : ℝ) : ℂ) * ∑ k ∈ Finset.range (N + 1),
                  ((γ k * γHat k ^ 2 : ℝ) : ℂ) * z k ω) +
              Complex.I * (ρ : ℂ) * ∑ k ∈ Finset.range (N + 1),
                ((γ k * γHat k : ℝ) : ℂ) * (s k ω : ℂ) * z k ω +
              (2 * ρ : ℂ) * ∑ k ∈ Finset.range (N + 1),
                ((γ k * γHat k ^ 2 : ℝ) : ℂ) * (s k ω : ℂ) * z k ω‖
            ≤ ‖Complex.I * ∑ k ∈ Finset.range (N + 1), (γHat k : ℂ) * (z (k + 1) ω - z k ω) -
                  Complex.I * ((ρ ^ 2 - 1 : ℝ) : ℂ) * ∑ k ∈ Finset.range (N + 1),
                    ((γ k * γHat k ^ 2 : ℝ) : ℂ) * z k ω‖ +
                ‖Complex.I * (ρ : ℂ) * ∑ k ∈ Finset.range (N + 1),
                  ((γ k * γHat k : ℝ) : ℂ) * (s k ω : ℂ) * z k ω‖ +
                ‖(2 * ρ : ℂ) * ∑ k ∈ Finset.range (N + 1),
                  ((γ k * γHat k ^ 2 : ℝ) : ℂ) * (s k ω : ℂ) * z k ω‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ (‖Complex.I * ∑ k ∈ Finset.range (N + 1), (γHat k : ℂ) * (z (k + 1) ω - z k ω)‖ +
                  ‖Complex.I * ((ρ ^ 2 - 1 : ℝ) : ℂ) * ∑ k ∈ Finset.range (N + 1),
                    ((γ k * γHat k ^ 2 : ℝ) : ℂ) * z k ω‖) +
                (|ρ| * B_gg) * Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1) +
                (2 * |ρ| * B_gg2') * Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1) :=
              add_le_add (add_le_add (norm_sub_le _ _) hb3) hb4
          _ ≤ C_T * Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1) := by
              dsimp only [C_T]; linarith [hb1, hb2]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_const_nhds (x := max C_T 0)).div_atTop (tendsto_log_add_cast k0))
        (fun _ ↦ norm_nonneg _) fun N ↦ ?_
      have hlog_pos := log_pos_cast hk0_3 N
      rw [norm_mul, norm_inv, hΦ_norm N]
      calc (Real.log ((N : ℝ) + (k0 : ℝ)) ^ q)⁻¹ * ‖T N‖
          ≤ (Real.log ((N : ℝ) + (k0 : ℝ)) ^ q)⁻¹ *
              (C_T * Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1)) :=
            mul_le_mul_of_nonneg_left (hT_bound N)
              (inv_nonneg.mpr (Real.rpow_nonneg hlog_pos.le _))
        _ = C_T * (Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1) *
              Real.log ((N : ℝ) + (k0 : ℝ)) ^ (-q)) := by rw [Real.rpow_neg hlog_pos.le]; ring
        _ = C_T / Real.log ((N : ℝ) + (k0 : ℝ)) := by
            rw [← Real.rpow_add hlog_pos, show q - 1 + -q = (-1 : ℝ) by ring,
              Real.rpow_neg_one, div_eq_mul_inv]
        _ ≤ max C_T 0 / Real.log ((N : ℝ) + (k0 : ℝ)) :=
            div_le_div_of_nonneg_right (le_max_left C_T 0) hlog_pos.le
    have hz_succ_lim : Tendsto (fun N ↦ (Φ N)⁻¹ * z (N + 1) ω) atTop (𝓝 C) := by
      have h1 := (hC_lim.comp (tendsto_add_atTop_nat 1)).mul hΦ_ratio
      rw [mul_one] at h1
      refine h1.congr fun N ↦ ?_
      simp only [Function.comp_apply]
      rw [mul_comm (Φ N)⁻¹, ← div_eq_mul_inv, div_mul_div_cancel₀ (hΦ_ne (N + 1)),
        div_eq_mul_inv, mul_comm]
    have hsum_z_lim : Tendsto
        (fun N ↦ (Φ N)⁻¹ * ∑ k ∈ Finset.range (N + 1), (γ k : ℂ) * z k ω)
        atTop (𝓝 (Complex.I * C)) := by
      have ht1 := hz_succ_lim.const_mul Complex.I
      have ht2 := hΦ_div_top (u := fun _ ↦ Complex.I * z 0 ω) ⟨‖Complex.I * z 0 ω‖, fun _ ↦ le_rfl⟩
      have ht3 : Tendsto (fun N ↦ (Φ N)⁻¹ * (Complex.I * ((ρ ^ 2 - 1 : ℝ) : ℂ) * T N))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (hT_div_zero.const_mul (Complex.I * ((ρ ^ 2 - 1 : ℝ) : ℂ))).congr fun N ↦ by ring
      have ht4 := hΦ_div_top
        (u := fun N ↦ Complex.I * (ρ : ℂ) *
          ∑ k ∈ Finset.range (N + 1), (γ k : ℂ) * (s k ω : ℂ) * z k ω)
        ⟨|ρ| * B_g, fun N ↦ by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hB_g N) (abs_nonneg _)⟩
      have ht5 := hΦ_div_top
        (u := fun N ↦ (2 * ρ : ℂ) *
          ∑ k ∈ Finset.range (N + 1), ((γ k * γHat k : ℝ) : ℂ) * (s k ω : ℂ) * z k ω)
        ⟨2 * |ρ| * B_gg, fun N ↦ by
          rw [norm_mul, show (2 * ρ : ℂ) = ((2 * ρ : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left (hB_gg N) (by positivity)⟩
      have hcomb := (((ht1.sub ht2).sub ht3).add ht4).add ht5
      rw [sub_zero, sub_zero, add_zero, add_zero] at hcomb
      refine hcomb.congr fun N ↦ ?_
      rw [(dseg_step_identities ρ γHat γ (fun k ↦ z k ω) (fun k ↦ zHat k ω)
        (fun k ↦ s k ω) (fun k ↦ hz_rec k ω) (fun k ↦ hzHat_rec k ω) N).2.1]
      dsimp only [T]; ring
    have hsum_zHat_lim : Tendsto
        (fun N ↦ (Φ N)⁻¹ * ∑ k ∈ Finset.range (N + 1), (γ k : ℂ) * zHat k ω)
        atTop (𝓝 (Complex.I * C)) := by
      have ht2 := hΦ_div_top
        (u := fun N ↦ (ρ : ℂ) *
          ∑ k ∈ Finset.range (N + 1), ((γ k * γHat k : ℝ) : ℂ) * (s k ω : ℂ) * z k ω)
        ⟨|ρ| * B_gg, fun N ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hB_gg N) (abs_nonneg _)⟩
      have ht3 : Tendsto (fun N ↦ (Φ N)⁻¹ * (Complex.I * T N)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hT_div_zero.const_mul Complex.I).congr fun N ↦ by ring
      have hcomb := (hsum_z_lim.sub ht2).sub ht3
      rw [sub_zero, sub_zero] at hcomb
      refine hcomb.congr fun N ↦ ?_
      rw [(dseg_step_identities ρ γHat γ (fun k ↦ z k ω) (fun k ↦ zHat k ω)
        (fun k ↦ s k ω) (fun k ↦ hz_rec k ω) (fun k ↦ hzHat_rec k ω) N).2.2]
      dsimp only [T]; ring
    have hnorm_sum_lim : Tendsto (fun N ↦
        ‖∑ k ∈ Finset.range (N + 1), γ k • xHat k ω‖ / Real.log ((N : ℝ) + (k0 : ℝ)) ^ q)
        atTop (𝓝 ‖C‖) := by
      have h1 := (continuous_norm.tendsto (Complex.I * C)).comp hsum_zHat_lim
      rw [norm_mul, Complex.norm_I, one_mul] at h1
      refine h1.congr fun N ↦ ?_
      rw [Function.comp_apply, norm_mul, norm_inv, hΦ_norm N, ← div_eq_inv_mul,
        ← norm_planarToComplex]
      congr 2; rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Complex.real_smul]
    have hdiv_lim : Tendsto (fun N ↦
        ‖weightedAvg γ (fun j ↦ xHat j ω) N‖ / Real.log ((N : ℝ) + (k0 : ℝ)) ^ (q - 1))
        atTop (𝓝 (‖C‖ / η)) := by
      have h1 := hnorm_sum_lim.div (tendsto_sum_gammas_div_log hk0_3) hη₀.ne'
      refine h1.congr fun N ↦ ?_
      have hΓ_pos : 0 < ∑ k ∈ Finset.range (N + 1), γ k :=
        Finset.sum_pos (fun k _ ↦ div_pos hη₀ (by positivity))
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      have hlog_pos := log_pos_cast hk0_3 N
      have hlog_ne := hlog_pos.ne'
      have hΓ_ne := hΓ_pos.ne'
      have hpow_ne := (Real.rpow_pos_of_pos hlog_pos q).ne'
      rw [weightedAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΓ_pos.le),
        sub_eq_add_neg, Real.rpow_add hlog_pos, Real.rpow_neg_one]
      dsimp only [Pi.div_apply, γ]
      field_simp [hΓ_ne, hlog_ne, hpow_ne]
    have hfin := Filter.Tendsto.pos_mul_atTop (div_pos (norm_pos_iff.mpr hC_ne) hη₀)
      hdiv_lim hlog_qm1_top
    refine hfin.congr fun N ↦ ?_
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (log_pos_cast hk0_3 N) _).ne'

end AsymptoticsAndDivergence

/-! ### Main Theorem -/

/-- Divergence of both the last iterate and the `γ`-weighted extrapolated average for same-sample
stochastic extragradient (`S-SEG`) under DSEG step sizes `γHat k = 1 / Real.log (k + k0)` and
`γ k = η / (k + k0)` when `0 < η < 1 / 10`. -/
theorem same_sample_dseg_gamma_average_divergence {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1 / 10) :
    ∃ (F_samp : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (L : ℝ) (k0 : ℕ),
      0 < L ∧
      1 < k0 ∧
      let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := meanOperator F_samp
      let γHat : ℕ → ℝ := fun k ↦ 1 / Real.log (k + k0 : ℝ)
      let γ : ℕ → ℝ := fun k ↦ η / (k + k0 : ℝ)
      GameTheory.IsMonotoneOperatorOn Set.univ F ∧
      IsUniformLipschitzOn Set.univ L F_samp ∧
      (∀ x, IsMintyVIPSol Set.univ F x ↔ x = 0) ∧
      (∀ k, 0 < γ k ∧ γ k ≤ γHat k ∧ γHat k < 1 / (3 * L)) ∧
      ¬ Summable (fun k ↦ γ k * γHat k) ∧
      Summable (fun k ↦ (γ k) ^ 2) ∧
      Summable (fun k ↦ γ k * (γHat k) ^ 2) ∧
      ∀ x0 : EuclideanSpace ℝ (Fin 2), x0 ≠ 0 →
        let iSeq : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
        let x := segIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
          F_samp γHat γ iSeq iSeq (fun _ ↦ x0)
        let xHat := segExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
          F_samp γHat γ iSeq iSeq (fun _ ↦ x0)
        IsUnbiasedOracle iidBitMeasure iidBitFiltration F F_samp x iSeq ∧
        (∀ᵐ ω ∂iidBitMeasure,
          Tendsto (fun k ↦ ‖x k ω‖) atTop atTop ∧
          Tendsto (fun N ↦ ‖weightedAvg γ (fun j ↦ xHat j ω) N‖) atTop atTop) := by
  let ρ_nat : ℕ := 2 + Nat.ceil (Real.sqrt (2 / η + 1))
  let ρ : ℝ := (ρ_nat : ℝ)
  have hρ_sq : 2 / η + 1 ≤ ρ ^ 2 := by
    have hsqrt_le : Real.sqrt (2 / η + 1) ≤ ρ := by
      have hceil_le : Nat.ceil (Real.sqrt (2 / η + 1)) ≤ ρ_nat := by omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
    calc 2 / η + 1 = (Real.sqrt (2 / η + 1)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ ρ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  let q : ℝ := η * (ρ ^ 2 - 1)
  have hq_ge2 : 2 ≤ q := by
    have h1 : 2 / η ≤ ρ ^ 2 - 1 := by linarith
    calc (2 : ℝ) = η * (2 / η) := by field_simp [hη₀.ne']
      _ ≤ η * (ρ ^ 2 - 1) := mul_le_mul_of_nonneg_left h1 hη₀.le
  let L : ℝ := Real.sqrt (ρ ^ 2 + 1)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  let M_b : ℝ := |ρ ^ 2 - 1| + |ρ| + 2 * |ρ| + 1
  let k0 : ℕ := max 4 (max (Nat.ceil (Real.exp (3 * L)) + 1) (Nat.ceil (2 * M_b * η) + 1))
  have hk0_ge4 : 4 ≤ k0 := le_max_left _ _
  have hk0_ge3 : 3 ≤ k0 := by omega
  have hk0_gt1 : 1 < k0 := by omega
  have hk0_exp : Real.exp (3 * L) < (k0 : ℝ) := by
    have h2 : ((Nat.ceil (Real.exp (3 * L)) + 1 : ℕ) : ℝ) ≤ (k0 : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    push_cast at h2; linarith [Nat.le_ceil (Real.exp (3 * L))]
  have hk0_Mb : 2 * M_b * η ≤ (k0 : ℝ) := by
    have h2 : ((Nat.ceil (2 * M_b * η) + 1 : ℕ) : ℝ) ≤ (k0 : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
    push_cast at h2; linarith [Nat.le_ceil (2 * M_b * η)]
  have hstep : ∀ k : ℕ, M_b * (η / ((k : ℝ) + (k0 : ℝ))) ≤ 1 / 2 := fun k ↦ by
    have hle : 2 * M_b * η ≤ (k : ℝ) + (k0 : ℝ) :=
      hk0_Mb.trans (by linarith [show (0 : ℝ) ≤ k by positivity])
    rw [show M_b * (η / ((k : ℝ) + (k0 : ℝ))) =
        (2 * M_b * η) / (2 * ((k : ℝ) + (k0 : ℝ))) by field_simp,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hstep_abs : ∀ k : ℕ, M_b * |η / ((k : ℝ) + (k0 : ℝ))| ≤ 1 / 2 := fun k ↦ by
    rw [abs_of_pos (div_pos hη₀ (by positivity))]; exact hstep k
  have hγle : ∀ k : ℕ, η / ((k : ℝ) + (k0 : ℝ)) ≤ 1 / Real.log ((k : ℝ) + (k0 : ℝ)) := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + (k0 : ℝ) := by positivity
    have hlog_pos := log_pos_cast hk0_ge3 k
    have hlog_le : Real.log ((k : ℝ) + (k0 : ℝ)) ≤ (k : ℝ) + (k0 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hk_pos]
    rw [div_le_div_iff₀ hk_pos hlog_pos, one_mul]
    nlinarith [hlog_pos, hη₀, hη₁, hlog_le]
  have hγHat_lt : ∀ k : ℕ, 1 / Real.log ((k : ℝ) + (k0 : ℝ)) < 1 / (3 * L) := fun k ↦ by
    have hk0_le : (k0 : ℝ) ≤ (k : ℝ) + (k0 : ℝ) := by linarith [show (0 : ℝ) ≤ k by positivity]
    have h3L_lt : 3 * L < Real.log ((k : ℝ) + (k0 : ℝ)) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (hk0_exp.trans_le hk0_le)
    exact one_div_lt_one_div_of_lt (by positivity) h3L_lt
  refine ⟨planarSampleOp ρ 0, L, k0, hL_pos, hk0_gt1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [meanOperator_planarSampleOp]; exact isMonotoneOperatorOn_rotJ
  · refine ⟨hL_pos, fun i x _ y _ ↦ ?_⟩
    simpa only [abs_zero, add_zero, one_pow] using lipschitz_planarSampleOp ρ 0 i x y
  · intro x; rw [meanOperator_planarSampleOp, isMintyVIPSol_iff]
    simpa only [Set.mem_univ, true_and, forall_const] using rotJ_unique_minty_sol x
  · exact fun k ↦ ⟨div_pos hη₀ (by positivity), hγle k, hγHat_lt k⟩
  · exact not_summable_gamma_gammaHat hη₀ hk0_ge3
  · exact summable_gamma_sq η k0
  · exact summable_gamma_gammaHat_sq hk0_ge4
  · intro x0 hx0
    have hγHat_le : ∀ k : ℕ, |1 / Real.log ((k : ℝ) + (k0 : ℝ))| ≤ 1 := fun k ↦ by
      rw [abs_of_pos (one_div_pos.mpr (log_pos_cast hk0_ge3 k))]
      exact (one_div_le_one_div_of_le zero_lt_one (log_gt_one_cast hk0_ge3 k).le).trans_eq
        one_div_one
    exact ⟨isUnbiasedOracle_dseg hγHat_le rfl hstep_abs x0,
      dseg_ae_divergence hη₀ hk0_ge4 rfl hq_ge2 rfl hstep x0 hx0⟩

end Papers.arxiv_2608_06182

end
