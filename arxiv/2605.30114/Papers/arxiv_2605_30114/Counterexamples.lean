/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, "On the coefficient
   formula for de Branges-Rovnyak norms", arXiv:2605.30114 (v3),
   https://arxiv.org/abs/2605.30114v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30114.BlaschkeBridge
public import Papers.arxiv_2605_30114.RationalCase
public import PaperLib.Analysis.Complex.DiskSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counterexamples from Section 6 (`arXiv:2605.30114v3`)

Formalizes the two corollaries of Theorem `\label{T:negative}` in Section 6 of Thomas Ransford,
*"On the coefficient formula for de Branges--Rovnyak norms"*, `arXiv:2605.30114v3`:

* `corollary_p_lt_two`: sharpness of Theorem `\label{T:H2}`—there exist a
  Pythagorean pair `(a, b)` (paper `(b, a)`) and $F \in \mathcal{H}(b)$ such that
  $\phi := b / a \in \bigcap_{0 < p < 2} H^p(\mathbb{D})$, yet
  $\sum_{n \ge 0} \overline{\hat{\phi}(n)} \hat{F}(n)$ diverges.
* `corollary_h1`: instability under Blaschke multiplication—taking
  $\phi(z) = 1 / (1 - z) \in N^+ \setminus H^1$, the formula `\eqref{E:H2formula}` holds for
  every $F \in \mathcal{H}(b)$ (with conditional series limits), yet for a lacunary Blaschke
  product $B$, `(a, B ^ 2 * b)` is a Pythagorean pair whose coefficient formula fails for at least
  one $F \in \mathcal{H}(B^2 b)$.

## Main declarations

* `Papers.arxiv_2605_30114.corollary_p_lt_two`
* `Papers.arxiv_2605_30114.corollary_h1`

## Source correspondence

* `arXiv_R2.tex`:
  - `\label{C:p<2}`: `corollary_p_lt_two`.
  - `\label{C:H1}`: `corollary_h1`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_30114

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Polynomial

open TauCeti DeBrangesRovnyak

/-! ### 1. Canonical Lacunary Blaschke Product and Disk Hardy Bridges -/

private noncomputable def lacunaryZeros (n : ℕ) : ℝ := 1 - (1 / 3 : ℝ) ^ (n + 1)

private lemma lacunaryZeros_mem (n : ℕ) : lacunaryZeros n ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp [lacunaryZeros]
  have hpow_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ (n + 1) := by positivity
  have hpow_le : (1 / 3 : ℝ) ^ (n + 1) ≤ 1 / 3 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos n)
  exact ⟨by linarith, by linarith⟩

private lemma lacunaryZeros_ratio (n : ℕ) :
    (1 - lacunaryZeros (n + 1)) / (1 - lacunaryZeros n) = 1 / 3 := by
  dsimp [lacunaryZeros]
  have hpow : (1 / 3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  simp only [sub_sub_cancel, pow_succ]
  field_simp [hpow]

private lemma lacunaryZeros_bddAbove :
    BddAbove (Set.range fun n : ℕ ↦ (1 - lacunaryZeros (n + 1)) / (1 - lacunaryZeros n)) := by
  rw [show (fun n : ℕ ↦ (1 - lacunaryZeros (n + 1)) / (1 - lacunaryZeros n)) = fun _ ↦ 1 / 3 from
    funext lacunaryZeros_ratio, Set.range_const]
  exact bddAbove_singleton

private lemma lacunaryZeros_sSup_lt :
    sSup (Set.range fun n : ℕ ↦ (1 - lacunaryZeros (n + 1)) / (1 - lacunaryZeros n)) < 1 / 2 := by
  rw [show (fun n : ℕ ↦ (1 - lacunaryZeros (n + 1)) / (1 - lacunaryZeros n)) = fun _ ↦ 1 / 3 from
    funext lacunaryZeros_ratio, Set.range_const, csSup_singleton]
  norm_num

private lemma one_sub_mem_slitPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  left
  have hre : z.re < 1 := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  simp [hre]

private lemma norm_log_one_sub_le_rpow {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ‖Complex.log (1 - z)‖ ≤
      max (δ⁻¹ + Real.pi) ((1 + Real.pi) * (2 : ℝ) ^ δ) * ‖1 - z‖ ^ (-δ) := by
  have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)
  have ht_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr hne
  have ht_le2 : ‖1 - z‖ ≤ 2 :=
    (norm_sub_le 1 z).trans (by rw [norm_one]; linarith [mem_ball_zero_iff.mp hz])
  have hnorm_log : ‖Complex.log (1 - z)‖ ≤ |Real.log ‖1 - z‖| + Real.pi := by
    rw [Complex.log]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      simp [Complex.norm_real, Complex.norm_I, Complex.abs_arg_le_pi]
  rcases le_or_gt ‖1 - z‖ 1 with ht1 | ht1
  · have hpow_ge : 1 ≤ ‖1 - z‖ ^ (-δ) := by
      rw [Real.rpow_neg ht_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos ht_pos δ)]
      exact Real.rpow_le_one ht_pos.le ht1 hδ.le
    have hlog_le : |Real.log ‖1 - z‖| ≤ δ⁻¹ * ‖1 - z‖ ^ (-δ) := by
      rw [abs_of_nonpos (Real.log_nonpos ht_pos.le ht1)]
      have hx : 0 < ‖1 - z‖ ^ (-δ) := Real.rpow_pos_of_pos ht_pos (-δ)
      have hlog_rpow : -Real.log ‖1 - z‖ = δ⁻¹ * Real.log (‖1 - z‖ ^ (-δ)) := by
        rw [Real.log_rpow ht_pos]
        field_simp [hδ.ne']
      rw [hlog_rpow]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
      exact (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    calc ‖Complex.log (1 - z)‖
        ≤ δ⁻¹ * ‖1 - z‖ ^ (-δ) + Real.pi := by linarith
      _ ≤ δ⁻¹ * ‖1 - z‖ ^ (-δ) + Real.pi * ‖1 - z‖ ^ (-δ) := by
          linarith [le_mul_of_one_le_right Real.pi_pos.le hpow_ge]
      _ = (δ⁻¹ + Real.pi) * ‖1 - z‖ ^ (-δ) := by ring
      _ ≤ max (δ⁻¹ + Real.pi) ((1 + Real.pi) * (2 : ℝ) ^ δ) * ‖1 - z‖ ^ (-δ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le _)
  · have hlog_le : |Real.log ‖1 - z‖| ≤ 1 := by
      rw [abs_of_nonneg (Real.log_nonneg ht1.le)]
      exact (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
    have hpow_ge : (2 : ℝ) ^ (-δ) ≤ ‖1 - z‖ ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos ht_pos ht_le2 (neg_nonpos.mpr hδ.le)
    have h1_le : 1 ≤ (2 : ℝ) ^ δ * ‖1 - z‖ ^ (-δ) := by
      have h := mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg zero_le_two δ)
      rwa [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero] at h
    calc ‖Complex.log (1 - z)‖
        ≤ 1 + Real.pi := by linarith
      _ ≤ (1 + Real.pi) * ((2 : ℝ) ^ δ * ‖1 - z‖ ^ (-δ)) :=
          le_mul_of_one_le_right (by positivity) h1_le
      _ = ((1 + Real.pi) * (2 : ℝ) ^ δ) * ‖1 - z‖ ^ (-δ) := by ring
      _ ≤ max (δ⁻¹ + Real.pi) ((1 + Real.pi) * (2 : ℝ) ^ δ) * ‖1 - z‖ ^ (-δ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_pos.le _)

private lemma diskIntegralMeanLp_rpow_eq_inv_two_pi_interval {p : ℝ} (r : ℝ) (f : ℂ → ℂ)
    (hp0 : 0 < p) :
    diskIntegralMeanLp p r f ^ p =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p := by
  rw [diskIntegralMeanLp_def, ← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)),
    one_div_mul_cancel hp0.ne', Real.rpow_one]
  congr 1
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [mul_comm (θ : ℂ) Complex.I]

private lemma memDiskHardySpace_of_le_one_sub_cpow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p γ C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hγ : γ < 1 / p) (hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-γ)) :
    Complex.MemDiskHardySpace f p := by
  let m : ℕ := Nat.ceil (1 / p)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (one_div_pos.mpr hp)
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have h1_le_mp : 1 ≤ (m : ℝ) * p := by
    have hceil : 1 / p ≤ m := Nat.le_ceil (1 / p)
    exact (div_le_iff₀ hp).mp hceil
  let _ : Fact (1 ≤ (m : ℝ) * p) := ⟨h1_le_mp⟩
  have hγm : ((γ / m : ℝ) : ℂ).re < 1 / ((m : ℝ) * p) := by
    rw [Complex.ofReal_re, div_lt_iff₀ hm_real_pos]
    calc γ < 1 / p := hγ
      _ = (1 / ((m : ℝ) * p)) * m := by field_simp [hp.ne', hm_real_pos.ne']
  let g : Complex.DiskHardySpace ((m : ℝ) * p) :=
    Complex.DiskHardySpace.powerSubOne ((m : ℝ) * p) ((γ / m : ℝ) : ℂ) hγm
  have hg_rpow : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ^ p ≤ C ^ p * ‖g z‖ ^ ((m : ℝ) * p) := fun z hz ↦ by
    have hgz : g z = (1 - z) ^ (-((γ / m : ℝ) : ℂ)) :=
      Complex.DiskHardySpace.powerSubOne_apply_of_mem _ _ hz
    have hgn : ‖g z‖ = ‖1 - z‖ ^ (-(γ / m)) := by
      rw [hgz, ← Complex.ofReal_neg, Complex.norm_cpow_real]
    have hpow_g : ‖g z‖ ^ ((m : ℝ) * p) = (‖1 - z‖ ^ (-γ)) ^ p := by
      rw [hgn, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      field_simp [hm_real_pos.ne']
    rw [hpow_g, ← Real.mul_rpow hC (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hbd z hz) hp.le
  refine ⟨hf, hp, C * ‖g‖ ^ (m : ℝ), by positivity, fun r hr ↦ ?_⟩
  have hmp_pos : 0 < (m : ℝ) * p := mul_pos hm_real_pos hp
  have hcont_f : ContinuousOn
      (fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p)
      (Set.uIcc 0 (2 * Real.pi)) := by
    refine Continuous.continuousOn ?_
    refine ((hf.continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))) fun θ ↦ ?_).norm).rpow_const
      fun _ ↦ Or.inr hp.le
    rw [mem_ball_zero_iff]
    change ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ < 1
    rw [norm_mul, Complex.norm_of_nonneg hr.1,
      mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr.2
  have hcont_g : ContinuousOn
      (fun θ : ℝ ↦ C ^ p * ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ ((m : ℝ) * p))
      (Set.uIcc 0 (2 * Real.pi)) := by
    refine Continuous.continuousOn (continuous_const.mul ?_)
    refine ((g.differentiableOn.continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))) fun θ ↦ ?_).norm).rpow_const
      fun _ ↦ Or.inr hmp_pos.le
    rw [mem_ball_zero_iff]
    change ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ < 1
    rw [norm_mul, Complex.norm_of_nonneg hr.1,
      mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr.2
  have hint_le :
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p ≤
        (C * ‖g‖ ^ (m : ℝ)) ^ p := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
      hcont_f.intervalIntegrable hcont_g.intervalIntegrable fun θ _ ↦ by
        refine hg_rpow _ ?_
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1,
          mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr.2
    rw [intervalIntegral.integral_const_mul] at hmono
    have hmean := Complex.DiskHardySpace.radialMean_le_norm_rpow g hr
    rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral] at hmean
    calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p
        ≤ C ^ p * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ ((m : ℝ) * p)) := by
          have := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)
          linarith
      _ ≤ C ^ p * ‖g‖ ^ ((m : ℝ) * p) :=
          mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg hC p)
      _ = (C * ‖g‖ ^ (m : ℝ)) ^ p := by
          rw [Real.mul_rpow hC (Real.rpow_nonneg (norm_nonneg g) _),
            ← Real.rpow_mul (norm_nonneg g)]
  rw [← diskIntegralMeanLp_rpow_eq_inv_two_pi_interval r f hp] at hint_le
  exact (Real.rpow_le_rpow_iff (diskIntegralMeanLp_nonneg p r f) (by positivity) hp).mp hint_le

/-! ### 2. Corollary `\label{C:p<2}`: Sharpness of Theorem `\label{T:H2}` -/

/-- **Corollary `\label{C:p<2}` (`arXiv_R2.tex:931-947`)**: there exist a Pythagorean pair `(a, b)`
(paper `(b, a)`) and $F \in \mathcal{H}(b)$ such that
$\phi := b / a \in \bigcap_{0 < p < 2} H^p(\mathbb{D})$, yet
$\sum_{n \ge 0} \overline{\hat{\phi}(n)} \hat{F}(n)$ diverges. -/
theorem corollary_p_lt_two :
    ∃ (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)),
      Complex.IsPythagoreanPair a b ∧
      (∀ p : ℝ, 0 < p → p < 2 → Complex.MemDiskHardySpace (smirnovQuot a b) p) ∧
      ∃ F : DeBrangesRovnyakSpace b,
        ¬ ∃ s : ℂ, Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
          starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
            hardyBasis.repr (DeBrangesRovnyakSpace.toHardy b F) n)
          Filter.atTop (𝓝 s) := by
  have hz_seq := isBlaschkeSeq_of_zeroCond
    lacunaryZeros_mem lacunaryZeros_bddAbove lacunaryZeros_sSup_lt
  let B := Complex.blaschkeSeqHInfty 1 hz_seq
  have hB := isDiskBlaschkeProductWithZeros_blaschkeSeqHInfty 1 hz_seq
  let φ₀ : ℂ → ℂ := fun z ↦ -Complex.log (1 - z)
  have hφ₀_sm : Complex.IsDiskSmirnov φ₀ := Complex.isDiskSmirnov_log_one_sub.neg
  have hφ₀_real : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 1 → (φ₀ (x : ℂ)).im = 0 := fun x hx ↦ by
    have hx1 : x < 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hx
      exact hx.2
    have hlog := Complex.ofReal_log (by linarith : 0 ≤ 1 - x)
    dsimp [φ₀]
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) from by push_cast; rfl, ← hlog]
    simp
  have hφ₀_tendsto :
      Tendsto (fun r : ℝ ↦ (φ₀ (r : ℂ)).re) (𝓝[<] (1 : ℝ)) atTop := by
    have h1r : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun r : ℝ ↦ 1 - r) := continuous_const.sub continuous_id
        have ht : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 (1 : ℝ)) (𝓝 (0 : ℝ)) := by
          simpa only [sub_self] using hc.tendsto 1
        exact ht.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun r hr ↦ sub_pos.mpr hr
    have hlog : Tendsto (fun r : ℝ ↦ -Real.log (1 - r)) (𝓝[<] (1 : ℝ)) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1r)
    refine hlog.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
    dsimp [φ₀]
    have hpos : 0 ≤ 1 - r := sub_nonneg.mpr (le_of_lt hr)
    rw [show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) from by push_cast; rfl,
      ← Complex.ofReal_log hpos]
    simp
  obtain ⟨a, b, hab, hquot, F, hdiv⟩ := theorem_negative hφ₀_sm hφ₀_real hφ₀_tendsto
    lacunaryZeros_mem lacunaryZeros_bddAbove lacunaryZeros_sSup_lt hB
  refine ⟨a, b, hab, fun p hp0 hp2 ↦ ?_, F, hdiv⟩
  let γ : ℝ := (1 / 2 + 1 / p) / 2
  have h_half_lt : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt hp0 hp2
  have hγ_gt : 1 / 2 < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < 1 / p := by dsimp [γ]; linarith
  let δ : ℝ := γ - 1 / 2
  have hδ : 0 < δ := sub_pos.mpr hγ_gt
  let C : ℝ := max (δ⁻¹ + Real.pi) ((1 + Real.pi) * (2 : ℝ) ^ δ)
  have hC : 0 ≤ C := (add_pos (inv_pos.mpr hδ) Real.pi_pos).le.trans (le_max_left _ _)
  refine memDiskHardySpace_of_le_one_sub_cpow (differentiableOn_smirnovQuot hab) hp0 hC hγ_lt
    fun z hz ↦ ?_
  rw [hquot z hz, norm_div, norm_mul, norm_pow,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
  have hB_le : ‖Complex.evalHInftyDisc B z‖ ^ 2 ≤ 1 := by
    have h1 : ‖Complex.evalHInftyDisc B z‖ ≤ 1 :=
      (Complex.norm_evalHInftyDisc_le B z).trans (Complex.norm_blaschkeSeqHInfty_le_one 1 hz_seq)
    nlinarith [norm_nonneg (Complex.evalHInftyDisc B z)]
  have hlog_le : ‖φ₀ z‖ ≤ C * ‖1 - z‖ ^ (-δ) := by
    simpa only [φ₀, norm_neg] using norm_log_one_sub_le_rpow hz hδ
  have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)
  have ht_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr hne
  have hden_pos : 0 < ‖1 - z‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht_pos (1 / 2)
  have hcomb : ‖1 - z‖ ^ (-δ) / ‖1 - z‖ ^ (1 / 2 : ℝ) = ‖1 - z‖ ^ (-γ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
    congr 1
    dsimp [δ]
    ring
  calc ‖Complex.evalHInftyDisc B z‖ ^ 2 * ‖φ₀ z‖ / ‖1 - z‖ ^ (1 / 2 : ℝ)
      ≤ 1 * (C * ‖1 - z‖ ^ (-δ)) / ‖1 - z‖ ^ (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul hB_le hlog_le (norm_nonneg _) zero_le_one) hden_pos.le
    _ = C * (‖1 - z‖ ^ (-δ) / ‖1 - z‖ ^ (1 / 2 : ℝ)) := by ring
    _ = C * ‖1 - z‖ ^ (-γ) := by rw [hcomb]

/-! ### 3. Corollary `\label{C:H1}`: Instability under Blaschke Multiplication -/

/-- **Corollary `\label{C:H1}` (`arXiv_R2.tex:955-982`)**: there exist a Pythagorean pair `(a, b)`
(paper `(b, a)`) and a Blaschke product `B` such that:
* $\phi := b / a \in N^+ \setminus H^1$;
* the coefficient formula `\eqref{E:H2formula}` holds (via conditional series limits) for every
  $F \in \mathcal{H}(b)$;
* `(a, B ^ 2 * b)` is a Pythagorean pair, yet the analogue of `\eqref{E:H2formula}` fails for at
  least one $F \in \mathcal{H}(B^2 b)$. -/
theorem corollary_h1 :
    ∃ (a b B : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)),
      Complex.IsPythagoreanPair a b ∧
      Complex.IsBlaschkeElement B ∧
      Complex.IsPythagoreanPair a (B ^ 2 * b) ∧
      Complex.IsDiskSmirnov (smirnovQuot a b) ∧
      ¬ Complex.MemDiskHardySpace (smirnovQuot a b) 1 ∧
      (∀ F : DeBrangesRovnyakSpace b,
        let f := DeBrangesRovnyakSpace.toHardy b F
        ∃ s : ℕ → ℂ, (∀ m : ℕ, HasCoeffSeriesLimit (smirnovQuot a b) f m (s m)) ∧
          Summable (fun m : ℕ ↦ ‖s m‖ ^ 2) ∧
          ‖F‖ ^ 2 = (∑' m : ℕ, ‖hardyBasis.repr f m‖ ^ 2) + ∑' m : ℕ, ‖s m‖ ^ 2) ∧
      (∃ F : DeBrangesRovnyakSpace (B ^ 2 * b),
        ¬ ∃ s : ℂ, Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
          starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a (B ^ 2 * b)) n) *
            hardyBasis.repr (DeBrangesRovnyakSpace.toHardy (B ^ 2 * b) F) n)
          Filter.atTop (𝓝 s)) := by
  let p : ℂ[X] := 1
  let q : ℂ[X] := 1 - Polynomial.X
  have hcop : IsCoprime p q := isCoprime_one_left
  have hq : ∀ z ∈ ball (0 : ℂ) 1, q.eval z ≠ 0 := fun z hz ↦ by
    dsimp [q]
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    exact Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)
  have hq0 : (q.eval 0).im = 0 ∧ 0 < (q.eval 0).re := by
    dsimp [q]; simp
  obtain ⟨r, a, b, hr_closed, _, _, _, hab, ha_eval, hb_eval⟩ :=
    exists_fejerRiesz_pythagoreanPair hcop hq hq0
  have hquot : ∀ z ∈ ball (0 : ℂ) 1, smirnovQuot a b z = (1 - z)⁻¹ := fun z hz ↦ by
    rw [smirnovQuot_apply, ha_eval z hz, hb_eval z hz, Polynomial.eval_one,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      div_div_div_cancel_right₀ (hr_closed z (ball_subset_closedBall hz)), one_div]
  have hsm : Complex.IsDiskSmirnov (smirnovQuot a b) :=
    hab.isDiskSmirnov_div.congr fun z _ ↦ (smirnovQuot_def a b z).symm
  have hnot_h1 : ¬ Complex.MemDiskHardySpace (smirnovQuot a b) 1 := by
    intro h1
    obtain ⟨_, _, M, _, hM⟩ := h1
    let _ : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
    refine Complex.DiskHardySpace.not_satisfiesHardyBound_powerSubOne 1 ⟨M, fun r hr ↦ ?_⟩
    rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral]
    have hmean := hM r hr
    have hrpow :
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖(1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-((1 / 1 : ℝ) : ℂ))‖ ^ (1 : ℝ) =
        diskIntegralMeanLp 1 r (smirnovQuot a b) := by
      have hsub := diskIntegralMeanLp_rpow_eq_inv_two_pi_interval r (smirnovQuot a b) zero_lt_one
      rw [Real.rpow_one] at hsub
      rw [hsub]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hz : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1,
          mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr.2
      have hcp : (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-((1 / 1 : ℝ) : ℂ)) =
          (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))⁻¹ := by
        norm_num
        exact Complex.cpow_neg_one _
      rw [hcp, hquot _ hz]
    rwa [hrpow]
  have hr_ne : r ≠ 0 := fun h0 ↦
    hr_closed 0 (mem_closedBall_self zero_le_one) (by rw [h0, Polynomial.eval_zero])
  have hrat : Complex.IsRationalHInfty b :=
    Complex.isRationalHInfty_iff.mpr ⟨p, r, hr_ne, fun z hz ↦ by
      rw [hb_eval z hz, div_mul_cancel₀ _ (hr_closed z (ball_subset_closedBall hz))]⟩
  have hsimple : HasSimpleCirclePoles a b := by
    rw [hasSimpleCirclePoles_def]
    refine ⟨p, q, hcop, hq, fun z hz ↦ by
      rw [hquot z hz, Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, one_div], fun ζ _ ↦ ?_⟩
    have hq_ne : q ≠ 0 := fun h0 ↦
      hq 0 (mem_ball_self zero_lt_one) (by rw [h0, Polynomial.eval_zero])
    have hdeg_le : ((Polynomial.X - Polynomial.C ζ) ^ (q.rootMultiplicity ζ)).natDegree ≤
        q.natDegree :=
      Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd q ζ) hq_ne
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg_le
    have hq_deg : q.natDegree ≤ 1 := by dsimp [q]; compute_degree!
    exact hdeg_le.trans hq_deg
  have hz_seq := isBlaschkeSeq_of_zeroCond
    lacunaryZeros_mem lacunaryZeros_bddAbove lacunaryZeros_sSup_lt
  let B := Complex.blaschkeSeqHInfty 1 hz_seq
  have hB_bl : Complex.IsBlaschkeElement B :=
    Complex.isBlaschkeElement_iff.mpr (Or.inr ⟨1, _, hz_seq, rfl⟩)
  have hB_in : Complex.IsInnerElement B := hB_bl.isInnerElement
  have hB_prod := isDiskBlaschkeProductWithZeros_blaschkeSeqHInfty 1 hz_seq
  have hab_p := Complex.isPythagoreanPair_iff.mp hab
  have ha_B2b : Complex.IsPythagoreanPair a (B ^ 2 * b) := by
    have hB_norm : ‖B‖ ≤ 1 := hB_in.norm_le_one
    have hB2b_norm : ‖B ^ 2 * b‖ ≤ 1 :=
      (norm_mul_le _ _).trans (by
        have h1 : ‖B ^ 2‖ ≤ 1 := (norm_pow_le _ 2).trans (pow_le_one₀ (norm_nonneg B) hB_norm)
        exact (mul_le_mul h1 hab_p.2.1 (norm_nonneg b) zero_le_one).trans_eq (one_mul 1))
    refine Complex.isPythagoreanPair_iff.mpr ⟨hab_p.1, hB2b_norm, hab_p.2.2.1, hab_p.2.2.2.1,
      hab_p.2.2.2.2.1, ?_⟩
    filter_upwards [hab_p.2.2.2.2.2, Complex.fatouRadialLimitProperty b, hB_in.2]
      with t hpy ⟨Lb, hLb⟩ ⟨LB, hLB, hLB_norm⟩
    have hlim : Complex.HasRadialBoundaryLimitAt (B ^ 2 * b) t (LB ^ 2 * Lb) := by
      simpa only [sq] using (hLB.mul hLB).mul hLb
    rw [hlim.radialBoundaryValue_eq, hLb.radialBoundaryValue_eq] at *
    rw [norm_mul, norm_pow, hLB_norm, one_pow, one_mul]
    exact hpy
  let φ₀ : ℂ → ℂ := fun z ↦ (1 - z) ^ (-(1 / 2 : ℂ))
  have hφ₀_real : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 1 → (φ₀ (x : ℂ)).im = 0 := fun x hx ↦ by
    have hx1 : x < 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hx
      exact hx.2
    dsimp [φ₀]
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) from by push_cast; rfl,
      show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) from by push_cast; rfl,
      ← Complex.ofReal_cpow (by linarith : 0 ≤ 1 - x), Complex.ofReal_im]
  have hφ₀_tendsto :
      Tendsto (fun r : ℝ ↦ (φ₀ (r : ℂ)).re) (𝓝[<] (1 : ℝ)) atTop := by
    have hsqrt : Tendsto (fun r : ℝ ↦ Real.sqrt (1 - r)) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun r : ℝ ↦ Real.sqrt (1 - r)) :=
          (continuous_const.sub continuous_id).sqrt
        have ht : Tendsto (fun r : ℝ ↦ Real.sqrt (1 - r)) (𝓝 (1 : ℝ)) (𝓝 (0 : ℝ)) := by
          simpa only [sub_self, Real.sqrt_zero] using hc.tendsto 1
        exact ht.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun r hr ↦ Real.sqrt_pos.mpr (sub_pos.mpr hr)
    have hinv : Tendsto (fun r : ℝ ↦ (Real.sqrt (1 - r))⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsqrt
    refine hinv.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
    have hpos : 0 ≤ 1 - r := sub_nonneg.mpr (le_of_lt hr)
    dsimp [φ₀]
    rw [show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) from by push_cast; rfl,
      show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) from by push_cast; rfl,
      ← Complex.ofReal_cpow hpos, Complex.ofReal_re, Real.rpow_neg hpos,
      ← Real.sqrt_eq_rpow]
  have hquot_B2b : ∀ z ∈ ball (0 : ℂ) 1,
      smirnovQuot a (B ^ 2 * b) z =
        (Complex.evalHInftyDisc B z) ^ 2 * φ₀ z / (1 - z) ^ (1 / 2 : ℂ) := fun z hz ↦ by
    have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)
    have hcp : (1 - z) ^ (1 / 2 : ℂ) * (1 - z) ^ (1 / 2 : ℂ) = 1 - z := by
      rw [← Complex.cpow_add _ _ hne]
      norm_num
    rw [smirnovQuot_apply, sq, Complex.evalHInftyDisc_mul_of_mem _ _ hz,
      Complex.evalHInftyDisc_mul_of_mem _ _ hz, mul_div_assoc _ _ (Complex.evalHInftyDisc a z),
      ← smirnovQuot_apply, hquot z hz]
    dsimp [φ₀]
    rw [← sq, Complex.cpow_neg, div_eq_mul_inv, mul_assoc, ← mul_inv, hcp]
  obtain ⟨F, hdiv⟩ := theorem_negative_of_pythagoreanPair hφ₀_real hφ₀_tendsto
    lacunaryZeros_mem lacunaryZeros_bddAbove lacunaryZeros_sSup_lt hB_prod ha_B2b hquot_B2b
  exact ⟨a, b, B, hab, hB_bl, ha_B2b, hsm, hnot_h1,
    fun F₀ ↦ rational_case_simple_poles_converse hab hrat hsimple F₀, F, hdiv⟩

end Papers.arxiv_2605_30114

end
