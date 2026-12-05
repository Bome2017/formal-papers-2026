module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Bingli Jiao, Rui
   Zhang, "Two-Timescale Antenna Positioning for Pinching-Antenna System Based on Statistical
   Channel Information", arXiv:2610.30670 (v1), https://arxiv.org/abs/2610.30670, DOI:
   https://doi.org/10.1109/TCOMM.2026.3745140. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30670.StatisticalChannel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to Large-Timescale Closed-Form Eq. (15)

Constructs a non-degenerate single-user (`N = 1, K = 1, L = 2, D > 0`) Rician PASS configuration
demonstrating that the Section III closed-form large-timescale position formula
`singleUserLargeOpt g` (Eq. 15, `\label{large_optimal}`) fails to maximize both:

- Problem (14)'s ergodic single-user maximum channel gain `ergodicSingleUserMaxGain` /
  `problem14Opt`, and
- Problem (12)'s ergodic max-min rate `ergodicMaxMinRate` / `problem12Opt`,

under standard Lean axioms. Geometrically, placing the PA on the `(7, 24, 25)` right triangle away
from the user (`xAlt = ![26]` vs. `singleUserLargeOpt = ![50]`) increases the expected virtual-AoD
deviation `E[|cos θ₁ - cos θ₀|]` between LoS and NLoS paths from `2 / π` to `≥ 24 / 25`,
producing a small-scale constructive-interference gain that outweighs the path-loss penalty.

## Source correspondence

Corresponds to `PASS_two_timescale.tex` (`arXiv:2610.30670v1`),
Section II Eqs. (12a)--(12d) (`\label{max1}`) and Section III Eqs. (14)--(15)
(`\label{max2}`--`\label{large_optimal}`).

## Formalization notes

Documents and proves `exists_eq15_counterexample` showing that Eq. (15) does not solve Problem (14)
or Problem (12) when `D_n > 0` and `2 ≤ L_{k,n}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_30670

open Real Complex MeasureTheory ProbabilityTheory Matrix

/-! ### 1. Analytic, Trigonometric, and Uniform-AoD Integral Helpers -/

private lemma log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  have hexp : (2 : ℝ) ^ (10 : ℕ) < Real.exp 7 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h2 : (2 : ℝ) ^ (10 : ℕ) < (2.7 : ℝ) ^ (7 : ℕ) := by norm_num
    have h3 : (2.7 : ℝ) ^ (7 : ℕ) < (Real.exp 1) ^ (7 : ℕ) :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    simpa [← Real.exp_nat_mul] using h2.trans h3
  have hlog := Real.log_lt_log (by positivity) hexp
  rw [Real.log_pow, Real.log_exp] at hlog
  norm_num at hlog
  linarith only [hlog]

private lemma sub_sq_div_two_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  let h : ℝ → ℝ := fun s ↦ Real.log (1 + s) - s + s ^ 2 / 2
  have hcont : ContinuousOn h (Set.Icc 0 t) := by
    refine ((ContinuousOn.log (continuousOn_const.add continuousOn_id) fun s hs ↦ ?_).sub
      continuousOn_id).add ((continuousOn_id.pow 2).div_const 2)
    dsimp only [Pi.add_apply, id_eq]
    linarith only [hs.1]
  have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt h (s ^ 2 / (1 + s)) s := fun s hs ↦ by
    have hs1 : 1 + s ≠ 0 := by linarith only [hs.1]
    have hd1 : HasDerivAt (fun r ↦ 1 + r) 1 s := (hasDerivAt_id s).const_add 1
    have hdsum := ((hd1.log hs1).sub (hasDerivAt_id s)).add ((hasDerivAt_pow 2 s).div_const 2)
    refine hdsum.congr_deriv ?_
    field_simp [hs1]
    ring
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc 0 t)) := fun s hs ↦ by
    rw [interior_Icc] at hs
    exact (hderiv s hs).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ s ∈ interior (Set.Icc 0 t), 0 ≤ deriv h s := fun s hs ↦ by
    rw [interior_Icc] at hs
    rw [(hderiv s hs).deriv]
    exact div_nonneg (sq_nonneg s) (by linarith only [hs.1])
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff hnonneg
  have hle := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  dsimp only [h] at hle
  have h0 : Real.log (1 + 0) - 0 + 0 ^ 2 / 2 = 0 := by simp
  linarith only [hle, h0]

private lemma sin_mul_sgn_abs {v c s : ℝ} (hs : 0 < s) (hbd : |s * c| ≤ 1) :
    v * Real.sin ((if 0 ≤ v * c then (1 : ℝ) else -1) * (s * c)) =
      |v| * |Real.sin (s * c)| := by
  set u := s * c
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have hu_le : u ≤ Real.pi := (le_abs_self u).trans (hbd.trans hpi)
  have hu_ge : -Real.pi ≤ u := by
    have := neg_le_of_abs_le hbd; linarith only [this, hpi]
  have hsin_nn : 0 ≤ c → 0 ≤ Real.sin u := fun hc ↦
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hs.le hc) hu_le
  have hsin_np : c ≤ 0 → Real.sin u ≤ 0 := fun hc ↦ by
    have h1 : 0 ≤ Real.sin (-u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hs.le hc))
        (by linarith only [hu_ge])
    rw [Real.sin_neg] at h1
    linarith only [h1]
  by_cases hv0 : v = 0
  · simp [hv0]
  · by_cases hc0 : c = 0
    · simp [u, hc0]
    · rcases lt_or_gt_of_ne hv0 with hv_neg | hv_pos <;>
          rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
      · have hvc : 0 ≤ v * c := by nlinarith only [hv_neg, hc_neg]
        simp only [hvc, ↓reduceIte, one_mul, abs_of_neg hv_neg, abs_of_nonpos (hsin_np hc_neg.le)]
        ring
      · have hvc : ¬ 0 ≤ v * c := not_le.mpr (mul_neg_of_neg_of_pos hv_neg hc_pos)
        simp only [hvc, ↓reduceIte, neg_one_mul, Real.sin_neg, abs_of_neg hv_neg,
          abs_of_nonneg (hsin_nn hc_pos.le)]
        ring
      · have hvc : ¬ 0 ≤ v * c := not_le.mpr (mul_neg_of_pos_of_neg hv_pos hc_neg)
        simp only [hvc, ↓reduceIte, neg_one_mul, Real.sin_neg, abs_of_pos hv_pos,
          abs_of_nonpos (hsin_np hc_neg.le)]
      · have hvc : 0 ≤ v * c := by nlinarith only [hv_pos, hc_pos]
        simp only [hvc, ↓reduceIte, one_mul, abs_of_pos hv_pos, abs_of_nonneg (hsin_nn hc_pos.le)]

private lemma abs_sin_ge_of_abs_le {u : ℝ} (hu : |u| ≤ 1 / 10) :
    (599 / 600 : ℝ) * |u| ≤ |Real.sin u| := by
  have h1 := (abs_sub_abs_le_abs_sub u (Real.sin u)).trans (Real.abs_sub_sin_le u)
  have h2 : |u| ^ 2 ≤ 1 / 100 := by nlinarith only [hu, abs_nonneg u]
  have h3 : |u| ^ 3 / 6 ≤ |u| / 600 := by
    have h := mul_le_mul_of_nonneg_left h2 (abs_nonneg u)
    nlinarith only [h]
  linarith only [h1, h3]

private lemma uniform_abs_cos_integral :
    ∫ θ, |Real.cos θ| ∂(TauCeti.Probability.uniformMeasure 0 Real.pi) = 2 / Real.pi := by
  rw [TauCeti.Probability.integral_uniformMeasure Real.pi_pos.le (fun θ ↦ |Real.cos θ|),
    sub_zero, smul_eq_mul]
  have hi1 : IntervalIntegrable (fun θ ↦ |Real.cos θ|) volume 0 (Real.pi / 2) :=
    Real.continuous_cos.abs.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ ↦ |Real.cos θ|) volume (Real.pi / 2) Real.pi :=
    Real.continuous_cos.abs.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hI1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| = 1 := by
    have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    rw [hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have hI2 : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| = 1 := by
    have hcongr : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| =
        ∫ θ in (Real.pi / 2)..Real.pi, -Real.cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)] at hθ
      have hsin : 0 ≤ Real.sin (θ - Real.pi / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
      rw [Real.sin_sub_pi_div_two] at hsin
      exact abs_of_nonpos (by linarith only [hsin])
    rw [hcongr, intervalIntegral.integral_neg, integral_cos, Real.sin_pi, Real.sin_pi_div_two]
    ring
  rw [hI1, hI2]
  ring

private lemma uniform_const_sub_cos_integral :
    ∫ θ, (24 / 25 - Real.cos θ) ∂(TauCeti.Probability.uniformMeasure 0 Real.pi) = 24 / 25 := by
  rw [TauCeti.Probability.integral_uniformMeasure Real.pi_pos.le (fun θ ↦ 24 / 25 - Real.cos θ),
    sub_zero, smul_eq_mul, intervalIntegral.integral_sub intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_cos, Real.sin_pi,
    Real.sin_zero, sub_self, sub_zero]
  field_simp [Real.pi_ne_zero]

/-! ### 2. Counterexample Setup on the `(7, 24, 25)` Right Triangle -/

private def eq15Geom : PassGeometry 1 1 where
  sx := 100
  sy := 10
  height := 7
  yCoord := ![0]
  smallLength := ![1 / 100]
  userPos := ![WithLp.toLp 2 ![50, 0, 0]]

private theorem eq15Geom_isValid : eq15Geom.IsValid := by
  rw [PassGeometry.isValid_def, eq15Geom]
  exact ⟨by norm_num, by norm_num, fun n ↦ by fin_cases n; norm_num,
    fun n ↦ by fin_cases n; norm_num, fun k ↦ by fin_cases k; simp; norm_num⟩

private def eq15Params : ChannelParams 1 1 where
  wavelength := 1
  waveIndex := 7 / 5
  refGain := 1
  pathLossExp := 1 / 100000
  powerScale := ![1]
  ricianFactor := fun _ _ ↦ 1
  numPaths := fun _ _ ↦ 2

private theorem eq15Params_isValid : eq15Params.IsValid := by
  rw [ChannelParams.isValid_def, eq15Params]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun n ↦ by fin_cases n; norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩

private def eq15XOpt : Fin 1 → ℝ := singleUserLargeOpt eq15Geom

private def eq15XAlt : Fin 1 → ℝ := ![26]

private lemma eq15XOpt_zero : eq15XOpt 0 = 50 := by
  rw [eq15XOpt, singleUserLargeOpt_def, eq15Geom]
  have hy : (![0] : Fin 1 → ℝ) 0 = 0 := rfl
  have h0 : ((![WithLp.toLp 2 ![50, 0, 0]] : Fin 1 → EuclideanSpace ℝ (Fin 3)) 0) 0 = 50 := rfl
  have hs : (![1 / 100] : Fin 1 → ℝ) 0 = 1 / 100 := rfl
  dsimp only
  rw [h0, hs]
  norm_num

private lemma eq15XOpt_mem : eq15XOpt ∈ feasibleLargeX eq15Geom :=
  (mem_feasibleLargeX_iff _ _).mpr fun n ↦ singleUserLargeOpt_mem_largeRegion eq15Geom_isValid n

private lemma eq15XAlt_mem : eq15XAlt ∈ feasibleLargeX eq15Geom :=
  (mem_feasibleLargeX_iff _ _).mpr fun n ↦ by
    rw [mem_largeRegion_iff, eq15Geom, eq15XAlt]; fin_cases n; norm_num

private lemma eq15_distToUser_sq (x₀ : Fin 1 → ℝ) :
    distToUser eq15Geom x₀ 0 0 ^ 2 = (x₀ 0 - 50) ^ 2 + 49 := by
  rw [distToUser_sq, eq15Geom]
  have hy : (![0] : Fin 1 → ℝ) 0 = 0 := rfl
  have h0 : ((![WithLp.toLp 2 ![50, 0, 0]] : Fin 1 → EuclideanSpace ℝ (Fin 3)) 0) 0 = 50 := rfl
  have h1 : ((![WithLp.toLp 2 ![50, 0, 0]] : Fin 1 → EuclideanSpace ℝ (Fin 3)) 0) 1 = 0 := rfl
  have h2 : ((![WithLp.toLp 2 ![50, 0, 0]] : Fin 1 → EuclideanSpace ℝ (Fin 3)) 0) 2 = 0 := rfl
  dsimp only
  rw [hy, h0, h1, h2]
  ring

private lemma eq15_dist_xOpt : distToUser eq15Geom eq15XOpt 0 0 = 7 := by
  refine (sq_eq_sq₀ (distToUser_nonneg _ _ _ _) (by norm_num)).mp ?_
  rw [eq15_distToUser_sq, eq15XOpt_zero]
  norm_num

private lemma eq15_dist_xAlt : distToUser eq15Geom eq15XAlt 0 0 = 25 := by
  refine (sq_eq_sq₀ (distToUser_nonneg _ _ _ _) (by norm_num)).mp ?_
  rw [eq15_distToUser_sq, show eq15XAlt 0 = 26 from rfl]
  norm_num

private lemma eq15_losAoD_cos_xOpt : Real.cos (losAoD eq15Geom eq15XOpt 0 0) = 0 := by
  rw [losAoD_def, eq15_dist_xOpt, eq15XOpt_zero, eq15Geom]
  have h0 : ((![WithLp.toLp 2 ![50, 0, 0]] : Fin 1 → EuclideanSpace ℝ (Fin 3)) 0) 0 = 50 := rfl
  dsimp only
  rw [h0, sub_self, zero_div, Real.arccos_zero, Real.cos_pi_div_two]

private lemma eq15_losAoD_cos_xAlt : Real.cos (losAoD eq15Geom eq15XAlt 0 0) = 24 / 25 := by
  rw [losAoD_def, eq15_dist_xAlt, show eq15XAlt 0 = 26 from rfl, eq15Geom]
  have h0 : ((![WithLp.toLp 2 ![50, 0, 0]] : Fin 1 → EuclideanSpace ℝ (Fin 3)) 0) 0 = 50 := rfl
  dsimp only
  rw [h0, show ((50 : ℝ) - 26) / 25 = 24 / 25 by norm_num, Real.cos_arccos (by norm_num)
    (by norm_num)]

private lemma eq15_losPathResp_of_dist_nat {k : ℕ} {x₀ : Fin 1 → ℝ}
    (hd : distToUser eq15Geom x₀ 0 0 = (k : ℝ)) :
    losPathResp eq15Geom eq15Params x₀ 0 0 =
      ((Real.sqrt ((k : ℝ) ^ (-(1 / 100000 : ℝ)) / 2) : ℝ) : ℂ) := by
  rw [losPathResp_def, hd, show eq15Params.refGain = 1 from rfl,
    show eq15Params.pathLossExp = 1 / 100000 from rfl,
    show eq15Params.ricianFactor 0 0 = 1 from rfl,
    show eq15Params.wavelength = 1 from rfl]
  have hexp : Complex.exp (Complex.I * ((2 * Real.pi / 1 * (k : ℝ) : ℝ) : ℂ)) = 1 := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    refine Complex.ext ?_ ?_
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, Complex.one_re, div_one]
      simpa [mul_assoc, mul_comm (k : ℝ)] using Real.cos_nat_mul_two_pi k
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, Complex.one_im, div_one]
      simpa [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_comm (k : ℝ)] using
        Real.sin_nat_mul_pi (2 * k)
  rw [hexp, mul_one]
  congr 2
  ring

private lemma eq15_sum_two {M : Type*} [AddCommMonoid M] {L : ℕ} (hL : L = 2) (f : Fin L → M) :
    (∑ l : Fin L, f l) = f ⟨0, hL ▸ zero_lt_two⟩ + f ⟨1, hL ▸ one_lt_two⟩ := by
  subst hL; exact Fin.sum_univ_two f

private lemma eq15_channelGain_eq {x₀ : Fin 1 → ℝ} {r₀ cosθ₀ : ℝ}
    (hlos_resp : losPathResp eq15Geom eq15Params x₀ 0 0 = (r₀ : ℂ))
    (hlos_cos : Real.cos (losAoD eq15Geom x₀ 0 0) = cosθ₀)
    (ω : ricianSampleSpace eq15Params.numPaths) (x : ℝ) :
    let l₁ : Fin (eq15Params.numPaths 0 0) := ⟨1, by simp [eq15Params]⟩
    let U := ω (0, ⟨0, ⟨0, l₁⟩⟩)
    let V := ω (1, ⟨0, ⟨0, l₁⟩⟩)
    let Δ := 2 * Real.pi * (Real.cos ((ricianChannelRV eq15Geom eq15Params x₀ ω).aod 0 0 l₁) -
      cosθ₀) * (x - x₀ 0)
    channelGain eq15Params (ricianChannelRV eq15Geom eq15Params x₀ ω) x₀ 0 0 x =
      r₀ ^ 2 + U ^ 2 + V ^ 2 + 2 * r₀ * (U * Real.cos Δ + V * Real.sin Δ) := by
  intro l₁ U V Δ
  let X := ricianChannelRV eq15Geom eq15Params x₀ ω
  let l₀ : Fin (eq15Params.numPaths 0 0) := ⟨0, by simp [eq15Params]⟩
  let p₀ := phaseVec eq15Params X x₀ 0 0 x l₀
  let p₁ := phaseVec eq15Params X x₀ 0 0 x l₁
  rw [channelGain_eq_normSq_waveguide_sum, norm_mul, mul_pow, norm_waveguideResp,
    show eq15Params.powerScale 0 = 1 from rfl, abs_one, one_pow, one_mul]
  rw [eq15_sum_two (show eq15Params.numPaths 0 0 = 2 from rfl)]
  rw [show (⟨0, (show eq15Params.numPaths 0 0 = 2 from rfl) ▸ zero_lt_two⟩ :
      Fin (eq15Params.numPaths 0 0)) = l₀ from rfl,
    show (⟨1, (show eq15Params.numPaths 0 0 = 2 from rfl) ▸ one_lt_two⟩ :
      Fin (eq15Params.numPaths 0 0)) = l₁ from rfl]
  have hp₀_norm : ‖star p₀‖ = 1 := by rw [norm_star]; exact norm_phaseVec_apply _ _ _ _ _ _ _
  have hmul_star : ‖star (X.pathResp 0 0 l₀) * p₀ + star (X.pathResp 0 0 l₁) * p₁‖ =
      ‖(star (X.pathResp 0 0 l₀) * p₀ + star (X.pathResp 0 0 l₁) * p₁) * star p₀‖ := by
    rw [norm_mul, hp₀_norm, mul_one]
  rw [hmul_star]
  have hp₀_mul : p₀ * star p₀ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_phaseVec_apply, one_pow, Complex.ofReal_one]
  have hlos0 : X.pathResp 0 0 l₀ = (r₀ : ℂ) := by
    rw [show X.pathResp 0 0 l₀ = losPathResp eq15Geom eq15Params x₀ 0 0 from
      ricianChannelRV_pathResp_zero _ _ _ _ _ _ _, hlos_resp]
  have hnlos1 : X.pathResp 0 0 l₁ = (U : ℂ) + Complex.I * (V : ℂ) := by
    rw [ricianChannelRV_pathResp_nlos _ _ _ _ _ _ (by decide)]
    exact Complex.ext (by simp [U]) (by simp [V])
  have hp₁_mul : p₁ * star p₀ = Complex.exp (Complex.I * (Δ : ℂ)) := by
    have haod0 : X.aod 0 0 l₀ = losAoD eq15Geom x₀ 0 0 :=
      ricianChannelRV_aod_zero _ _ _ _ _ _ _
    simp only [p₁, p₀, phaseVec_apply, Complex.star_def, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    congr 1
    rw [haod0, hlos_cos, show eq15Params.wavelength = 1 from rfl]
    dsimp only [Δ]
    push_cast
    ring
  have hsimp : (star (X.pathResp 0 0 l₀) * p₀ + star (X.pathResp 0 0 l₁) * p₁) * star p₀ =
      (r₀ : ℂ) + ((U : ℂ) - Complex.I * (V : ℂ)) * Complex.exp (Complex.I * (Δ : ℂ)) := by
    rw [add_mul, mul_assoc, hp₀_mul, mul_one, mul_assoc, hp₁_mul, hlos0, hnlos1]
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hsimp, mul_comm Complex.I (Δ : ℂ), Complex.exp_ofReal_mul_I, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  set Z : ℂ := (r₀ : ℂ) + ((U : ℂ) - Complex.I * (V : ℂ)) * (↑(Real.cos Δ) + ↑(Real.sin Δ) * I)
  have hZre : Z.re = r₀ + U * Real.cos Δ + V * Real.sin Δ := by
    simp only [Z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.sub_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.mul_im, Complex.sub_im,
      Complex.add_im, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, mul_one, one_mul]
    ring
  have hZim : Z.im = U * Real.sin Δ - V * Real.cos Δ := by
    simp only [Z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.sub_re,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.add_re,
      Complex.sub_im, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, mul_one, one_mul]
    ring
  rw [hZre, hZim]
  have hcs := Real.cos_sq_add_sin_sq Δ
  nlinarith only [show (r₀ + U * Real.cos Δ + V * Real.sin Δ) ^ 2 +
      (U * Real.sin Δ - V * Real.cos Δ) ^ 2 =
      r₀ ^ 2 + U ^ 2 * (Real.cos Δ ^ 2 + Real.sin Δ ^ 2) +
        V ^ 2 * (Real.cos Δ ^ 2 + Real.sin Δ ^ 2) +
        2 * r₀ * (U * Real.cos Δ + V * Real.sin Δ) by ring, hcs]

/-! ### 3. Shared Statistical Identities on `ricianMeasure` -/

private lemma eq15_coord_laws (x₀ : Fin 1 → ℝ) :
    let μ := ricianMeasure eq15Geom eq15Params x₀
    let l₁ : Fin (eq15Params.numPaths 0 0) := ⟨1, by simp [eq15Params]⟩
    let U : ricianSampleSpace eq15Params.numPaths → ℝ := fun ω ↦ ω (0, ⟨0, ⟨0, l₁⟩⟩)
    let V : ricianSampleSpace eq15Params.numPaths → ℝ := fun ω ↦ ω (1, ⟨0, ⟨0, l₁⟩⟩)
    let Θ : ricianSampleSpace eq15Params.numPaths → ℝ :=
      fun ω ↦ (ricianChannelRV eq15Geom eq15Params x₀ ω).aod 0 0 l₁
    let v := nlosHalfVar eq15Geom eq15Params x₀ 0 0
    HasLaw U (gaussianReal 0 v) μ ∧
      HasLaw V (gaussianReal 0 v) μ ∧
      HasLaw Θ (TauCeti.Probability.uniformMeasure 0 Real.pi) μ ∧
      (∀ (f : ℝ → ℝ), Measurable f → IndepFun U (fun ω ↦ f (Θ ω)) μ) ∧
      (∀ (f : ℝ → ℝ), Measurable f → IndepFun V (fun ω ↦ f (Θ ω)) μ) := by
  intro μ l₁ U V Θ v
  have hLaw := ricianChannelRV_hasLaw eq15Geom eq15Params x₀
  have hUeq : U = fun ω ↦ ((ricianChannelRV eq15Geom eq15Params x₀ ω).pathResp 0 0 l₁).re :=
    funext fun ω ↦ by rw [ricianChannelRV_pathResp_nlos _ _ _ _ _ _ (by decide)]
  have hVeq : V = fun ω ↦ ((ricianChannelRV eq15Geom eq15Params x₀ ω).pathResp 0 0 l₁).im :=
    funext fun ω ↦ by rw [ricianChannelRV_pathResp_nlos _ _ _ _ _ _ (by decide)]
  have hIndepAll : iIndepFun (fun (idx : ricianIndex eq15Params.numPaths)
      (ω : ricianSampleSpace eq15Params.numPaths) ↦ ω idx) μ := by
    rw [show μ = Measure.pi (ricianCoordMeasure eq15Geom eq15Params x₀) from
      ricianMeasure_def _ _ _]
    exact iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)
  refine ⟨hUeq ▸ hLaw.nlosReLaw 0 0 l₁ (by decide), hVeq ▸ hLaw.nlosImLaw 0 0 l₁ (by decide),
    hLaw.nlosAoDLaw 0 0 l₁ (by decide), fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · have hclamp : Measurable (fun t : ℝ ↦ f (min (max t 0) Real.pi)) :=
      hf.comp ((measurable_id.max measurable_const).min measurable_const)
    have h := (hIndepAll.indepFun (show (0, ⟨0, ⟨0, l₁⟩⟩) ≠
        (2, ⟨0, ⟨0, l₁⟩⟩) from fun e ↦ by cases e)).comp measurable_id hclamp
    exact h.congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun ω ↦ by
      dsimp only [Θ]; rw [ricianChannelRV_aod_nlos _ _ _ _ _ _ (by decide)]; rfl)
  · have hclamp : Measurable (fun t : ℝ ↦ f (min (max t 0) Real.pi)) :=
      hf.comp ((measurable_id.max measurable_const).min measurable_const)
    have h := (hIndepAll.indepFun (show (1, ⟨0, ⟨0, l₁⟩⟩) ≠
        (2, ⟨0, ⟨0, l₁⟩⟩) from fun e ↦ by cases e)).comp measurable_id hclamp
    exact h.congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun ω ↦ by
      dsimp only [Θ]; rw [ricianChannelRV_aod_nlos _ _ _ _ _ _ (by decide)]; rfl)

private lemma eq15_halfVar_eq {k : ℕ} {x₀ : Fin 1 → ℝ}
    (hd : distToUser eq15Geom x₀ 0 0 = (k : ℝ)) :
    (nlosHalfVar eq15Geom eq15Params x₀ 0 0 : ℝ) = (k : ℝ) ^ (-(1 / 100000 : ℝ)) / 4 := by
  rw [nlosHalfVar_def, hd, show eq15Params.refGain = 1 from rfl,
    show eq15Params.pathLossExp = 1 / 100000 from rfl,
    show eq15Params.ricianFactor 0 0 = 1 from rfl,
    show eq15Params.numPaths 0 0 = 2 from rfl, Real.coe_toNNReal]
  · ring
  · positivity

private lemma eq15_base_integral_eq {k : ℕ} {x₀ : Fin 1 → ℝ}
    (hd : distToUser eq15Geom x₀ 0 0 = (k : ℝ)) :
    let μ := ricianMeasure eq15Geom eq15Params x₀
    let l₁ : Fin (eq15Params.numPaths 0 0) := ⟨1, by simp [eq15Params]⟩
    let U : ricianSampleSpace eq15Params.numPaths → ℝ := fun ω ↦ ω (0, ⟨0, ⟨0, l₁⟩⟩)
    let V : ricianSampleSpace eq15Params.numPaths → ℝ := fun ω ↦ ω (1, ⟨0, ⟨0, l₁⟩⟩)
    let a : ℝ := (k : ℝ) ^ (-(1 / 100000 : ℝ))
    let r : ℝ := Real.sqrt (a / 2)
    ∫ ω, (r ^ 2 + U ω ^ 2 + V ω ^ 2) ∂μ = a := by
  intro μ l₁ U V a r
  obtain ⟨hLawU, hLawV, _, _, _⟩ := eq15_coord_laws x₀
  set v := nlosHalfVar eq15Geom eq15Params x₀ 0 0
  have hv_eq : (v : ℝ) = a / 4 := eq15_halfVar_eq hd
  have hr_sq : r ^ 2 = a / 2 := Real.sq_sqrt (by positivity)
  have hU2_int : Integrable (fun ω ↦ U ω ^ 2) μ :=
    hLawU.integrable_comp (memLp_id_gaussianReal 2).integrable_sq
  have hV2_int : Integrable (fun ω ↦ V ω ^ 2) μ :=
    hLawV.integrable_comp (memLp_id_gaussianReal 2).integrable_sq
  have hU2_exp : ∫ ω, U ω ^ 2 ∂μ = (v : ℝ) := by
    change μ[(fun x : ℝ ↦ x ^ 2) ∘ U] = _
    rw [hLawU.integral_comp (continuous_pow 2).aestronglyMeasurable,
      TauCeti.Probability.integral_sq_gaussianReal]
    ring
  have hV2_exp : ∫ ω, V ω ^ 2 ∂μ = (v : ℝ) := by
    change μ[(fun x : ℝ ↦ x ^ 2) ∘ V] = _
    rw [hLawV.integral_comp (continuous_pow 2).aestronglyMeasurable,
      TauCeti.Probability.integral_sq_gaussianReal]
    ring
  have hadd1 : ∫ ω, (r ^ 2 + U ω ^ 2 + V ω ^ 2) ∂μ =
      (∫ ω, (r ^ 2 + U ω ^ 2) ∂μ) + ∫ ω, V ω ^ 2 ∂μ :=
    MeasureTheory.integral_add ((integrable_const _).add hU2_int :
      Integrable (fun ω ↦ r ^ 2 + U ω ^ 2) μ) hV2_int
  have hadd2 : ∫ ω, (r ^ 2 + U ω ^ 2) ∂μ =
      (∫ _ : ricianSampleSpace eq15Params.numPaths, r ^ 2 ∂μ) + ∫ ω, U ω ^ 2 ∂μ :=
    MeasureTheory.integral_add (integrable_const (r ^ 2)) hU2_int
  rw [hadd1, hadd2, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
    hU2_exp, hV2_exp, hr_sq, hv_eq]
  ring

/-! ### 4. Upper Bound at `singleUserLargeOpt` (`xOpt = ![50]`) -/

private lemma eq15_xOpt_gain_ub :
    ergodicSingleUserMaxGain (ricianMeasure eq15Geom eq15Params eq15XOpt) eq15Params eq15Geom
      eq15XOpt (ricianChannelRV eq15Geom eq15Params eq15XOpt) ≤ 10116 / 10000 := by
  let μ := ricianMeasure eq15Geom eq15Params eq15XOpt
  let X := ricianChannelRV eq15Geom eq15Params eq15XOpt
  let M := fun ω ↦ instantSingleUserMaxGain eq15Params eq15Geom eq15XOpt (X ω)
  let l₁ : Fin (eq15Params.numPaths 0 0) := ⟨1, by simp [eq15Params]⟩
  let U : ricianSampleSpace eq15Params.numPaths → ℝ := fun ω ↦ ω (0, ⟨0, ⟨0, l₁⟩⟩)
  let V : ricianSampleSpace eq15Params.numPaths → ℝ := fun ω ↦ ω (1, ⟨0, ⟨0, l₁⟩⟩)
  let Θ : ricianSampleSpace eq15Params.numPaths → ℝ := fun ω ↦ (X ω).aod 0 0 l₁
  let a₀ : ℝ := (7 : ℝ) ^ (-(1 / 100000 : ℝ))
  let r₀ : ℝ := Real.sqrt (a₀ / 2)
  have ha₀_nn : 0 ≤ a₀ := by positivity
  have hr₀_sq : r₀ ^ 2 = a₀ / 2 := Real.sq_sqrt (by positivity)
  have hlos_resp : losPathResp eq15Geom eq15Params eq15XOpt 0 0 = (r₀ : ℂ) :=
    eq15_losPathResp_of_dist_nat eq15_dist_xOpt
  have hpt : ∀ ω, M ω ≤ (r₀ ^ 2 + U ω ^ 2 + V ω ^ 2) + 2 * r₀ * U ω +
      r₀ * (Real.pi / 100) ^ 2 * |U ω| +
      2 * r₀ * (Real.pi / 100) * (|V ω| * |Real.cos (Θ ω)|) := fun ω ↦ by
    dsimp only [M]
    rw [instantSingleUserMaxGain_def]
    have : Nonempty (feasibleSmallX eq15Geom eq15XOpt) :=
      (feasibleSmallX_nonempty eq15Geom_isValid eq15XOpt).to_subtype
    refine ciSup_le fun x ↦ ?_
    rw [Fin.sum_univ_one, channelMatrix_apply, ← channelGain_apply_eq]
    rw [eq15_channelGain_eq hlos_resp eq15_losAoD_cos_xOpt ω (x.1 0), sub_zero]
    set Δ : ℝ := 2 * Real.pi * Real.cos (Θ ω) * (x.1 0 - eq15XOpt 0)
    have hxm := (mem_smallRegion_iff eq15Geom eq15XOpt 0 (x.1 0)).mp
      ((mem_feasibleSmallX_iff eq15Geom eq15XOpt x.1).mp x.2 0)
    rw [show eq15Geom.smallLength 0 = 1 / 100 from rfl] at hxm
    have hx_abs : |x.1 0 - eq15XOpt 0| ≤ 1 / 200 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hcos_abs : |Real.cos (Θ ω)| ≤ 1 := Real.abs_cos_le_one _
    have hΔ_abs : |Δ| ≤ (Real.pi / 100) * |Real.cos (Θ ω)| := by
      dsimp only [Δ]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      calc
        2 * Real.pi * |Real.cos (Θ ω)| * |x.1 0 - eq15XOpt 0|
          ≤ 2 * Real.pi * |Real.cos (Θ ω)| * (1 / 200) :=
            mul_le_mul_of_nonneg_left hx_abs (by positivity)
        _ = (Real.pi / 100) * |Real.cos (Θ ω)| := by ring
    have hΔ_le : |Δ| ≤ Real.pi / 100 :=
      hΔ_abs.trans (mul_le_of_le_one_right (by positivity) hcos_abs)
    have hΔ_sq : Δ ^ 2 ≤ (Real.pi / 100) ^ 2 := by
      rw [← sq_abs Δ]; exact sq_le_sq' (by linarith only [abs_nonneg Δ, hΔ_le]) hΔ_le
    have hcos_sub : |Real.cos Δ - 1| ≤ (Real.pi / 100) ^ 2 / 2 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one Δ))]
      linarith only [Real.one_sub_sq_div_two_le_cos (x := Δ), hΔ_sq]
    have hU_term : U ω * Real.cos Δ ≤ U ω + |U ω| * ((Real.pi / 100) ^ 2 / 2) := by
      have h1 : U ω * (Real.cos Δ - 1) ≤ |U ω| * |Real.cos Δ - 1| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 := mul_le_mul_of_nonneg_left hcos_sub (abs_nonneg (U ω))
      linarith only [h1, h2]
    have hV_term : V ω * Real.sin Δ ≤ |V ω| * ((Real.pi / 100) * |Real.cos (Θ ω)|) := by
      have h1 : V ω * Real.sin Δ ≤ |V ω| * |Real.sin Δ| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |Real.sin Δ| ≤ (Real.pi / 100) * |Real.cos (Θ ω)| :=
        (Real.abs_sin_le_abs (x := Δ)).trans hΔ_abs
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    have h0r : 0 ≤ 2 * r₀ := by positivity
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hU_term hV_term) h0r
    linarith only [hmul]
  obtain ⟨hLawU, hLawV, hLawΘ, _, hIndepVΘ⟩ := eq15_coord_laws eq15XOpt
  set v := nlosHalfVar eq15Geom eq15Params eq15XOpt 0 0
  have hv_eq : (v : ℝ) = a₀ / 4 := eq15_halfVar_eq eq15_dist_xOpt
  have hU_int : Integrable U μ := hLawU.integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hU2_int : Integrable (fun ω ↦ U ω ^ 2) μ :=
    hLawU.integrable_comp (memLp_id_gaussianReal 2).integrable_sq
  have hV2_int : Integrable (fun ω ↦ V ω ^ 2) μ :=
    hLawV.integrable_comp (memLp_id_gaussianReal 2).integrable_sq
  have hUabs_int : Integrable (fun ω ↦ |U ω|) μ :=
    hLawU.integrable_comp (TauCeti.Probability.integrable_abs_gaussianReal 0 v)
  have hVabs_int : Integrable (fun ω ↦ |V ω|) μ :=
    hLawV.integrable_comp (TauCeti.Probability.integrable_abs_gaussianReal 0 v)
  have hcos_int : Integrable (fun ω ↦ |Real.cos (Θ ω)|) μ :=
    hLawΘ.integrable_comp (f := fun θ ↦ |Real.cos θ|) (TauCeti.Probability.integrable_uniformMeasure
      (Real.continuous_cos.abs.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
  have hIndep_abs : IndepFun (fun ω ↦ |V ω|) (fun ω ↦ |Real.cos (Θ ω)|) μ :=
    (hIndepVΘ (fun t ↦ |Real.cos t|) Real.continuous_cos.abs.measurable).comp
      continuous_abs.measurable measurable_id
  have hVcos_int : Integrable (fun ω ↦ |V ω| * |Real.cos (Θ ω)|) μ :=
    hIndep_abs.integrable_mul hVabs_int hcos_int
  have hM_int : Integrable M μ := integrable_instantSingleUserMaxGain eq15Params eq15Geom
    eq15Geom_isValid eq15XOpt
  have hbase_int : Integrable (fun ω ↦ r₀ ^ 2 + U ω ^ 2 + V ω ^ 2) μ :=
    ((integrable_const _).add hU2_int).add hV2_int
  have hterm1 : Integrable (fun ω ↦ 2 * r₀ * U ω) μ := hU_int.const_mul _
  have hterm2 : Integrable (fun ω ↦ r₀ * (Real.pi / 100) ^ 2 * |U ω|) μ := hUabs_int.const_mul _
  have hterm3 : Integrable (fun ω ↦ 2 * r₀ * (Real.pi / 100) * (|V ω| * |Real.cos (Θ ω)|)) μ :=
    hVcos_int.const_mul _
  have ht1_int : Integrable (fun ω ↦ (r₀ ^ 2 + U ω ^ 2 + V ω ^ 2) + 2 * r₀ * U ω) μ :=
    hbase_int.add hterm1
  have ht2_int : Integrable (fun ω ↦ (r₀ ^ 2 + U ω ^ 2 + V ω ^ 2) + 2 * r₀ * U ω +
      r₀ * (Real.pi / 100) ^ 2 * |U ω|) μ := ht1_int.add hterm2
  have hdom_int : Integrable (fun ω ↦ (r₀ ^ 2 + U ω ^ 2 + V ω ^ 2) + 2 * r₀ * U ω +
      r₀ * (Real.pi / 100) ^ 2 * |U ω| +
      2 * r₀ * (Real.pi / 100) * (|V ω| * |Real.cos (Θ ω)|)) μ :=
    ht2_int.add hterm3
  have hint := integral_mono hM_int hdom_int hpt
  have hbase_exp : ∫ ω, (r₀ ^ 2 + U ω ^ 2 + V ω ^ 2) ∂μ = a₀ :=
    eq15_base_integral_eq eq15_dist_xOpt
  have hU_exp : ∫ ω, U ω ∂μ = 0 := by
    rw [hLawU.integral_eq, integral_id_gaussianReal]
  have hUabs_exp : ∫ ω, |U ω| ∂μ = Real.sqrt (a₀ / (2 * Real.pi)) := by
    change μ[(fun x : ℝ ↦ |x|) ∘ U] = _
    rw [hLawU.integral_comp continuous_abs.aestronglyMeasurable,
      TauCeti.Probability.integral_abs_gaussianReal, hv_eq]
    congr 1; ring
  have hVabs_exp : ∫ ω, |V ω| ∂μ = Real.sqrt (a₀ / (2 * Real.pi)) := by
    change μ[(fun x : ℝ ↦ |x|) ∘ V] = _
    rw [hLawV.integral_comp continuous_abs.aestronglyMeasurable,
      TauCeti.Probability.integral_abs_gaussianReal, hv_eq]
    congr 1; ring
  have hcos_exp : ∫ ω, |Real.cos (Θ ω)| ∂μ = 2 / Real.pi := by
    change μ[(fun θ : ℝ ↦ |Real.cos θ|) ∘ Θ] = _
    rw [hLawΘ.integral_comp Real.continuous_cos.abs.aestronglyMeasurable]
    exact uniform_abs_cos_integral
  have hVcos_exp : ∫ ω, |V ω| * |Real.cos (Θ ω)| ∂μ =
      Real.sqrt (a₀ / (2 * Real.pi)) * (2 / Real.pi) := by
    rw [← hVabs_exp, ← hcos_exp]
    change ∫ ω, ((fun ω ↦ |V ω|) * (fun ω ↦ |Real.cos (Θ ω)|)) ω ∂μ = _
    exact hIndep_abs.integral_mul_eq_mul_integral hVabs_int.aestronglyMeasurable
      hcos_int.aestronglyMeasurable
  rw [MeasureTheory.integral_add ht2_int hterm3, MeasureTheory.integral_add ht1_int hterm2,
    MeasureTheory.integral_add hbase_int hterm1, integral_const_mul, integral_const_mul,
    integral_const_mul, hbase_exp, hU_exp, hUabs_exp, hVcos_exp, mul_zero, add_zero] at hint
  have hr₀_prod : r₀ * Real.sqrt (a₀ / (2 * Real.pi)) = a₀ / (2 * Real.sqrt Real.pi) := by
    dsimp only [r₀]
    rw [← Real.sqrt_mul (by positivity), show (a₀ / 2) * (a₀ / (2 * Real.pi)) =
        (a₀ / 2) ^ 2 * (1 / Real.pi) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_div zero_le_one,
      Real.sqrt_one]
    ring
  have ha₀_le : a₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hsqrt_pi_gt : (177 / 100 : ℝ) < Real.sqrt Real.pi :=
    Real.lt_sqrt_of_sq_lt (by linarith only [Real.pi_gt_d4])
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi_le : Real.pi < 315 / 100 := by linarith only [Real.pi_lt_d4]
  have hterm1 : a₀ * ((Real.pi / 100) ^ 2 / (2 * Real.sqrt Real.pi)) ≤ 3 / 10000 := by
    have h1 : (Real.pi / 100) ^ 2 ≤ (315 / 10000 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith only [Real.pi_pos, hpi_le]) (by linarith only [hpi_le])
    have h2 : (2 * Real.sqrt Real.pi)⁻¹ ≤ (2 * (177 / 100 : ℝ))⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith only [hsqrt_pi_gt])
    have h3 : (Real.pi / 100) ^ 2 / (2 * Real.sqrt Real.pi) ≤ 3 / 10000 := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (by norm_num)
    exact (mul_le_of_le_one_left (by positivity) ha₀_le).trans h3
  have hterm2 : a₀ * (2 / (100 * Real.sqrt Real.pi)) ≤ 113 / 10000 := by
    have h1 : (100 * Real.sqrt Real.pi)⁻¹ ≤ (100 * (177 / 100 : ℝ))⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith only [hsqrt_pi_gt])
    have h2 : 2 / (100 * Real.sqrt Real.pi) ≤ 113 / 10000 := by
      rw [div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (by norm_num)
    exact (mul_le_of_le_one_left (by positivity) ha₀_le).trans h2
  have hexpr : a₀ + r₀ * (Real.pi / 100) ^ 2 * Real.sqrt (a₀ / (2 * Real.pi)) +
      2 * r₀ * (Real.pi / 100) * (Real.sqrt (a₀ / (2 * Real.pi)) * (2 / Real.pi)) =
      a₀ + a₀ * ((Real.pi / 100) ^ 2 / (2 * Real.sqrt Real.pi)) +
        a₀ * (2 / (100 * Real.sqrt Real.pi)) := by
    calc a₀ + r₀ * (Real.pi / 100) ^ 2 * Real.sqrt (a₀ / (2 * Real.pi)) +
          2 * r₀ * (Real.pi / 100) * (Real.sqrt (a₀ / (2 * Real.pi)) * (2 / Real.pi))
        = a₀ + (r₀ * Real.sqrt (a₀ / (2 * Real.pi))) * (Real.pi / 100) ^ 2 +
            (r₀ * Real.sqrt (a₀ / (2 * Real.pi))) * (4 / 100) := by
          field_simp [Real.pi_ne_zero]; ring
      _ = a₀ + a₀ * ((Real.pi / 100) ^ 2 / (2 * Real.sqrt Real.pi)) +
            a₀ * (2 / (100 * Real.sqrt Real.pi)) := by
          rw [hr₀_prod]; ring
  rw [ergodicSingleUserMaxGain_def]
  linarith only [hint, hexpr, ha₀_le, hterm1, hterm2]

/-! ### 5. Lower Bounds at `xAlt = ![26]` (`ergodicSingleUserMaxGain` and `ergodicMaxMinRate`) -/

private lemma eq15_a_alt_ge : (9999 / 10000 : ℝ) ≤ (25 : ℝ) ^ (-(1 / 100000 : ℝ)) := by
  have hlog25 : Real.log 25 < 7 / 2 := by
    have h1 := Real.log_lt_log (by norm_num) (by norm_num : (25 : ℝ) < (2 : ℝ) ^ (5 : ℕ))
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith only [h1, log_two_lt_seven_tenths]
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hexp : 1 + (-(1 / 100000 : ℝ) * Real.log 25) ≤ Real.exp (Real.log 25 * -(1 / 100000)) := by
    simpa [add_comm, mul_comm] using Real.add_one_le_exp (-(1 / 100000 : ℝ) * Real.log 25)
  linarith only [hexp, hlog25]

private lemma eq15_xAlt_gain_lb :
    (10165 / 10000 : ℝ) ≤
      ergodicSingleUserMaxGain (ricianMeasure eq15Geom eq15Params eq15XAlt) eq15Params eq15Geom
        eq15XAlt (ricianChannelRV eq15Geom eq15Params eq15XAlt) := by
  let μ := ricianMeasure eq15Geom eq15Params eq15XAlt
  let X := ricianChannelRV eq15Geom eq15Params eq15XAlt
  let M := fun ω ↦ instantSingleUserMaxGain eq15Params eq15Geom eq15XAlt (X ω)
  let l₁ : Fin (eq15Params.numPaths 0 0) := ⟨1, by simp [eq15Params]⟩
  let U : ricianSampleSpace eq15Params.numPaths → ℝ := fun ω ↦ ω (0, ⟨0, ⟨0, l₁⟩⟩)
  let V : ricianSampleSpace eq15Params.numPaths → ℝ := fun ω ↦ ω (1, ⟨0, ⟨0, l₁⟩⟩)
  let Θ : ricianSampleSpace eq15Params.numPaths → ℝ := fun ω ↦ (X ω).aod 0 0 l₁
  let a₁ : ℝ := (25 : ℝ) ^ (-(1 / 100000 : ℝ))
  let r₁ : ℝ := Real.sqrt (a₁ / 2)
  have ha₁_nn : 0 ≤ a₁ := by positivity
  have hr₁_sq : r₁ ^ 2 = a₁ / 2 := Real.sq_sqrt (by positivity)
  have hlos_resp : losPathResp eq15Geom eq15Params eq15XAlt 0 0 = (r₁ : ℂ) :=
    eq15_losPathResp_of_dist_nat eq15_dist_xAlt
  let sgn : ricianSampleSpace eq15Params.numPaths → ℝ :=
    fun ω ↦ if 0 ≤ V ω * (Real.cos (Θ ω) - 24 / 25) then 1 else -1
  let xStar : ricianSampleSpace eq15Params.numPaths → Fin 1 → ℝ :=
    fun ω _ ↦ 26 + sgn ω * (1 / 200)
  have hxStar_mem : ∀ ω, xStar ω ∈ feasibleSmallX eq15Geom eq15XAlt := fun ω ↦
    (mem_feasibleSmallX_iff eq15Geom eq15XAlt (xStar ω)).mpr fun n ↦ by
      rw [Fin.eq_zero n, mem_smallRegion_iff, show eq15XAlt 0 = 26 from rfl,
        show eq15Geom.smallLength 0 = 1 / 100 from rfl]
      dsimp only [xStar, sgn]; split_ifs <;> norm_num
  have hpt : ∀ ω, (r₁ ^ 2 + U ω ^ 2 + V ω ^ 2) +
      2 * r₁ * (U ω * Real.cos ((Real.pi / 100) * (Real.cos (Θ ω) - 24 / 25))) +
      2 * r₁ * (599 / 600 * (Real.pi / 100)) * (|V ω| * (24 / 25 - Real.cos (Θ ω))) ≤ M ω :=
    fun ω ↦ by
      have h1 := le_instantSingleUserMaxGain eq15Params eq15Geom eq15XAlt (X ω) (hxStar_mem ω)
      rw [Fin.sum_univ_one, channelMatrix_apply, ← channelGain_apply_eq,
        eq15_channelGain_eq hlos_resp eq15_losAoD_cos_xAlt ω (xStar ω 0)] at h1
      have hdx : xStar ω 0 - eq15XAlt 0 = sgn ω * (1 / 200) := by
        dsimp only [xStar]; rw [show eq15XAlt 0 = 26 from rfl]; ring
      rw [hdx] at h1
      set c := Real.cos (Θ ω) - 24 / 25
      set u := (Real.pi / 100) * c
      have hΔ_eq : 2 * Real.pi * c * (sgn ω * (1 / 200)) = sgn ω * u := by
        dsimp only [u]; ring
      have hcos_eq : Real.cos (sgn ω * u) = Real.cos u := by
        dsimp only [sgn]; split_ifs
        · rw [one_mul]
        · rw [neg_one_mul, Real.cos_neg]
      have hpi_lt : Real.pi < 315 / 100 := by linarith only [Real.pi_lt_d4]
      have hc_abs : |c| ≤ 49 / 25 := by
        have hcos := abs_le.mp (Real.abs_cos_le_one (Θ ω))
        have hc_eq : c = Real.cos (Θ ω) - 24 / 25 := rfl
        exact abs_le.mpr ⟨by linarith only [hcos.1, hc_eq], by linarith only [hcos.2, hc_eq]⟩
      have hu_abs : |u| ≤ 1 / 10 := by
        dsimp only [u]
        rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 100)]
        have h := mul_le_mul (by linarith only [hpi_lt] : Real.pi / 100 ≤ 315 / 10000) hc_abs
          (abs_nonneg _) (by norm_num)
        linarith only [h]
      have hsin_eq : V ω * Real.sin (sgn ω * u) = |V ω| * |Real.sin u| :=
        sin_mul_sgn_abs (by positivity : 0 < Real.pi / 100) (hu_abs.trans (by norm_num))
      have hsin_lb : (599 / 600 : ℝ) * (Real.pi / 100) * |c| ≤ |Real.sin u| := by
        have h2 := abs_sin_ge_of_abs_le hu_abs
        dsimp only [u] at h2
        rwa [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 100), ← mul_assoc] at h2
      have hsin_lb2 : (599 / 600 : ℝ) * (Real.pi / 100) * (24 / 25 - Real.cos (Θ ω)) ≤
          |Real.sin u| :=
        (mul_le_mul_of_nonneg_left (by rw [← neg_sub]; exact neg_le_abs c) (by positivity)).trans
          hsin_lb
      have hV_lb : (599 / 600 : ℝ) * (Real.pi / 100) * (|V ω| * (24 / 25 - Real.cos (Θ ω))) ≤
          V ω * Real.sin (sgn ω * u) := by
        rw [hsin_eq]
        have hmul := mul_le_mul_of_nonneg_left hsin_lb2 (abs_nonneg (V ω))
        linarith only [hmul]
      rw [hΔ_eq, hcos_eq] at h1
      have hr : 0 ≤ 2 * r₁ := by positivity
      have hmul := mul_le_mul_of_nonneg_left hV_lb hr
      linarith only [h1, hmul]
  obtain ⟨hLawU, hLawV, hLawΘ, hIndepUΘ, hIndepVΘ⟩ := eq15_coord_laws eq15XAlt
  set v := nlosHalfVar eq15Geom eq15Params eq15XAlt 0 0
  have hv_eq : (v : ℝ) = a₁ / 4 := eq15_halfVar_eq eq15_dist_xAlt
  have hU_int : Integrable U μ := hLawU.integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hU2_int : Integrable (fun ω ↦ U ω ^ 2) μ :=
    hLawU.integrable_comp (memLp_id_gaussianReal 2).integrable_sq
  have hV2_int : Integrable (fun ω ↦ V ω ^ 2) μ :=
    hLawV.integrable_comp (memLp_id_gaussianReal 2).integrable_sq
  have hVabs_int : Integrable (fun ω ↦ |V ω|) μ :=
    hLawV.integrable_comp (TauCeti.Probability.integrable_abs_gaussianReal 0 v)
  let gcos : ℝ → ℝ := fun θ ↦ Real.cos ((Real.pi / 100) * (Real.cos θ - 24 / 25))
  have hgcos_cont : Continuous gcos :=
    Real.continuous_cos.comp (continuous_const.mul (Real.continuous_cos.sub continuous_const))
  have hgcos_int : Integrable (fun ω ↦ gcos (Θ ω)) μ :=
    hLawΘ.integrable_comp (f := gcos) (TauCeti.Probability.integrable_uniformMeasure
      (hgcos_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
  have hUcos_indep : IndepFun U (fun ω ↦ gcos (Θ ω)) μ := hIndepUΘ gcos hgcos_cont.measurable
  have hUcos_int : Integrable (fun ω ↦ U ω * gcos (Θ ω)) μ :=
    hUcos_indep.integrable_mul hU_int hgcos_int
  let hcsub : ℝ → ℝ := fun θ ↦ 24 / 25 - Real.cos θ
  have hcsub_cont : Continuous hcsub := continuous_const.sub Real.continuous_cos
  have hcsub_int : Integrable (fun ω ↦ hcsub (Θ ω)) μ :=
    hLawΘ.integrable_comp (f := hcsub) (TauCeti.Probability.integrable_uniformMeasure
      (hcsub_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
  have hVcsub_indep : IndepFun (fun ω ↦ |V ω|) (fun ω ↦ hcsub (Θ ω)) μ :=
    (hIndepVΘ hcsub hcsub_cont.measurable).comp continuous_abs.measurable measurable_id
  have hVcsub_int : Integrable (fun ω ↦ |V ω| * hcsub (Θ ω)) μ :=
    hVcsub_indep.integrable_mul hVabs_int hcsub_int
  have hbase_int : Integrable (fun ω ↦ r₁ ^ 2 + U ω ^ 2 + V ω ^ 2) μ :=
    ((integrable_const _).add hU2_int).add hV2_int
  have hterm1 : Integrable (fun ω ↦ 2 * r₁ * (U ω * gcos (Θ ω))) μ := hUcos_int.const_mul _
  have hterm2 : Integrable
      (fun ω ↦ 2 * r₁ * (599 / 600 * (Real.pi / 100)) * (|V ω| * hcsub (Θ ω))) μ :=
    hVcsub_int.const_mul _
  have ht1_int : Integrable (fun ω ↦ (r₁ ^ 2 + U ω ^ 2 + V ω ^ 2) + 2 * r₁ * (U ω * gcos (Θ ω)))
      μ := hbase_int.add hterm1
  have hdom_int : Integrable (fun ω ↦ (r₁ ^ 2 + U ω ^ 2 + V ω ^ 2) +
      2 * r₁ * (U ω * Real.cos ((Real.pi / 100) * (Real.cos (Θ ω) - 24 / 25))) +
      2 * r₁ * (599 / 600 * (Real.pi / 100)) * (|V ω| * (24 / 25 - Real.cos (Θ ω)))) μ :=
    ht1_int.add hterm2
  have hM_int : Integrable M μ := integrable_instantSingleUserMaxGain eq15Params eq15Geom
    eq15Geom_isValid eq15XAlt
  have hint := integral_mono hdom_int hM_int hpt
  have hbase_exp : ∫ ω, (r₁ ^ 2 + U ω ^ 2 + V ω ^ 2) ∂μ = a₁ :=
    eq15_base_integral_eq eq15_dist_xAlt
  have hU_exp : ∫ ω, U ω ∂μ = 0 := by rw [hLawU.integral_eq, integral_id_gaussianReal]
  have hUcos_exp : ∫ ω, U ω * gcos (Θ ω) ∂μ = 0 := by
    change ∫ ω, (U * fun ω ↦ gcos (Θ ω)) ω ∂μ = 0
    rw [hUcos_indep.integral_mul_eq_mul_integral hU_int.aestronglyMeasurable
      hgcos_int.aestronglyMeasurable, hU_exp, zero_mul]
  have hVabs_exp : ∫ ω, |V ω| ∂μ = Real.sqrt (a₁ / (2 * Real.pi)) := by
    change μ[(fun x : ℝ ↦ |x|) ∘ V] = _
    rw [hLawV.integral_comp continuous_abs.aestronglyMeasurable,
      TauCeti.Probability.integral_abs_gaussianReal, hv_eq]
    congr 1; ring
  have hcsub_exp : ∫ ω, hcsub (Θ ω) ∂μ = 24 / 25 := by
    change μ[hcsub ∘ Θ] = _
    rw [hLawΘ.integral_comp hcsub_cont.aestronglyMeasurable]
    exact uniform_const_sub_cos_integral
  have hVcsub_exp : ∫ ω, |V ω| * hcsub (Θ ω) ∂μ =
      Real.sqrt (a₁ / (2 * Real.pi)) * (24 / 25) := by
    rw [← hVabs_exp, ← hcsub_exp]
    change ∫ ω, ((fun ω ↦ |V ω|) * fun ω ↦ hcsub (Θ ω)) ω ∂μ = _
    exact hVcsub_indep.integral_mul_eq_mul_integral hVabs_int.aestronglyMeasurable
      hcsub_int.aestronglyMeasurable
  rw [MeasureTheory.integral_add ht1_int hterm2, MeasureTheory.integral_add hbase_int hterm1,
    integral_const_mul, integral_const_mul, hbase_exp,
    show ∫ ω, U ω * Real.cos ((Real.pi / 100) * (Real.cos (Θ ω) - 24 / 25)) ∂μ =
      ∫ ω, U ω * gcos (Θ ω) ∂μ from rfl, hUcos_exp, mul_zero, add_zero,
    show ∫ ω, |V ω| * (24 / 25 - Real.cos (Θ ω)) ∂μ = ∫ ω, |V ω| * hcsub (Θ ω) ∂μ from rfl,
    hVcsub_exp] at hint
  have hr₁_prod : r₁ * Real.sqrt (a₁ / (2 * Real.pi)) = a₁ / (2 * Real.sqrt Real.pi) := by
    dsimp only [r₁]
    rw [← Real.sqrt_mul (by positivity), show (a₁ / 2) * (a₁ / (2 * Real.pi)) =
        (a₁ / 2) ^ 2 * (1 / Real.pi) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_div zero_le_one,
      Real.sqrt_one]
    ring
  have hsqrt_pi_gt : (177 / 100 : ℝ) < Real.sqrt Real.pi :=
    Real.lt_sqrt_of_sq_lt (by linarith only [Real.pi_gt_d4])
  have hexpr : a₁ + 2 * r₁ * (599 / 600 * (Real.pi / 100)) *
      (Real.sqrt (a₁ / (2 * Real.pi)) * (24 / 25)) =
      a₁ * (1 + (599 / 600) * (24 / 25) * Real.sqrt Real.pi / 100) := by
    calc a₁ + 2 * r₁ * (599 / 600 * (Real.pi / 100)) *
          (Real.sqrt (a₁ / (2 * Real.pi)) * (24 / 25))
        = a₁ + (r₁ * Real.sqrt (a₁ / (2 * Real.pi))) *
            (2 * (599 / 600) * (24 / 25) * (Real.pi / 100)) := by ring
      _ = a₁ + a₁ * ((599 / 600) * (24 / 25) * Real.pi / (100 * Real.sqrt Real.pi)) := by
            rw [hr₁_prod]; ring
      _ = a₁ * (1 + (599 / 600) * (24 / 25) * Real.sqrt Real.pi / 100) := by
            have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
            have hdiv : Real.pi / Real.sqrt Real.pi = Real.sqrt Real.pi := by
              rw [div_eq_iff hne, Real.mul_self_sqrt Real.pi_pos.le]
            calc a₁ + a₁ * ((599 / 600) * (24 / 25) * Real.pi / (100 * Real.sqrt Real.pi))
                = a₁ + a₁ * ((599 / 600) * (24 / 25) * (Real.pi / Real.sqrt Real.pi) / 100) := by
                  ring
              _ = a₁ * (1 + (599 / 600) * (24 / 25) * Real.sqrt Real.pi / 100) := by
                  rw [hdiv]; ring
  have hcoef_ge : (10169 / 10000 : ℝ) ≤
      1 + (599 / 600) * (24 / 25) * Real.sqrt Real.pi / 100 := by
    nlinarith only [hsqrt_pi_gt]
  have ha₁_ge : (9999 / 10000 : ℝ) ≤ a₁ := eq15_a_alt_ge
  have hprod_ge : (10165 / 10000 : ℝ) ≤
      a₁ * (1 + (599 / 600) * (24 / 25) * Real.sqrt Real.pi / 100) := by
    have hmul := mul_le_mul ha₁_ge hcoef_ge (by norm_num) (by positivity)
    linarith only [hmul]
  rw [ergodicSingleUserMaxGain_def]
  linarith only [hint, hexpr, hprod_ge]

private lemma eq15_xOpt_rate_ub :
    ergodicMaxMinRate (ricianMeasure eq15Geom eq15Params eq15XOpt) eq15Params eq15Geom eq15XOpt
      (ricianChannelRV eq15Geom eq15Params eq15XOpt) 1 20000 ≤
      (10116 / 10000 : ℝ) / (20000 * Real.log 2) := by
  let μ := ricianMeasure eq15Geom eq15Params eq15XOpt
  let X := ricianChannelRV eq15Geom eq15Params eq15XOpt
  let M := fun ω ↦ instantSingleUserMaxGain eq15Params eq15Geom eq15XOpt (X ω)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [ergodicMaxMinRate_singleUser_eq μ eq15Params eq15Geom eq15Geom_isValid eq15XOpt X
    zero_le_one (by norm_num)]
  simp_rw [one_mul, Real.logb]
  rw [integral_div, show (10116 / 10000 : ℝ) / (20000 * Real.log 2) =
      ((10116 / 10000 : ℝ) / 20000) / Real.log 2 by field_simp [hlog2_pos.ne']]
  refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
  have hpt : ∀ ω, Real.log (1 + M ω / 20000) ≤ M ω / 20000 := fun ω ↦ by
    have hM_nn : 0 ≤ M ω := instantSingleUserMaxGain_nonneg _ _ eq15Geom_isValid _ _
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + M ω / 20000)
    linarith only [h1]
  have hlog_int : Integrable (fun ω ↦ Real.log (1 + M ω / 20000)) μ := by
    have h := (integrable_logb_instantSingleUserMaxGain eq15Params eq15Geom eq15Geom_isValid
      eq15XOpt (P := 1) (σsq := 20000) zero_le_one (by norm_num)).mul_const (Real.log 2)
    simpa [Real.logb, one_mul, div_mul_cancel₀ _ hlog2_pos.ne'] using h
  have hM_int : Integrable M μ := integrable_instantSingleUserMaxGain eq15Params eq15Geom
    eq15Geom_isValid eq15XOpt
  have hint := integral_mono hlog_int (hM_int.div_const _) hpt
  rw [integral_div] at hint
  have hg_ub := eq15_xOpt_gain_ub
  rw [ergodicSingleUserMaxGain_def] at hg_ub
  exact hint.trans (div_le_div_of_nonneg_right (c := 20000) hg_ub (by norm_num))

private lemma eq15_xAlt_rate_lb :
    (10163 / 10000 : ℝ) / (20000 * Real.log 2) ≤
      ergodicMaxMinRate (ricianMeasure eq15Geom eq15Params eq15XAlt) eq15Params eq15Geom eq15XAlt
        (ricianChannelRV eq15Geom eq15Params eq15XAlt) 1 20000 := by
  let μ := ricianMeasure eq15Geom eq15Params eq15XAlt
  let X := ricianChannelRV eq15Geom eq15Params eq15XAlt
  let M := fun ω ↦ instantSingleUserMaxGain eq15Params eq15Geom eq15XAlt (X ω)
  let l₁ : Fin (eq15Params.numPaths 0 0) := ⟨1, by simp [eq15Params]⟩
  let U : ricianSampleSpace eq15Params.numPaths → ℝ := fun ω ↦ ω (0, ⟨0, ⟨0, l₁⟩⟩)
  let V : ricianSampleSpace eq15Params.numPaths → ℝ := fun ω ↦ ω (1, ⟨0, ⟨0, l₁⟩⟩)
  let a₁ : ℝ := (25 : ℝ) ^ (-(1 / 100000 : ℝ))
  let r₁ : ℝ := Real.sqrt (a₁ / 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [ergodicMaxMinRate_singleUser_eq μ eq15Params eq15Geom eq15Geom_isValid eq15XAlt X
    zero_le_one (by norm_num)]
  simp_rw [one_mul, Real.logb]
  rw [integral_div, show (10163 / 10000 : ℝ) / (20000 * Real.log 2) =
      ((10163 / 10000 : ℝ) / 20000) / Real.log 2 by field_simp [hlog2_pos.ne']]
  refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
  have hlos_resp : losPathResp eq15Geom eq15Params eq15XAlt 0 0 = (r₁ : ℂ) :=
    eq15_losPathResp_of_dist_nat eq15_dist_xAlt
  have hr₁_sq : r₁ ^ 2 = a₁ / 2 := Real.sq_sqrt (by positivity)
  have ha₁_le : a₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hM_sq_bd : ∀ ω, M ω ^ 2 ≤ 2 + 16 * (U ω ^ 4 + V ω ^ 4) := fun ω ↦ by
    have hM_nn : 0 ≤ M ω := instantSingleUserMaxGain_nonneg _ _ eq15Geom_isValid _ _
    have hM_le : M ω ≤ 2 * (r₁ ^ 2 + U ω ^ 2 + V ω ^ 2) := by
      dsimp only [M]
      rw [instantSingleUserMaxGain_def]
      have : Nonempty (feasibleSmallX eq15Geom eq15XAlt) :=
        (feasibleSmallX_nonempty eq15Geom_isValid eq15XAlt).to_subtype
      refine ciSup_le fun x ↦ ?_
      rw [Fin.sum_univ_one, channelMatrix_apply, ← channelGain_apply_eq,
        eq15_channelGain_eq hlos_resp eq15_losAoD_cos_xAlt ω (x.1 0)]
      set Δ : ℝ := 2 * Real.pi * (Real.cos ((X ω).aod 0 0 l₁) - 24 / 25) * (x.1 0 - eq15XAlt 0)
      have hcs : 2 * r₁ * (U ω * Real.cos Δ + V ω * Real.sin Δ) ≤
          r₁ ^ 2 + (U ω * Real.cos Δ + V ω * Real.sin Δ) ^ 2 := by
        nlinarith only [sq_nonneg (r₁ - (U ω * Real.cos Δ + V ω * Real.sin Δ))]
      have huv : (U ω * Real.cos Δ + V ω * Real.sin Δ) ^ 2 ≤ U ω ^ 2 + V ω ^ 2 := by
        have h1 := Real.cos_sq_add_sin_sq Δ
        nlinarith only [sq_nonneg (U ω * Real.sin Δ - V ω * Real.cos Δ), h1,
          show (U ω * Real.cos Δ + V ω * Real.sin Δ) ^ 2 +
            (U ω * Real.sin Δ - V ω * Real.cos Δ) ^ 2 =
            (U ω ^ 2 + V ω ^ 2) * (Real.cos Δ ^ 2 + Real.sin Δ ^ 2) by ring]
      linarith only [hcs, huv]
    have hsq1 : M ω ^ 2 ≤ (2 * (r₁ ^ 2 + U ω ^ 2 + V ω ^ 2)) ^ 2 :=
      pow_le_pow_left₀ hM_nn hM_le 2
    have hsq2 : (2 * (r₁ ^ 2 + U ω ^ 2 + V ω ^ 2)) ^ 2 ≤
        8 * r₁ ^ 4 + 16 * (U ω ^ 4 + V ω ^ 4) := by
      have h1 : (r₁ ^ 2 + (U ω ^ 2 + V ω ^ 2)) ^ 2 ≤ 2 * r₁ ^ 4 + 2 * (U ω ^ 2 + V ω ^ 2) ^ 2 := by
        nlinarith only [sq_nonneg (r₁ ^ 2 - (U ω ^ 2 + V ω ^ 2))]
      have h2 : (U ω ^ 2 + V ω ^ 2) ^ 2 ≤ 2 * U ω ^ 4 + 2 * V ω ^ 4 := by
        nlinarith only [sq_nonneg (U ω ^ 2 - V ω ^ 2)]
      linarith only [h1, h2]
    have hr₄ : 8 * r₁ ^ 4 ≤ 2 := by
      rw [show r₁ ^ 4 = (r₁ ^ 2) ^ 2 by ring, hr₁_sq]
      nlinarith only [ha₁_le, show (0 : ℝ) ≤ a₁ by positivity]
    linarith only [hsq1, hsq2, hr₄]
  obtain ⟨hLawU, hLawV, _, _, _⟩ := eq15_coord_laws eq15XAlt
  set v := nlosHalfVar eq15Geom eq15Params eq15XAlt 0 0
  have hv_eq : (v : ℝ) = a₁ / 4 := eq15_halfVar_eq eq15_dist_xAlt
  have hU4_int : Integrable (fun ω ↦ U ω ^ 4) μ :=
    hLawU.integrable_comp (TauCeti.integrable_pow_gaussianReal 0 v 4)
  have hV4_int : Integrable (fun ω ↦ V ω ^ 4) μ :=
    hLawV.integrable_comp (TauCeti.integrable_pow_gaussianReal 0 v 4)
  have hU4V4_int : Integrable (fun ω ↦ 16 * (U ω ^ 4 + V ω ^ 4)) μ :=
    (hU4_int.add hV4_int).const_mul _
  have hdom_sq_int : Integrable (fun ω ↦ 2 + 16 * (U ω ^ 4 + V ω ^ 4)) μ :=
    (integrable_const _).add hU4V4_int
  have hM2_int : Integrable (fun ω ↦ M ω ^ 2) μ := by
    refine hdom_sq_int.mono'
      ((measurable_instantSingleUserMaxGain eq15Params eq15Geom eq15Geom_isValid
        eq15XAlt).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hM_sq_bd ω
  have hU4_exp : ∫ ω, U ω ^ 4 ∂μ = 3 * (v : ℝ) ^ 2 := by
    change μ[(fun x : ℝ ↦ x ^ 4) ∘ U] = _
    rw [hLawU.integral_comp (continuous_pow 4).aestronglyMeasurable]
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
  have hV4_exp : ∫ ω, V ω ^ 4 ∂μ = 3 * (v : ℝ) ^ 2 := by
    change μ[(fun x : ℝ ↦ x ^ 4) ∘ V] = _
    rw [hLawV.integral_comp (continuous_pow 4).aestronglyMeasurable]
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
  have hM2_exp_le : ∫ ω, M ω ^ 2 ∂μ ≤ 8 := by
    have hm := integral_mono hM2_int hdom_sq_int hM_sq_bd
    have h1 := MeasureTheory.integral_add (integrable_const (2 : ℝ)) hU4V4_int
    have h2 := MeasureTheory.integral_add hU4_int hV4_int
    rw [h1, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
      integral_const_mul, h2, hU4_exp, hV4_exp, hv_eq] at hm
    have hv_bd : (a₁ / 4) ^ 2 ≤ 1 / 16 := by
      nlinarith only [ha₁_le, show (0 : ℝ) ≤ a₁ by positivity]
    linarith only [hm, hv_bd]
  have hpt : ∀ ω, M ω / 20000 - M ω ^ 2 / (2 * 20000 ^ 2) ≤ Real.log (1 + M ω / 20000) :=
    fun ω ↦ by
      have hM_nn : 0 ≤ M ω := instantSingleUserMaxGain_nonneg _ _ eq15Geom_isValid _ _
      have h1 :=
        sub_sq_div_two_le_log_one_add (div_nonneg hM_nn (by norm_num : (0 : ℝ) ≤ 20000))
      rwa [show (M ω / 20000) ^ 2 / 2 = M ω ^ 2 / (2 * 20000 ^ 2) by ring] at h1
  have hM_int : Integrable M μ := integrable_instantSingleUserMaxGain eq15Params eq15Geom
    eq15Geom_isValid eq15XAlt
  have hM_div_int : Integrable (fun ω ↦ M ω / 20000) μ := hM_int.div_const _
  have hM2_div_int : Integrable (fun ω ↦ M ω ^ 2 / (2 * 20000 ^ 2)) μ := hM2_int.div_const _
  have hlb_int : Integrable (fun ω ↦ M ω / 20000 - M ω ^ 2 / (2 * 20000 ^ 2)) μ :=
    hM_div_int.sub hM2_div_int
  have hlog_int : Integrable (fun ω ↦ Real.log (1 + M ω / 20000)) μ := by
    have h := (integrable_logb_instantSingleUserMaxGain eq15Params eq15Geom eq15Geom_isValid
      eq15XAlt (P := 1) (σsq := 20000) zero_le_one (by norm_num)).mul_const (Real.log 2)
    simpa [Real.logb, one_mul, div_mul_cancel₀ _ hlog2_pos.ne'] using h
  have hint := integral_mono hlb_int hlog_int hpt
  rw [integral_sub hM_div_int hM2_div_int, integral_div, integral_div] at hint
  have hg_lb := eq15_xAlt_gain_lb
  rw [ergodicSingleUserMaxGain_def] at hg_lb
  linarith only [hint, hg_lb, hM2_exp_le]

/-! ### 6. Main Theorem: Eq. (15) Fails for Both Problem (14) and Problem (12) -/

/-- **Counterexample to Eq. (15) (`\label{large_optimal}`)**: on a valid single-user
`N = 1, K = 1, L = 2, D > 0` PASS configuration with `P = 1, σ² = 20000`, there exists a feasible
large-timescale position `xAlt ∈ feasibleLargeX g` (`xAlt = ![26]`) strictly outperforming
`singleUserLargeOpt g` (`![50]`) in both:
- Problem (14)'s ergodic single-user maximum channel gain (`ergodicSingleUserMaxGain` and
  `problem14Opt`), and
- Problem (12)'s ergodic max-min rate (`ergodicMaxMinRate` and `problem12Opt`). -/
theorem exists_eq15_counterexample :
    ∃ (g : PassGeometry 1 1) (p : ChannelParams 1 1) (xAlt : Fin 1 → ℝ) (P σsq : ℝ),
      g.IsValid ∧ p.IsValid ∧ (∀ n, 2 ≤ p.numPaths 0 n) ∧ 0 < P ∧ 0 < σsq ∧
      xAlt ∈ feasibleLargeX g ∧
      ergodicSingleUserMaxGain (ricianMeasure g p (singleUserLargeOpt g)) p g
          (singleUserLargeOpt g) (ricianChannelRV g p (singleUserLargeOpt g)) <
        ergodicSingleUserMaxGain (ricianMeasure g p xAlt) p g xAlt
          (ricianChannelRV g p xAlt) ∧
      ergodicSingleUserMaxGain (ricianMeasure g p (singleUserLargeOpt g)) p g
          (singleUserLargeOpt g) (ricianChannelRV g p (singleUserLargeOpt g)) <
        problem14Opt p g ∧
      ergodicMaxMinRate (ricianMeasure g p (singleUserLargeOpt g)) p g
          (singleUserLargeOpt g) (ricianChannelRV g p (singleUserLargeOpt g)) P σsq <
        ergodicMaxMinRate (ricianMeasure g p xAlt) p g xAlt
          (ricianChannelRV g p xAlt) P σsq ∧
      ergodicMaxMinRate (ricianMeasure g p (singleUserLargeOpt g)) p g
          (singleUserLargeOpt g) (ricianChannelRV g p (singleUserLargeOpt g)) P σsq <
        problem12Opt p g P σsq := by
  have hc : ∀ n : Fin 1, 0 < (eq15Geom.yCoord n - eq15Geom.userPos 0 1) ^ 2 +
      (eq15Geom.height - eq15Geom.userPos 0 2) ^ 2 := fun n ↦ by
    fin_cases n; simp [eq15Geom]
  have h14_gain : ergodicSingleUserMaxGain (ricianMeasure eq15Geom eq15Params eq15XOpt) eq15Params
      eq15Geom eq15XOpt (ricianChannelRV eq15Geom eq15Params eq15XOpt) <
      ergodicSingleUserMaxGain (ricianMeasure eq15Geom eq15Params eq15XAlt) eq15Params eq15Geom
        eq15XAlt (ricianChannelRV eq15Geom eq15Params eq15XAlt) :=
    eq15_xOpt_gain_ub.trans_lt (by linarith only [eq15_xAlt_gain_lb])
  have h14_opt : ergodicSingleUserMaxGain (ricianMeasure eq15Geom eq15Params eq15XOpt) eq15Params
      eq15Geom eq15XOpt (ricianChannelRV eq15Geom eq15Params eq15XOpt) <
      problem14Opt eq15Params eq15Geom := by
    rw [problem14Opt_def]
    exact h14_gain.trans_le (le_ciSup (bddAbove_problem14Opt eq15Geom_isValid eq15Params_isValid hc)
      ⟨eq15XAlt, eq15XAlt_mem⟩)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h12_rate : ergodicMaxMinRate (ricianMeasure eq15Geom eq15Params eq15XOpt) eq15Params eq15Geom
      eq15XOpt (ricianChannelRV eq15Geom eq15Params eq15XOpt) 1 20000 <
      ergodicMaxMinRate (ricianMeasure eq15Geom eq15Params eq15XAlt) eq15Params eq15Geom eq15XAlt
        (ricianChannelRV eq15Geom eq15Params eq15XAlt) 1 20000 := by
    have hsep : (10116 / 10000 : ℝ) / (20000 * Real.log 2) <
        (10163 / 10000 : ℝ) / (20000 * Real.log 2) :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    exact (eq15_xOpt_rate_ub.trans_lt hsep).trans_le eq15_xAlt_rate_lb
  have h12_opt : ergodicMaxMinRate (ricianMeasure eq15Geom eq15Params eq15XOpt) eq15Params eq15Geom
      eq15XOpt (ricianChannelRV eq15Geom eq15Params eq15XOpt) 1 20000 <
      problem12Opt eq15Params eq15Geom 1 20000 := by
    rw [problem12Opt_def]
    exact h12_rate.trans_le (le_ciSup (bddAbove_problem12Opt_singleUser eq15Geom_isValid
      eq15Params_isValid hc zero_le_one (by norm_num)) ⟨eq15XAlt, eq15XAlt_mem⟩)
  exact ⟨eq15Geom, eq15Params, eq15XAlt, 1, 20000, eq15Geom_isValid, eq15Params_isValid,
    fun n ↦ by fin_cases n; simp [eq15Params], one_pos, by norm_num, eq15XAlt_mem,
    h14_gain, h14_opt, h12_rate, h12_opt⟩

end Papers.arxiv_2610_30670

end
