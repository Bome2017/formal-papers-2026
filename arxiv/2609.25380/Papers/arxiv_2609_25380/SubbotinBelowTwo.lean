module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Eichelsbacher, "Stein Solution
   Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential Distributions",
   arXiv:2609.25380 (v1), https://arxiv.org/abs/2609.25380. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25380.SubbotinBase

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi

/-!
# Subbotin Stein Solution Factors: Sub-Gaussian Critical Parameter and Kolmogorov Maximizers

Formalization under standard Lean axioms of the off-center critical parameter `u_β > 0`,
two-point Kolmogorov envelope characterization `± x_{β, lam}`, and closed-form Kolmogorov factor
`C_K(β, lam)` in the sub-Gaussian regime `1 < β < 2` (Section 8 of Peter Eichelsbacher, *Stein
Solution Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential Distributions*,
`arXiv:2609.25380v1`), re-exporting `Papers.«arxiv-2609.25380».SubbotinBase`.

## Main declarations

* `Papers.«arxiv-2609.25380».subbotin_existsUnique_critical`,
  `Papers.«arxiv-2609.25380».subbotinCriticalParam`,
  `Papers.«arxiv-2609.25380».subbotinMaxLoc`,
  `Papers.«arxiv-2609.25380».subbotin_below_two_maximizers`,
  `Papers.«arxiv-2609.25380».subbotin_below_two_kolmogorovFactor`,
  `Papers.«arxiv-2609.25380».subbotin_below_two_kolmogorovFactor_alt`,
  `Papers.«arxiv-2609.25380».inv_four_mul_pdf_zero_lt_subbotin_kolmogorovFactor`: sub-Gaussian
  critical parameter, two-point envelope maximizers, and Kolmogorov factor formulas.

## Source correspondence

Formalizes the critical-parameter and Kolmogorov-factor part of Proposition
`prop:subbotin-below-two` in Section 8 (`\label{sec:continuous-examples}`) of
`MillsBirthDeath_Symmetric.tex`.

-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Interval Topology

namespace Papers.arxiv_2609_25380

/-! ### 3A. Sub-Gaussian Critical Parameter and Kolmogorov Maximizers (`1 < β < 2`) -/

section SubGaussianKolmogorov

lemma regularizedGamma_le_rpow_div {p u : ℝ} (hp : 0 < p) (hu : 0 ≤ u) :
    TauCeti.regularizedGamma p u ≤ u ^ p / (p * Real.Gamma p) := by
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hu]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-t)) volume 0 u :=
    TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 u
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (p - 1)) volume 0 u :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hle : ∫ t in (0 : ℝ)..u, t ^ (p - 1) * Real.exp (-t) ≤
      ∫ t in (0 : ℝ)..u, t ^ (p - 1) := by
    refine intervalIntegral.integral_mono_on hu hint1 hint2 fun t ht ↦ ?_
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))
  rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hp.ne',
    sub_zero] at hle
  calc
    (∫ t in (0 : ℝ)..u, t ^ (p - 1) * Real.exp (-t)) / Real.Gamma p
        ≤ (u ^ p / p) / Real.Gamma p :=
          div_le_div_of_nonneg_right hle (Real.Gamma_pos_of_pos hp).le
    _ = u ^ p / (p * Real.Gamma p) := by ring

/-- Upper tail bound `1 - P_p(u) ≤ u ^ (p - 1) * exp (-u) / Γ(p)` for `0 < p < 1` and `u > 0`. -/
lemma one_sub_regularizedGamma_le {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 < u) :
    1 - TauCeti.regularizedGamma p u ≤ u ^ (p - 1) * Real.exp (-u) / Real.Gamma p := by
  have hdiff : Real.Gamma p - TauCeti.lowerIncompleteGamma p u ≤ u ^ (p - 1) * Real.exp (-u) := by
    have hbound : ∀ᶠ b : ℝ in atTop,
        TauCeti.lowerIncompleteGamma p b - TauCeti.lowerIncompleteGamma p u ≤
          u ^ (p - 1) * Real.exp (-u) := by
      filter_upwards [eventually_ge_atTop u] with b hub
      rw [TauCeti.lowerIncompleteGamma_eq_integral (hu.le.trans hub),
        TauCeti.lowerIncompleteGamma_eq_integral hu.le]
      have h0b := TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < p - 1) 0 b
      have h0u := TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < p - 1) 0 u
      have hexp_int : IntervalIntegrable (fun t : ℝ ↦ u ^ (p - 1) * Real.exp (-t)) volume u b :=
        (Real.continuous_exp.comp continuous_neg).intervalIntegrable u b |>.const_mul _
      rw [intervalIntegral.integral_interval_sub_left h0b h0u]
      have hmono : ∫ t in u..b, t ^ (p - 1) * Real.exp (-t) ≤
          ∫ t in u..b, u ^ (p - 1) * Real.exp (-t) := by
        refine intervalIntegral.integral_mono_on hub
          (h0b.mono_set (Set.uIcc_subset_uIcc
            (Set.mem_uIcc.mpr (Or.inl ⟨hu.le, hub⟩)) Set.right_mem_uIcc))
          hexp_int fun t ht ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hu ht.1 (by linarith)) (Real.exp_pos _).le
      have hexp : ∫ t in u..b, Real.exp (-t) = Real.exp (-u) - Real.exp (-b) := by
        have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t)) volume u b :=
          (Real.continuous_exp.comp continuous_neg).intervalIntegrable u b
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ ((hasDerivAt_neg t).exp.neg).congr_deriv (by ring)) hint
        rw [h, Pi.neg_apply, Pi.neg_apply]
        ring
      rw [intervalIntegral.integral_const_mul, hexp] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left
        (sub_le_self _ (Real.exp_pos _).le) (Real.rpow_nonneg hu.le _))
    exact le_of_tendsto ((TauCeti.tendsto_lowerIncompleteGamma_atTop hp0).sub_const _) hbound
  rw [TauCeti.regularizedGamma_eq_div, one_sub_div (Real.Gamma_pos_of_pos hp0).ne']
  exact div_le_div_of_nonneg_right hdiff (Real.Gamma_pos_of_pos hp0).le

/-- Auxiliary function `Φ_a(u) = exp u * (1 - P_a(u) ^ 2)`. -/
def subbotinPhi (a u : ℝ) : ℝ :=
  Real.exp u * (1 - TauCeti.regularizedGamma a u ^ 2)

/-- Definitional equation for `subbotinPhi`. -/
theorem subbotinPhi_def (a : ℝ) :
    subbotinPhi a = fun u ↦ Real.exp u * (1 - TauCeti.regularizedGamma a u ^ 2) := rfl

/-- Pointwise evaluation of `subbotinPhi a u`. -/
@[simp, grind =] theorem subbotinPhi_apply (a u : ℝ) :
    subbotinPhi a u = Real.exp u * (1 - TauCeti.regularizedGamma a u ^ 2) := rfl

/-- Logarithmic-derivative ratio `D_a(u) = 2 * P_a(u) * P_a'(u) / (1 - P_a(u) ^ 2)`. -/
def subbotinD (a u : ℝ) : ℝ :=
  2 * TauCeti.regularizedGamma a u * (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a) /
    (1 - TauCeti.regularizedGamma a u ^ 2)

/-- Definitional equation for `subbotinD`. -/
theorem subbotinD_def (a : ℝ) :
    subbotinD a = fun u ↦
      2 * TauCeti.regularizedGamma a u * (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a) /
        (1 - TauCeti.regularizedGamma a u ^ 2) := rfl

/-- Pointwise evaluation of `subbotinD a u`. -/
@[simp, grind =] theorem subbotinD_apply (a u : ℝ) :
    subbotinD a u =
      2 * TauCeti.regularizedGamma a u * (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a) /
        (1 - TauCeti.regularizedGamma a u ^ 2) := rfl

/-- Incomplete-gamma Mills ratio `R_a(u) = u ^ a * exp (-u) / γ(a, u)`. -/
def subbotinR (a u : ℝ) : ℝ :=
  u ^ a * Real.exp (-u) / TauCeti.lowerIncompleteGamma a u

/-- Definitional equation for `subbotinR`. -/
theorem subbotinR_def (a : ℝ) :
    subbotinR a = fun u ↦ u ^ a * Real.exp (-u) / TauCeti.lowerIncompleteGamma a u := rfl

/-- Pointwise evaluation of `subbotinR a u`. -/
@[simp, grind =] theorem subbotinR_apply (a u : ℝ) :
    subbotinR a u = u ^ a * Real.exp (-u) / TauCeti.lowerIncompleteGamma a u := rfl

lemma one_sub_regularizedGamma_sq_pos (a u : ℝ) :
    0 < 1 - TauCeti.regularizedGamma a u ^ 2 := by
  have h0 : 0 ≤ TauCeti.regularizedGamma a u := TauCeti.regularizedGamma_nonneg a u
  have h1 : TauCeti.regularizedGamma a u < 1 := TauCeti.regularizedGamma_lt_one a u
  nlinarith

lemma lowerIncompleteGamma_pos_of_pos {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    0 < TauCeti.lowerIncompleteGamma a u := by
  have h := TauCeti.regularizedGamma_pos ha hu
  rw [TauCeti.regularizedGamma_eq_div] at h
  exact (div_pos_iff_of_pos_right (Real.Gamma_pos_of_pos ha)).mp h

private lemma hasDerivAt_subbotinPhi {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (subbotinPhi a) (subbotinPhi a u * (1 - subbotinD a u)) u := by
  have hdP := TauCeti.hasDerivAt_regularizedGamma ha hu
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - TauCeti.regularizedGamma a t ^ 2)
      (-(2 * TauCeti.regularizedGamma a u *
        (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a))) u := by
    have hsq : HasDerivAt (fun t : ℝ ↦ TauCeti.regularizedGamma a t * TauCeti.regularizedGamma a t)
        (2 * TauCeti.regularizedGamma a u * (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a)) u :=
      (hdP.mul hdP).congr_deriv (by ring)
    refine (hsq.const_sub 1).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    ring
  have hd2 := (Real.hasDerivAt_exp u).mul hd1
  have hden : 1 - TauCeti.regularizedGamma a u ^ 2 ≠ 0 :=
    (one_sub_regularizedGamma_sq_pos a u).ne'
  refine hd2.congr_deriv ?_
  dsimp only [subbotinPhi, subbotinD]
  field_simp [hden]
  ring

private lemma tendsto_subbotinPhi_atTop {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (subbotinPhi a) atTop (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ ↦ (2 / Real.Gamma a) * u ^ (a - 1)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun u : ℝ ↦ u ^ (-(1 - a))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have hpow' : Tendsto (fun u : ℝ ↦ u ^ (a - 1)) atTop (𝓝 0) := by
      simpa only [neg_sub] using hpow
    simpa only [mul_zero] using hpow'.const_mul (2 / Real.Gamma a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
    exact mul_nonneg (Real.exp_pos u).le (one_sub_regularizedGamma_sq_pos a u).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hP0 : 0 ≤ TauCeti.regularizedGamma a u := TauCeti.regularizedGamma_nonneg a u
    have hP1 : TauCeti.regularizedGamma a u < 1 := TauCeti.regularizedGamma_lt_one a u
    have h1sub : 0 ≤ 1 - TauCeti.regularizedGamma a u := sub_nonneg.mpr hP1.le
    have hle1 : 1 - TauCeti.regularizedGamma a u ≤ u ^ (a - 1) * Real.exp (-u) / Real.Gamma a :=
      one_sub_regularizedGamma_le ha0 ha1 hu
    have hle2 : 1 + TauCeti.regularizedGamma a u ≤ 2 := by linarith
    have hfac : 1 - TauCeti.regularizedGamma a u ^ 2 ≤
        2 * (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a) := by
      calc
        1 - TauCeti.regularizedGamma a u ^ 2
            = (1 - TauCeti.regularizedGamma a u) * (1 + TauCeti.regularizedGamma a u) := by ring
        _ ≤ (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a) * 2 :=
            mul_le_mul hle1 hle2 (by linarith) (by positivity)
        _ = 2 * (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a) := by ring
    dsimp only [subbotinPhi]
    calc
      Real.exp u * (1 - TauCeti.regularizedGamma a u ^ 2)
          ≤ Real.exp u * (2 * (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a)) :=
            mul_le_mul_of_nonneg_left hfac (Real.exp_pos u).le
      _ = (2 / Real.Gamma a) * u ^ (a - 1) := by
            rw [Real.exp_neg]
            field_simp [(Real.Gamma_pos_of_pos ha0).ne', Real.exp_ne_zero u]

private lemma tendsto_subbotinD_nhdsGT_zero {a : ℝ} (ha : 1 / 2 < a) :
    Tendsto (subbotinD a) (𝓝[>] 0) (𝓝 0) := by
  have ha0 : 0 < a := by linarith
  have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
  let C : ℝ := 4 / (a * Real.Gamma a ^ 2)
  have hC : 0 ≤ C := by positivity
  have hP_cont : ContinuousAt (TauCeti.regularizedGamma a) 0 :=
    (TauCeti.continuous_regularizedGamma a).continuousAt
  have hP0 : TauCeti.regularizedGamma a 0 = 0 :=
    TauCeti.regularizedGamma_eq_zero_of_nonpos_right a le_rfl
  have hev_den : ∀ᶠ u : ℝ in 𝓝[>] 0, 1 / 2 ≤ 1 - TauCeti.regularizedGamma a u ^ 2 := by
    have hlt : ∀ᶠ u : ℝ in 𝓝 0, TauCeti.regularizedGamma a u < 1 / 2 :=
      hP_cont.eventually (by rw [hP0]; exact Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hlt.filter_mono nhdsWithin_le_nhds] with u hu
    nlinarith [TauCeti.regularizedGamma_nonneg a u]
  have hbound : ∀ᶠ u : ℝ in 𝓝[>] 0, subbotinD a u ≤ C * u ^ (2 * a - 1) := by
    filter_upwards [self_mem_nhdsWithin, hev_den] with u (hu : 0 < u) hden
    have hP_le : TauCeti.regularizedGamma a u ≤ u ^ a / (a * Real.Gamma a) :=
      regularizedGamma_le_rpow_div ha0 hu.le
    have hexp_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)
    have hnum_le : 2 * TauCeti.regularizedGamma a u * (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a) ≤
        2 * (u ^ a / (a * Real.Gamma a)) * (u ^ (a - 1) / Real.Gamma a) := by
      have h1 : 0 ≤ TauCeti.regularizedGamma a u := TauCeti.regularizedGamma_nonneg a u
      have h2 : u ^ (a - 1) * Real.exp (-u) / Real.Gamma a ≤ u ^ (a - 1) / Real.Gamma a := by
        refine div_le_div_of_nonneg_right ?_ hΓ.le
        exact mul_le_of_le_one_right (Real.rpow_nonneg hu.le _) hexp_le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hP_le zero_le_two)
        h2 (by positivity) (by positivity)
    have hpow : u ^ a * u ^ (a - 1) = u ^ (2 * a - 1) := by
      rw [← Real.rpow_add hu]
      ring_nf
    dsimp only [subbotinD]
    calc
      2 * TauCeti.regularizedGamma a u * (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a) /
          (1 - TauCeti.regularizedGamma a u ^ 2)
          ≤ (2 * (u ^ a / (a * Real.Gamma a)) * (u ^ (a - 1) / Real.Gamma a)) / (1 / 2) :=
            div_le_div₀ (by positivity) hnum_le (by norm_num) hden
      _ = C * u ^ (2 * a - 1) := by
            dsimp only [C]
            rw [← hpow]
            field_simp [ha0.ne', hΓ.ne']
            ring
  have h0 : Tendsto (fun u : ℝ ↦ C * u ^ (2 * a - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ C * u ^ (2 * a - 1)) 0 :=
      ContinuousAt.const_mul (continuousAt_id.rpow_const (Or.inr (by linarith : 0 ≤ 2 * a - 1))) C
    have hval : C * (0 : ℝ) ^ (2 * a - 1) = 0 := by
      rw [Real.zero_rpow (by linarith : 2 * a - 1 ≠ 0), mul_zero]
    have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [hval] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  dsimp only [subbotinD]
  exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (TauCeti.regularizedGamma_nonneg a u))
    (by positivity)) (one_sub_regularizedGamma_sq_pos a u).le

lemma subbotinR_bounds {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    a - u < subbotinR a u ∧ subbotinR a u < a := by
  have hγ : 0 < TauCeti.lowerIncompleteGamma a u := lowerIncompleteGamma_pos_of_pos ha hu
  have hγ1 : 0 < TauCeti.lowerIncompleteGamma (a + 1) u :=
    lowerIncompleteGamma_pos_of_pos (by linarith) hu
  have hrec := TauCeti.lowerIncompleteGamma_add_one ha hu.le
  have hupper : subbotinR a u < a := by
    dsimp only [subbotinR]
    rw [div_lt_iff₀ hγ]
    linarith
  have hlower_int : TauCeti.lowerIncompleteGamma (a + 1) u <
      u * TauCeti.lowerIncompleteGamma a u := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hu.le,
      TauCeti.lowerIncompleteGamma_eq_integral hu.le, ← intervalIntegral.integral_const_mul]
    have h0u1 := TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < a + 1 - 1) 0 u
    have h0u2 :=
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < a - 1) 0 u).const_mul u
    have heq_int : (∫ t in (0 : ℝ)..u, u * (t ^ (a - 1) * Real.exp (-t)) -
        t ^ (a + 1 - 1) * Real.exp (-t)) =
        ∫ t in (0 : ℝ)..u, (u - t) * (t ^ (a - 1) * Real.exp (-t)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (Set.uIcc_of_le hu.le ▸ ht).1
      have hpow : t ^ (a + 1 - 1) = t * t ^ (a - 1) := by
        rw [show a + 1 - 1 = 1 + (a - 1) by ring, Real.rpow_one_add' ht0 (by linarith)]
      rw [hpow]
      ring
    have hg_int : IntervalIntegrable
        (fun t : ℝ ↦ (u - t) * (t ^ (a - 1) * Real.exp (-t))) volume 0 u :=
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg
        (by linarith : -1 < a - 1) 0 u).continuousOn_mul
        (continuous_const.sub continuous_id).continuousOn
    have hsub1 : Set.uIcc 0 (u / 2) ⊆ Set.uIcc 0 u :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
    have hsub2 : Set.uIcc (u / 2) u ⊆ Set.uIcc 0 u :=
      Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
        Set.right_mem_uIcc
    have hsplit : (∫ t in (0 : ℝ)..u, (u - t) * (t ^ (a - 1) * Real.exp (-t))) =
        (∫ t in (0 : ℝ)..(u / 2), (u - t) * (t ^ (a - 1) * Real.exp (-t))) +
        (∫ t in (u / 2)..u, (u - t) * (t ^ (a - 1) * Real.exp (-t))) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_int.mono_set hsub1) (hg_int.mono_set hsub2)).symm
    have hpart1 : (u / 2) * TauCeti.lowerIncompleteGamma a (u / 2) ≤
        ∫ t in (0 : ℝ)..(u / 2), (u - t) * (t ^ (a - 1) * Real.exp (-t)) := by
      rw [TauCeti.lowerIncompleteGamma_eq_integral (by linarith),
        ← intervalIntegral.integral_const_mul]
      have h1 := (TauCeti.intervalIntegrable_rpow_mul_exp_neg
        (by linarith : -1 < a - 1) 0 (u / 2)).const_mul (u / 2)
      refine intervalIntegral.integral_mono_on (by linarith) h1
        (hg_int.mono_set hsub1) fun t ht ↦ ?_
      exact mul_le_mul_of_nonneg_right (by linarith [ht.2])
        (mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.exp_pos _).le)
    have hpart2 : 0 ≤ ∫ t in (u / 2)..u, (u - t) * (t ^ (a - 1) * Real.exp (-t)) := by
      refine intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_
      exact mul_nonneg (by linarith [ht.2])
        (mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) (Real.exp_pos _).le)
    have hpos1 : 0 < (u / 2) * TauCeti.lowerIncompleteGamma a (u / 2) :=
      mul_pos (by linarith) (lowerIncompleteGamma_pos_of_pos ha (by linarith))
    have hsub_eq : (∫ t in (0 : ℝ)..u, u * (t ^ (a - 1) * Real.exp (-t))) -
        (∫ t in (0 : ℝ)..u, t ^ (a + 1 - 1) * Real.exp (-t)) =
        (∫ t in (0 : ℝ)..u, (u - t) * (t ^ (a - 1) * Real.exp (-t))) := by
      rw [← intervalIntegral.integral_sub h0u2 h0u1, heq_int]
    linarith
  have hlower : a - u < subbotinR a u := by
    dsimp only [subbotinR]
    rw [lt_div_iff₀ hγ]
    linarith
  exact ⟨hlower, hupper⟩

private lemma hasDerivAt_subbotinR {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (subbotinR a) (subbotinR a u * (a - u - subbotinR a u) / u) u := by
  have hd_num : HasDerivAt (fun t : ℝ ↦ t ^ a * Real.exp (-t))
      (a * u ^ (a - 1) * Real.exp (-u) + u ^ a * (-Real.exp (-u))) u :=
    ((Real.hasDerivAt_rpow_const (Or.inl hu.ne')).mul (hasDerivAt_neg u).exp).congr_deriv (by ring)
  have hd_den := TauCeti.hasDerivAt_lowerIncompleteGamma ha hu
  have hγ : TauCeti.lowerIncompleteGamma a u ≠ 0 := (lowerIncompleteGamma_pos_of_pos ha hu).ne'
  refine (hd_num.div hd_den hγ).congr_deriv ?_
  have hpow : u ^ a = u ^ (a - 1) * u := by
    rw [← Real.rpow_add_one hu.ne']
    ring_nf
  dsimp only [subbotinR]
  rw [hpow]
  field_simp [hγ, hu.ne']
  ring

lemma strictAntiOn_subbotinR {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (subbotinR a) (Set.Ioi 0) := by
  have hdiff : DifferentiableOn ℝ (subbotinR a) (Set.Ioi 0) :=
    fun u (hu : 0 < u) ↦ (hasDerivAt_subbotinR ha hu).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn (subbotinR a) (Set.Ioi 0) := hdiff.continuousOn
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun u hu ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hu
  rw [(hasDerivAt_subbotinR ha hu).deriv]
  have hγ : 0 < TauCeti.lowerIncompleteGamma a u := lowerIncompleteGamma_pos_of_pos ha hu
  have hR_pos : 0 < subbotinR a u := by
    dsimp only [subbotinR]
    positivity
  have hR_lt := (subbotinR_bounds ha hu).1
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hR_pos (by linarith)) hu

private lemma existsUnique_subbotinR_eq {a : ℝ} (ha1 : 1 / 2 < a) (ha2 : a < 1) :
    ∃! u₀ : ℝ, 0 < u₀ ∧ subbotinR a u₀ = 1 - a := by
  have ha0 : 0 < a := by linarith
  have htend0 : Tendsto (subbotinR a) (𝓝[>] 0) (𝓝 a) := by
    have h0_lim : Tendsto (fun u : ℝ ↦ a - u) (𝓝[>] 0) (𝓝 a) := by
      have hcont : ContinuousAt (fun u : ℝ ↦ a - u) 0 := continuousAt_const.sub continuousAt_id
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa only [sub_zero] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      exact (subbotinR_bounds ha0 hu).1.le
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      exact (subbotinR_bounds ha0 hu).2.le
  obtain ⟨u₁, hu₁_gt, hu₁_pos⟩ : ∃ u₁ : ℝ, 1 - a < subbotinR a u₁ ∧ 0 < u₁ :=
    ((htend0.eventually (Ioi_mem_nhds (by linarith : 1 - a < a))).and
      self_mem_nhdsWithin).exists
  have htend_top : Tendsto (subbotinR a) atTop (𝓝 0) := by
    have hγ1 : 0 < TauCeti.lowerIncompleteGamma a 1 := lowerIncompleteGamma_pos_of_pos ha0 one_pos
    have h0 : Tendsto (fun u : ℝ ↦ u ^ a * Real.exp (-u) / TauCeti.lowerIncompleteGamma a 1)
        atTop (𝓝 0) := by
      have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1 zero_lt_one).div_const
        (TauCeti.lowerIncompleteGamma a 1)
      simpa only [neg_one_mul, zero_div] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      dsimp only [subbotinR]
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
        (lowerIncompleteGamma_pos_of_pos ha0 hu).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      dsimp only [subbotinR]
      exact div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.exp_pos _).le) hγ1 (TauCeti.lowerIncompleteGamma_monotone a hu)
  obtain ⟨u₂, hu₂_lt, hu₂_gt⟩ : ∃ u₂ : ℝ, subbotinR a u₂ < 1 - a ∧ u₁ < u₂ :=
    ((htend_top.eventually (Iio_mem_nhds (by linarith : 0 < 1 - a))).and
      (eventually_gt_atTop u₁)).exists
  have hcont : ContinuousOn (subbotinR a) (Set.Icc u₁ u₂) := fun u hu ↦
    (hasDerivAt_subbotinR ha0 (hu₁_pos.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := intermediate_value_Icc' hu₂_gt.le hcont
    ⟨hu₂_lt.le, hu₁_gt.le⟩
  have hu₀_pos : 0 < u₀ := hu₁_pos.trans_le hu₀_mem.1
  exact ⟨u₀, ⟨hu₀_pos, hu₀_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦
    (strictAntiOn_subbotinR ha0).injOn hy_pos hu₀_pos (hy_eq.trans hu₀_eq.symm)⟩

private lemma hasDerivAt_subbotinD {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (subbotinD a)
      (subbotinD a u * (subbotinD a u - 1 + (subbotinR a u - (1 - a)) / u)) u := by
  have hdP := TauCeti.hasDerivAt_regularizedGamma ha hu
  have hdP' : HasDerivAt (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t) / Real.Gamma a)
      (((a - 1) * u ^ (a - 2) * Real.exp (-u) - u ^ (a - 1) * Real.exp (-u)) /
        Real.Gamma a) u := by
    have h1 := (Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hu.ne')).mul
      (hasDerivAt_neg u).exp
    refine (h1.div_const (Real.Gamma a)).congr_deriv ?_
    rw [show a - 1 - 1 = a - 2 by ring]
    ring
  have hd_num := (hdP.const_mul 2).mul hdP'
  have hd_den : HasDerivAt (fun t : ℝ ↦ 1 - TauCeti.regularizedGamma a t ^ 2)
      (-(2 * TauCeti.regularizedGamma a u *
        (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a))) u := by
    have hsq : HasDerivAt (fun t : ℝ ↦ TauCeti.regularizedGamma a t * TauCeti.regularizedGamma a t)
        (2 * TauCeti.regularizedGamma a u * (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a)) u :=
      (hdP.mul hdP).congr_deriv (by ring)
    refine (hsq.const_sub 1).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    ring
  have hden : 1 - TauCeti.regularizedGamma a u ^ 2 ≠ 0 :=
    (one_sub_regularizedGamma_sq_pos a u).ne'
  refine (hd_num.div hd_den hden).congr_deriv ?_
  have hΓ : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hP_ne : TauCeti.regularizedGamma a u ≠ 0 := (TauCeti.regularizedGamma_pos ha hu).ne'
  have hpow : u ^ (a - 1) = u ^ (a - 2) * u := by
    rw [← Real.rpow_add_one hu.ne']
    ring_nf
  have hpow_a : u ^ a = u * u ^ (a - 1) := by
    rw [show a = 1 + (a - 1) by ring, Real.rpow_add hu, Real.rpow_one]
    ring_nf
  have hR_eq : subbotinR a u = u * (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a) /
      TauCeti.regularizedGamma a u := by
    dsimp only [subbotinR]
    rw [TauCeti.regularizedGamma_eq_div, hpow_a]
    field_simp [hΓ, hP_ne]
  dsimp only [subbotinD, Pi.mul_apply]
  rw [hR_eq, hpow]
  set P := TauCeti.regularizedGamma a u
  set E := u ^ (a - 2) * Real.exp (-u) / Real.Gamma a
  have hden' : 1 - P ^ 2 ≠ 0 := hden
  have hP_ne' : P ≠ 0 := hP_ne
  field_simp [hden', hP_ne', hu.ne']
  ring

private lemma subbotinD_lt_one_near_u0 {a u₀ : ℝ} (ha : 0 < a) (hu₀ : 0 < u₀)
    (hR : subbotinR a u₀ = 1 - a) (hD : subbotinD a u₀ = 1) :
    ∃ δ > 0, δ < u₀ ∧
      (∀ u ∈ Set.Ioo (u₀ - δ) u₀, subbotinD a u < 1) ∧
      (∀ u ∈ Set.Ioo u₀ (u₀ + δ), subbotinD a u < 1) := by
  let g : ℝ → ℝ := fun u ↦
    subbotinD a u * (subbotinD a u - 1) + (subbotinD a u / u) * (subbotinR a u - (1 - a))
  have hg_eq : ∀ u : ℝ, 0 < u → HasDerivAt (subbotinD a) (g u) u := by
    intro u hu
    refine (hasDerivAt_subbotinD ha hu).congr_deriv ?_
    dsimp only [g]
    field_simp [hu.ne']
  have hg0 : g u₀ = 0 := by
    dsimp only [g]
    rw [hD, hR]
    ring
  have hdD0 : HasDerivAt (subbotinD a) 0 u₀ := by
    simpa only [hg0] using hg_eq u₀ hu₀
  have hd1 : HasDerivAt (fun u : ℝ ↦ subbotinD a u * (subbotinD a u - 1)) 0 u₀ :=
    (hdD0.mul (hdD0.sub_const 1)).congr_deriv (by ring)
  have hd_div : HasDerivAt (fun u : ℝ ↦ subbotinD a u / u) (-u₀⁻¹ ^ 2) u₀ := by
    refine (hdD0.div (hasDerivAt_id u₀) hu₀.ne').congr_deriv ?_
    rw [hD]
    simp only [id_eq]
    field_simp [hu₀.ne']
    ring
  have hd_R : HasDerivAt (fun u : ℝ ↦ subbotinR a u - (1 - a))
      (subbotinR a u₀ * (a - u₀ - subbotinR a u₀) / u₀) u₀ :=
    (hasDerivAt_subbotinR ha hu₀).sub_const (1 - a)
  let L : ℝ := subbotinR a u₀ * (a - u₀ - subbotinR a u₀) / u₀ ^ 2
  have hg_deriv : HasDerivAt g L u₀ := by
    have h := hd1.add (hd_div.mul hd_R)
    refine h.congr_deriv ?_
    rw [hR, sub_self, mul_zero, zero_add, hD]
    dsimp only [L]
    rw [hR]
    field_simp [hu₀.ne']
    ring
  have hL_neg : L < 0 := by
    have hR_pos : 0 < subbotinR a u₀ := by
      dsimp only [subbotinR]
      exact div_pos (mul_pos (Real.rpow_pos_of_pos hu₀ a) (Real.exp_pos _))
        (lowerIncompleteGamma_pos_of_pos ha hu₀)
    have hR_lt := (subbotinR_bounds ha hu₀).1
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hR_pos (by linarith)) (sq_pos_of_pos hu₀)
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv
  rw [hg0] at hslope
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ * g (u₀ + t) < 0 := by
    simpa only [sub_zero, smul_eq_mul] using hslope.eventually (Iio_mem_nhds hL_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev
  let δ : ℝ := min δ₁ (u₀ / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by linarith)
  have hδ_lt : δ < u₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hcontD : ContinuousOn (subbotinD a) (Set.Ioi 0) := fun u (hu : 0 < u) ↦
    (hasDerivAt_subbotinD ha hu).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (subbotinD a) (Set.Icc u₀ (u₀ + δ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc u₀ (u₀ + δ))
      (hcontD.mono fun u hu ↦ hu₀.trans_le hu.1) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hu_pos : 0 < u := hu₀.trans hu.1
    rw [(hg_eq u hu_pos).deriv]
    have ht_pos : 0 < u - u₀ := sub_pos.mpr hu.1
    have ht_dist : dist (u - u₀) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (sub_lt_iff_lt_add'.mpr hu.2).trans_le (min_le_left _ _)
    have hprod : (u - u₀)⁻¹ * g u < 0 := by
      simpa only [add_sub_cancel] using hδ₁ ht_dist ht_pos.ne'
    exact (mul_neg_iff.mp hprod).resolve_right (fun h ↦ by linarith [inv_pos.mpr ht_pos]) |>.2
  have hmono : StrictMonoOn (subbotinD a) (Set.Icc (u₀ - δ) u₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (u₀ - δ) u₀)
      (hcontD.mono fun u hu ↦ (by linarith [hu.1] : 0 < u)) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hu_pos : 0 < u := by linarith [hu.1]
    rw [(hg_eq u hu_pos).deriv]
    have ht_neg : u - u₀ < 0 := sub_neg.mpr hu.2
    have ht_dist : dist (u - u₀) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg ht_neg]
      linarith [hu.1, min_le_left δ₁ (u₀ / 2)]
    have hprod : (u - u₀)⁻¹ * g u < 0 := by
      simpa only [add_sub_cancel] using hδ₁ ht_dist ht_neg.ne
    exact (mul_neg_iff.mp hprod).resolve_left (fun h ↦ by linarith [inv_neg''.mpr ht_neg]) |>.2
  refine ⟨δ, hδ_pos, hδ_lt, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [← hD]
    exact hmono ⟨hu.1.le, hu.2.le⟩ ⟨by linarith, le_rfl⟩ hu.2
  · rw [← hD]
    exact hanti ⟨le_rfl, by linarith⟩ ⟨hu.1.le, hu.2.le⟩ hu.1

private lemma isClosed_Ici_inter_le {f : ℝ → ℝ} {c b : ℝ} (hc : 0 < c)
    (hf : ContinuousOn f (Set.Ioi 0)) :
    IsClosed {u : ℝ | c ≤ u ∧ b ≤ f u} := by
  have heq : {u : ℝ | c ≤ u ∧ b ≤ f u} = Set.Ici c ∩ f ⁻¹' Set.Ici b := rfl
  rw [heq]
  exact (hf.mono fun u (hu : u ∈ Set.Ici c) ↦ hc.trans_le hu).preimage_isClosed_of_isClosed
    isClosed_Ici isClosed_Ici

private lemma isClosed_Ici_inter_ge {f : ℝ → ℝ} {c b : ℝ} (hc : 0 < c)
    (hf : ContinuousOn f (Set.Ioi 0)) :
    IsClosed {u : ℝ | c ≤ u ∧ f u ≤ b} := by
  have heq : {u : ℝ | c ≤ u ∧ f u ≤ b} = Set.Ici c ∩ f ⁻¹' Set.Iic b := rfl
  rw [heq]
  exact (hf.mono fun u (hu : u ∈ Set.Ici c) ↦ hc.trans_le hu).preimage_isClosed_of_isClosed
    isClosed_Ici isClosed_Iic

private lemma subbotin_no_upcrossing_above_u0 {a u₀ c : ℝ} (ha : 0 < a) (hu₀ : 0 < u₀)
    (hu₀_eq : subbotinR a u₀ = 1 - a) (hc : u₀ ≤ c)
    (h_right : ∃ δ > 0, ∀ u ∈ Set.Ioo c (c + δ), subbotinD a u < 1) : False := by
  have hc_pos : 0 < c := hu₀.trans_le hc
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := h_right
  have hcontD : ContinuousOn (subbotinD a) (Set.Ioi 0) := fun u (hu : 0 < u) ↦
    (hasDerivAt_subbotinD ha hu).continuousAt.continuousWithinAt
  have h_all : ∀ u : ℝ, c < u → subbotinD a u < 1 := by
    by_contra hno
    push Not at hno
    obtain ⟨v, hv_gt, hv_ge⟩ := hno
    let T : Set ℝ := {u : ℝ | c + δ ≤ u ∧ 1 ≤ subbotinD a u}
    have hv_mem : v ∈ T := by
      refine ⟨?_, hv_ge⟩
      by_contra hlt
      exact absurd hv_ge (not_le.mpr (hδ_lt v ⟨hv_gt, not_le.mp hlt⟩))
    have hT_ne : T.Nonempty := ⟨v, hv_mem⟩
    have hT_bdd : BddBelow T := ⟨c + δ, fun u hu ↦ hu.1⟩
    have hT_closed : IsClosed T := isClosed_Ici_inter_le (by linarith) hcontD
    let v₁ : ℝ := sInf T
    have hv₁_mem : v₁ ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
    have hcv₁ : c < v₁ := by linarith [hv₁_mem.1]
    have hv₁_pos : 0 < v₁ := hc_pos.trans hcv₁
    have hleft : ∀ u ∈ Set.Ioo c v₁, subbotinD a u < 1 := by
      intro u ⟨hcu, huv₁⟩
      by_cases huδ : u < c + δ
      · exact hδ_lt u ⟨hcu, huδ⟩
      · have hnot : u ∉ T := notMem_of_lt_csInf huv₁ hT_bdd
        simp only [T, Set.mem_ofPred_eq, not_and, not_le] at hnot
        exact hnot (not_lt.mp huδ)
    have hv₁_eq : subbotinD a v₁ = 1 := by
      refine le_antisymm ?_ hv₁_mem.2
      have hcont_at : ContinuousAt (subbotinD a) v₁ :=
        (hcontD v₁ hv₁_pos).continuousAt (Ioi_mem_nhds hv₁_pos)
      have hlim : Tendsto (subbotinD a) (𝓝[<] v₁) (𝓝 (subbotinD a v₁)) :=
        hcont_at.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ u : ℝ in 𝓝[<] v₁, subbotinD a u ≤ 1 := by
        filter_upwards [self_mem_nhdsWithin,
          (eventually_gt_nhds hcv₁).filter_mono nhdsWithin_le_nhds] with u hu1 hu2
        exact (hleft u ⟨hu2, hu1⟩).le
      exact le_of_tendsto hlim hev
    have hv₁_deriv_neg : deriv (subbotinD a) v₁ < 0 := by
      rw [(hasDerivAt_subbotinD ha hv₁_pos).deriv, hv₁_eq]
      have hR_lt : subbotinR a v₁ < 1 - a := by
        rw [← hu₀_eq]
        exact strictAntiOn_subbotinR ha hu₀ hv₁_pos (hc.trans_lt hcv₁)
      rw [one_mul, sub_self, zero_add]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hR_lt) hv₁_pos
    rw [(hasDerivAt_subbotinD ha hv₁_pos).deriv] at hv₁_deriv_neg
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_subbotinD ha hv₁_pos)
    have hev_slope : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ * (subbotinD a (v₁ + t) - subbotinD a v₁) < 0 := by
      simpa only [smul_eq_mul] using hslope.eventually (Iio_mem_nhds hv₁_deriv_neg)
    have hev_gt : ∀ᶠ t : ℝ in 𝓝[<] 0, c - v₁ < t :=
      (eventually_gt_nhds (sub_neg.mpr hcv₁)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht_slope, ht_gt, ht_neg⟩ :=
      ((hev_slope.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)).and
        (hev_gt.and self_mem_nhdsWithin)).exists
    have hgt : subbotinD a v₁ < subbotinD a (v₁ + t) := by
      have hpos : 0 < subbotinD a (v₁ + t) - subbotinD a v₁ :=
        (mul_neg_iff.mp ht_slope).resolve_left (fun h ↦ by linarith [inv_neg''.mpr ht_neg]) |>.2
      linarith
    have hlt := hleft (v₁ + t) ⟨by linarith, by linarith⟩
    linarith
  have hcontPhi : ContinuousOn (subbotinPhi a) (Set.Ici 0) := by
    have hP : ContinuousOn (TauCeti.regularizedGamma a) (Set.Ici 0) :=
      (TauCeti.continuous_regularizedGamma a).continuousOn
    exact (Real.continuous_exp.continuousOn).mul (continuousOn_const.sub (hP.pow 2))
  have hPhi_inc : StrictMonoOn (subbotinPhi a) (Set.Ici c) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici c)
      (hcontPhi.mono fun u hu ↦ hc_pos.le.trans hu) fun u hu ↦ ?_
    rw [interior_Ici, mem_Ioi] at hu
    have hu_pos : 0 < u := hc_pos.trans hu
    rw [(hasDerivAt_subbotinPhi ha hu_pos).deriv]
    have hPhi_pos : 0 < subbotinPhi a u :=
      mul_pos (Real.exp_pos u) (one_sub_regularizedGamma_sq_pos a u)
    exact mul_pos hPhi_pos (sub_pos.mpr (h_all u hu))
  have hPhi_c_pos : 0 < subbotinPhi a c :=
    mul_pos (Real.exp_pos c) (one_sub_regularizedGamma_sq_pos a c)
  have ha1 : a < 1 := by
    have hR_pos : 0 < subbotinR a u₀ := by
      dsimp only [subbotinR]
      exact div_pos (mul_pos (Real.rpow_pos_of_pos hu₀ a) (Real.exp_pos _))
        (lowerIncompleteGamma_pos_of_pos ha hu₀)
    linarith
  obtain ⟨M, hM_lt, hM_gt⟩ :=
    ((tendsto_subbotinPhi_atTop ha ha1).eventually (Iio_mem_nhds hPhi_c_pos)).and
      (eventually_gt_atTop c) |>.exists
  have hlt_Phi := hPhi_inc le_rfl hM_gt.le hM_gt
  linarith

/-- Critical parameter existence, uniqueness, and unimodality of `subbotinPhi a` for
`1 / 2 < a < 1`. -/
theorem subbotin_critical_and_phi_mono {a : ℝ} (ha1 : 1 / 2 < a) (ha2 : a < 1) :
    ∃ u_star : ℝ, 0 < u_star ∧ subbotinD a u_star = 1 ∧ 1 - a < subbotinR a u_star ∧
      (∀ u : ℝ, 0 < u → subbotinD a u = 1 → u = u_star) ∧
      StrictMonoOn (subbotinPhi a) (Set.Icc 0 u_star) ∧
      StrictAntiOn (subbotinPhi a) (Set.Ici u_star) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨u₀, ⟨hu₀_pos, hu₀_eq⟩, _⟩ := existsUnique_subbotinR_eq ha1 ha2
  have hcontD : ContinuousOn (subbotinD a) (Set.Ioi 0) := fun u (hu : 0 < u) ↦
    (hasDerivAt_subbotinD ha0 hu).continuousAt.continuousWithinAt
  have hcontPhi : ContinuousOn (subbotinPhi a) (Set.Ici 0) := by
    have hP : ContinuousOn (TauCeti.regularizedGamma a) (Set.Ici 0) :=
      (TauCeti.continuous_regularizedGamma a).continuousOn
    exact (Real.continuous_exp.continuousOn).mul (continuousOn_const.sub (hP.pow 2))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ : ∃ δ₁ > 0, ∀ u ∈ Set.Ioo 0 δ₁, subbotinD a u < 1 := by
    have hev := (tendsto_subbotinD_nhdsGT_zero ha1).eventually (Iio_mem_nhds one_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev
    refine ⟨δ₁, hδ₁_pos, fun u hu ↦ hδ₁ ?_ hu.1⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact hu.2
  have hPhi_inc1 : StrictMonoOn (subbotinPhi a) (Set.Icc 0 δ₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 δ₁)
      (hcontPhi.mono fun u hu ↦ hu.1) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_subbotinPhi ha0 hu.1).deriv]
    have hPhi_pos : 0 < subbotinPhi a u :=
      mul_pos (Real.exp_pos u) (one_sub_regularizedGamma_sq_pos a u)
    exact mul_pos hPhi_pos (sub_pos.mpr (hδ₁_lt u hu))
  have hPhi_δ₁ : 1 < subbotinPhi a δ₁ := by
    have h0 : subbotinPhi a 0 = 1 := by simp [subbotinPhi]
    rw [← h0]
    exact hPhi_inc1 ⟨le_rfl, hδ₁_pos.le⟩ ⟨hδ₁_pos.le, le_rfl⟩ hδ₁_pos
  obtain ⟨M, hM_lt, hM_gt⟩ : ∃ M : ℝ, subbotinPhi a M < 1 ∧ δ₁ < M :=
    ((tendsto_subbotinPhi_atTop ha0 ha2).eventually (Iio_mem_nhds one_pos)).and
      (eventually_gt_atTop δ₁) |>.exists
  obtain ⟨u₂, hu₂_mem, hu₂_gt⟩ : ∃ u₂ ∈ Set.Icc δ₁ M, 1 < subbotinD a u₂ := by
    by_contra hno
    push Not at hno
    have hdiff : DifferentiableOn ℝ (subbotinPhi a) (interior (Set.Icc δ₁ M)) := by
      intro u hu
      rw [interior_Icc] at hu
      exact (hasDerivAt_subbotinPhi ha0
        (hδ₁_pos.trans hu.1)).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn (subbotinPhi a) (Set.Icc δ₁ M) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc δ₁ M)
        (hcontPhi.mono fun u hu ↦ hδ₁_pos.le.trans hu.1) hdiff fun u hu ↦ ?_
      rw [interior_Icc] at hu
      have hu_pos : 0 < u := hδ₁_pos.trans hu.1
      rw [(hasDerivAt_subbotinPhi ha0 hu_pos).deriv]
      have hPhi_pos : 0 < subbotinPhi a u :=
        mul_pos (Real.exp_pos u) (one_sub_regularizedGamma_sq_pos a u)
      exact mul_nonneg hPhi_pos.le (sub_nonneg.mpr (hno u ⟨hu.1.le, hu.2.le⟩))
    have hle := hmono ⟨le_rfl, hM_gt.le⟩ ⟨hM_gt.le, le_rfl⟩ hM_gt.le
    linarith
  let S : Set ℝ := {u : ℝ | δ₁ ≤ u ∧ 1 ≤ subbotinD a u}
  have hS_ne : S.Nonempty := ⟨u₂, hu₂_mem.1, hu₂_gt.le⟩
  have hS_bdd : BddBelow S := ⟨δ₁, fun u hu ↦ hu.1⟩
  have hS_closed : IsClosed S := isClosed_Ici_inter_le hδ₁_pos hcontD
  let u_star : ℝ := sInf S
  have hu_star_mem : u_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hu_star_pos : 0 < u_star := hδ₁_pos.trans_le hu_star_mem.1
  have hD_lt_left : ∀ u ∈ Set.Ioo 0 u_star, subbotinD a u < 1 := by
    intro u ⟨hu0, hu_lt⟩
    by_cases huδ : u < δ₁
    · exact hδ₁_lt u ⟨hu0, huδ⟩
    · have hu_not : u ∉ S := notMem_of_lt_csInf hu_lt hS_bdd
      simp only [S, Set.mem_ofPred_eq, not_and, not_le] at hu_not
      exact hu_not (not_lt.mp huδ)
  have hu_star_eq : subbotinD a u_star = 1 := by
    refine le_antisymm ?_ hu_star_mem.2
    have hlim : Tendsto (subbotinD a) (𝓝[<] u_star) (𝓝 (subbotinD a u_star)) :=
      (hcontD u_star hu_star_pos).continuousAt (Ioi_mem_nhds hu_star_pos) |>.tendsto.mono_left
        nhdsWithin_le_nhds
    have hev : ∀ᶠ u : ℝ in 𝓝[<] u_star, subbotinD a u ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_gt_nhds hu_star_pos).filter_mono nhdsWithin_le_nhds] with u hu1 hu2
      exact (hD_lt_left u ⟨hu2, hu1⟩).le
    exact le_of_tendsto hlim hev
  have hu_star_lt_u₀ : u_star < u₀ := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
    · obtain ⟨δ, hδ_pos, _, _, h_right⟩ :=
        subbotinD_lt_one_near_u0 ha0 hu₀_pos hu₀_eq hu_star_eq
      exact subbotin_no_upcrossing_above_u0 ha0 hu₀_pos hu₀_eq le_rfl ⟨δ, hδ_pos, h_right⟩
    · have hderiv_neg : deriv (subbotinD a) u_star < 0 := by
        rw [(hasDerivAt_subbotinD ha0 hu_star_pos).deriv, hu_star_eq]
        have hR_lt : subbotinR a u_star < 1 - a := by
          rw [← hu₀_eq]
          exact strictAntiOn_subbotinR ha0 hu₀_pos hu_star_pos hlt
        rw [one_mul, sub_self, zero_add]
        exact div_neg_of_neg_of_pos (sub_neg.mpr hR_lt) hu_star_pos
      rw [(hasDerivAt_subbotinD ha0 hu_star_pos).deriv] at hderiv_neg
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_subbotinD ha0 hu_star_pos)
      have hev_slope : ∀ᶠ t : ℝ in 𝓝[≠] 0,
          t⁻¹ * (subbotinD a (u_star + t) - subbotinD a u_star) < 0 := by
        simpa only [smul_eq_mul] using hslope.eventually (Iio_mem_nhds hderiv_neg)
      have hev_gt : ∀ᶠ t : ℝ in 𝓝[<] 0, -u_star < t :=
        (eventually_gt_nhds (neg_neg_of_pos hu_star_pos)).filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ht_slope, ht_gt, ht_neg⟩ :=
        ((hev_slope.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)).and
          (hev_gt.and self_mem_nhdsWithin)).exists
      have hgt : subbotinD a u_star < subbotinD a (u_star + t) := by
        have hpos : 0 < subbotinD a (u_star + t) - subbotinD a u_star :=
          (mul_neg_iff.mp ht_slope).resolve_left (fun h ↦ by linarith [inv_neg''.mpr ht_neg]) |>.2
        linarith
      have hlt_left := hD_lt_left (u_star + t) ⟨by linarith, by linarith⟩
      linarith
  have hR_gt : 1 - a < subbotinR a u_star := by
    rw [← hu₀_eq]
    exact strictAntiOn_subbotinR ha0 hu_star_pos hu₀_pos hu_star_lt_u₀
  have hD_gt_right : ∀ u ∈ Set.Ioi u_star, 1 < subbotinD a u := by
    have hderiv_pos : 0 < deriv (subbotinD a) u_star := by
      rw [(hasDerivAt_subbotinD ha0 hu_star_pos).deriv, hu_star_eq, one_mul, sub_self, zero_add]
      exact div_pos (sub_pos.mpr hR_gt) hu_star_pos
    rw [(hasDerivAt_subbotinD ha0 hu_star_pos).deriv] at hderiv_pos
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_subbotinD ha0 hu_star_pos)
    have hev_slope : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 < t⁻¹ * (subbotinD a (u_star + t) - subbotinD a u_star) := by
      have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0,
          0 < t⁻¹ * (subbotinD a (u_star + t) - subbotinD a u_star) := by
        simpa only [smul_eq_mul] using hslope.eventually (Ioi_mem_nhds hderiv_pos)
      exact h1.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_slope
    obtain ⟨η, hη_pos, hη⟩ := hev_slope
    have h_right_near : ∀ u ∈ Set.Ioo u_star (u_star + η), 1 < subbotinD a u := by
      intro u hu
      have ht_pos : 0 < u - u_star := sub_pos.mpr hu.1
      have hdist : dist (u - u_star) 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        linarith [hu.2]
      have hpos : 0 < (u - u_star)⁻¹ * (subbotinD a u - subbotinD a u_star) := by
        simpa only [add_sub_cancel] using hη hdist ht_pos
      have hsub : 0 < subbotinD a u - subbotinD a u_star :=
        (mul_pos_iff.mp hpos).resolve_right (fun h ↦ by linarith [inv_pos.mpr ht_pos]) |>.2
      linarith
    intro u (hu_gt : u_star < u)
    by_contra hle
    push Not at hle
    let W : Set ℝ := {v : ℝ | u_star + η ≤ v ∧ subbotinD a v ≤ 1}
    have hu_mem : u ∈ W := by
      refine ⟨?_, hle⟩
      by_contra hlt
      exact absurd hle (not_le.mpr (h_right_near u ⟨hu_gt, not_le.mp hlt⟩))
    have hW_ne : W.Nonempty := ⟨u, hu_mem⟩
    have hW_bdd : BddBelow W := ⟨u_star + η, fun v hv ↦ hv.1⟩
    have hW_closed : IsClosed W := isClosed_Ici_inter_ge (by linarith) hcontD
    let w₁ : ℝ := sInf W
    have hw₁_mem : w₁ ∈ W := hW_closed.csInf_mem hW_ne hW_bdd
    have hu_star_w₁ : u_star < w₁ := by linarith [hw₁_mem.1]
    have hw₁_pos : 0 < w₁ := hu_star_pos.trans hu_star_w₁
    have hmid : ∀ v ∈ Set.Ioo u_star w₁, 1 < subbotinD a v := by
      intro v ⟨huv, hvw₁⟩
      by_cases hvη : v < u_star + η
      · exact h_right_near v ⟨huv, hvη⟩
      · have hnot : v ∉ W := notMem_of_lt_csInf hvw₁ hW_bdd
        simp only [W, Set.mem_ofPred_eq, not_and, not_le] at hnot
        exact hnot (not_lt.mp hvη)
    have hw₁_eq : subbotinD a w₁ = 1 := by
      refine le_antisymm hw₁_mem.2 ?_
      have hcont_at : ContinuousAt (subbotinD a) w₁ :=
        (hcontD w₁ hw₁_pos).continuousAt (Ioi_mem_nhds hw₁_pos)
      have hlim : Tendsto (subbotinD a) (𝓝[<] w₁) (𝓝 (subbotinD a w₁)) :=
        hcont_at.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ v : ℝ in 𝓝[<] w₁, 1 ≤ subbotinD a v := by
        filter_upwards [self_mem_nhdsWithin,
          (eventually_gt_nhds hu_star_w₁).filter_mono nhdsWithin_le_nhds] with v hv1 hv2
        exact (hmid v ⟨hv2, hv1⟩).le
      exact ge_of_tendsto hlim hev
    rcases lt_trichotomy w₁ u₀ with hw₁_lt | hw₁_eq_u₀ | hw₁_gt
    · have hderiv_pos' : 0 < deriv (subbotinD a) w₁ := by
        rw [(hasDerivAt_subbotinD ha0 hw₁_pos).deriv, hw₁_eq, one_mul, sub_self, zero_add]
        have hR_gt' : 1 - a < subbotinR a w₁ := by
          rw [← hu₀_eq]
          exact strictAntiOn_subbotinR ha0 hw₁_pos hu₀_pos hw₁_lt
        exact div_pos (sub_pos.mpr hR_gt') hw₁_pos
      rw [(hasDerivAt_subbotinD ha0 hw₁_pos).deriv] at hderiv_pos'
      have hslope' := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_subbotinD ha0 hw₁_pos)
      have hev_slope' : ∀ᶠ t : ℝ in 𝓝[≠] 0,
          0 < t⁻¹ * (subbotinD a (w₁ + t) - subbotinD a w₁) := by
        simpa only [smul_eq_mul] using hslope'.eventually (Ioi_mem_nhds hderiv_pos')
      have hev_gt' : ∀ᶠ t : ℝ in 𝓝[<] 0, u_star - w₁ < t :=
        (eventually_gt_nhds (sub_neg.mpr hu_star_w₁)).filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ht_slope, ht_gt, ht_neg⟩ :=
        ((hev_slope'.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)).and
          (hev_gt'.and self_mem_nhdsWithin)).exists
      have hlt_sub : subbotinD a (w₁ + t) < subbotinD a w₁ := by
        have hneg : subbotinD a (w₁ + t) - subbotinD a w₁ < 0 :=
          (mul_pos_iff.mp ht_slope).resolve_left (fun h ↦ by linarith [inv_neg''.mpr ht_neg]) |>.2
        linarith
      have hgt_mid := hmid (w₁ + t) ⟨by linarith, by linarith⟩
      linarith
    · rw [hw₁_eq_u₀] at hw₁_eq
      obtain ⟨δ, hδ_pos, _, h_left, _⟩ :=
        subbotinD_lt_one_near_u0 ha0 hu₀_pos hu₀_eq hw₁_eq
      let v := max (u_star + (u₀ - u_star) / 2) (u₀ - δ / 2)
      have hv_mid : v ∈ Set.Ioo u_star u₀ :=
        ⟨by linarith [le_max_left (u_star + (u₀ - u_star) / 2) (u₀ - δ / 2)],
          max_lt (by linarith) (by linarith)⟩
      have hv_left : v ∈ Set.Ioo (u₀ - δ) u₀ :=
        ⟨by linarith [le_max_right (u_star + (u₀ - u_star) / 2) (u₀ - δ / 2)], hv_mid.2⟩
      rw [← hw₁_eq_u₀] at hv_mid
      linarith [hmid v hv_mid, h_left v hv_left]
    · have hderiv_neg' : deriv (subbotinD a) w₁ < 0 := by
        rw [(hasDerivAt_subbotinD ha0 hw₁_pos).deriv, hw₁_eq, one_mul, sub_self, zero_add]
        have hR_lt' : subbotinR a w₁ < 1 - a := by
          rw [← hu₀_eq]
          exact strictAntiOn_subbotinR ha0 hu₀_pos hw₁_pos hw₁_gt
        exact div_neg_of_neg_of_pos (sub_neg.mpr hR_lt') hw₁_pos
      rw [(hasDerivAt_subbotinD ha0 hw₁_pos).deriv] at hderiv_neg'
      have hslope' := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_subbotinD ha0 hw₁_pos)
      have hev_slope' : ∀ᶠ t : ℝ in 𝓝[>] 0,
          t⁻¹ * (subbotinD a (w₁ + t) - subbotinD a w₁) < 0 := by
        have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0,
            t⁻¹ * (subbotinD a (w₁ + t) - subbotinD a w₁) < 0 := by
          simpa only [smul_eq_mul] using hslope'.eventually (Iio_mem_nhds hderiv_neg')
        exact h1.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_slope'
      obtain ⟨ε, hε_pos, hε⟩ := hev_slope'
      have h_right' : ∀ v ∈ Set.Ioo w₁ (w₁ + ε), subbotinD a v < 1 := by
        intro v hv
        have ht_pos : 0 < v - w₁ := sub_pos.mpr hv.1
        have hdist : dist (v - w₁) 0 < ε := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          linarith [hv.2]
        have hneg : (v - w₁)⁻¹ * (subbotinD a v - subbotinD a w₁) < 0 := by
          simpa only [add_sub_cancel] using hε hdist ht_pos
        have hsub : subbotinD a v - subbotinD a w₁ < 0 :=
          (mul_neg_iff.mp hneg).resolve_right (fun h ↦ by linarith [inv_pos.mpr ht_pos]) |>.2
        linarith
      exact subbotin_no_upcrossing_above_u0 ha0 hu₀_pos hu₀_eq hw₁_gt.le ⟨ε, hε_pos, h_right'⟩
  have h_unique : ∀ u : ℝ, 0 < u → subbotinD a u = 1 → u = u_star := by
    intro u hu_pos hu_eq
    rcases lt_trichotomy u u_star with hlt | rfl | hgt
    · exact absurd hu_eq (hD_lt_left u ⟨hu_pos, hlt⟩).ne
    · rfl
    · exact absurd hu_eq (hD_gt_right u hgt).ne'
  have hPhi_inc : StrictMonoOn (subbotinPhi a) (Set.Icc 0 u_star) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u_star)
      (hcontPhi.mono fun u hu ↦ hu.1) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_subbotinPhi ha0 hu.1).deriv]
    have hPhi_pos : 0 < subbotinPhi a u :=
      mul_pos (Real.exp_pos u) (one_sub_regularizedGamma_sq_pos a u)
    exact mul_pos hPhi_pos (sub_pos.mpr (hD_lt_left u hu))
  have hPhi_dec : StrictAntiOn (subbotinPhi a) (Set.Ici u_star) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici u_star)
      (hcontPhi.mono fun u hu ↦ hu_star_pos.le.trans hu) fun u hu ↦ ?_
    rw [interior_Ici, mem_Ioi] at hu
    have hu_pos : 0 < u := hu_star_pos.trans hu
    rw [(hasDerivAt_subbotinPhi ha0 hu_pos).deriv]
    have hPhi_pos : 0 < subbotinPhi a u :=
      mul_pos (Real.exp_pos u) (one_sub_regularizedGamma_sq_pos a u)
    exact mul_neg_of_pos_of_neg hPhi_pos (sub_neg.mpr (hD_gt_right u hu))
  exact ⟨u_star, hu_star_pos, hu_star_eq, hR_gt, h_unique, hPhi_inc, hPhi_dec⟩

/-- Existence and uniqueness of the positive critical parameter `u_β > 0` for `1 < β < 2`. -/
theorem subbotin_existsUnique_critical {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    ∃! u : ℝ, 0 < u ∧
      2 * TauCeti.regularizedGamma (1 / β) u *
          (u ^ (1 / β - 1) * Real.exp (-u) / Real.Gamma (1 / β)) =
        1 - TauCeti.regularizedGamma (1 / β) u ^ 2 := by
  have ha1 : 1 / 2 < 1 / β := (one_div_lt_one_div (by norm_num) (by linarith : 0 < β)).mpr hβ2
  have ha2 : 1 / β < 1 := (div_lt_one (by linarith : 0 < β)).mpr hβ1
  obtain ⟨u_star, hu_star_pos, hu_star_eq, _, h_unique, _, _⟩ :=
    subbotin_critical_and_phi_mono ha1 ha2
  have heq_iff : ∀ u : ℝ, 0 < u →
      (2 * TauCeti.regularizedGamma (1 / β) u *
          (u ^ (1 / β - 1) * Real.exp (-u) / Real.Gamma (1 / β)) =
        1 - TauCeti.regularizedGamma (1 / β) u ^ 2 ↔ subbotinD (1 / β) u = 1) := by
    intro u hu
    have hden : 1 - TauCeti.regularizedGamma (1 / β) u ^ 2 ≠ 0 :=
      (one_sub_regularizedGamma_sq_pos (1 / β) u).ne'
    dsimp only [subbotinD]
    rw [div_eq_one_iff_eq hden]
  exact ⟨u_star, ⟨hu_star_pos, (heq_iff u_star hu_star_pos).mpr hu_star_eq⟩,
    fun u ⟨hu_pos, hu_eq⟩ ↦ h_unique u hu_pos ((heq_iff u hu_pos).mp hu_eq)⟩

/-- The unique positive critical parameter `u_β > 0` for `1 < β < 2`. -/
def subbotinCriticalParam (β : ℝ) : ℝ :=
  if h : 1 < β ∧ β < 2 then Classical.choose (subbotin_existsUnique_critical h.1 h.2).exists else 0

/-- Definitional equation for `subbotinCriticalParam`. -/
theorem subbotinCriticalParam_def (β : ℝ) :
    subbotinCriticalParam β =
      if h : 1 < β ∧ β < 2 then
        Classical.choose (subbotin_existsUnique_critical h.1 h.2).exists
      else 0 := rfl

/-- Positivity `0 < subbotinCriticalParam β` for `1 < β < 2`. -/
theorem subbotinCriticalParam_pos {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    0 < subbotinCriticalParam β := by
  rw [subbotinCriticalParam_def]
  split_ifs with h
  · exact (Classical.choose_spec (subbotin_existsUnique_critical h.1 h.2).exists).1
  · exact absurd ⟨hβ1, hβ2⟩ h

/-- Defining equation satisfied by `subbotinCriticalParam β` for `1 < β < 2`. -/
theorem subbotinCriticalParam_spec {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    2 * TauCeti.regularizedGamma (1 / β) (subbotinCriticalParam β) *
        (subbotinCriticalParam β ^ (1 / β - 1) *
          Real.exp (-subbotinCriticalParam β) / Real.Gamma (1 / β)) =
      1 - TauCeti.regularizedGamma (1 / β) (subbotinCriticalParam β) ^ 2 := by
  rw [subbotinCriticalParam_def]
  split_ifs with h
  · exact (Classical.choose_spec (subbotin_existsUnique_critical h.1 h.2).exists).2
  · exact absurd ⟨hβ1, hβ2⟩ h

/-- Uniqueness characterization of `subbotinCriticalParam β` for `1 < β < 2`. -/
theorem subbotinCriticalParam_unique {β u : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) (hu : 0 < u)
    (heq : 2 * TauCeti.regularizedGamma (1 / β) u *
        (u ^ (1 / β - 1) * Real.exp (-u) / Real.Gamma (1 / β)) =
      1 - TauCeti.regularizedGamma (1 / β) u ^ 2) :
    u = subbotinCriticalParam β := by
  obtain ⟨u_star, _, h_uniq⟩ := subbotin_existsUnique_critical hβ1 hβ2
  exact (h_uniq u ⟨hu, heq⟩).trans
    (h_uniq (subbotinCriticalParam β)
      ⟨subbotinCriticalParam_pos hβ1 hβ2, subbotinCriticalParam_spec hβ1 hβ2⟩).symm

/-- Lower bound `1 - 1 / β < subbotinR (1 / β) (subbotinCriticalParam β)` (i.e.
`subbotinCriticalParam β < u₀(1 / β)`) for `1 < β < 2`. -/
theorem one_sub_inv_lt_subbotinCriticalParam_ratio {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    1 - 1 / β <
      subbotinCriticalParam β ^ (1 / β) * Real.exp (-subbotinCriticalParam β) /
        TauCeti.lowerIncompleteGamma (1 / β) (subbotinCriticalParam β) := by
  have ha1 : 1 / 2 < 1 / β := (one_div_lt_one_div (by norm_num) (by linarith : 0 < β)).mpr hβ2
  have ha2 : 1 / β < 1 := (div_lt_one (by linarith : 0 < β)).mpr hβ1
  obtain ⟨u_star, hu_star_pos, hu_star_eq, hR_gt, _, _, _⟩ :=
    subbotin_critical_and_phi_mono ha1 ha2
  have hden : 1 - TauCeti.regularizedGamma (1 / β) u_star ^ 2 ≠ 0 :=
    (one_sub_regularizedGamma_sq_pos (1 / β) u_star).ne'
  have hu_eq : subbotinCriticalParam β = u_star := by
    refine (subbotinCriticalParam_unique hβ1 hβ2 hu_star_pos ?_).symm
    dsimp only [subbotinD] at hu_star_eq
    rwa [div_eq_one_iff_eq hden] at hu_star_eq
  rw [hu_eq]
  exact hR_gt

/-- Off-center global maximizer location `x_{β, lam} = (u_β / lam) ^ (1 / β)` for `1 < β < 2`. -/
def subbotinMaxLoc (β lam : ℝ) : ℝ :=
  (subbotinCriticalParam β / lam) ^ (1 / β)

/-- Definitional equation for `subbotinMaxLoc`. -/
theorem subbotinMaxLoc_def (β lam : ℝ) :
    subbotinMaxLoc β lam = (subbotinCriticalParam β / lam) ^ (1 / β) := rfl

/-- Pointwise evaluation of `subbotinMaxLoc`. -/
@[simp, grind =] theorem subbotinMaxLoc_apply (β lam : ℝ) :
    subbotinMaxLoc β lam = (subbotinCriticalParam β / lam) ^ (1 / β) := rfl

/-- Positivity `0 < subbotinMaxLoc β lam` for `1 < β < 2` and `lam > 0`. -/
theorem subbotinMaxLoc_pos {β lam : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) (hlam : 0 < lam) :
    0 < subbotinMaxLoc β lam := by
  rw [subbotinMaxLoc_apply]
  exact Real.rpow_pos_of_pos (div_pos (subbotinCriticalParam_pos hβ1 hβ2) hlam) _

/-- Global maximization and exact two-point characterization `± x_{β, lam}` of the Subbotin
Kolmogorov envelope in the sub-Gaussian regime `1 < β < 2`. -/
theorem subbotin_below_two_maximizers {β lam : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) (hlam : 0 < lam) :
    (∀ x : ℝ, symmetricPotentialEnvelope (subbotinPotential β lam) x ≤
      symmetricPotentialEnvelope (subbotinPotential β lam) (subbotinMaxLoc β lam)) ∧
    (∀ x : ℝ, symmetricPotentialEnvelope (subbotinPotential β lam) x =
      symmetricPotentialEnvelope (subbotinPotential β lam) (subbotinMaxLoc β lam) ↔
        x = subbotinMaxLoc β lam ∨ x = -subbotinMaxLoc β lam) := by
  have hβ_pos : 0 < β := by linarith
  have ha1 : 1 / 2 < 1 / β := (one_div_lt_one_div (by norm_num) hβ_pos).mpr hβ2
  have ha2 : 1 / β < 1 := (div_lt_one hβ_pos).mpr hβ1
  have ha0 : 0 < 1 / β := by linarith
  obtain ⟨u_star, hu_star_pos, hu_star_eq, _, _, hPhi_inc, hPhi_dec⟩ :=
    subbotin_critical_and_phi_mono ha1 ha2
  have hden : 1 - TauCeti.regularizedGamma (1 / β) u_star ^ 2 ≠ 0 :=
    (one_sub_regularizedGamma_sq_pos (1 / β) u_star).ne'
  have hu_eq_crit : subbotinCriticalParam β = u_star := by
    refine (subbotinCriticalParam_unique hβ1 hβ2 hu_star_pos ?_).symm
    dsimp only [subbotinD] at hu_star_eq
    rwa [div_eq_one_iff_eq hden] at hu_star_eq
  let x_β := subbotinMaxLoc β lam
  have hx_β_pos : 0 < x_β := subbotinMaxLoc_pos hβ1 hβ2 hlam
  have hux_β : lam * |x_β| ^ β = u_star := by
    dsimp only [x_β]
    rw [abs_of_pos (subbotinMaxLoc_pos hβ1 hβ2 hlam), subbotinMaxLoc_apply,
      ← Real.rpow_mul (div_pos (subbotinCriticalParam_pos hβ1 hβ2) hlam).le,
      one_div_mul_cancel hβ_pos.ne', Real.rpow_one, mul_div_cancel₀ _ hlam.ne', hu_eq_crit]
  have hPhi_max : ∀ u : ℝ, 0 ≤ u → subbotinPhi (1 / β) u ≤ subbotinPhi (1 / β) u_star := by
    intro u hu
    rcases le_total u u_star with hle | hge
    · exact hPhi_inc.monotoneOn ⟨hu, hle⟩ ⟨hu_star_pos.le, le_rfl⟩ hle
    · exact hPhi_dec.antitoneOn le_rfl hge hge
  have hPhi_eq_iff : ∀ u : ℝ, 0 ≤ u →
      (subbotinPhi (1 / β) u = subbotinPhi (1 / β) u_star ↔ u = u_star) := by
    intro u hu
    refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
    rcases lt_trichotomy u u_star with hlt | rfl | hgt
    · exact absurd heq (hPhi_inc ⟨hu, hlt.le⟩ ⟨hu_star_pos.le, le_rfl⟩ hlt).ne
    · rfl
    · exact absurd heq (hPhi_dec le_rfl hgt.le hgt).ne
  have hpref_pos : 0 < Real.Gamma (1 / β) / (2 * β * lam ^ (1 / β)) := by
    have hΓ := Real.Gamma_pos_of_pos ha0
    have hlam_a := Real.rpow_pos_of_pos hlam (1 / β)
    positivity
  have henv_eq : ∀ x : ℝ, symmetricPotentialEnvelope (subbotinPotential β lam) x =
      Real.Gamma (1 / β) / (2 * β * lam ^ (1 / β)) * subbotinPhi (1 / β) (lam * |x| ^ β) :=
    fun x ↦ subbotin_symmetricPotentialEnvelope_eq hβ_pos hlam x
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [henv_eq x, henv_eq x_β, hux_β]
    exact mul_le_mul_of_nonneg_left
      (hPhi_max _ (mul_nonneg hlam.le (Real.rpow_nonneg (abs_nonneg x) β))) hpref_pos.le
  · rw [henv_eq x, henv_eq x_β, hux_β, mul_right_inj' hpref_pos.ne',
      hPhi_eq_iff _ (mul_nonneg hlam.le (Real.rpow_nonneg (abs_nonneg x) β))]
    have h1 : lam * |x| ^ β = u_star ↔ |x| ^ β = |x_β| ^ β := by
      rw [← hux_β]
      exact mul_right_inj' hlam.ne'
    have h2 : |x| ^ β = |x_β| ^ β ↔ |x| = x_β := by
      rw [abs_of_pos hx_β_pos]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
      rcases lt_trichotomy |x| x_β with hlt | heq | hgt
      · exact absurd h (Real.rpow_lt_rpow (abs_nonneg x) hlt hβ_pos).ne
      · exact heq
      · exact absurd h (Real.rpow_lt_rpow hx_β_pos.le hgt hβ_pos).ne'
    rw [h1, h2, abs_eq hx_β_pos.le]

/-- First closed-form expression for the Kolmogorov factor `C_K(β, lam)` for `1 < β < 2`. -/
theorem subbotin_below_two_kolmogorovFactor {β lam : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    (hlam : 0 < lam) :
    symmetricPotentialKolmogorovFactor (subbotinPotential β lam) =
      (Real.Gamma (1 / β) / (2 * β * lam ^ (1 / β))) *
        Real.exp (subbotinCriticalParam β) *
        (1 - TauCeti.regularizedGamma (1 / β) (subbotinCriticalParam β) ^ 2) := by
  have hβ_pos : 0 < β := by linarith
  obtain ⟨hmax, _⟩ := subbotin_below_two_maximizers hβ1 hβ2 hlam
  have hsup : symmetricPotentialKolmogorovFactor (subbotinPotential β lam) =
      symmetricPotentialEnvelope (subbotinPotential β lam) (subbotinMaxLoc β lam) := by
    rw [symmetricPotentialKolmogorovFactor_def]
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
      (le_csSup ⟨symmetricPotentialEnvelope (subbotinPotential β lam) (subbotinMaxLoc β lam),
        fun _ ⟨x, hx⟩ ↦ hx ▸ hmax x⟩ ⟨subbotinMaxLoc β lam, rfl⟩)
    rintro _ ⟨x, rfl⟩
    exact hmax x
  have hu_pos : 0 < subbotinCriticalParam β := subbotinCriticalParam_pos hβ1 hβ2
  have hux : lam * |subbotinMaxLoc β lam| ^ β = subbotinCriticalParam β := by
    rw [abs_of_pos (subbotinMaxLoc_pos hβ1 hβ2 hlam), subbotinMaxLoc_apply,
      ← Real.rpow_mul (div_pos hu_pos hlam).le, one_div_mul_cancel hβ_pos.ne',
      Real.rpow_one, mul_div_cancel₀ _ hlam.ne']
  rw [hsup, subbotin_symmetricPotentialEnvelope_eq hβ_pos hlam (subbotinMaxLoc β lam), hux]
  ring

/-- Second closed-form expression for the Kolmogorov factor `C_K(β, lam)` for `1 < β < 2`. -/
theorem subbotin_below_two_kolmogorovFactor_alt {β lam : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    (hlam : 0 < lam) :
    symmetricPotentialKolmogorovFactor (subbotinPotential β lam) =
      TauCeti.regularizedGamma (1 / β) (subbotinCriticalParam β) *
        subbotinCriticalParam β ^ (1 / β - 1) / (β * lam ^ (1 / β)) := by
  have hβ_pos : 0 < β := by linarith
  have ha0 : 0 < 1 / β := one_div_pos.mpr hβ_pos
  have hΓ : Real.Gamma (1 / β) ≠ 0 := (Real.Gamma_pos_of_pos ha0).ne'
  have hlam_a : lam ^ (1 / β) ≠ 0 := (Real.rpow_pos_of_pos hlam (1 / β)).ne'
  rw [subbotin_below_two_kolmogorovFactor hβ1 hβ2 hlam, ← subbotinCriticalParam_spec hβ1 hβ2]
  set u := subbotinCriticalParam β
  rw [Real.exp_neg]
  field_simp [hβ_pos.ne', hlam_a, hΓ, Real.exp_ne_zero u]

/-- Strict inequality `(4 * p_{β, lam}(0))⁻¹ < C_K(β, lam)` for `1 < β < 2` and `lam > 0`. -/
theorem inv_four_mul_pdf_zero_lt_subbotin_kolmogorovFactor {β lam : ℝ} (hβ1 : 1 < β)
    (hβ2 : β < 2) (hlam : 0 < lam) :
    (4 * symmetricPotentialPDF (subbotinPotential β lam) 0)⁻¹ <
      symmetricPotentialKolmogorovFactor (subbotinPotential β lam) := by
  have hβ_pos : 0 < β := by linarith
  have hInt := integrable_exp_neg_subbotinPotential hβ_pos hlam
  have hEven := subbotinPotential_even β lam
  have henv0 : (4 * symmetricPotentialPDF (subbotinPotential β lam) 0)⁻¹ =
      symmetricPotentialEnvelope (subbotinPotential β lam) 0 := by
    rw [symmetricPotentialEnvelope_apply, symmetricPotentialCDF_zero hEven hInt]
    have hp0 : symmetricPotentialPDF (subbotinPotential β lam) 0 ≠ 0 :=
      (symmetricPotentialPDF_pos hInt 0).ne'
    field_simp [hp0]
    ring
  obtain ⟨hmax, heq_iff⟩ := subbotin_below_two_maximizers hβ1 hβ2 hlam
  have hsup : symmetricPotentialKolmogorovFactor (subbotinPotential β lam) =
      symmetricPotentialEnvelope (subbotinPotential β lam) (subbotinMaxLoc β lam) := by
    rw [symmetricPotentialKolmogorovFactor_def]
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
      (le_csSup ⟨symmetricPotentialEnvelope (subbotinPotential β lam) (subbotinMaxLoc β lam),
        fun _ ⟨x, hx⟩ ↦ hx ▸ hmax x⟩ ⟨subbotinMaxLoc β lam, rfl⟩)
    rintro _ ⟨x, rfl⟩
    exact hmax x
  have hx_pos : 0 < subbotinMaxLoc β lam := subbotinMaxLoc_pos hβ1 hβ2 hlam
  have hne : symmetricPotentialEnvelope (subbotinPotential β lam) 0 ≠
      symmetricPotentialEnvelope (subbotinPotential β lam) (subbotinMaxLoc β lam) := by
    intro h
    rw [heq_iff 0] at h
    rcases h with h1 | h2 <;> linarith
  rw [henv0, hsup]
  exact lt_of_le_of_ne (hmax 0) hne

/-- Monotonicity bound `subbotinD (1 / β) u ≤ 1` for `0 < u ≤ subbotinCriticalParam β`
(`1 < β < 2`). -/
theorem subbotinD_le_one_of_le_critical {β u : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    (hu0 : 0 < u) (hu : u ≤ subbotinCriticalParam β) :
    subbotinD (1 / β) u ≤ 1 := by
  have hβ_pos : 0 < β := by linarith
  have ha1 : 1 / 2 < 1 / β := (one_div_lt_one_div (by norm_num) hβ_pos).mpr hβ2
  have ha2 : 1 / β < 1 := (div_lt_one hβ_pos).mpr hβ1
  have ha0 : 0 < 1 / β := by linarith
  obtain ⟨u_star, hu_star_pos, hu_star_eq, _, _, hPhi_inc, _⟩ :=
    subbotin_critical_and_phi_mono ha1 ha2
  have hden : 1 - TauCeti.regularizedGamma (1 / β) u_star ^ 2 ≠ 0 :=
    (one_sub_regularizedGamma_sq_pos (1 / β) u_star).ne'
  have hu_eq : subbotinCriticalParam β = u_star := by
    refine (subbotinCriticalParam_unique hβ1 hβ2 hu_star_pos ?_).symm
    dsimp only [subbotinD] at hu_star_eq
    rwa [div_eq_one_iff_eq hden] at hu_star_eq
  rw [hu_eq] at hu
  by_contra hgt
  push Not at hgt
  have hderiv_neg : deriv (subbotinPhi (1 / β)) u < 0 := by
    rw [(hasDerivAt_subbotinPhi ha0 hu0).deriv]
    exact mul_neg_of_pos_of_neg
      (mul_pos (Real.exp_pos u) (one_sub_regularizedGamma_sq_pos (1 / β) u)) (by linarith)
  rw [(hasDerivAt_subbotinPhi ha0 hu0).deriv] at hderiv_neg
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_subbotinPhi ha0 hu0)
  have hev_slope : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      t⁻¹ * (subbotinPhi (1 / β) (u + t) - subbotinPhi (1 / β) u) < 0 := by
    simpa only [smul_eq_mul] using hslope.eventually (Iio_mem_nhds hderiv_neg)
  have hev_gt : ∀ᶠ t : ℝ in 𝓝[<] 0, -u < t :=
    (eventually_gt_nhds (neg_neg_of_pos hu0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht_slope, ht_gt, ht_neg⟩ :=
    ((hev_slope.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)).and
      (hev_gt.and self_mem_nhdsWithin)).exists
  have hlt_phi : subbotinPhi (1 / β) u < subbotinPhi (1 / β) (u + t) := by
    have hpos : 0 < subbotinPhi (1 / β) (u + t) - subbotinPhi (1 / β) u :=
      (mul_neg_iff.mp ht_slope).resolve_left (fun h ↦ by linarith [inv_neg''.mpr ht_neg]) |>.2
    linarith
  have hut_mem : u + t ∈ Set.Icc 0 u_star := ⟨by linarith, by linarith⟩
  have hlt_inc := hPhi_inc hut_mem ⟨hu0.le, hu⟩ (by linarith)
  linarith

end SubGaussianKolmogorov

end Papers.arxiv_2609_25380
