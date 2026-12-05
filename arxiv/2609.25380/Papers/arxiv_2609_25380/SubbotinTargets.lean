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

public import Papers.arxiv_2609_25380.SubbotinFirstOrder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi

/-!
# Subbotin Stein Solution Factors: Endpoint Threshold Transitions (`β = 1`, `β ↑ 2`, `β ↓ 1`)

Formalization under standard Lean axioms of the endpoint threshold transitions (`β = 1`, `β ↑ 2`,
`β ↓ 1`) in Section 8 of Peter Eichelsbacher, *Stein Solution Factors via Mills Ratios: Affine Birth
Rates and Symmetric Potential Distributions* (`arXiv:2609.25380v1`), re-exporting all declarations
from `Papers.«arxiv-2609.25380».SubbotinBase`, `Papers.«arxiv-2609.25380».SubbotinBelowTwo`, and
`Papers.«arxiv-2609.25380».SubbotinFirstOrder`.

## Main declarations

* `Papers.«arxiv-2609.25380».laplace_symmetricPotentialPDF`,
  `Papers.«arxiv-2609.25380».laplace_symmetricPotentialEnvelope_nonneg`,
  `Papers.«arxiv-2609.25380».laplace_symmetricPotentialEnvelope_lt`,
  `Papers.«arxiv-2609.25380».tendsto_laplace_symmetricPotentialEnvelope_atTop`,
  `Papers.«arxiv-2609.25380».laplace_kolmogorovFactor`: Laplace density, envelope, and tail
  supremum `C_K(1, lam) = 1 / lam` at `β = 1`.
* `Papers.«arxiv-2609.25380».tendsto_subbotinCriticalParam_nhdsLT_two`,
  `Papers.«arxiv-2609.25380».tendsto_subbotinMaxLoc_nhdsLT_two`,
  `Papers.«arxiv-2609.25380».tendsto_subbotin_kolmogorovFactor_nhdsLT_two`: convergence
  `u_β → 0`, `x_{β, lam} → 0`, and `C_K(β, lam) → √π / (4 * √lam)` as `β ↑ 2`.
* `Papers.«arxiv-2609.25380».tendsto_subbotinCriticalParam_nhdsGT_one`,
  `Papers.«arxiv-2609.25380».tendsto_subbotinMaxLoc_nhdsGT_one`,
  `Papers.«arxiv-2609.25380».tendsto_subbotin_kolmogorovFactor_nhdsGT_one`: divergence
  `u_β → ∞`, `x_{β, lam} → ∞`, and convergence `C_K(β, lam) → 1 / lam` as `β ↓ 1`.

## Source correspondence

Formalizes Remark `rem:subbotin-thresholds` in Section 8 (`\label{sec:continuous-examples}`) of
`MillsBirthDeath_Symmetric.tex`.

-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Interval Topology

namespace Papers.arxiv_2609_25380

/-! ### 4. Threshold Transitions at `β = 1` and `β = 2` -/

section ThresholdTransitions

/-- Explicit Laplace probability density `p_{1, lam}(x) = (lam / 2) * exp (-lam * |x|)` at
`β = 1` (`lam > 0`). -/
theorem laplace_symmetricPotentialPDF {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    symmetricPotentialPDF (subbotinPotential 1 lam) x = lam / 2 * Real.exp (-lam * |x|) := by
  rw [subbotin_symmetricPotentialPDF_eq zero_lt_one hlam x]
  simp

/-- Explicit Laplace Kolmogorov envelope `H_{1, lam}(x) = lam⁻¹ * (1 - exp (-lam * x) / 2)` for
`x ≥ 0` (`lam > 0`). -/
theorem laplace_symmetricPotentialEnvelope_nonneg {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    symmetricPotentialEnvelope (subbotinPotential 1 lam) x =
      lam⁻¹ * (1 - Real.exp (-lam * x) / 2) := by
  rw [subbotin_symmetricPotentialEnvelope_eq zero_lt_one hlam x, abs_of_nonneg hx, one_div,
    inv_one, Real.rpow_one, Real.rpow_one,
    TauCeti.regularizedGamma_one (mul_nonneg hlam.le hx), Real.Gamma_one, neg_mul, Real.exp_neg]
  field_simp [hlam.ne', Real.exp_ne_zero (lam * x)]
  ring

/-- Strict sub-attainment `H_{1, lam}(x) < lam⁻¹` everywhere on `ℝ` at `β = 1` (`lam > 0`). -/
theorem laplace_symmetricPotentialEnvelope_lt {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    symmetricPotentialEnvelope (subbotinPotential 1 lam) x < lam⁻¹ := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y →
      symmetricPotentialEnvelope (subbotinPotential 1 lam) y < lam⁻¹ := by
    intro y hy
    rw [laplace_symmetricPotentialEnvelope_nonneg hlam hy]
    have hexp_pos : 0 < Real.exp (-lam * y) / 2 := by positivity
    calc
      lam⁻¹ * (1 - Real.exp (-lam * y) / 2)
          < lam⁻¹ * 1 := mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hlam)
      _ = lam⁻¹ := mul_one _
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · rw [← subbotin_symmetricPotentialEnvelope_even 1 lam x]
    exact hnonneg (-x) (neg_nonneg.mpr hx)

/-- Tail limit `H_{1, lam}(x) → lam⁻¹` as `x → +∞` at `β = 1` (`lam > 0`). -/
theorem tendsto_laplace_symmetricPotentialEnvelope_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (symmetricPotentialEnvelope (subbotinPotential 1 lam)) atTop (𝓝 lam⁻¹) := by
  have hlim : Tendsto (fun x : ℝ ↦ lam⁻¹ * (1 - Real.exp (-lam * x) / 2)) atTop (𝓝 lam⁻¹) := by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp ((-lam) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
    have h1 : Tendsto (fun x : ℝ ↦ lam⁻¹ * (1 - Real.exp ((-lam) * x) / 2)) atTop
        (𝓝 (lam⁻¹ * (1 - 0 / 2))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hexp.div_const 2)).const_mul lam⁻¹
    simpa only [neg_mul, zero_div, sub_zero, mul_one] using h1
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (laplace_symmetricPotentialEnvelope_nonneg hlam hx).symm

/-- Exact Laplace Kolmogorov factor `C_K(1, lam) = lam⁻¹` approached in the tail (`lam > 0`). -/
theorem laplace_kolmogorovFactor {lam : ℝ} (hlam : 0 < lam) :
    symmetricPotentialKolmogorovFactor (subbotinPotential 1 lam) = lam⁻¹ := by
  rw [symmetricPotentialKolmogorovFactor_def]
  have hbdd : BddAbove (Set.range (symmetricPotentialEnvelope (subbotinPotential 1 lam))) :=
    ⟨lam⁻¹, fun _ ⟨x, hx⟩ ↦ hx ▸ (laplace_symmetricPotentialEnvelope_lt hlam x).le⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
    (le_of_tendsto (tendsto_laplace_symmetricPotentialEnvelope_atTop hlam)
      (Eventually.of_forall fun x ↦ le_csSup hbdd ⟨x, rfl⟩))
  rintro _ ⟨x, rfl⟩
  exact (laplace_symmetricPotentialEnvelope_lt hlam x).le

private lemma subbotinD_gt_one_near_half {η : ℝ} (hη0 : 0 < η)
    (hη_pi : η ≤ (4 - Real.pi) / 24) :
    ∀ᶠ β : ℝ in 𝓝[<] 2, (1 : ℝ) < β ∧ 1 < subbotinD (1 / β) η := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hη1 : η < 1 := by linarith
  have h1η : 0 ≤ 1 - η := by linarith
  have hη2_lt : η ^ 2 < η := by nlinarith
  have hη3_lt : η ^ 3 < η := by nlinarith
  have hη3_pos : 0 < η ^ 3 := pow_pos hη0 3
  have hlim : Tendsto (fun β : ℝ ↦ 4 * (1 - η) ^ 3 * η ^ (4 * (1 / β) - 2) /
      Real.Gamma (1 / β) ^ 2) (𝓝[<] 2) (𝓝 (4 * (1 - η) ^ 3 / Real.pi)) := by
    have hΓ_cont : ContinuousAt Real.Gamma (1 / 2 : ℝ) :=
      (Real.differentiableAt_Gamma fun m h ↦ by linarith).continuousAt
    have hcont : ContinuousAt (fun β : ℝ ↦
        4 * (1 - η) ^ 3 * η ^ (4 * (1 / β) - 2) / Real.Gamma (1 / β) ^ 2) 2 :=
      (continuousAt_const.mul (continuousAt_const.rpow
        ((continuousAt_const.mul (continuousAt_const.div continuousAt_id (by norm_num))).sub
          continuousAt_const) (Or.inl hη0.ne'))).div
        ((hΓ_cont.comp (continuousAt_const.div continuousAt_id (by norm_num))).pow 2)
        (by rw [Real.Gamma_one_half_eq]; positivity)
    have hval : 4 * (1 - η) ^ 3 * η ^ (4 * (1 / (2 : ℝ)) - 2) /
        Real.Gamma (1 / (2 : ℝ)) ^ 2 = 4 * (1 - η) ^ 3 / Real.pi := by
      rw [show (4 : ℝ) * (1 / (2 : ℝ)) - 2 = 0 by norm_num, Real.rpow_zero,
        Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]
      ring
    have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 2))
    rwa [hval] at h1
  have hlim_gt : 1 < 4 * (1 - η) ^ 3 / Real.pi := by
    rw [one_lt_div Real.pi_pos]
    have hcube : 1 - 3 * η ≤ (1 - η) ^ 3 := by nlinarith
    linarith
  have hev1 : ∀ᶠ β : ℝ in 𝓝[<] 2, (1 : ℝ) < β :=
    (eventually_gt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev1, self_mem_nhdsWithin, hlim.eventually (Ioi_mem_nhds hlim_gt)] with
    β hβ1 (hβ2 : β < 2) hlow
  refine ⟨hβ1, ?_⟩
  set a := 1 / β
  have ha1 : 1 / 2 < a := (one_div_lt_one_div (by norm_num) (by linarith : 0 < β)).mpr hβ2
  have ha2 : a < 1 := (div_lt_one (by linarith : 0 < β)).mpr hβ1
  have ha0 : 0 < a := by linarith
  have hγ_ge : 2 * (1 - η) ^ 2 * η ^ (3 * a - 1) ≤ TauCeti.lowerIncompleteGamma a η := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hη0.le]
    have hint := TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < a - 1) 0 η
    have hsub2 : Set.uIcc (η ^ 3) η ⊆ Set.uIcc 0 η :=
      Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hη3_pos.le, hη3_lt.le⟩)) Set.right_mem_uIcc
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hη3_pos.le, hη3_lt.le⟩)))) (hint.mono_set hsub2)
    have hpart1 : 0 ≤ ∫ t in (0 : ℝ)..(η ^ 3), t ^ (a - 1) * Real.exp (-t) :=
      intervalIntegral.integral_nonneg hη3_pos.le fun t ht ↦
        mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.exp_pos _).le
    have hint_half : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) volume 0 η :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hmono : (∫ t in (η ^ 3)..η, ((1 - η) * η ^ (3 * a - 3 / 2)) * t ^ (-1 / 2 : ℝ)) ≤
        ∫ t in (η ^ 3)..η, t ^ (a - 1) * Real.exp (-t) := by
      refine intervalIntegral.integral_mono_on hη3_lt.le
        ((hint_half.mono_set hsub2).const_mul _) (hint.mono_set hsub2) fun t ht ↦ ?_
      have ht_pos : 0 < t := hη3_pos.trans_le ht.1
      have hexp_ge : 1 - η ≤ Real.exp (-t) := by have h := Real.add_one_le_exp (-t); linarith [ht.2]
      have hpow_ge : η ^ (3 * a - 3 / 2) * t ^ (-1 / 2 : ℝ) ≤ t ^ (a - 1) := by
        have h1 : η ^ (3 * a - 3 / 2) = (η ^ 3) ^ (a - 1 / 2) := by
          rw [← Real.rpow_natCast η 3, ← Real.rpow_mul hη0.le]; congr 1; ring
        have h2 : (η ^ 3) ^ (a - 1 / 2) ≤ t ^ (a - 1 / 2) :=
          Real.rpow_le_rpow hη3_pos.le ht.1 (by linarith)
        have h3 : t ^ (a - 1 / 2) * t ^ (-1 / 2 : ℝ) = t ^ (a - 1) := by
          rw [← Real.rpow_add ht_pos]; congr 1; ring
        rw [h1, ← h3]
        exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht_pos.le _)
      exact (mul_le_mul hpow_ge hexp_ge h1η (Real.rpow_nonneg ht_pos.le _)).trans_eq' (by ring)
    have hint_val : ∫ t in (η ^ 3)..η, t ^ (-1 / 2 : ℝ) = 2 * (1 - η) * η ^ (1 / 2 : ℝ) := by
      rw [integral_rpow (Or.inl (by norm_num))]
      have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      have hcube : (η ^ (3 : ℕ)) ^ (1 / 2 : ℝ) = η * η ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast η 3, ← Real.rpow_mul hη0.le,
          show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add hη0, Real.rpow_one]
      rw [h1, hcube]; ring
    rw [intervalIntegral.integral_const_mul, hint_val] at hmono
    have hprod_id : (1 - η) * η ^ (3 * a - 3 / 2) * (2 * (1 - η) * η ^ (1 / 2 : ℝ)) =
        2 * (1 - η) ^ 2 * η ^ (3 * a - 1) := by
      have h2 : η ^ (3 * a - 3 / 2) * η ^ (1 / 2 : ℝ) = η ^ (3 * a - 1) := by
        rw [← Real.rpow_add hη0]; congr 1; ring
      rw [← h2]; ring
    linarith
  have hΓ_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha0
  have hexp_ge : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hnum_ge : 4 * (1 - η) ^ 3 * η ^ (4 * a - 2) / Real.Gamma a ^ 2 ≤
      2 * TauCeti.regularizedGamma a η * (η ^ (a - 1) * Real.exp (-η) / Real.Gamma a) := by
    rw [TauCeti.regularizedGamma_eq_div]
    have h1 : 2 * (2 * (1 - η) ^ 2 * η ^ (3 * a - 1)) ≤ 2 * TauCeti.lowerIncompleteGamma a η := by
      linarith
    have h2 : η ^ (a - 1) * (1 - η) ≤ η ^ (a - 1) * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left hexp_ge (Real.rpow_nonneg hη0.le _)
    have h_nn1 : 0 ≤ η ^ (a - 1) * (1 - η) := mul_nonneg (Real.rpow_nonneg hη0.le _) h1η
    have h_nn2 : 0 ≤ 2 * TauCeti.lowerIncompleteGamma a η :=
      (mul_nonneg zero_le_two
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Real.rpow_nonneg hη0.le _))).trans h1
    have h3 := div_le_div_of_nonneg_right
      (mul_le_mul h1 h2 h_nn1 h_nn2) (sq_nonneg (Real.Gamma a))
    have hprod_pow : η ^ (3 * a - 1) * η ^ (a - 1) = η ^ (4 * a - 2) := by
      rw [← Real.rpow_add hη0]; congr 1; ring
    rw [show 4 * (1 - η) ^ 3 * η ^ (4 * a - 2) / Real.Gamma a ^ 2 =
        (2 * (2 * (1 - η) ^ 2 * η ^ (3 * a - 1)) * (η ^ (a - 1) * (1 - η))) /
          Real.Gamma a ^ 2 by rw [← hprod_pow]; ring]
    exact h3.trans_eq (by ring)
  have hden_pos : 0 < 1 - TauCeti.regularizedGamma a η ^ 2 := one_sub_regularizedGamma_sq_pos a η
  have hden_le : 1 - TauCeti.regularizedGamma a η ^ 2 ≤ 1 := by
    nlinarith [TauCeti.regularizedGamma_nonneg a η]
  have hD_nn : 0 ≤ 2 * TauCeti.regularizedGamma a η *
      (η ^ (a - 1) * Real.exp (-η) / Real.Gamma a) :=
    mul_nonneg (mul_nonneg zero_le_two (TauCeti.regularizedGamma_nonneg a η))
      (div_nonneg (mul_nonneg (Real.rpow_nonneg hη0.le _) (Real.exp_pos _).le) hΓ_pos.le)
  have hD_ge : 2 * TauCeti.regularizedGamma a η * (η ^ (a - 1) * Real.exp (-η) / Real.Gamma a) ≤
      subbotinD a η := by
    rw [subbotinD_apply, le_div_iff₀ hden_pos]
    exact mul_le_of_le_one_right hD_nn hden_le
  linarith

/-- Convergence `u_β → 0` as `β ↑ 2`. -/
theorem tendsto_subbotinCriticalParam_nhdsLT_two :
    Tendsto subbotinCriticalParam (𝓝[<] 2) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  let η : ℝ := min (ε / 2) ((4 - Real.pi) / 24)
  have hη0 : 0 < η := lt_min (by positivity) (by linarith)
  have hη_pi : η ≤ (4 - Real.pi) / 24 := min_le_right _ _
  have hη_eps : η < ε := (min_le_left _ _).trans_lt (by linarith)
  have hev_lt2 : ∀ᶠ β : ℝ in 𝓝[<] 2, β < 2 := self_mem_nhdsWithin
  filter_upwards [subbotinD_gt_one_near_half hη0 hη_pi, hev_lt2] with β ⟨hβ1, hD⟩ hβ2
  have hu_pos : 0 < subbotinCriticalParam β := subbotinCriticalParam_pos hβ1 hβ2
  have hu_lt : subbotinCriticalParam β < η := by
    by_contra hle
    exact absurd (subbotinD_le_one_of_le_critical hβ1 hβ2 hη0 (not_lt.mp hle)) hD.not_ge
  rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
  exact hu_lt.trans hη_eps

/-- Convergence `x_{β, lam} → 0` as `β ↑ 2` (`lam > 0`). -/
theorem tendsto_subbotinMaxLoc_nhdsLT_two {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun β : ℝ ↦ subbotinMaxLoc β lam) (𝓝[<] 2) (𝓝 0) := by
  have hsqrt : Tendsto (fun β : ℝ ↦ (subbotinCriticalParam β / lam) ^ (1 / 2 : ℝ))
      (𝓝[<] 2) (𝓝 0) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) (0 / lam) :=
      continuousAt_id.rpow_const (Or.inr (by norm_num))
    have h1 := hcont.tendsto.comp (tendsto_subbotinCriticalParam_nhdsLT_two.div_const lam)
    rw [zero_div, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h1
    exact h1
  have hev1 : ∀ᶠ β : ℝ in 𝓝[<] 2, (1 : ℝ) < β :=
    (eventually_gt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds
  have hev2 : ∀ᶠ β : ℝ in 𝓝[<] 2, subbotinCriticalParam β ≤ lam :=
    tendsto_subbotinCriticalParam_nhdsLT_two.eventually (Iic_mem_nhds hlam)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt ?_ ?_
  · filter_upwards [hev1, self_mem_nhdsWithin] with β hβ1 (hβ2 : β < 2)
    exact (subbotinMaxLoc_pos hβ1 hβ2 hlam).le
  · filter_upwards [hev1, self_mem_nhdsWithin, hev2] with β hβ1 (hβ2 : β < 2) hu_le
    rw [subbotinMaxLoc_apply]
    have hu_pos : 0 < subbotinCriticalParam β := subbotinCriticalParam_pos hβ1 hβ2
    have hdiv_pos : 0 < subbotinCriticalParam β / lam := div_pos hu_pos hlam
    have hdiv_le : subbotinCriticalParam β / lam ≤ 1 := (div_le_one hlam).mpr hu_le
    have hexp_le : (1 / 2 : ℝ) ≤ 1 / β :=
      (one_div_le_one_div (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < β)).mpr hβ2.le
    exact Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le hexp_le

/-- Convergence `C_K(β, lam) → √π / (4 * √lam)` as `β ↑ 2` (`lam > 0`). -/
theorem tendsto_subbotin_kolmogorovFactor_nhdsLT_two {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun β : ℝ ↦ symmetricPotentialKolmogorovFactor (subbotinPotential β lam))
      (𝓝[<] 2) (𝓝 (Real.sqrt Real.pi / (4 * Real.sqrt lam))) := by
  have hev1 : ∀ᶠ β : ℝ in 𝓝[<] 2, (1 : ℝ) < β :=
    (eventually_gt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds
  have hpref : Tendsto (fun β : ℝ ↦ Real.Gamma (1 / β) / (2 * β * lam ^ (1 / β)))
      (𝓝[<] 2) (𝓝 (Real.sqrt Real.pi / (4 * Real.sqrt lam))) := by
    have hΓ_cont : ContinuousAt Real.Gamma (1 / 2 : ℝ) :=
      (Real.differentiableAt_Gamma fun m h ↦ by linarith).continuousAt
    have h1 : Tendsto (fun β : ℝ ↦ Real.Gamma (1 / β)) (𝓝[<] 2) (𝓝 (Real.sqrt Real.pi)) := by
      have hdiv : Tendsto (fun β : ℝ ↦ (1 : ℝ) / β) (𝓝[<] 2) (𝓝 (1 / 2 : ℝ)) :=
        (tendsto_const_nhds.div tendsto_id (by norm_num)).mono_left nhdsWithin_le_nhds
      have h := hΓ_cont.tendsto.comp hdiv
      rw [Real.Gamma_one_half_eq] at h
      exact h
    have h2 : Tendsto (fun β : ℝ ↦ 2 * β * lam ^ (1 / β)) (𝓝[<] 2) (𝓝 (4 * Real.sqrt lam)) := by
      have hcont : ContinuousAt (fun β : ℝ ↦ 2 * β * lam ^ (1 / β)) 2 :=
        (continuousAt_const.mul continuousAt_id).mul
          (continuousAt_const.rpow (continuousAt_const.div continuousAt_id (by norm_num))
            (Or.inl hlam.ne'))
      have hval : 2 * (2 : ℝ) * lam ^ (1 / 2 : ℝ) = 4 * Real.sqrt lam := by
        rw [Real.sqrt_eq_rpow]
        ring
      have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 2))
      rwa [hval] at hlim
    exact h1.div h2 (by positivity)
  have hexp : Tendsto (fun β : ℝ ↦ Real.exp (subbotinCriticalParam β)) (𝓝[<] 2) (𝓝 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp tendsto_subbotinCriticalParam_nhdsLT_two
    rw [Real.exp_zero] at h
    exact h
  have hP_zero : Tendsto (fun β : ℝ ↦ TauCeti.regularizedGamma (1 / β) (subbotinCriticalParam β))
      (𝓝[<] 2) (𝓝 0) := by
    have hΓ_cont : ContinuousAt Real.Gamma (1 / 2 : ℝ) :=
      (Real.differentiableAt_Gamma fun m h ↦ by linarith).continuousAt
    have hup : Tendsto (fun β : ℝ ↦
        (subbotinCriticalParam β) ^ (1 / 2 : ℝ) / ((1 / 2 : ℝ) * Real.Gamma (1 / β)))
        (𝓝[<] 2) (𝓝 0) := by
      have hnum : Tendsto (fun β : ℝ ↦ (subbotinCriticalParam β) ^ (1 / 2 : ℝ))
          (𝓝[<] 2) (𝓝 0) := by
        have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) 0 :=
          continuousAt_id.rpow_const (Or.inr (by norm_num))
        have h := hcont.tendsto.comp tendsto_subbotinCriticalParam_nhdsLT_two
        rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h
        exact h
      have hden : Tendsto (fun β : ℝ ↦ (1 / 2 : ℝ) * Real.Gamma (1 / β))
          (𝓝[<] 2) (𝓝 ((1 / 2 : ℝ) * Real.sqrt Real.pi)) := by
        have hdiv : Tendsto (fun β : ℝ ↦ (1 : ℝ) / β) (𝓝[<] 2) (𝓝 (1 / 2 : ℝ)) :=
          (tendsto_const_nhds.div tendsto_id (by norm_num)).mono_left nhdsWithin_le_nhds
        have h := hΓ_cont.tendsto.comp hdiv
        rw [Real.Gamma_one_half_eq] at h
        exact h.const_mul (1 / 2 : ℝ)
      have hdiv_lim := hnum.div hden (by positivity)
      rw [zero_div] at hdiv_lim
      exact hdiv_lim
    have hev_u1 : ∀ᶠ β : ℝ in 𝓝[<] 2, subbotinCriticalParam β ≤ 1 :=
      tendsto_subbotinCriticalParam_nhdsLT_two.eventually (Iic_mem_nhds one_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hev1, self_mem_nhdsWithin] with β _ _
      exact TauCeti.regularizedGamma_nonneg (1 / β) (subbotinCriticalParam β)
    · filter_upwards [hev1, self_mem_nhdsWithin, hev_u1] with β hβ1 (hβ2 : β < 2) hu1
      have hu_pos : 0 < subbotinCriticalParam β := subbotinCriticalParam_pos hβ1 hβ2
      have ha_pos : 0 < 1 / β := one_div_pos.mpr (by linarith)
      have hle1 := regularizedGamma_le_rpow_div ha_pos hu_pos.le
      have hexp_le : (1 / 2 : ℝ) ≤ 1 / β :=
        (one_div_le_one_div (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < β)).mpr hβ2.le
      have hpow : subbotinCriticalParam β ^ (1 / β) ≤ subbotinCriticalParam β ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hexp_le
      have hden_ge : (1 / 2 : ℝ) * Real.Gamma (1 / β) ≤ (1 / β) * Real.Gamma (1 / β) :=
        mul_le_mul_of_nonneg_right hexp_le (Real.Gamma_pos_of_pos ha_pos).le
      exact hle1.trans (div_le_div₀ (by positivity) hpow (by positivity) hden_ge)
  have hfac : Tendsto (fun β : ℝ ↦
      (Real.Gamma (1 / β) / (2 * β * lam ^ (1 / β))) *
        Real.exp (subbotinCriticalParam β) *
        (1 - TauCeti.regularizedGamma (1 / β) (subbotinCriticalParam β) ^ 2))
      (𝓝[<] 2) (𝓝 (Real.sqrt Real.pi / (4 * Real.sqrt lam))) := by
    have hP2 : Tendsto (fun β : ℝ ↦
        1 - TauCeti.regularizedGamma (1 / β) (subbotinCriticalParam β) ^ 2)
        (𝓝[<] 2) (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hP_zero.pow 2)
      rw [sq, mul_zero, sub_zero] at h
      exact h
    have h := (hpref.mul hexp).mul hP2
    simpa only [mul_one] using h
  refine hfac.congr' ?_
  filter_upwards [hev1, self_mem_nhdsWithin] with β hβ1 (hβ2 : β < 2)
  exact (subbotin_below_two_kolmogorovFactor hβ1 hβ2 hlam).symm

private lemma lowerIncompleteGamma_one_ge_half {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    1 / 2 ≤ TauCeti.lowerIncompleteGamma a 1 := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral zero_le_one]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t)) volume 0 1 :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 1
  have hint2 := TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < a - 1) 0 1
  have hftc : ∫ t in (0 : ℝ)..1, Real.exp (-t) = 1 - Real.exp (-1) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ ((hasDerivAt_neg t).exp.neg).congr_deriv (by ring)) hint1
    rw [h, Pi.neg_apply, Pi.neg_apply, neg_zero, Real.exp_zero]
    ring
  have hint_le : 1 - Real.exp (-1) ≤ ∫ t in (0 : ℝ)..1, t ^ (a - 1) * Real.exp (-t) := by
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_mono_on hint1.1 hint2.1 measurableSet_Ioc fun t ht ↦ ?_
    have ha1' : a - 1 ≤ 0 := by linarith
    have hpow : (1 : ℝ) ≤ t ^ (a - 1) := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 ha1'
    exact le_mul_of_one_le_left (Real.exp_pos _).le hpow
  have hexp : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  linarith

private lemma gamma_ge_half_of_Ioc {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    1 / 2 ≤ Real.Gamma a :=
  (lowerIncompleteGamma_one_ge_half ha0 ha1).trans (TauCeti.lowerIncompleteGamma_le_Gamma ha0 1)

private lemma subbotinD_le_half_near_zero :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ a ∈ Set.Ico (3 / 4 : ℝ) 1, ∀ u ∈ Set.Ioo 0 δ, subbotinD a u ≤ 1 / 2 := by
  let δ₁ : ℝ := (3 / 16 : ℝ) ^ (4 / 3 : ℝ)
  have hδ₁_pos : 0 < δ₁ := Real.rpow_pos_of_pos (by norm_num) _
  let δ : ℝ := min (min (1 / 2) δ₁) ((3 / 128 : ℝ) ^ 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (by norm_num) hδ₁_pos) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  refine ⟨δ, ⟨hδ_pos, hδ_lt1⟩, fun a ⟨ha34, ha1⟩ u ⟨hu0, huδ⟩ ↦ ?_⟩
  have ha0 : 0 < a := by linarith
  have hu1 : u ≤ 1 := (huδ.trans hδ_lt1).le
  have hΓ : 1 / 2 ≤ Real.Gamma a := gamma_ge_half_of_Ioc ha0 ha1.le
  have hP_le : TauCeti.regularizedGamma a u ≤ (8 / 3 : ℝ) * u ^ (3 / 4 : ℝ) := by
    have h1 := regularizedGamma_le_rpow_div ha0 hu0.le
    have hpow : u ^ a ≤ u ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hu0 hu1 ha34
    have hden : (3 / 8 : ℝ) ≤ a * Real.Gamma a := by nlinarith
    calc
      TauCeti.regularizedGamma a u ≤ u ^ a / (a * Real.Gamma a) := h1
      _ ≤ u ^ (3 / 4 : ℝ) / (3 / 8 : ℝ) :=
            div_le_div₀ (Real.rpow_nonneg hu0.le _) hpow (by norm_num) hden
      _ = (8 / 3 : ℝ) * u ^ (3 / 4 : ℝ) := by ring
  have hP_half : TauCeti.regularizedGamma a u ≤ 1 / 2 := by
    have huδ₁ : u ≤ δ₁ := huδ.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hpow : u ^ (3 / 4 : ℝ) ≤ δ₁ ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow hu0.le huδ₁ (by norm_num)
    have hδ₁_pow : δ₁ ^ (3 / 4 : ℝ) = 3 / 16 := by
      dsimp only [δ₁]
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hden_ge : 1 / 2 ≤ 1 - TauCeti.regularizedGamma a u ^ 2 := by
    nlinarith [TauCeti.regularizedGamma_nonneg a u]
  have hu_pow : u ^ (a - 1) ≤ u ^ (-1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
  have hexp_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0.le)
  have hP'_le : u ^ (a - 1) * Real.exp (-u) / Real.Gamma a ≤ 2 * u ^ (-1 / 4 : ℝ) := by
    calc
      u ^ (a - 1) * Real.exp (-u) / Real.Gamma a
          ≤ (u ^ (-1 / 4 : ℝ) * 1) / (1 / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hu_pow hexp_le (Real.exp_pos _).le (Real.rpow_nonneg hu0.le _))
              (by norm_num) hΓ
      _ = 2 * u ^ (-1 / 4 : ℝ) := by ring
  have hprod_pow : u ^ (3 / 4 : ℝ) * u ^ (-1 / 4 : ℝ) = u ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hu0]
    norm_num
  have hnum_le : 2 * TauCeti.regularizedGamma a u * (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a) ≤
      (32 / 3 : ℝ) * u ^ (1 / 2 : ℝ) := by
    calc
      2 * TauCeti.regularizedGamma a u * (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a)
          ≤ 2 * ((8 / 3 : ℝ) * u ^ (3 / 4 : ℝ)) * (2 * u ^ (-1 / 4 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hP_le zero_le_two) hP'_le
              (by positivity) (by positivity)
      _ = (32 / 3 : ℝ) * (u ^ (3 / 4 : ℝ) * u ^ (-1 / 4 : ℝ)) := by ring
      _ = (32 / 3 : ℝ) * u ^ (1 / 2 : ℝ) := by rw [hprod_pow]
  have hu_sqrt : u ^ (1 / 2 : ℝ) ≤ 3 / 128 := by
    have hu_sq : u ≤ (3 / 128 : ℝ) ^ 2 := huδ.le.trans (min_le_right _ _)
    calc
      u ^ (1 / 2 : ℝ) ≤ ((3 / 128 : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hu0.le hu_sq (by norm_num)
      _ = 3 / 128 := by
        rw [← Real.rpow_natCast ((3 / 128 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
  rw [subbotinD_apply]
  calc
    2 * TauCeti.regularizedGamma a u * (u ^ (a - 1) * Real.exp (-u) / Real.Gamma a) /
        (1 - TauCeti.regularizedGamma a u ^ 2)
        ≤ ((32 / 3 : ℝ) * u ^ (1 / 2 : ℝ)) / (1 / 2) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
    _ = (64 / 3 : ℝ) * u ^ (1 / 2 : ℝ) := by ring
    _ ≤ (64 / 3 : ℝ) * (3 / 128) := by gcongr
    _ = 1 / 2 := by norm_num

private lemma abs_rpow_sub_one_le {a t η B : ℝ} (ha1 : a < 1) (hη0 : 0 < η)
    (ht_lo : η ≤ t) (ht_hi : t ≤ B)
    (hsmall : (1 - a) * max |Real.log η| |Real.log B| ≤ 1) :
    |t ^ (a - 1) - 1| ≤ Real.exp 1 * max |Real.log η| |Real.log B| * (1 - a) := by
  have ht_pos : 0 < t := hη0.trans_le ht_lo
  have hB_pos : 0 < B := ht_pos.trans_le ht_hi
  let L := max |Real.log η| |Real.log B|
  have hlog_le : |Real.log t| ≤ L := by
    rw [abs_le]
    have h1 : Real.log η ≤ Real.log t := Real.log_le_log hη0 ht_lo
    have h2 : Real.log t ≤ Real.log B := Real.log_le_log ht_pos ht_hi
    have hη_abs : -L ≤ Real.log η := by
      have ha : |Real.log η| ≤ L := le_max_left _ _
      have hb : -|Real.log η| ≤ Real.log η := neg_abs_le _
      linarith
    have hB_abs : Real.log B ≤ L := by
      have ha : |Real.log B| ≤ L := le_max_right _ _
      have hb : Real.log B ≤ |Real.log B| := le_abs_self _
      linarith
    exact ⟨hη_abs.trans h1, h2.trans hB_abs⟩
  let y := (a - 1) * Real.log t
  have hy_abs : |y| ≤ 1 := by
    dsimp only [y]
    rw [abs_mul, abs_of_neg (sub_neg.mpr ha1), neg_sub]
    exact (mul_le_mul_of_nonneg_left hlog_le (sub_nonneg.mpr ha1.le)).trans hsmall
  have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hy_abs
  have hmvt : ‖Real.exp y - Real.exp 0‖ ≤ Real.exp 1 * ‖y - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun x _ ↦ (Real.hasDerivAt_exp x).differentiableAt) (fun x hx ↦ ?_)
      (convex_Icc (-1) 1) ⟨by norm_num, by norm_num⟩ hy_mem
    rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos x).le]
    exact Real.exp_le_exp.mpr hx.2
  rw [Real.exp_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
  have hrpow : t ^ (a - 1) = Real.exp y := by
    rw [Real.rpow_def_of_pos ht_pos]
    congr 1
    ring
  rw [hrpow]
  calc
    |Real.exp y - 1| ≤ Real.exp 1 * |y| := hmvt
    _ = Real.exp 1 * ((1 - a) * |Real.log t|) := by
          dsimp only [y]
          rw [abs_mul, abs_of_neg (sub_neg.mpr ha1), neg_sub]
    _ ≤ Real.exp 1 * ((1 - a) * L) := by gcongr
    _ = Real.exp 1 * L * (1 - a) := by ring

private lemma exists_subbotinD_lt_one_on_Ioo (B : ℝ) (hB : 1 ≤ B) :
    ∃ a₁ ∈ Set.Ico (3 / 4 : ℝ) 1,
      ∀ a ∈ Set.Ico a₁ 1, ∀ u ∈ Set.Ioo 0 B, subbotinD a u < 1 := by
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hnear⟩ := subbotinD_le_half_near_zero
  have hδB : δ < B := hδ1.trans_le hB
  let m : ℝ := Real.exp (-2 * B)
  have hm_pos : 0 < m := Real.exp_pos _
  let η : ℝ := min (δ / 2) ((3 / 256 : ℝ) * m) ^ (4 / 3 : ℝ)
  have hη0 : 0 < η := Real.rpow_pos_of_pos (lt_min (by linarith) (by positivity)) _
  have hη_le_min : η ≤ min (δ / 2) ((3 / 256 : ℝ) * m) := by
    have hle1 : min (δ / 2) ((3 / 256 : ℝ) * m) ≤ 1 :=
      (min_le_left _ _).trans (by linarith)
    exact Real.rpow_le_self_of_le_one (lt_min (by linarith) (by positivity)).le hle1 (by norm_num)
  have hηδ : η < δ := (hη_le_min.trans (min_le_left _ _)).trans_lt (by linarith)
  have hη1 : η < 1 := hηδ.trans hδ1
  have hη_pow : (4 / 3 : ℝ) * η ^ (3 / 4 : ℝ) ≤ m / 64 := by
    have hpow : η ^ (3 / 4 : ℝ) = min (δ / 2) ((3 / 256 : ℝ) * m) := by
      dsimp only [η]
      rw [← Real.rpow_mul (lt_min (by linarith) (by positivity)).le]
      norm_num
    rw [hpow]
    calc
      (4 / 3 : ℝ) * min (δ / 2) ((3 / 256 : ℝ) * m)
          ≤ (4 / 3 : ℝ) * ((3 / 256 : ℝ) * m) := by gcongr; exact min_le_right _ _
      _ = m / 64 := by ring
  let L := max |Real.log η| |Real.log B|
  have hL_pos : 0 < L := by
    have hlogη : Real.log η < 0 := Real.log_neg hη0 hη1
    exact (abs_pos.mpr hlogη.ne).trans_le (le_max_left _ _)
  have hΓ_cont : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m h ↦ by linarith).continuousAt
  have hev_Γ : ∀ᶠ a : ℝ in 𝓝 1, |Real.Gamma a - 1| < m / 32 := by
    have h := hΓ_cont.tendsto.eventually
      (Metric.ball_mem_nhds (Real.Gamma 1) (by positivity : 0 < m / 32))
    rw [Real.Gamma_one] at h
    filter_upwards [h] with a ha
    rwa [Real.dist_eq] at ha
  rw [Metric.eventually_nhds_iff] at hev_Γ
  obtain ⟨ε_Γ, hε_Γ_pos, hε_Γ⟩ := hev_Γ
  let C_L : ℝ := B * Real.exp 1 * L
  have hC_L_pos : 0 < C_L := by positivity
  let gap : ℝ := min (min (1 / 4) (ε_Γ / 2))
    (min (1 / (2 * L)) (m / (64 * C_L)))
  have hgap_pos : 0 < gap :=
    lt_min (lt_min (by norm_num) (by linarith))
      (lt_min (by positivity) (by positivity))
  let a₁ : ℝ := 1 - gap
  have ha₁_ge : 3 / 4 ≤ a₁ := by
    have : gap ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have ha₁_lt : a₁ < 1 := by linarith
  refine ⟨a₁, ⟨ha₁_ge, ha₁_lt⟩, fun a ⟨ha_lo, ha_hi⟩ u ⟨hu0, huB⟩ ↦ ?_⟩
  have ha34 : 3 / 4 ≤ a := ha₁_ge.trans ha_lo
  by_cases huδ : u < δ
  · exact (hnear a ⟨ha34, ha_hi⟩ u ⟨hu0, huδ⟩).trans_lt (by norm_num)
  · have hδu : δ ≤ u := not_lt.mp huδ
    have ha0 : 0 < a := by linarith
    have hΓ_ge : 1 / 2 ≤ Real.Gamma a := gamma_ge_half_of_Ioc ha0 ha_hi.le
    have hΓ_diff : |Real.Gamma a - 1| < m / 32 := by
      refine hε_Γ ?_
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_hi)]
      have : gap ≤ ε_Γ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have h1a_le1 : 1 - a ≤ gap := by linarith
    have hsmall : (1 - a) * L ≤ 1 := by
      have h1 : 1 - a ≤ 1 / (2 * L) := h1a_le1.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc
        (1 - a) * L ≤ (1 / (2 * L)) * L := by gcongr
        _ = 1 / 2 := by field_simp [hL_pos.ne']
        _ ≤ 1 := by norm_num
    have hCL_bound : C_L * (1 - a) ≤ m / 64 := by
      have h1 : 1 - a ≤ m / (64 * C_L) :=
        h1a_le1.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc
        C_L * (1 - a) ≤ C_L * (m / (64 * C_L)) := by gcongr
        _ = m / 64 := by field_simp [hC_L_pos.ne']
    have hP'_diff : |u ^ (a - 1) * Real.exp (-u) / Real.Gamma a - Real.exp (-u)| < m / 4 := by
      have hu_rpow := abs_rpow_sub_one_le ha_hi hη0 (hηδ.le.trans hδu) huB.le hsmall
      have hu_rpow' : |u ^ (a - 1) - 1| ≤ m / 64 := by
        calc
          |u ^ (a - 1) - 1| ≤ 1 * (Real.exp 1 * L * (1 - a)) := by
                simpa only [one_mul] using hu_rpow
          _ ≤ B * (Real.exp 1 * L * (1 - a)) := by gcongr
          _ = C_L * (1 - a) := by dsimp only [C_L]; ring
          _ ≤ m / 64 := hCL_bound
      have heq : u ^ (a - 1) * Real.exp (-u) / Real.Gamma a - Real.exp (-u) =
          (Real.exp (-u) / Real.Gamma a) * ((u ^ (a - 1) - 1) + (1 - Real.Gamma a)) := by
        field_simp [(by linarith : Real.Gamma a ≠ 0)]
        ring
      rw [heq, abs_mul]
      have hfac1 : |Real.exp (-u) / Real.Gamma a| ≤ 2 := by
        rw [abs_of_nonneg (by positivity)]
        calc
          Real.exp (-u) / Real.Gamma a ≤ 1 / (1 / 2) :=
            div_le_div₀ zero_le_one (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0.le))
              (by norm_num) hΓ_ge
          _ = 2 := by norm_num
      have hfac2 : |(u ^ (a - 1) - 1) + (1 - Real.Gamma a)| ≤ m / 64 + m / 32 := by
        calc
          |(u ^ (a - 1) - 1) + (1 - Real.Gamma a)|
              ≤ |u ^ (a - 1) - 1| + |1 - Real.Gamma a| := abs_add_le _ _
          _ = |u ^ (a - 1) - 1| + |Real.Gamma a - 1| := by rw [abs_sub_comm 1 (Real.Gamma a)]
          _ ≤ m / 64 + m / 32 := by linarith
      calc
        |Real.exp (-u) / Real.Gamma a| * |(u ^ (a - 1) - 1) + (1 - Real.Gamma a)|
            ≤ 2 * (m / 64 + m / 32) := by gcongr
        _ < m / 4 := by linarith
    have hγ_diff :
        |TauCeti.lowerIncompleteGamma a u - TauCeti.lowerIncompleteGamma 1 u| ≤ m / 32 := by
      rw [TauCeti.lowerIncompleteGamma_eq_integral hu0.le,
        TauCeti.lowerIncompleteGamma_eq_integral hu0.le]
      have ha_int := TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < a - 1) 0 u
      have h1_int :=
        TauCeti.intervalIntegrable_rpow_mul_exp_neg (by norm_num : (-1 : ℝ) < 1 - 1) 0 u
      have hsub_eq : (∫ t in (0 : ℝ)..u, t ^ (a - 1) * Real.exp (-t)) -
          (∫ t in (0 : ℝ)..u, t ^ ((1 : ℝ) - 1) * Real.exp (-t)) =
          ∫ t in (0 : ℝ)..u, (t ^ (a - 1) - 1) * Real.exp (-t) := by
        rw [← intervalIntegral.integral_sub ha_int h1_int]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [sub_self, Real.rpow_zero, one_mul]
        ring
      have hdiff_int : IntervalIntegrable
          (fun t : ℝ ↦ (t ^ (a - 1) - 1) * Real.exp (-t)) volume 0 u := by
        refine (ha_int.sub h1_int).congr fun t _ ↦ ?_
        simp only [sub_self, Real.rpow_zero, one_mul]
        ring
      rw [hsub_eq]
      have habs_int : |∫ t in (0 : ℝ)..u, (t ^ (a - 1) - 1) * Real.exp (-t)| ≤
          ∫ t in (0 : ℝ)..u, |(t ^ (a - 1) - 1) * Real.exp (-t)| :=
        intervalIntegral.abs_integral_le_integral_abs hu0.le
      have hηu : η ≤ u := hηδ.le.trans hδu
      have hsub1 : Set.uIcc 0 η ⊆ Set.uIcc 0 u :=
        Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hη0.le, hηu⟩))
      have hsub2 : Set.uIcc η u ⊆ Set.uIcc 0 u :=
        Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hη0.le, hηu⟩)) Set.right_mem_uIcc
      have hsplit : (∫ t in (0 : ℝ)..u, |(t ^ (a - 1) - 1) * Real.exp (-t)|) =
          (∫ t in (0 : ℝ)..η, |(t ^ (a - 1) - 1) * Real.exp (-t)|) +
          (∫ t in η..u, |(t ^ (a - 1) - 1) * Real.exp (-t)|) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hdiff_int.abs.mono_set hsub1) (hdiff_int.abs.mono_set hsub2)).symm
      have hpart1 : (∫ t in (0 : ℝ)..η, |(t ^ (a - 1) - 1) * Real.exp (-t)|) ≤ m / 64 := by
        have hint_pow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 / 4 : ℝ)) volume 0 η :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have hle1 : (∫ t in (0 : ℝ)..η, |(t ^ (a - 1) - 1) * Real.exp (-t)|) ≤
            ∫ t in (0 : ℝ)..η, t ^ (-1 / 4 : ℝ) := by
          rw [intervalIntegral.integral_of_le hη0.le, intervalIntegral.integral_of_le hη0.le]
          refine setIntegral_mono_on (hdiff_int.abs.mono_set hsub1).1 hint_pow.1
            measurableSet_Ioc fun t ht ↦ ?_
          have ht1 : t ≤ 1 := ht.2.trans hη1.le
          have hge1 : 1 ≤ t ^ (a - 1) := by
            simpa only [Real.rpow_zero] using
              Real.rpow_le_rpow_of_exponent_ge ht.1 ht1 (by linarith : a - 1 ≤ 0)
          have hle_pow : t ^ (a - 1) ≤ t ^ (-1 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge ht.1 ht1 (by linarith : -1 / 4 ≤ a - 1)
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hge1),
            abs_of_pos (Real.exp_pos (-t))]
          calc
            (t ^ (a - 1) - 1) * Real.exp (-t)
                ≤ (t ^ (a - 1) - 1) * 1 :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le))
                    (sub_nonneg.mpr hge1)
            _ ≤ t ^ (-1 / 4 : ℝ) := by linarith
        have hval : ∫ t in (0 : ℝ)..η, t ^ (-1 / 4 : ℝ) = (4 / 3 : ℝ) * η ^ (3 / 4 : ℝ) := by
          rw [integral_rpow (Or.inl (by norm_num))]
          norm_num
          ring
        rw [hval] at hle1
        exact hle1.trans hη_pow
      have hpart2 : (∫ t in η..u, |(t ^ (a - 1) - 1) * Real.exp (-t)|) ≤ m / 64 := by
        have hint_c : IntervalIntegrable
            (fun _ : ℝ ↦ Real.exp 1 * L * (1 - a)) volume η u :=
          continuousOn_const.intervalIntegrable
        have hle2 : (∫ t in η..u, |(t ^ (a - 1) - 1) * Real.exp (-t)|) ≤
            ∫ _ in η..u, Real.exp 1 * L * (1 - a) := by
          refine intervalIntegral.integral_mono_on hηu
            (hdiff_int.abs.mono_set hsub2) hint_c fun t ht ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
          have h1 := abs_rpow_sub_one_le ha_hi hη0 ht.1 (ht.2.trans huB.le) hsmall
          calc
            |t ^ (a - 1) - 1| * Real.exp (-t)
                ≤ |t ^ (a - 1) - 1| * 1 :=
                  mul_le_mul_of_nonneg_left
                    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hη0.le.trans ht.1))) (abs_nonneg _)
            _ ≤ Real.exp 1 * L * (1 - a) := by linarith
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle2
        have hmul_le : (u - η) * (Real.exp 1 * L * (1 - a)) ≤ C_L * (1 - a) := by
          have h1 : u - η ≤ B := by linarith
          have h2 : 0 ≤ Real.exp 1 * L * (1 - a) := by positivity
          calc
            (u - η) * (Real.exp 1 * L * (1 - a))
                ≤ B * (Real.exp 1 * L * (1 - a)) := mul_le_mul_of_nonneg_right h1 h2
            _ = C_L * (1 - a) := by dsimp only [C_L]; ring
        exact hle2.trans (hmul_le.trans hCL_bound)
      linarith
    have hP_diff : |TauCeti.regularizedGamma a u - (1 - Real.exp (-u))| < m / 8 := by
      have hγ1 : TauCeti.lowerIncompleteGamma 1 u = 1 - Real.exp (-u) := by
        simpa only [TauCeti.regularizedGamma_eq_div, Real.Gamma_one, div_one] using
          TauCeti.regularizedGamma_one hu0.le
      have heq : TauCeti.regularizedGamma a u - (1 - Real.exp (-u)) =
          ((TauCeti.lowerIncompleteGamma a u - TauCeti.lowerIncompleteGamma 1 u) +
            (1 - Real.exp (-u)) * (1 - Real.Gamma a)) / Real.Gamma a := by
        rw [TauCeti.regularizedGamma_eq_div, hγ1]
        field_simp [(by linarith : Real.Gamma a ≠ 0)]
        ring
      rw [heq, abs_div, abs_of_pos (by linarith : 0 < Real.Gamma a)]
      have h1exp : |1 - Real.exp (-u)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0.le)))]
        linarith [Real.exp_pos (-u)]
      have hnum : |(TauCeti.lowerIncompleteGamma a u - TauCeti.lowerIncompleteGamma 1 u) +
          (1 - Real.exp (-u)) * (1 - Real.Gamma a)| < m / 16 := by
        calc
          |(TauCeti.lowerIncompleteGamma a u - TauCeti.lowerIncompleteGamma 1 u) +
              (1 - Real.exp (-u)) * (1 - Real.Gamma a)|
              ≤ |TauCeti.lowerIncompleteGamma a u - TauCeti.lowerIncompleteGamma 1 u| +
                  |1 - Real.exp (-u)| * |1 - Real.Gamma a| := by
                rw [← abs_mul]
                exact abs_add_le _ _
          _ ≤ m / 32 + 1 * |Real.Gamma a - 1| := by
                rw [abs_sub_comm 1 (Real.Gamma a)]
                gcongr
          _ < m / 32 + m / 32 := by linarith
          _ = m / 16 := by ring
      calc
        |(TauCeti.lowerIncompleteGamma a u - TauCeti.lowerIncompleteGamma 1 u) +
            (1 - Real.exp (-u)) * (1 - Real.Gamma a)| / Real.Gamma a
            ≤ |(TauCeti.lowerIncompleteGamma a u - TauCeti.lowerIncompleteGamma 1 u) +
                (1 - Real.exp (-u)) * (1 - Real.Gamma a)| / (1 / 2) :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hΓ_ge
        _ < (m / 16) / (1 / 2) := div_lt_div_of_pos_right hnum (by norm_num)
        _ = m / 8 := by ring
    let P := TauCeti.regularizedGamma a u
    let P' := u ^ (a - 1) * Real.exp (-u) / Real.Gamma a
    let P₁ := 1 - Real.exp (-u)
    let P₁' := Real.exp (-u)
    have hP0 : 0 ≤ P := TauCeti.regularizedGamma_nonneg a u
    have hP1 : P < 1 := TauCeti.regularizedGamma_lt_one a u
    have hP₁0 : 0 ≤ P₁ := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0.le))
    have hP₁1 : P₁ ≤ 1 := sub_le_self 1 (Real.exp_pos (-u)).le
    have hP₁'0 : 0 ≤ P₁' := (Real.exp_pos (-u)).le
    have hP₁'1 : P₁' ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0.le)
    have hdiff1 : |(1 - P ^ 2) - (1 - P₁ ^ 2)| < m / 4 := by
      have heq : (1 - P ^ 2) - (1 - P₁ ^ 2) = (P₁ - P) * (P₁ + P) := by ring
      rw [heq, abs_mul, abs_sub_comm P₁ P, abs_of_nonneg (by linarith : 0 ≤ P₁ + P)]
      calc
        |P - P₁| * (P₁ + P) ≤ |P - P₁| * 2 := by gcongr; linarith
        _ < (m / 8) * 2 := by gcongr
        _ = m / 4 := by ring
    have hdiff2 : |2 * P * P' - 2 * P₁ * P₁'| < 3 * m / 4 := by
      have heq : 2 * P * P' - 2 * P₁ * P₁' = 2 * (P - P₁) * P₁' + 2 * P * (P' - P₁') := by ring
      rw [heq]
      calc
        |2 * (P - P₁) * P₁' + 2 * P * (P' - P₁')|
            ≤ |2 * (P - P₁) * P₁'| + |2 * P * (P' - P₁')| := abs_add_le _ _
        _ = 2 * |P - P₁| * P₁' + 2 * P * |P' - P₁'| := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
                abs_of_nonneg hP₁'0, abs_of_nonneg hP0]
        _ ≤ 2 * |P - P₁| * 1 + 2 * 1 * |P' - P₁'| := by gcongr
        _ < 2 * (m / 8) * 1 + 2 * 1 * (m / 4) := by linarith
        _ = 3 * m / 4 := by ring
    have hgap1 : m ≤ (1 - P₁ ^ 2) - 2 * P₁ * P₁' := by
      have heq : (1 - P₁ ^ 2) - 2 * P₁ * P₁' = Real.exp (-2 * u) := by
        dsimp only [P₁, P₁']
        rw [show (-2 : ℝ) * u = (-u) + (-u) by ring, Real.exp_add]
        ring
      rw [heq]
      exact Real.exp_le_exp.mpr (by linarith)
    have hnum_lt_den : 2 * P * P' < 1 - P ^ 2 := by
      have h1 : (1 - P₁ ^ 2) - (1 - P ^ 2) < m / 4 := (abs_sub_lt_iff.mp hdiff1).2
      have h2 : 2 * P * P' - 2 * P₁ * P₁' < 3 * m / 4 := (abs_lt.mp hdiff2).2
      calc
        2 * P * P' = 2 * P₁ * P₁' + (2 * P * P' - 2 * P₁ * P₁') := by ring
        _ < 2 * P₁ * P₁' + 3 * m / 4 := by gcongr
        _ ≤ (1 - P₁ ^ 2 - m) + 3 * m / 4 := by gcongr; linarith
        _ = (1 - P₁ ^ 2) - m / 4 := by ring
        _ < 1 - P ^ 2 := by linarith
    have hden_pos : 0 < 1 - P ^ 2 := one_sub_regularizedGamma_sq_pos a u
    rw [subbotinD_apply]
    exact (div_lt_one hden_pos).mpr hnum_lt_den

/-- Divergence `u_β → ∞` as `β ↓ 1`. -/
theorem tendsto_subbotinCriticalParam_nhdsGT_one :
    Tendsto subbotinCriticalParam (𝓝[>] 1) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  let B : ℝ := max (M + 1) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  obtain ⟨a₁, ⟨ha₁_ge, ha₁_lt⟩, hD_lt⟩ := exists_subbotinD_lt_one_on_Ioo B hB1
  have ha₁_pos : 0 < a₁ := by linarith
  have hβ₁_gt : 1 < 1 / a₁ := (one_lt_div ha₁_pos).mpr ha₁_lt
  have hev_gt : ∀ᶠ β : ℝ in 𝓝[>] 1, (1 : ℝ) < β := self_mem_nhdsWithin
  have hev_lt : ∀ᶠ β : ℝ in 𝓝[>] 1, β < min 2 (1 / a₁) :=
    (eventually_lt_nhds (lt_min one_lt_two hβ₁_gt)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev_gt, hev_lt] with β hβ1 hβ_top
  have hβ2 : β < 2 := hβ_top.trans_le (min_le_left _ _)
  have ha_ge : a₁ ≤ 1 / β := (le_one_div ha₁_pos (by linarith)).mpr
    (hβ_top.le.trans (min_le_right _ _))
  have ha_lt : 1 / β < 1 := (div_lt_one (by linarith : 0 < β)).mpr hβ1
  have hu_pos : 0 < subbotinCriticalParam β := subbotinCriticalParam_pos hβ1 hβ2
  have hu_spec := subbotinCriticalParam_spec hβ1 hβ2
  have hden : 1 - TauCeti.regularizedGamma (1 / β) (subbotinCriticalParam β) ^ 2 ≠ 0 :=
    (one_sub_regularizedGamma_sq_pos (1 / β) (subbotinCriticalParam β)).ne'
  have hu_D : subbotinD (1 / β) (subbotinCriticalParam β) = 1 := by
    rw [subbotinD_apply, div_eq_one_iff_eq hden]
    exact hu_spec
  have hBu : B ≤ subbotinCriticalParam β := by
    by_contra hlt
    exact absurd hu_D (hD_lt (1 / β) ⟨ha_ge, ha_lt⟩
      (subbotinCriticalParam β) ⟨hu_pos, not_le.mp hlt⟩).ne
  exact (le_max_left (M + 1) 1).trans hBu |>.trans' (by linarith)

/-- Divergence `x_{β, lam} → ∞` as `β ↓ 1` (`lam > 0`). -/
theorem tendsto_subbotinMaxLoc_nhdsGT_one {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun β : ℝ ↦ subbotinMaxLoc β lam) (𝓝[>] 1) atTop := by
  have hsqrt : Tendsto (fun β : ℝ ↦ (subbotinCriticalParam β / lam) ^ (1 / 2 : ℝ))
      (𝓝[>] 1) atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_subbotinCriticalParam_nhdsGT_one.atTop_div_const hlam)
  have hev_lt2 : ∀ᶠ β : ℝ in 𝓝[>] 1, β < 2 :=
    (eventually_lt_nhds one_lt_two).filter_mono nhdsWithin_le_nhds
  have hev_u : ∀ᶠ β : ℝ in 𝓝[>] 1, lam ≤ subbotinCriticalParam β :=
    tendsto_subbotinCriticalParam_nhdsGT_one.eventually (eventually_ge_atTop lam)
  refine tendsto_atTop_mono' (𝓝[>] 1) ?_ hsqrt
  filter_upwards [self_mem_nhdsWithin, hev_lt2, hev_u] with β (hβ1 : 1 < β) hβ2 hu
  rw [subbotinMaxLoc_apply]
  have hdiv_ge : 1 ≤ subbotinCriticalParam β / lam := (one_le_div hlam).mpr hu
  have hexp_ge : (1 / 2 : ℝ) ≤ 1 / β :=
    (one_div_le_one_div (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < β)).mpr hβ2.le
  exact Real.rpow_le_rpow_of_exponent_le hdiv_ge hexp_ge

/-- Convergence `C_K(β, lam) → lam⁻¹` as `β ↓ 1` (`lam > 0`). -/
theorem tendsto_subbotin_kolmogorovFactor_nhdsGT_one {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun β : ℝ ↦ symmetricPotentialKolmogorovFactor (subbotinPotential β lam))
      (𝓝[>] 1) (𝓝 lam⁻¹) := by
  have hev_gt1 : ∀ᶠ β : ℝ in 𝓝[>] 1, (1 : ℝ) < β := self_mem_nhdsWithin
  have hev_lt2 : ∀ᶠ β : ℝ in 𝓝[>] 1, β < 2 :=
    (eventually_lt_nhds one_lt_two).filter_mono nhdsWithin_le_nhds
  have hev_lt43 : ∀ᶠ β : ℝ in 𝓝[>] 1, β < 4 / 3 :=
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 4 / 3)).filter_mono nhdsWithin_le_nhds
  have hev_u1 : ∀ᶠ β : ℝ in 𝓝[>] 1, 1 ≤ subbotinCriticalParam β :=
    tendsto_subbotinCriticalParam_nhdsGT_one.eventually (eventually_ge_atTop 1)
  have hP_one : Tendsto
      (fun β : ℝ ↦ TauCeti.regularizedGamma (1 / β) (subbotinCriticalParam β))
      (𝓝[>] 1) (𝓝 1) := by
    have hlow : Tendsto (fun β : ℝ ↦ 1 - 2 * Real.exp (-subbotinCriticalParam β))
        (𝓝[>] 1) (𝓝 1) := by
      have hexp : Tendsto (fun β : ℝ ↦ Real.exp (-subbotinCriticalParam β)) (𝓝[>] 1) (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atBot_iff.mpr tendsto_subbotinCriticalParam_nhdsGT_one)
      simpa only [mul_zero, sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (hexp.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hev_gt1, hev_lt43, hev_u1] with β hβ1 hβ43 hu1
      have hβ2 : β < 2 := hβ43.trans (by norm_num)
      have ha_pos : 0 < 1 / β := one_div_pos.mpr (by linarith)
      have ha_lt1 : 1 / β < 1 := (div_lt_one (by linarith : 0 < β)).mpr hβ1
      have ha_le1 : 1 / β ≤ 1 := ha_lt1.le
      have hu_pos : 0 < subbotinCriticalParam β := subbotinCriticalParam_pos hβ1 hβ2
      have h1 := one_sub_regularizedGamma_le ha_pos ha_lt1 hu_pos
      have hpow : subbotinCriticalParam β ^ (1 / β - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
      have hΓ : 1 / 2 ≤ Real.Gamma (1 / β) := gamma_ge_half_of_Ioc ha_pos ha_le1
      have h2 : subbotinCriticalParam β ^ (1 / β - 1) *
          Real.exp (-subbotinCriticalParam β) / Real.Gamma (1 / β) ≤
          2 * Real.exp (-subbotinCriticalParam β) := by
        calc
          subbotinCriticalParam β ^ (1 / β - 1) *
              Real.exp (-subbotinCriticalParam β) / Real.Gamma (1 / β)
              ≤ (1 * Real.exp (-subbotinCriticalParam β)) / (1 / 2) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (by norm_num) hΓ
          _ = 2 * Real.exp (-subbotinCriticalParam β) := by ring
      linarith
    · filter_upwards [hev_gt1, hev_lt2] with β _ _
      exact (TauCeti.regularizedGamma_lt_one (1 / β) (subbotinCriticalParam β)).le
  have hu_pow_one : Tendsto
      (fun β : ℝ ↦ subbotinCriticalParam β ^ (1 / β - 1)) (𝓝[>] 1) (𝓝 1) := by
    have heps_nhds : Tendsto (fun β : ℝ ↦ 1 - 1 / β) (𝓝[>] 1) (𝓝 0) := by
      have hcont : ContinuousAt (fun β : ℝ ↦ (1 : ℝ) - 1 / β) 1 :=
        continuousAt_const.sub (continuousAt_const.div continuousAt_id one_ne_zero)
      have hval : (1 : ℝ) - 1 / 1 = 0 := by norm_num
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
      rwa [hval] at h
    have heps_tend : Tendsto (fun β : ℝ ↦ 1 - 1 / β) (𝓝[>] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ heps_nhds ?_
      filter_upwards [hev_gt1] with β (hβ1 : 1 < β)
      exact sub_pos.mpr ((div_lt_one (by linarith : 0 < β)).mpr hβ1)
    have hlow : Tendsto (fun β : ℝ ↦ (1 - 1 / β) ^ (1 - 1 / β)) (𝓝[>] 1) (𝓝 1) := by
      have hmul_log : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝 0) (𝓝 0) := by
        have h := Real.continuous_mul_log.continuousAt (x := (0 : ℝ)) |>.tendsto
        simpa only [zero_mul] using h
      have hlog : Tendsto (fun ε : ℝ ↦ Real.exp (ε * Real.log ε)) (𝓝 0) (𝓝 1) := by
        have h := Real.continuous_exp.continuousAt.tendsto.comp hmul_log
        rw [Real.exp_zero] at h
        exact h
      have hcomp := hlog.comp heps_nhds
      refine hcomp.congr' ?_
      filter_upwards [hev_gt1] with β (hβ1 : 1 < β)
      have heps_pos : 0 < 1 - 1 / β := sub_pos.mpr ((div_lt_one (by linarith : 0 < β)).mpr hβ1)
      dsimp only [Function.comp_def]
      rw [Real.rpow_def_of_pos heps_pos, mul_comm]
    have hev_small : ∀ᶠ β : ℝ in 𝓝[>] 1,
        (1 / (1 - 1 / β)) ^ (2 : ℕ) * Real.exp (-(1 / (1 - 1 / β))) < 1 / 2 := by
      have htop : Tendsto (fun β : ℝ ↦ 1 / (1 - 1 / β)) (𝓝[>] 1) atTop :=
        tendsto_inv_nhdsGT_zero.comp heps_tend |>.congr (fun β ↦ (one_div _).symm)
      have h0 : Tendsto (fun y : ℝ ↦ y ^ (2 : ℝ) * Real.exp (-1 * y)) atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 zero_lt_one
      have hcomp := (h0.comp htop).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hcomp] with β hβ
      simpa only [Function.comp_def, Real.rpow_two, neg_one_mul] using hβ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hev_gt1, hev_lt43, hev_u1, hev_small] with β hβ1 hβ43 hu1 hsm
      have hβ2 : β < 2 := hβ43.trans (by norm_num)
      have ha_pos : 0 < 1 / β := one_div_pos.mpr (by linarith)
      have ha_lt1 : 1 / β < 1 := (div_lt_one (by linarith : 0 < β)).mpr hβ1
      have ha_le1 : 1 / β ≤ 1 := ha_lt1.le
      have heps_pos : 0 < 1 - 1 / β := sub_pos.mpr ha_lt1
      have heps_le1 : 1 - 1 / β ≤ 1 := by linarith
      have hu_pos : 0 < subbotinCriticalParam β := subbotinCriticalParam_pos hβ1 hβ2
      let y : ℝ := 1 / (1 - 1 / β)
      have hy_ge1 : 1 ≤ y := (one_le_div heps_pos).mpr heps_le1
      have hy_pos : 0 < y := zero_lt_one.trans_le hy_ge1
      have hγ_ge : 1 / 2 ≤ TauCeti.lowerIncompleteGamma (1 / β) y :=
        (lowerIncompleteGamma_one_ge_half ha_pos ha_le1).trans
          (TauCeti.lowerIncompleteGamma_monotone (1 / β) hy_ge1)
      have hR_y_lt : subbotinR (1 / β) y < 1 - 1 / β := by
        have hpow_le : y ^ (1 / β) ≤ y := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hy_ge1 ha_le1
        rw [subbotinR_apply]
        calc
          y ^ (1 / β) * Real.exp (-y) / TauCeti.lowerIncompleteGamma (1 / β) y
              ≤ (y * Real.exp (-y)) / (1 / 2) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le)
                  (by norm_num) hγ_ge
          _ = 2 * (y ^ (2 : ℕ) * Real.exp (-y)) * (1 - 1 / β) := by
                dsimp only [y]
                field_simp [heps_pos.ne']
          _ < 2 * (1 / 2) * (1 - 1 / β) := by
                gcongr
          _ = 1 - 1 / β := by ring
      have hR_gt := one_sub_inv_lt_subbotinCriticalParam_ratio hβ1 hβ2
      have hu_lt_y : subbotinCriticalParam β < y := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
        · have h1 : subbotinR (1 / β) y = subbotinR (1 / β) (subbotinCriticalParam β) :=
            congrArg (subbotinR (1 / β)) heq
          change 1 - 1 / β < subbotinR (1 / β) (subbotinCriticalParam β) at hR_gt
          linarith
        · exact absurd (hR_y_lt.trans hR_gt)
            (strictAntiOn_subbotinR ha_pos hy_pos hu_pos hlt).not_gt
      have hpow_ge : y ^ (1 / β - 1) ≤ subbotinCriticalParam β ^ (1 / β - 1) :=
        Real.rpow_le_rpow_of_nonpos hu_pos hu_lt_y.le (by linarith)
      have heq_base : (1 - 1 / β) ^ (1 - 1 / β) = y ^ (1 / β - 1) := by
        have hy_eq : y = (1 - 1 / β)⁻¹ := by
          dsimp only [y]
          rw [one_div]
        rw [hy_eq, Real.inv_rpow heps_pos.le, ← Real.rpow_neg heps_pos.le]
        congr 1
        ring
      rw [heq_base]
      exact hpow_ge
    · filter_upwards [hev_gt1, hev_u1] with β hβ1 hu1
      have ha_pos : 0 < 1 / β := one_div_pos.mpr (by linarith)
      have ha_lt1 : 1 / β < 1 := (div_lt_one (by linarith : 0 < β)).mpr hβ1
      exact Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
  have hden_tend : Tendsto (fun β : ℝ ↦ β * lam ^ (1 / β)) (𝓝[>] 1) (𝓝 lam) := by
    have hcont : ContinuousAt (fun β : ℝ ↦ β * lam ^ (1 / β)) 1 :=
      continuousAt_id.mul
        (continuousAt_const.rpow (continuousAt_const.div continuousAt_id one_ne_zero)
          (Or.inl hlam.ne'))
    have hval : (1 : ℝ) * lam ^ (1 / (1 : ℝ)) = lam := by simp
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    rwa [hval] at h
  have hfac : Tendsto (fun β : ℝ ↦
      TauCeti.regularizedGamma (1 / β) (subbotinCriticalParam β) *
        subbotinCriticalParam β ^ (1 / β - 1) / (β * lam ^ (1 / β)))
      (𝓝[>] 1) (𝓝 lam⁻¹) := by
    have h := (hP_one.mul hu_pow_one).div hden_tend hlam.ne'
    rw [mul_one, one_div] at h
    exact h
  refine hfac.congr' ?_
  filter_upwards [hev_gt1, hev_lt2] with β hβ1 hβ2
  exact (subbotin_below_two_kolmogorovFactor_alt hβ1 hβ2 hlam).symm

end ThresholdTransitions

end Papers.arxiv_2609_25380
