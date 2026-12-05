module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Ziheng Wang, Stijn Mast,
   Harald Haas, Iman Tavakkolnia, "Analytical Channel Modeling and Stability Aware Optimization
   of Optical Inter Satellite Links", arXiv:2609.17431 (v1), https://arxiv.org/abs/2609.17431.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2609_17431.ChannelModel
public import Papers.arxiv_2609_17431.GainDistribution
public import Papers.arxiv_2609_17431.LossDistributions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Outage Probability Analysis and High-Margin Asymptotics

Formalizes Section IV and Section V-A of Safi, Wang, Mast, Haas, and Tavakkolnia
(`arXiv:2609.17431v1`), deriving the closed-form outage probability from the composite channel gain
density and independent Rayleigh pointing jitter, rewriting it in link-margin form, and
establishing the high-margin asymptotic equivalence, relative error order, decay exponent
(weakest-link principle), and power offset with its imbalance saturation limit.

## Main declarations

- `outageProb`, `outageMarginProb`:
  closed-form outage probabilities in channel-gain threshold and link-margin coordinates,
  covering both asymmetric (`φ_tx ≠ φ_rx`) and symmetric (`φ_tx = φ_rx`) regimes.
- `outageProb_eq_asym`, `outageProb_eq_sym`, `outageProb_eq_outageMarginProb`,
  `outageMarginProb_strictAntiOn_Ici`:
  closed-form identities, margin equivalence, positivity, unit upper bound, and strict
  monotonicity with respect to link margin `M ≥ 1`.
- `integral_channelGainPDF_Ioc`, `prob_snr_outage_eq`, `prob_outage_eq_outageProb`,
  `prob_endToEndOutage_eq`:
  rigorous outage probability derivation from `channelGainPDF` and independent Rayleigh jitter.
- `powerOffset`, `outageMarginProb_asym_min_max`, `isEquivalent_outageMarginProb_asym`,
  `relError_outageMarginProb_isBigO`, `tendsto_outageDecayExponent`,
  `strictMonoOn_powerOffset_of_lt`, `tendsto_powerOffset_atTop`:
  high-margin asymptotic equivalence, relative error `O(M ^ (-(φ_max - φ_min)))`, weakest-link
  decay exponent `d = min φ_tx φ_rx`, and power-offset monotonicity and saturation limit `1`.

## Source correspondence

Corresponds to Section IV (`sec:outage`, Eqs. (20)--(23), `outage_simp`, `outage_symetric`) and
Section V-A (`sec:asymptotic`, Eqs. (24)--(29), `eq:outage_margin`, `eq:outage_asymptotic`,
`eq:diversity_def`, `eq:diversity_result`, `subsec:coding_gain`, `eq:coding_gain`,
`asymp_symetric`, `subsec:weakest_link`) of `OISL_Model_revised.tex`.

## Formalization Notes

None in Sections IV and V-A.
-/

namespace Papers.arxiv_2609_17431

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

public section

noncomputable section

/-! ### Closed-Form Outage Probability and Link-Margin Representations -/

/-- Closed-form outage probability `P_out(G_th) = Pr(G_ch < G_th)` as a function of peak gain
`G_peak`, threshold gain `G_th`, and terminal stability parameters `φ_tx`, `φ_rx`. -/
def outageProb (G_peak G_th φ_tx φ_rx : ℝ) : ℝ :=
  if G_th ≤ 0 then 0
  else if G_peak ≤ G_th then 1
  else if φ_tx = φ_rx then
    (G_th / G_peak) ^ φ_tx * (1 - φ_tx * Real.log (G_th / G_peak))
  else
    (φ_tx * (G_th / G_peak) ^ φ_rx - φ_rx * (G_th / G_peak) ^ φ_tx) / (φ_tx - φ_rx)

theorem outageProb_def (G_peak G_th φ_tx φ_rx : ℝ) :
    outageProb G_peak G_th φ_tx φ_rx =
      if G_th ≤ 0 then 0
      else if G_peak ≤ G_th then 1
      else if φ_tx = φ_rx then
        (G_th / G_peak) ^ φ_tx * (1 - φ_tx * Real.log (G_th / G_peak))
      else
        (φ_tx * (G_th / G_peak) ^ φ_rx - φ_rx * (G_th / G_peak) ^ φ_tx) / (φ_tx - φ_rx) := by
  rfl

theorem outageProb_of_nonpos {G_th : ℝ} (hth : G_th ≤ 0) (G_peak φ_tx φ_rx : ℝ) :
    outageProb G_peak G_th φ_tx φ_rx = 0 := by
  simp [outageProb_def, hth]

theorem outageProb_of_le {G_peak G_th : ℝ} (hth : 0 < G_th) (hle : G_peak ≤ G_th)
    (φ_tx φ_rx : ℝ) : outageProb G_peak G_th φ_tx φ_rx = 1 := by
  simp [outageProb_def, not_le.mpr hth, hle]

/-- Asymmetric closed-form outage probability for `0 < G_th ≤ G_peak` and `φ_tx ≠ φ_rx`. -/
theorem outageProb_eq_asym {G_peak G_th φ_tx φ_rx : ℝ} (hth : 0 < G_th) (hle : G_th ≤ G_peak)
    (hne : φ_tx ≠ φ_rx) :
    outageProb G_peak G_th φ_tx φ_rx =
      (φ_tx * (G_th / G_peak) ^ φ_rx - φ_rx * (G_th / G_peak) ^ φ_tx) / (φ_tx - φ_rx) := by
  have hG : 0 < G_peak := lt_of_lt_of_le hth hle
  by_cases hge : G_peak ≤ G_th
  · have heq : G_th = G_peak := le_antisymm hle hge
    rw [outageProb_of_le hth hge, heq, div_self hG.ne', Real.one_rpow, Real.one_rpow,
      mul_one, mul_one, div_self (sub_ne_zero.mpr hne)]
  · simp [outageProb_def, not_le.mpr hth, hge, hne]

/-- Symmetric closed-form outage probability for `0 < G_th ≤ G_peak` and `φ_tx = φ_rx = φ`. -/
theorem outageProb_eq_sym {G_peak G_th φ : ℝ} (hth : 0 < G_th) (hle : G_th ≤ G_peak) :
    outageProb G_peak G_th φ φ =
      (G_th / G_peak) ^ φ * (1 - φ * Real.log (G_th / G_peak)) := by
  have hG : 0 < G_peak := lt_of_lt_of_le hth hle
  by_cases hge : G_peak ≤ G_th
  · have heq : G_th = G_peak := le_antisymm hle hge
    rw [outageProb_of_le hth hge, heq, div_self hG.ne', Real.one_rpow, Real.log_one]
    ring
  · simp [outageProb_def, not_le.mpr hth, hge]

theorem outageProb_comm (G_peak G_th φ_tx φ_rx : ℝ) :
    outageProb G_peak G_th φ_rx φ_tx = outageProb G_peak G_th φ_tx φ_rx := by
  by_cases h1 : G_th ≤ 0
  · simp [outageProb_def, h1]
  · by_cases h2 : G_peak ≤ G_th
    · simp [outageProb_def, h1, h2]
    · by_cases hφ : φ_tx = φ_rx
      · subst hφ; rfl
      · simp only [outageProb_def, h1, h2, hφ, Ne.symm hφ, ↓reduceIte]
        field_simp [sub_ne_zero.mpr hφ, sub_ne_zero.mpr (Ne.symm hφ)]
        ring

/-- Closed-form outage probability `P_out(M)` parameterized by the link margin `M = G_peak / G_th`,
covering both asymmetric and symmetric terminal stability parameters. -/
def outageMarginProb (M φ_tx φ_rx : ℝ) : ℝ :=
  if M ≤ 1 then 1
  else if φ_tx = φ_rx then
    M ^ (-φ_tx) * (1 + φ_tx * Real.log M)
  else
    (φ_tx * M ^ (-φ_rx) - φ_rx * M ^ (-φ_tx)) / (φ_tx - φ_rx)

theorem outageMarginProb_def (M φ_tx φ_rx : ℝ) :
    outageMarginProb M φ_tx φ_rx =
      if M ≤ 1 then 1
      else if φ_tx = φ_rx then
        M ^ (-φ_tx) * (1 + φ_tx * Real.log M)
      else
        (φ_tx * M ^ (-φ_rx) - φ_rx * M ^ (-φ_tx)) / (φ_tx - φ_rx) := by
  rfl

theorem outageMarginProb_of_le_one {M : ℝ} (hM : M ≤ 1) (φ_tx φ_rx : ℝ) :
    outageMarginProb M φ_tx φ_rx = 1 := by
  simp [outageMarginProb_def, hM]

/-- Asymmetric link-margin outage formula for `M ≥ 1` and `φ_tx ≠ φ_rx`. -/
theorem outageMarginProb_eq_asym {M φ_tx φ_rx : ℝ} (hM : 1 ≤ M) (hne : φ_tx ≠ φ_rx) :
    outageMarginProb M φ_tx φ_rx =
      (φ_tx * M ^ (-φ_rx) - φ_rx * M ^ (-φ_tx)) / (φ_tx - φ_rx) := by
  by_cases hle : M ≤ 1
  · have heq : M = 1 := le_antisymm hle hM
    subst heq
    rw [outageMarginProb_of_le_one le_rfl, Real.one_rpow, Real.one_rpow, mul_one, mul_one,
      div_self (sub_ne_zero.mpr hne)]
  · simp [outageMarginProb_def, hle, hne]

/-- Symmetric link-margin outage formula for `M ≥ 1` and `φ_tx = φ_rx = φ`. -/
theorem outageMarginProb_eq_sym {M φ : ℝ} (hM : 1 ≤ M) :
    outageMarginProb M φ φ = M ^ (-φ) * (1 + φ * Real.log M) := by
  by_cases hle : M ≤ 1
  · have heq : M = 1 := le_antisymm hle hM
    subst heq
    rw [outageMarginProb_of_le_one le_rfl, Real.one_rpow, Real.log_one]
    ring
  · simp [outageMarginProb_def, hle]

theorem outageMarginProb_comm (M φ_tx φ_rx : ℝ) :
    outageMarginProb M φ_rx φ_tx = outageMarginProb M φ_tx φ_rx := by
  by_cases h1 : M ≤ 1
  · simp [outageMarginProb_def, h1]
  · by_cases hφ : φ_tx = φ_rx
    · subst hφ; rfl
    · simp only [outageMarginProb_def, h1, hφ, Ne.symm hφ, ↓reduceIte]
      field_simp [sub_ne_zero.mpr hφ, sub_ne_zero.mpr (Ne.symm hφ)]
      ring

/-- Equivalence between gain-threshold outage probability and link-margin outage probability
under `M = G_peak / G_th`. -/
theorem outageProb_eq_outageMarginProb {G_peak G_th : ℝ} (hth : 0 < G_th) (φ_tx φ_rx : ℝ) :
    outageProb G_peak G_th φ_tx φ_rx = outageMarginProb (G_peak / G_th) φ_tx φ_rx := by
  by_cases hle : G_peak ≤ G_th
  · rw [outageProb_of_le hth hle, outageMarginProb_of_le_one ((div_le_one hth).mpr hle)]
  · have hlt : G_th < G_peak := lt_of_not_ge hle
    have hM : 1 < G_peak / G_th := (one_lt_div hth).mpr hlt
    have hM_nn : 0 ≤ G_peak / G_th := (lt_trans zero_lt_one hM).le
    have hinv : G_th / G_peak = (G_peak / G_th)⁻¹ := (inv_div G_peak G_th).symm
    have hrpow : ∀ φ : ℝ, (G_th / G_peak) ^ φ = (G_peak / G_th) ^ (-φ) := fun φ ↦ by
      rw [hinv, Real.inv_rpow hM_nn, Real.rpow_neg hM_nn]
    have hlog : Real.log (G_th / G_peak) = -Real.log (G_peak / G_th) := by
      rw [hinv, Real.log_inv]
    by_cases hφ : φ_tx = φ_rx
    · subst hφ
      rw [outageProb_eq_sym hth hlt.le, outageMarginProb_eq_sym hM.le, hrpow, hlog]
      ring
    · rw [outageProb_eq_asym hth hlt.le hφ, outageMarginProb_eq_asym hM.le hφ, hrpow, hrpow]

/-- Positivity of `outageMarginProb M φ_tx φ_rx` for `M ≥ 1` and `φ_tx, φ_rx > 0`. -/
theorem outageMarginProb_pos_of_one_le {M φ_tx φ_rx : ℝ} (hM : 1 ≤ M) (htx : 0 < φ_tx)
    (hrx : 0 < φ_rx) : 0 < outageMarginProb M φ_tx φ_rx := by
  by_cases hle : M ≤ 1
  · rw [outageMarginProb_of_le_one hle]; exact one_pos
  · have hM_gt : 1 < M := lt_of_not_ge hle
    have hM_pos : 0 < M := lt_trans zero_lt_one hM_gt
    by_cases hφ : φ_tx = φ_rx
    · subst hφ
      rw [outageMarginProb_eq_sym hM]
      have hlog : 0 < Real.log M := Real.log_pos hM_gt
      exact mul_pos (Real.rpow_pos_of_pos hM_pos _) (by positivity)
    · suffices h : ∀ a b : ℝ, 0 < a → b < a →
          0 < (a * M ^ (-b) - b * M ^ (-a)) / (a - b) by
        rcases lt_trichotomy φ_tx φ_rx with hlt | heq | hgt
        · rw [← outageMarginProb_comm, outageMarginProb_eq_asym hM (Ne.symm hφ)]
          exact h φ_rx φ_tx hrx hlt
        · exact absurd heq hφ
        · rw [outageMarginProb_eq_asym hM hφ]
          exact h φ_tx φ_rx htx hgt
      intro a b ha hba
      have hrpow : M ^ (-a) < M ^ (-b) :=
        Real.rpow_lt_rpow_of_exponent_lt hM_gt (neg_lt_neg hba)
      have h1 : b * M ^ (-a) < a * M ^ (-a) :=
        mul_lt_mul_of_pos_right hba (Real.rpow_pos_of_pos hM_pos _)
      have h2 : a * M ^ (-a) < a * M ^ (-b) := mul_lt_mul_of_pos_left hrpow ha
      exact div_pos (by linarith) (sub_pos.mpr hba)

private lemma continuousOn_outageMarginProb_Ici {φ_tx φ_rx : ℝ} :
    ContinuousOn (fun M ↦ outageMarginProb M φ_tx φ_rx) (Ici 1) := by
  have hsub : Ici (1 : ℝ) ⊆ Ioi 0 := Ici_subset_Ioi.mpr zero_lt_one
  by_cases hφ : φ_tx = φ_rx
  · subst hφ
    have hcont : ContinuousOn (fun M : ℝ ↦ M ^ (-φ_tx) * (1 + φ_tx * Real.log M)) (Ioi 0) :=
      fun M hM ↦ ((Real.continuousAt_rpow_const M (-φ_tx) (Or.inl hM.ne')).mul
        (continuousAt_const.add
          (continuousAt_const.mul (Real.continuousAt_log hM.ne')))).continuousWithinAt
    exact (hcont.mono hsub).congr fun _ hM ↦ outageMarginProb_eq_sym hM
  · have hcont : ContinuousOn
        (fun M : ℝ ↦ (φ_tx * M ^ (-φ_rx) - φ_rx * M ^ (-φ_tx)) / (φ_tx - φ_rx)) (Ioi 0) :=
      fun M hM ↦ (((continuousAt_const.mul
        (Real.continuousAt_rpow_const M (-φ_rx) (Or.inl hM.ne'))).sub
        (continuousAt_const.mul
          (Real.continuousAt_rpow_const M (-φ_tx) (Or.inl hM.ne')))).div_const
        _).continuousWithinAt
    exact (hcont.mono hsub).congr fun _ hM ↦ outageMarginProb_eq_asym hM hφ

/-- Increasing the link margin `M ≥ 1` strictly reduces the outage probability whenever both
stability parameters are positive. -/
theorem outageMarginProb_strictAntiOn_Ici {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    StrictAntiOn (fun M ↦ outageMarginProb M φ_tx φ_rx) (Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) continuousOn_outageMarginProb_Ici ?_
  intro M hM
  rw [interior_Ici] at hM
  have hM_gt : 1 < M := hM
  have hM_pos : 0 < M := lt_trans zero_lt_one hM_gt
  by_cases hφ : φ_tx = φ_rx
  · subst hφ
    let g : ℝ → ℝ := fun x ↦ x ^ (-φ_tx) * (1 + φ_tx * Real.log x)
    have hpow := Real.hasDerivAt_rpow_const (p := -φ_tx) (Or.inl hM_pos.ne')
    have hlog : HasDerivAt (fun x : ℝ ↦ 1 + φ_tx * Real.log x) (φ_tx * M⁻¹) M :=
      ((hasDerivAt_const M (1 : ℝ)).fun_add
        ((Real.hasDerivAt_log hM_pos.ne').const_mul φ_tx)).congr_deriv (by ring)
    have hm : M ^ (-φ_tx) * M⁻¹ = M ^ (-φ_tx - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hM_pos]; ring_nf
    have hg : HasDerivAt g (-(φ_tx ^ 2) * M ^ (-φ_tx - 1) * Real.log M) M := by
      refine (hpow.mul hlog).congr_deriv ?_
      calc (-φ_tx * M ^ (-φ_tx - 1)) * (1 + φ_tx * Real.log M) + M ^ (-φ_tx) * (φ_tx * M⁻¹)
          = -φ_tx * M ^ (-φ_tx - 1) - φ_tx ^ 2 * M ^ (-φ_tx - 1) * Real.log M +
              φ_tx * (M ^ (-φ_tx) * M⁻¹) := by ring
        _ = -(φ_tx ^ 2) * M ^ (-φ_tx - 1) * Real.log M := by rw [hm]; ring
    have heq : (fun x ↦ outageMarginProb x φ_tx φ_tx) =ᶠ[𝓝 M] g :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hM_gt) fun _ hx ↦
        outageMarginProb_eq_sym (le_of_lt hx)
    rw [(hg.congr_of_eventuallyEq heq).deriv]
    have hpos : 0 < φ_tx ^ 2 * M ^ (-φ_tx - 1) * Real.log M :=
      mul_pos (mul_pos (sq_pos_of_pos htx) (Real.rpow_pos_of_pos hM_pos _)) (Real.log_pos hM_gt)
    linarith
  · let g : ℝ → ℝ := fun x ↦ (φ_tx * x ^ (-φ_rx) - φ_rx * x ^ (-φ_tx)) / (φ_tx - φ_rx)
    have hrx_d := Real.hasDerivAt_rpow_const (p := -φ_rx) (Or.inl hM_pos.ne')
    have htx_d := Real.hasDerivAt_rpow_const (p := -φ_tx) (Or.inl hM_pos.ne')
    have hg : HasDerivAt g
        (-(φ_tx * φ_rx / (φ_tx - φ_rx)) * (M ^ (-φ_rx - 1) - M ^ (-φ_tx - 1))) M :=
      (((hrx_d.const_mul φ_tx).sub (htx_d.const_mul φ_rx)).div_const
        (φ_tx - φ_rx)).congr_deriv (by ring)
    have heq : (fun x ↦ outageMarginProb x φ_tx φ_rx) =ᶠ[𝓝 M] g :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hM_gt) fun _ hx ↦
        outageMarginProb_eq_asym (le_of_lt hx) hφ
    rw [(hg.congr_of_eventuallyEq heq).deriv]
    rcases lt_trichotomy φ_tx φ_rx with hlt | heq' | hgt
    · have hexp : -φ_rx - 1 < -φ_tx - 1 := by linarith
      have hpos := mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg (mul_pos htx hrx) (sub_neg.mpr hlt))
        (sub_neg.mpr (Real.rpow_lt_rpow_of_exponent_lt hM_gt hexp))
      linarith
    · exact absurd heq' hφ
    · have hexp : -φ_tx - 1 < -φ_rx - 1 := by linarith
      have hpos := mul_pos (div_pos (mul_pos htx hrx) (sub_pos.mpr hgt))
        (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt hM_gt hexp))
      linarith

theorem outageMarginProb_lt_one_of_one_lt {M φ_tx φ_rx : ℝ} (hM : 1 < M) (htx : 0 < φ_tx)
    (hrx : 0 < φ_rx) : outageMarginProb M φ_tx φ_rx < 1 := by
  have h := outageMarginProb_strictAntiOn_Ici htx hrx (mem_Ici.mpr le_rfl) hM.le hM
  dsimp only at h
  rwa [outageMarginProb_of_le_one le_rfl] at h

theorem outageProb_nonneg {G_peak G_th φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    0 ≤ outageProb G_peak G_th φ_tx φ_rx := by
  by_cases hth : G_th ≤ 0
  · rw [outageProb_of_nonpos hth]
  · have hth_pos : 0 < G_th := lt_of_not_ge hth
    by_cases hle : G_peak ≤ G_th
    · rw [outageProb_of_le hth_pos hle]; exact zero_le_one
    · rw [outageProb_eq_outageMarginProb hth_pos]
      exact (outageMarginProb_pos_of_one_le
        ((one_le_div hth_pos).mpr (lt_of_not_ge hle).le) htx hrx).le

theorem outageProb_le_one {G_peak G_th φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    outageProb G_peak G_th φ_tx φ_rx ≤ 1 := by
  by_cases hth : G_th ≤ 0
  · rw [outageProb_of_nonpos hth]; exact zero_le_one
  · have hth_pos : 0 < G_th := lt_of_not_ge hth
    by_cases hle : G_peak ≤ G_th
    · rw [outageProb_of_le hth_pos hle]
    · rw [outageProb_eq_outageMarginProb hth_pos]
      exact (outageMarginProb_lt_one_of_one_lt
        ((one_lt_div hth_pos).mpr (lt_of_not_ge hle)) htx hrx).le

/-! ### Probabilistic Derivation from `channelGainPDF` and Rayleigh Jitter -/

/-- Exact integral of the composite channel gain PDF `channelGainPDF G_peak φ_tx φ_rx` over
`(0, G_th]` equals `outageProb G_peak G_th φ_tx φ_rx`. -/
theorem integral_channelGainPDF_Ioc {G_peak G_th φ_tx φ_rx : ℝ} (hG : 0 < G_peak)
    (htx : 0 < φ_tx) (hrx : 0 < φ_rx) (hth : 0 < G_th) (hle : G_th ≤ G_peak) :
    (∫ g in Ioc 0 G_th, channelGainPDF G_peak φ_tx φ_rx g) =
      outageProb G_peak G_th φ_tx φ_rx := by
  have hind : (∫ g in Ioc 0 G_th, channelGainPDF G_peak φ_tx φ_rx g) =
      (1 / G_peak) *
        ∫ g, (Ioc 0 (G_th / G_peak)).indicator (productLossPDF φ_tx φ_rx) (g / G_peak) := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    have hmem : g ∈ Ioc 0 G_th ↔ g / G_peak ∈ Ioc 0 (G_th / G_peak) := by
      simp only [mem_Ioc, div_pos_iff_of_pos_right hG, div_le_div_iff_of_pos_right hG]
    by_cases hg : g ∈ Ioc 0 G_th
    · simp [indicator, hg, hmem.mp hg, channelGainPDF_def]
    · simp [indicator, hg, hmem.not.mp hg]
  have hscale : (∫ g in Ioc 0 G_th, channelGainPDF G_peak φ_tx φ_rx g) =
      ∫ z in Ioc 0 (G_th / G_peak), productLossPDF φ_tx φ_rx z := by
    rw [hind, Measure.integral_comp_div _ G_peak, abs_of_pos hG, smul_eq_mul,
      integral_indicator measurableSet_Ioc]
    field_simp [hG.ne']
  rw [hscale, integral_productLossPDF_Ioc htx hrx (div_pos hth hG) ((div_le_one hG).mpr hle)]
  split_ifs with hφ
  · subst hφ; exact (outageProb_eq_sym hth hle).symm
  · exact (outageProb_eq_asym hth hle hφ).symm

/-- Equivalently expressing SNR outage `Pr(γ < γ_th)` in terms of instantaneous channel gain
`Pr(G_ch < G_th)` when `γ = c * G_ch` and `γ_th = c * G_th` with `c > 0`. -/
theorem prob_snr_outage_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {γ G_ch : Ω → ℝ} {c G_th γ_th : ℝ} (hc : 0 < c) (hγ : ∀ ω, γ ω = c * G_ch ω)
    (hth : γ_th = c * G_th) :
    P.real {ω | γ ω < γ_th} = P.real {ω | G_ch ω < G_th} := by
  congr 1; ext ω; simp only [mem_ofPred_eq, hγ, hth, mul_lt_mul_iff_right₀ hc]

private lemma channelGainPDF_eq_zero_of_nonpos {G_peak φ_tx φ_rx g : ℝ} (hG : 0 < G_peak)
    (hg : g ≤ 0) : channelGainPDF G_peak φ_tx φ_rx g = 0 := by
  have hdiv : g / G_peak ≤ 0 := div_nonpos_of_nonpos_of_nonneg hg hG.le
  rw [channelGainPDF_def, productLossPDF_def, symProductLossPDF_def, asymProductLossPDF_def]
  split_ifs with h1 h2 h3
  · exact absurd h2.1 (not_lt.mpr hdiv)
  · simp
  · exact absurd h3.1 (not_lt.mpr hdiv)
  · simp

private lemma channelGainPDF_eq_zero_of_lt {G_peak φ_tx φ_rx g : ℝ} (hG : 0 < G_peak)
    (hg : G_peak < g) : channelGainPDF G_peak φ_tx φ_rx g = 0 := by
  have hdiv : 1 < g / G_peak := (one_lt_div hG).mpr hg
  rw [channelGainPDF_def, productLossPDF_def, symProductLossPDF_def, asymProductLossPDF_def]
  split_ifs with h1 h2 h3
  · exact absurd (h2.2.trans_lt hdiv) (lt_irrefl _)
  · simp
  · exact absurd (h3.2.trans_lt hdiv) (lt_irrefl _)
  · simp

/-- Outage probability of any channel gain `G_ch` distributed according to `channelGainPDF` equals
`outageProb G_peak G_th φ_tx φ_rx` for every threshold `G_th : ℝ`. -/
theorem prob_outage_eq_outageProb {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {G_ch : Ω → ℝ} {G_peak φ_tx φ_rx : ℝ} (hG : 0 < G_peak) (htx : 0 < φ_tx)
    (hrx : 0 < φ_rx)
    (hGch : HasLaw G_ch
      (volume.withDensity (fun g ↦ ENNReal.ofReal (channelGainPDF G_peak φ_tx φ_rx g))) P)
    (G_th : ℝ) :
    P.real {ω | G_ch ω < G_th} = outageProb G_peak G_th φ_tx φ_rx := by
  let ν : Measure ℝ :=
    volume.withDensity (fun g ↦ ENNReal.ofReal (channelGainPDF G_peak φ_tx φ_rx g))
  rw [hGch.measureReal_eq measurableSet_Iio, measureReal_def]
  change (ν (Iio G_th)).toReal = _
  have hsing : ∀ x : ℝ, ν {x} = 0 := fun x ↦ by
    rw [withDensity_apply _ (measurableSet_singleton x)]
    exact setLIntegral_measure_zero _ _ (measure_singleton x)
  by_cases hth0 : G_th ≤ 0
  · have hν0 : ν (Iio G_th) = 0 := by
      rw [withDensity_apply _ measurableSet_Iio]
      refine setLIntegral_eq_zero measurableSet_Iio fun g hg ↦ ?_
      simp [channelGainPDF_eq_zero_of_nonpos hG (le_trans (le_of_lt hg) hth0)]
    rw [hν0, ENNReal.toReal_zero, outageProb_of_nonpos hth0]
  · have hth_pos : 0 < G_th := lt_of_not_ge hth0
    by_cases hle : G_peak ≤ G_th
    · have hν_univ : ν univ = 1 := by
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_channelGainPDF hG htx hrx)
            (ae_of_all _ (channelGainPDF_nonneg hG.le htx hrx)),
          integral_channelGainPDF hG htx hrx, ENNReal.ofReal_one]
      have hν_compl : ν (Iio G_th)ᶜ = 0 := by
        have hsub : (Iio G_th)ᶜ ⊆ Ioi G_peak ∪ {G_peak} := fun g hg ↦
          (lt_or_eq_of_le (le_trans hle (not_lt.mp hg))).imp id Eq.symm
        have hIoi0 : ν (Ioi G_peak) = 0 := by
          rw [withDensity_apply _ measurableSet_Ioi]
          exact setLIntegral_eq_zero measurableSet_Ioi fun g hg ↦
            by simp [channelGainPDF_eq_zero_of_lt hG hg]
        exact measure_mono_null hsub (measure_union_null hIoi0 (hsing G_peak))
      have hsum := measure_add_measure_compl (s := Iio G_th) measurableSet_Iio (μ := ν)
      rw [hν_compl, add_zero, hν_univ] at hsum
      rw [hsum, ENNReal.toReal_one, outageProb_of_le hth_pos hle]
    · have hlt : G_th < G_peak := lt_of_not_ge hle
      have hnonpos : ν (Iic 0) = 0 := by
        rw [withDensity_apply _ measurableSet_Iic]
        exact setLIntegral_eq_zero measurableSet_Iic fun g hg ↦
          by simp [channelGainPDF_eq_zero_of_nonpos hG hg]
      have hIio_eq_Iic : ν (Iio G_th) = ν (Iic G_th) := by
        have hu : Iio G_th ∪ {G_th} = Iic G_th := by ext x; simp [le_iff_lt_or_eq]
        rw [← hu, measure_union (disjoint_singleton_right.mpr self_notMem_Iio)
          (measurableSet_singleton _), hsing, add_zero]
      have hIoc_eq_Iic : ν (Ioc 0 G_th) = ν (Iic G_th) := by
        have hu : Iic (0 : ℝ) ∪ Ioc 0 G_th = Iic G_th := Iic_union_Ioc_eq_Iic hth_pos.le
        have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 G_th) :=
          Set.disjoint_left.mpr fun _ hx hy ↦ not_lt.mpr hx hy.1
        rw [← hu, measure_union hdisj measurableSet_Ioc, hnonpos, zero_add]
      rw [hIio_eq_Iic, ← hIoc_eq_Iic, withDensity_apply _ measurableSet_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal
          (integrable_channelGainPDF hG htx hrx).integrableOn
          (ae_of_all _ (channelGainPDF_nonneg hG.le htx hrx)),
        ENNReal.toReal_ofReal (integral_nonneg (channelGainPDF_nonneg hG.le htx hrx)),
        integral_channelGainPDF_Ioc hG htx hrx hth_pos hlt.le]

/-- Closed-form SNR outage probability `Pr(γ < γ_th)` for `γ = c * G_ch` and `γ_th = c * G_th`
with `c > 0`. -/
theorem prob_snr_outage_eq_outageProb {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {γ G_ch : Ω → ℝ} {c G_peak G_th γ_th φ_tx φ_rx : ℝ} (hc : 0 < c)
    (hγ : ∀ ω, γ ω = c * G_ch ω) (hth : γ_th = c * G_th) (hG : 0 < G_peak)
    (htx : 0 < φ_tx) (hrx : 0 < φ_rx)
    (hGch : HasLaw G_ch
      (volume.withDensity (fun g ↦ ENNReal.ofReal (channelGainPDF G_peak φ_tx φ_rx g))) P) :
    P.real {ω | γ ω < γ_th} = outageProb G_peak G_th φ_tx φ_rx := by
  rw [prob_snr_outage_eq P hc hγ hth, prob_outage_eq_outageProb hG htx hrx hGch]

/-- End-to-end outage probability directly from independent Rayleigh pointing errors
`Θ_tx ~ Rayleigh(σ_tx)` and `Θ_rx ~ Rayleigh(σ_rx)` through the Gaussian main-lobe model. -/
theorem prob_endToEndOutage_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Θ_tx Θ_rx : Ω → ℝ} {G_peak θ_div θ_fov σ_tx σ_rx : ℝ} (hG : 0 < G_peak)
    (hdiv : 0 < θ_div) (hfov : 0 < θ_fov) (hstx : 0 < σ_tx) (hsrx : 0 < σ_rx)
    (hind : IndepFun Θ_tx Θ_rx P) (hΘ_tx : HasLaw Θ_tx (rayleighMeasure σ_tx) P)
    (hΘ_rx : HasLaw Θ_rx (rayleighMeasure σ_rx) P) (G_th : ℝ) :
    P.real {ω | instChannelGain G_peak
      (gaussPointingLoss (txPointingGainParam θ_div) (Θ_tx ω))
      (gaussPointingLoss (rxPointingGainParam θ_fov) (Θ_rx ω)) < G_th} =
      outageProb G_peak G_th (txStabilityParam θ_div σ_tx) (rxStabilityParam θ_fov σ_rx) :=
  prob_outage_eq_outageProb hG (txStabilityParam_pos hdiv.ne' hstx)
    (rxStabilityParam_pos hfov.ne' hsrx)
    (hasLaw_endToEndChannelGain hG hdiv hfov hstx hsrx hind hΘ_tx hΘ_rx) G_th

/-- End-to-end outage probability in link-margin form `M = G_peak / G_th` for `G_th > 0`. -/
theorem prob_endToEndOutage_eq_margin {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Θ_tx Θ_rx : Ω → ℝ} {G_peak θ_div θ_fov σ_tx σ_rx G_th : ℝ} (hG : 0 < G_peak)
    (hdiv : 0 < θ_div) (hfov : 0 < θ_fov) (hstx : 0 < σ_tx) (hsrx : 0 < σ_rx)
    (hind : IndepFun Θ_tx Θ_rx P) (hΘ_tx : HasLaw Θ_tx (rayleighMeasure σ_tx) P)
    (hΘ_rx : HasLaw Θ_rx (rayleighMeasure σ_rx) P) (hth : 0 < G_th) :
    P.real {ω | instChannelGain G_peak
      (gaussPointingLoss (txPointingGainParam θ_div) (Θ_tx ω))
      (gaussPointingLoss (rxPointingGainParam θ_fov) (Θ_rx ω)) < G_th} =
      outageMarginProb (G_peak / G_th)
        (txStabilityParam θ_div σ_tx) (rxStabilityParam θ_fov σ_rx) := by
  rw [prob_endToEndOutage_eq hG hdiv hfov hstx hsrx hind hΘ_tx hΘ_rx G_th,
    outageProb_eq_outageMarginProb hth]

/-! ### High-Margin Asymptotics, Decay Exponent, and Power Offset -/

/-- Asymptotic power offset `G_c = (φ_max / |φ_tx - φ_rx|) ^ (-(1 / φ_min))` governing the
horizontal shift of the high-margin outage curve in the asymmetric regime. -/
def powerOffset (φ_tx φ_rx : ℝ) : ℝ :=
  (max φ_tx φ_rx / |φ_tx - φ_rx|) ^ (-(1 / min φ_tx φ_rx))

theorem powerOffset_def (φ_tx φ_rx : ℝ) :
    powerOffset φ_tx φ_rx = (max φ_tx φ_rx / |φ_tx - φ_rx|) ^ (-(1 / min φ_tx φ_rx)) := by
  rfl

theorem powerOffset_comm (φ_tx φ_rx : ℝ) :
    powerOffset φ_rx φ_tx = powerOffset φ_tx φ_rx := by
  rw [powerOffset_def, powerOffset_def, max_comm, min_comm, abs_sub_comm]

theorem powerOffset_pos {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hne : φ_tx ≠ φ_rx) :
    0 < powerOffset φ_tx φ_rx := by
  rw [powerOffset_def]
  exact Real.rpow_pos_of_pos
    (div_pos (lt_max_of_lt_left htx) (abs_pos.mpr (sub_ne_zero.mpr hne))) _

theorem powerOffset_lt_one {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx)
    (hne : φ_tx ≠ φ_rx) : powerOffset φ_tx φ_rx < 1 := by
  rw [powerOffset_def]
  have hmin : 0 < min φ_tx φ_rx := lt_min htx hrx
  have habs_eq : |φ_tx - φ_rx| = max φ_tx φ_rx - min φ_tx φ_rx := by
    rcases le_total φ_tx φ_rx with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h, max_eq_right h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h, max_eq_left h]
  have habs_pos : 0 < |φ_tx - φ_rx| := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact Real.rpow_lt_one_of_one_lt_of_neg ((one_lt_div habs_pos).mpr (by linarith))
    (neg_lt_zero.mpr (one_div_pos.mpr hmin))

/-- Algebraic identity `(G_c * M) ^ (-φ_min) = (φ_max / |φ_tx - φ_rx|) * M ^ (-φ_min)`. -/
theorem powerOffset_rewrite {φ_tx φ_rx M : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx)
    (hne : φ_tx ≠ φ_rx) (hM : 0 ≤ M) :
    (powerOffset φ_tx φ_rx * M) ^ (-min φ_tx φ_rx) =
      (max φ_tx φ_rx / |φ_tx - φ_rx|) * M ^ (-min φ_tx φ_rx) := by
  have hmin : 0 < min φ_tx φ_rx := lt_min htx hrx
  have hbase_nn : 0 ≤ max φ_tx φ_rx / |φ_tx - φ_rx| :=
    (div_pos (lt_max_of_lt_left htx) (abs_pos.mpr (sub_ne_zero.mpr hne))).le
  rw [Real.mul_rpow (powerOffset_pos htx hne).le hM, powerOffset_def,
    ← Real.rpow_mul hbase_nn]
  have hexp : -(1 / min φ_tx φ_rx) * -min φ_tx φ_rx = 1 := by field_simp [hmin.ne']
  rw [hexp, Real.rpow_one]

/-- Decomposition of `outageMarginProb M φ_tx φ_rx` into dominant `M ^ (-φ_min)` and subleading
`M ^ (-φ_max)` terms for `M ≥ 1` and `φ_tx ≠ φ_rx`. -/
theorem outageMarginProb_asym_min_max {M φ_tx φ_rx : ℝ} (hM : 1 ≤ M) (hne : φ_tx ≠ φ_rx) :
    outageMarginProb M φ_tx φ_rx =
      (max φ_tx φ_rx / |φ_tx - φ_rx|) * M ^ (-min φ_tx φ_rx) -
        (min φ_tx φ_rx / |φ_tx - φ_rx|) * M ^ (-max φ_tx φ_rx) := by
  rw [outageMarginProb_eq_asym hM hne]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have habs : |φ_tx - φ_rx| = φ_rx - φ_tx := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
    rw [max_eq_right hlt.le, min_eq_left hlt.le, habs]
    field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr (Ne.symm hne)]
    ring
  · rw [max_eq_left hgt.le, min_eq_right hgt.le, abs_of_pos (sub_pos.mpr hgt)]
    ring

private lemma ratio_outageMarginProb_asym_eq {M φ_tx φ_rx : ℝ} (hM : 1 ≤ M) (htx : 0 < φ_tx)
    (hne : φ_tx ≠ φ_rx) :
    outageMarginProb M φ_tx φ_rx /
        ((max φ_tx φ_rx / |φ_tx - φ_rx|) * M ^ (-min φ_tx φ_rx)) =
      1 - (min φ_tx φ_rx / max φ_tx φ_rx) * M ^ (-(max φ_tx φ_rx - min φ_tx φ_rx)) := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hmax : 0 < max φ_tx φ_rx := lt_max_of_lt_left htx
  have habs : 0 < |φ_tx - φ_rx| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hpow : M ^ (-min φ_tx φ_rx) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
  have hdiff : M ^ (-max φ_tx φ_rx) / M ^ (-min φ_tx φ_rx) =
      M ^ (-(max φ_tx φ_rx - min φ_tx φ_rx)) := by
    rw [← Real.rpow_sub hM_pos]; congr 1; ring
  rw [outageMarginProb_asym_min_max hM hne, sub_div,
    div_self (mul_ne_zero (div_pos hmax habs).ne' hpow), ← hdiff]
  field_simp [hmax.ne', habs.ne', hpow]

private lemma tendsto_ratio_outageMarginProb_asym {φ_tx φ_rx : ℝ} (hne : φ_tx ≠ φ_rx) :
    Tendsto
      (fun M : ℝ ↦ 1 - (min φ_tx φ_rx / max φ_tx φ_rx) *
        M ^ (-(max φ_tx φ_rx - min φ_tx φ_rx)))
      atTop (𝓝 1) := by
  have hgap : 0 < max φ_tx φ_rx - min φ_tx φ_rx := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le, min_eq_left hlt.le]; linarith
    · rw [max_eq_left hgt.le, min_eq_right hgt.le]; linarith
  have hpow0 := tendsto_rpow_neg_atTop hgap
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow0)

/-- High-margin asymptotic equivalence `P_out(M) ~ (φ_max / |φ_tx - φ_rx|) * M ^ (-φ_min)` as
`M → ∞` for distinct positive stability parameters. -/
theorem isEquivalent_outageMarginProb_asym {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx)
    (hne : φ_tx ≠ φ_rx) :
    Asymptotics.IsEquivalent atTop (fun M ↦ outageMarginProb M φ_tx φ_rx)
      (fun M ↦ (max φ_tx φ_rx / |φ_tx - φ_rx|) * M ^ (-min φ_tx φ_rx)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine (tendsto_ratio_outageMarginProb_asym hne).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
  exact (ratio_outageMarginProb_asym_eq hM htx hne).symm

/-- High-margin asymptotic equivalence in power-offset form `P_out(M) ~ (G_c * M) ^ (-φ_min)`. -/
theorem isEquivalent_outageMarginProb_powerOffset {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx)
    (hrx : 0 < φ_rx) (hne : φ_tx ≠ φ_rx) :
    Asymptotics.IsEquivalent atTop (fun M ↦ outageMarginProb M φ_tx φ_rx)
      (fun M ↦ (powerOffset φ_tx φ_rx * M) ^ (-min φ_tx φ_rx)) := by
  refine (isEquivalent_outageMarginProb_asym htx hne).trans ?_
  refine Filter.EventuallyEq.isEquivalent ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  exact (powerOffset_rewrite htx hrx hne hM).symm

/-- Relative error of the high-margin asymptotic formula with respect to the exact outage
probability scales as `O(M ^ (-(φ_max - φ_min)))`. -/
theorem relError_outageMarginProb_isBigO {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx)
    (hne : φ_tx ≠ φ_rx) :
    (fun M : ℝ ↦
      ((max φ_tx φ_rx / |φ_tx - φ_rx|) * M ^ (-min φ_tx φ_rx) - outageMarginProb M φ_tx φ_rx) /
        outageMarginProb M φ_tx φ_rx)
      =O[atTop] fun M : ℝ ↦ M ^ (-(max φ_tx φ_rx - min φ_tx φ_rx)) := by
  let A : ℝ → ℝ := fun M ↦ (max φ_tx φ_rx / |φ_tx - φ_rx|) * M ^ (-min φ_tx φ_rx)
  have hratio : Tendsto (fun M ↦ outageMarginProb M φ_tx φ_rx / A M) atTop (𝓝 1) := by
    refine (tendsto_ratio_outageMarginProb_asym hne).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
    exact (ratio_outageMarginProb_asym_eq hM htx hne).symm
  refine Asymptotics.IsBigO.of_bound (2 * (min φ_tx φ_rx / max φ_tx φ_rx)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hratio.eventually (le_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
    with M hM (hhalf : (1 / 2 : ℝ) ≤ outageMarginProb M φ_tx φ_rx / A M)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hmin : 0 < min φ_tx φ_rx := lt_min htx hrx
  have hmax : 0 < max φ_tx φ_rx := lt_max_of_lt_left htx
  have hA_pos : 0 < A M :=
    mul_pos (div_pos hmax (abs_pos.mpr (sub_ne_zero.mpr hne))) (Real.rpow_pos_of_pos hM_pos _)
  have hP_pos : 0 < outageMarginProb M φ_tx φ_rx := outageMarginProb_pos_of_one_le hM htx hrx
  have herr_id : (A M - outageMarginProb M φ_tx φ_rx) / outageMarginProb M φ_tx φ_rx =
      ((1 - outageMarginProb M φ_tx φ_rx / A M) / (outageMarginProb M φ_tx φ_rx / A M)) := by
    field_simp [hA_pos.ne', hP_pos.ne']
  have hsub_eq : 1 - outageMarginProb M φ_tx φ_rx / A M =
      (min φ_tx φ_rx / max φ_tx φ_rx) * M ^ (-(max φ_tx φ_rx - min φ_tx φ_rx)) := by
    rw [ratio_outageMarginProb_asym_eq hM htx hne]; ring
  have hpow_pos : 0 < M ^ (-(max φ_tx φ_rx - min φ_tx φ_rx)) :=
    Real.rpow_pos_of_pos hM_pos _
  have hnum_nn : 0 ≤ 1 - outageMarginProb M φ_tx φ_rx / A M := by
    rw [hsub_eq]; exact mul_nonneg (div_pos hmin hmax).le hpow_pos.le
  rw [herr_id, Real.norm_of_nonneg (div_nonneg hnum_nn (div_pos hP_pos hA_pos).le),
    Real.norm_of_nonneg hpow_pos.le, hsub_eq, div_le_iff₀ (div_pos hP_pos hA_pos)]
  calc (min φ_tx φ_rx / max φ_tx φ_rx) * M ^ (-(max φ_tx φ_rx - min φ_tx φ_rx))
      = 2 * (min φ_tx φ_rx / max φ_tx φ_rx) * M ^ (-(max φ_tx φ_rx - min φ_tx φ_rx)) *
          (1 / 2) := by ring
    _ ≤ 2 * (min φ_tx φ_rx / max φ_tx φ_rx) * M ^ (-(max φ_tx φ_rx - min φ_tx φ_rx)) *
          (outageMarginProb M φ_tx φ_rx / A M) := by gcongr

private lemma tendsto_log_one_add_mul_div {φ : ℝ} (hφ : 0 < φ) :
    Tendsto (fun u : ℝ ↦ Real.log (1 + φ * u) / u) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
  have hcomp : Tendsto (fun u : ℝ ↦ Real.log (1 + φ * u) / (1 + φ * u)) atTop (𝓝 0) :=
    hlog_div.comp (tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hφ))
  have hmul : Tendsto
      (fun u : ℝ ↦ (Real.log (1 + φ * u) / (1 + φ * u)) * (u⁻¹ + φ)) atTop (𝓝 (0 * (0 + φ))) :=
    hcomp.mul (tendsto_inv_atTop_zero.add tendsto_const_nhds)
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have h1u : 1 + φ * u ≠ 0 := by positivity
  have hfac : u⁻¹ + φ = (1 + φ * u) / u := by field_simp [hu.ne']
  rw [hfac, div_mul_div_cancel₀ h1u]

private lemma tendsto_outageDecayExponent_sym {φ : ℝ} (hφ : 0 < φ) :
    Tendsto (fun M : ℝ ↦ -(Real.log (outageMarginProb M φ φ) / Real.log M)) atTop (𝓝 φ) := by
  have hsub : Tendsto (fun M : ℝ ↦ φ - Real.log (1 + φ * Real.log M) / Real.log M)
      atTop (𝓝 (φ - 0)) :=
    tendsto_const_nhds.sub ((tendsto_log_one_add_mul_div hφ).comp Real.tendsto_log_atTop)
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
  have hM_pos : 0 < M := lt_trans zero_lt_one hM
  have hlog_pos : 0 < Real.log M := Real.log_pos hM
  have hlin_pos : 0 < 1 + φ * Real.log M := by positivity
  rw [outageMarginProb_eq_sym hM.le,
    Real.log_mul (Real.rpow_pos_of_pos hM_pos _).ne' hlin_pos.ne', Real.log_rpow hM_pos]
  field_simp [hlog_pos.ne']
  ring

private lemma tendsto_outageDecayExponent_asym {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx)
    (hne : φ_tx ≠ φ_rx) :
    Tendsto (fun M : ℝ ↦ -(Real.log (outageMarginProb M φ_tx φ_rx) / Real.log M))
      atTop (𝓝 (min φ_tx φ_rx)) := by
  let C : ℝ := max φ_tx φ_rx / |φ_tx - φ_rx|
  have hC_pos : 0 < C := div_pos (lt_max_of_lt_left htx) (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hlog_ratio : Tendsto
      (fun M : ℝ ↦ Real.log (1 - (min φ_tx φ_rx / max φ_tx φ_rx) *
        M ^ (-(max φ_tx φ_rx - min φ_tx φ_rx)))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp
        (tendsto_ratio_outageMarginProb_asym hne)
  have hlim : Tendsto
      (fun M : ℝ ↦ min φ_tx φ_rx - Real.log C / Real.log M -
        Real.log (1 - (min φ_tx φ_rx / max φ_tx φ_rx) *
          M ^ (-(max φ_tx φ_rx - min φ_tx φ_rx))) / Real.log M)
      atTop (𝓝 (min φ_tx φ_rx - 0 - 0)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)).sub
      (hlog_ratio.div_atTop Real.tendsto_log_atTop)
  rw [sub_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
  have hM_pos : 0 < M := lt_trans zero_lt_one hM
  have hP_pos : 0 < outageMarginProb M φ_tx φ_rx := outageMarginProb_pos_of_one_le hM.le htx hrx
  have hA_pos : 0 < C * M ^ (-min φ_tx φ_rx) := mul_pos hC_pos (Real.rpow_pos_of_pos hM_pos _)
  have hR_eq := ratio_outageMarginProb_asym_eq hM.le htx hne
  change outageMarginProb M φ_tx φ_rx / (C * M ^ (-min φ_tx φ_rx)) = _ at hR_eq
  have hR_pos : 0 < 1 - (min φ_tx φ_rx / max φ_tx φ_rx) *
      M ^ (-(max φ_tx φ_rx - min φ_tx φ_rx)) := hR_eq ▸ div_pos hP_pos hA_pos
  have hP_eq : outageMarginProb M φ_tx φ_rx =
      (C * M ^ (-min φ_tx φ_rx)) *
        (1 - (min φ_tx φ_rx / max φ_tx φ_rx) * M ^ (-(max φ_tx φ_rx - min φ_tx φ_rx))) := by
    rw [← hR_eq, mul_div_cancel₀ _ hA_pos.ne']
  rw [hP_eq, Real.log_mul hA_pos.ne' hR_pos.ne',
    Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hM_pos _).ne', Real.log_rpow hM_pos]
  field_simp [(Real.log_pos hM).ne']
  ring

/-- Weakest-link principle: for all positive stability parameters `φ_tx` and `φ_rx` (covering
both asymmetric and symmetric regimes), the asymptotic decay exponent equals `min φ_tx φ_rx`. -/
theorem tendsto_outageDecayExponent {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    Tendsto (fun M : ℝ ↦ -(Real.log (outageMarginProb M φ_tx φ_rx) / Real.log M))
      atTop (𝓝 (min φ_tx φ_rx)) := by
  by_cases hφ : φ_tx = φ_rx
  · subst hφ; simpa [min_self] using tendsto_outageDecayExponent_sym htx
  · exact tendsto_outageDecayExponent_asym htx hrx hφ

/-- Improving the stability parameter `φ_max > φ_min` of the stronger terminal strictly increases
the asymptotic power offset `powerOffset φ_min φ_max`. -/
theorem strictMonoOn_powerOffset_of_lt {φ_min : ℝ} (hmin : 0 < φ_min) :
    StrictMonoOn (fun φ_max ↦ powerOffset φ_min φ_max) (Ioi φ_min) := by
  intro a ha b hb hab
  dsimp only
  have hadiff : 0 < a - φ_min := sub_pos.mpr ha
  have hbdiff : 0 < b - φ_min := sub_pos.mpr hb
  have heq : ∀ x, φ_min < x → powerOffset φ_min x = (x / (x - φ_min)) ^ (-(1 / φ_min)) := by
    intro x hx
    rw [powerOffset_def, max_eq_right hx.le, min_eq_left hx.le, abs_of_neg (sub_neg.mpr hx)]
    ring_nf
  rw [heq a ha, heq b hb]
  have hbase_lt : b / (b - φ_min) < a / (a - φ_min) := by
    have h1 : b / (b - φ_min) = 1 + φ_min / (b - φ_min) := by field_simp [hbdiff.ne']; ring
    have h2 : a / (a - φ_min) = 1 + φ_min / (a - φ_min) := by field_simp [hadiff.ne']; ring
    rw [h1, h2]
    linarith [div_lt_div_of_pos_left hmin hadiff (by linarith : a - φ_min < b - φ_min)]
  exact Real.rpow_lt_rpow_of_neg (div_pos (lt_trans hmin hb) hbdiff) hbase_lt
    (neg_lt_zero.mpr (one_div_pos.mpr hmin))

/-- Saturation insight: in the highly imbalanced regime (`φ_max → ∞` for fixed `φ_min > 0`), the
power offset converges to `1`, showing that further stabilizing the stronger terminal yields
diminishing horizontal gains. -/
theorem tendsto_powerOffset_atTop {φ_min : ℝ} (hmin : 0 < φ_min) :
    Tendsto (fun φ_max ↦ powerOffset φ_min φ_max) atTop (𝓝 1) := by
  have hratio : Tendsto (fun φ_max : ℝ ↦ (1 - φ_min / φ_max)⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num)
  rw [sub_zero, inv_one] at hratio
  have hpow : Tendsto (fun φ_max : ℝ ↦ ((1 - φ_min / φ_max)⁻¹) ^ (-(1 / φ_min)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (-(1 / φ_min)) (Or.inl one_ne_zero)).tendsto.comp hratio
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop φ_min] with φ_max hgt
  have hpos : 0 < φ_max := lt_trans hmin hgt
  have hdiff : φ_max - φ_min ≠ 0 := (sub_pos.mpr hgt).ne'
  rw [powerOffset_def, max_eq_right hgt.le, min_eq_left hgt.le, abs_of_neg (sub_neg.mpr hgt)]
  congr 1
  rw [show -(φ_min - φ_max) = φ_max - φ_min by ring]
  field_simp [hpos.ne', hdiff]

end

end

end Papers.arxiv_2609_17431
