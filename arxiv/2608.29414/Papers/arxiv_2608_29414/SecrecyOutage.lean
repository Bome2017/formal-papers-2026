module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Adil, Pranavkumar Pathak, Salman
   A. Alqahtani, "Secrecy Outage Analysis over Correlated Composite Generalized-Gamma Fading
   Channels", arXiv:2608.29414 (v1), https://arxiv.org/abs/2608.29414. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Plancherel
public import Papers.arxiv_2608_29414.JointChannel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Composite Survival Function, Zero-Rate PNZSC, and General-Rate Secrecy Outage Probability

This module formalizes Section 5 (`sec:secrecy_performance`) and the theoretical properties
illustrated in Section 6 (`sec:numerical_results`, `fig:Fig_1`–`fig:Fig_2`) of `arXiv:2608.29414v1`:

1. **Closed-form composite survival function `singleLinkG`** (`prop:3prime`, `eq:Gprime`): defines
   `G(y; k, m, β, κ_e, D) = ∫ x in Ioi y, κ(x; k, m, β, κ_e, D)`, connects it to
   `(singleLinkLaw k m β κ_e θ τ).real (Ioi y)`, establishes continuity, monotonicity, and right
   tail convergence, derives its exact complex Mellin transform `hasMellin_singleLinkG`
   (`eq:MG1prime`) via Fubini on `(0, ∞)²`, and proves its closed-form $H^{3,0}_{1,3}$ formula
   `singleLinkG_eq_foxHReal` (and arbitrary vertical contour variant
   `singleLinkG_eq_foxHReal_contour`).
2. **Closed-form zero-rate conditional success probability `conditionalSuccessProb`** (`eq:Qijdef`,
   `prop:4prime`, `eq:Mkappa2prime`, `eq:Qijprime`): identifies `Q_{ij}` with both the integral
   `∫ x in Ioi 0, G_{B,ij}(x) * f_{E,ij}(x)` and the conditional probability `Pr[γ_B > γ_E | I, J]`,
   verifies the weighted $L^2(\mathrm{mellinMeasure})$ membership of both factors throughout
   `0 < σ < min (κ_E * m_E) (β_E * s_E)`, proves the Mellin--Parseval identity
   `conditionalSuccessProb_eq_mellin_parseval`, and obtains the closed-form $H^{3,2}_{3,3}$
   expression `conditionalSuccessProb_eq_foxHReal`.
3. **Secrecy outage probability `secrecyOutageProb` and `pnzsc`** (`eq:SOP_PNZSC_def`,
   `eq:PNZSCprime`, `eq:SOPgen`): proves the exact normalized double-series integral representation
   for `P_o(r)` (both `k_B ≤ k_E` and `k_E < k_B`) and its zero-rate specialization `PNZSC`,
   establishes rate monotonicity, high-rate asymptotic saturation `P_o(r) → 1`, exact
   symmetric-link zero-rate identity `P_o(0) = 1 / 2`, Nakagami-$m$/GG and Nakagami-$m$/Gamma
   specializations, and concrete non-vacuity checks matching the Section 6 benchmark configurations.

## Main declarations

- `Papers.«arxiv-2608.29414».singleLinkG`,
  `Papers.«arxiv-2608.29414».singleLinkG_eq_singleLinkLaw_measureReal`,
  `Papers.«arxiv-2608.29414».continuous_singleLinkG`,
  `Papers.«arxiv-2608.29414».tendsto_singleLinkG_atTop`,
  `Papers.«arxiv-2608.29414».hasMellin_singleLinkG`,
  `Papers.«arxiv-2608.29414».singleLinkG_eq_foxHReal`,
  `Papers.«arxiv-2608.29414».singleLinkG_eq_foxHReal_contour`
- `Papers.«arxiv-2608.29414».conditionalSuccessProb`,
  `Papers.«arxiv-2608.29414».conditionalSuccessProb_eq_prod_measureReal`,
  `Papers.«arxiv-2608.29414».hasMellin_eavesdropperPDF`,
  `Papers.«arxiv-2608.29414».conditionalSuccessProb_eq_mellin_parseval`,
  `Papers.«arxiv-2608.29414».conditionalSuccessProb_eq_foxHReal`,
  `Papers.«arxiv-2608.29414».conditionalSuccessProb_eq_foxHReal_contour`
- `Papers.«arxiv-2608.29414».secrecyThreshold`,
  `Papers.«arxiv-2608.29414».secrecyOutageProb`, `Papers.«arxiv-2608.29414».pnzsc`,
  `Papers.«arxiv-2608.29414».secrecyOutageProb_eq_one_sub_tsum_of_le`,
  `Papers.«arxiv-2608.29414».secrecyOutageProb_eq_one_sub_tsum_of_gt`,
  `Papers.«arxiv-2608.29414».pnzsc_eq_tsum_of_le`, `Papers.«arxiv-2608.29414».pnzsc_eq_tsum_of_gt`,
  `Papers.«arxiv-2608.29414».pnzsc_eq_foxHReal_tsum_of_le`,
  `Papers.«arxiv-2608.29414».pnzsc_eq_foxHReal_tsum_of_gt`
- `Papers.«arxiv-2608.29414».secrecyOutageProb_mono_rate`,
  `Papers.«arxiv-2608.29414».tendsto_secrecyOutageProb_atTop`,
  `Papers.«arxiv-2608.29414».secrecyOutageProb_zero_symm`, `Papers.«arxiv-2608.29414».pnzsc_symm`,
  `Papers.«arxiv-2608.29414».secrecyOutageProb_nakagami_gg`,
  `Papers.«arxiv-2608.29414».secrecyOutageProb_nakagami_gamma`,
  `Papers.«arxiv-2608.29414».fig1_secrecyOutage_witness`

## Source correspondence

Corresponds to Section 2 (`eq:SOP_PNZSC_def`), Section 5 (`prop:3prime`, `eq:Gprime`, `eq:Qijdef`,
`prop:4prime`, `eq:MG1prime`, `eq:Mkappa2prime`, `eq:Qijprime`, `eq:PNZSCprime`, `eq:SOPgen`), and
Section 6 (`sec:numerical_results`, `fig:Fig_1`–`fig:Fig_2`) of
`SOP_Composite_GG.tex` (`arXiv:2608.29414v1`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2608_29414

/-! ### Closed-form composite survival function (`prop:3prime`, `eq:Gprime`, `eq:MG1prime`) -/

/-- Single-link composite GG/GG survival function `G(y; k, m, β, κ_e, D) =
∫ x in Ioi y, κ(x; k, m, β, κ_e, D)` (`prop:3prime`). -/
def singleLinkG (y k m β κe D : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi y, singleLinkKappa x k m β κe D

/-- Unfolding formula for `singleLinkG`. -/
theorem singleLinkG_def (y k m β κe D : ℝ) :
    singleLinkG y k m β κe D = ∫ x : ℝ in Ioi y, singleLinkKappa x k m β κe D := rfl

/-- Matching `singleLinkG` with the real tail probability `(singleLinkLaw k m β κ_e θ τ).real
(Ioi y)` when `D = compositeScale θ τ β κ_e`. -/
theorem singleLinkG_eq_singleLinkLaw_measureReal {k m β κe θ τ : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hβ : 0 < β) (hκ : 0 < κe) (hθ : 0 < θ) (hτ : 0 < τ) (y : ℝ) :
    singleLinkG y k m β κe (compositeScale θ τ β κe) =
      (singleLinkLaw k m β κe θ τ).real (Ioi y) := by
  have hD : 0 < compositeScale θ τ β κe := compositeScale_pos hθ hτ β κe
  rw [singleLinkLaw_eq_withDensity hk hm hβ hκ hθ hτ, singleLinkG_def,
    measureReal_def, withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_singleLinkKappa hk hm hβ hκ hD).integrableOn
      (.of_forall fun x ↦ singleLinkKappa_nonneg hk hm hβ hκ hD x),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ ↦
      singleLinkKappa_nonneg hk hm hβ hκ hD x)]

/-- Tail measure evaluation `(singleLinkLaw k m β κ_e θ τ) (Ioi y) = ENNReal.ofReal
(singleLinkG y k m β κ_e (compositeScale θ τ β κ_e))`. -/
theorem singleLinkLaw_Ioi_eq_ofReal_singleLinkG {k m β κe θ τ : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hβ : 0 < β) (hκ : 0 < κe) (hθ : 0 < θ) (hτ : 0 < τ) (y : ℝ) :
    singleLinkLaw k m β κe θ τ (Ioi y) =
      ENNReal.ofReal (singleLinkG y k m β κe (compositeScale θ τ β κe)) := by
  let _ := isProbabilityMeasure_singleLinkLaw (β := β) (κe := κe) hk hm hθ hτ
  rw [singleLinkG_eq_singleLinkLaw_measureReal hk hm hβ hκ hθ hτ y,
    ofReal_measureReal]

/-- Nonnegativity of `singleLinkG`. -/
theorem singleLinkG_nonneg {k m β κe D : ℝ} (hk : 0 < k) (hm : 0 < m) (hβ : 0 < β) (hκ : 0 < κe)
    (hD : 0 < D) (y : ℝ) : 0 ≤ singleLinkG y k m β κe D := by
  rw [singleLinkG_def]
  exact setIntegral_nonneg measurableSet_Ioi fun x _ ↦
    singleLinkKappa_nonneg hk hm hβ hκ hD x

/-- Normalization on `y ≤ 0`: `singleLinkG y k m β κ_e D = 1`. -/
theorem singleLinkG_of_nonpos {y k m β κe D : ℝ} (hy : y ≤ 0) (hk : 0 < k) (hm : 0 < m)
    (hβ : 0 < β) (hκ : 0 < κe) (hD : 0 < D) : singleLinkG y k m β κe D = 1 := by
  have hint := integrable_singleLinkKappa hk hm hβ hκ hD
  have hsplit : Ioi y = Ioc y 0 ∪ Ioi 0 := (Ioc_union_Ioi_eq_Ioi hy).symm
  rw [singleLinkG_def, hsplit,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hzero : (∫ x : ℝ in Ioc y 0, singleLinkKappa x k m β κe D) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      singleLinkKappa_of_nonpos hx.2 k m β κe D
  rw [hzero, zero_add, setIntegral_singleLinkKappa_Ioi_eq_one hk hm hβ hκ hD]

/-- Antitonicity of `singleLinkG` in the threshold `y`. -/
theorem antitone_singleLinkG {k m β κe D : ℝ} (hk : 0 < k) (hm : 0 < m) (hβ : 0 < β)
    (hκ : 0 < κe) (hD : 0 < D) : Antitone (fun y : ℝ ↦ singleLinkG y k m β κe D) := by
  intro y₁ y₂ hy
  dsimp only
  rw [singleLinkG_def, singleLinkG_def]
  exact setIntegral_mono_set (integrable_singleLinkKappa hk hm hβ hκ hD).integrableOn
    (.of_forall fun x ↦ singleLinkKappa_nonneg hk hm hβ hκ hD x)
    (Eventually.of_forall fun _ hx ↦ hy.trans_lt hx)

/-- Upper bound `singleLinkG y k m β κ_e D ≤ 1`. -/
theorem singleLinkG_le_one {k m β κe D : ℝ} (hk : 0 < k) (hm : 0 < m) (hβ : 0 < β)
    (hκ : 0 < κe) (hD : 0 < D) (y : ℝ) : singleLinkG y k m β κe D ≤ 1 := by
  rcases le_or_gt y 0 with hy | hy
  · exact (singleLinkG_of_nonpos hy hk hm hβ hκ hD).le
  · calc singleLinkG y k m β κe D ≤ singleLinkG 0 k m β κe D :=
          antitone_singleLinkG hk hm hβ hκ hD hy.le
      _ = 1 := singleLinkG_of_nonpos le_rfl hk hm hβ hκ hD

/-- Continuity of `singleLinkG · k m β κ_e D` on `ℝ`, proved via dominated convergence. -/
theorem continuous_singleLinkG {k m β κe D : ℝ} (hk : 0 < k) (hm : 0 < m) (hβ : 0 < β)
    (hκ : 0 < κe) (hD : 0 < D) : Continuous (fun y : ℝ ↦ singleLinkG y k m β κe D) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  let κ : ℝ → ℝ := fun x ↦ singleLinkKappa x k m β κe D
  let F : ℝ → ℝ → ℝ := fun y ↦ (Ioi y).indicator κ
  have hκ_meas : Measurable κ := measurable_singleLinkKappa k m β κe D
  have hκ_int : Integrable (fun x : ℝ ↦ ‖κ x‖) volume :=
    (integrable_singleLinkKappa hk hm hβ hκ hD).norm
  have hF_meas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (F y) volume :=
    .of_forall fun y ↦ (hκ_meas.indicator measurableSet_Ioi).aestronglyMeasurable
  have hF_bd : ∀ᶠ y in 𝓝 y₀, ∀ᵐ x ∂volume, ‖F y x‖ ≤ ‖κ x‖ :=
    .of_forall fun y ↦ .of_forall fun x ↦ by
      dsimp only [F]
      by_cases hx : x ∈ Ioi y <;> simp [hx]
  have hae : ∀ᵐ x ∂volume, x ≠ y₀ := by
    rw [ae_iff]
    simp
  have h_lim : ∀ᵐ x ∂volume, Tendsto (fun y : ℝ ↦ F y x) (𝓝 y₀) (𝓝 (F y₀ x)) := by
    filter_upwards [hae] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hev : ∀ᶠ y in 𝓝 y₀, F y x = F y₀ x := by
        filter_upwards [isOpen_Ioi.mem_nhds hlt] with y hy
        have h1 : ¬ y < x := not_lt.mpr hy.le
        have h2 : ¬ y₀ < x := not_lt.mpr hlt.le
        simp [F, mem_Ioi, h1, h2]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hev : ∀ᶠ y in 𝓝 y₀, F y x = F y₀ x := by
        filter_upwards [isOpen_Iio.mem_nhds hgt] with y hy
        have hy' : y < x := mem_Iio.mp hy
        simp [F, mem_Ioi, hy', hgt]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have h_td := tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖κ x‖)
    hF_meas hF_bd hκ_int h_lim
  simpa [ContinuousAt, singleLinkG_def, F, integral_indicator measurableSet_Ioi] using h_td

/-- Measurability of `singleLinkG · k m β κ_e D`. -/
@[fun_prop]
theorem measurable_singleLinkG {k m β κe D : ℝ} (hk : 0 < k) (hm : 0 < m) (hβ : 0 < β)
    (hκ : 0 < κe) (hD : 0 < D) : Measurable (fun y : ℝ ↦ singleLinkG y k m β κe D) :=
  (continuous_singleLinkG hk hm hβ hκ hD).measurable

/-- Right tail convergence `G(y) → 0` as `y → +∞`. -/
theorem tendsto_singleLinkG_atTop {k m β κe D : ℝ} (hk : 0 < k) (hm : 0 < m) (hβ : 0 < β)
    (hκ : 0 < κe) (hD : 0 < D) :
    Tendsto (fun y : ℝ ↦ singleLinkG y k m β κe D) atTop (𝓝 0) := by
  let κ : ℝ → ℝ := fun x ↦ singleLinkKappa x k m β κe D
  let F : ℝ → ℝ → ℝ := fun y ↦ (Ioi y).indicator κ
  have hκ_meas : Measurable κ := measurable_singleLinkKappa k m β κe D
  have hκ_int : Integrable (fun x : ℝ ↦ ‖κ x‖) volume :=
    (integrable_singleLinkKappa hk hm hβ hκ hD).norm
  have hF_meas : ∀ᶠ y in atTop, AEStronglyMeasurable (F y) volume :=
    .of_forall fun y ↦ (hκ_meas.indicator measurableSet_Ioi).aestronglyMeasurable
  have hF_bd : ∀ᶠ y in atTop, ∀ᵐ x ∂volume, ‖F y x‖ ≤ ‖κ x‖ :=
    .of_forall fun y ↦ .of_forall fun x ↦ by
      dsimp only [F]
      by_cases hx : x ∈ Ioi y <;> simp [hx]
  have h_lim : ∀ᵐ x ∂volume, Tendsto (fun y : ℝ ↦ F y x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards with x
    have hev : ∀ᶠ y in atTop, F y x = 0 := by
      filter_upwards [eventually_ge_atTop x] with y hy
      simp [F, mem_Ioi, not_lt.mpr hy]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have h_td := tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖κ x‖)
    hF_meas hF_bd hκ_int h_lim
  simpa [singleLinkG_def, F, integral_indicator measurableSet_Ioi] using h_td

/-- **Mellin transform of the composite survival function (`eq:MG1prime`)**: for
`k, m, β, κ_e, D > 0` and `q.re > 0`, `M_G(q) = D^q / q * Γ(m + q/κ_e) Γ(k + q/β) / (Γ(m) Γ(k))`.
-/
theorem hasMellin_singleLinkG {k m β κe D : ℝ} (hk : 0 < k) (hm : 0 < m) (hβ : 0 < β)
    (hκ : 0 < κe) (hD : 0 < D) {q : ℂ} (hq : 0 < q.re) :
    HasMellin (fun y : ℝ ↦ (singleLinkG y k m β κe D : ℂ)) q
      ((D : ℂ) ^ q / q *
        (Complex.Gamma ((m : ℂ) + q / (κe : ℂ)) * Complex.Gamma ((k : ℂ) + q / (β : ℂ))) /
        ((Real.Gamma m : ℂ) * (Real.Gamma k : ℂ))) := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let κ : ℝ → ℝ := fun x ↦ singleLinkKappa x k m β κe D
  let φ : ℝ × ℝ → ℂ := fun p ↦ if p.1 < p.2 then (p.1 : ℂ) ^ (q - 1) * (κ p.2 : ℂ) else 0
  have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hq
  have hpow_aesm : AEStronglyMeasurable (fun y : ℝ ↦ (y : ℂ) ^ (q - 1)) ν :=
    (continuousOn_of_forall_continuousAt fun y (hy : 0 < y) ↦
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hy.ne')).aestronglyMeasurable
      measurableSet_Ioi
  have hκ_aesm : AEStronglyMeasurable (fun x : ℝ ↦ (κ x : ℂ)) ν :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_singleLinkKappa k m β κe D)).aestronglyMeasurable
  have hφ_aesm : AEStronglyMeasurable φ (ν.prod ν) := by
    have hmul : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (q - 1) * (κ p.2 : ℂ))
        (ν.prod ν) := hpow_aesm.comp_fst.mul hκ_aesm.comp_snd
    exact (AEStronglyMeasurable.indicator hmul
      (measurableSet_lt measurable_fst measurable_snd)).congr (.of_forall fun p ↦ by
        by_cases h : p.1 < p.2 <;> simp [φ, h])
  have hq1_re : 1 - min (β * k) (κe * m) < ((1 : ℂ) + q).re := by
    have hpos : 0 < min (β * k) (κe * m) := lt_min (mul_pos hβ hk) (mul_pos hκ hm)
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hmκ := hasMellin_singleLinkKappa hk hm hβ hκ hD (ζ := (1 : ℂ) + q) hq1_re
  have hslice_x : ∀ᵐ x ∂ν, Integrable (fun y : ℝ ↦ φ (y, x)) ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hpow_Ioc : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (q - 1)) (Ioc 0 x) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp
        (intervalIntegral.intervalIntegrable_cpow' (by simpa using hq))
    have hpow_Ioo : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (q - 1) * (κ x : ℂ)) (Ioo 0 x) volume :=
      (hpow_Ioc.mono_set Ioo_subset_Ioc_self).mul_const _
    have h_ind_eq : (fun y : ℝ ↦ φ (y, x)) =ᵐ[ν]
        (Ioo 0 x).indicator (fun y : ℝ ↦ (y : ℂ) ^ (q - 1) * (κ x : ℂ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      by_cases hyx : y < x
      · simp [φ, hy, hyx]
      · simp [φ, hyx]
    rw [integrable_congr h_ind_eq]
    exact (hpow_Ioo.integrable_indicator measurableSet_Ioo).mono_measure Measure.restrict_le_self
  have hnorm_slice_x : ∀ᵐ x ∂ν, (∫ y : ℝ, ‖φ (y, x)‖ ∂ν) =
      q.re⁻¹ * (x ^ q.re * κ x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hκ_nn : 0 ≤ κ x := singleLinkKappa_nonneg hk hm hβ hκ hD x
    have h_ind_eq : (fun y : ℝ ↦ ‖φ (y, x)‖) =ᵐ[ν]
        (Ioo 0 x).indicator (fun y : ℝ ↦ y ^ (q.re - 1) * κ x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      by_cases hyx : y < x
      · have hφ_eq : φ (y, x) = (y : ℂ) ^ (q - 1) * (κ x : ℂ) := by simp [φ, hyx]
        rw [hφ_eq, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.sub_re,
          Complex.one_re, Complex.norm_real, Real.norm_of_nonneg hκ_nn,
          indicator_of_mem (⟨hy, hyx⟩ : y ∈ Ioo 0 x)]
      · simp [φ, hyx]
    rw [integral_congr_ae h_ind_eq, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioi, max_self,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.le,
      intervalIntegral.integral_mul_const,
      integral_rpow (Or.inl (by linarith : -1 < q.re - 1)), sub_add_cancel,
      Real.zero_rpow hq.ne']
    ring
  have hint_norm_x : Integrable (fun x : ℝ ↦ ∫ y : ℝ, ‖φ (y, x)‖ ∂ν) ν := by
    have hκ_norm : Integrable (fun x : ℝ ↦ q.re⁻¹ * (x ^ q.re * κ x)) ν := by
      refine (hmκ.1.norm.const_mul q.re⁻¹).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hκ_nn : 0 ≤ κ x := singleLinkKappa_nonneg hk hm hβ hκ hD x
      dsimp only [smul_eq_mul]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_real,
        Real.norm_of_nonneg hκ_nn]
      simp
    exact hκ_norm.congr (hnorm_slice_x.mono fun _ h ↦ h.symm)
  have hφ_int : Integrable φ (ν.prod ν) :=
    (integrable_prod_iff' hφ_aesm).mpr ⟨hslice_x, hint_norm_x⟩
  have hleft_eq : ∀ y ∈ Ioi (0 : ℝ),
      (∫ x : ℝ, φ (y, x) ∂ν) = (y : ℂ) ^ (q - 1) • (singleLinkG y k m β κe D : ℂ) := by
    intro y (hy : 0 < y)
    have h_ind : (fun x : ℝ ↦ φ (y, x)) =
        (Ioi y).indicator (fun x : ℝ ↦ (y : ℂ) ^ (q - 1) * (κ x : ℂ)) := by
      ext x
      by_cases hyx : y < x <;> simp [φ, mem_Ioi, hyx]
    rw [h_ind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_left hy.le, integral_const_mul, integral_complex_ofReal, smul_eq_mul]
    rfl
  have hconv : MellinConvergent (fun y : ℝ ↦ (singleLinkG y k m β κe D : ℂ)) q := by
    refine hφ_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact hleft_eq y hy
  refine ⟨hconv, ?_⟩
  have h_lhs : mellin (fun y : ℝ ↦ (singleLinkG y k m β κe D : ℂ)) q =
      ∫ y : ℝ, ∫ x : ℝ, φ (y, x) ∂ν ∂ν := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ (hleft_eq y hy).symm
  have h_rhs : (∫ x : ℝ, ∫ y : ℝ, φ (y, x) ∂ν ∂ν) =
      q⁻¹ * mellin (fun x : ℝ ↦ (κ x : ℂ)) ((1 : ℂ) + q) := by
    rw [mellin, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have h_ind : (fun y : ℝ ↦ φ (y, x)) =ᵐ[ν]
        (Ioo 0 x).indicator (fun y : ℝ ↦ (y : ℂ) ^ (q - 1) * (κ x : ℂ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      by_cases hyx : y < x <;> simp [φ, hy, hyx]
    rw [integral_congr_ae h_ind, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioi, max_self,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.le,
      intervalIntegral.integral_mul_const,
      integral_cpow (Or.inl (by simpa using hq)),
      sub_add_cancel, Complex.ofReal_zero, Complex.zero_cpow hq_ne, sub_zero, smul_eq_mul,
      add_sub_cancel_left]
    ring
  rw [h_lhs, integral_integral_swap hφ_int, h_rhs, hmκ.2, add_sub_cancel_left]
  ring

/-- **Closed-form composite survival function (`prop:3prime`, `eq:Gprime`)**: for `y > 0` and
`k, m, β, κ_e, D > 0`,
`G(y; k, m, β, κ_e, D) = (Γ(k) * Γ(m))⁻¹ *
  H^{3,0}_{1,3}[y / D | (1, 1); (m, 1/κ_e), (k, 1/β), (0, 1)]`
evaluated along the canonical vertical contour `Re s = 1`. -/
theorem singleLinkG_eq_foxHReal {y k m β κe D : ℝ} (hy : 0 < y) (hk : 0 < k) (hm : 0 < m)
    (hβ : 0 < β) (hκ : 0 < κe) (hD : 0 < D) :
    singleLinkG y k m β κe D =
      (Real.Gamma k * Real.Gamma m)⁻¹ *
        foxHReal 1 3 0 ![(1, 1)] ![(m, κe⁻¹), (k, β⁻¹), (0, 1)] (y / D) := by
  let a : Fin 1 → ℝ × ℝ := ![(1, 1)]
  let b : Fin 3 → ℝ × ℝ := ![(m, κe⁻¹), (k, β⁻¹), (0, 1)]
  have hadm : IsFoxHStrip 3 0 a b (1 / 2) 2 :=
    isFoxHStrip_three_zero hm (inv_pos.mpr hκ) hk (inv_pos.mpr hβ) (by norm_num) (by norm_num)
  have hfox1 := hasMellin_foxHReal_of_isFoxHStrip hadm (c := 1) ⟨by norm_num, by norm_num⟩
    (s := (1 : ℂ)) (by norm_num) (by norm_num)
  have hmG1 := (hasMellin_singleLinkG hk hm hβ hκ hD (q := (1 : ℂ)) (by simp)).1
  let rhsFn : ℝ → ℂ := fun z ↦ ((Real.Gamma k * Real.Gamma m : ℝ)⁻¹ : ℂ) *
    (foxHReal 1 3 0 a b (D⁻¹ * z) : ℂ)
  have hcomp_conv : MellinConvergent (fun z : ℝ ↦ (foxHReal 1 3 0 a b (D⁻¹ * z) : ℂ)) 1 :=
    (MellinConvergent.comp_mul_left (inv_pos.mpr hD)).mpr hfox1.1
  have hrhs_conv : MellinConvergent rhsFn 1 := by
    simpa only [smul_eq_mul] using
      hcomp_conv.const_smul (((Real.Gamma k * Real.Gamma m : ℝ)⁻¹ : ℂ))
  have hcont_G : ContinuousOn (fun z : ℝ ↦ (singleLinkG z k m β κe D : ℂ)) (Ioi 0) :=
    (Complex.continuous_ofReal.comp (continuous_singleLinkG hk hm hβ hκ hD)).continuousOn
  have hcont_fox : ContinuousOn rhsFn (Ioi 0) := by
    refine ContinuousOn.mul continuousOn_const ?_
    exact Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_foxHReal hadm (c := 1) ⟨by norm_num, by norm_num⟩).comp
        (continuousOn_const.mul continuousOn_id)
        fun z hz ↦ mul_pos (inv_pos.mpr hD) (mem_Ioi.mp hz))
  have hvert_eq : ∀ t : ℝ,
      mellin (fun z : ℝ ↦ (singleLinkG z k m β κe D : ℂ)) ((1 : ℂ) + (t : ℂ) * Complex.I) =
        mellin rhsFn ((1 : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    let q : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
    have hq_re : q.re = 1 := by simp [q]
    have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hq_re
    have hmG := (hasMellin_singleLinkG hk hm hβ hκ hD (q := q) (by simp [q])).2
    have hfox := hasMellin_foxHReal_of_isFoxHStrip hadm (c := 1) ⟨by norm_num, by norm_num⟩
      (s := q) (by rw [hq_re]; norm_num) (by rw [hq_re]; norm_num)
    have hrhs_m : mellin rhsFn q = ((Real.Gamma k * Real.Gamma m : ℝ)⁻¹ : ℂ) *
        (((D⁻¹ : ℝ) : ℂ) ^ (-q) * foxHKernel 3 0 a b q) := by
      dsimp only [rhsFn]
      rw [show (fun z : ℝ ↦ ((Real.Gamma k * Real.Gamma m : ℝ)⁻¹ : ℂ) *
          (foxHReal 1 3 0 a b (D⁻¹ * z) : ℂ)) =
          fun z : ℝ ↦ ((Real.Gamma k * Real.Gamma m : ℝ)⁻¹ : ℂ) •
            (foxHReal 1 3 0 a b (D⁻¹ * z) : ℂ) from rfl,
        mellin_const_smul,
        mellin_comp_mul_left (fun w : ℝ ↦ (foxHReal 1 3 0 a b w : ℂ)) q (inv_pos.mpr hD),
        smul_eq_mul, smul_eq_mul, hfox.2]
    have hD_cpow : ((D⁻¹ : ℝ) : ℂ) ^ (-q) = (D : ℂ) ^ q := by
      have hD0 : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
      have hmul := Complex.mul_cpow_ofReal_nonneg hD.le (inv_nonneg.mpr hD.le) (-q)
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hD.ne', Complex.ofReal_one, Complex.one_cpow,
        Complex.cpow_neg] at hmul
      have hDq0 : (D : ℂ) ^ q ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; exact not_and_or.mpr (Or.inl hD0)
      exact ((inv_mul_eq_one₀ hDq0).mp hmul.symm).symm
    have hGk0 : (Real.Gamma k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hk).ne'
    have hGm0 : (Real.Gamma m : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hm).ne'
    have hgam1 : Complex.Gamma q / Complex.Gamma (1 + q) = q⁻¹ := by
      rw [add_comm 1 q, Complex.Gamma_add_one q hq_ne]
      have hGq0 : Complex.Gamma q ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hq_re])
      field_simp [hq_ne, hGq0]
    rw [hmG, hrhs_m, hD_cpow, foxHKernel_three_zero, hgam1]
    push_cast
    field_simp [hGk0, hGm0, hq_ne]
  have heqOn := eqOn_Ioi_of_mellin_vertical_eq hmG1 hrhs_conv hcont_G hcont_fox hvert_eq
  have hpt := congrArg Complex.re (heqOn hy)
  dsimp only [rhsFn] at hpt
  rw [Complex.ofReal_re, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re,
    mul_comm D⁻¹ y, ← div_eq_mul_inv] at hpt
  exact hpt

/-- Contour-invariant form of `singleLinkG_eq_foxHReal` for any vertical abscissa `c > 0`. -/
theorem singleLinkG_eq_foxHReal_contour {y k m β κe D c : ℝ} (hy : 0 < y) (hk : 0 < k)
    (hm : 0 < m) (hβ : 0 < β) (hκ : 0 < κe) (hD : 0 < D) (hc : 0 < c) :
    singleLinkG y k m β κe D =
      (Real.Gamma k * Real.Gamma m)⁻¹ *
        foxHReal c 3 0 ![(1, 1)] ![(m, κe⁻¹), (k, β⁻¹), (0, 1)] (y / D) := by
  rw [singleLinkG_eq_foxHReal hy hk hm hβ hκ hD]
  congr 1
  let cLo : ℝ := min 1 c / 2
  let cHi : ℝ := max 1 c + 1
  have hcLo_pos : 0 < cLo := half_pos (lt_min zero_lt_one hc)
  have hcLo_lt_1 : cLo < 1 := (half_lt_self (lt_min zero_lt_one hc)).trans_le (min_le_left _ _)
  have hcLo_lt_c : cLo < c := (half_lt_self (lt_min zero_lt_one hc)).trans_le (min_le_right _ _)
  have hcLo_lt_cHi : cLo < cHi := by
    dsimp [cHi]
    linarith [hcLo_lt_1, le_max_left (1 : ℝ) c]
  have hadm := isFoxHStrip_three_zero hm (inv_pos.mpr hκ) hk (inv_pos.mpr hβ) hcLo_pos hcLo_lt_cHi
  exact foxHReal_eq_of_isFoxHStrip hadm
    ⟨hcLo_lt_1, by dsimp [cHi]; linarith [le_max_left (1 : ℝ) c]⟩
    ⟨hcLo_lt_c, by dsimp [cHi]; linarith [le_max_right (1 : ℝ) c]⟩
    (div_pos hy hD)

/-! ### Closed-form zero-rate conditional success probability `Q_{ij}` (`prop:4prime`) -/

/-- Zero-rate conditional secrecy success probability `Q_{ij} =
∫_0^∞ G(x; s_B, m_B, β_B, κ_B, D_B) κ(x; s_E, m_E, β_E, κ_E, D_E) dx` (`eq:Qijdef`). -/
def conditionalSuccessProb (sB sE mB mE βB βE κB κE DB DE : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0, singleLinkG x sB mB βB κB DB * singleLinkKappa x sE mE βE κE DE

/-- Unfolding formula for `conditionalSuccessProb`. -/
theorem conditionalSuccessProb_def (sB sE mB mE βB βE κB κE DB DE : ℝ) :
    conditionalSuccessProb sB sE mB mE βB βE κB κE DB DE =
      ∫ x : ℝ in Ioi 0, singleLinkG x sB mB βB κB DB * singleLinkKappa x sE mE βE κE DE := rfl

private lemma integrableOn_singleLinkG_comp_mul_singleLinkKappa
    {h : ℝ → ℝ} (hh : Measurable h)
    {sB sE mB mE βB βE κB κE DB DE : ℝ} (hsB : 0 < sB) (hsE : 0 < sE)
    (hmB : 0 < mB) (hmE : 0 < mE) (hβB : 0 < βB) (hβE : 0 < βE)
    (hκB : 0 < κB) (hκE : 0 < κE) (hDB : 0 < DB) (hDE : 0 < DE) :
    IntegrableOn (fun x : ℝ ↦
      singleLinkG (h x) sB mB βB κB DB * singleLinkKappa x sE mE βE κE DE) (Ioi 0) volume := by
  refine (integrableOn_singleLinkKappa_Ioi hsE hmE hβE hκE hDE).mono' ?_ (.of_forall fun x ↦ ?_)
  · exact (((measurable_singleLinkG hsB hmB hβB hκB hDB).comp hh).mul
      (measurable_singleLinkKappa sE mE βE κE DE)).aestronglyMeasurable
  · have hg0 : 0 ≤ singleLinkG (h x) sB mB βB κB DB := singleLinkG_nonneg hsB hmB hβB hκB hDB _
    have hg1 : singleLinkG (h x) sB mB βB κB DB ≤ 1 := singleLinkG_le_one hsB hmB hβB hκB hDB _
    have hk0 : 0 ≤ singleLinkKappa x sE mE βE κE DE := singleLinkKappa_nonneg hsE hmE hβE hκE hDE x
    rw [Real.norm_of_nonneg (mul_nonneg hg0 hk0)]
    exact mul_le_of_le_one_left hk0 hg1

private lemma integral_singleLinkG_comp_mul_singleLinkKappa_eq_prod_measureReal
    {h : ℝ → ℝ} (hh : Measurable h)
    {sB sE mB mE βB βE κB κE θB θE τB τE : ℝ}
    (hsB : 0 < sB) (hsE : 0 < sE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE) :
    (∫ x : ℝ in Ioi 0,
        singleLinkG (h x) sB mB βB κB (compositeScale θB τB βB κB) *
          singleLinkKappa x sE mE βE κE (compositeScale θE τE βE κE)) =
      ((singleLinkLaw sB mB βB κB θB τB).prod
        (singleLinkLaw sE mE βE κE θE τE)).real {p : ℝ × ℝ | h p.2 < p.1} := by
  let μB := singleLinkLaw sB mB βB κB θB τB
  let μE := singleLinkLaw sE mE βE κE θE τE
  let DB := compositeScale θB τB βB κB
  let DE := compositeScale θE τE βE κE
  have hDB : 0 < DB := compositeScale_pos hθB hτB βB κB
  have hDE : 0 < DE := compositeScale_pos hθE hτE βE κE
  let _ := isProbabilityMeasure_singleLinkLaw (β := βB) (κe := κB) hsB hmB hθB hτB
  let _ := isProbabilityMeasure_singleLinkLaw (β := βE) (κe := κE) hsE hmE hθE hτE
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | h p.2 < p.1}
  have hS : MeasurableSet S := measurableSet_lt (hh.comp measurable_snd) measurable_fst
  have hint := integrableOn_singleLinkG_comp_mul_singleLinkKappa hh hsB hsE hmB hmE hβB hβE hκB hκE
    hDB hDE
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi 0)] fun x : ℝ ↦
      singleLinkG (h x) sB mB βB κB DB * singleLinkKappa x sE mE βE κE DE :=
    .of_forall fun x ↦ mul_nonneg (singleLinkG_nonneg hsB hmB hβB hκB hDB _)
      (singleLinkKappa_nonneg hsE hmE hβE hκE hDE x)
  have h_meas : (μB.prod μE) S =
      ENNReal.ofReal (∫ x : ℝ in Ioi 0,
        singleLinkG (h x) sB mB βB κB DB * singleLinkKappa x sE mE βE κE DE) := by
    rw [Measure.prod_apply_symm hS]
    have hpre : ∀ xE : ℝ, (fun xB ↦ (xB, xE)) ⁻¹' S = Ioi (h xE) := fun xE ↦ rfl
    dsimp only [μB, μE]
    simp_rw [hpre, singleLinkLaw_Ioi_eq_ofReal_singleLinkG hsB hmB hβB hκB hθB hτB,
      singleLinkLaw_eq_withDensity hsE hmE hβE hκE hθE hτE]
    have hm1 : Measurable fun xE : ℝ ↦ ENNReal.ofReal (singleLinkKappa xE sE mE βE κE DE) :=
      (measurable_singleLinkKappa sE mE βE κE DE).ennreal_ofReal
    have hm2 : Measurable fun xE : ℝ ↦ ENNReal.ofReal (singleLinkG (h xE) sB mB βB κB DB) :=
      ((measurable_singleLinkG hsB hmB hβB hκB hDB).comp hh).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ hm1 hm2,
      ofReal_integral_eq_lintegral_ofReal hint hnn]
    have hpart :
        ((fun xE ↦ ENNReal.ofReal (singleLinkKappa xE sE mE βE κE DE)) *
          fun xE ↦ ENNReal.ofReal (singleLinkG (h xE) sB mB βB κB DB)) =
        (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦
          ENNReal.ofReal
            (singleLinkG (h x) sB mB βB κB DB * singleLinkKappa x sE mE βE κE DE)) := by
      ext x
      rw [Pi.mul_apply]
      by_cases hx : 0 < x
      · simp only [mem_Ioi, hx, indicator_of_mem]
        rw [mul_comm, ← ENNReal.ofReal_mul (singleLinkG_nonneg hsB hmB hβB hκB hDB _)]
      · have hx' : x ≤ 0 := not_lt.mp hx
        simp [mem_Ioi, hx, singleLinkKappa_of_nonpos hx']
    rw [hpart, lintegral_indicator measurableSet_Ioi]
  have hreal : (μB.prod μE).real S =
      ∫ x : ℝ in Ioi 0, singleLinkG (h x) sB mB βB κB DB * singleLinkKappa x sE mE βE κE DE := by
    rw [measureReal_def, h_meas, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ mul_nonneg
        (singleLinkG_nonneg hsB hmB hβB hκB hDB _)
        (singleLinkKappa_nonneg hsE hmE hβE hκE hDE x))]
  exact hreal.symm

/-- Nonnegativity of `conditionalSuccessProb`. -/
theorem conditionalSuccessProb_nonneg {sB sE mB mE βB βE κB κE DB DE : ℝ}
    (hsB : 0 < sB) (hsE : 0 < sE) (hmB : 0 < mB) (hmE : 0 < mE) (hβB : 0 < βB)
    (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE) (hDB : 0 < DB) (hDE : 0 < DE) :
    0 ≤ conditionalSuccessProb sB sE mB mE βB βE κB κE DB DE := by
  rw [conditionalSuccessProb_def]
  exact setIntegral_nonneg measurableSet_Ioi fun x _ ↦ mul_nonneg
    (singleLinkG_nonneg hsB hmB hβB hκB hDB x)
    (singleLinkKappa_nonneg hsE hmE hβE hκE hDE x)

/-- Upper bound `conditionalSuccessProb ≤ 1`. -/
theorem conditionalSuccessProb_le_one {sB sE mB mE βB βE κB κE DB DE : ℝ}
    (hsB : 0 < sB) (hsE : 0 < sE) (hmB : 0 < mB) (hmE : 0 < mE) (hβB : 0 < βB)
    (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE) (hDB : 0 < DB) (hDE : 0 < DE) :
    conditionalSuccessProb sB sE mB mE βB βE κB κE DB DE ≤ 1 := by
  rw [conditionalSuccessProb_def, ← setIntegral_singleLinkKappa_Ioi_eq_one hsE hmE hβE hκE hDE]
  refine setIntegral_mono_on
    (integrableOn_singleLinkG_comp_mul_singleLinkKappa measurable_id
      hsB hsE hmB hmE hβB hβE hκB hκE hDB hDE)
    (integrableOn_singleLinkKappa_Ioi hsE hmE hβE hκE hDE) measurableSet_Ioi fun x _ ↦ ?_
  exact mul_le_of_le_one_left (singleLinkKappa_nonneg hsE hmE hβE hκE hDE x)
    (singleLinkG_le_one hsB hmB hβB hκB hDB x)

/-- Identification of `conditionalSuccessProb` with the conditional probability
`Pr[γ_B > γ_E | I = i, J = j]` (`eq:Qijdef`). -/
theorem conditionalSuccessProb_eq_prod_measureReal {sB sE mB mE βB βE κB κE θB θE τB τE : ℝ}
    (hsB : 0 < sB) (hsE : 0 < sE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE) :
    conditionalSuccessProb sB sE mB mE βB βE κB κE
        (compositeScale θB τB βB κB) (compositeScale θE τE βE κE) =
      ((singleLinkLaw sB mB βB κB θB τB).prod
        (singleLinkLaw sE mE βE κE θE τE)).real {p : ℝ × ℝ | p.2 < p.1} :=
  integral_singleLinkG_comp_mul_singleLinkKappa_eq_prod_measureReal measurable_id
    hsB hsE hmB hmE hβB hβE hκB hκE hθB hθE hτB hτE

/-- Mellin transform of the eavesdropping-link PDF (`eq:Mkappa2prime`):
valid for `1 - min (κ_E * m_E) (β_E * s_E) < q.re`. -/
theorem hasMellin_eavesdropperPDF {sE mE βE κE DE : ℝ} (hsE : 0 < sE) (hmE : 0 < mE)
    (hβE : 0 < βE) (hκE : 0 < κE) (hDE : 0 < DE) {q : ℂ}
    (hq : 1 - min (κE * mE) (βE * sE) < q.re) :
    HasMellin (fun x : ℝ ↦ (singleLinkKappa x sE mE βE κE DE : ℂ)) q
      ((DE : ℂ) ^ (q - 1) *
        (Complex.Gamma ((mE : ℂ) + (q - 1) / (κE : ℂ)) *
          Complex.Gamma ((sE : ℂ) + (q - 1) / (βE : ℂ))) /
        ((Real.Gamma mE : ℂ) * (Real.Gamma sE : ℂ))) := by
  have hq' : 1 - min (βE * sE) (κE * mE) < q.re := by rwa [min_comm]
  have hm := hasMellin_singleLinkKappa hsE hmE hβE hκE hDE hq'
  refine ⟨hm.1, hm.2.trans ?_⟩
  ring

private lemma memLp_singleLinkG_mellinMeasure {sB mB βB κB DB σ : ℝ} (hsB : 0 < sB) (hmB : 0 < mB)
    (hβB : 0 < βB) (hκB : 0 < κB) (hDB : 0 < DB) (hσ : 0 < σ) :
    MemLp (fun x : ℝ ↦ (singleLinkG x sB mB βB κB DB : ℂ)) 2 (mellinMeasure σ) := by
  rw [memLp_two_mellinMeasure_iff_rpow_smul]
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (σ - 1 / 2) • (singleLinkG t sB mB βB κB DB : ℂ))
      (volume.restrict (Ioi 0)) :=
    ((measurable_id.pow_const _).smul (Complex.continuous_ofReal.measurable.comp
      (measurable_singleLinkG hsB hmB hβB hκB hDB))).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hm2 : MellinConvergent (fun x : ℝ ↦ (singleLinkG x sB mB βB κB DB : ℂ))
      (2 * (σ : ℂ)) :=
    (hasMellin_singleLinkG hsB hmB hβB hκB hDB (q := 2 * (σ : ℂ))
      (by simp [hσ])).1
  have hsq_meas : Measurable
      (fun t : ℝ ↦ ‖t ^ (σ - 1 / 2) • (singleLinkG t sB mB βB κB DB : ℂ)‖ ^ 2) :=
    ((continuous_pow 2).comp continuous_norm).measurable.comp
      ((measurable_id.pow_const _).smul (Complex.continuous_ofReal.measurable.comp
        (measurable_singleLinkG hsB hmB hβB hκB hDB)))
  refine hm2.norm.mono' hsq_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hg0 : 0 ≤ singleLinkG t sB mB βB κB DB := singleLinkG_nonneg hsB hmB hβB hκB hDB t
  have hg1 : singleLinkG t sB mB βB κB DB ≤ 1 := singleLinkG_le_one hsB hmB hβB hκB hDB t
  have hrp0 : 0 ≤ t ^ (σ - 1 / 2) := Real.rpow_nonneg ht.le _
  have hpow2 : (t ^ (σ - 1 / 2)) ^ 2 = t ^ (2 * σ - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1; push_cast; ring
  have hsq : ‖t ^ (σ - 1 / 2) • (singleLinkG t sB mB βB κB DB : ℂ)‖ ^ 2 =
      t ^ (2 * σ - 1) * (singleLinkG t sB mB βB κB DB) ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hrp0,
      Real.norm_of_nonneg hg0, mul_pow, hpow2]
  have hre_eq : (2 * (σ : ℂ) - 1).re = 2 * σ - 1 := by simp
  have hrhs : ‖(t : ℂ) ^ (2 * (σ : ℂ) - 1) • (singleLinkG t sB mB βB κB DB : ℂ)‖ =
      t ^ (2 * σ - 1) * singleLinkG t sB mB βB κB DB := by
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, hre_eq,
      Complex.norm_real, Real.norm_of_nonneg hg0]
  rw [hsq, hrhs, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (sq_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
  rw [sq]
  exact mul_le_of_le_one_right hg0 hg1

private lemma memLp_singleLinkKappa_mellinMeasure {sE mE βE κE DE σ : ℝ}
    (hsE : 0 < sE) (hmE : 0 < mE) (hβE : 0 < βE) (hκE : 0 < κE) (hDE : 0 < DE)
    (hσ0 : 0 < σ) (hσ_min : σ < min (κE * mE) (βE * sE)) :
    MemLp (fun x : ℝ ↦ (singleLinkKappa x sE mE βE κE DE : ℂ)) 2 (mellinMeasure (1 - σ)) := by
  rw [memLp_two_mellinMeasure_iff_rpow_smul]
  have hmeas_full : Measurable
      (fun t : ℝ ↦ t ^ ((1 - σ) - 1 / 2) • (singleLinkKappa t sE mE βE κE DE : ℂ)) :=
    (measurable_id.pow_const _).smul (Complex.continuous_ofReal.measurable.comp
      (measurable_singleLinkKappa sE mE βE κE DE))
  have hsq_meas : Measurable
      (fun t : ℝ ↦ ‖t ^ ((1 - σ) - 1 / 2) • (singleLinkKappa t sE mE βE κE DE : ℂ)‖ ^ 2) :=
    ((continuous_pow 2).comp continuous_norm).measurable.comp hmeas_full
  refine (memLp_two_iff_integrable_sq_norm hmeas_full.aestronglyMeasurable).mpr ?_
  have hσ_min' : σ < min (βE * sE) (κE * mE) := by rwa [min_comm]
  let ε : ℝ := (min (βE * sE) (κE * mE) - σ) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hσ_min')
  let cBot : ℝ := 1 - min (βE * sE) (κE * mE) + ε
  have hcBot : 1 - min (βE * sE) (κE * mE) < cBot := by dsimp [cBot]; linarith
  obtain ⟨CB, hCB, hbdBot⟩ := exists_rpow_bound_singleLinkKappa hsE hmE hβE hκE hDE hcBot
  let cTop : ℝ := 1 + σ
  have hcTop : 1 - min (βE * sE) (κE * mE) < cTop := by
    have hmin_pos : 0 < min (βE * sE) (κE * mE) := lt_min (mul_pos hβE hsE) (mul_pos hκE hmE)
    dsimp [cTop]; linarith
  obtain ⟨CT, hCT, hbdTop⟩ := exists_rpow_bound_singleLinkKappa hsE hmE hβE hκE hDE hcTop
  have hIoc : IntegrableOn
      (fun t : ℝ ↦ ‖t ^ ((1 - σ) - 1 / 2) • (singleLinkKappa t sE mE βE κE DE : ℂ)‖ ^ 2)
      (Ioc 0 1) volume := by
    have hpow_int : IntegrableOn (fun t : ℝ ↦ CB ^ 2 * t ^ ((min (βE * sE) (κE * mE) - σ) - 1))
        (Ioc 0 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [sub_pos.mpr hσ_min']))).const_mul
        (CB ^ 2)
    refine hpow_int.mono' hsq_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t (ht : t ∈ Ioc 0 1)
    have ht0 : 0 < t := ht.1
    have hκ0 : 0 ≤ singleLinkKappa t sE mE βE κE DE := singleLinkKappa_nonneg hsE hmE hβE hκE hDE t
    have hnorm : ‖t ^ ((1 - σ) - 1 / 2) • (singleLinkKappa t sE mE βE κE DE : ℂ)‖ ^ 2 =
        t ^ (1 - 2 * σ) * (singleLinkKappa t sE mE βE κE DE) ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Complex.norm_real,
        Real.norm_of_nonneg hκ0, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 2; push_cast; ring
    have hsq_le : (singleLinkKappa t sE mE βE κE DE) ^ 2 ≤ (CB * t ^ (-cBot)) ^ 2 :=
      pow_le_pow_left₀ hκ0 (hbdBot ht0) 2
    have hbd : t ^ (1 - 2 * σ) * (CB * t ^ (-cBot)) ^ 2 =
        CB ^ 2 * t ^ ((min (βE * sE) (κE * mE) - σ) - 1) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (-cBot)) 2, ← Real.rpow_mul ht0.le]
      have hexp : (1 - 2 * σ) + (-cBot * ((2 : ℕ) : ℝ)) = min (βE * sE) (κE * mE) - σ - 1 := by
        dsimp [cBot, ε]; ring
      rw [mul_left_comm, ← Real.rpow_add ht0, hexp]
    rw [Real.norm_of_nonneg (sq_nonneg _), hnorm]
    exact (mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg ht0.le _)).trans_eq hbd
  have hIoi : IntegrableOn
      (fun t : ℝ ↦ ‖t ^ ((1 - σ) - 1 / 2) • (singleLinkKappa t sE mE βE κE DE : ℂ)‖ ^ 2)
      (Ioi 1) volume := by
    have hpow_int : IntegrableOn (fun t : ℝ ↦ CT ^ 2 * t ^ (-1 - 4 * σ)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - 4 * σ < -1) zero_lt_one).const_mul (CT ^ 2)
    refine hpow_int.mono' hsq_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hκ0 : 0 ≤ singleLinkKappa t sE mE βE κE DE := singleLinkKappa_nonneg hsE hmE hβE hκE hDE t
    have hnorm : ‖t ^ ((1 - σ) - 1 / 2) • (singleLinkKappa t sE mE βE κE DE : ℂ)‖ ^ 2 =
        t ^ (1 - 2 * σ) * (singleLinkKappa t sE mE βE κE DE) ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Complex.norm_real,
        Real.norm_of_nonneg hκ0, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 2; push_cast; ring
    have hsq_le : (singleLinkKappa t sE mE βE κE DE) ^ 2 ≤ (CT * t ^ (-cTop)) ^ 2 :=
      pow_le_pow_left₀ hκ0 (hbdTop ht0) 2
    have hbd : t ^ (1 - 2 * σ) * (CT * t ^ (-cTop)) ^ 2 = CT ^ 2 * t ^ (-1 - 4 * σ) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (-cTop)) 2, ← Real.rpow_mul ht0.le]
      have hexp : (1 - 2 * σ) + (-cTop * ((2 : ℕ) : ℝ)) = -1 - 4 * σ := by
        dsimp [cTop]; ring
      rw [mul_left_comm, ← Real.rpow_add ht0, hexp]
    rw [Real.norm_of_nonneg (sq_nonneg _), hnorm]
    exact (mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg ht0.le _)).trans_eq hbd
  change IntegrableOn _ (Ioi 0) volume
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi

/-- **Mellin--Parseval contour representation of `Q_{ij}` (`prop:4prime`)**: for any vertical
abscissa `c` with `0 < c < min (κ_E * m_E) (β_E * s_E)`,
`(Q_{ij} : ℂ) = (2 * π)⁻¹ * ∫ y, M_{G_{B,ij}}(c + y i) * M_{f_{E,ij}}(1 - (c + y i))`. -/
theorem conditionalSuccessProb_eq_mellin_parseval
    {sB sE mB mE βB βE κB κE DB DE c : ℝ}
    (hsB : 0 < sB) (hsE : 0 < sE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hDB : 0 < DB) (hDE : 0 < DE)
    (hc0 : 0 < c) (hc_min : c < min (κE * mE) (βE * sE)) :
    (conditionalSuccessProb sB sE mB mE βB βE κB κE DB DE : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ,
        mellin (fun x : ℝ ↦ (singleLinkG x sB mB βB κB DB : ℂ)) ((c : ℂ) + (y : ℂ) * Complex.I) *
          mellin (fun x : ℝ ↦ (singleLinkKappa x sE mE βE κE DE : ℂ))
            (1 - ((c : ℂ) + (y : ℂ) * Complex.I)) := by
  let G : ℝ → ℂ := fun x ↦ (singleLinkG x sB mB βB κB DB : ℂ)
  let κ : ℝ → ℂ := fun x ↦ (singleLinkKappa x sE mE βE κE DE : ℂ)
  have hf1 : MellinConvergent G (c : ℂ) :=
    (hasMellin_singleLinkG hsB hmB hβB hκB hDB (q := (c : ℂ)) (by simpa using hc0)).1
  have hf2 : MemLp G 2 (mellinMeasure c) :=
    memLp_singleLinkG_mellinMeasure hsB hmB hβB hκB hDB hc0
  have hg1 : MellinConvergent κ ((1 - c : ℝ) : ℂ) :=
    (hasMellin_eavesdropperPDF hsE hmE hβE hκE hDE (q := ((1 - c : ℝ) : ℂ))
      (by simp only [Complex.ofReal_re]; linarith)).1
  have hg2 : MemLp κ 2 (mellinMeasure (1 - c)) :=
    memLp_singleLinkKappa_mellinMeasure hsE hmE hβE hκE hDE hc0 hc_min
  have hparseval := integral_cpow_mul_eq_mellin_parseval (w := (1 : ℂ)) (σ := c)
    hf1 hf2 (by simpa using hg1) (by simpa using hg2)
  have hlhs : ((conditionalSuccessProb sB sE mB mE βB βE κB κE DB DE : ℝ) : ℂ) =
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * G t * κ t := by
    rw [conditionalSuccessProb_def, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [G, κ]
  rw [hlhs, hparseval]

/-- Contour-invariant Fox-$H$ representation of `Q_{ij}` (`prop:4prime`, `eq:Qijprime`) for any
vertical contour `c` in `0 < c < min (κ_E * m_E) (β_E * s_E)`. -/
theorem conditionalSuccessProb_eq_foxHReal_contour
    {sB sE mB mE βB βE κB κE DB DE c : ℝ}
    (hsB : 0 < sB) (hsE : 0 < sE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hDB : 0 < DB) (hDE : 0 < DE)
    (hc0 : 0 < c) (hc_min : c < min (κE * mE) (βE * sE)) :
    conditionalSuccessProb sB sE mB mE βB βE κB κE DB DE =
      (Real.Gamma sB * Real.Gamma mB * Real.Gamma sE * Real.Gamma mE)⁻¹ *
        foxHReal c 3 2
          ![(1 - mE, κE⁻¹), (1 - sE, βE⁻¹), (1, 1)]
          ![(mB, κB⁻¹), (sB, βB⁻¹), (0, 1)] (DE / DB) := by
  have hparseval := conditionalSuccessProb_eq_mellin_parseval hsB hsE hmB hmE hβB hβE hκB hκE
    hDB hDE hc0 hc_min
  let a : Fin 3 → ℝ × ℝ := ![(1 - mE, κE⁻¹), (1 - sE, βE⁻¹), (1, 1)]
  let b : Fin 3 → ℝ × ℝ := ![(mB, κB⁻¹), (sB, βB⁻¹), (0, 1)]
  let cst : ℂ := ((Real.Gamma sB * Real.Gamma mB * Real.Gamma sE * Real.Gamma mE : ℝ)⁻¹ : ℂ)
  have hGsB : (Real.Gamma sB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hsB).ne'
  have hGmB : (Real.Gamma mB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hmB).ne'
  have hGsE : (Real.Gamma sE : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hsE).ne'
  have hGmE : (Real.Gamma mE : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hmE).ne'
  have hDB0 : (DB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDB.ne'
  have hint_eq : (fun y : ℝ ↦
      mellin (fun x : ℝ ↦ (singleLinkG x sB mB βB κB DB : ℂ)) ((c : ℂ) + (y : ℂ) * Complex.I) *
        mellin (fun x : ℝ ↦ (singleLinkKappa x sE mE βE κE DE : ℂ))
          (1 - ((c : ℂ) + (y : ℂ) * Complex.I))) =
      fun y : ℝ ↦ cst *
        (((DE / DB : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) •
          foxHKernel 3 2 a b ((c : ℂ) + (y : ℂ) * Complex.I)) := by
    ext y
    let q : ℂ := (c : ℂ) + (y : ℂ) * Complex.I
    have hq_re : q.re = c := by simp [q]
    have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hq_re; linarith
    have hmG := (hasMellin_singleLinkG hsB hmB hβB hκB hDB (q := q) (by simpa [hq_re] using hc0)).2
    have h1q_re : 1 - min (κE * mE) (βE * sE) < (1 - q).re := by
      have hqr : (1 - q).re = 1 - c := by simp [q]
      linarith
    have hmκ := (hasMellin_eavesdropperPDF hsE hmE hβE hκE hDE (q := 1 - q) h1q_re).2
    have hpow_eq : (DB : ℂ) ^ q * (DE : ℂ) ^ (1 - q - 1) =
        ((DE / DB : ℝ) : ℂ) ^ (-q) := by
      have harg : 1 - q - 1 = -q := by ring
      have hmul := Complex.mul_cpow_ofReal_nonneg (div_pos hDE hDB).le hDB.le (-q)
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hDB.ne'] at hmul
      have hDBq0 : (DB : ℂ) ^ q ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; exact not_and_or.mpr (Or.inl hDB0)
      have hinv : ((DE / DB : ℝ) : ℂ) ^ (-q) = (DB : ℂ) ^ q * ((DE : ℂ) ^ q)⁻¹ := by
        calc ((DE / DB : ℝ) : ℂ) ^ (-q)
            = (((DE / DB : ℝ) : ℂ) ^ (-q) * (DB : ℂ) ^ (-q)) * (DB : ℂ) ^ q := by
                rw [mul_assoc, Complex.cpow_neg (DB : ℂ) q, inv_mul_cancel₀ hDBq0, mul_one]
          _ = (DE : ℂ) ^ (-q) * (DB : ℂ) ^ q := by rw [hmul]
          _ = (DB : ℂ) ^ q * ((DE : ℂ) ^ q)⁻¹ := by rw [Complex.cpow_neg (DE : ℂ) q, mul_comm]
      rw [harg, hinv, Complex.cpow_neg (DE : ℂ) q]
    have hgam1 : q⁻¹ = Complex.Gamma q / Complex.Gamma (1 + q) := by
      rw [add_comm 1 q, Complex.Gamma_add_one q hq_ne]
      have hGq0 : Complex.Gamma q ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hq_re, hc0])
      field_simp [hq_ne, hGq0]
    have hsub1 : (mE : ℂ) + (1 - q - 1) / (κE : ℂ) = (mE : ℂ) - ((κE⁻¹ : ℝ) : ℂ) * q := by
      have hκ0 : (κE : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκE.ne'
      push_cast; field_simp [hκ0]; ring
    have hsub2 : (sE : ℂ) + (1 - q - 1) / (βE : ℂ) = (sE : ℂ) - ((βE⁻¹ : ℝ) : ℂ) * q := by
      have hβ0 : (βE : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβE.ne'
      push_cast; field_simp [hβ0]; ring
    have hadd1 : (mB : ℂ) + q / (κB : ℂ) = (mB : ℂ) + ((κB⁻¹ : ℝ) : ℂ) * q := by
      have hκ0 : (κB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκB.ne'
      push_cast; field_simp [hκ0]
    have hadd2 : (sB : ℂ) + q / (βB : ℂ) = (sB : ℂ) + ((βB⁻¹ : ℝ) : ℂ) * q := by
      have hβ0 : (βB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβB.ne'
      push_cast; field_simp [hβ0]
    rw [hmG, hmκ, foxHKernel_three_two, smul_eq_mul]
    rw [← hadd1, ← hadd2, ← hsub1, ← hsub2, ← hpow_eq, ← hgam1]
    dsimp only [cst]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  rw [hint_eq, integral_const_mul] at hparseval
  have hfox_eq : (2 * Real.pi : ℂ)⁻¹ *
      (cst * ∫ y : ℝ, ((DE / DB : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) •
        foxHKernel 3 2 a b ((c : ℂ) + (y : ℂ) * Complex.I)) =
      cst * foxH c 3 2 a b (DE / DB) := by
    rw [foxH_def, _root_.mellinInv, one_div, Complex.real_smul]
    push_cast
    ring
  rw [hfox_eq] at hparseval
  have hre := congrArg Complex.re hparseval
  rw [Complex.ofReal_re, ← ofReal_foxHReal c 3 2 a b (div_pos hDE hDB)] at hre
  dsimp only [cst] at hre
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  exact hre

/-- **Closed-form $H^{3,2}_{3,3}$ formula for `Q_{ij}` (`prop:4prime`, `eq:Qijprime`)**:
evaluated at the midpoint contour `c = min (κ_E * m_E) (β_E * s_E) / 2`. -/
theorem conditionalSuccessProb_eq_foxHReal
    {sB sE mB mE βB βE κB κE DB DE : ℝ}
    (hsB : 0 < sB) (hsE : 0 < sE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hDB : 0 < DB) (hDE : 0 < DE) :
    conditionalSuccessProb sB sE mB mE βB βE κB κE DB DE =
      (Real.Gamma sB * Real.Gamma mB * Real.Gamma sE * Real.Gamma mE)⁻¹ *
        foxHReal (min (κE * mE) (βE * sE) / 2) 3 2
          ![(1 - mE, κE⁻¹), (1 - sE, βE⁻¹), (1, 1)]
          ![(mB, κB⁻¹), (sB, βB⁻¹), (0, 1)] (DE / DB) := by
  have hmin_pos : 0 < min (κE * mE) (βE * sE) := lt_min (mul_pos hκE hmE) (mul_pos hβE hsE)
  exact conditionalSuccessProb_eq_foxHReal_contour hsB hsE hmB hmE hβB hβE hκB hκE hDB hDE
    (half_pos hmin_pos) (half_lt_self hmin_pos)

/-! ### Secrecy outage probability `P_o(r)` and `PNZSC` (`eq:SOP_PNZSC_def`, `eq:PNZSCprime`,
`eq:SOPgen`) -/

/-- Secrecy threshold function `h(x_E, r) = 2 ^ r * (1 + x_E) - 1` (`eq:SOP_PNZSC_def`,
`sec:secrecy_performance`). -/
def secrecyThreshold (xE r : ℝ) : ℝ :=
  (2 : ℝ) ^ r * (1 + xE) - 1

/-- Unfolding formula for `secrecyThreshold`. -/
theorem secrecyThreshold_def (xE r : ℝ) :
    secrecyThreshold xE r = (2 : ℝ) ^ r * (1 + xE) - 1 := rfl

/-- Zero-rate reduction `h(x_E, 0) = x_E`. -/
@[simp]
theorem secrecyThreshold_zero (xE : ℝ) : secrecyThreshold xE 0 = xE := by
  simp [secrecyThreshold_def]

/-- Monotonicity of `secrecyThreshold x_E r` in the target rate `r` for `0 ≤ 1 + x_E`. -/
theorem secrecyThreshold_mono_rate {xE r₁ r₂ : ℝ} (hxE : -1 ≤ xE) (hr : r₁ ≤ r₂) :
    secrecyThreshold xE r₁ ≤ secrecyThreshold xE r₂ := by
  rw [secrecyThreshold_def, secrecyThreshold_def]
  have hx1 : 0 ≤ 1 + xE := by linarith
  have hpow : (2 : ℝ) ^ r₁ ≤ (2 : ℝ) ^ r₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
  nlinarith

/-- Nonnegativity of `secrecyThreshold x_E r` when `0 ≤ x_E` and `0 ≤ r`. -/
theorem secrecyThreshold_nonneg {xE r : ℝ} (hxE : 0 ≤ xE) (hr : 0 ≤ r) :
    0 ≤ secrecyThreshold xE r := by
  calc (0 : ℝ) ≤ xE := hxE
    _ = secrecyThreshold xE 0 := (secrecyThreshold_zero xE).symm
    _ ≤ secrecyThreshold xE r := secrecyThreshold_mono_rate (by linarith) hr

/-- Secrecy outage probability `P_o(r) = Pr[γ_B ≤ 2^r(1 + γ_E) - 1]` under `jointChannelLaw`
(`eq:SOP_PNZSC_def`). -/
def secrecyOutageProb (kB kE mB mE βB βE κB κE θB θE τB τE ρ r : ℝ) : ℝ :=
  (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ).real
    {p : ℝ × ℝ | p.1 ≤ secrecyThreshold p.2 r}

/-- Unfolding formula for `secrecyOutageProb`. -/
theorem secrecyOutageProb_def (kB kE mB mE βB βE κB κE θB θE τB τE ρ r : ℝ) :
    secrecyOutageProb kB kE mB mE βB βE κB κE θB θE τB τE ρ r =
      (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ).real
        {p : ℝ × ℝ | p.1 ≤ secrecyThreshold p.2 r} := rfl

/-- Nonnegativity of `secrecyOutageProb`. -/
theorem secrecyOutageProb_nonneg (kB kE mB mE βB βE κB κE θB θE τB τE ρ r : ℝ) :
    0 ≤ secrecyOutageProb kB kE mB mE βB βE κB κE θB θE τB τE ρ r :=
  measureReal_nonneg

/-- Upper bound `secrecyOutageProb ≤ 1` for valid channel parameters. -/
theorem secrecyOutageProb_le_one {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (r : ℝ) :
    secrecyOutageProb kB kE mB mE βB βE κB κE θB θE τB τE ρ r ≤ 1 := by
  let _ := isProbabilityMeasure_jointChannelLaw (βB := βB) (βE := βE) (κB := κB) (κE := κE)
    hkB hkE hmB hmE hθB hθE hτB hτE hρ₀ hρ₁
  rw [secrecyOutageProb_def]
  calc (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ).real _
      ≤ (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ).real univ :=
        measureReal_mono (subset_univ _)
    _ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]

/-- Probability of non-zero secrecy capacity `PNZSC = 1 - P_o(0)` (`eq:SOP_PNZSC_def`). -/
def pnzsc (kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ) : ℝ :=
  1 - secrecyOutageProb kB kE mB mE βB βE κB κE θB θE τB τE ρ 0

/-- Unfolding formula for `pnzsc`. -/
theorem pnzsc_def (kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ) :
    pnzsc kB kE mB mE βB βE κB κE θB θE τB τE ρ =
      1 - secrecyOutageProb kB kE mB mE βB βE κB κE θB θE τB τE ρ 0 := rfl

/-- Zero-rate outage relation `P_o(0) = 1 - PNZSC`. -/
theorem secrecyOutageProb_zero_eq_one_sub_pnzsc (kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ) :
    secrecyOutageProb kB kE mB mE βB βE κB κE θB θE τB τE ρ 0 =
      1 - pnzsc kB kE mB mE βB βE κB κE θB θE τB τE ρ := by
  rw [pnzsc_def]; ring

private lemma secrecyOutageEvent_compl (r : ℝ) :
    ({p : ℝ × ℝ | p.1 ≤ secrecyThreshold p.2 r} : Set (ℝ × ℝ))ᶜ =
      {p : ℝ × ℝ | secrecyThreshold p.2 r < p.1} := by
  ext p; simp [not_le]

private lemma measurableSet_secrecyOutageEvent (r : ℝ) :
    MeasurableSet {p : ℝ × ℝ | p.1 ≤ secrecyThreshold p.2 r} := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ secrecyThreshold p.2 r) := by
    unfold secrecyThreshold
    fun_prop
  exact measurableSet_le measurable_fst hm

private lemma measurableSet_secrecySuccessEvent (r : ℝ) :
    MeasurableSet {p : ℝ × ℝ | secrecyThreshold p.2 r < p.1} := by
  rw [← secrecyOutageEvent_compl r]
  exact (measurableSet_secrecyOutageEvent r).compl

/-- Identification `PNZSC = Pr[γ_B > γ_E]` for valid channel parameters. -/
theorem pnzsc_eq_measureReal_gt {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    pnzsc kB kE mB mE βB βE κB κE θB θE τB τE ρ =
      (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ).real
        {p : ℝ × ℝ | p.2 < p.1} := by
  let _ := isProbabilityMeasure_jointChannelLaw (βB := βB) (βE := βE) (κB := κB) (κE := κE)
    hkB hkE hmB hmE hθB hθE hτB hτE hρ₀ hρ₁
  have hcomp := measureReal_add_measureReal_compl
    (μ := jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ)
    (measurableSet_secrecyOutageEvent 0)
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one,
    secrecyOutageEvent_compl] at hcomp
  have heq : {p : ℝ × ℝ | secrecyThreshold p.2 0 < p.1} = {p : ℝ × ℝ | p.2 < p.1} := by
    ext p; simp
  rw [pnzsc_def, secrecyOutageProb_def, ← heq, measureReal_def, measureReal_def]
  linarith

/-- Nonnegativity of `pnzsc`. -/
theorem pnzsc_nonneg {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    0 ≤ pnzsc kB kE mB mE βB βE κB κE θB θE τB τE ρ := by
  rw [pnzsc_eq_measureReal_gt hkB hkE hmB hmE hθB hθE hτB hτE hρ₀ hρ₁]
  exact measureReal_nonneg

/-- Upper bound `pnzsc ≤ 1`. -/
theorem pnzsc_le_one (kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ) :
    pnzsc kB kE mB mE βB βE κB κE θB θE τB τE ρ ≤ 1 := by
  rw [pnzsc_def]
  linarith [secrecyOutageProb_nonneg kB kE mB mE βB βE κB κE θB θE τB τE ρ 0]

/-- **Exact double-series general-rate SOP (`eq:SOPgen`) under `k_B ≤ k_E`**:
`P_o(r) = 1 - ∑_{i=0}^∞ ∑_{j=0}^∞ w_{ij} ∫_0^∞ G(h(x_2, r); i+k_B, ...) κ(x_2; i+j+k_E, ...) dx_2`.
-/
theorem secrecyOutageProb_eq_one_sub_tsum_of_le
    {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hk : kB ≤ kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (r : ℝ) :
    secrecyOutageProb kB kE mB mE βB βE κB κE θB θE τB τE ρ r =
      1 - ∑' i : ℕ, ∑' j : ℕ,
        bivariateGammaWeight kB kE ρ i j *
          ∫ xE : ℝ in Ioi 0,
            singleLinkG (secrecyThreshold xE r) ((i : ℝ) + kB) mB βB κB
              (compositeScale (condScale ρ θB) τB βB κB) *
            singleLinkKappa xE ((i : ℝ) + (j : ℝ) + kE) mE βE κE
              (compositeScale (condScale ρ θE) τE βE κE) := by
  have hkE : 0 < kE := hkB.trans_le hk
  have hΘB : 0 < condScale ρ θB := condScale_pos hρ₁ hθB
  have hΘE : 0 < condScale ρ θE := condScale_pos hρ₁ hθE
  let _ := isProbabilityMeasure_jointChannelLaw (βB := βB) (βE := βE) (κB := κB) (κE := κE)
    hkB hkE hmB hmE hθB hθE hτB hτE hρ₀ hρ₁
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | secrecyThreshold p.2 r < p.1}
  have hS : MeasurableSet S := measurableSet_secrecySuccessEvent r
  have hcomp := measureReal_add_measureReal_compl
    (μ := jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ)
    (measurableSet_secrecyOutageEvent r)
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one,
    secrecyOutageEvent_compl] at hcomp
  have hPo : secrecyOutageProb kB kE mB mE βB βE κB κE θB θE τB τE ρ r =
      1 - (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ).real S := by
    rw [secrecyOutageProb_def, measureReal_def, measureReal_def]
    linarith
  rw [hPo]
  congr 1
  have hlaw_S : (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ).real S =
      ∑' p : ℕ × ℕ,
        bivariateGammaWeight kB kE ρ p.1 p.2 *
          ((singleLinkLaw ((p.1 : ℝ) + kB) mB βB κB (condScale ρ θB) τB).prod
            (singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kE) mE βE κE
              (condScale ρ θE) τE)).real S := by
    rw [jointChannelLaw_of_le hk mB mE βB βE κB κE θB θE τB τE ρ,
      measureReal_def, Measure.sum_apply _ hS]
    have hfin : ∀ p : ℕ × ℕ,
        (ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) •
          ((singleLinkLaw ((p.1 : ℝ) + kB) mB βB κB (condScale ρ θB) τB).prod
            (singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kE) mE βE κE
              (condScale ρ θE) τE))) S ≠ ⊤ := fun p ↦ by
      have h1 : 0 < (p.1 : ℝ) + kB := by positivity
      have h2 : 0 < (p.1 : ℝ) + (p.2 : ℝ) + kE := by positivity
      let _ := isProbabilityMeasure_singleLinkLaw (β := βB) (κe := κB) h1 hmB hΘB hτB
      let _ := isProbabilityMeasure_singleLinkLaw (β := βE) (κe := κE) h2 hmE hΘE hτE
      have hle : (ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) •
          ((singleLinkLaw ((p.1 : ℝ) + kB) mB βB κB (condScale ρ θB) τB).prod
            (singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kE) mE βE κE
              (condScale ρ θE) τE))) S ≤
          ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) := by
        simp only [smul_apply, smul_eq_mul]
        calc _ ≤ ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) *
              ((singleLinkLaw ((p.1 : ℝ) + kB) mB βB κB (condScale ρ θB) τB).prod
                (singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kE) mE βE κE
                  (condScale ρ θE) τE)) univ := by gcongr; exact subset_univ _
          _ = ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) := by
              rw [measure_univ, mul_one]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    rw [ENNReal.tsum_toReal_eq hfin]
    refine tsum_congr fun p ↦ ?_
    simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul, measureReal_def]
    rw [ENNReal.toReal_ofReal (bivariateGammaWeight_nonneg hkB.le hk hρ₀ hρ₁.le p.1 p.2)]
  have hm_thr : Measurable (fun xE : ℝ ↦ secrecyThreshold xE r) := by
    unfold secrecyThreshold; fun_prop
  have hterm_eq : ∀ p : ℕ × ℕ,
      bivariateGammaWeight kB kE ρ p.1 p.2 *
          ((singleLinkLaw ((p.1 : ℝ) + kB) mB βB κB (condScale ρ θB) τB).prod
            (singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kE) mE βE κE
              (condScale ρ θE) τE)).real S =
        bivariateGammaWeight kB kE ρ p.1 p.2 *
          ∫ xE : ℝ in Ioi 0,
            singleLinkG (secrecyThreshold xE r) ((p.1 : ℝ) + kB) mB βB κB
              (compositeScale (condScale ρ θB) τB βB κB) *
            singleLinkKappa xE ((p.1 : ℝ) + (p.2 : ℝ) + kE) mE βE κE
              (compositeScale (condScale ρ θE) τE βE κE) := fun p ↦ by
    congr 1
    exact (integral_singleLinkG_comp_mul_singleLinkKappa_eq_prod_measureReal hm_thr
      (by positivity) (by positivity) hmB hmE hβB hβE hκB hκE hΘB hΘE hτB hτE).symm
  have hsum_prod : Summable fun p : ℕ × ℕ ↦
      bivariateGammaWeight kB kE ρ p.1 p.2 *
        ((singleLinkLaw ((p.1 : ℝ) + kB) mB βB κB (condScale ρ θB) τB).prod
          (singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kE) mE βE κE
            (condScale ρ θE) τE)).real S := by
    refine .of_nonneg_of_le (fun p ↦ mul_nonneg
      (bivariateGammaWeight_nonneg hkB.le hk hρ₀ hρ₁.le p.1 p.2) measureReal_nonneg)
      (fun p ↦ ?_) (summable_bivariateGammaWeight (kB := kB) (kE := kE) hρ₀ hρ₁)
    have h1 : 0 < (p.1 : ℝ) + kB := by positivity
    have h2 : 0 < (p.1 : ℝ) + (p.2 : ℝ) + kE := by positivity
    let _ := isProbabilityMeasure_singleLinkLaw (β := βB) (κe := κB) h1 hmB hΘB hτB
    let _ := isProbabilityMeasure_singleLinkLaw (β := βE) (κe := κE) h2 hmE hΘE hτE
    have hle1 : ((singleLinkLaw ((p.1 : ℝ) + kB) mB βB κB (condScale ρ θB) τB).prod
        (singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kE) mE βE κE (condScale ρ θE) τE)).real S ≤ 1 := by
      calc _ ≤ ((singleLinkLaw ((p.1 : ℝ) + kB) mB βB κB (condScale ρ θB) τB).prod
              (singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kE) mE βE κE
                (condScale ρ θE) τE)).real univ := measureReal_mono (subset_univ _)
        _ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    exact mul_le_of_le_one_right (bivariateGammaWeight_nonneg hkB.le hk hρ₀ hρ₁.le p.1 p.2) hle1
  rw [hlaw_S, hsum_prod.tsum_prod]
  refine tsum_congr fun i ↦ tsum_congr fun j ↦ hterm_eq (i, j)

/-- **Exact double-series general-rate SOP (`eq:SOPgen`) under `k_E < k_B`**: complementary
expansion obtained by interchanging the correlated shadowing indices `(B ↔ E)`. -/
theorem secrecyOutageProb_eq_one_sub_tsum_of_gt
    {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hk : kE < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (r : ℝ) :
    secrecyOutageProb kB kE mB mE βB βE κB κE θB θE τB τE ρ r =
      1 - ∑' i : ℕ, ∑' j : ℕ,
        bivariateGammaWeight kE kB ρ i j *
          ∫ xE : ℝ in Ioi 0,
            singleLinkG (secrecyThreshold xE r) ((i : ℝ) + (j : ℝ) + kB) mB βB κB
              (compositeScale (condScale ρ θB) τB βB κB) *
            singleLinkKappa xE ((i : ℝ) + kE) mE βE κE
              (compositeScale (condScale ρ θE) τE βE κE) := by
  have hkB : 0 < kB := hkE.trans hk
  have hΘB : 0 < condScale ρ θB := condScale_pos hρ₁ hθB
  have hΘE : 0 < condScale ρ θE := condScale_pos hρ₁ hθE
  let _ := isProbabilityMeasure_jointChannelLaw (βB := βB) (βE := βE) (κB := κB) (κE := κE)
    hkB hkE hmB hmE hθB hθE hτB hτE hρ₀ hρ₁
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | secrecyThreshold p.2 r < p.1}
  have hS : MeasurableSet S := measurableSet_secrecySuccessEvent r
  have hcomp := measureReal_add_measureReal_compl
    (μ := jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ)
    (measurableSet_secrecyOutageEvent r)
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one,
    secrecyOutageEvent_compl] at hcomp
  have hPo : secrecyOutageProb kB kE mB mE βB βE κB κE θB θE τB τE ρ r =
      1 - (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ).real S := by
    rw [secrecyOutageProb_def, measureReal_def, measureReal_def]
    linarith
  rw [hPo]
  congr 1
  have hswap : (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ).real S =
      (jointChannelLaw kE kB mE mB βE βB κE κB θE θB τE τB ρ).real (Prod.swap ⁻¹' S) := by
    rw [← jointChannelLaw_map_swap kE kB mE mB βE βB κE κB θE θB τE τB ρ,
      map_measureReal_apply measurable_swap hS]
  have hlaw_S : (jointChannelLaw kE kB mE mB βE βB κE κB θE θB τE τB ρ).real (Prod.swap ⁻¹' S) =
      ∑' p : ℕ × ℕ,
        bivariateGammaWeight kE kB ρ p.1 p.2 *
          ((singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kB) mB βB κB (condScale ρ θB) τB).prod
            (singleLinkLaw ((p.1 : ℝ) + kE) mE βE κE (condScale ρ θE) τE)).real S := by
    rw [jointChannelLaw_of_le hk.le mE mB βE βB κE κB θE θB τE τB ρ,
      measureReal_def, Measure.sum_apply _ (measurable_swap hS)]
    have hfin : ∀ p : ℕ × ℕ,
        (ENNReal.ofReal (bivariateGammaWeight kE kB ρ p.1 p.2) •
          ((singleLinkLaw ((p.1 : ℝ) + kE) mE βE κE (condScale ρ θE) τE).prod
            (singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kB) mB βB κB
              (condScale ρ θB) τB))) (Prod.swap ⁻¹' S) ≠ ⊤ := fun p ↦ by
      have h1 : 0 < (p.1 : ℝ) + kE := by positivity
      have h2 : 0 < (p.1 : ℝ) + (p.2 : ℝ) + kB := by positivity
      let _ := isProbabilityMeasure_singleLinkLaw (β := βE) (κe := κE) h1 hmE hΘE hτE
      let _ := isProbabilityMeasure_singleLinkLaw (β := βB) (κe := κB) h2 hmB hΘB hτB
      have hle : (ENNReal.ofReal (bivariateGammaWeight kE kB ρ p.1 p.2) •
          ((singleLinkLaw ((p.1 : ℝ) + kE) mE βE κE (condScale ρ θE) τE).prod
            (singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kB) mB βB κB
              (condScale ρ θB) τB))) (Prod.swap ⁻¹' S) ≤
          ENNReal.ofReal (bivariateGammaWeight kE kB ρ p.1 p.2) := by
        simp only [smul_apply, smul_eq_mul]
        calc _ ≤ ENNReal.ofReal (bivariateGammaWeight kE kB ρ p.1 p.2) *
              ((singleLinkLaw ((p.1 : ℝ) + kE) mE βE κE (condScale ρ θE) τE).prod
                (singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kB) mB βB κB
                  (condScale ρ θB) τB)) univ := by gcongr; exact subset_univ _
          _ = ENNReal.ofReal (bivariateGammaWeight kE kB ρ p.1 p.2) := by
              rw [measure_univ, mul_one]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    rw [ENNReal.tsum_toReal_eq hfin]
    refine tsum_congr fun p ↦ ?_
    have h1 : 0 < (p.1 : ℝ) + kE := by positivity
    have h2 : 0 < (p.1 : ℝ) + (p.2 : ℝ) + kB := by positivity
    let _ := isProbabilityMeasure_singleLinkLaw (β := βE) (κe := κE) h1 hmE hΘE hτE
    let _ := isProbabilityMeasure_singleLinkLaw (β := βB) (κe := κB) h2 hmB hΘB hτB
    simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul, measureReal_def]
    rw [ENNReal.toReal_ofReal (bivariateGammaWeight_nonneg hkE.le hk.le hρ₀ hρ₁.le p.1 p.2)]
    congr 2
    rw [← Measure.map_apply measurable_swap hS, Measure.prod_swap]
  have hm_thr : Measurable (fun xE : ℝ ↦ secrecyThreshold xE r) := by
    unfold secrecyThreshold; fun_prop
  have hterm_eq : ∀ p : ℕ × ℕ,
      bivariateGammaWeight kE kB ρ p.1 p.2 *
          ((singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kB) mB βB κB (condScale ρ θB) τB).prod
            (singleLinkLaw ((p.1 : ℝ) + kE) mE βE κE (condScale ρ θE) τE)).real S =
        bivariateGammaWeight kE kB ρ p.1 p.2 *
          ∫ xE : ℝ in Ioi 0,
            singleLinkG (secrecyThreshold xE r) ((p.1 : ℝ) + (p.2 : ℝ) + kB) mB βB κB
              (compositeScale (condScale ρ θB) τB βB κB) *
            singleLinkKappa xE ((p.1 : ℝ) + kE) mE βE κE
              (compositeScale (condScale ρ θE) τE βE κE) := fun p ↦ by
    congr 1
    exact (integral_singleLinkG_comp_mul_singleLinkKappa_eq_prod_measureReal hm_thr
      (by positivity) (by positivity) hmB hmE hβB hβE hκB hκE hΘB hΘE hτB hτE).symm
  have hsum_prod : Summable fun p : ℕ × ℕ ↦
      bivariateGammaWeight kE kB ρ p.1 p.2 *
        ((singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kB) mB βB κB (condScale ρ θB) τB).prod
          (singleLinkLaw ((p.1 : ℝ) + kE) mE βE κE (condScale ρ θE) τE)).real S := by
    refine .of_nonneg_of_le (fun p ↦ mul_nonneg
      (bivariateGammaWeight_nonneg hkE.le hk.le hρ₀ hρ₁.le p.1 p.2) measureReal_nonneg)
      (fun p ↦ ?_) (summable_bivariateGammaWeight (kB := kE) (kE := kB) hρ₀ hρ₁)
    have h1 : 0 < (p.1 : ℝ) + (p.2 : ℝ) + kB := by positivity
    have h2 : 0 < (p.1 : ℝ) + kE := by positivity
    let _ := isProbabilityMeasure_singleLinkLaw (β := βB) (κe := κB) h1 hmB hΘB hτB
    let _ := isProbabilityMeasure_singleLinkLaw (β := βE) (κe := κE) h2 hmE hΘE hτE
    have hle1 : ((singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kB) mB βB κB (condScale ρ θB) τB).prod
        (singleLinkLaw ((p.1 : ℝ) + kE) mE βE κE (condScale ρ θE) τE)).real S ≤ 1 := by
      calc _ ≤ ((singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kB) mB βB κB (condScale ρ θB) τB).prod
              (singleLinkLaw ((p.1 : ℝ) + kE) mE βE κE
                (condScale ρ θE) τE)).real univ := measureReal_mono (subset_univ _)
        _ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    exact mul_le_of_le_one_right (bivariateGammaWeight_nonneg hkE.le hk.le hρ₀ hρ₁.le p.1 p.2) hle1
  rw [hswap, hlaw_S, hsum_prod.tsum_prod]
  refine tsum_congr fun i ↦ tsum_congr fun j ↦ hterm_eq (i, j)

/-- **Closed-form double-series expansion of `PNZSC` (`eq:PNZSCprime`) under `k_B ≤ k_E`**:
`PNZSC = ∑_{i=0}^∞ ∑_{j=0}^∞ w_{ij} Q_{ij}` where each `Q_{ij}` admits the closed-form
`H^{3,2}_{3,3}` evaluation of `conditionalSuccessProb_eq_foxHReal`. -/
theorem pnzsc_eq_tsum_of_le
    {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hk : kB ≤ kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    pnzsc kB kE mB mE βB βE κB κE θB θE τB τE ρ =
      ∑' i : ℕ, ∑' j : ℕ,
        bivariateGammaWeight kB kE ρ i j *
          conditionalSuccessProb ((i : ℝ) + kB) ((i : ℝ) + (j : ℝ) + kE) mB mE βB βE κB κE
            (compositeScale (condScale ρ θB) τB βB κB)
            (compositeScale (condScale ρ θE) τE βE κE) := by
  rw [pnzsc_def,
    secrecyOutageProb_eq_one_sub_tsum_of_le hkB hk hmB hmE hβB hβE hκB hκE hθB hθE hτB hτE
      hρ₀ hρ₁ 0]
  simp only [secrecyThreshold_zero, sub_sub_cancel, conditionalSuccessProb_def]

/-- **Closed-form double-series expansion of `PNZSC` under `k_E < k_B`**. -/
theorem pnzsc_eq_tsum_of_gt
    {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hk : kE < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    pnzsc kB kE mB mE βB βE κB κE θB θE τB τE ρ =
      ∑' i : ℕ, ∑' j : ℕ,
        bivariateGammaWeight kE kB ρ i j *
          conditionalSuccessProb ((i : ℝ) + (j : ℝ) + kB) ((i : ℝ) + kE) mB mE βB βE κB κE
            (compositeScale (condScale ρ θB) τB βB κB)
            (compositeScale (condScale ρ θE) τE βE κE) := by
  rw [pnzsc_def,
    secrecyOutageProb_eq_one_sub_tsum_of_gt hk hkE hmB hmE hβB hβE hκB hκE hθB hθE hτB hτE
      hρ₀ hρ₁ 0]
  simp only [secrecyThreshold_zero, sub_sub_cancel, conditionalSuccessProb_def]

/-- **Closed-form Fox-$H$ double series for `PNZSC` (`prop:4prime`, `eq:Qijprime`,
`eq:PNZSCprime`) under `k_B ≤ k_E`**: expresses every conditional success term `Q_{ij}` via the
explicit `H^{3,2}_{3,3}` contour evaluation. -/
theorem pnzsc_eq_foxHReal_tsum_of_le
    {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hk : kB ≤ kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    pnzsc kB kE mB mE βB βE κB κE θB θE τB τE ρ =
      ∑' i : ℕ, ∑' j : ℕ,
        let sB : ℝ := (i : ℝ) + kB
        let sE : ℝ := (i : ℝ) + (j : ℝ) + kE
        let DB : ℝ := compositeScale (condScale ρ θB) τB βB κB
        let DE : ℝ := compositeScale (condScale ρ θE) τE βE κE
        bivariateGammaWeight kB kE ρ i j *
          ((Real.Gamma sB * Real.Gamma mB * Real.Gamma sE * Real.Gamma mE)⁻¹ *
            foxHReal (min (κE * mE) (βE * sE) / 2) 3 2
              ![(1 - mE, κE⁻¹), (1 - sE, βE⁻¹), (1, 1)]
              ![(mB, κB⁻¹), (sB, βB⁻¹), (0, 1)] (DE / DB)) := by
  have hkE : 0 < kE := hkB.trans_le hk
  have hDB : 0 < compositeScale (condScale ρ θB) τB βB κB :=
    compositeScale_pos (condScale_pos hρ₁ hθB) hτB βB κB
  have hDE : 0 < compositeScale (condScale ρ θE) τE βE κE :=
    compositeScale_pos (condScale_pos hρ₁ hθE) hτE βE κE
  rw [pnzsc_eq_tsum_of_le hkB hk hmB hmE hβB hβE hκB hκE hθB hθE hτB hτE hρ₀ hρ₁]
  refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
  dsimp only
  congr 1
  exact conditionalSuccessProb_eq_foxHReal (by positivity) (by positivity)
    hmB hmE hβB hβE hκB hκE hDB hDE

/-- **Closed-form Fox-$H$ double series for `PNZSC` (`prop:4prime`, `eq:Qijprime`,
`eq:PNZSCprime`) under `k_E < k_B`**. -/
theorem pnzsc_eq_foxHReal_tsum_of_gt
    {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hk : kE < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    pnzsc kB kE mB mE βB βE κB κE θB θE τB τE ρ =
      ∑' i : ℕ, ∑' j : ℕ,
        let sB : ℝ := (i : ℝ) + (j : ℝ) + kB
        let sE : ℝ := (i : ℝ) + kE
        let DB : ℝ := compositeScale (condScale ρ θB) τB βB κB
        let DE : ℝ := compositeScale (condScale ρ θE) τE βE κE
        bivariateGammaWeight kE kB ρ i j *
          ((Real.Gamma sB * Real.Gamma mB * Real.Gamma sE * Real.Gamma mE)⁻¹ *
            foxHReal (min (κE * mE) (βE * sE) / 2) 3 2
              ![(1 - mE, κE⁻¹), (1 - sE, βE⁻¹), (1, 1)]
              ![(mB, κB⁻¹), (sB, βB⁻¹), (0, 1)] (DE / DB)) := by
  have hkB : 0 < kB := hkE.trans hk
  have hDB : 0 < compositeScale (condScale ρ θB) τB βB κB :=
    compositeScale_pos (condScale_pos hρ₁ hθB) hτB βB κB
  have hDE : 0 < compositeScale (condScale ρ θE) τE βE κE :=
    compositeScale_pos (condScale_pos hρ₁ hθE) hτE βE κE
  rw [pnzsc_eq_tsum_of_gt hk hkE hmB hmE hβB hβE hκB hκE hθB hθE hτB hτE hρ₀ hρ₁]
  refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
  dsimp only
  congr 1
  exact conditionalSuccessProb_eq_foxHReal (by positivity) (by positivity)
    hmB hmE hβB hβE hκB hκE hDB hDE

/-! ### Monotonicity, asymptotic saturation, symmetric-link value, and Section 6 cases -/

/-- **Monotonicity of `secrecyOutageProb` in the target rate `r`** (`sec:numerical_results`,
`fig:Fig_1`): for `r₁ ≤ r₂`, `P_o(r₁) ≤ P_o(r₂)`. -/
theorem secrecyOutageProb_mono_rate
    {kB kE mB mE βB βE κB κE θB θE τB τE ρ r₁ r₂ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hr : r₁ ≤ r₂) :
    secrecyOutageProb kB kE mB mE βB βE κB κE θB θE τB τE ρ r₁ ≤
      secrecyOutageProb kB kE mB mE βB βE κB κE θB θE τB τE ρ r₂ := by
  let μ := jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ
  let _ := isProbabilityMeasure_jointChannelLaw (βB := βB) (βE := βE) (κB := κB) (κE := κE)
    hkB hkE hmB hmE hθB hθE hτB hτE hρ₀ hρ₁
  have hmono_ae :
      {p : ℝ × ℝ | p.1 ≤ secrecyThreshold p.2 r₁} ≤ᵐ[μ]
        {p : ℝ × ℝ | p.1 ≤ secrecyThreshold p.2 r₂} := by
    filter_upwards [ae_pos_jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ] with p hp h1
    exact h1.trans (secrecyThreshold_mono_rate (by linarith [hp.2]) hr)
  rw [secrecyOutageProb_def, secrecyOutageProb_def, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hmono_ae)

/-- **High-rate saturation of `secrecyOutageProb`** (`sec:numerical_results`, `fig:Fig_1`):
`P_o(r) → 1` as `r → +∞`. -/
theorem tendsto_secrecyOutageProb_atTop
    {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Tendsto (fun r : ℝ ↦ secrecyOutageProb kB kE mB mE βB βE κB κE θB θE τB τE ρ r)
      atTop (𝓝 1) := by
  let μ := jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ
  let _ := isProbabilityMeasure_jointChannelLaw (βB := βB) (βE := βE) (κB := κB) (κE := κE)
    hkB hkE hmB hmE hθB hθE hτB hτE hρ₀ hρ₁
  let F : ℝ → ℝ × ℝ → ℝ := fun r ↦ {p : ℝ × ℝ | p.1 ≤ secrecyThreshold p.2 r}.indicator 1
  have hF_meas : ∀ᶠ r in atTop, AEStronglyMeasurable (F r) μ :=
    .of_forall fun r ↦
      (measurable_const.indicator (measurableSet_secrecyOutageEvent r)).aestronglyMeasurable
  have hF_bd : ∀ᶠ r in atTop, ∀ᵐ p ∂μ, ‖F r p‖ ≤ (1 : ℝ) :=
    .of_forall fun r ↦ .of_forall fun p ↦ by
      dsimp only [F]
      by_cases hp : p.1 ≤ secrecyThreshold p.2 r <;> simp [hp]
  have h_lim : ∀ᵐ p ∂μ, Tendsto (fun r : ℝ ↦ F r p) atTop (𝓝 (1 : ℝ)) := by
    filter_upwards [ae_pos_jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ] with p hp
    have h_ten : Tendsto (fun r : ℝ ↦ secrecyThreshold p.2 r) atTop atTop := by
      have h2 : Tendsto (fun r : ℝ ↦ (2 : ℝ) ^ r) atTop atTop :=
        tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) (by norm_num)
      have h1p : 0 < 1 + p.2 := by linarith [hp.2]
      exact (h2.atTop_mul_const h1p).atTop_add tendsto_const_nhds
    have hev : ∀ᶠ r in atTop, F r p = 1 := by
      filter_upwards [h_ten.eventually_ge_atTop p.1] with r hr
      simp [F, hr]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have h_td := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hF_meas hF_bd (integrable_const (1 : ℝ)) h_lim
  have hF_eq : ∀ r : ℝ, (∫ p : ℝ × ℝ, F r p ∂μ) =
      secrecyOutageProb kB kE mB mE βB βE κB κE θB θE τB τE ρ r := fun r ↦ by
    dsimp only [F]
    rw [integral_indicator_one (measurableSet_secrecyOutageEvent r), secrecyOutageProb_def]
  simp_rw [hF_eq, integral_const, probReal_univ, smul_eq_mul, mul_one] at h_td
  exact h_td

/-- **Symmetric-link zero-rate identity (`fig:Fig_1`)**: when both links share identical fading
parameters `(k, m, β, κ_e, θ, τ)` (under any shadowing correlation `ρ ∈ [0, 1)`), the zero-rate
outage probability equals `1 / 2` exactly. -/
theorem secrecyOutageProb_zero_symm {k m β κe θ τ ρ : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hβ : 0 < β) (hκ : 0 < κe)
    (hθ : 0 < θ) (hτ : 0 < τ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    secrecyOutageProb k k m m β β κe κe θ θ τ τ ρ 0 = 1 / 2 := by
  let μ := jointChannelLaw k k m m β β κe κe θ θ τ τ ρ
  let _ := isProbabilityMeasure_jointChannelLaw (βB := β) (βE := β) (κB := κe) (κE := κe)
    hk hk hm hm hθ hθ hτ hτ hρ₀ hρ₁
  have hswap : μ.map Prod.swap = μ := jointChannelLaw_map_swap k k m m β β κe κe θ θ τ τ ρ
  let L : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  let R : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hL : MeasurableSet L := measurableSet_le measurable_fst measurable_snd
  have hR : MeasurableSet R := measurableSet_le measurable_snd measurable_fst
  have hLR_eq : μ.real L = μ.real R := by
    have hpre : Prod.swap ⁻¹' L = R := by ext p; rfl
    calc μ.real L = (μ.map Prod.swap).real L := by rw [hswap]
      _ = μ.real R := by rw [map_measureReal_apply measurable_swap hL, hpre]
  have hdiag_vol : (volume.prod volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [Measure.prod_apply hD]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hD) |>.mpr (.of_forall fun x ↦ ?_)
    have hpre : (fun y : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      ext y; simp [eq_comm]
    dsimp only
    change volume ((fun y : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = (0 : ℝ → ℝ≥0∞) x
    rw [hpre, Real.volume_singleton]
    rfl
  have hdiag_mu : μ {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    dsimp only [μ]
    rw [jointChannelLaw_eq_withDensity hk hk hm hm hβ hβ hκ hκ hθ hθ hτ hτ hρ₀ hρ₁]
    exact withDensity_absolutelyContinuous _ _ hdiag_vol
  have hL_inter_R : L ∩ R = {p : ℝ × ℝ | p.1 = p.2} := by
    ext p; simp [L, R, le_antisymm_iff]
  have hL_union_R : L ∪ R = univ := by
    ext p; simpa [L, R] using le_total p.1 p.2
  have hadd := measureReal_union_add_inter (μ := μ) (s := L) (t := R) hR
  rw [hL_union_R, hL_inter_R, measureReal_def, measure_univ, ENNReal.toReal_one,
    measureReal_def, hdiag_mu, ENNReal.toReal_zero, add_zero, ← hLR_eq] at hadd
  have hPo0 : secrecyOutageProb k k m m β β κe κe θ θ τ τ ρ 0 = μ.real L := by
    rw [secrecyOutageProb_def]
    congr 1 with p
    simp [L]
  linarith

/-- Symmetric-link `PNZSC = 1 / 2` under identical link parameters (`fig:Fig_1`). -/
theorem pnzsc_symm {k m β κe θ τ ρ : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hβ : 0 < β) (hκ : 0 < κe)
    (hθ : 0 < θ) (hτ : 0 < τ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    pnzsc k k m m β β κe κe θ θ τ τ ρ = 1 / 2 := by
  rw [pnzsc_def, secrecyOutageProb_zero_symm hk hm hβ hκ hθ hτ hρ₀ hρ₁]
  norm_num

/-- Nakagami-`m`/GG specialization (`κ_B = κ_E = 1`, `τ_ℓ = tauOfMean m_ℓ 1 1`) of
`secrecyOutageProb`. -/
theorem secrecyOutageProb_nakagami_gg {kB kE mB mE βB βE θB θE ρ r : ℝ}
    (hmB : 0 < mB) (hmE : 0 < mE) :
    secrecyOutageProb kB kE mB mE βB βE 1 1 θB θE (tauOfMean mB 1 1) (tauOfMean mE 1 1) ρ r =
      (((bivariateGammaMeasure kB kE θB θE ρ).prod
        ((gammaMeasure mB mB).prod (gammaMeasure mE mE))).map
          (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.1 ^ βB⁻¹ * p.2.1, p.1.2 ^ βE⁻¹ * p.2.2))).real
        {p : ℝ × ℝ | p.1 ≤ secrecyThreshold p.2 r} := by
  rw [secrecyOutageProb_def, jointChannelLaw_nakagami_gg hmB hmE]

/-- Nakagami-`m`/Gamma specialization (`κ_B = κ_E = β_B = β_E = 1`, `τ_ℓ = tauOfMean m_ℓ 1 1`)
of `secrecyOutageProb`. -/
theorem secrecyOutageProb_nakagami_gamma {kB kE mB mE θB θE ρ r : ℝ}
    (hmB : 0 < mB) (hmE : 0 < mE) :
    secrecyOutageProb kB kE mB mE 1 1 1 1 θB θE (tauOfMean mB 1 1) (tauOfMean mE 1 1) ρ r =
      (((bivariateGammaMeasure kB kE θB θE ρ).prod
        ((gammaMeasure mB mB).prod (gammaMeasure mE mE))).map
          (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.1 * p.2.1, p.1.2 * p.2.2))).real
        {p : ℝ × ℝ | p.1 ≤ secrecyThreshold p.2 r} := by
  rw [secrecyOutageProb_def, jointChannelLaw_nakagami_gamma hmB hmE]

/-- **Section 6 (`fig:Fig_1`) non-vacuity and joint consistency witness**:
for `k_1 = k_2 = 1`, `m_1 = m_2 = 4`, `ρ = 0.6`, `γ̄_1 = γ̄_2 = 10^{0.4}` (`4` dB), and any
positive GG exponents `(β, κ)` (covering the four Fig. 1 curves
`{(1, 1), (3/2, 1), (1, 3/2), (3/2, 3/2)}`), `jointChannelLaw` is a probability measure with mean
SNR `10^{0.4}` on each link, `conditionalSuccessProb` equals its `H^{3,2}_{3,3}` formula,
`P_o(0) = PNZSC = 1 / 2`, `P_o(r)` increases with `r`, and `P_o(r) → 1` as `r → +∞`. -/
theorem fig1_secrecyOutage_witness {β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    let k : ℝ := 1
    let m : ℝ := 4
    let ρ : ℝ := 3 / 5
    let γBar : ℝ := (10 : ℝ) ^ ((4 : ℝ) / 10)
    let θ : ℝ := thetaOfSNR γBar 1 1 k β
    let τ : ℝ := tauOfMean m κ 1
    let D : ℝ := compositeScale (condScale ρ θ) τ β κ
    IsProbabilityMeasure (jointChannelLaw k k m m β β κ κ θ θ τ τ ρ) ∧
      ((∫ x : ℝ × ℝ, x.1 ∂jointChannelLaw k k m m β β κ κ θ θ τ τ ρ) = γBar) ∧
      ((∫ x : ℝ × ℝ, x.2 ∂jointChannelLaw k k m m β β κ κ θ θ τ τ ρ) = γBar) ∧
      (conditionalSuccessProb k k m m β β κ κ D D =
        (Real.Gamma k * Real.Gamma m * Real.Gamma k * Real.Gamma m)⁻¹ *
          foxHReal (min (κ * m) (β * k) / 2) 3 2
            ![(1 - m, κ⁻¹), (1 - k, β⁻¹), (1, 1)]
            ![(m, κ⁻¹), (k, β⁻¹), (0, 1)] (D / D)) ∧
      (secrecyOutageProb k k m m β β κ κ θ θ τ τ ρ 0 = 1 / 2) ∧
      (pnzsc k k m m β β κ κ θ θ τ τ ρ = 1 / 2) ∧
      Monotone (fun r : ℝ ↦ secrecyOutageProb k k m m β β κ κ θ θ τ τ ρ r) ∧
      Tendsto (fun r : ℝ ↦ secrecyOutageProb k k m m β β κ κ θ θ τ τ ρ r) atTop (𝓝 1) := by
  intro k m ρ γBar θ τ D
  have hk : 0 < k := zero_lt_one
  have hm : 0 < m := by norm_num
  have hγ : 0 < γBar := Real.rpow_pos_of_pos (by norm_num) _
  have hρ₀ : 0 ≤ ρ := by norm_num
  have hρ₁ : ρ < 1 := by norm_num
  have hθ : 0 < θ := thetaOfSNR_pos hγ zero_lt_one zero_lt_one hk hβ
  have hτ : 0 < τ := tauOfMean_pos hm hκ zero_lt_one
  have hD : 0 < D := compositeScale_pos (condScale_pos hρ₁ hθ) hτ β κ
  refine ⟨isProbabilityMeasure_jointChannelLaw hk hk hm hm hθ hθ hτ hτ hρ₀ hρ₁,
    integral_fst_jointChannelLaw_of_snr hγ hk hk hm hm hβ hκ hθ hτ hρ₀ hρ₁,
    integral_snd_jointChannelLaw_of_snr hγ hk hk hm hm hβ hκ hθ hτ hρ₀ hρ₁,
    conditionalSuccessProb_eq_foxHReal hk hk hm hm hβ hβ hκ hκ hD hD,
    secrecyOutageProb_zero_symm hk hm hβ hκ hθ hτ hρ₀ hρ₁,
    pnzsc_symm hk hm hβ hκ hθ hτ hρ₀ hρ₁,
    fun _ _ hr ↦ secrecyOutageProb_mono_rate hk hk hm hm hθ hθ hτ hτ hρ₀ hρ₁ hr,
    tendsto_secrecyOutageProb_atTop hk hk hm hm hθ hθ hτ hτ hρ₀ hρ₁⟩

end Papers.arxiv_2608_29414
