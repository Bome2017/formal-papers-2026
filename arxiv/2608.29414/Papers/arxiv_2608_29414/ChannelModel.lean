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

public import PaperLib.Analysis.MellinTransform.Convolution
public import Papers.arxiv_2608_29414.FoxH
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF
public import TauCeti.Probability.Distributions.Nakagami.Basic

import TauCeti.Probability.Distributions.GeneralizedGamma.Moments

/-!
# Composite Generalized-Gamma Channel Model and Single-Link Fox-$H$ PDF

This module formalizes Sections 2 and 3 of `arXiv:2608.29414v1`:

1. **System and channel normalizations**: instantaneous received SNR `receivedSNR`
   (`eq:received_signals`, `eq:channel_amplitudes`), small-scale power normalization `tauOfMean`
   (`eq:tautomean`), average SNR `averageSNR` (`eq:average_snr`), shadowing scale selection
   `thetaOfSNR` (`eq:theta_from_snr`), conditional scale `condScale`, and composite scale
   `compositeScale`, together with exact moment verifications and reductions to Nakagami-$m$/GG
   (`\kappa = 1`) and Nakagami-$m$/Gamma (`\kappa = \beta = 1`).
2. **Single-link Mellin transform and Fox-$H$ PDF**: exact complex Mellin transform of
   `generalizedGammaPDFReal` (`eq:mellin_Y_B`, `eq:mellin_V_U`), single-link composite law
   `singleLinkLaw`, its Mellin moment identity (`eq:MZ`), and the $H^{2,0}_{0,2}$ density
   `singleLinkKappa` (`prop:1prime`, `eq:PDFgggg`) proved to be the exact Lebesgue density of
   `singleLinkLaw` via multiplicative Mellin convolution and vertical uniqueness, together with
   nonnegativity, unit normalization, `HasPDF`/`pdf` bridges, vertical contour power decay, and a
   uniform $O(z^{-1})$ shape-independent bound along the contour `\mathrm{Re}\,s = 1`.

## Main declarations

- `Papers.«arxiv-2608.29414».receivedSNR`,
  `Papers.«arxiv-2608.29414».tauOfMean`, `Papers.«arxiv-2608.29414».averageSNR`,
  `Papers.«arxiv-2608.29414».thetaOfSNR`, `Papers.«arxiv-2608.29414».condScale`,
  `Papers.«arxiv-2608.29414».compositeScale`
- `Papers.«arxiv-2608.29414».gamma_rpow_law_eq_generalizedGammaMeasure`,
  `Papers.«arxiv-2608.29414».integral_smallScalePower_eq_mean`,
  `Papers.«arxiv-2608.29414».smallScaleGG_one_eq_gamma`,
  `Papers.«arxiv-2608.29414».smallScaleGG_one_sqrt_eq_nakagami`,
  `Papers.«arxiv-2608.29414».integral_singleLink_eq_averageSNR`,
  `Papers.«arxiv-2608.29414».averageSNR_thetaOfSNR`
- `Papers.«arxiv-2608.29414».mellinConvergent_generalizedGammaPDFReal_iff`,
  `Papers.«arxiv-2608.29414».hasMellin_generalizedGammaPDFReal`
- `Papers.«arxiv-2608.29414».singleLinkLaw`,
  `Papers.«arxiv-2608.29414».isProbabilityMeasure_singleLinkLaw`,
  `Papers.«arxiv-2608.29414».ae_pos_singleLinkLaw`,
  `Papers.«arxiv-2608.29414».singleLinkLaw_mellin_moment`,
  `Papers.«arxiv-2608.29414».singleLinkKappa`,
  `Papers.«arxiv-2608.29414».singleLinkKappa_comm`,
  `Papers.«arxiv-2608.29414».hasMellin_singleLinkKappa`,
  `Papers.«arxiv-2608.29414».singleLinkLaw_eq_withDensity`,
  `Papers.«arxiv-2608.29414».singleLinkKappa_nonneg`,
  `Papers.«arxiv-2608.29414».integrable_singleLinkKappa`,
  `Papers.«arxiv-2608.29414».integral_singleLinkKappa_eq_one`,
  `Papers.«arxiv-2608.29414».hasPDF_of_hasLaw_singleLinkLaw`,
  `Papers.«arxiv-2608.29414».pdf_eq_singleLinkKappa_of_hasLaw_singleLinkLaw`,
  `Papers.«arxiv-2608.29414».exists_rpow_bound_singleLinkKappa`,
  `Papers.«arxiv-2608.29414».exists_uniform_bound_singleLinkKappa`

## Source correspondence

Corresponds to Section 2 (`eq:received_signals`–`eq:gammadef`) and Section 3 (`eq:mellin_Y_B`–
`eq:PDFgggg`, `prop:1prime`) of `SOP_Composite_GG.tex`
(`arXiv:2608.29414v1`).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2608_29414

/-! ### System parameters, mean-power normalizations, and Nakagami/Gamma reductions -/

/-- Instantaneous received SNR `γ = (p / σ²) * B * W²` associated with transmit power `p`,
AWGN variance `sigmaSq`, shadowing power `B`, and small-scale amplitude `W`. -/
def receivedSNR (p sigmaSq B W : ℝ) : ℝ :=
  p / sigmaSq * (B * W ^ 2)

/-- Unfolding formula for `receivedSNR`. -/
theorem receivedSNR_def (p sigmaSq B W : ℝ) :
    receivedSNR p sigmaSq B W = p / sigmaSq * (B * W ^ 2) := rfl

/-- Matching `receivedSNR` with the composite channel amplitude formula `|h| = √B * W`
(`eq:received_signals`, `eq:channel_amplitudes`) for `0 ≤ B`. -/
theorem receivedSNR_eq_mul_abs_channel_sq {p sigmaSq B W : ℝ} (hB : 0 ≤ B) :
    (p / sigmaSq) * (Real.sqrt B * W) ^ 2 = receivedSNR p sigmaSq B W := by
  rw [receivedSNR_def, mul_pow, Real.sq_sqrt hB]

/-- Small-scale Gamma scale parameter `τ(m, κ, Ω) = (Ω * Γ(m) / Γ(m + κ⁻¹))^κ` enforcing
`E[V^{1/κ}] = Ω` (`eq:tautomean`). -/
def tauOfMean (m κ Ω : ℝ) : ℝ :=
  (Ω * (Real.Gamma m / Real.Gamma (m + κ⁻¹))) ^ κ

/-- Unfolding formula for `tauOfMean`. -/
theorem tauOfMean_def (m κ Ω : ℝ) :
    tauOfMean m κ Ω = (Ω * (Real.Gamma m / Real.Gamma (m + κ⁻¹))) ^ κ := rfl

/-- Positivity of `tauOfMean` for positive parameters `m, κ, Ω > 0`. -/
theorem tauOfMean_pos {m κ Ω : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hΩ : 0 < Ω) :
    0 < tauOfMean m κ Ω := by
  rw [tauOfMean_def]
  have hmκ : 0 < m + κ⁻¹ := add_pos hm (inv_pos.mpr hκ)
  exact Real.rpow_pos_of_pos
    (mul_pos hΩ (div_pos (Real.Gamma_pos_of_pos hm) (Real.Gamma_pos_of_pos hmκ))) κ

/-- At `κ = 1`, `tauOfMean m 1 Ω = Ω / m` (`eq:smallscaleGG`, `eq:tautomean`). -/
theorem tauOfMean_one {m : ℝ} (hm : 0 < m) (Ω : ℝ) :
    tauOfMean m 1 Ω = Ω / m := by
  rw [tauOfMean_def, inv_one, Real.rpow_one, Real.Gamma_add_one hm.ne']
  have hGm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  field_simp [hm.ne', hGm]

/-- Average received SNR `γ̄ = c * Ω * θ^{1/β} * Γ(k + 1/β) / Γ(k)` (`eq:average_snr`). -/
def averageSNR (c Ω k β θ : ℝ) : ℝ :=
  c * Ω * θ ^ β⁻¹ * (Real.Gamma (k + β⁻¹) / Real.Gamma k)

/-- Unfolding formula for `averageSNR`. -/
theorem averageSNR_def (c Ω k β θ : ℝ) :
    averageSNR c Ω k β θ = c * Ω * θ ^ β⁻¹ * (Real.Gamma (k + β⁻¹) / Real.Gamma k) := rfl

/-- Positivity of `averageSNR` when all channel parameters are positive. -/
theorem averageSNR_pos {c Ω k β θ : ℝ} (hc : 0 < c) (hΩ : 0 < Ω) (hk : 0 < k) (hβ : 0 < β)
    (hθ : 0 < θ) : 0 < averageSNR c Ω k β θ := by
  rw [averageSNR_def]
  have hkβ : 0 < k + β⁻¹ := add_pos hk (inv_pos.mpr hβ)
  exact mul_pos (mul_pos (mul_pos hc hΩ) (Real.rpow_pos_of_pos hθ _))
    (div_pos (Real.Gamma_pos_of_pos hkβ) (Real.Gamma_pos_of_pos hk))

/-- At `β = 1`, `averageSNR` reduces to `c * Ω * k * θ`. -/
theorem averageSNR_one_beta {k : ℝ} (hk : 0 < k) (c Ω θ : ℝ) :
    averageSNR c Ω k 1 θ = c * Ω * k * θ := by
  rw [averageSNR_def, inv_one, Real.rpow_one, Real.Gamma_add_one hk.ne']
  have hGk : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  field_simp [hGk]

/-- Shadowing Gamma scale parameter `θ(γ̄, c, Ω, k, β)` realizing prescribed average SNR `γ̄`
(`eq:theta_from_snr`). -/
def thetaOfSNR (γBar c Ω k β : ℝ) : ℝ :=
  (γBar * Real.Gamma k / (c * Ω * Real.Gamma (k + β⁻¹))) ^ β

/-- Unfolding formula for `thetaOfSNR`. -/
theorem thetaOfSNR_def (γBar c Ω k β : ℝ) :
    thetaOfSNR γBar c Ω k β = (γBar * Real.Gamma k / (c * Ω * Real.Gamma (k + β⁻¹))) ^ β := rfl

/-- Positivity of `thetaOfSNR` when all channel parameters are positive. -/
theorem thetaOfSNR_pos {γBar c Ω k β : ℝ} (hγ : 0 < γBar) (hc : 0 < c) (hΩ : 0 < Ω)
    (hk : 0 < k) (hβ : 0 < β) : 0 < thetaOfSNR γBar c Ω k β := by
  rw [thetaOfSNR_def]
  have hkβ : 0 < k + β⁻¹ := add_pos hk (inv_pos.mpr hβ)
  exact Real.rpow_pos_of_pos (div_pos (mul_pos hγ (Real.Gamma_pos_of_pos hk))
    (mul_pos (mul_pos hc hΩ) (Real.Gamma_pos_of_pos hkβ))) β

/-- Consistency of `averageSNR` with `thetaOfSNR`:
`averageSNR c Ω k β (thetaOfSNR γBar c Ω k β) = γBar`. -/
theorem averageSNR_thetaOfSNR {γBar c Ω k β : ℝ} (hγ : 0 ≤ γBar) (hc : 0 < c) (hΩ : 0 < Ω)
    (hk : 0 < k) (hβ : 0 < β) :
    averageSNR c Ω k β (thetaOfSNR γBar c Ω k β) = γBar := by
  have hkβ : 0 < k + β⁻¹ := add_pos hk (inv_pos.mpr hβ)
  have hGk : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  have hGkβ : Real.Gamma (k + β⁻¹) ≠ 0 := (Real.Gamma_pos_of_pos hkβ).ne'
  have hbase_nn : 0 ≤ γBar * Real.Gamma k / (c * Ω * Real.Gamma (k + β⁻¹)) :=
    div_nonneg (mul_nonneg hγ (Real.Gamma_pos_of_pos hk).le)
      (mul_pos (mul_pos hc hΩ) (Real.Gamma_pos_of_pos hkβ)).le
  rw [averageSNR_def, thetaOfSNR_def, Real.rpow_rpow_inv hbase_nn hβ.ne']
  field_simp [hc.ne', hΩ.ne', hGk, hGkβ]

/-- Conditional correlated-Gamma scale `Θ = (1 - ρ) * θ` (`sec:jointpdf`). -/
def condScale (ρ θ : ℝ) : ℝ := (1 - ρ) * θ

/-- Unfolding formula for `condScale`. -/
theorem condScale_def (ρ θ : ℝ) : condScale ρ θ = (1 - ρ) * θ := rfl

/-- Positivity of `condScale ρ θ` when `ρ < 1` and `0 < θ`. -/
theorem condScale_pos {ρ θ : ℝ} (hρ₁ : ρ < 1) (hθ : 0 < θ) : 0 < condScale ρ θ :=
  mul_pos (sub_pos.mpr hρ₁) hθ

/-- Composite generalized-Gamma scale `D = θ^{1/β} * τ^{1/κ}` (`sec:slpdf`, `sec:jointpdf`). -/
def compositeScale (θ τ β κ : ℝ) : ℝ := θ ^ β⁻¹ * τ ^ κ⁻¹

/-- Unfolding formula for `compositeScale`. -/
theorem compositeScale_def (θ τ β κ : ℝ) :
    compositeScale θ τ β κ = θ ^ β⁻¹ * τ ^ κ⁻¹ := rfl

/-- Positivity of `compositeScale θ τ β κ` when `0 < θ` and `0 < τ`. -/
theorem compositeScale_pos {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) (β κ : ℝ) :
    0 < compositeScale θ τ β κ :=
  mul_pos (Real.rpow_pos_of_pos hθ _) (Real.rpow_pos_of_pos hτ _)

/-- Raising a `Gamma(a, θ⁻¹)` random variable to the `c⁻¹` power yields
`generalizedGammaMeasure a c (θ ^ c⁻¹)` (`eq:shadowing_model`, `eq:smallscaleGG`). -/
theorem gamma_rpow_law_eq_generalizedGammaMeasure {a c θ : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    (hθ : 0 < θ) :
    (gammaMeasure a θ⁻¹).map (fun y : ℝ ↦ y ^ c⁻¹) = generalizedGammaMeasure a c (θ ^ c⁻¹) := by
  have hθ_map : gammaMeasure a θ⁻¹ = (gammaMeasure a 1).map (θ * ·) := by
    simpa only [one_div] using (gammaMeasure_map_const_mul (a := a) (r := 1) hθ).symm
  rw [hθ_map, Measure.map_map (by fun_prop) (by fun_prop),
    generalizedGammaMeasure_of_valid ha hc (Real.rpow_pos_of_pos hθ _)]
  refine Measure.map_congr ?_
  filter_upwards [ae_pos_gammaMeasure a 1] with x hx
  exact Real.mul_rpow hθ.le hx.le

/-- Verification of `eq:tautomean`: with `τ = tauOfMean m κ Ω`, the generalized-Gamma small-scale
power `W² = V^{1/κ}` has exact expectation `Ω`. -/
theorem integral_smallScalePower_eq_mean {m κ Ω : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hΩ : 0 < Ω) :
    ∫ w : ℝ, w ∂generalizedGammaMeasure m κ ((tauOfMean m κ Ω) ^ κ⁻¹) = Ω := by
  have hτ : 0 < tauOfMean m κ Ω := tauOfMean_pos hm hκ hΩ
  have hmκ : 0 < m + κ⁻¹ := add_pos hm (inv_pos.mpr hκ)
  have hGm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hGmκ : Real.Gamma (m + κ⁻¹) ≠ 0 := (Real.Gamma_pos_of_pos hmκ).ne'
  rw [integral_id_generalizedGammaMeasure hm hκ.ne' (Real.rpow_pos_of_pos hτ _) hmκ,
    tauOfMean_def, Real.rpow_rpow_inv (mul_nonneg hΩ.le
      (div_pos (Real.Gamma_pos_of_pos hm) (Real.Gamma_pos_of_pos hmκ)).le) hκ.ne']
  field_simp [hGm, hGmκ]

/-- Specialization of the small-scale fading power law to `κ = 1` with `τ = tauOfMean m 1 Ω`:
`W² ~ Gamma(m, m / Ω)` (`sec:sysmo`). -/
theorem smallScaleGG_one_eq_gamma {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    generalizedGammaMeasure m 1 ((tauOfMean m 1 Ω) ^ (1 : ℝ)⁻¹) = gammaMeasure m (m / Ω) := by
  rw [tauOfMean_one hm Ω, inv_one, Real.rpow_one,
    generalizedGammaMeasure_one hm (div_pos hΩ hm), inv_div]

/-- Specialization of the small-scale fading amplitude `√(W²)` at `κ = 1` with
`τ = tauOfMean m 1 Ω` to the Nakagami-`m` law `nakagamiMeasure m Ω`. -/
theorem smallScaleGG_one_sqrt_eq_nakagami {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    (generalizedGammaMeasure m 1 ((tauOfMean m 1 Ω) ^ (1 : ℝ)⁻¹)).map Real.sqrt =
      nakagamiMeasure m Ω := by
  rw [smallScaleGG_one_eq_gamma hm hΩ, nakagamiMeasure_of_pos hm hΩ]

/-- Verification of `eq:average_snr`: the mean of `c * B * U` for independent
`B ~ generalizedGammaMeasure k β (θ ^ β⁻¹)` and
`U ~ generalizedGammaMeasure m κ ((tauOfMean m κ Ω) ^ κ⁻¹)` equals `averageSNR c Ω k β θ`. -/
theorem integral_singleLink_eq_averageSNR {c Ω k β θ m κ : ℝ} (hk : 0 < k) (hβ : 0 < β)
    (hθ : 0 < θ) (hm : 0 < m) (hκ : 0 < κ) (hΩ : 0 < Ω) :
    (∫ p : ℝ × ℝ, c * p.1 * p.2 ∂(generalizedGammaMeasure k β (θ ^ β⁻¹)).prod
      (generalizedGammaMeasure m κ ((tauOfMean m κ Ω) ^ κ⁻¹))) = averageSNR c Ω k β θ := by
  let τ : ℝ := tauOfMean m κ Ω
  have hτ : 0 < τ := tauOfMean_pos hm hκ hΩ
  have hkβ : 0 < k + β⁻¹ := add_pos hk (inv_pos.mpr hβ)
  let _ := isProbabilityMeasure_generalizedGammaMeasure hk hβ.ne' (Real.rpow_pos_of_pos hθ β⁻¹)
  let _ := isProbabilityMeasure_generalizedGammaMeasure hm hκ.ne' (Real.rpow_pos_of_pos hτ κ⁻¹)
  rw [show (fun p : ℝ × ℝ ↦ c * p.1 * p.2) = fun p : ℝ × ℝ ↦ (fun x ↦ c * x) p.1 * id p.2 from
      rfl,
    integral_prod_mul, integral_const_mul,
    integral_id_generalizedGammaMeasure hk hβ.ne' (Real.rpow_pos_of_pos hθ _) hkβ]
  simp only [id_eq]
  rw [integral_smallScalePower_eq_mean hm hκ hΩ, averageSNR_def]
  ring

/-! ### Mellin transform of `generalizedGammaPDFReal` (`eq:mellin_Y_B`, `eq:mellin_V_U`) -/

private lemma mellinConvergent_comp_mul_left_iff {f : ℝ → ℂ} {s : ℂ} {a : ℝ} (ha : 0 < a) :
    MellinConvergent (fun t : ℝ ↦ f (a * t)) s ↔ MellinConvergent f s := by
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) • f t
  have ha_pow : (a : ℂ) ^ (s - 1) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, Complex.ofReal_eq_zero]
    exact not_and_or.mpr (Or.inl ha.ne')
  have hscale : EqOn (fun t : ℝ ↦ g (a * t))
      (fun t : ℝ ↦ (a : ℂ) ^ (s - 1) • ((t : ℂ) ^ (s - 1) • f (a * t))) (Ioi (0 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := ht
    dsimp only [g]
    rw [smul_smul, ← Complex.mul_cpow_ofReal_nonneg ha.le ht0.le, Complex.ofReal_mul]
  have h1 : MellinConvergent (fun t : ℝ ↦ f (a * t)) s ↔
      IntegrableOn (fun t : ℝ ↦ g (a * t)) (Ioi (0 : ℝ)) := by
    rw [MellinConvergent, integrableOn_congr_fun hscale measurableSet_Ioi]
    exact (integrable_smul_iff (μ := volume.restrict (Ioi (0 : ℝ))) ha_pow _).symm
  have h2 := integrableOn_Ioi_comp_mul_left_iff g 0 ha
  rw [mul_zero] at h2
  exact h1.trans h2

private lemma cpow_ofReal_inv_neg {s : ℝ} (hs : 0 < s) (ζ : ℂ) :
    ((s⁻¹ : ℝ) : ℂ) ^ (-ζ) = (s : ℂ) ^ ζ := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hmul := Complex.mul_cpow_ofReal_nonneg hs.le (inv_nonneg.mpr hs.le) (-ζ)
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, Complex.one_cpow,
    Complex.cpow_neg] at hmul
  have hsz : (s : ℂ) ^ ζ ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact not_and_or.mpr (Or.inl hs0)
  exact ((inv_mul_eq_one₀ hsz).mp hmul.symm).symm

/-- Exact Mellin-convergence domain of a positive-exponent generalized-Gamma density
`generalizedGammaPDFReal a c s`: `MellinConvergent` holds iff `1 - c * a < ζ.re`. -/
theorem mellinConvergent_generalizedGammaPDFReal_iff {a c s : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hs : 0 < s) (ζ : ℂ) :
    MellinConvergent (fun x : ℝ ↦ (generalizedGammaPDFReal a c s x : ℂ)) ζ ↔
      1 - c * a < ζ.re := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (generalizedGammaPDFReal a c s x : ℂ))
      (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_generalizedGammaPDFReal a c s)).aestronglyMeasurable
  rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hmeas]
  have hcong : IntegrableOn (fun t : ℝ ↦ t ^ (ζ.re - 1) * ‖(generalizedGammaPDFReal a c s t : ℂ)‖)
      (Ioi 0) ↔
      Integrable (fun t : ℝ ↦ generalizedGammaPDFReal a c s t • t ^ (ζ.re - 1)) volume := by
    have hnorm : (fun t : ℝ ↦ t ^ (ζ.re - 1) * ‖(generalizedGammaPDFReal a c s t : ℂ)‖) =
        fun t : ℝ ↦ generalizedGammaPDFReal a c s t • t ^ (ζ.re - 1) := by
      ext t
      rw [Complex.norm_real, Real.norm_of_nonneg (generalizedGammaPDFReal_nonneg a c s t),
        smul_eq_mul, mul_comm]
    rw [hnorm, ← integrable_indicator_iff measurableSet_Ioi]
    refine integrable_congr (.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · simp [ht]
    · simp [ht, generalizedGammaPDFReal_of_nonpos (not_lt.mp ht)]
  have hdens : volume.withDensity (fun x ↦ ENNReal.ofReal (generalizedGammaPDFReal a c s x)) =
      generalizedGammaMeasure a c s := by
    rw [generalizedGammaMeasure_eq_withDensity]
    congr 1 with x
    exact (generalizedGammaPDF_eq_ofReal a c s x).symm
  rw [hcong, ← integrable_withDensity_ofReal_iff
    (measurable_generalizedGammaPDFReal a c s).aemeasurable
    (.of_forall (generalizedGammaPDFReal_nonneg a c s)), hdens]
  rw [integrable_rpow_generalizedGammaMeasure_iff ha hs (ζ.re - 1)]
  constructor <;> intro h
  · have hmul : 0 < c * (a + (ζ.re - 1) / c) := mul_pos hc h
    rw [mul_add, mul_div_cancel₀ _ hc.ne'] at hmul
    linarith
  · have hmul : 0 < c * a + (ζ.re - 1) := by linarith
    calc 0 < (c * a + (ζ.re - 1)) / c := div_pos hmul hc
      _ = a + (ζ.re - 1) / c := by field_simp [hc.ne']

/-- Exact complex Mellin transform of `generalizedGammaPDFReal a c s` (`eq:mellin_Y_B`,
`eq:mellin_V_U`): for `a, c, s > 0` and `1 - c * a < ζ.re`,
`M(generalizedGammaPDFReal a c s)(ζ) = s^(ζ - 1) * Γ(a + (ζ - 1)/c) / Γ(a)`. -/
theorem hasMellin_generalizedGammaPDFReal {a c s : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : 0 < s)
    {ζ : ℂ} (hζ : 1 - c * a < ζ.re) :
    HasMellin (fun x : ℝ ↦ (generalizedGammaPDFReal a c s x : ℂ)) ζ
      ((s : ℂ) ^ (ζ - 1) * Complex.Gamma ((a : ℂ) + (ζ - 1) / (c : ℂ)) /
        (Real.Gamma a : ℂ)) := by
  refine ⟨(mellinConvergent_generalizedGammaPDFReal_iff ha hc hs ζ).mpr hζ, ?_⟩
  let hExp : ℝ → ℂ := fun u ↦ (Real.exp (-u) : ℂ)
  let g : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (((a * c - 1 : ℝ) : ℂ)) * hExp (y ^ c)
  have hpdf_eq : ∀ {x : ℝ}, 0 < x → (generalizedGammaPDFReal a c s x : ℂ) =
      ((c / (s * Real.Gamma a) : ℝ) : ℂ) • g (s⁻¹ * x) := by
    intro x hx0
    rw [generalizedGammaPDFReal_of_pos ha hc.ne' hs hx0, abs_of_pos hc]
    dsimp only [g, hExp]
    rw [smul_eq_mul, inv_mul_eq_div, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow (div_pos hx0 hs).le]
    push_cast
    ring
  have hm_congr : mellin (fun x : ℝ ↦ (generalizedGammaPDFReal a c s x : ℂ)) ζ =
      mellin (fun x : ℝ ↦ ((c / (s * Real.Gamma a) : ℝ) : ℂ) • g (s⁻¹ * x)) ζ :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      dsimp only; rw [hpdf_eq hx]
  have hm_scale : mellin (fun x : ℝ ↦ ((c / (s * Real.Gamma a) : ℝ) : ℂ) • g (s⁻¹ * x)) ζ =
      ((c / (s * Real.Gamma a) : ℝ) : ℂ) * (((s⁻¹ : ℝ) : ℂ) ^ (-ζ) * mellin g ζ) := by
    rw [mellin_const_smul (fun x ↦ g (s⁻¹ * x)) ζ ((c / (s * Real.Gamma a) : ℝ) : ℂ),
      mellin_comp_mul_left g ζ (inv_pos.mpr hs), smul_eq_mul, smul_eq_mul]
  have hm_g : mellin g ζ =
      ((c⁻¹ : ℝ) : ℂ) * Complex.Gamma ((a : ℂ) + (ζ - 1) / (c : ℂ)) := by
    have hg_eq : g = fun y : ℝ ↦ (y : ℂ) ^ (((a * c - 1 : ℝ) : ℂ)) • hExp (y ^ c) := by
      ext y; simp [g, smul_eq_mul]
    rw [hg_eq, mellin_cpow_smul, mellin_comp_rpow hExp _ c, Complex.real_smul, abs_of_pos hc,
      Complex.ofReal_inv]
    have hw_eq : (ζ + (((a * c - 1 : ℝ) : ℂ))) / (c : ℂ) = (a : ℂ) + (ζ - 1) / (c : ℂ) := by
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      push_cast
      field_simp [hc0]
      ring
    have hw_re : 0 < ((a : ℂ) + (ζ - 1) / (c : ℂ)).re := by
      have hdiv_re : ((ζ - 1) / (c : ℂ)).re = (ζ.re - 1) / c := by
        rw [div_ofReal_re, Complex.sub_re, Complex.one_re]
      rw [Complex.add_re, Complex.ofReal_re, hdiv_re]
      have hmul : 0 < c * a + (ζ.re - 1) := by linarith
      calc 0 < (c * a + (ζ.re - 1)) / c := div_pos hmul hc
        _ = a + (ζ.re - 1) / c := by field_simp [hc.ne']
    rw [hw_eq, Complex.Gamma_eq_integral hw_re, Complex.GammaIntegral]
    congr 1
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [hExp]
    rw [smul_eq_mul, mul_comm]
  rw [hm_congr, hm_scale, hm_g, cpow_ofReal_inv_neg hs ζ]
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hGa_ne : (Real.Gamma a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos ha).ne'
  rw [Complex.cpow_sub _ _ hs_ne, Complex.cpow_one]
  push_cast
  field_simp [hs_ne, hc_ne, hGa_ne]

/-! ### Single-link composite GG/GG law, Mellin moments, and `H^{2,0}_{0,2}` PDF (`prop:1prime`) -/

/-- Probability distribution of the single-link composite fading SNR `Z = Y^{1/β} * V^{1/κ_e}`
where `Y ~ Gamma(k, θ)` and `V ~ Gamma(m, τ)` are independent (`sec:slpdf`). -/
def singleLinkLaw (k m β κe θ τ : ℝ) : Measure ℝ :=
  ((gammaMeasure k θ⁻¹).prod (gammaMeasure m τ⁻¹)).map
    (fun p : ℝ × ℝ ↦ p.1 ^ β⁻¹ * p.2 ^ κe⁻¹)

/-- Unfolding formula for `singleLinkLaw`. -/
theorem singleLinkLaw_def (k m β κe θ τ : ℝ) :
    singleLinkLaw k m β κe θ τ =
      ((gammaMeasure k θ⁻¹).prod (gammaMeasure m τ⁻¹)).map
        (fun p : ℝ × ℝ ↦ p.1 ^ β⁻¹ * p.2 ^ κe⁻¹) := rfl

/-- Pushforward characterization `singleLinkLaw` as the product of independent
`generalizedGammaMeasure` laws. -/
theorem singleLinkLaw_eq_prod_mul {k m β κe θ τ : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hβ : β ≠ 0) (hκ : κe ≠ 0) (hθ : 0 < θ) (hτ : 0 < τ) :
    singleLinkLaw k m β κe θ τ =
      ((generalizedGammaMeasure k β (θ ^ β⁻¹)).prod
        (generalizedGammaMeasure m κe (τ ^ κe⁻¹))).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  let _ := isProbabilityMeasure_gammaMeasure hm (inv_pos.mpr hτ)
  let _ := isProbabilityMeasure_generalizedGammaMeasure hm hκ (Real.rpow_pos_of_pos hτ κe⁻¹)
  rw [singleLinkLaw_def, ← gamma_rpow_law_eq_generalizedGammaMeasure hk hβ hθ,
    ← gamma_rpow_law_eq_generalizedGammaMeasure hm hκ hτ,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- `singleLinkLaw` is a probability measure for positive parameters. -/
theorem isProbabilityMeasure_singleLinkLaw {k m β κe θ τ : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hθ : 0 < θ) (hτ : 0 < τ) :
    IsProbabilityMeasure (singleLinkLaw k m β κe θ τ) := by
  rw [singleLinkLaw_def]
  let _ := isProbabilityMeasure_gammaMeasure hk (inv_pos.mpr hθ)
  let _ := isProbabilityMeasure_gammaMeasure hm (inv_pos.mpr hτ)
  infer_instance

/-- Almost every point under `singleLinkLaw` is strictly positive. -/
theorem ae_pos_singleLinkLaw {k m β κe θ τ : ℝ} :
    ∀ᵐ z ∂singleLinkLaw k m β κe θ τ, 0 < z := by
  rw [singleLinkLaw_def]
  refine (ae_map_iff (by fun_prop) measurableSet_Ioi).mpr ?_
  filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := k) (r := θ⁻¹) (b := m) (s := τ⁻¹)]
    with p hp
  exact mul_pos (Real.rpow_pos_of_pos hp.1 _) (Real.rpow_pos_of_pos hp.2 _)

private lemma measurable_ofReal_cpow_pair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {u : α × β → ℝ} (hu : Measurable u) {s : α × β → ℂ} (hs : Measurable s) :
    Measurable fun p : α × β ↦ (u p : ℂ) ^ s p := by
  have heq : (fun p : α × β ↦ (u p : ℂ) ^ s p) = fun p : α × β ↦
      if u p = 0 then (if s p = 0 then (1 : ℂ) else 0)
      else Complex.exp
        (((Real.log |u p| : ℂ) + ((if 0 ≤ u p then (0 : ℝ) else Real.pi : ℝ) : ℂ) * Complex.I) *
          s p) := by
    ext p
    rw [Complex.cpow_def]
    by_cases h0 : u p = 0
    · simp [h0]
    · have hne : (u p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      simp only [h0, ↓reduceIte, hne]
      congr 2
      rw [Complex.log, Complex.norm_real, Real.norm_eq_abs]
      congr 2
      by_cases hle : 0 ≤ u p
      · simp [hle, Complex.arg_ofReal_of_nonneg hle]
      · simp [hle, Complex.arg_ofReal_of_neg (not_le.mp hle)]
  rw [heq]
  have hlog : Measurable fun p : α × β ↦ (Real.log |u p| : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      (Real.measurable_log.comp (continuous_abs.measurable.comp hu))
  have harg : Measurable fun p : α × β ↦ ((if 0 ≤ u p then (0 : ℝ) else Real.pi : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      (Measurable.ite (measurableSet_le measurable_const hu) measurable_const measurable_const)
  have hexp : Measurable fun p : α × β ↦ Complex.exp
      (((Real.log |u p| : ℂ) +
        ((if 0 ≤ u p then (0 : ℝ) else Real.pi : ℝ) : ℂ) * Complex.I) * s p) :=
    Complex.continuous_exp.measurable.comp (((hlog.add (harg.mul measurable_const)).mul hs))
  refine Measurable.ite (hu (MeasurableSet.singleton 0)) ?_ hexp
  exact Measurable.ite (hs (MeasurableSet.singleton 0)) measurable_const measurable_const

private lemma measurable_ofReal_cpow_const (c : ℂ) :
    Measurable fun x : ℝ ↦ (x : ℂ) ^ c :=
  (measurable_ofReal_cpow_pair (u := fun p : ℝ × ℝ ↦ p.1) (s := fun _ ↦ c)
    measurable_fst measurable_const).comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))

/-- Complex Mellin moment `E[Z^{ζ - 1}]` under `singleLinkLaw` (`eq:MZ`). -/
theorem singleLinkLaw_mellin_moment {k m β κe θ τ : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hβ : 0 < β) (hκ : 0 < κe) (hθ : 0 < θ) (hτ : 0 < τ)
    {ζ : ℂ} (hζ : 1 - min (β * k) (κe * m) < ζ.re) :
    (∫ z : ℝ, (z : ℂ) ^ (ζ - 1) ∂singleLinkLaw k m β κe θ τ) =
      ((compositeScale θ τ β κe : ℝ) : ℂ) ^ (ζ - 1) *
        (Complex.Gamma ((k : ℂ) + (ζ - 1) / (β : ℂ)) *
          Complex.Gamma ((m : ℂ) + (ζ - 1) / (κe : ℂ))) /
        ((Real.Gamma k : ℂ) * (Real.Gamma m : ℂ)) := by
  let sB := θ ^ β⁻¹
  let sU := τ ^ κe⁻¹
  have hsB : 0 < sB := Real.rpow_pos_of_pos hθ _
  have hsU : 0 < sU := Real.rpow_pos_of_pos hτ _
  let μB := generalizedGammaMeasure k β sB
  let μU := generalizedGammaMeasure m κe sU
  let _ := isProbabilityMeasure_generalizedGammaMeasure hk hβ.ne' hsB
  let _ := isProbabilityMeasure_generalizedGammaMeasure hm hκ.ne' hsU
  have hζB : 1 - β * k < ζ.re := by linarith [min_le_left (β * k) (κe * m)]
  have hζU : 1 - κe * m < ζ.re := by linarith [min_le_right (β * k) (κe * m)]
  have haesmB : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ (ζ - 1)) μB :=
    (measurable_ofReal_cpow_const _).aestronglyMeasurable
  have haesmU : AEStronglyMeasurable (fun y : ℝ ↦ (y : ℂ) ^ (ζ - 1)) μU :=
    (measurable_ofReal_cpow_const _).aestronglyMeasurable
  have hintB : Integrable (fun x : ℝ ↦ (x : ℂ) ^ (ζ - 1)) μB := by
    rw [← integrable_norm_iff haesmB]
    have hnorm : (fun x : ℝ ↦ ‖(x : ℂ) ^ (ζ - 1)‖) =ᵐ[μB] fun x : ℝ ↦ x ^ (ζ.re - 1) := by
      filter_upwards [ae_pos_generalizedGammaMeasure k β sB] with x hx
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
    rw [integrable_congr hnorm, integrable_rpow_generalizedGammaMeasure_iff hk hsB (ζ.re - 1)]
    have : 0 < β * k + (ζ.re - 1) := by linarith
    calc 0 < (β * k + (ζ.re - 1)) / β := div_pos this hβ
      _ = k + (ζ.re - 1) / β := by field_simp [hβ.ne']
  have hintU : Integrable (fun y : ℝ ↦ (y : ℂ) ^ (ζ - 1)) μU := by
    rw [← integrable_norm_iff haesmU]
    have hnorm : (fun y : ℝ ↦ ‖(y : ℂ) ^ (ζ - 1)‖) =ᵐ[μU] fun y : ℝ ↦ y ^ (ζ.re - 1) := by
      filter_upwards [ae_pos_generalizedGammaMeasure m κe sU] with y hy
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.sub_re, Complex.one_re]
    rw [integrable_congr hnorm, integrable_rpow_generalizedGammaMeasure_iff hm hsU (ζ.re - 1)]
    have : 0 < κe * m + (ζ.re - 1) := by linarith
    calc 0 < (κe * m + (ζ.re - 1)) / κe := div_pos this hκ
      _ = m + (ζ.re - 1) / κe := by field_simp [hκ.ne']
  have hB_val : (∫ x : ℝ, (x : ℂ) ^ (ζ - 1) ∂μB) =
      (sB : ℂ) ^ (ζ - 1) * Complex.Gamma ((k : ℂ) + (ζ - 1) / (β : ℂ)) / (Real.Gamma k : ℂ) := by
    have hmB := (hasMellin_generalizedGammaPDFReal hk hβ hsB hζB).2
    rw [mellin] at hmB
    have hdens : μB =
        volume.withDensity (fun x ↦ ENNReal.ofReal (generalizedGammaPDFReal k β sB x)) := by
      rw [show μB = generalizedGammaMeasure k β sB from rfl, generalizedGammaMeasure_eq_withDensity]
      congr 1 with x
      exact generalizedGammaPDF_eq_ofReal k β sB x
    rw [hdens, integral_withDensity_ofReal (measurable_generalizedGammaPDFReal k β sB).aemeasurable
      (.of_forall (generalizedGammaPDFReal_nonneg k β sB))]
    have hset : (∫ x : ℝ, generalizedGammaPDFReal k β sB x • (x : ℂ) ^ (ζ - 1)) =
        ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (ζ - 1) • (generalizedGammaPDFReal k β sB x : ℂ) := by
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi]
      · have hz :
            (∫ x : ℝ in Iic 0, generalizedGammaPDFReal k β sB x • (x : ℂ) ^ (ζ - 1)) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
          simp [generalizedGammaPDFReal_of_nonpos hx]
        rw [hz, zero_add]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        rw [Complex.real_smul, smul_eq_mul, mul_comm]
      · exact (integrable_withDensity_ofReal_iff
          (measurable_generalizedGammaPDFReal k β sB).aemeasurable
          (.of_forall (generalizedGammaPDFReal_nonneg k β sB))).mp (hdens ▸ hintB) |>.integrableOn
      · exact (integrable_withDensity_ofReal_iff
          (measurable_generalizedGammaPDFReal k β sB).aemeasurable
          (.of_forall (generalizedGammaPDFReal_nonneg k β sB))).mp (hdens ▸ hintB) |>.integrableOn
    rw [hset, hmB]
  have hU_val : (∫ y : ℝ, (y : ℂ) ^ (ζ - 1) ∂μU) =
      (sU : ℂ) ^ (ζ - 1) * Complex.Gamma ((m : ℂ) + (ζ - 1) / (κe : ℂ)) / (Real.Gamma m : ℂ) := by
    have hmU := (hasMellin_generalizedGammaPDFReal hm hκ hsU hζU).2
    rw [mellin] at hmU
    have hdens : μU =
        volume.withDensity (fun y ↦ ENNReal.ofReal (generalizedGammaPDFReal m κe sU y)) := by
      rw [show μU = generalizedGammaMeasure m κe sU from rfl,
        generalizedGammaMeasure_eq_withDensity]
      congr 1 with y
      exact generalizedGammaPDF_eq_ofReal m κe sU y
    rw [hdens, integral_withDensity_ofReal (measurable_generalizedGammaPDFReal m κe sU).aemeasurable
      (.of_forall (generalizedGammaPDFReal_nonneg m κe sU))]
    have hset : (∫ y : ℝ, generalizedGammaPDFReal m κe sU y • (y : ℂ) ^ (ζ - 1)) =
        ∫ y : ℝ in Ioi 0, (y : ℂ) ^ (ζ - 1) • (generalizedGammaPDFReal m κe sU y : ℂ) := by
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi]
      · have hz :
            (∫ y : ℝ in Iic 0, generalizedGammaPDFReal m κe sU y • (y : ℂ) ^ (ζ - 1)) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
          simp [generalizedGammaPDFReal_of_nonpos hy]
        rw [hz, zero_add]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        rw [Complex.real_smul, smul_eq_mul, mul_comm]
      · exact (integrable_withDensity_ofReal_iff
          (measurable_generalizedGammaPDFReal m κe sU).aemeasurable
          (.of_forall (generalizedGammaPDFReal_nonneg m κe sU))).mp (hdens ▸ hintU) |>.integrableOn
      · exact (integrable_withDensity_ofReal_iff
          (measurable_generalizedGammaPDFReal m κe sU).aemeasurable
          (.of_forall (generalizedGammaPDFReal_nonneg m κe sU))).mp (hdens ▸ hintU) |>.integrableOn
    rw [hset, hmU]
  have haesm_prod : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ (ζ - 1))
      ((μB.prod μU).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) :=
    (measurable_ofReal_cpow_const _).aestronglyMeasurable
  rw [singleLinkLaw_eq_prod_mul hk hm hβ.ne' hκ.ne' hθ hτ,
    integral_map (by fun_prop) haesm_prod]
  have hprod_eq : (fun p : ℝ × ℝ ↦ ((p.1 * p.2 : ℝ) : ℂ) ^ (ζ - 1)) =ᵐ[μB.prod μU]
      fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (ζ - 1) * (p.2 : ℂ) ^ (ζ - 1) := by
    have hpos1 : ∀ᵐ p ∂(μB.prod μU), 0 < p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_pos_generalizedGammaMeasure k β sB)
    have hpos2 : ∀ᵐ p ∂(μB.prod μU), 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_pos_generalizedGammaMeasure m κe sU)
    filter_upwards [hpos1, hpos2] with p hp1 hp2
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hp1.le hp2.le]
  rw [integral_congr_ae hprod_eq,
    integral_prod_mul (f := fun x : ℝ ↦ (x : ℂ) ^ (ζ - 1))
      (g := fun y : ℝ ↦ (y : ℂ) ^ (ζ - 1)),
    hB_val, hU_val, compositeScale_def]
  have hD : ((sB * sU : ℝ) : ℂ) ^ (ζ - 1) = (sB : ℂ) ^ (ζ - 1) * (sU : ℂ) ^ (ζ - 1) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hsB.le hsU.le]
  change ((sB : ℂ) ^ (ζ - 1) * Complex.Gamma ((k : ℂ) + (ζ - 1) / (β : ℂ)) / (Real.Gamma k : ℂ)) *
      ((sU : ℂ) ^ (ζ - 1) * Complex.Gamma ((m : ℂ) + (ζ - 1) / (κe : ℂ)) /
        (Real.Gamma m : ℂ)) = _
  rw [hD]
  ring

/-- Single-link composite GG/GG probability density function (`prop:1prime`, `eq:PDFgggg`):
`κ(z; k, m, β, κ_e, D) = (D * Γ(k) * Γ(m))⁻¹ *
  H^{2,0}_{0,2}[z/D | -; (k - 1/β, 1/β), (m - 1/κ_e, 1/κ_e)]`
for `z > 0`, and `0` for `z ≤ 0`. Evaluated along the canonical vertical contour `Re s = 1`. -/
def singleLinkKappa (z k m β κe D : ℝ) : ℝ :=
  if 0 < z then
    (D * Real.Gamma k * Real.Gamma m)⁻¹ *
      foxHReal 1 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] (z / D)
  else 0

/-- Unfolding formula for `singleLinkKappa`. -/
theorem singleLinkKappa_def (z k m β κe D : ℝ) :
    singleLinkKappa z k m β κe D =
      if 0 < z then
        (D * Real.Gamma k * Real.Gamma m)⁻¹ *
          foxHReal 1 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] (z / D)
      else 0 := rfl

/-- Evaluation of `singleLinkKappa` at `z > 0`. -/
@[simp]
theorem singleLinkKappa_of_pos {z : ℝ} (hz : 0 < z) (k m β κe D : ℝ) :
    singleLinkKappa z k m β κe D =
      (D * Real.Gamma k * Real.Gamma m)⁻¹ *
        foxHReal 1 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] (z / D) := by
  simp [singleLinkKappa_def, hz]

/-- Vanishing of `singleLinkKappa` on `z ≤ 0`. -/
@[simp]
theorem singleLinkKappa_of_nonpos {z : ℝ} (hz : z ≤ 0) (k m β κe D : ℝ) :
    singleLinkKappa z k m β κe D = 0 := by
  simp [singleLinkKappa_def, not_lt.mpr hz]

private lemma measurable_complex_Gamma : Measurable Complex.Gamma := by
  intro t ht
  let T : Set ℂ := Set.range (fun n : ℕ ↦ -(n : ℂ))
  let S : Set ℂ := Tᶜ
  have hSc_count : (Sᶜ).Countable := by
    simpa only [S, T, compl_compl] using Set.countable_range (fun n : ℕ ↦ -(n : ℂ))
  have hS_meas : MeasurableSet S :=
    (Set.countable_range (fun n : ℕ ↦ -(n : ℂ))).measurableSet.compl
  have hcont : ContinuousOn Complex.Gamma S := fun s hs ↦
    (Complex.continuousAt_Gamma s fun m hm ↦ hs ⟨m, hm.symm⟩).continuousWithinAt
  have h1 : MeasurableSet (Complex.Gamma ⁻¹' t ∩ S) := by
    have himg : Complex.Gamma ⁻¹' t ∩ S =
        Subtype.val '' ((S.domRestrict Complex.Gamma) ⁻¹' t) := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_image, Set.domRestrict_apply, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
    rw [himg]
    exact (MeasurableEmbedding.subtype_coe hS_meas).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hcont).measurable ht)
  have h2 : MeasurableSet (Complex.Gamma ⁻¹' t ∩ Sᶜ) :=
    (hSc_count.mono inter_subset_right).measurableSet
  simpa only [inter_union_compl] using h1.union h2

/-- Measurability of `singleLinkKappa · k m β κe D`. -/
@[fun_prop]
theorem measurable_singleLinkKappa (k m β κe D : ℝ) :
    Measurable (fun z : ℝ ↦ singleLinkKappa z k m β κe D) := by
  simp only [singleLinkKappa_def, foxHReal_def, foxH_def]
  unfold _root_.mellinInv
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  refine measurable_const.mul ?_
  have hgam : Measurable Complex.Gamma := measurable_complex_Gamma
  have hker : Measurable (fun y : ℝ ↦
      foxHKernel 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
    simp_rw [foxHKernel_two_zero]
    have hline : Measurable (fun y : ℝ ↦ (1 : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
    exact (hgam.comp (measurable_const.add (measurable_const.mul hline))).mul
      (hgam.comp (measurable_const.add (measurable_const.mul hline)))
  have hpow : Measurable (fun p : ℝ × ℝ ↦
      ((p.1 / D : ℝ) : ℂ) ^ (-((1 : ℂ) + (p.2 : ℂ) * Complex.I))) :=
    measurable_ofReal_cpow_pair (measurable_fst.div_const D)
      ((measurable_const.add
        ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul measurable_const)).neg)
  have hpair : StronglyMeasurable (fun p : ℝ × ℝ ↦
      ((p.1 / D : ℝ) : ℂ) ^ (-((1 : ℂ) + (p.2 : ℂ) * Complex.I)) •
        foxHKernel 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)]
          ((1 : ℂ) + (p.2 : ℂ) * Complex.I)) :=
    (hpow.smul (hker.comp measurable_snd)).stronglyMeasurable
  exact Complex.continuous_re.measurable.comp
    (measurable_const.smul hpair.integral_prod_right'.measurable)

/-- Parameter symmetry of `singleLinkKappa`: interchanging shadowing `(k, β)` and small-scale
`(m, κ_e)` leaves the composite density unchanged (`sec:slpdf`). -/
theorem singleLinkKappa_comm (z k m β κe D : ℝ) :
    singleLinkKappa z k m β κe D = singleLinkKappa z m k κe β D := by
  by_cases hz : 0 < z
  · rw [singleLinkKappa_of_pos hz, singleLinkKappa_of_pos hz]
    have hcoeff : (D * Real.Gamma k * Real.Gamma m)⁻¹ = (D * Real.Gamma m * Real.Gamma k)⁻¹ := by
      ring_nf
    have hker : foxHKernel 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] =
        foxHKernel 2 0 ![] ![(m - κe⁻¹, κe⁻¹), (k - β⁻¹, β⁻¹)] := by
      ext s
      rw [foxHKernel_two_zero, foxHKernel_two_zero, mul_comm]
    rw [hcoeff, foxHReal_def, foxHReal_def, foxH_def, foxH_def, hker]
  · have hz' : z ≤ 0 := not_lt.mp hz
    rw [singleLinkKappa_of_nonpos hz', singleLinkKappa_of_nonpos hz']

private lemma isFoxHStrip_singleLink {k m β κe cLo cHi : ℝ}
    (hβ : 0 < β) (hκ : 0 < κe) (hcLo : 1 - min (β * k) (κe * m) < cLo) (hc : cLo < cHi) :
    IsFoxHStrip 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] cLo cHi := by
  have hc₁ : 0 < (k - β⁻¹) + β⁻¹ * cLo := by
    have h1 : 1 - β * k < cLo := (sub_le_sub_left (min_le_left _ _) 1).trans_lt hcLo
    have : 0 < β⁻¹ * (cLo - (1 - β * k)) := mul_pos (inv_pos.mpr hβ) (sub_pos.mpr h1)
    rwa [show (k - β⁻¹) + β⁻¹ * cLo = β⁻¹ * (cLo - (1 - β * k)) by field_simp [hβ.ne']; ring]
  have hc₂ : 0 < (m - κe⁻¹) + κe⁻¹ * cLo := by
    have h1 : 1 - κe * m < cLo := (sub_le_sub_left (min_le_right _ _) 1).trans_lt hcLo
    have : 0 < κe⁻¹ * (cLo - (1 - κe * m)) := mul_pos (inv_pos.mpr hκ) (sub_pos.mpr h1)
    rwa [show (m - κe⁻¹) + κe⁻¹ * cLo = κe⁻¹ * (cLo - (1 - κe * m)) by field_simp [hκ.ne']; ring]
  exact isFoxHStrip_two_zero (inv_pos.mpr hβ) (inv_pos.mpr hκ) hc₁ hc₂ hc

/-- Contour invariance of `singleLinkKappa` for any vertical abscissa
`c > 1 - min (β * k) (κ_e * m)`. -/
theorem singleLinkKappa_eq_foxHReal_contour {z k m β κe D c : ℝ} (hz : 0 < z) (hk : 0 < k)
    (hm : 0 < m) (hβ : 0 < β) (hκ : 0 < κe) (hD : 0 < D)
    (hc : 1 - min (β * k) (κe * m) < c) :
    singleLinkKappa z k m β κe D =
      (D * Real.Gamma k * Real.Gamma m)⁻¹ *
        foxHReal c 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] (z / D) := by
  rw [singleLinkKappa_of_pos hz]
  congr 1
  let cLo : ℝ := (1 - min (β * k) (κe * m) + min 1 c) / 2
  let cHi : ℝ := max 1 c + 1
  have hmin_lt : 1 - min (β * k) (κe * m) < min 1 c := by
    refine lt_min ?_ hc
    have hpos : 0 < min (β * k) (κe * m) := lt_min (mul_pos hβ hk) (mul_pos hκ hm)
    linarith
  have hcLo_gt : 1 - min (β * k) (κe * m) < cLo := by dsimp [cLo]; linarith
  have hcLo_lt_min : cLo < min 1 c := by dsimp [cLo]; linarith
  have hc_strip : cLo < cHi := by
    dsimp [cLo, cHi]
    linarith [min_le_left (1 : ℝ) c, le_max_left (1 : ℝ) c]
  have hadm := isFoxHStrip_singleLink hβ hκ hcLo_gt hc_strip
  refine foxHReal_eq_of_isFoxHStrip hadm
    ⟨hcLo_lt_min.trans_le (min_le_left _ _), by dsimp [cHi]; linarith [le_max_left (1 : ℝ) c]⟩
    ⟨hcLo_lt_min.trans_le (min_le_right _ _), by dsimp [cHi]; linarith [le_max_right (1 : ℝ) c]⟩
    (div_pos hz hD)

/-- Continuity of `singleLinkKappa · k m β κe D` on `(0, ∞)`. -/
theorem continuousOn_singleLinkKappa {k m β κe D : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hβ : 0 < β) (hκ : 0 < κe) (hD : 0 < D) :
    ContinuousOn (fun z : ℝ ↦ singleLinkKappa z k m β κe D) (Ioi 0) := by
  have hpos : 0 < min (β * k) (κe * m) := lt_min (mul_pos hβ hk) (mul_pos hκ hm)
  let cLo : ℝ := 1 - min (β * k) (κe * m) / 2
  have hcLo : 1 - min (β * k) (κe * m) < cLo := by dsimp [cLo]; linarith
  have hc_lt_one : cLo < 1 := by dsimp [cLo]; linarith
  have hadm := isFoxHStrip_singleLink hβ hκ hcLo (by linarith : cLo < 2)
  have hfox := (continuousOn_foxHReal hadm ⟨hc_lt_one, by norm_num⟩).comp
    (continuous_id.div_const D).continuousOn fun z hz ↦ div_pos (mem_Ioi.mp hz) hD
  refine (hfox.const_smul (D * Real.Gamma k * Real.Gamma m)⁻¹).congr fun z hz ↦ ?_
  simp only [Pi.smul_apply, Function.comp_apply, id_eq, smul_eq_mul, singleLinkKappa_of_pos hz]

/-- Exact complex Mellin transform of `singleLinkKappa` (`eq:MZ`, `eq:Mkappa2prime`):
for `k, m, β, κe, D > 0` and `1 - min (β * k) (κe * m) < ζ.re`,
`HasMellin (singleLinkKappa · k m β κe D) ζ` equals
`D^(ζ - 1) * Γ(k + (ζ-1)/β) * Γ(m + (ζ-1)/κe) / (Γ k * Γ m)`. -/
theorem hasMellin_singleLinkKappa {k m β κe D : ℝ} (hk : 0 < k) (hm : 0 < m) (hβ : 0 < β)
    (hκ : 0 < κe) (hD : 0 < D) {ζ : ℂ} (hζ : 1 - min (β * k) (κe * m) < ζ.re) :
    HasMellin (fun z : ℝ ↦ (singleLinkKappa z k m β κe D : ℂ)) ζ
      ((D : ℂ) ^ (ζ - 1) *
        (Complex.Gamma ((k : ℂ) + (ζ - 1) / (β : ℂ)) *
          Complex.Gamma ((m : ℂ) + (ζ - 1) / (κe : ℂ))) /
        ((Real.Gamma k : ℂ) * (Real.Gamma m : ℂ))) := by
  let cLo : ℝ := (1 - min (β * k) (κe * m) + min 1 ζ.re) / 2
  let cHi : ℝ := max 1 ζ.re + 1
  have hmin_lt : 1 - min (β * k) (κe * m) < min 1 ζ.re := by
    refine lt_min ?_ hζ
    have hpos : 0 < min (β * k) (κe * m) := lt_min (mul_pos hβ hk) (mul_pos hκ hm)
    linarith
  have hcLo_gt : 1 - min (β * k) (κe * m) < cLo := by dsimp [cLo]; linarith
  have hcLo_lt_min : cLo < min 1 ζ.re := by dsimp [cLo]; linarith
  have hc_strip : cLo < cHi := by
    dsimp [cLo, cHi]
    linarith [min_le_left (1 : ℝ) ζ.re, le_max_left (1 : ℝ) ζ.re]
  have hadm := isFoxHStrip_singleLink hβ hκ hcLo_gt hc_strip
  have hfox := hasMellin_foxHReal_of_isFoxHStrip hadm
    ⟨hcLo_lt_min.trans_le (min_le_left _ _), by dsimp [cHi]; linarith [le_max_left (1 : ℝ) ζ.re]⟩
    (hcLo_lt_min.trans_le (min_le_right _ _))
    (by dsimp [cHi]; linarith [le_max_right (1 : ℝ) ζ.re])
  have hcomp : MellinConvergent (fun z : ℝ ↦
      (foxHReal 1 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] (D⁻¹ * z) : ℂ)) ζ :=
    (mellinConvergent_comp_mul_left_iff (inv_pos.mpr hD)).mpr hfox.1
  let cst : ℂ := ((D * Real.Gamma k * Real.Gamma m : ℝ)⁻¹ : ℂ)
  have hsmul := hasMellin_const_smul hcomp cst
  have hcongr_eq : ∀ {z : ℝ}, 0 < z → (singleLinkKappa z k m β κe D : ℂ) =
      cst •
        (foxHReal 1 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] (D⁻¹ * z) : ℂ) := by
    intro z hz
    dsimp only [cst]
    rw [singleLinkKappa_of_pos hz, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_inv_mul,
      smul_eq_mul]
  refine ⟨hsmul.1.congr_fun (fun z hz ↦ ?_) measurableSet_Ioi, ?_⟩
  · dsimp only; rw [hcongr_eq hz]
  · have hm_eq : mellin (fun z : ℝ ↦ (singleLinkKappa z k m β κe D : ℂ)) ζ =
        mellin (fun z : ℝ ↦ cst •
          (foxHReal 1 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] (D⁻¹ * z) : ℂ)) ζ :=
      setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
        dsimp only; rw [hcongr_eq hz]
    rw [hm_eq, hsmul.2, mellin_comp_mul_left
        (fun z : ℝ ↦ (foxHReal 1 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] z : ℂ))
        ζ (inv_pos.mpr hD),
      smul_eq_mul, smul_eq_mul, hfox.2, foxHKernel_two_zero, cpow_ofReal_inv_neg hD ζ]
    have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
    have hGk_ne : (Real.Gamma k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hk).ne'
    have hGm_ne : (Real.Gamma m : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hm).ne'
    have hg1 : ((k - β⁻¹ : ℝ) : ℂ) + ((β⁻¹ : ℝ) : ℂ) * ζ = (k : ℂ) + (ζ - 1) / (β : ℂ) := by
      have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      push_cast; field_simp [hβ_ne]; ring
    have hg2 : ((m - κe⁻¹ : ℝ) : ℂ) + ((κe⁻¹ : ℝ) : ℂ) * ζ =
        (m : ℂ) + (ζ - 1) / (κe : ℂ) := by
      have hκ_ne : (κe : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
      push_cast; field_simp [hκ_ne]; ring
    rw [hg1, hg2, Complex.cpow_sub _ _ hD_ne, Complex.cpow_one]
    dsimp only [cst]
    push_cast
    field_simp [hD_ne, hGk_ne, hGm_ne]

private lemma singleLinkLaw_eq_withDensity_conv {k m β κe θ τ : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hβ : 0 < β) (hκ : 0 < κe) (hθ : 0 < θ) (hτ : 0 < τ) :
    let fB := generalizedGammaPDFReal k β (θ ^ β⁻¹)
    let fU := generalizedGammaPDFReal m κe (τ ^ κe⁻¹)
    singleLinkLaw k m β κe θ τ =
      volume.withDensity
        (fun z : ℝ ↦
          ENNReal.ofReal
            (if 0 < z then mellinConv (ContinuousLinearMap.mul ℝ ℝ) fB fU z else 0)) := by
  intro fB fU
  let sB := θ ^ β⁻¹
  let sU := τ ^ κe⁻¹
  have hsB : 0 < sB := Real.rpow_pos_of_pos hθ _
  have hsU : 0 < sU := Real.rpow_pos_of_pos hτ _
  let FB : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (fB x)
  let FU : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (fU y)
  have hFB_meas : Measurable FB := (measurable_generalizedGammaPDFReal k β sB).ennreal_ofReal
  have hFU_meas : Measurable FU := (measurable_generalizedGammaPDFReal m κe sU).ennreal_ofReal
  let ρ : ℝ → ℝ≥0∞ := fun z ↦
    if 0 < z then ∫⁻ y : ℝ, ENNReal.ofReal y⁻¹ * FB (z / y) * FU y ∂volume else 0
  have hρ_meas : Measurable ρ := by
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2⁻¹) :=
      (measurable_snd.inv).ennreal_ofReal
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ FB (p.1 / p.2)) :=
      hFB_meas.comp (measurable_fst.div measurable_snd)
    have hm3 : Measurable (fun p : ℝ × ℝ ↦ FU p.2) := hFU_meas.comp measurable_snd
    exact ((hm1.mul hm2).mul hm3).lintegral_prod_right'
  have hlaw_ρ : singleLinkLaw k m β κe θ τ = volume.withDensity ρ := by
    ext A hA
    have hdensB : generalizedGammaMeasure k β sB = volume.withDensity FB := by
      rw [generalizedGammaMeasure_eq_withDensity]
      congr 1 with x
      exact generalizedGammaPDF_eq_ofReal k β sB x
    have hdensU : generalizedGammaMeasure m κe sU = volume.withDensity FU := by
      rw [generalizedGammaMeasure_eq_withDensity]
      congr 1 with y
      exact generalizedGammaPDF_eq_ofReal m κe sU y
    rw [singleLinkLaw_eq_prod_mul hk hm hβ.ne' hκ.ne' hθ hτ, hdensB, hdensU,
      prod_withDensity hFB_meas hFU_meas,
      Measure.map_apply (by fun_prop) hA,
      withDensity_apply _ ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 * p.2) hA),
      withDensity_apply _ hA]
    have hlhs : (∫⁻ p : ℝ × ℝ in (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' A, FB p.1 * FU p.2
          ∂(volume.prod volume)) =
        ∫⁻ p : ℝ × ℝ, A.indicator 1 (p.1 * p.2) * (FB p.1 * FU p.2) ∂(volume.prod volume) := by
      rw [← lintegral_indicator ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 * p.2) hA)]
      refine lintegral_congr fun p ↦ ?_
      by_cases hp : p.1 * p.2 ∈ A <;> simp [hp]
    have hrhs : (∫⁻ z : ℝ in A, ρ z ∂volume) =
        ∫⁻ z : ℝ, A.indicator 1 z * ρ z ∂volume := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ A <;> simp [hz]
    rw [hlhs, hrhs, lintegral_prod_symm _ (by fun_prop)]
    dsimp only
    have hswap : (∫⁻ y : ℝ, ∫⁻ x : ℝ, A.indicator 1 (x * y) * (FB x * FU y) ∂volume ∂volume) =
        ∫⁻ y : ℝ, ∫⁻ z : ℝ,
          A.indicator 1 z * (ENNReal.ofReal y⁻¹ * FB (z / y) * FU y) ∂volume ∂volume := by
      refine lintegral_congr fun y ↦ ?_
      rcases le_or_gt y 0 with hy | hy
      · have hFU0 : FU y = 0 := by
          simp [FU, fU, generalizedGammaPDFReal_of_nonpos hy]
        simp [hFU0]
      · have hmap := Real.map_volume_mul_right hy.ne'
        have hlint := lintegral_map (μ := volume)
          (f := fun z : ℝ ↦ A.indicator 1 z * (FB (z / y) * FU y)) (g := (· * y))
          ((Measurable.indicator measurable_const hA).mul
            ((hFB_meas.comp (measurable_id.div_const y)).mul measurable_const))
          (measurable_id.mul_const y)
        rw [hmap, lintegral_smul_measure, abs_of_pos (inv_pos.mpr hy), smul_eq_mul,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hlint
        have heq1 : (fun x : ℝ ↦ A.indicator 1 (x * y) * (FB (x * y / y) * FU y)) =
            fun x : ℝ ↦ A.indicator 1 (x * y) * (FB x * FU y) := by
          ext x; rw [mul_div_cancel_right₀ x hy.ne']
        rw [heq1] at hlint
        rw [← hlint]
        refine lintegral_congr fun z ↦ ?_
        ring
    rw [hswap]
    have hprod_meas : Measurable (fun q : ℝ × ℝ ↦
        A.indicator 1 q.2 * (ENNReal.ofReal q.1⁻¹ * FB (q.2 / q.1) * FU q.1)) := by
      have hmA : Measurable (fun q : ℝ × ℝ ↦ A.indicator (1 : ℝ → ℝ≥0∞) q.2) :=
        (Measurable.indicator measurable_const hA).comp measurable_snd
      have hm1 : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1⁻¹) :=
        measurable_fst.inv.ennreal_ofReal
      have hm2 : Measurable (fun q : ℝ × ℝ ↦ FB (q.2 / q.1)) :=
        hFB_meas.comp (measurable_snd.div measurable_fst)
      have hm3 : Measurable (fun q : ℝ × ℝ ↦ FU q.1) := hFU_meas.comp measurable_fst
      exact hmA.mul ((hm1.mul hm2).mul hm3)
    rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    by_cases hz : 0 < z
    · simp only [ρ, hz, ↓reduceIte]
    · have hzero : (∫⁻ y : ℝ, ENNReal.ofReal y⁻¹ * FB (z / y) * FU y ∂volume) = 0 := by
        refine lintegral_eq_zero_iff (by fun_prop) |>.mpr (.of_forall fun y ↦ ?_)
        rcases le_or_gt y 0 with hy | hy
        · simp [FU, fU, generalizedGammaPDFReal_of_nonpos hy]
        · have hzy : z / y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hz) hy.le
          simp [FB, fB, generalizedGammaPDFReal_of_nonpos hzy]
      simp [ρ, hz, hzero]
  have hprob : IsProbabilityMeasure (volume.withDensity ρ) :=
    hlaw_ρ ▸ isProbabilityMeasure_singleLinkLaw hk hm hθ hτ
  have hfin : (∫⁻ z : ℝ, ρ z ∂volume) ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply ρ MeasurableSet.univ]
    exact measure_ne_top _ _
  have hae_lt : ∀ᵐ z ∂volume, ρ z < ⊤ := ae_lt_top hρ_meas hfin
  have hae_eq : ρ =ᵐ[volume] fun z : ℝ ↦
      ENNReal.ofReal (if 0 < z then mellinConv (ContinuousLinearMap.mul ℝ ℝ) fB fU z else 0) := by
    filter_upwards [hae_lt] with z hz_top
    by_cases hz : 0 < z
    · simp only [ρ, hz, ↓reduceIte]
      have hnonneg : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ y⁻¹ * (fB (z / y) * fU y) := fun y hy ↦
        mul_nonneg (inv_pos.mpr hy).le
          (mul_nonneg (generalizedGammaPDFReal_nonneg _ _ _ _)
            (generalizedGammaPDFReal_nonneg _ _ _ _))
      have hIoi_eq : (∫⁻ y : ℝ, ENNReal.ofReal y⁻¹ * FB (z / y) * FU y ∂volume) =
          ∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal (y⁻¹ * (fB (z / y) * fU y)) ∂volume := by
        have hpart : (fun y : ℝ ↦ ENNReal.ofReal y⁻¹ * FB (z / y) * FU y) =
            (Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ ENNReal.ofReal (y⁻¹ * (fB (z / y) * fU y))) := by
          ext y
          by_cases hy : 0 < y
          · simp only [mem_Ioi, hy, indicator_of_mem, FB, FU]
            rw [ENNReal.ofReal_mul (inv_pos.mpr hy).le,
              ENNReal.ofReal_mul (generalizedGammaPDFReal_nonneg _ _ _ _), mul_assoc]
          · have hFU0 : FU y = 0 := by
              simp [FU, fU, generalizedGammaPDFReal_of_nonpos (not_lt.mp hy)]
            simp [mem_Ioi, hy, hFU0]
        rw [hpart, lintegral_indicator measurableSet_Ioi]
      have hlint_lt : (∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal (y⁻¹ * (fB (z / y) * fU y))) < ⊤ := by
        rw [← hIoi_eq]
        simpa only [ρ, hz, ↓reduceIte] using hz_top
      have hae_nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi 0)]
          fun y : ℝ ↦ y⁻¹ * (fB (z / y) * fU y) :=
        (ae_restrict_mem measurableSet_Ioi).mono hnonneg
      have hint_y : IntegrableOn (fun y : ℝ ↦ y⁻¹ * (fB (z / y) * fU y)) (Ioi 0) volume :=
        ⟨(by fun_prop : Measurable fun y : ℝ ↦ y⁻¹ * (fB (z / y) * fU y)).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal hae_nn).mpr hlint_lt⟩
      rw [hIoi_eq, ← ofReal_integral_eq_lintegral_ofReal hint_y hae_nn]
      congr 1
      rw [mellinConv_def]
      simp [ContinuousLinearMap.mul_apply', smul_eq_mul]
    · simp [ρ, hz]
  rw [hlaw_ρ]
  exact withDensity_congr_ae hae_eq

private lemma ofReal_mellinConv_eq_mellinMulConv {f g : ℝ → ℝ} (z : ℝ) :
    ((mellinConv (ContinuousLinearMap.mul ℝ ℝ) f g z : ℝ) : ℂ) =
      mellinMulConv (fun x : ℝ ↦ (f x : ℂ)) (fun y : ℝ ↦ (g y : ℂ)) z := by
  rw [mellinConv_def, mellinMulConv_eq_integral, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp [Complex.real_smul]

private lemma mellinConv_ae_eq_singleLinkKappa {k m β κe θ τ : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hβ : 0 < β) (hκ : 0 < κe) (hθ : 0 < θ) (hτ : 0 < τ) :
    (fun z : ℝ ↦
        if 0 < z then
          mellinConv (ContinuousLinearMap.mul ℝ ℝ)
            (generalizedGammaPDFReal k β (θ ^ β⁻¹))
            (generalizedGammaPDFReal m κe (τ ^ κe⁻¹)) z
        else 0) =ᵐ[volume]
      fun z : ℝ ↦ singleLinkKappa z k m β κe (compositeScale θ τ β κe) := by
  let sB := θ ^ β⁻¹
  let sU := τ ^ κe⁻¹
  let D := compositeScale θ τ β κe
  have hsB : 0 < sB := Real.rpow_pos_of_pos hθ _
  have hsU : 0 < sU := Real.rpow_pos_of_pos hτ _
  have hD : 0 < D := compositeScale_pos hθ hτ β κe
  let fB := generalizedGammaPDFReal k β sB
  let fU := generalizedGammaPDFReal m κe sU
  let fBℂ : ℝ → ℂ := fun x ↦ (fB x : ℂ)
  let fUℂ : ℝ → ℂ := fun y ↦ (fU y : ℂ)
  have hc_pos : 0 < min (β * k) (κe * m) := lt_min (mul_pos hβ hk) (mul_pos hκ hm)
  have hmB1 : MellinConvergent fBℂ (1 : ℂ) :=
    (mellinConvergent_generalizedGammaPDFReal_iff hk hβ hsB (1 : ℂ)).mpr
      (by simp [mul_pos hβ hk])
  have hmU1 : MellinConvergent fUℂ (1 : ℂ) :=
    (mellinConvergent_generalizedGammaPDFReal_iff hm hκ hsU (1 : ℂ)).mpr
      (by simp [mul_pos hκ hm])
  have hconv_conv : MellinConvergent (mellinMulConv fBℂ fUℂ) (1 : ℂ) :=
    hmB1.mellinMulConv hmU1
  have hkap_conv : MellinConvergent (fun z : ℝ ↦ (singleLinkKappa z k m β κe D : ℂ)) (1 : ℂ) :=
    (hasMellin_singleLinkKappa hk hm hβ hκ hD (ζ := (1 : ℂ)) (by simpa using hc_pos)).1
  have hvert_eq : ∀ y : ℝ,
      mellin (mellinMulConv fBℂ fUℂ) ((1 : ℂ) + (y : ℂ) * Complex.I) =
        mellin (fun z : ℝ ↦ (singleLinkKappa z k m β κe D : ℂ))
          ((1 : ℂ) + (y : ℂ) * Complex.I) := by
    intro y
    let ζ : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hζ_re : ζ.re = 1 := by simp [ζ]
    have hζB : 1 - β * k < ζ.re := by rw [hζ_re]; linarith [mul_pos hβ hk]
    have hζU : 1 - κe * m < ζ.re := by rw [hζ_re]; linarith [mul_pos hκ hm]
    have hζD : 1 - min (β * k) (κe * m) < ζ.re := by rw [hζ_re]; linarith
    have hmB := hasMellin_generalizedGammaPDFReal hk hβ hsB hζB
    have hmU := hasMellin_generalizedGammaPDFReal hm hκ hsU hζU
    have hmK := hasMellin_singleLinkKappa hk hm hβ hκ hD hζD
    rw [(hasMellin_mellinMulConv hmB.1 hmU.1).2, hmB.2, hmU.2, hmK.2]
    have hD_cpow : (D : ℂ) ^ (ζ - 1) = (sB : ℂ) ^ (ζ - 1) * (sU : ℂ) ^ (ζ - 1) := by
      dsimp only [D]; rw [compositeScale_def, Complex.ofReal_mul]
      exact Complex.mul_cpow_ofReal_nonneg hsB.le hsU.le (ζ - 1)
    rw [hD_cpow]
    ring
  have hae_ℂ : mellinMulConv fBℂ fUℂ =ᵐ[volume.restrict (Ioi 0)]
      fun z : ℝ ↦ (singleLinkKappa z k m β κe D : ℂ) :=
    ae_eq_of_mellin_vertical_eq (σ := 1) (by simpa using hconv_conv) (by simpa using hkap_conv)
      fun y ↦ by simpa using hvert_eq y
  have hae_Ioi : (fun z : ℝ ↦ mellinConv (ContinuousLinearMap.mul ℝ ℝ) fB fU z)
      =ᵐ[volume.restrict (Ioi 0)] fun z : ℝ ↦ singleLinkKappa z k m β κe D := by
    filter_upwards [hae_ℂ] with z hz
    have hre := congrArg Complex.re hz
    rw [← ofReal_mellinConv_eq_mellinMulConv] at hre
    simpa using hre
  rw [Filter.EventuallyEq, ae_iff]
  have hnull_Ioi : volume ({z : ℝ | ¬ (if 0 < z then
      mellinConv (ContinuousLinearMap.mul ℝ ℝ) fB fU z else 0) =
      singleLinkKappa z k m β κe D} ∩ Ioi 0) = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hae_Ioi
    refine measure_mono_null (fun z hz ↦ ?_) hae_Ioi
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi] at hz
    intro hmem
    exact hz.1 (by simpa [hz.2] using hmem hz.2)
  have hsub : {z : ℝ | ¬ (if 0 < z then
      mellinConv (ContinuousLinearMap.mul ℝ ℝ) fB fU z else 0) =
      singleLinkKappa z k m β κe D} ⊆
      {z : ℝ | ¬ (if 0 < z then
        mellinConv (ContinuousLinearMap.mul ℝ ℝ) fB fU z else 0) =
        singleLinkKappa z k m β κe D} ∩ Ioi 0 := by
    intro z hz
    refine ⟨hz, ?_⟩
    by_contra hz_le
    have hz' : z ≤ 0 := not_lt.mp hz_le
    exact hz (by simp [not_lt.mpr hz', singleLinkKappa_of_nonpos hz'])
  exact measure_mono_null hsub hnull_Ioi

/-- **Single-link composite GG/GG density (`prop:1prime`, `eq:PDFgggg`)**: for
`k, m, β, κ_e, θ, τ > 0`, `singleLinkLaw k m β κ_e θ τ` is absolutely continuous with respect to
Lebesgue measure with density `singleLinkKappa · k m β κ_e (compositeScale θ τ β κ_e)`. -/
theorem singleLinkLaw_eq_withDensity {k m β κe θ τ : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hβ : 0 < β) (hκ : 0 < κe) (hθ : 0 < θ) (hτ : 0 < τ) :
    singleLinkLaw k m β κe θ τ =
      volume.withDensity
        (fun z : ℝ ↦ ENNReal.ofReal (singleLinkKappa z k m β κe (compositeScale θ τ β κe))) := by
  rw [singleLinkLaw_eq_withDensity_conv hk hm hβ hκ hθ hτ]
  exact withDensity_congr_ae
    ((mellinConv_ae_eq_singleLinkKappa hk hm hβ hκ hθ hτ).mono fun _ hz ↦
      congrArg ENNReal.ofReal hz)

/-- Nonnegativity of `singleLinkKappa z k m β κ_e D` for all `z : ℝ` and positive parameters. -/
theorem singleLinkKappa_nonneg {k m β κe D : ℝ} (hk : 0 < k) (hm : 0 < m) (hβ : 0 < β)
    (hκ : 0 < κe) (hD : 0 < D) (z : ℝ) :
    0 ≤ singleLinkKappa z k m β κe D := by
  by_cases hz : 0 < z
  swap
  · simp [singleLinkKappa_of_nonpos (not_lt.mp hz)]
  by_contra hlt
  have hlt' : singleLinkKappa z k m β κe D < 0 := not_le.mp hlt
  have hopen : IsOpen ((Ioi (0 : ℝ)) ∩ {w : ℝ | singleLinkKappa w k m β κe D < 0}) :=
    (continuousOn_singleLinkKappa hk hm hβ hκ hD).isOpen_inter_preimage isOpen_Ioi isOpen_Iio
  have hpos_vol : 0 < volume ((Ioi (0 : ℝ)) ∩ {w : ℝ | singleLinkKappa w k m β κe D < 0}) :=
    hopen.measure_pos volume ⟨z, hz, hlt'⟩
  let θ : ℝ := D ^ β
  have hθ : 0 < θ := Real.rpow_pos_of_pos hD β
  have hD_eq : compositeScale θ 1 β κe = D := by
    dsimp only [compositeScale, θ]
    rw [Real.rpow_rpow_inv hD.le hβ.ne', Real.one_rpow, mul_one]
  let fB := generalizedGammaPDFReal k β (θ ^ β⁻¹)
  let fU := generalizedGammaPDFReal m κe ((1 : ℝ) ^ κe⁻¹)
  have hae := mellinConv_ae_eq_singleLinkKappa hk hm hβ hκ hθ zero_lt_one
  simp only [hD_eq] at hae
  have hzero_vol : volume ((Ioi (0 : ℝ)) ∩ {w : ℝ | singleLinkKappa w k m β κe D < 0}) = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae
    refine measure_mono_null (fun w hw ↦ ?_) hae
    simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq] at hw
    have hnn_conv : 0 ≤ mellinConv (ContinuousLinearMap.mul ℝ ℝ) fB fU w := by
      rw [mellinConv_def]
      refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
      rw [ContinuousLinearMap.mul_apply', smul_eq_mul]
      exact mul_nonneg (inv_pos.mpr ht).le
        (mul_nonneg (generalizedGammaPDFReal_nonneg _ _ _ _)
          (generalizedGammaPDFReal_nonneg _ _ _ _))
    intro heq
    dsimp only [fB, fU] at hnn_conv
    rw [Real.one_rpow] at hnn_conv
    have hEq : mellinConv (ContinuousLinearMap.mul ℝ ℝ)
        (generalizedGammaPDFReal k β (θ ^ β⁻¹))
        (generalizedGammaPDFReal m κe 1) w = singleLinkKappa w k m β κe D := by
      simpa [hw.1, Real.one_rpow] using heq
    linarith [hw.2]
  exact hpos_vol.ne' hzero_vol

/-- Integrability of `singleLinkKappa · k m β κ_e D` on `(0, ∞)` and `ℝ`. -/
theorem integrableOn_singleLinkKappa_Ioi {k m β κe D : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hβ : 0 < β) (hκ : 0 < κe) (hD : 0 < D) :
    IntegrableOn (fun z : ℝ ↦ singleLinkKappa z k m β κe D) (Ioi 0) volume := by
  have hc_pos : 0 < min (β * k) (κe * m) := lt_min (mul_pos hβ hk) (mul_pos hκ hm)
  have hmel := (hasMellin_singleLinkKappa hk hm hβ hκ hD (ζ := (1 : ℂ)) (by simpa using hc_pos)).1
  have hintℂ : IntegrableOn (fun z : ℝ ↦ (singleLinkKappa z k m β κe D : ℂ)) (Ioi 0) volume := by
    refine hmel.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
    simp
  exact (Complex.reCLM.integrable_comp hintℂ).congr (.of_forall fun _ ↦ rfl)

/-- Global Lebesgue integrability of `singleLinkKappa · k m β κ_e D` on `ℝ`. -/
theorem integrable_singleLinkKappa {k m β κe D : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hβ : 0 < β) (hκ : 0 < κe) (hD : 0 < D) :
    Integrable (fun z : ℝ ↦ singleLinkKappa z k m β κe D) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ (integrableOn_singleLinkKappa_Ioi hk hm hβ hκ hD)
  refine (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun (fun z hz ↦ ?_)
    measurableSet_Iic
  exact (singleLinkKappa_of_nonpos hz k m β κe D).symm

/-- Unit integral of `singleLinkKappa` over `(0, ∞)`. -/
theorem setIntegral_singleLinkKappa_Ioi_eq_one {k m β κe D : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hβ : 0 < β) (hκ : 0 < κe) (hD : 0 < D) :
    ∫ z : ℝ in Ioi 0, singleLinkKappa z k m β κe D = 1 := by
  have hc_pos : 0 < min (β * k) (κe * m) := lt_min (mul_pos hβ hk) (mul_pos hκ hm)
  have hmel := (hasMellin_singleLinkKappa hk hm hβ hκ hD (ζ := (1 : ℂ)) (by simpa using hc_pos)).2
  rw [mellin] at hmel
  have hGk : (Real.Gamma k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hk).ne'
  have hGm : (Real.Gamma m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hm).ne'
  have hre : ((∫ z : ℝ in Ioi 0, singleLinkKappa z k m β κe D : ℝ) : ℂ) = (1 : ℂ) := by
    rw [← integral_complex_ofReal]
    have hset : (∫ z : ℝ in Ioi 0, (singleLinkKappa z k m β κe D : ℂ)) =
        ∫ z : ℝ in Ioi 0, (z : ℂ) ^ ((1 : ℂ) - 1) • (singleLinkKappa z k m β κe D : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by simp
    rw [hset, hmel]
    simp only [sub_self, zero_div, add_zero, Complex.cpow_zero, one_mul, Complex.Gamma_ofReal]
    field_simp [hGk, hGm]
  exact Complex.ofReal_injective hre

/-- Unit integral of `singleLinkKappa` over `ℝ`. -/
theorem integral_singleLinkKappa_eq_one {k m β κe D : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hβ : 0 < β) (hκ : 0 < κe) (hD : 0 < D) :
    ∫ z : ℝ, singleLinkKappa z k m β κe D = 1 := by
  have hint := integrable_singleLinkKappa hk hm hβ hκ hD
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hz : ∫ z : ℝ in Iic 0, singleLinkKappa z k m β κe D = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ singleLinkKappa_of_nonpos hz k m β κe D
  rw [hz, zero_add]
  exact setIntegral_singleLinkKappa_Ioi_eq_one hk hm hβ hκ hD

/-- Any random variable with law `singleLinkLaw k m β κ_e θ τ` admits a Lebesgue density. -/
theorem hasPDF_of_hasLaw_singleLinkLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {k m β κe θ τ : ℝ} (hk : 0 < k) (hm : 0 < m) (hβ : 0 < β) (hκ : 0 < κe)
    (hθ : 0 < θ) (hτ : 0 < τ) (hZ : HasLaw Z (singleLinkLaw k m β κe θ τ) P) :
    HasPDF Z P volume := by
  rw [singleLinkLaw_eq_withDensity hk hm hβ hκ hθ hτ] at hZ
  exact hasPDF_of_hasLaw_withDensity
    (measurable_singleLinkKappa k m β κe (compositeScale θ τ β κe)).ennreal_ofReal.aemeasurable hZ

/-- The Lebesgue `pdf` of a random variable with law `singleLinkLaw k m β κ_e θ τ` agrees almost
everywhere with `ENNReal.ofReal (singleLinkKappa · k m β κ_e (compositeScale θ τ β κ_e))`. -/
theorem pdf_eq_singleLinkKappa_of_hasLaw_singleLinkLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {k m β κe θ τ : ℝ} (hk : 0 < k) (hm : 0 < m) (hβ : 0 < β)
    (hκ : 0 < κe) (hθ : 0 < θ) (hτ : 0 < τ) (hZ : HasLaw Z (singleLinkLaw k m β κe θ τ) P) :
    pdf Z P volume =ᵐ[volume]
      fun z : ℝ ↦ ENNReal.ofReal (singleLinkKappa z k m β κe (compositeScale θ τ β κe)) := by
  rw [singleLinkLaw_eq_withDensity hk hm hβ hκ hθ hτ] at hZ
  exact pdf_eq_of_hasLaw_withDensity
    (measurable_singleLinkKappa k m β κe (compositeScale θ τ β κe)).ennreal_ofReal.aemeasurable hZ

/-- Power-decay contour bound for `singleLinkKappa`: for any vertical contour `c` satisfying
`1 - min (β * k) (κ_e * m) < c`, `singleLinkKappa z k m β κ_e D ≤ C * z ^ (-c)` for all `z > 0`.
-/
theorem exists_rpow_bound_singleLinkKappa {k m β κe D c : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hβ : 0 < β) (hκ : 0 < κe) (hD : 0 < D) (hc : 1 - min (β * k) (κe * m) < c) :
    ∃ C ≥ 0, ∀ {z : ℝ}, 0 < z → singleLinkKappa z k m β κe D ≤ C * z ^ (-c) := by
  let cLo : ℝ := (1 - min (β * k) (κe * m) + c) / 2
  have hcLo_gt : 1 - min (β * k) (κe * m) < cLo := by dsimp [cLo]; linarith
  have hcLo_lt_c : cLo < c := by dsimp [cLo]; linarith
  have hadm := isFoxHStrip_singleLink hβ hκ hcLo_gt (by linarith : cLo < c + 1)
  have hvi := verticalIntegrable_foxHKernel hadm ⟨hcLo_lt_c, by linarith⟩
  let I : ℝ :=
    ∫ t : ℝ, ‖foxHKernel 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] ((c : ℂ) + t * Complex.I)‖
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  have hGk : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk
  have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
  have hden : 0 < D * Real.Gamma k * Real.Gamma m := by positivity
  let C : ℝ := (D * Real.Gamma k * Real.Gamma m)⁻¹ * (2 * Real.pi)⁻¹ * D ^ c * I
  refine ⟨C, by positivity, fun {z} hz ↦ ?_⟩
  rw [singleLinkKappa_eq_foxHReal_contour hz hk hm hβ hκ hD hc]
  have hre_le : foxHReal c 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] (z / D) ≤
      ‖foxH c 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] (z / D)‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hmi :=
    norm_mellinInv_le c (foxHKernel 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)]) (div_pos hz hD)
  have hzd_pow : (z / D) ^ (-c) = D ^ c * z ^ (-c) := by
    rw [Real.div_rpow hz.le hD.le, Real.rpow_neg hz.le, Real.rpow_neg hD.le, div_inv_eq_mul,
      mul_comm]
  calc (D * Real.Gamma k * Real.Gamma m)⁻¹ *
        foxHReal c 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] (z / D)
      ≤ (D * Real.Gamma k * Real.Gamma m)⁻¹ *
          ‖foxH c 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] (z / D)‖ := by gcongr
    _ ≤ (D * Real.Gamma k * Real.Gamma m)⁻¹ * ((2 * Real.pi)⁻¹ * (z / D) ^ (-c) * I) := by
        gcongr
        simpa [foxH_def] using hmi
    _ = C * z ^ (-c) := by rw [hzd_pow]; dsimp [C]; ring

private lemma integrable_norm_Gamma_add_div_mul_I {m κe : ℝ} (hm : 0 < m) (hκ : 0 < κe) :
    Integrable (fun t : ℝ ↦ ‖Complex.Gamma ((m : ℂ) + ((t / κe : ℝ) : ℂ) * Complex.I)‖)
      volume := by
  let b : Fin 1 → ℝ × ℝ := ![(m - κe⁻¹, κe⁻¹)]
  let cLo : ℝ := 1 - κe * m / 2
  have hcLo_lt : cLo < 2 := by
    have hpos : 0 < κe * m := mul_pos hκ hm
    dsimp [cLo]; linarith
  have hadm : IsFoxHStrip 1 0 ![] b cLo 2 := by
    rw [isFoxHStrip_iff]
    refine ⟨fun j ↦ j.elim0, fun j ↦ ?_, hcLo_lt, fun j _ ↦ ?_, fun j ↦ j.elim0, ?_⟩
    · fin_cases j; simp [inv_pos.mpr hκ, b]
    · fin_cases j
      change 0 < (m - κe⁻¹) + κe⁻¹ * (1 - κe * m / 2)
      have hcalc : (m - κe⁻¹) + κe⁻¹ * (1 - κe * m / 2) = m / 2 := by
        field_simp [hκ.ne']; ring
      rw [hcalc]; exact half_pos hm
    · rw [foxHDelta_def]
      have hf₁ : Finset.univ.filter (fun j : Fin 1 ↦ (j : ℕ) < 1) = Finset.univ := by
        ext j; fin_cases j; simp
      have hf₃ : Finset.univ.filter (fun j : Fin 1 ↦ 1 ≤ (j : ℕ)) = ∅ := by
        ext j; simp
      rw [hf₁, hf₃]
      simp [b, inv_pos.mpr hκ]
  have hint := (verticalIntegrable_foxHKernel hadm (c := 1)
    ⟨by have := mul_pos hκ hm; dsimp [cLo]; linarith, by norm_num⟩).norm
  refine hint.congr (.of_forall fun t ↦ ?_)
  dsimp only
  have hf₁ : Finset.univ.filter (fun j : Fin 1 ↦ (j : ℕ) < 1) = Finset.univ := by
    ext j; fin_cases j; simp
  have hf₂ : Finset.univ.filter (fun j : Fin 0 ↦ (j : ℕ) < 0) = ∅ := by ext j; exact j.elim0
  have hf₃ : Finset.univ.filter (fun j : Fin 1 ↦ 1 ≤ (j : ℕ)) = ∅ := by
    ext j; simp
  have hf₄ : Finset.univ.filter (fun j : Fin 0 ↦ 0 ≤ (j : ℕ)) = ∅ := by ext j; exact j.elim0
  rw [foxHKernel_def, hf₁, hf₂, hf₃, hf₄, Fin.prod_univ_one]
  simp only [Fin.isValue, Matrix.cons_val_zero, Finset.prod_empty, mul_one, b]
  congr 2
  have hκ_ne : (κe : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  push_cast
  field_simp [hκ_ne]
  ring

/-- **Uniform $O(z^{-1})$ bound on `singleLinkKappa` independent of `(k, β, D)`**: for fixed
`m, κ_e > 0`, there exists `C ≥ 0` such that `singleLinkKappa z k m β κ_e D ≤ C / z` for all
`k, β, D, z > 0`. Used to dominate the correlated double series in Section 4. -/
theorem exists_uniform_bound_singleLinkKappa {m κe : ℝ} (hm : 0 < m) (hκ : 0 < κe) :
    ∃ C ≥ 0, ∀ {k β D z : ℝ}, 0 < k → 0 < β → 0 < D → 0 < z →
      singleLinkKappa z k m β κe D ≤ C / z := by
  let I : ℝ := ∫ t : ℝ, ‖Complex.Gamma ((m : ℂ) + ((t / κe : ℝ) : ℂ) * Complex.I)‖
  have hI_int := integrable_norm_Gamma_add_div_mul_I hm hκ
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  let C : ℝ := (2 * Real.pi * Real.Gamma m)⁻¹ * I
  have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
  refine ⟨C, by positivity, fun {k β D z} hk hβ hD hz ↦ ?_⟩
  have hGk : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk
  have hden : 0 < D * Real.Gamma k * Real.Gamma m := by positivity
  have hbd_int : ∀ t : ℝ,
      ‖foxHKernel 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Real.Gamma k * ‖Complex.Gamma ((m : ℂ) + ((t / κe : ℝ) : ℂ) * Complex.I)‖ := by
    intro t
    rw [foxHKernel_two_zero, norm_mul]
    have hg1 : ((k - β⁻¹ : ℝ) : ℂ) + ((β⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I) =
        (k : ℂ) + ((t / β : ℝ) : ℂ) * Complex.I := by
      have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      push_cast; field_simp [hβ0]; ring
    have hg2 : ((m - κe⁻¹ : ℝ) : ℂ) + ((κe⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I) =
        (m : ℂ) + ((t / κe : ℝ) : ℂ) * Complex.I := by
      have hκ0 : (κe : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
      push_cast; field_simp [hκ0]; ring
    rw [hg1, hg2]
    exact mul_le_mul_of_nonneg_right (norm_Gamma_add_mul_I_le hk (t / β)) (norm_nonneg _)
  have hc_pos : 0 < min (β * k) (κe * m) := lt_min (mul_pos hβ hk) (mul_pos hκ hm)
  let cLo : ℝ := 1 - min (β * k) (κe * m) / 2
  have hadm := isFoxHStrip_singleLink (k := k) (m := m) hβ hκ
    (cLo := cLo) (cHi := 2) (by dsimp [cLo]; linarith) (by dsimp [cLo]; linarith)
  have hfox_vi : Integrable (fun t : ℝ ↦
      ‖foxHKernel 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)]
        ((1 : ℂ) + (t : ℂ) * Complex.I)‖) volume :=
    (verticalIntegrable_foxHKernel hadm ⟨by dsimp [cLo]; linarith, by norm_num⟩).norm
  have hint_mono :
      (∫ t : ℝ, ‖foxHKernel 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)]
        ((1 : ℂ) + (t : ℂ) * Complex.I)‖) ≤ Real.Gamma k * I := by
    calc (∫ t : ℝ, ‖foxHKernel 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)]
          ((1 : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ ∫ t : ℝ, Real.Gamma k * ‖Complex.Gamma ((m : ℂ) + ((t / κe : ℝ) : ℂ) * Complex.I)‖ :=
          integral_mono hfox_vi (hI_int.const_mul (Real.Gamma k)) hbd_int
      _ = Real.Gamma k * I := integral_const_mul _ _
  have hre_le : foxHReal 1 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] (z / D) ≤
      ‖foxH 1 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] (z / D)‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hmi :=
    norm_mellinInv_le 1 (foxHKernel 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)]) (div_pos hz hD)
  have hzd : (z / D) ^ (-1 : ℝ) = D / z := by rw [Real.rpow_neg_one, inv_div]
  rw [singleLinkKappa_of_pos hz]
  calc (D * Real.Gamma k * Real.Gamma m)⁻¹ *
        foxHReal 1 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] (z / D)
      ≤ (D * Real.Gamma k * Real.Gamma m)⁻¹ *
          ‖foxH 1 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)] (z / D)‖ := by gcongr
    _ ≤ (D * Real.Gamma k * Real.Gamma m)⁻¹ *
          ((2 * Real.pi)⁻¹ * (z / D) ^ (-1 : ℝ) *
            ∫ t : ℝ, ‖foxHKernel 2 0 ![] ![(k - β⁻¹, β⁻¹), (m - κe⁻¹, κe⁻¹)]
              ((1 : ℂ) + (t : ℂ) * Complex.I)‖) := by
        gcongr; simpa [foxH_def] using hmi
    _ ≤ (D * Real.Gamma k * Real.Gamma m)⁻¹ *
          ((2 * Real.pi)⁻¹ * (z / D) ^ (-1 : ℝ) * (Real.Gamma k * I)) := by gcongr
    _ = C / z := by
        rw [hzd]; dsimp [C]; field_simp [hD.ne', hGk.ne', hGm.ne', hz.ne', Real.pi_ne_zero]

/-- Nakagami-`m`/generalized-Gamma specialization of `singleLinkLaw` (`κ_e = 1`,
`τ = tauOfMean m 1 Ω`): the small-scale fading factor reduces to `Gamma(m, m / Ω)` (`sec:sysmo`,
`sec:slpdf`). -/
theorem singleLinkLaw_nakagami_gg {k m β θ Ω : ℝ} (hk : 0 < k) (hm : 0 < m) (hβ : 0 < β)
    (hθ : 0 < θ) (hΩ : 0 < Ω) :
    singleLinkLaw k m β 1 θ (tauOfMean m 1 Ω) =
      ((generalizedGammaMeasure k β (θ ^ β⁻¹)).prod (gammaMeasure m (m / Ω))).map
        (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  rw [singleLinkLaw_eq_prod_mul hk hm hβ.ne' one_ne_zero hθ (tauOfMean_pos hm zero_lt_one hΩ),
    smallScaleGG_one_eq_gamma hm hΩ]

/-- Nakagami-`m`/Gamma specialization of `singleLinkLaw` (`κ_e = β = 1`, `τ = tauOfMean m 1 Ω`):
both shadowing and small-scale power components are Gamma distributed (`sec:sysmo`, `sec:slpdf`). -/
theorem singleLinkLaw_nakagami_gamma {k m θ Ω : ℝ} (hk : 0 < k) (hm : 0 < m) (hθ : 0 < θ)
    (hΩ : 0 < Ω) :
    singleLinkLaw k m 1 1 θ (tauOfMean m 1 Ω) =
      ((gammaMeasure k θ⁻¹).prod (gammaMeasure m (m / Ω))).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  rw [singleLinkLaw_nakagami_gg hk hm zero_lt_one hθ hΩ, inv_one, Real.rpow_one,
    generalizedGammaMeasure_one hk hθ]

end Papers.arxiv_2608_29414

