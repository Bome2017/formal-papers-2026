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

public import Papers.arxiv_2608_29414.BivariateGamma
public import Papers.arxiv_2608_29414.ChannelModel

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Joint Composite GG/GG Distribution under Correlated Shadowing

This module formalizes Section 4 (`sec:jointpdf`) and the joint channel model from Section 2
(`eq:gammadef`) of `arXiv:2608.29414v1`.

1. **Joint channel measure `jointChannelLaw`**: constructs the joint probability law of the
   instantaneous wiretap SNR pair `(γ_B, γ_E)` from the correlated bivariate Gamma shadowing pair
   `(Y_B, Y_E) ~ bivariateGammaMeasure k_B k_E θ_B θ_E ρ` and independent small-scale Gamma
   components `V_B ~ Gamma(m_B, τ_B⁻¹)` and `V_E ~ Gamma(m_E, τ_E⁻¹)` via
   `γ_ℓ = Y_ℓ^{1/β_ℓ} * V_ℓ^{1/κ_ℓ}`.
2. **Mixture decompositions, symmetry, independence, and marginals**: proves the normalized
   double-mixture law decompositions for both `k_B ≤ k_E` (`jointChannelLaw_of_le`) and
   `k_E < k_B` (`jointChannelLaw_of_gt`), link-swap symmetry (`jointChannelLaw_map_swap`),
   independence at `ρ = 0` (`jointChannelLaw_zero_rho`), exact marginal laws
   (`jointChannelLaw_map_fst`, `jointChannelLaw_map_snd`), and exact mean received SNRs under
   `thetaOfSNR` and `tauOfMean`.
3. **Joint Fox-$H$ double-series PDF `jointGGPDF`** (`eq:jointgggg`): establishes summability via
   the uniform $O(z^{-1})$ kernel bound `exists_uniform_bound_singleLinkKappa`, measurability,
   iterated double-sum equality, unit normalization, `HasPDF`/`pdf` bridges, and the exact
   Lebesgue density identity `jointChannelLaw_eq_withDensity`, together with specializations to the
   Nakagami-$m$/GG (`κ_B = κ_E = 1`) and Nakagami-$m$/Gamma (`κ_B = κ_E = β_B = β_E = 1`) models.

## Main declarations

- `Papers.«arxiv-2608.29414».jointChannelSourceMeasure`,
  `Papers.«arxiv-2608.29414».channelSNRPairMap`, `Papers.«arxiv-2608.29414».jointChannelLaw`
- `Papers.«arxiv-2608.29414».isProbabilityMeasure_jointChannelLaw`,
  `Papers.«arxiv-2608.29414».ae_pos_jointChannelLaw`
- `Papers.«arxiv-2608.29414».jointChannelLaw_of_le`,
  `Papers.«arxiv-2608.29414».jointChannelLaw_map_swap`,
  `Papers.«arxiv-2608.29414».jointChannelLaw_of_gt`,
  `Papers.«arxiv-2608.29414».jointChannelLaw_zero_rho`,
  `Papers.«arxiv-2608.29414».jointChannelLaw_map_fst`,
  `Papers.«arxiv-2608.29414».jointChannelLaw_map_snd`
- `Papers.«arxiv-2608.29414».jointGGPDF`, `Papers.«arxiv-2608.29414».jointGGPDF_comm`,
  `Papers.«arxiv-2608.29414».summable_jointGGPDF_term`,
  `Papers.«arxiv-2608.29414».jointGGPDF_eq_iterated_tsum`,
  `Papers.«arxiv-2608.29414».measurable_jointGGPDF`
- `Papers.«arxiv-2608.29414».jointChannelLaw_eq_withDensity`,
  `Papers.«arxiv-2608.29414».integrable_jointGGPDF`,
  `Papers.«arxiv-2608.29414».integral_jointGGPDF_eq_one`,
  `Papers.«arxiv-2608.29414».hasPDF_of_hasLaw_jointChannelLaw`,
  `Papers.«arxiv-2608.29414».pdf_eq_jointGGPDF_of_hasLaw_jointChannelLaw`
- `Papers.«arxiv-2608.29414».jointChannelLaw_nakagami_gg`,
  `Papers.«arxiv-2608.29414».jointChannelLaw_nakagami_gamma`,
  `Papers.«arxiv-2608.29414».integral_fst_jointChannelLaw_of_snr`,
  `Papers.«arxiv-2608.29414».integral_snd_jointChannelLaw_of_snr`

## Source correspondence

Corresponds to Section 2 (`eq:gammadef`) and Section 4 (`sec:jointpdf`, `eq:jointgggg`) of
`SOP_Composite_GG.tex` (`arXiv:2608.29414v1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2608_29414

/-! ### Source product law and joint instantaneous SNR distribution -/

/-- Underlying independent product of the correlated shadowing pair `(Y_B, Y_E)` and the
independent small-scale Gamma variables `(V_B, V_E)` (`sec:sysmo`, `sec:jointpdf`). -/
def jointChannelSourceMeasure (kB kE mB mE θB θE τB τE ρ : ℝ) :
    Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (bivariateGammaMeasure kB kE θB θE ρ).prod
    ((gammaMeasure mB τB⁻¹).prod (gammaMeasure mE τE⁻¹))

/-- Unfolding formula for `jointChannelSourceMeasure`. -/
theorem jointChannelSourceMeasure_def (kB kE mB mE θB θE τB τE ρ : ℝ) :
    jointChannelSourceMeasure kB kE mB mE θB θE τB τE ρ =
      (bivariateGammaMeasure kB kE θB θE ρ).prod
        ((gammaMeasure mB τB⁻¹).prod (gammaMeasure mE τE⁻¹)) := rfl

/-- `jointChannelSourceMeasure` is a probability measure for valid channel parameters. -/
theorem isProbabilityMeasure_jointChannelSourceMeasure {kB kE mB mE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    IsProbabilityMeasure (jointChannelSourceMeasure kB kE mB mE θB θE τB τE ρ) := by
  rw [jointChannelSourceMeasure_def]
  let _ := isProbabilityMeasure_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁
  let _ := isProbabilityMeasure_gammaMeasure hmB (inv_pos.mpr hτB)
  let _ := isProbabilityMeasure_gammaMeasure hmE (inv_pos.mpr hτE)
  infer_instance

/-- Almost every sample `((Y_B, Y_E), (V_B, V_E))` under `jointChannelSourceMeasure` has strictly
positive coordinates. -/
theorem ae_pos_jointChannelSourceMeasure (kB kE mB mE θB θE τB τE ρ : ℝ) :
    ∀ᵐ p ∂jointChannelSourceMeasure kB kE mB mE θB θE τB τE ρ,
      0 < p.1.1 ∧ 0 < p.1.2 ∧ 0 < p.2.1 ∧ 0 < p.2.2 := by
  rw [jointChannelSourceMeasure_def]
  have h1 : ∀ᵐ p ∂((bivariateGammaMeasure kB kE θB θE ρ).prod
      ((gammaMeasure mB τB⁻¹).prod (gammaMeasure mE τE⁻¹))), 0 < p.1.1 ∧ 0 < p.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae ae_pos_bivariateGammaMeasure
  have h2 : ∀ᵐ p ∂((bivariateGammaMeasure kB kE θB θE ρ).prod
      ((gammaMeasure mB τB⁻¹).prod (gammaMeasure mE τE⁻¹))), 0 < p.2.1 ∧ 0 < p.2.2 := by
    have h2_base : ∀ᵐ q ∂((gammaMeasure mB τB⁻¹).prod (gammaMeasure mE τE⁻¹)),
        0 < q.1 ∧ 0 < q.2 := by
      filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := mB) (r := τB⁻¹) (b := mE) (s := τE⁻¹)]
        with q hq
      exact ⟨hq.1, hq.2⟩
    exact Measure.quasiMeasurePreserving_snd.ae h2_base
  filter_upwards [h1, h2] with p hp1 hp2
  exact ⟨hp1.1, hp1.2, hp2.1, hp2.2⟩

/-- Measurable map sending `((Y_B, Y_E), (V_B, V_E))` to the instantaneous SNR pair
`(γ_B, γ_E) = (Y_B^{1/β_B} * V_B^{1/κ_B}, Y_E^{1/β_E} * V_E^{1/κ_E})` (`eq:gammadef`). -/
def channelSNRPairMap (βB βE κB κE : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  (p.1.1 ^ βB⁻¹ * p.2.1 ^ κB⁻¹, p.1.2 ^ βE⁻¹ * p.2.2 ^ κE⁻¹)

/-- Unfolding formula for `channelSNRPairMap`. -/
theorem channelSNRPairMap_def (βB βE κB κE : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    channelSNRPairMap βB βE κB κE p =
      (p.1.1 ^ βB⁻¹ * p.2.1 ^ κB⁻¹, p.1.2 ^ βE⁻¹ * p.2.2 ^ κE⁻¹) := rfl

/-- Measurability of `channelSNRPairMap`. -/
@[fun_prop]
theorem measurable_channelSNRPairMap (βB βE κB κE : ℝ) :
    Measurable (channelSNRPairMap βB βE κB κE) := by
  unfold channelSNRPairMap
  fun_prop

/-- Joint probability law of `(γ_B, γ_E)` under correlated composite GG/GG fading (`eq:gammadef`,
`sec:jointpdf`). -/
def jointChannelLaw (kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ) : Measure (ℝ × ℝ) :=
  (jointChannelSourceMeasure kB kE mB mE θB θE τB τE ρ).map (channelSNRPairMap βB βE κB κE)

/-- Unfolding formula for `jointChannelLaw`. -/
theorem jointChannelLaw_def (kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ) :
    jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ =
      (jointChannelSourceMeasure kB kE mB mE θB θE τB τE ρ).map
        (channelSNRPairMap βB βE κB κE) := rfl

/-- `jointChannelLaw` is a probability measure for valid channel parameters. -/
theorem isProbabilityMeasure_jointChannelLaw {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    IsProbabilityMeasure (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ) := by
  rw [jointChannelLaw_def]
  let _ := isProbabilityMeasure_jointChannelSourceMeasure hkB hkE hmB hmE hθB hθE hτB hτE hρ₀ hρ₁
  infer_instance

/-- Almost every pair `(γ_B, γ_E)` under `jointChannelLaw` lies in `(0, ∞) × (0, ∞)`. -/
theorem ae_pos_jointChannelLaw (kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ) :
    ∀ᵐ x ∂jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ, 0 < x.1 ∧ 0 < x.2 := by
  rw [jointChannelLaw_def]
  refine (ae_map_iff (measurable_channelSNRPairMap βB βE κB κE).aemeasurable
    (measurableSet_Ioi.prod measurableSet_Ioi)).mpr ?_
  filter_upwards [ae_pos_jointChannelSourceMeasure kB kE mB mE θB θE τB τE ρ] with p hp
  exact ⟨mul_pos (Real.rpow_pos_of_pos hp.1 _) (Real.rpow_pos_of_pos hp.2.2.1 _),
    mul_pos (Real.rpow_pos_of_pos hp.2.1 _) (Real.rpow_pos_of_pos hp.2.2.2 _)⟩

/-! ### Coordinate rearrangement, mixture expansions, symmetry, and marginals -/

private def coordRearrangeEquiv : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  right_inv q := by rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  measurable_toFun := ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd))
  measurable_invFun := ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd))

private lemma map_coordRearrangeEquiv (μ₁ μ₂ μ₃ μ₄ : Measure ℝ)
    [SFinite μ₂] [SFinite μ₃] [SFinite μ₄] :
    ((μ₁.prod μ₂).prod (μ₃.prod μ₄)).map coordRearrangeEquiv =
      (μ₁.prod μ₃).prod (μ₂.prod μ₄) := by
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [lintegral_map hφ coordRearrangeEquiv.measurable,
    lintegral_prod (fun a ↦ φ (coordRearrangeEquiv a))
      (hφ.comp coordRearrangeEquiv.measurable).aemeasurable,
    lintegral_prod φ hφ.aemeasurable]
  dsimp only [coordRearrangeEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  have hL :
      (∫⁻ p : ℝ × ℝ, ∫⁻ q : ℝ × ℝ, φ ((p.1, q.1), (p.2, q.2)) ∂(μ₃.prod μ₄) ∂(μ₁.prod μ₂)) =
        ∫⁻ x₁ : ℝ, ∫⁻ x₂ : ℝ, ∫⁻ y₁ : ℝ, ∫⁻ y₂ : ℝ,
          φ ((x₁, y₁), (x₂, y₂)) ∂μ₄ ∂μ₃ ∂μ₂ ∂μ₁ := by
    have h_inner : ∀ p : ℝ × ℝ,
        (∫⁻ q : ℝ × ℝ, φ ((p.1, q.1), (p.2, q.2)) ∂(μ₃.prod μ₄)) =
          ∫⁻ y₁ : ℝ, ∫⁻ y₂ : ℝ, φ ((p.1, y₁), (p.2, y₂)) ∂μ₄ ∂μ₃ := fun p ↦
      lintegral_prod _ (hφ.comp (by fun_prop : Measurable fun q : ℝ × ℝ ↦
        ((p.1, q.1), (p.2, q.2)))).aemeasurable
    simp_rw [h_inner]
    have h_mid : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        ∫⁻ y₂ : ℝ, φ ((q.1.1, q.2), (q.1.2, y₂)) ∂μ₄ :=
      Measurable.lintegral_prod_right'
        (hφ.comp (by fun_prop : Measurable fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦
          ((r.1.1.1, r.1.2), (r.1.1.2, r.2))))
    exact lintegral_prod _ h_mid.lintegral_prod_right'.aemeasurable
  have hR :
      (∫⁻ r : ℝ × ℝ, ∫⁻ s : ℝ × ℝ, φ (r, s) ∂(μ₂.prod μ₄) ∂(μ₁.prod μ₃)) =
        ∫⁻ x₁ : ℝ, ∫⁻ y₁ : ℝ, ∫⁻ x₂ : ℝ, ∫⁻ y₂ : ℝ,
          φ ((x₁, y₁), (x₂, y₂)) ∂μ₄ ∂μ₂ ∂μ₃ ∂μ₁ := by
    have h_inner : ∀ r : ℝ × ℝ,
        (∫⁻ s : ℝ × ℝ, φ (r, s) ∂(μ₂.prod μ₄)) =
          ∫⁻ x₂ : ℝ, ∫⁻ y₂ : ℝ, φ (r, (x₂, y₂)) ∂μ₄ ∂μ₂ := fun r ↦
      lintegral_prod _ (hφ.comp (by fun_prop : Measurable fun s : ℝ × ℝ ↦ (r, s))).aemeasurable
    simp_rw [h_inner]
    have h_mid : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        ∫⁻ y₂ : ℝ, φ (q.1, (q.2, y₂)) ∂μ₄ :=
      Measurable.lintegral_prod_right'
        (hφ.comp (by fun_prop : Measurable fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦ (r.1.1, (r.1.2, r.2))))
    exact lintegral_prod _ h_mid.lintegral_prod_right'.aemeasurable
  rw [hL, hR]
  refine lintegral_congr fun x₁ ↦ ?_
  refine lintegral_lintegral_swap ?_
  exact (Measurable.lintegral_prod_right'
    (hφ.comp (by fun_prop : Measurable fun r : (ℝ × ℝ) × ℝ ↦
      ((x₁, r.1.2), (r.1.1, r.2))))).aemeasurable

private lemma map_channelSNRPairMap_prod (μ₁ μ₂ μ₃ μ₄ : Measure ℝ)
    [SFinite μ₂] [SFinite μ₃] [SFinite μ₄] (βB βE κB κE : ℝ) :
    ((μ₁.prod μ₂).prod (μ₃.prod μ₄)).map (channelSNRPairMap βB βE κB κE) =
      ((μ₁.prod μ₃).map (fun q : ℝ × ℝ ↦ q.1 ^ βB⁻¹ * q.2 ^ κB⁻¹)).prod
        ((μ₂.prod μ₄).map (fun q : ℝ × ℝ ↦ q.1 ^ βE⁻¹ * q.2 ^ κE⁻¹)) := by
  let fB : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ βB⁻¹ * q.2 ^ κB⁻¹
  let fE : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ βE⁻¹ * q.2 ^ κE⁻¹
  have hcomp : channelSNRPairMap βB βE κB κE = Prod.map fB fE ∘ coordRearrangeEquiv := by
    ext p <;> rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) coordRearrangeEquiv.measurable,
    map_coordRearrangeEquiv μ₁ μ₂ μ₃ μ₄, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]

private lemma map_sum_measure_joint {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ : ι → Measure α) :
    (Measure.sum μ).map f = Measure.sum (fun i ↦ (μ i).map f) := by
  ext s hs
  rw [Measure.map_apply hf hs, Measure.sum_apply _ (hf hs), Measure.sum_apply _ hs]
  congr 1 with i
  exact (Measure.map_apply hf hs).symm

private lemma sfinite_ofReal_smul {α : Type*} [MeasurableSpace α] (c : ℝ) (μ : Measure α)
    [SigmaFinite μ] : SFinite (ENNReal.ofReal c • μ) := by
  have heq : ENNReal.ofReal c • μ = c.toNNReal • μ := by
    ext s hs
    simp
    rfl
  rw [heq]
  infer_instance

private lemma sfinite_bivariateGammaMeasure (kB kE θB θE ρ : ℝ) :
    SFinite (bivariateGammaMeasure kB kE θB θE ρ) := by
  rw [bivariateGammaMeasure_def]
  split_ifs
  · have : ∀ p : ℕ × ℕ, SFinite
        (ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) •
          bivariateGammaComponent kB kE θB θE ρ p.1 p.2) := fun p ↦ by
      rw [bivariateGammaComponent_def]
      exact sfinite_ofReal_smul _ _
    infer_instance
  · rw [map_sum_measure_joint measurable_swap]
    have : ∀ p : ℕ × ℕ, SFinite
        ((ENNReal.ofReal (bivariateGammaWeight kE kB ρ p.1 p.2) •
          bivariateGammaComponent kE kB θE θB ρ p.1 p.2).map Prod.swap) := fun p ↦ by
      rw [bivariateGammaComponent_def, Measure.map_smul _ measurable_swap.aemeasurable,
        Measure.prod_swap]
      exact sfinite_ofReal_smul _ _
    infer_instance

/-- **Double-mixture decomposition of `jointChannelLaw` under `k_B ≤ k_E`** (`sec:jointpdf`):
`jointChannelLaw` equals the `bivariateGammaWeight`-weighted mixture of independent product laws
`singleLinkLaw (i + k_B) m_B β_B κ_B ((1 - ρ) * θ_B) τ_B ×`
`singleLinkLaw (i + j + k_E) m_E β_E κ_E ((1 - ρ) * θ_E) τ_E`. -/
theorem jointChannelLaw_of_le {kB kE : ℝ} (hk : kB ≤ kE)
    (mB mE βB βE κB κE θB θE τB τE ρ : ℝ) :
    jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ =
      Measure.sum fun p : ℕ × ℕ ↦
        ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) •
          ((singleLinkLaw ((p.1 : ℝ) + kB) mB βB κB (condScale ρ θB) τB).prod
            (singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kE) mE βE κE (condScale ρ θE) τE)) := by
  rw [jointChannelLaw_def, jointChannelSourceMeasure_def, bivariateGammaMeasure_of_le hk,
    Measure.prod_sum_left]
  simp_rw [Measure.prod_smul_left]
  rw [map_sum_measure_joint (measurable_channelSNRPairMap βB βE κB κE)]
  congr 1 with p
  rw [Measure.map_smul _ (measurable_channelSNRPairMap βB βE κB κE).aemeasurable,
    bivariateGammaComponent_def, map_channelSNRPairMap_prod]
  rfl

/-- **Link-swap symmetry of `jointChannelLaw`**: swapping `(γ_B, γ_E)` interchanges the link
parameters `(k_B, m_B, β_B, κ_B, θ_B, τ_B)` and `(k_E, m_E, β_E, κ_E, θ_E, τ_E)`. -/
theorem jointChannelLaw_map_swap (kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ) :
    (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ).map Prod.swap =
      jointChannelLaw kE kB mE mB βE βB κE κB θE θB τE τB ρ := by
  let _ := sfinite_bivariateGammaMeasure kB kE θB θE ρ
  rw [jointChannelLaw_def, jointChannelLaw_def, jointChannelSourceMeasure_def,
    jointChannelSourceMeasure_def, Measure.map_map measurable_swap (by fun_prop)]
  have hcomp : Prod.swap ∘ channelSNRPairMap βB βE κB κE =
      channelSNRPairMap βE βB κE κB ∘ Prod.map Prod.swap Prod.swap := by
    ext p <;> rfl
  rw [hcomp, ← Measure.map_map (measurable_channelSNRPairMap βE βB κE κB)
    (measurable_swap.prodMap measurable_swap),
    ← Measure.map_prod_map _ _ measurable_swap measurable_swap,
    bivariateGammaMeasure_map_swap, Measure.prod_swap]

/-- **Double-mixture decomposition under `k_E < k_B`** (`sec:jointpdf`): the joint law is the
coordinate swap of the `k_E ≤ k_B` normalized double mixture. -/
theorem jointChannelLaw_of_gt {kB kE : ℝ} (hk : kE < kB)
    (mB mE βB βE κB κE θB θE τB τE ρ : ℝ) :
    jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ =
      (Measure.sum fun p : ℕ × ℕ ↦
        ENNReal.ofReal (bivariateGammaWeight kE kB ρ p.1 p.2) •
          ((singleLinkLaw ((p.1 : ℝ) + kE) mE βE κE (condScale ρ θE) τE).prod
            (singleLinkLaw ((p.1 : ℝ) + (p.2 : ℝ) + kB) mB βB κB (condScale ρ θB) τB))).map
        Prod.swap := by
  rw [← jointChannelLaw_map_swap kE kB mE mB βE βB κE κB θE θB τE τB ρ,
    jointChannelLaw_of_le hk.le]

/-- **Uncorrelated limit `ρ = 0`**: `jointChannelLaw` reduces to the independent product of the
two single-link laws. -/
theorem jointChannelLaw_zero_rho (kB kE mB mE βB βE κB κE θB θE τB τE : ℝ) :
    jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE 0 =
      (singleLinkLaw kB mB βB κB θB τB).prod (singleLinkLaw kE mE βE κE θE τE) := by
  rw [jointChannelLaw_def, jointChannelSourceMeasure_def, bivariateGammaMeasure_zero_rho,
    map_channelSNRPairMap_prod]
  rfl

/-- **First marginal of `jointChannelLaw`**: for valid parameters, `γ_B` has exact single-link law
`singleLinkLaw k_B m_B β_B κ_B θ_B τ_B`. -/
theorem jointChannelLaw_map_fst {kB kE mE θB θE τE : ℝ} (hkB : 0 < kB) (hkE : 0 < kE)
    (hmE : 0 < mE) (hθB : 0 < θB) (hθE : 0 < θE) (hτE : 0 < τE)
    (mB βB βE κB κE τB : ℝ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ).map Prod.fst =
      singleLinkLaw kB mB βB κB θB τB := by
  let _ := sfinite_bivariateGammaMeasure kB kE θB θE ρ
  let _ := isProbabilityMeasure_gammaMeasure hmE (inv_pos.mpr hτE)
  rw [jointChannelLaw_def, jointChannelSourceMeasure_def,
    Measure.map_map measurable_fst (by fun_prop)]
  have hcomp : Prod.fst ∘ channelSNRPairMap βB βE κB κE =
      (fun q : ℝ × ℝ ↦ q.1 ^ βB⁻¹ * q.2 ^ κB⁻¹) ∘ Prod.map Prod.fst Prod.fst := by
    ext p; rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (measurable_fst.prodMap measurable_fst),
    ← Measure.map_prod_map _ _ measurable_fst measurable_fst,
    bivariateGammaMeasure_map_fst hkB hkE hθB hθE hρ₀ hρ₁,
    Measure.map_fst_prod, measure_univ, one_smul, singleLinkLaw_def]

/-- **Second marginal of `jointChannelLaw`**: for valid parameters, `γ_E` has exact single-link law
`singleLinkLaw k_E m_E β_E κ_E θ_E τ_E`. -/
theorem jointChannelLaw_map_snd {kB kE mB θB θE τB : ℝ} (hkB : 0 < kB) (hkE : 0 < kE)
    (hmB : 0 < mB) (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB)
    (mE βB βE κB κE τE : ℝ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ).map Prod.snd =
      singleLinkLaw kE mE βE κE θE τE := by
  rw [← jointChannelLaw_map_swap kE kB mE mB βE βB κE κB θE θB τE τB ρ,
    Measure.map_map measurable_snd measurable_swap]
  exact jointChannelLaw_map_fst hkE hkB hmB hθE hθB hτB mE βE βB κE κB τE hρ₀ hρ₁

/-! ### Joint Fox-$H$ double-series PDF (`eq:jointgggg`) -/

/-- Joint probability density function `f_{γ_B, γ_E}(x_B, x_E)` in Section 4 (`eq:jointgggg`):
uses the normalized double series of `singleLinkKappa` factors under `k_B ≤ k_E`, and interchanges
the link indices when `k_E < k_B`. -/
def jointGGPDF (kB kE mB mE βB βE κB κE θB θE τB τE ρ xB xE : ℝ) : ℝ :=
  if kB ≤ kE then
    ∑' p : ℕ × ℕ,
      bivariateGammaWeight kB kE ρ p.1 p.2 *
        singleLinkKappa xB ((p.1 : ℝ) + kB) mB βB κB
          (compositeScale (condScale ρ θB) τB βB κB) *
        singleLinkKappa xE ((p.1 : ℝ) + (p.2 : ℝ) + kE) mE βE κE
          (compositeScale (condScale ρ θE) τE βE κE)
  else
    ∑' p : ℕ × ℕ,
      bivariateGammaWeight kE kB ρ p.1 p.2 *
        singleLinkKappa xE ((p.1 : ℝ) + kE) mE βE κE
          (compositeScale (condScale ρ θE) τE βE κE) *
        singleLinkKappa xB ((p.1 : ℝ) + (p.2 : ℝ) + kB) mB βB κB
          (compositeScale (condScale ρ θB) τB βB κB)

/-- Unfolding formula for `jointGGPDF`. -/
theorem jointGGPDF_def (kB kE mB mE βB βE κB κE θB θE τB τE ρ xB xE : ℝ) :
    jointGGPDF kB kE mB mE βB βE κB κE θB θE τB τE ρ xB xE =
      if kB ≤ kE then
        ∑' p : ℕ × ℕ,
          bivariateGammaWeight kB kE ρ p.1 p.2 *
            singleLinkKappa xB ((p.1 : ℝ) + kB) mB βB κB
              (compositeScale (condScale ρ θB) τB βB κB) *
            singleLinkKappa xE ((p.1 : ℝ) + (p.2 : ℝ) + kE) mE βE κE
              (compositeScale (condScale ρ θE) τE βE κE)
      else
        ∑' p : ℕ × ℕ,
          bivariateGammaWeight kE kB ρ p.1 p.2 *
            singleLinkKappa xE ((p.1 : ℝ) + kE) mE βE κE
              (compositeScale (condScale ρ θE) τE βE κE) *
            singleLinkKappa xB ((p.1 : ℝ) + (p.2 : ℝ) + kB) mB βB κB
              (compositeScale (condScale ρ θB) τB βB κB) := rfl

/-- Evaluation of `jointGGPDF` under `k_B ≤ k_E` (`eq:jointgggg`). -/
theorem jointGGPDF_of_le {kB kE : ℝ} (hk : kB ≤ kE)
    (mB mE βB βE κB κE θB θE τB τE ρ xB xE : ℝ) :
    jointGGPDF kB kE mB mE βB βE κB κE θB θE τB τE ρ xB xE =
      ∑' p : ℕ × ℕ,
        bivariateGammaWeight kB kE ρ p.1 p.2 *
          singleLinkKappa xB ((p.1 : ℝ) + kB) mB βB κB
            (compositeScale (condScale ρ θB) τB βB κB) *
          singleLinkKappa xE ((p.1 : ℝ) + (p.2 : ℝ) + kE) mE βE κE
            (compositeScale (condScale ρ θE) τE βE κE) := by
  simp [jointGGPDF_def, hk]

/-- Evaluation of `jointGGPDF` under `k_E < k_B`. -/
theorem jointGGPDF_of_gt {kB kE : ℝ} (hk : kE < kB)
    (mB mE βB βE κB κE θB θE τB τE ρ xB xE : ℝ) :
    jointGGPDF kB kE mB mE βB βE κB κE θB θE τB τE ρ xB xE =
      jointGGPDF kE kB mE mB βE βB κE κB θE θB τE τB ρ xE xB := by
  simp [jointGGPDF_def, not_le.mpr hk, hk.le]

/-- **Coordinate symmetry of `jointGGPDF`** across all parameter regimes (including `k_B = k_E`
since `bivariateGammaWeight k k ρ i j = 0` for `j ≠ 0`). -/
theorem jointGGPDF_comm (kB kE mB mE βB βE κB κE θB θE τB τE ρ xB xE : ℝ) :
    jointGGPDF kB kE mB mE βB βE κB κE θB θE τB τE ρ xB xE =
      jointGGPDF kE kB mE mB βE βB κE κB θE θB τE τB ρ xE xB := by
  rcases lt_trichotomy kB kE with hlt | rfl | hgt
  · exact (jointGGPDF_of_gt hlt _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · rw [jointGGPDF_of_le le_rfl, jointGGPDF_of_le le_rfl]
    refine tsum_congr fun p ↦ ?_
    by_cases hp2 : p.2 = 0
    · simp only [hp2, Nat.cast_zero, add_zero]
      ring
    · simp [bivariateGammaWeight_self_of_ne_zero hp2]
  · exact jointGGPDF_of_gt hgt _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Vanishing of `jointGGPDF` when `x_B ≤ 0`. -/
theorem jointGGPDF_of_nonpos_left {xB : ℝ} (hxB : xB ≤ 0)
    (kB kE mB mE βB βE κB κE θB θE τB τE ρ xE : ℝ) :
    jointGGPDF kB kE mB mE βB βE κB κE θB θE τB τE ρ xB xE = 0 := by
  rw [jointGGPDF_def]
  split_ifs <;> simp [singleLinkKappa_of_nonpos hxB]

/-- Vanishing of `jointGGPDF` when `x_E ≤ 0`. -/
theorem jointGGPDF_of_nonpos_right {xE : ℝ} (hxE : xE ≤ 0)
    (kB kE mB mE βB βE κB κE θB θE τB τE ρ xB : ℝ) :
    jointGGPDF kB kE mB mE βB βE κB κE θB θE τB τE ρ xB xE = 0 := by
  rw [jointGGPDF_comm]
  exact jointGGPDF_of_nonpos_left hxE kE kB mE mB βE βB κE κB θE θB τE τB ρ xB

/-- Summability of the double series defining `jointGGPDF` under `k_B ≤ k_E`, proved via the
uniform $O(z^{-1})$ bound `exists_uniform_bound_singleLinkKappa`. -/
theorem summable_jointGGPDF_term {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hk : kB ≤ kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (xB xE : ℝ) :
    Summable fun p : ℕ × ℕ ↦
      bivariateGammaWeight kB kE ρ p.1 p.2 *
        singleLinkKappa xB ((p.1 : ℝ) + kB) mB βB κB
          (compositeScale (condScale ρ θB) τB βB κB) *
        singleLinkKappa xE ((p.1 : ℝ) + (p.2 : ℝ) + kE) mE βE κE
          (compositeScale (condScale ρ θE) τE βE κE) := by
  by_cases hxB : 0 < xB
  swap
  · simp [singleLinkKappa_of_nonpos (not_lt.mp hxB)]
  by_cases hxE : 0 < xE
  swap
  · simp [singleLinkKappa_of_nonpos (not_lt.mp hxE)]
  obtain ⟨CB, hCB, hbdB⟩ := exists_uniform_bound_singleLinkKappa hmB hκB
  obtain ⟨CE, hCE, hbdE⟩ := exists_uniform_bound_singleLinkKappa hmE hκE
  have hDB : 0 < compositeScale (condScale ρ θB) τB βB κB :=
    compositeScale_pos (condScale_pos hρ₁ hθB) hτB βB κB
  have hDE : 0 < compositeScale (condScale ρ θE) τE βE κE :=
    compositeScale_pos (condScale_pos hρ₁ hθE) hτE βE κE
  have hkE : 0 < kE := hkB.trans_le hk
  have hmaj : Summable fun p : ℕ × ℕ ↦
      bivariateGammaWeight kB kE ρ p.1 p.2 * (CB / xB * (CE / xE)) :=
    (summable_bivariateGammaWeight (kB := kB) (kE := kE) hρ₀ hρ₁).mul_right _
  refine .of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) hmaj
  · have h1 : 0 < (p.1 : ℝ) + kB := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
    have h2 : 0 < (p.1 : ℝ) + (p.2 : ℝ) + kE := by
      linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
    exact mul_nonneg
      (mul_nonneg (bivariateGammaWeight_nonneg hkB.le hk hρ₀ hρ₁.le p.1 p.2)
        (singleLinkKappa_nonneg h1 hmB hβB hκB hDB xB))
      (singleLinkKappa_nonneg h2 hmE hβE hκE hDE xE)
  · have h1 : 0 < (p.1 : ℝ) + kB := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
    have h2 : 0 < (p.1 : ℝ) + (p.2 : ℝ) + kE := by
      linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
    have hbB := hbdB h1 hβB hDB hxB
    have hbE := hbdE h2 hβE hDE hxE
    have hnnW : 0 ≤ bivariateGammaWeight kB kE ρ p.1 p.2 :=
      bivariateGammaWeight_nonneg hkB.le hk hρ₀ hρ₁.le p.1 p.2
    have hnnK : 0 ≤ singleLinkKappa xB ((p.1 : ℝ) + kB) mB βB κB
        (compositeScale (condScale ρ θB) τB βB κB) :=
      singleLinkKappa_nonneg h1 hmB hβB hκB hDB xB
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hbB hbE (singleLinkKappa_nonneg h2 hmE hβE hκE hDE xE)
        (div_nonneg hCB hxB.le))
      hnnW

/-- Iterated double-series formula (`eq:jointgggg`) for `jointGGPDF` when `k_B ≤ k_E`. -/
theorem jointGGPDF_eq_iterated_tsum {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hk : kB ≤ kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (xB xE : ℝ) :
    jointGGPDF kB kE mB mE βB βE κB κE θB θE τB τE ρ xB xE =
      ∑' i : ℕ, ∑' j : ℕ,
        bivariateGammaWeight kB kE ρ i j *
          singleLinkKappa xB ((i : ℝ) + kB) mB βB κB
            (compositeScale (condScale ρ θB) τB βB κB) *
          singleLinkKappa xE ((i : ℝ) + (j : ℝ) + kE) mE βE κE
            (compositeScale (condScale ρ θE) τE βE κE) := by
  rw [jointGGPDF_of_le hk]
  exact (summable_jointGGPDF_term hkB hk hmB hmE hβB hβE hκB hκE hθB hθE hτB hτE
    hρ₀ hρ₁ xB xE).tsum_prod

/-- Nonnegativity of `jointGGPDF` for valid parameters and all `(x_B, x_E)`. -/
theorem jointGGPDF_nonneg {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (xB xE : ℝ) :
    0 ≤ jointGGPDF kB kE mB mE βB βE κB κE θB θE τB τE ρ xB xE := by
  have hDB : 0 < compositeScale (condScale ρ θB) τB βB κB :=
    compositeScale_pos (condScale_pos hρ₁ hθB) hτB βB κB
  have hDE : 0 < compositeScale (condScale ρ θE) τE βE κE :=
    compositeScale_pos (condScale_pos hρ₁ hθE) hτE βE κE
  rcases le_or_gt kB kE with hle | hgt
  · rw [jointGGPDF_of_le hle]
    refine tsum_nonneg fun p ↦ ?_
    have h1 : 0 < (p.1 : ℝ) + kB := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
    have h2 : 0 < (p.1 : ℝ) + (p.2 : ℝ) + kE := by
      linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
    exact mul_nonneg
      (mul_nonneg (bivariateGammaWeight_nonneg hkB.le hle hρ₀ hρ₁.le p.1 p.2)
        (singleLinkKappa_nonneg h1 hmB hβB hκB hDB xB))
      (singleLinkKappa_nonneg h2 hmE hβE hκE hDE xE)
  · rw [jointGGPDF_of_gt hgt, jointGGPDF_of_le hgt.le]
    refine tsum_nonneg fun p ↦ ?_
    have h1 : 0 < (p.1 : ℝ) + kE := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
    have h2 : 0 < (p.1 : ℝ) + (p.2 : ℝ) + kB := by
      linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
    exact mul_nonneg
      (mul_nonneg (bivariateGammaWeight_nonneg hkE.le hgt.le hρ₀ hρ₁.le p.1 p.2)
        (singleLinkKappa_nonneg h1 hmE hβE hκE hDE xE))
      (singleLinkKappa_nonneg h2 hmB hβB hκB hDB xB)

private lemma measurable_real_tsum_prod_nat {α : Type*} [MeasurableSpace α]
    {f : ℕ × ℕ → α → ℝ} (hf : ∀ p : ℕ × ℕ, Measurable (f p)) :
    Measurable fun x : α ↦ ∑' p : ℕ × ℕ, f p x := by
  let e : ℕ ≃ ℕ × ℕ := (Denumerable.eqv (ℕ × ℕ)).symm
  have heq : (fun x : α ↦ ∑' p : ℕ × ℕ, f p x) = fun x : α ↦ ∑' n : ℕ, f (e n) x := by
    ext x
    exact (e.tsum_eq (fun p ↦ f p x)).symm
  rw [heq]
  let g : ℕ → α → ℝ := fun n x ↦ f (e n) x
  have hg : ∀ n : ℕ, Measurable (g n) := fun n ↦ hf (e n)
  let A : Set α := {x : α | Summable fun n : ℕ ↦ |g n x|}
  have hA_eq : A = ⋃ M : ℕ, ⋂ N : ℕ, {x : α | ∑ n ∈ Finset.range N, |g n x| ≤ (M : ℝ)} := by
    ext x
    simp only [A, mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hsum
      obtain ⟨M, hM⟩ := exists_nat_ge (∑' n : ℕ, |g n x|)
      refine ⟨M, fun N ↦ ?_⟩
      exact (hsum.sum_le_tsum (Finset.range N) (fun _ _ ↦ abs_nonneg _)).trans hM
    · rintro ⟨M, hM⟩
      exact summable_of_sum_range_le (fun _ ↦ abs_nonneg _) hM
  have hA_meas : MeasurableSet A := by
    rw [hA_eq]
    refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun N ↦ ?_
    refine measurableSet_le ?_ measurable_const
    exact Finset.measurable_fun_sum _ fun n _ ↦ continuous_abs.measurable.comp (hg n)
  let S : ℕ → α → ℝ := fun N ↦ A.indicator (fun x ↦ ∑ n ∈ Finset.range N, g n x)
  have hS_meas : ∀ N : ℕ, Measurable (S N) := fun N ↦
    (Finset.measurable_fun_sum _ fun n _ ↦ hg n).indicator hA_meas
  refine measurable_of_tendsto_metrizable' Filter.atTop hS_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hx : x ∈ A
  · have hsum_x : Summable (fun n : ℕ ↦ g n x) := summable_abs_iff.mp hx
    simpa [S, hx] using hsum_x.hasSum.tendsto_sum_nat
  · have hnsum : ¬ Summable (fun n : ℕ ↦ g n x) := fun h ↦ hx (summable_abs_iff.mpr h)
    rw [tsum_eq_zero_of_not_summable hnsum]
    simp [S, hx]

/-- Joint measurability of `jointGGPDF` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_jointGGPDF (kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ) :
    Measurable fun x : ℝ × ℝ ↦ jointGGPDF kB kE mB mE βB βE κB κE θB θE τB τE ρ x.1 x.2 := by
  unfold jointGGPDF
  split_ifs
  · refine measurable_real_tsum_prod_nat fun p ↦ ?_
    exact (measurable_const.mul ((measurable_singleLinkKappa _ _ _ _ _).comp measurable_fst)).mul
      ((measurable_singleLinkKappa _ _ _ _ _).comp measurable_snd)
  · refine measurable_real_tsum_prod_nat fun p ↦ ?_
    exact (measurable_const.mul ((measurable_singleLinkKappa _ _ _ _ _).comp measurable_snd)).mul
      ((measurable_singleLinkKappa _ _ _ _ _).comp measurable_fst)

/-- **Joint composite GG/GG density (`sec:jointpdf`, `eq:jointgggg`)**: for valid channel
parameters, `jointChannelLaw` is absolutely continuous with respect to two-dimensional Lebesgue
measure `volume.prod volume` with density `jointGGPDF`. -/
theorem jointChannelLaw_eq_withDensity {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ =
      (volume.prod volume).withDensity fun x : ℝ × ℝ ↦
        ENNReal.ofReal (jointGGPDF kB kE mB mE βB βE κB κE θB θE τB τE ρ x.1 x.2) := by
  have hle_case : ∀ {aB aE nB nE bB bE cB cE tB tE sB sE : ℝ},
      0 < aB → aB ≤ aE → 0 < nB → 0 < nE → 0 < bB → 0 < bE →
      0 < cB → 0 < cE → 0 < tB → 0 < tE → 0 < sB → 0 < sE →
      jointChannelLaw aB aE nB nE bB bE cB cE tB tE sB sE ρ =
        (volume.prod volume).withDensity fun x : ℝ × ℝ ↦
          ENNReal.ofReal (jointGGPDF aB aE nB nE bB bE cB cE tB tE sB sE ρ x.1 x.2) := by
    intro aB aE nB nE bB bE cB cE tB tE sB sE haB ha hnB hnE hbB hbE hcB hcE htB htE
      hsB hsE
    have haE : 0 < aE := haB.trans_le ha
    have hΘB : 0 < condScale ρ tB := condScale_pos hρ₁ htB
    have hΘE : 0 < condScale ρ tE := condScale_pos hρ₁ htE
    have hDB : 0 < compositeScale (condScale ρ tB) sB bB cB :=
      compositeScale_pos hΘB hsB bB cB
    have hDE : 0 < compositeScale (condScale ρ tE) sE bE cE :=
      compositeScale_pos hΘE hsE bE cE
    let w : ℕ × ℕ → ℝ := fun p ↦ bivariateGammaWeight aB aE ρ p.1 p.2
    let fB : ℕ → ℝ → ℝ := fun i x ↦
      singleLinkKappa x ((i : ℝ) + aB) nB bB cB (compositeScale (condScale ρ tB) sB bB cB)
    let fE : ℕ × ℕ → ℝ → ℝ := fun p x ↦
      singleLinkKappa x ((p.1 : ℝ) + (p.2 : ℝ) + aE) nE bE cE
        (compositeScale (condScale ρ tE) sE bE cE)
    let term : ℕ × ℕ → ℝ × ℝ → ℝ≥0∞ := fun p x ↦
      ENNReal.ofReal (w p * fB p.1 x.1 * fE p x.2)
    have hw_nn : ∀ p : ℕ × ℕ, 0 ≤ w p := fun p ↦
      bivariateGammaWeight_nonneg haB.le ha hρ₀ hρ₁.le p.1 p.2
    have hfB_nn : ∀ i x, 0 ≤ fB i x := fun i x ↦
      singleLinkKappa_nonneg (by positivity) hnB hbB hcB hDB x
    have hfE_nn : ∀ p x, 0 ≤ fE p x := fun p x ↦
      singleLinkKappa_nonneg (by positivity) hnE hbE hcE hDE x
    have hterm_meas : ∀ p : ℕ × ℕ, Measurable (term p) := fun p ↦
      ((measurable_const.mul ((measurable_singleLinkKappa _ _ _ _ _).comp measurable_fst)).mul
        ((measurable_singleLinkKappa _ _ _ _ _).comp measurable_snd)).ennreal_ofReal
    have hsum_eq : (fun x : ℝ × ℝ ↦
        ENNReal.ofReal (jointGGPDF aB aE nB nE bB bE cB cE tB tE sB sE ρ x.1 x.2)) =
        ∑' p : ℕ × ℕ, term p := by
      ext x
      rw [jointGGPDF_of_le ha]
      have htsum : ENNReal.ofReal (∑' p : ℕ × ℕ, w p * fB p.1 x.1 * fE p x.2) =
          ∑' p : ℕ × ℕ, term p x :=
        ENNReal.ofReal_tsum_of_nonneg
          (fun p ↦ mul_nonneg (mul_nonneg (hw_nn p) (hfB_nn p.1 x.1)) (hfE_nn p x.2))
          (summable_jointGGPDF_term haB ha hnB hnE hbB hbE hcB hcE htB htE hsB hsE
            hρ₀ hρ₁ x.1 x.2)
      rw [htsum]
      exact ENNReal.tsum_apply.symm
    rw [hsum_eq, withDensity_tsum hterm_meas, jointChannelLaw_of_le ha]
    congr 1 with p
    have hterm_prod : term p =
        (ENNReal.ofReal (w p)) •
          fun x : ℝ × ℝ ↦ ENNReal.ofReal (fB p.1 x.1) * ENNReal.ofReal (fE p x.2) := by
      ext x
      dsimp only [term, Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc, ENNReal.ofReal_mul (hw_nn p),
        ENNReal.ofReal_mul (hfB_nn p.1 x.1)]
    have hdens_meas : Measurable
        (fun x : ℝ × ℝ ↦ ENNReal.ofReal (fB p.1 x.1) * ENNReal.ofReal (fE p x.2)) :=
      ((measurable_singleLinkKappa _ _ _ _ _).comp measurable_fst).ennreal_ofReal.mul
        ((measurable_singleLinkKappa _ _ _ _ _).comp measurable_snd).ennreal_ofReal
    rw [hterm_prod, withDensity_smul _ hdens_meas,
      ← prod_withDensity (measurable_singleLinkKappa _ _ _ _ _).ennreal_ofReal
        (measurable_singleLinkKappa _ _ _ _ _).ennreal_ofReal,
      ← singleLinkLaw_eq_withDensity (by positivity) hnB hbB hcB hΘB hsB,
      ← singleLinkLaw_eq_withDensity (by positivity) hnE hbE hcE hΘE hsE]
  rcases le_or_gt kB kE with hle | hgt
  · exact hle_case hkB hle hmB hmE hβB hβE hκB hκE hθB hθE hτB hτE
  · have hswap := hle_case hkE hgt.le hmE hmB hβE hβB hκE hκB hθE hθB hτE hτB
    rw [← jointChannelLaw_map_swap kE kB mE mB βE βB κE κB θE θB τE τB ρ, hswap]
    have heq_dens :
        (fun x : ℝ × ℝ ↦
          ENNReal.ofReal (jointGGPDF kB kE mB mE βB βE κB κE θB θE τB τE ρ x.1 x.2)) =
          (fun x : ℝ × ℝ ↦
            ENNReal.ofReal (jointGGPDF kE kB mE mB βE βB κE κB θE θB τE τB ρ x.2 x.1)) := by
      ext x
      rw [jointGGPDF_comm]
    rw [heq_dens]
    have hmap_wd :
        ((volume.prod volume).withDensity fun x : ℝ × ℝ ↦
          ENNReal.ofReal (jointGGPDF kE kB mE mB βE βB κE κB θE θB τE τB ρ x.1 x.2)).map
            Prod.swap =
          (volume.prod volume).withDensity fun x : ℝ × ℝ ↦
            ENNReal.ofReal (jointGGPDF kE kB mE mB βE βB κE κB θE θB τE τB ρ x.2 x.1) := by
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply measurable_swap hs, withDensity_apply _ (measurable_swap hs),
        withDensity_apply _ hs, ← lintegral_indicator (measurable_swap hs),
        ← lintegral_indicator hs]
      have hsub : (volume.prod volume : Measure (ℝ × ℝ)) =
          (volume.prod volume : Measure (ℝ × ℝ)).map Prod.swap :=
        Measure.prod_swap.symm
      conv_rhs => rw [hsub, lintegral_map (Measurable.indicator (by fun_prop) hs) measurable_swap]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x.swap ∈ s <;> simp [hx]
    exact hmap_wd

/-- Global Lebesgue integrability of `jointGGPDF` on `ℝ × ℝ`. -/
theorem integrable_jointGGPDF {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Integrable (fun x : ℝ × ℝ ↦ jointGGPDF kB kE mB mE βB βE κB κE θB θE τB τE ρ x.1 x.2)
      (volume.prod volume) := by
  let _ := isProbabilityMeasure_jointChannelLaw (βB := βB) (βE := βE) (κB := κB) (κE := κE)
    hkB hkE hmB hmE hθB hθE hτB hτE hρ₀ hρ₁
  exact integrable_of_eq_withDensity
    (jointChannelLaw_eq_withDensity hkB hkE hmB hmE hβB hβE hκB hκE hθB hθE hτB hτE hρ₀ hρ₁)
    (measurable_jointGGPDF _ _ _ _ _ _ _ _ _ _ _ _ _).aemeasurable
    (.of_forall fun x ↦
      jointGGPDF_nonneg hkB hkE hmB hmE hβB hβE hκB hκE hθB hθE hτB hτE hρ₀ hρ₁ x.1 x.2)

/-- Unit normalization of `jointGGPDF` over `ℝ × ℝ`. -/
theorem integral_jointGGPDF_eq_one {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (∫ x : ℝ × ℝ, jointGGPDF kB kE mB mE βB βE κB κE θB θE τB τE ρ x.1 x.2
      ∂(volume.prod volume)) = 1 := by
  let _ := isProbabilityMeasure_jointChannelLaw (βB := βB) (βE := βE) (κB := κB) (κE := κE)
    hkB hkE hmB hmE hθB hθE hτB hτE hρ₀ hρ₁
  have h1 : (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ).real univ =
      ∫ x : ℝ × ℝ in univ, jointGGPDF kB kE mB mE βB βE κB κE θB θE τB τE ρ x.1 x.2
        ∂(volume.prod volume) := by
    rw [jointChannelLaw_eq_withDensity hkB hkE hmB hmE hβB hβE hκB hκE hθB hθE hτB hτE hρ₀ hρ₁,
      measureReal_def, withDensity_apply _ MeasurableSet.univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_jointGGPDF hkB hkE hmB hmE hβB hβE hκB hκE hθB hθE hτB hτE hρ₀ hρ₁).integrableOn
        (.of_forall fun x ↦
          jointGGPDF_nonneg hkB hkE hmB hmE hβB hβE hκB hκE hθB hθE hτB hτE hρ₀ hρ₁ x.1 x.2),
      ENNReal.toReal_ofReal (setIntegral_nonneg MeasurableSet.univ fun x _ ↦
        jointGGPDF_nonneg hkB hkE hmB hmE hβB hβE hκB hκE hθB hθE hτB hτE hρ₀ hρ₁ x.1 x.2)]
  rw [setIntegral_univ, measureReal_def, measure_univ, ENNReal.toReal_one] at h1
  exact h1.symm

/-- Any SNR pair `(γ_B, γ_E)` distributed as `jointChannelLaw` admits a bivariate Lebesgue PDF. -/
theorem hasPDF_of_hasLaw_jointChannelLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ × ℝ} {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hZ : HasLaw Z (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ) P) :
    HasPDF Z P (volume.prod volume) := by
  rw [jointChannelLaw_eq_withDensity hkB hkE hmB hmE hβB hβE hκB hκE hθB hθE hτB hτE hρ₀ hρ₁]
    at hZ
  exact hasPDF_of_hasLaw_withDensity
    (measurable_jointGGPDF _ _ _ _ _ _ _ _ _ _ _ _ _).ennreal_ofReal.aemeasurable hZ

/-- The bivariate Lebesgue `pdf` of `(γ_B, γ_E)` distributed as `jointChannelLaw` agrees almost
everywhere with `ENNReal.ofReal (jointGGPDF ...)`. -/
theorem pdf_eq_jointGGPDF_of_hasLaw_jointChannelLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ × ℝ} {kB kE mB mE βB βE κB κE θB θE τB τE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hβE : 0 < βE) (hκB : 0 < κB) (hκE : 0 < κE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hτB : 0 < τB) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hZ : HasLaw Z (jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ) P) :
    pdf Z P (volume.prod volume) =ᵐ[volume.prod volume]
      fun x : ℝ × ℝ ↦
        ENNReal.ofReal (jointGGPDF kB kE mB mE βB βE κB κE θB θE τB τE ρ x.1 x.2) := by
  rw [jointChannelLaw_eq_withDensity hkB hkE hmB hmE hβB hβE hκB hκE hθB hθE hτB hτE hρ₀ hρ₁]
    at hZ
  exact pdf_eq_of_hasLaw_withDensity
    (measurable_jointGGPDF _ _ _ _ _ _ _ _ _ _ _ _ _).ennreal_ofReal.aemeasurable hZ

/-! ### Special cases (Nakagami-$m$/GG, Nakagami-$m$/Gamma) and average SNR verification -/

/-- Nakagami-$m$/GG specialization (`κ_B = κ_E = 1` with `τ_ℓ = tauOfMean m_ℓ 1 1`): both
marginals of `jointChannelLaw` specialize to `singleLinkLaw k_ℓ m_ℓ β_ℓ 1 θ_ℓ (tauOfMean m_ℓ 1 1)`
and the small-scale laws reduce to `Gamma(m_ℓ, m_ℓ)` (`sec:sysmo`, `sec:slpdf`). -/
theorem jointChannelLaw_nakagami_gg {kB kE mB mE βB βE θB θE ρ : ℝ}
    (hmB : 0 < mB) (hmE : 0 < mE) :
    jointChannelLaw kB kE mB mE βB βE 1 1 θB θE (tauOfMean mB 1 1) (tauOfMean mE 1 1) ρ =
      ((bivariateGammaMeasure kB kE θB θE ρ).prod
        ((gammaMeasure mB mB).prod (gammaMeasure mE mE))).map
          (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.1 ^ βB⁻¹ * p.2.1, p.1.2 ^ βE⁻¹ * p.2.2)) := by
  rw [jointChannelLaw_def, jointChannelSourceMeasure_def, tauOfMean_one hmB 1,
    tauOfMean_one hmE 1, one_div, inv_inv, one_div, inv_inv]
  congr 1 with p <;> simp [channelSNRPairMap_def]

/-- Nakagami-$m$/Gamma specialization (`κ_B = κ_E = β_B = β_E = 1` with `τ_ℓ = tauOfMean m_ℓ 1 1`):
instantaneous SNRs are products of correlated Gamma shadowing and independent Gamma small-scale
powers (`sec:sysmo`). -/
theorem jointChannelLaw_nakagami_gamma {kB kE mB mE θB θE ρ : ℝ}
    (hmB : 0 < mB) (hmE : 0 < mE) :
    jointChannelLaw kB kE mB mE 1 1 1 1 θB θE (tauOfMean mB 1 1) (tauOfMean mE 1 1) ρ =
      ((bivariateGammaMeasure kB kE θB θE ρ).prod
        ((gammaMeasure mB mB).prod (gammaMeasure mE mE))).map
          (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.1 * p.2.1, p.1.2 * p.2.2)) := by
  rw [jointChannelLaw_nakagami_gg hmB hmE]
  congr 1 with p <;> simp

/-- Mean-SNR consistency for the legitimate link under `jointChannelLaw` when `θ_B` and `τ_B` are
calibrated via `thetaOfSNR` and `tauOfMean` (`eq:tautomean`, `eq:theta_from_snr`). -/
theorem integral_fst_jointChannelLaw_of_snr {γBarB kB kE mB mE βB βE κB κE θE τE ρ : ℝ}
    (hγB : 0 < γBarB) (hkB : 0 < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβB : 0 < βB) (hκB : 0 < κB) (hθE : 0 < θE) (hτE : 0 < τE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (∫ x : ℝ × ℝ, x.1 ∂jointChannelLaw kB kE mB mE βB βE κB κE
        (thetaOfSNR γBarB 1 1 kB βB) θE (tauOfMean mB κB 1) τE ρ) = γBarB := by
  let θB := thetaOfSNR γBarB 1 1 kB βB
  let τB := tauOfMean mB κB 1
  have hθB : 0 < θB := thetaOfSNR_pos hγB zero_lt_one zero_lt_one hkB hβB
  have hτB : 0 < τB := tauOfMean_pos hmB hκB zero_lt_one
  have hmap : (∫ x : ℝ × ℝ, x.1 ∂jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ) =
      ∫ y : ℝ, y ∂singleLinkLaw kB mB βB κB θB τB := by
    rw [← jointChannelLaw_map_fst hkB hkE hmE hθB hθE hτE mB βB βE κB κE τB hρ₀ hρ₁]
    exact (integral_map (f := (id : ℝ → ℝ)) measurable_fst.aemeasurable
      aestronglyMeasurable_id).symm
  rw [hmap, singleLinkLaw_eq_prod_mul hkB hmB hβB.ne' hκB.ne' hθB hτB]
  change (∫ y : ℝ, (id : ℝ → ℝ) y
      ∂((generalizedGammaMeasure kB βB (θB ^ βB⁻¹)).prod
        (generalizedGammaMeasure mB κB (τB ^ κB⁻¹))).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) = γBarB
  rw [integral_map (by fun_prop) aestronglyMeasurable_id]
  have heq : (fun p : ℝ × ℝ ↦ (id : ℝ → ℝ) (p.1 * p.2)) =
      fun p : ℝ × ℝ ↦ 1 * p.1 * p.2 := by
    ext p; simp [id_eq]
  rw [heq, integral_singleLink_eq_averageSNR hkB hβB hθB hmB hκB zero_lt_one,
    averageSNR_thetaOfSNR hγB.le zero_lt_one zero_lt_one hkB hβB]

/-- Mean-SNR consistency for the eavesdropping link under `jointChannelLaw` when `θ_E` and `τ_E`
are calibrated via `thetaOfSNR` and `tauOfMean` (`eq:tautomean`, `eq:theta_from_snr`). -/
theorem integral_snd_jointChannelLaw_of_snr {γBarE kB kE mB mE βB βE κB κE θB τB ρ : ℝ}
    (hγE : 0 < γBarE) (hkB : 0 < kB) (hkE : 0 < kE) (hmB : 0 < mB) (hmE : 0 < mE)
    (hβE : 0 < βE) (hκE : 0 < κE) (hθB : 0 < θB) (hτB : 0 < τB)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (∫ x : ℝ × ℝ, x.2 ∂jointChannelLaw kB kE mB mE βB βE κB κE
        θB (thetaOfSNR γBarE 1 1 kE βE) τB (tauOfMean mE κE 1) ρ) = γBarE := by
  let θE := thetaOfSNR γBarE 1 1 kE βE
  let τE := tauOfMean mE κE 1
  have hθE : 0 < θE := thetaOfSNR_pos hγE zero_lt_one zero_lt_one hkE hβE
  have hτE : 0 < τE := tauOfMean_pos hmE hκE zero_lt_one
  have hmap : (∫ x : ℝ × ℝ, x.2 ∂jointChannelLaw kB kE mB mE βB βE κB κE θB θE τB τE ρ) =
      ∫ y : ℝ, y ∂singleLinkLaw kE mE βE κE θE τE := by
    rw [← jointChannelLaw_map_snd hkB hkE hmB hθB hθE hτB mE βB βE κB κE τE hρ₀ hρ₁]
    exact (integral_map (f := (id : ℝ → ℝ)) measurable_snd.aemeasurable
      aestronglyMeasurable_id).symm
  rw [hmap, singleLinkLaw_eq_prod_mul hkE hmE hβE.ne' hκE.ne' hθE hτE]
  change (∫ y : ℝ, (id : ℝ → ℝ) y
      ∂((generalizedGammaMeasure kE βE (θE ^ βE⁻¹)).prod
        (generalizedGammaMeasure mE κE (τE ^ κE⁻¹))).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) = γBarE
  rw [integral_map (by fun_prop) aestronglyMeasurable_id]
  have heq : (fun p : ℝ × ℝ ↦ (id : ℝ → ℝ) (p.1 * p.2)) =
      fun p : ℝ × ℝ ↦ 1 * p.1 * p.2 := by
    ext p; simp [id_eq]
  rw [heq, integral_singleLink_eq_averageSNR hkE hβE hθE hmE hκE zero_lt_one,
    averageSNR_thetaOfSNR hγE.le zero_lt_one zero_lt_one hkE hβE]

end Papers.arxiv_2608_29414
