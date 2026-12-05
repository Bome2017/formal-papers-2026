module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2609_08794.Defs
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Invariant Measures, Power-Series Simple-Pole Asymptotics, and Kernel Uniqueness

Establishes the invariant probability measure of the Doob $h$-transform reduced transition kernel
constructed from a left eigenfunction, extracts the sharp coefficient asymptotics of a real power
series with a dominant simple pole on its disk of convergence, and proves uniqueness of invariant
probability measures for Markov kernels that are absolutely continuous with respect to a
$\sigma$-finite reference measure and possess a strictly positive resolvent.

## Main declarations

- `doobInvariantMeasureOn`, `doobInvariantMeasure`: normalized invariant measure
  $\pi(\mathrm{d}x) = \frac{h(x)\tilde{h}(x)}{I}\phi_\xi(x)\,\mathrm{d}x$ on a measurable
  state space $\Omega \subseteq \mathbb{R}$ and on $\mathbb{R}$.
- `isProbabilityMeasure_doobInvariantMeasureOn`, `isProbabilityMeasure_doobInvariantMeasure`:
  probability-measure normalization of `doobInvariantMeasureOn` and `doobInvariantMeasure`.
- `invariant_doob_of_left_eigenfunction`, `invariant_doob_of_left_eigenfunction_univ`:
  invariance of `doobInvariantMeasureOn` and `doobInvariantMeasure` for the Doob $h$-transform
  reduced kernel from a nonnegative left eigenfunction.
- `tendsto_mul_pow_of_powerSeries_simple_pole`, `tendsto_mul_pow_of_tsum_simple_pole`,
  `tendsto_real_mul_pow_of_powerSeries_simple_pole`,
  `tendsto_real_div_of_powerSeries_simple_pole`, `isEquivalent_of_powerSeries_simple_pole`,
  `isEquivalent_real_of_powerSeries_simple_pole`,
  `tendsto_real_mul_pow_of_shifted_powerSeries_simple_pole`,
  `isEquivalent_real_of_shifted_powerSeries_simple_pole`:
  coefficient asymptotics for power series with a dominant simple pole $f(z) / (z_0 - z)$.
- `unique_invariant_of_absolutelyContinuous_and_pos_resolvent`,
  `unique_invariant_of_pow_pos_density`, `unique_invariant_of_eventually_pos_density`:
  uniqueness of invariant probability measures for positive-resolvent Markov kernels.

## Source correspondence

Corresponds to the second half of Section 2.1 (`\label{invariant_distribution_limiting_process}`
and `\label{asymptotic_powerseries}`) together with the irreducibility uniqueness principle used
in Sections 3.4 and 4.3 of `arXiv:2609.08794`.

-/

public section

namespace Papers.arxiv_2609_08794

open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped ENNReal Topology

/-! ### Invariant distribution of the Doob $h$-transform reduced kernel -/

/-- The normalized product measure
$\pi(\mathrm{d}x) = \frac{h(x)\tilde{h}(x)}{I}\phi_\xi(x)\,\mathrm{d}x$ on a state space
$\Omega \subseteq \mathbb{R}$, where $I = \int_\Omega h(x)\tilde{h}(x)\phi_\xi(x)\,\mathrm{d}x$. -/
noncomputable def doobInvariantMeasureOn (Ω : Set ℝ) (ξ : ℝ) (h htilde : ℝ → ℝ) : Measure Ω :=
  ((volume.restrict Ω).withDensity
    (fun x ↦ ENNReal.ofReal
      (h x * htilde x / (∫ t in Ω, h t * htilde t * laplaceDensity ξ t) *
        laplaceDensity ξ x))).comap Subtype.val

/-- Definitional unfolding of `doobInvariantMeasureOn`. -/
lemma doobInvariantMeasureOn_def (Ω : Set ℝ) (ξ : ℝ) (h htilde : ℝ → ℝ) :
    doobInvariantMeasureOn Ω ξ h htilde =
      ((volume.restrict Ω).withDensity
        (fun x ↦ ENNReal.ofReal
          (h x * htilde x / (∫ t in Ω, h t * htilde t * laplaceDensity ξ t) *
            laplaceDensity ξ x))).comap Subtype.val := by
  unfold doobInvariantMeasureOn; rfl

/-- Evaluation of `doobInvariantMeasureOn` on a measurable subset of $\Omega$. -/
lemma doobInvariantMeasureOn_apply {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (ξ : ℝ)
    (h htilde : ℝ → ℝ) {s : Set Ω} (hs : MeasurableSet s) :
    doobInvariantMeasureOn Ω ξ h htilde s =
      ∫⁻ x in Subtype.val '' s,
        ENNReal.ofReal
          (h x * htilde x / (∫ t in Ω, h t * htilde t * laplaceDensity ξ t) *
            laplaceDensity ξ x) := by
  have hemb : MeasurableEmbedding (Subtype.val : Ω → ℝ) := MeasurableEmbedding.subtype_coe hΩ
  have himg : MeasurableSet (Subtype.val '' s) := hemb.measurableSet_image.mpr hs
  have hsub : Subtype.val '' s ⊆ Ω := Subtype.coe_image_subset Ω s
  rw [doobInvariantMeasureOn_def,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ hemb.measurableSet_image.mpr ht) _ hs,
    withDensity_apply _ himg, Measure.restrict_restrict_of_subset hsub]

/-- Pushforward of `doobInvariantMeasureOn` to $\mathbb{R}$ via `Subtype.val`. -/
lemma doobInvariantMeasureOn_map_val {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (ξ : ℝ)
    (h htilde : ℝ → ℝ) :
    (doobInvariantMeasureOn Ω ξ h htilde).map Subtype.val =
      (volume.restrict Ω).withDensity
        (fun x ↦ ENNReal.ofReal
          (h x * htilde x / (∫ t in Ω, h t * htilde t * laplaceDensity ξ t) *
            laplaceDensity ξ x)) := by
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,
    doobInvariantMeasureOn_apply hΩ ξ h htilde (measurable_subtype_coe hs),
    withDensity_apply _ hs, Measure.restrict_restrict hs]
  have himg : Subtype.val '' ((Subtype.val : Ω → ℝ) ⁻¹' s) = s ∩ Ω := by
    ext x
    simp only [mem_image, mem_preimage, mem_inter_iff, Subtype.exists, exists_and_right,
      exists_eq_right]
    tauto
  rw [himg]

/-- The normalized product measure
$\pi(\mathrm{d}x) = \frac{h(x)\tilde{h}(x)}{I}\phi_\xi(x)\,\mathrm{d}x$ on $\mathbb{R}$,
where $I = \int_{\mathbb{R}} h(x)\tilde{h}(x)\phi_\xi(x)\,\mathrm{d}x$. -/
noncomputable def doobInvariantMeasure (ξ : ℝ) (h htilde : ℝ → ℝ) : Measure ℝ :=
  (doobInvariantMeasureOn univ ξ h htilde).map Subtype.val

/-- Definitional unfolding of `doobInvariantMeasure`. -/
lemma doobInvariantMeasure_def (ξ : ℝ) (h htilde : ℝ → ℝ) :
    doobInvariantMeasure ξ h htilde =
      (doobInvariantMeasureOn univ ξ h htilde).map Subtype.val := by
  unfold doobInvariantMeasure; rfl

/-- Density representation of `doobInvariantMeasure` with respect to Lebesgue measure on
$\mathbb{R}$. -/
lemma doobInvariantMeasure_eq_withDensity (ξ : ℝ) (h htilde : ℝ → ℝ) :
    doobInvariantMeasure ξ h htilde =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal
          (h x * htilde x / (∫ t, h t * htilde t * laplaceDensity ξ t) *
            laplaceDensity ξ x)) := by
  rw [doobInvariantMeasure_def, doobInvariantMeasureOn_map_val MeasurableSet.univ,
    Measure.restrict_univ]

/-- The measure `doobInvariantMeasureOn` is a probability measure whenever $h \tilde{h} \phi_\xi$
is nonnegative, integrable on $\Omega$, and has strictly positive integral. -/
theorem isProbabilityMeasure_doobInvariantMeasureOn {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    {ξ : ℝ} {h htilde : ℝ → ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hh_nonneg : ∀ x ∈ Ω, 0 ≤ h x) (hht_nonneg : ∀ x ∈ Ω, 0 ≤ htilde x)
    (hI_int : IntegrableOn (fun x ↦ h x * htilde x * laplaceDensity ξ x) Ω volume)
    (hI_pos : 0 < ∫ x in Ω, h x * htilde x * laplaceDensity ξ x) :
    IsProbabilityMeasure (doobInvariantMeasureOn Ω ξ h htilde) := by
  refine ⟨?_⟩
  let I : ℝ := ∫ t in Ω, h t * htilde t * laplaceDensity ξ t
  have hI_pos' : 0 < I := hI_pos
  rw [doobInvariantMeasureOn_apply hΩ ξ h htilde MeasurableSet.univ, Subtype.coe_image_univ]
  have hcongr :
      (∫⁻ x in Ω, ENNReal.ofReal (h x * htilde x / I * laplaceDensity ξ x)) =
        ∫⁻ x in Ω, ENNReal.ofReal I⁻¹ *
          ENNReal.ofReal (h x * htilde x * laplaceDensity ξ x) := by
    refine setLIntegral_congr_fun hΩ fun x hx ↦ ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hI_pos'.le)]
    congr 1
    ring
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hnn : 0 ≤ᵐ[volume.restrict Ω] fun x ↦ h x * htilde x * laplaceDensity ξ x := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact mul_nonneg (mul_nonneg (hh_nonneg x hx) (hht_nonneg x hx))
      (laplaceDensity_nonneg hξ0 hξ1 x)
  rw [← ofReal_integral_eq_lintegral_ofReal hI_int hnn,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hI_pos'.le), inv_mul_cancel₀ hI_pos'.ne',
    ENNReal.ofReal_one]

/-- The measure `doobInvariantMeasure` is a probability measure on $\mathbb{R}$ whenever
$h \tilde{h} \phi_\xi$ is nonnegative, integrable, and has strictly positive integral. -/
theorem isProbabilityMeasure_doobInvariantMeasure {ξ : ℝ} {h htilde : ℝ → ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hh_nonneg : ∀ x, 0 ≤ h x) (hht_nonneg : ∀ x, 0 ≤ htilde x)
    (hI_int : Integrable (fun x ↦ h x * htilde x * laplaceDensity ξ x) volume)
    (hI_pos : 0 < ∫ x, h x * htilde x * laplaceDensity ξ x) :
    IsProbabilityMeasure (doobInvariantMeasure ξ h htilde) := by
  have hprob : IsProbabilityMeasure (doobInvariantMeasureOn univ ξ h htilde) :=
    isProbabilityMeasure_doobInvariantMeasureOn MeasurableSet.univ hξ0 hξ1
      (fun x _ ↦ hh_nonneg x) (fun x _ ↦ hht_nonneg x)
      (integrableOn_univ.mpr hI_int) (by simpa [setIntegral_univ] using hI_pos)
  rw [doobInvariantMeasure_def]
  exact ⟨by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- If $\tilde{h}$ is a nonnegative measurable left eigenfunction on $\Omega$ for eigenvalue
$\lambda > 0$ and $0 < \int_\Omega h(x)\tilde{h}(x)\phi_\xi(x)\,\mathrm{d}x < \infty$, then
`doobInvariantMeasureOn Ω ξ h htilde` is an invariant probability measure for the reduced Doob
$h$-transform kernel `reducedLimKernelOn Ω hΩ θ ξ h lam`. -/
theorem invariant_doob_of_left_eigenfunction {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    {θ ξ lam : ℝ} {h htilde : ℝ → ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hlam : 0 < lam)
    (hh_meas : Measurable h) (hh_pos : ∀ x ∈ Ω, 0 < h x)
    (hht_meas : Measurable htilde) (hht_nonneg : ∀ x ∈ Ω, 0 ≤ htilde x)
    (hleft : IsLeftEigenfunctionOn Ω θ ξ lam htilde)
    (hleft_int : ∀ y ∈ Ω,
      IntegrableOn (fun x ↦ htilde x * laplaceDensity ξ x) (Ω ∩ {x : ℝ | θ * x < y}) volume)
    (hI_int : IntegrableOn (fun x ↦ h x * htilde x * laplaceDensity ξ x) Ω volume)
    (hI_pos : 0 < ∫ x in Ω, h x * htilde x * laplaceDensity ξ x) :
    IsProbabilityMeasure (doobInvariantMeasureOn Ω ξ h htilde) ∧
      (reducedLimKernelOn Ω hΩ θ ξ h lam).Invariant (doobInvariantMeasureOn Ω ξ h htilde) := by
  have hprob : IsProbabilityMeasure (doobInvariantMeasureOn Ω ξ h htilde) :=
    isProbabilityMeasure_doobInvariantMeasureOn hΩ hξ0 hξ1
      (fun x hx ↦ (hh_pos x hx).le) hht_nonneg hI_int hI_pos
  refine ⟨hprob, ?_⟩
  let I : ℝ := ∫ t in Ω, h t * htilde t * laplaceDensity ξ t
  have hI_pos' : 0 < I := hI_pos
  let ρ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (h x * htilde x / I * laplaceDensity ξ x)
  have hρ_meas : Measurable ρ :=
    (((hh_meas.mul hht_meas).div_const I).mul (measurable_laplaceDensity ξ)).ennreal_ofReal
  ext B hB
  have hemb : MeasurableEmbedding (Subtype.val : Ω → ℝ) := MeasurableEmbedding.subtype_coe hΩ
  let B' : Set ℝ := Subtype.val '' B
  have hB' : MeasurableSet B' := hemb.measurableSet_image.mpr hB
  have hB'_sub : B' ⊆ Ω := Subtype.coe_image_subset Ω B
  rw [Measure.bind_apply hB (Kernel.aemeasurable _),
    doobInvariantMeasureOn_apply hΩ ξ h htilde hB]
  have hfun_eq :
      (fun x₁ : Ω ↦ reducedLimKernelOn Ω hΩ θ ξ h lam x₁ B) =
        (fun x₁ : ℝ ↦ reducedLimKernel θ ξ h lam x₁ B') ∘ Subtype.val := by
    ext x₁
    exact reducedLimKernelOn_apply_set Ω hΩ θ ξ h lam x₁ B
  rw [hfun_eq, lintegral_comp (Kernel.measurable_coe _ hB') measurable_subtype_coe,
    doobInvariantMeasureOn_map_val hΩ ξ h htilde,
    lintegral_withDensity_eq_lintegral_mul _ hρ_meas (Kernel.measurable_coe _ hB')]
  have hstep1 :
      (∫⁻ x₁ in Ω, ρ x₁ * reducedLimKernel θ ξ h lam x₁ B') =
        ∫⁻ x₁ in Ω, ∫⁻ x₂ in B', ρ x₁ * doobKernelDensity θ ξ h lam x₁ x₂ := by
    refine setLIntegral_congr_fun hΩ fun x₁ _ ↦ ?_
    rw [reducedLimKernel_apply_set hh_meas x₁ B',
      lintegral_const_mul' _ _ (by simp [ρ])]
  simp only [Pi.mul_apply]
  rw [hstep1]
  have hprod_meas :
      AEMeasurable (Function.uncurry fun x₁ x₂ ↦ ρ x₁ * doobKernelDensity θ ξ h lam x₁ x₂)
        ((volume.restrict Ω).prod (volume.restrict B')) :=
    ((hρ_meas.comp measurable_fst).mul (measurable_doobKernelDensity hh_meas)).aemeasurable
  rw [lintegral_lintegral_swap hprod_meas]
  refine setLIntegral_congr_fun hB' fun x₂ hx₂ ↦ ?_
  have hx₂Ω : x₂ ∈ Ω := hB'_sub hx₂
  let c₂ : ℝ := h x₂ / (I * lam) * laplaceDensity ξ x₂
  have hc₂_nn : 0 ≤ c₂ :=
    mul_nonneg (div_nonneg (hh_pos x₂ hx₂Ω).le (mul_pos hI_pos' hlam).le)
      (laplaceDensity_nonneg hξ0 hξ1 x₂)
  have hinner_eq :
      (∫⁻ x₁ in Ω, ρ x₁ * doobKernelDensity θ ξ h lam x₁ x₂) =
        ∫⁻ x₁ in Ω,
          ENNReal.ofReal c₂ *
            ({x : ℝ | θ * x < x₂}.indicator
              (fun x ↦ ENNReal.ofReal (htilde x * laplaceDensity ξ x)) x₁) := by
    refine setLIntegral_congr_fun hΩ fun x₁ hx₁ ↦ ?_
    rw [doobKernelDensity_def]
    by_cases hlt : θ * x₁ < x₂
    · simp only [hlt, ↓reduceIte, Set.indicator_of_mem (show x₁ ∈ {x : ℝ | θ * x < x₂} from hlt)]
      have hρ₁_nn : 0 ≤ h x₁ * htilde x₁ / I * laplaceDensity ξ x₁ :=
        mul_nonneg (div_nonneg (mul_nonneg (hh_pos x₁ hx₁).le (hht_nonneg x₁ hx₁)) hI_pos'.le)
          (laplaceDensity_nonneg hξ0 hξ1 x₁)
      rw [← ENNReal.ofReal_mul hρ₁_nn, ← ENNReal.ofReal_mul hc₂_nn]
      congr 1
      have hh₁_ne : h x₁ ≠ 0 := (hh_pos x₁ hx₁).ne'
      have hI_ne : I ≠ 0 := hI_pos'.ne'
      have hlam_ne : lam ≠ 0 := hlam.ne'
      dsimp only [c₂]
      field_simp [hh₁_ne, hI_ne, hlam_ne]
    · simp [hlt]
  rw [hinner_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hset_meas : MeasurableSet {x : ℝ | θ * x < x₂} :=
    measurableSet_lt (measurable_const.mul measurable_id) measurable_const
  rw [lintegral_indicator hset_meas, Measure.restrict_restrict hset_meas, Set.inter_comm]
  have hnn_left :
      0 ≤ᵐ[volume.restrict (Ω ∩ {x : ℝ | θ * x < x₂})]
        fun x ↦ htilde x * laplaceDensity ξ x := by
    filter_upwards [ae_restrict_mem (hΩ.inter hset_meas)] with x hx
    exact mul_nonneg (hht_nonneg x hx.1) (laplaceDensity_nonneg hξ0 hξ1 x)
  rw [← ofReal_integral_eq_lintegral_ofReal (hleft_int x₂ hx₂Ω) hnn_left,
    ← (isLeftEigenfunctionOn_def Ω θ ξ lam htilde).mp hleft x₂ hx₂Ω,
    ← ENNReal.ofReal_mul hc₂_nn]
  congr 1
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hI_ne : I ≠ 0 := hI_pos'.ne'
  dsimp only [c₂]
  field_simp [hlam_ne, hI_ne]
  dsimp only [I]
  ring

/-- Specialization of `invariant_doob_of_left_eigenfunction` to the full state space
$\mathbb{R}$. -/
theorem invariant_doob_of_left_eigenfunction_univ {θ ξ lam : ℝ} {h htilde : ℝ → ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hlam : 0 < lam)
    (hh_meas : Measurable h) (hh_pos : ∀ x, 0 < h x)
    (hht_meas : Measurable htilde) (hht_nonneg : ∀ x, 0 ≤ htilde x)
    (hleft : IsLeftEigenfunctionOn univ θ ξ lam htilde)
    (hleft_int : ∀ y : ℝ,
      IntegrableOn (fun x ↦ htilde x * laplaceDensity ξ x) {x : ℝ | θ * x < y} volume)
    (hI_int : Integrable (fun x ↦ h x * htilde x * laplaceDensity ξ x) volume)
    (hI_pos : 0 < ∫ x, h x * htilde x * laplaceDensity ξ x) :
    IsProbabilityMeasure (doobInvariantMeasure ξ h htilde) ∧
      (reducedLimKernel θ ξ h lam).Invariant (doobInvariantMeasure ξ h htilde) := by
  have hmain := invariant_doob_of_left_eigenfunction MeasurableSet.univ hξ0 hξ1 hlam
    hh_meas (fun x _ ↦ hh_pos x) hht_meas (fun x _ ↦ hht_nonneg x) hleft
    (fun y _ ↦ by simpa only [univ_inter] using hleft_int y)
    (integrableOn_univ.mpr hI_int) (by simpa [setIntegral_univ] using hI_pos)
  refine ⟨?_, ?_⟩
  · have := hmain.1
    rw [doobInvariantMeasure_def]
    exact ⟨by
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, measure_univ]⟩
  · have hclosed : (reducedLimKernel θ ξ h lam).IsClosedSet (univ : Set ℝ) :=
      (Kernel.isClosedSet_def _ _).mpr fun x _ ↦ by simp
    have hinv := hmain.2
    rw [reducedLimKernelOn_def] at hinv
    rw [doobInvariantMeasure_def]
    exact (Kernel.invariant_subtype_iff _ MeasurableSet.univ hclosed _).mp hinv

/-! ### Coefficient asymptotics for power series with a dominant simple pole -/

/-- Complex-coefficient version of simple-pole power-series asymptotics: if
$\sum_{n=0}^\infty a_n z^n = f(z)/(z_0 - z)$ on $|z| < z_0$ with $f$ analytic on $|z| < z_1$
($0 < z_0 < z_1$), then $a_n z_0^n \to f(z_0)/z_0$. -/
private theorem tendsto_mul_pow_of_complex_powerSeries_simple_pole {a : ℕ → ℂ} {z₀ z₁ : ℝ}
    (hz₀ : 0 < z₀) (hz₀₁ : z₀ < z₁) {f : ℂ → ℂ}
    (hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 z₁))
    (hsum : ∀ z : ℂ, ‖z‖ < z₀ →
      HasSum (fun n : ℕ ↦ a n * z ^ n) (f z / ((z₀ : ℂ) - z))) :
    Tendsto (fun n : ℕ ↦ a n * (z₀ : ℂ) ^ n) atTop (𝓝 (f z₀ / (z₀ : ℂ))) := by
  have hz₀_ne : (z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀.ne'
  have hz₀_mem : (z₀ : ℂ) ∈ Metric.ball (0 : ℂ) z₁ := by
    simp [Metric.mem_ball, Complex.norm_real, Real.norm_of_nonneg hz₀.le, hz₀₁]
  let g : ℂ → ℂ := fun z ↦ -dslope f (z₀ : ℂ) z
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 z₁) := by
    have hd : DifferentiableOn ℂ (dslope f (z₀ : ℂ)) (Metric.ball 0 z₁) :=
      (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hz₀_mem)).mpr
        hf_an.differentiableOn
    exact hd.neg
  let r : NNReal := ⟨(z₀ + z₁) / 2, by linarith⟩
  have hr_pos : (0 : NNReal) < r := by
    change (0 : ℝ) < (z₀ + z₁) / 2
    linarith
  have hz₀_lt_r : z₀ < (r : ℝ) := by
    change z₀ < (z₀ + z₁) / 2
    linarith
  have hr_lt_z₁ : (r : ℝ) < z₁ := by
    change (z₀ + z₁) / 2 < z₁
    linarith
  have hg_ps : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 r) 0 r :=
    (hg_diff.mono (Metric.closedBall_subset_ball hr_lt_z₁)).hasFPowerSeriesOnBall hr_pos
  let c : ℕ → ℂ := fun n ↦ cauchyPowerSeries g 0 r n (fun _ ↦ 1)
  have hc_eval : ∀ n (z : ℂ), cauchyPowerSeries g 0 r n (fun _ ↦ z) = c n * z ^ n := by
    intro n z
    have hfun : (fun _ : Fin n ↦ z) = fun _ : Fin n ↦ z • (1 : ℂ) := by
      ext _; simp
    rw [hfun, ContinuousMultilinearMap.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, c]
  have hz₀_eball : (z₀ : ℂ) ∈ Metric.eball (0 : ℂ) (r : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact ENNReal.coe_lt_coe.mpr (by
      change ‖(z₀ : ℂ)‖ < (r : ℝ)
      simpa [Complex.norm_real, Real.norm_of_nonneg hz₀.le] using hz₀_lt_r)
  have hc_hasSum_z₀ : HasSum (fun n : ℕ ↦ c n * (z₀ : ℂ) ^ n) (g (z₀ : ℂ)) := by
    have h1 := hg_ps.hasSum_sub hz₀_eball
    simpa only [sub_zero, hc_eval] using h1
  have hc_tendsto : Tendsto (fun n : ℕ ↦ c n * (z₀ : ℂ) ^ n) atTop (𝓝 0) :=
    hc_hasSum_z₀.summable.tendsto_atTop_zero
  -- Identify coefficients using uniqueness of power series at 0.
  let d : ℕ → ℂ := fun n ↦ a n - ((f z₀ / (z₀ : ℂ)) * (z₀ : ℂ)⁻¹ ^ n + c n)
  have hd_hasSum : ∀ z : ℂ, ‖z‖ < z₀ → HasSum (fun n : ℕ ↦ d n * z ^ n) 0 := by
    intro z hz
    have hz_ne : z ≠ (z₀ : ℂ) := by
      intro heq
      rw [heq, Complex.norm_real, Real.norm_of_nonneg hz₀.le] at hz
      exact lt_irrefl z₀ hz
    have hsub_ne : (z₀ : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
    have hgeom_norm : ‖z / (z₀ : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz₀.le]
      exact (div_lt_one hz₀).mpr hz
    have hgeom : HasSum (fun n : ℕ ↦ ((f z₀ / (z₀ : ℂ)) * (z₀ : ℂ)⁻¹ ^ n) * z ^ n)
        (f z₀ / ((z₀ : ℂ) - z)) := by
      have h1 := (hasSum_geometric_of_norm_lt_one hgeom_norm).mul_left (f z₀ / (z₀ : ℂ))
      have hterm :
          (fun n : ℕ ↦ (f z₀ / (z₀ : ℂ)) * (z / (z₀ : ℂ)) ^ n) =
            fun n : ℕ ↦ ((f z₀ / (z₀ : ℂ)) * (z₀ : ℂ)⁻¹ ^ n) * z ^ n := by
        ext n
        rw [div_pow, div_eq_mul_inv, inv_pow]
        ring
      have hval : (f z₀ / (z₀ : ℂ)) * (1 - z / (z₀ : ℂ))⁻¹ = f z₀ / ((z₀ : ℂ) - z) := by
        have h1sub : (1 : ℂ) - z / (z₀ : ℂ) = ((z₀ : ℂ) - z) / (z₀ : ℂ) := by
          field_simp [hz₀_ne]
        rw [h1sub, inv_div]
        field_simp [hz₀_ne, hsub_ne]
      rw [hterm, hval] at h1
      exact h1
    have hz_eball : z ∈ Metric.eball (0 : ℂ) (r : ℝ≥0∞) := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact ENNReal.coe_lt_coe.mpr (by
        change ‖z‖ < (r : ℝ)
        exact lt_trans hz hz₀_lt_r)
    have hcg : HasSum (fun n : ℕ ↦ c n * z ^ n) (g z) := by
      have h1 := hg_ps.hasSum_sub hz_eball
      simpa only [sub_zero, hc_eval] using h1
    have hg_eq : f z₀ / ((z₀ : ℂ) - z) + g z = f z / ((z₀ : ℂ) - z) := by
      dsimp only [g]
      rw [dslope_of_ne _ hz_ne, slope_def_field]
      have hzn : z - (z₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hz_ne
      field_simp [hsub_ne, hzn]
      ring
    have hadd : HasSum (fun n : ℕ ↦ ((f z₀ / (z₀ : ℂ)) * (z₀ : ℂ)⁻¹ ^ n + c n) * z ^ n)
        (f z / ((z₀ : ℂ) - z)) := by
      rw [← hg_eq]
      simpa only [add_mul] using hgeom.add hcg
    have hsub := (hsum z hz).sub hadd
    simpa only [d, sub_mul, sub_self] using hsub
  let r' : NNReal := ⟨z₀ / 2, by positivity⟩
  have hr'_pos : (0 : NNReal) < r' := by
    change (0 : ℝ) < z₀ / 2
    linarith
  have hr'_lt : (r' : ℝ) < z₀ := by
    change z₀ / 2 < z₀
    linarith
  have hd_r'_summable : Summable (fun n : ℕ ↦ d n * ((r' : ℝ) : ℂ) ^ n) :=
    (hd_hasSum ((r' : ℝ) : ℂ) (by
      simpa [Complex.norm_real, Real.norm_of_nonneg r'.coe_nonneg] using hr'_lt)).summable
  have hr'_le : (r' : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ d).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _
      (∑' k : ℕ, ‖d k * ((r' : ℝ) : ℂ) ^ k‖) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hnorm : ‖d n‖ * (r' : ℝ) ^ n = ‖d n * ((r' : ℝ) : ℂ) ^ n‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r'.coe_nonneg]
    rw [hnorm]
    exact hd_r'_summable.norm.le_tsum n (fun k _ ↦ norm_nonneg _)
  have hps_zero :
      HasFPowerSeriesOnBall (0 : ℂ → ℂ) (FormalMultilinearSeries.ofScalars ℂ d) 0 r' := by
    refine ⟨hr'_le, ENNReal.coe_pos.mpr hr'_pos, fun {y} hy ↦ ?_⟩
    have hy_norm : ‖y‖ < z₀ := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
      have hy' : ‖y‖ < (r' : ℝ) := ENNReal.coe_lt_coe.mp hy
      exact lt_trans hy' hr'_lt
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Pi.zero_apply] using
      hd_hasSum y hy_norm
  have hd_zero : d = 0 :=
    (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp
      hps_zero.hasFPowerSeriesAt.eq_zero
  have ha_eq : ∀ n : ℕ, a n * (z₀ : ℂ) ^ n = f z₀ / (z₀ : ℂ) + c n * (z₀ : ℂ) ^ n := by
    intro n
    have hdn : d n = 0 := congrFun hd_zero n
    have han : a n = (f z₀ / (z₀ : ℂ)) * (z₀ : ℂ)⁻¹ ^ n + c n := sub_eq_zero.mp hdn
    rw [han, add_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ hz₀_ne, one_pow, mul_one]
  simpa only [ha_eq, add_zero] using hc_tendsto.const_add (f z₀ / (z₀ : ℂ))

/-- Simple-pole power-series asymptotics (complex limit form): if a real sequence `(p n)` satisfies
$\sum_{n=0}^\infty p_n z^n = f(z)/(z_0 - z)$ on $|z| < z_0$ with $f$ analytic on $|z| < z_1$
($0 < z_0 < z_1$), then $p_n z_0^n \to f(z_0)/z_0$ in $\mathbb{C}$. -/
theorem tendsto_mul_pow_of_powerSeries_simple_pole {p : ℕ → ℝ} {z₀ z₁ : ℝ}
    (hz₀ : 0 < z₀) (hz₀₁ : z₀ < z₁) {f : ℂ → ℂ}
    (hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 z₁))
    (hsum : ∀ z : ℂ, ‖z‖ < z₀ →
      HasSum (fun n : ℕ ↦ (p n : ℂ) * z ^ n) (f z / ((z₀ : ℂ) - z))) :
    Tendsto (fun n : ℕ ↦ (p n : ℂ) * (z₀ : ℂ) ^ n) atTop (𝓝 (f z₀ / (z₀ : ℂ))) :=
  tendsto_mul_pow_of_complex_powerSeries_simple_pole hz₀ hz₀₁ hf_an hsum

/-- `tsum` wrapper for `tendsto_mul_pow_of_powerSeries_simple_pole`. -/
theorem tendsto_mul_pow_of_tsum_simple_pole {p : ℕ → ℝ} {z₀ z₁ : ℝ}
    (hz₀ : 0 < z₀) (hz₀₁ : z₀ < z₁) {f : ℂ → ℂ}
    (hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 z₁))
    (hsumm : ∀ z : ℂ, ‖z‖ < z₀ → Summable fun n : ℕ ↦ (p n : ℂ) * z ^ n)
    (htsum : ∀ z : ℂ, ‖z‖ < z₀ →
      (∑' n : ℕ, (p n : ℂ) * z ^ n) = f z / ((z₀ : ℂ) - z)) :
    Tendsto (fun n : ℕ ↦ (p n : ℂ) * (z₀ : ℂ) ^ n) atTop (𝓝 (f z₀ / (z₀ : ℂ))) :=
  tendsto_mul_pow_of_powerSeries_simple_pole hz₀ hz₀₁ hf_an fun z hz ↦
    htsum z hz ▸ (hsumm z hz).hasSum

/-- Real-valued limit form of simple-pole power-series asymptotics when
$f(z_0) = L \in \mathbb{R}$. -/
theorem tendsto_real_mul_pow_of_powerSeries_simple_pole {p : ℕ → ℝ} {z₀ z₁ L : ℝ}
    (hz₀ : 0 < z₀) (hz₀₁ : z₀ < z₁) {f : ℂ → ℂ}
    (hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 z₁))
    (hfz₀ : f z₀ = (L : ℂ))
    (hsum : ∀ z : ℂ, ‖z‖ < z₀ →
      HasSum (fun n : ℕ ↦ (p n : ℂ) * z ^ n) (f z / ((z₀ : ℂ) - z))) :
    Tendsto (fun n : ℕ ↦ p n * z₀ ^ n) atTop (𝓝 (L / z₀)) := by
  have hc := tendsto_mul_pow_of_powerSeries_simple_pole hz₀ hz₀₁ hf_an hsum
  rw [hfz₀] at hc
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hc
  rw [← Complex.ofReal_div, Complex.ofReal_re] at hre
  refine hre.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]

/-- Ratio-to-1 form of real simple-pole power-series asymptotics when $f(z_0) = L \ne 0$. -/
theorem tendsto_real_div_of_powerSeries_simple_pole {p : ℕ → ℝ} {z₀ z₁ L : ℝ}
    (hz₀ : 0 < z₀) (hz₀₁ : z₀ < z₁) (hL : L ≠ 0) {f : ℂ → ℂ}
    (hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 z₁))
    (hfz₀ : f z₀ = (L : ℂ))
    (hsum : ∀ z : ℂ, ‖z‖ < z₀ →
      HasSum (fun n : ℕ ↦ (p n : ℂ) * z ^ n) (f z / ((z₀ : ℂ) - z))) :
    Tendsto (fun n : ℕ ↦ p n / ((L / z₀) * z₀⁻¹ ^ n)) atTop (𝓝 1) := by
  have hmul := tendsto_real_mul_pow_of_powerSeries_simple_pole hz₀ hz₀₁ hf_an hfz₀ hsum
  have hne : L / z₀ ≠ 0 := div_ne_zero hL hz₀.ne'
  have hdiv := hmul.div_const (L / z₀)
  rw [div_self hne] at hdiv
  refine hdiv.congr fun n ↦ ?_
  have hz₀_pow : z₀ ^ n ≠ 0 := pow_ne_zero n hz₀.ne'
  rw [inv_pow]
  field_simp [hz₀.ne', hL, hz₀_pow]

/-- Asymptotic equivalence $p_n \sim \frac{f(z_0)}{z_0} z_0^{-n}$ in $\mathbb{C}$ for a power
series with a dominant simple pole at $z_0$ and nonzero residue factor $f(z_0) \ne 0$. -/
theorem isEquivalent_of_powerSeries_simple_pole {p : ℕ → ℝ} {z₀ z₁ : ℝ}
    (hz₀ : 0 < z₀) (hz₀₁ : z₀ < z₁) {f : ℂ → ℂ}
    (hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 z₁))
    (hf_ne : f z₀ ≠ 0)
    (hsum : ∀ z : ℂ, ‖z‖ < z₀ →
      HasSum (fun n : ℕ ↦ (p n : ℂ) * z ^ n) (f z / ((z₀ : ℂ) - z))) :
    (fun n : ℕ ↦ (p n : ℂ)) ~[atTop]
      fun n : ℕ ↦ (f z₀ / (z₀ : ℂ)) * (z₀ : ℂ)⁻¹ ^ n := by
  have hz₀_ne : (z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀.ne'
  have hres_ne : f z₀ / (z₀ : ℂ) ≠ 0 := div_ne_zero hf_ne hz₀_ne
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hmul := tendsto_mul_pow_of_powerSeries_simple_pole hz₀ hz₀₁ hf_an hsum
  have hdiv := hmul.div_const (f z₀ / (z₀ : ℂ))
  rw [div_self hres_ne] at hdiv
  refine hdiv.congr fun n ↦ ?_
  simp only [Pi.div_apply, inv_pow]
  have hz₀_pow : (z₀ : ℂ) ^ n ≠ 0 := pow_ne_zero n hz₀_ne
  field_simp [hz₀_ne, hf_ne, hz₀_pow]

/-- Real asymptotic equivalence $p_n \sim \frac{L}{z_0} z_0^{-n}$ when $f(z_0) = L \ne 0$. -/
theorem isEquivalent_real_of_powerSeries_simple_pole {p : ℕ → ℝ} {z₀ z₁ L : ℝ}
    (hz₀ : 0 < z₀) (hz₀₁ : z₀ < z₁) (hL : L ≠ 0) {f : ℂ → ℂ}
    (hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 z₁))
    (hfz₀ : f z₀ = (L : ℂ))
    (hsum : ∀ z : ℂ, ‖z‖ < z₀ →
      HasSum (fun n : ℕ ↦ (p n : ℂ) * z ^ n) (f z / ((z₀ : ℂ) - z))) :
    p ~[atTop] fun n : ℕ ↦ (L / z₀) * z₀⁻¹ ^ n :=
  Asymptotics.isEquivalent_of_tendsto_one
    (tendsto_real_div_of_powerSeries_simple_pole hz₀ hz₀₁ hL hf_an hfz₀ hsum)

/-- Shifted simple-pole asymptotics: if $1 + z \sum_{n=0}^\infty p_n z^n = f(z)/(z_0 - z)$ on
$|z| < z_0$ with $f$ analytic on $|z| < z_1$ ($0 < z_0 < z_1$) and $f(z_0) = L \in \mathbb{R}$,
then $p_n z_0^n \to L / z_0^2$. -/
theorem tendsto_real_mul_pow_of_shifted_powerSeries_simple_pole {p : ℕ → ℝ} {z₀ z₁ L : ℝ}
    (hz₀ : 0 < z₀) (hz₀₁ : z₀ < z₁) {f : ℂ → ℂ}
    (hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 z₁))
    (hfz₀ : f z₀ = (L : ℂ))
    (hsum : ∀ z : ℂ, ‖z‖ < z₀ →
      Summable (fun n : ℕ ↦ (p n : ℂ) * z ^ n) ∧
        1 + z * (∑' n : ℕ, (p n : ℂ) * z ^ n) = f z / ((z₀ : ℂ) - z)) :
    Tendsto (fun n : ℕ ↦ p n * z₀ ^ n) atTop (𝓝 (L / z₀ ^ 2)) := by
  let q : ℕ → ℝ := fun k ↦ match k with
    | 0 => 1
    | n + 1 => p n
  have hq_sum : ∀ z : ℂ, ‖z‖ < z₀ →
      HasSum (fun k : ℕ ↦ (q k : ℂ) * z ^ k) (f z / ((z₀ : ℂ) - z)) := by
    intro z hz
    obtain ⟨hs, heq⟩ := hsum z hz
    have hshift : HasSum (fun n : ℕ ↦ (q (n + 1) : ℂ) * z ^ (n + 1))
        (z * ∑' n : ℕ, (p n : ℂ) * z ^ n) := by
      have h1 := hs.hasSum.mul_left z
      refine h1.congr_fun fun n ↦ ?_
      simp only [q, pow_succ]
      ring
    have hfull : HasSum (fun k : ℕ ↦ (q k : ℂ) * z ^ k)
        ((q 0 : ℂ) * z ^ 0 + z * ∑' n : ℕ, (p n : ℂ) * z ^ n) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa only [Finset.sum_range_one, add_sub_cancel_left] using hshift
    simpa only [q, Complex.ofReal_one, pow_zero, mul_one, heq] using hfull
  have hq_lim := tendsto_real_mul_pow_of_powerSeries_simple_pole hz₀ hz₀₁ hf_an hfz₀ hq_sum
  have hsucc : Tendsto (fun n : ℕ ↦ p n * z₀ ^ (n + 1)) atTop (𝓝 (L / z₀)) :=
    hq_lim.comp (tendsto_add_atTop_nat 1)
  have hdiv := hsucc.div_const z₀
  have hlim_eq : L / z₀ / z₀ = L / z₀ ^ 2 := by rw [div_div, sq]
  rw [hlim_eq] at hdiv
  refine hdiv.congr fun n ↦ ?_
  rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hz₀.ne']

/-- Shifted real asymptotic equivalence: if $1 + z \sum_{n=0}^\infty p_n z^n = f(z)/(z_0 - z)$ on
$|z| < z_0$ with $f$ analytic on $|z| < z_1$ and $f(z_0) = L \ne 0$, then
$p_n \sim \frac{L}{z_0^2} z_0^{-n}$. -/
theorem isEquivalent_real_of_shifted_powerSeries_simple_pole {p : ℕ → ℝ} {z₀ z₁ L : ℝ}
    (hz₀ : 0 < z₀) (hz₀₁ : z₀ < z₁) (hL : L ≠ 0) {f : ℂ → ℂ}
    (hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 z₁))
    (hfz₀ : f z₀ = (L : ℂ))
    (hsum : ∀ z : ℂ, ‖z‖ < z₀ →
      Summable (fun n : ℕ ↦ (p n : ℂ) * z ^ n) ∧
        1 + z * (∑' n : ℕ, (p n : ℂ) * z ^ n) = f z / ((z₀ : ℂ) - z)) :
    p ~[atTop] fun n : ℕ ↦ (L / z₀ ^ 2) * z₀⁻¹ ^ n := by
  have hmul := tendsto_real_mul_pow_of_shifted_powerSeries_simple_pole hz₀ hz₀₁ hf_an hfz₀ hsum
  have hne : L / z₀ ^ 2 ≠ 0 := div_ne_zero hL (pow_ne_zero 2 hz₀.ne')
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hdiv := hmul.div_const (L / z₀ ^ 2)
  rw [div_self hne] at hdiv
  refine hdiv.congr fun n ↦ ?_
  simp only [Pi.div_apply, inv_pow]
  have hz₀_pow : z₀ ^ n ≠ 0 := pow_ne_zero n hz₀.ne'
  field_simp [hz₀.ne', hL, hz₀_pow]

/-! ### Uniqueness of invariant probability measures for positive-resolvent Markov kernels -/

private lemma absolutelyContinuous_of_invariant {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {κ : Kernel α α} (hκ_ac : ∀ x, κ x ≪ μ)
    {π : Measure α} (hπ : κ.Invariant π) : π ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs_meas hs ↦ ?_
  have hκs : ∀ x, κ x s = 0 := fun x ↦ hκ_ac x hs
  rw [← hπ, Measure.bind_apply hs_meas (Kernel.aemeasurable κ)]
  simp [hκs]

/-- Uniqueness of invariant probability measures for a Markov kernel whose transitions are
absolutely continuous with respect to a $\sigma$-finite reference measure $\mu$ and which reaches
every measurable set of positive $\mu$-measure from every starting point in finitely many steps. -/
theorem unique_invariant_of_absolutelyContinuous_and_pos_resolvent
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {κ : Kernel α α} [IsMarkovKernel κ]
    (hκ_ac : ∀ x, κ x ≪ μ)
    (hreach : ∀ (x : α) (A : Set α), MeasurableSet A → 0 < μ A →
      ∃ n : ℕ, 0 < (κ ^ (n + 1)) x A)
    {π₁ π₂ : Measure α} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h₁ : κ.Invariant π₁) (h₂ : κ.Invariant π₂) :
    π₁ = π₂ := by
  have hπ₁_ac : π₁ ≪ μ := absolutelyContinuous_of_invariant hκ_ac h₁
  have hπ₂_ac : π₂ ≪ μ := absolutelyContinuous_of_invariant hκ_ac h₂
  let g₁ : α → ℝ≥0∞ := π₁.rnDeriv μ
  let g₂ : α → ℝ≥0∞ := π₂.rnDeriv μ
  have hg₁_meas : Measurable g₁ := Measure.measurable_rnDeriv π₁ μ
  have hg₂_meas : Measurable g₂ := Measure.measurable_rnDeriv π₂ μ
  let νp : Measure α := μ.withDensity (fun x ↦ g₁ x - g₂ x)
  let νm : Measure α := μ.withDensity (fun x ↦ g₂ x - g₁ x)
  have hνp_fin : νp univ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top π₁ univ) ?_
    rw [← Measure.withDensity_rnDeriv_eq π₁ μ hπ₁_ac]
    exact withDensity_mono (ae_of_all _ fun x ↦ tsub_le_self) univ
  have hνm_fin : νm univ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top π₂ univ) ?_
    rw [← Measure.withDensity_rnDeriv_eq π₂ μ hπ₂_ac]
    exact withDensity_mono (ae_of_all _ fun x ↦ tsub_le_self) univ
  have hadd_eq : π₁ + νm = π₂ + νp := by
    rw [← Measure.withDensity_rnDeriv_eq π₁ μ hπ₁_ac,
      ← Measure.withDensity_rnDeriv_eq π₂ μ hπ₂_ac]
    dsimp only [νm, νp, g₁, g₂]
    rw [← withDensity_add_left hg₁_meas, ← withDensity_add_left hg₂_meas]
    congr 1
    ext x
    simp only [Pi.add_apply]
    rcases le_total (g₁ x) (g₂ x) with hle | hle
    · dsimp only [g₁, g₂] at hle
      rw [add_tsub_cancel_of_le hle, tsub_eq_zero_of_le hle, add_zero]
    · dsimp only [g₁, g₂] at hle
      rw [tsub_eq_zero_of_le hle, add_zero, add_tsub_cancel_of_le hle]
  have hmass_eq : νm univ = νp univ := by
    have h1 := congrArg (fun m : Measure α ↦ m univ) hadd_eq
    simp only [add_apply, measure_univ] at h1
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp h1
  let P : Set α := {x : α | g₂ x < g₁ x}
  have hP : MeasurableSet P := measurableSet_lt hg₂_meas hg₁_meas
  have hνm_P : νm P = 0 := by
    rw [withDensity_apply _ hP]
    refine (setLIntegral_eq_zero_iff' hP (hg₂_meas.sub hg₁_meas).aemeasurable).mpr ?_
    filter_upwards with x hx
    exact tsub_eq_zero_of_le (le_of_lt hx)
  have hνp_Pc : νp Pᶜ = 0 := by
    rw [withDensity_apply _ hP.compl]
    refine (setLIntegral_eq_zero_iff' hP.compl (hg₁_meas.sub hg₂_meas).aemeasurable).mpr ?_
    filter_upwards with x hx
    exact tsub_eq_zero_of_le (not_lt.mp hx)
  have hνp_P : νp P = νp univ := by
    have hsplit := measure_add_measure_compl (μ := νp) hP
    rw [hνp_Pc, add_zero] at hsplit
    exact hsplit
  have hpow_zero : ∀ m : ℕ, ((κ ^ m) ∘ₘ νm) P = 0 := by
    intro m
    have hcomp_eq : π₁ + (κ ^ m) ∘ₘ νm = π₂ + (κ ^ m) ∘ₘ νp := by
      have h1 := congrArg (fun ν : Measure α ↦ (κ ^ m) ∘ₘ ν) hadd_eq
      rw [Measure.comp_add, Measure.comp_add, h₁.pow_comp m, h₂.pow_comp m] at h1
      exact h1
    have hbal : νm P + ((κ ^ m) ∘ₘ νp) P = ((κ ^ m) ∘ₘ νm) P + νp P := by
      have ha := congrArg (fun ν : Measure α ↦ ν P) hadd_eq
      have hb := congrArg (fun ν : Measure α ↦ ν P) hcomp_eq
      simp only [add_apply] at ha hb
      have hsum_eq :
          π₁ P + (νm P + ((κ ^ m) ∘ₘ νp) P) =
            π₁ P + (((κ ^ m) ∘ₘ νm) P + νp P) := by
        calc π₁ P + (νm P + ((κ ^ m) ∘ₘ νp) P)
            = (π₁ P + νm P) + ((κ ^ m) ∘ₘ νp) P := by rw [add_assoc]
          _ = (π₂ P + νp P) + ((κ ^ m) ∘ₘ νp) P := by rw [ha]
          _ = (π₂ P + ((κ ^ m) ∘ₘ νp) P) + νp P := by ac_rfl
          _ = (π₁ P + ((κ ^ m) ∘ₘ νm) P) + νp P := by rw [← hb]
          _ = π₁ P + (((κ ^ m) ∘ₘ νm) P + νp P) := by rw [add_assoc]
      exact (ENNReal.add_right_inj (measure_ne_top π₁ P)).mp hsum_eq
    rw [hνm_P, zero_add, hνp_P] at hbal
    have hle_univ : ((κ ^ m) ∘ₘ νp) P ≤ νp univ := by
      calc ((κ ^ m) ∘ₘ νp) P
          ≤ ((κ ^ m) ∘ₘ νp) univ := measure_mono (subset_univ P)
        _ = ∫⁻ x, (κ ^ m) x univ ∂νp :=
            Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)
        _ = ∫⁻ _, (1 : ℝ≥0∞) ∂νp := by
            refine lintegral_congr fun x ↦ ?_
            exact measure_univ
        _ = νp univ := by simp
    have hle : ((κ ^ m) ∘ₘ νm) P + νp univ ≤ 0 + νp univ := by
      rw [zero_add, ← hbal]
      exact hle_univ
    exact le_antisymm ((ENNReal.add_le_add_iff_right hνp_fin).mp hle) bot_le
  have hνp_zero_univ : νp univ = 0 := by
    by_contra hne
    have hνp_pos : 0 < νp univ := pos_iff_ne_zero.mpr hne
    have hμP_pos : 0 < μ P := by
      refine pos_iff_ne_zero.mpr fun hμ0 ↦ hνp_pos.ne' ?_
      rw [← hνp_P]
      exact withDensity_absolutelyContinuous μ _ hμ0
    let R : α → ℝ≥0∞ := fun x ↦ ∑' n : ℕ, (κ ^ (n + 1)) x P
    have hR_pos : ∀ x : α, 0 < R x := by
      intro x
      obtain ⟨n, hn⟩ := hreach x P hP hμP_pos
      exact lt_of_lt_of_le hn (le_tsum (fun k : ℕ ↦ (κ ^ (k + 1)) x P) n)
    have hR_meas : Measurable R :=
      Measurable.tsum fun n ↦ Kernel.measurable_coe (κ ^ (n + 1)) hP
    have hR_int_zero : ∫⁻ x, R x ∂νm = 0 := by
      dsimp only [R]
      rw [lintegral_tsum fun n ↦ (Kernel.measurable_coe (κ ^ (n + 1)) hP).aemeasurable]
      have hterm : ∀ n : ℕ, ∫⁻ x, (κ ^ (n + 1)) x P ∂νm = 0 := by
        intro n
        rw [← Measure.bind_apply hP (Kernel.aemeasurable _)]
        exact hpow_zero (n + 1)
      simp [hterm]
    have hR_ae_zero : ∀ᵐ x ∂νm, R x = 0 := (lintegral_eq_zero_iff hR_meas).mp hR_int_zero
    have hνm_zero : νm univ = 0 := by
      have hset : {x : α | ¬ R x = 0} = univ := by
        ext x
        simp [(hR_pos x).ne']
      rw [← hset]
      exact ae_iff.mp hR_ae_zero
    exact hνp_pos.ne' (hmass_eq.symm.trans hνm_zero)
  have hνp_eq_zero : νp = 0 := Measure.measure_univ_eq_zero.mp hνp_zero_univ
  have hνm_eq_zero : νm = 0 := Measure.measure_univ_eq_zero.mp (hmass_eq.trans hνp_zero_univ)
  simpa only [hνp_eq_zero, hνm_eq_zero, add_zero] using hadd_eq

/-- Uniqueness of invariant probability measures when every starting point reaches $\mu$-almost
every target with positive density at some step $n + 1$. -/
theorem unique_invariant_of_eventually_pos_density
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {κ : Kernel α α} [IsMarkovKernel κ]
    (hκ_ac : ∀ x, κ x ≪ μ)
    {p : ℕ → α → α → ℝ≥0∞}
    (hp_meas : ∀ n x, AEMeasurable (p n x) μ)
    (hp_eq : ∀ n x, (κ ^ (n + 1)) x = μ.withDensity (p n x))
    (hp_pos : ∀ x, ∀ᵐ y ∂μ, ∃ n : ℕ, 0 < p n x y)
    {π₁ π₂ : Measure α} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h₁ : κ.Invariant π₁) (h₂ : κ.Invariant π₂) :
    π₁ = π₂ := by
  refine unique_invariant_of_absolutelyContinuous_and_pos_resolvent hκ_ac ?_ h₁ h₂
  intro x A hA hμA
  by_contra hnone
  push Not at hnone
  have hall_zero : ∀ n : ℕ, ∀ᵐ y ∂(μ.restrict A), p n x y = 0 := by
    intro n
    have h0 : (κ ^ (n + 1)) x A = 0 := le_antisymm (hnone n) bot_le
    rw [hp_eq n x, withDensity_apply _ hA] at h0
    exact (lintegral_eq_zero_iff' (hp_meas n x).restrict).mp h0
  have hae_all : ∀ᵐ y ∂(μ.restrict A), ∀ n : ℕ, p n x y = 0 := ae_all_iff.mpr hall_zero
  have hae_pos : ∀ᵐ y ∂(μ.restrict A), ∃ n : ℕ, 0 < p n x y := ae_restrict_of_ae (hp_pos x)
  have hae_false : ∀ᵐ y ∂(μ.restrict A), False := by
    filter_upwards [hae_all, hae_pos] with y hy0 ⟨n, hyn⟩
    exact hyn.ne' (hy0 n)
  have hμA0 : μ A = 0 := by
    have h := ae_iff.mp hae_false
    simpa [Measure.restrict_apply_univ] using h
  exact hμA.ne' hμA0

/-- Uniqueness of invariant probability measures when a fixed power $\kappa^{n+1}$ admits a
$\mu$-almost everywhere strictly positive transition density from every starting point. -/
theorem unique_invariant_of_pow_pos_density
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {κ : Kernel α α} [IsMarkovKernel κ]
    (hκ_ac : ∀ x, κ x ≪ μ)
    (n : ℕ) {p : α → α → ℝ≥0∞}
    (hp_meas : ∀ x, AEMeasurable (p x) μ)
    (hp_eq : ∀ x, (κ ^ (n + 1)) x = μ.withDensity (p x))
    (hp_pos : ∀ x, ∀ᵐ y ∂μ, 0 < p x y)
    {π₁ π₂ : Measure α} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h₁ : κ.Invariant π₁) (h₂ : κ.Invariant π₂) :
    π₁ = π₂ := by
  refine unique_invariant_of_absolutelyContinuous_and_pos_resolvent hκ_ac ?_ h₁ h₂
  intro x A hA hμA
  refine ⟨n, pos_iff_ne_zero.mpr fun h0 ↦ hμA.ne' ?_⟩
  rw [hp_eq x, withDensity_apply _ hA] at h0
  have hae0 : ∀ᵐ y ∂(μ.restrict A), p x y = 0 :=
    (lintegral_eq_zero_iff' (hp_meas x).restrict).mp h0
  have haep : ∀ᵐ y ∂(μ.restrict A), 0 < p x y := ae_restrict_of_ae (hp_pos x)
  have haef : ∀ᵐ y ∂(μ.restrict A), False := by
    filter_upwards [hae0, haep] with y hy0 hyp
    exact hyp.ne' hy0
  simpa [Measure.restrict_apply_univ] using ae_iff.mp haef

end Papers.arxiv_2609_08794
