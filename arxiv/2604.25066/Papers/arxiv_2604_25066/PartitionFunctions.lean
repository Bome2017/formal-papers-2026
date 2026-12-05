module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis A. Cedeño-Pérez, Alexis E.
   López-Velázquez, "Invariant Measures in Hamiltonian Systems: The Analytical Foundations of
   Statistical Physics", arXiv:2604.25066 (v2), https://arxiv.org/abs/2604.25066. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25066.Defs
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2604_25066.LiouvilleCoarea
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.Coarea.Critical
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Microcanonical and Canonical Partition Functions, Multiplicativity, and Convolutivity

This module formalizes Section 2.3 of `arXiv:2604.25066v2` (*Invariant Measures in Hamiltonian
Systems: The Analytical Foundations of Statistical Physics* by Luis A. Cedeño-Pérez and Alexis E.
López-Velázquez):

1. **Measurability and energy-weighted integration**: almost-everywhere measurability of the
   microcanonical partition function `Ω(E)` (`aemeasurable_microcanonicalPartition`), integrability
   of `E ↦ f(E) Ω(E)` on `(0, ∞)` (`integrableOn_mul_microcanonicalPartition`), and Proposition 2.1
   (`integral_comp_hamiltonian`, `\label{prop:integrar f(H)}`):
   `∫ f ∘ H dλ = ∫₀^∞ f(E) Ω(E) dE`.
2. **Phase-space representation of the canonical partition function**: Corollary 2.1.1
   (`canonicalPartition_eq_integral_exp`): `𝒵(β) = ∫ e^{-β H} dλ`.
3. **Compound Hamiltonians and multiplicativity of `𝒵`**: regularity, gradient, nullity of the
   critical set, and Boltzmann integrability for `compoundHamiltonian H₁ H₂`, followed by
   Proposition 2.2 (`canonicalPartition_add_eq_mul`): `𝒵_{H₁ + H₂}(β) = 𝒵_{H₁}(β) * 𝒵_{H₂}(β)`.
4. **Half-line convolution, Laplace uniqueness, and convolutivity of `Ω`**: the Laplace convolution
   identity (`integrableOn_halfLineConvolution_mul_exp`, `integral_halfLineConvolution_mul_exp`),
   uniqueness of nonnegative densities on `(0, ∞)` from their Laplace transforms
   (`ae_eq_of_forall_laplace_eq`), and Corollary 2.2.1
   (`microcanonicalPartition_add_ae_eq_convolution` and
   `microcanonicalPartition_add_eq_convolution`, `\label{EqConcolutivity}`): `Ω = Ω₁ * Ω₂`.

## Main declarations

- `Papers.«arxiv-2604.25066».aemeasurable_microcanonicalPartition`
- `Papers.«arxiv-2604.25066».integrableOn_mul_microcanonicalPartition`
- `Papers.«arxiv-2604.25066».integral_comp_hamiltonian`
- `Papers.«arxiv-2604.25066».canonicalPartition_eq_integral_exp`
- `Papers.«arxiv-2604.25066».differentiable_compoundHamiltonian`
- `Papers.«arxiv-2604.25066».contDiff_compoundHamiltonian`
- `Papers.«arxiv-2604.25066».gradient_compoundHamiltonian`
- `Papers.«arxiv-2604.25066».volume_gradient_eq_zero_compoundHamiltonian`
- `Papers.«arxiv-2604.25066».integrable_exp_compoundHamiltonian`
- `Papers.«arxiv-2604.25066».canonicalPartition_add_eq_mul`
- `Papers.«arxiv-2604.25066».integrableOn_halfLineConvolution_mul_exp`
- `Papers.«arxiv-2604.25066».integral_halfLineConvolution_mul_exp`
- `Papers.«arxiv-2604.25066».ae_eq_of_forall_laplace_eq`
- `Papers.«arxiv-2604.25066».microcanonicalPartition_add_ae_eq_convolution`
- `Papers.«arxiv-2604.25066».microcanonicalPartition_add_eq_convolution`

## Source correspondence

- Section 2.3, Proposition 2.1 (`\label{prop:integrar f(H)}`): energy-weighted integration
- Section 2.3, Corollary 1: phase-space integral for `𝒵`
- Section 2.3, Proposition 2.2: multiplicativity `𝒵 = 𝒵₁ · 𝒵₂`
- Section 2.3, Corollary 2 (`\label{EqConcolutivity}`, Eq. (6)): convolutivity `Ω = Ω₁ * Ω₂`
-/

public section

open Filter Function MeasureTheory Measure Module Set TauCeti
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2604_25066

/-! ### 1. Coarea Integration of Functions of the Hamiltonian -/

section EnergyIntegrationHelpers

private lemma norm_gradient_eq_norm_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (H : E → ℝ) (x : E) :
    ‖gradient H x‖ = ‖fderiv ℝ H x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

private lemma gradient_eq_zero_iff_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (H : E → ℝ) (x : E) :
    gradient H x = 0 ↔ fderiv ℝ H x = 0 := by
  rw [← norm_eq_zero, norm_gradient_eq_norm_fderiv, norm_eq_zero]

private lemma surjective_fderiv_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {H : E → ℝ} {x : E} (hx : fderiv ℝ H x ≠ 0) :
    Surjective (fderiv ℝ H x) :=
  surjective_of_ne_zero_of_finrank_eq_one (finrank_self ℝ) (f := (fderiv ℝ H x).toLinearMap)
    ((ContinuousLinearMap.coe_injective.ne_iff' ContinuousLinearMap.toLinearMap_zero).2 hx)

end EnergyIntegrationHelpers

section EnergyIntegration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma one_le_finrank_of_crit_null {H : E → ℝ}
    (hcrit : volume {x | gradient H x = 0} = 0) : 1 ≤ finrank ℝ E := by
  by_contra hlt
  have hrank : finrank ℝ E = 0 := by omega
  have hsub : Subsingleton E := Module.finrank_zero_iff.mp hrank
  have huniv : {x : E | gradient H x = 0} = Set.univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [huniv] at hcrit
  exact IsOpenPosMeasure.open_pos Set.univ isOpen_univ ⟨0, Set.mem_univ 0⟩ hcrit

private lemma restrict_levelSet_ae_eq_regular {H : E → ℝ} (hH : Differentiable ℝ H)
    (hdim : 1 ≤ finrank ℝ E) :
    ∀ᵐ E₀ : ℝ ∂volume,
      μHE[finrank ℝ E - 1].restrict ({x | fderiv ℝ H x ≠ 0} ∩ H ⁻¹' {E₀}) =
        μHE[finrank ℝ E - 1].restrict (H ⁻¹' {E₀}) := by
  have hcrit_fib :=
    Measure.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_hasFDerivWithinAt_zero
      (E := E) (F := ℝ) (volume : Measure ℝ) (f := H) (s := {x | fderiv ℝ H x = 0})
      (fun x hx ↦ by
        have h0 : fderiv ℝ H x = 0 := hx
        exact (h0 ▸ (hH x).hasFDerivAt).hasFDerivWithinAt)
      (by simpa only [finrank_self] using hdim)
  rw [finrank_self] at hcrit_fib
  filter_upwards [hcrit_fib] with E₀ hnull
  refine Measure.restrict_congr_set ?_
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · simp [Set.sdiff_eq_empty.mpr Set.inter_subset_right]
  · have hsub : H ⁻¹' {E₀} \ ({x | fderiv ℝ H x ≠ 0} ∩ H ⁻¹' {E₀}) =
        {x | fderiv ℝ H x = 0} ∩ H ⁻¹' {E₀} := by
      ext x
      simp [Set.mem_sdiff, Set.mem_inter_iff, and_comm]
    rw [hsub]
    exact hnull

private lemma volume_preimage_singleton_eq_zero {H : E → ℝ} (hH : Differentiable ℝ H)
    (hcrit : volume {x | gradient H x = 0} = 0) (E₀ : ℝ) :
    volume (H ⁻¹' {E₀}) = 0 := by
  have hcrit' : volume (Set.univ ∩ H ⁻¹' {E₀} ∩ {x | gradient H x = 0}) = 0 :=
    measure_mono_null Set.inter_subset_right hcrit
  have h := coarea_formula_measure hH (measurableSet_singleton E₀) MeasurableSet.univ hcrit'
  rw [Set.univ_inter, Measure.restrict_singleton, measure_singleton, zero_smul,
    lintegral_zero_measure] at h
  exact h

/-- The microcanonical partition function `E₀ ↦ microcanonicalPartition H E₀` of a differentiable
Hamiltonian `H` is Lebesgue almost-everywhere measurable on `ℝ`. -/
theorem aemeasurable_microcanonicalPartition {H : E → ℝ} (hH : Differentiable ℝ H) :
    AEMeasurable (microcanonicalPartition H) volume := by
  by_cases hdim : 1 ≤ finrank ℝ E
  · set R : Set E := {x | fderiv ℝ H x ≠ 0}
    have hR : MeasurableSet R :=
      (measurableSet_singleton 0).compl.preimage (measurable_fderiv ℝ H)
    have hlint := aemeasurable_setLIntegral_fiber_of_hasFDerivWithinAt (F := ℝ) (f := H)
      (g := fun x ↦ ‖fderiv ℝ H x‖ₑ⁻¹) (volume : Measure ℝ) hR.nullMeasurableSet
      (fun x _ ↦ (hH x).hasFDerivAt.hasFDerivWithinAt) (measurable_fderiv ℝ H).eNorm.inv
    rw [finrank_self] at hlint
    refine hlint.ennreal_toReal.congr ?_
    filter_upwards [restrict_levelSet_ae_eq_regular hH hdim] with E₀ hrest
    have hrest' : μHE[finrank ℝ E - 1].restrict (R ∩ H ⁻¹' {E₀}) =
        μHE[finrank ℝ E - 1].restrict (H ⁻¹' {E₀}) := hrest
    rw [microcanonicalPartition_eq_fderiv, ← hrest']
    have hfib : MeasurableSet (R ∩ H ⁻¹' {E₀}) :=
      hR.inter ((measurableSet_singleton E₀).preimage hH.continuous.measurable)
    have hae_lt : ∀ᵐ x ∂(μHE[finrank ℝ E - 1].restrict (R ∩ H ⁻¹' {E₀})),
        ‖fderiv ℝ H x‖ₑ⁻¹ < ∞ := by
      filter_upwards [ae_restrict_mem hfib] with x hx
      have hxne : fderiv ℝ H x ≠ 0 := hx.1
      refine ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr ?_)
      simpa [eNorm_eq_nnNorm] using hxne
    have hmeas : AEMeasurable (fun x : E ↦ ‖fderiv ℝ H x‖ₑ⁻¹)
        (μHE[finrank ℝ E - 1].restrict (R ∩ H ⁻¹' {E₀})) :=
      (measurable_fderiv ℝ H).eNorm.inv.aemeasurable
    rw [← integral_toReal hmeas hae_lt]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_inv, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]
  · have hrank : finrank ℝ E = 0 := by omega
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hrank
    have hzero : microcanonicalPartition H = fun _ ↦ (0 : ℝ) := by
      funext E₀
      rw [microcanonicalPartition_def]
      have hgrad : ∀ x : E, ‖gradient H x‖⁻¹ = 0 := fun x ↦ by
        rw [Subsingleton.elim (gradient H x) 0, norm_zero, inv_zero]
      simp_rw [hgrad]
      exact integral_zero _ _
    rw [hzero]
    exact aemeasurable_const

/-- Nonnegative core of energy-weighted coarea integration over `(0, ∞)`. -/
private lemma integral_comp_hamiltonian_nonneg {H : E → ℝ} (hH : Differentiable ℝ H)
    (hH_nonneg : ∀ x, 0 ≤ H x) (hcrit : volume {x | gradient H x = 0} = 0)
    {g : ℝ → ℝ≥0} (hg_meas : Measurable g)
    (hg_int : Integrable (fun x ↦ (g (H x) : ℝ)) volume) :
    IntegrableOn (fun E₀ ↦ (g E₀ : ℝ) * microcanonicalPartition H E₀) (Set.Ioi (0 : ℝ)) volume ∧
    ∫ x, (g (H x) : ℝ) =
      ∫ E₀ in Set.Ioi (0 : ℝ), (g E₀ : ℝ) * microcanonicalPartition H E₀ := by
  have hdim : 1 ≤ finrank ℝ E := one_le_finrank_of_crit_null hcrit
  set R : Set E := {x | fderiv ℝ H x ≠ 0}
  have hR : MeasurableSet R :=
    (measurableSet_singleton 0).compl.preimage (measurable_fderiv ℝ H)
  have hHI : MeasurableSet (H ⁻¹' Set.Ioi (0 : ℝ)) :=
    measurableSet_Ioi.preimage hH.continuous.measurable
  have hcrit' : volume Rᶜ = 0 := by
    have heq : Rᶜ = {x | gradient H x = 0} := by
      ext x
      simp only [R, mem_compl_iff, mem_ofPred_eq, not_not, gradient_eq_zero_iff_fderiv_eq_zero]
    rwa [heq]
  have hae_univ : (H ⁻¹' Set.Ioi (0 : ℝ) ∩ R : Set E) =ᵐ[volume] Set.univ := by
    rw [ae_eq_set]
    refine ⟨by simp, ?_⟩
    have hsub : Set.univ \ (H ⁻¹' Set.Ioi (0 : ℝ) ∩ R) ⊆ H ⁻¹' {0} ∪ Rᶜ := by
      intro x hx
      by_cases hxR : x ∈ R
      · left
        have hnot : ¬ (0 < H x) := fun hpos ↦ hx.2 ⟨hpos, hxR⟩
        exact le_antisymm (le_of_not_gt hnot) (hH_nonneg x)
      · exact Or.inr hxR
    exact measure_mono_null hsub
      (measure_union_null (volume_preimage_singleton_eq_zero hH hcrit 0) hcrit')
  let w : E → ℝ≥0 :=
    (H ⁻¹' Set.Ioi (0 : ℝ) ∩ R).indicator fun x ↦ g (H x) / ‖fderiv ℝ H x‖₊
  have hw_meas : Measurable w :=
    ((hg_meas.comp hH.continuous.measurable).div (measurable_fderiv ℝ H).nnNorm).indicator
      (hHI.inter hR)
  have hprod_eq : ∀ x ∈ R,
      (fderiv ℝ H x).adjoint.normDet * (w x : ℝ) =
        (H ⁻¹' Set.Ioi (0 : ℝ) ∩ R).indicator (fun y ↦ (g (H y) : ℝ)) x := by
    intro x hx
    dsimp only [w]
    by_cases hxI : x ∈ H ⁻¹' Set.Ioi (0 : ℝ) ∩ R
    · rw [indicator_of_mem hxI, indicator_of_mem hxI,
        ContinuousLinearMap.normDet_adjoint_eq_norm, NNReal.coe_div, coe_nnNorm,
        mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
    · rw [indicator_of_notMem hxI, indicator_of_notMem hxI, NNReal.coe_zero, mul_zero]
  have hw_int : IntegrableOn (fun x ↦ (fderiv ℝ H x).adjoint.normDet * (w x : ℝ)) R volume := by
    have hint_ind : IntegrableOn
        ((H ⁻¹' Set.Ioi (0 : ℝ) ∩ R).indicator (fun y ↦ (g (H y) : ℝ))) R volume :=
      (hg_int.integrableOn.integrable_indicator (hHI.inter hR)).integrableOn
    exact hint_ind.congr_fun (fun x hx ↦ (hprod_eq x hx).symm) hR
  have houter_raw := integrable_setIntegral_fiber_of_integrable_normDet_adjoint_fderiv_mul
    (f := H) hR.nullMeasurableSet (fun x _ ↦ hH x)
    (fun _ hx ↦ surjective_fderiv_of_ne_zero hx) hw_meas hw_int
  have hcoarea := integral_normDet_adjoint_fderiv_mul_eq_integral_setIntegral_fiber
    (f := H) hR.nullMeasurableSet (fun x _ ↦ hH x)
    (fun _ hx ↦ surjective_fderiv_of_ne_zero hx) hw_meas hw_int
  rw [finrank_self] at houter_raw hcoarea
  have houter_ae : (fun E₀ ↦ ∫ x in R ∩ H ⁻¹' {E₀}, (w x : ℝ) ∂μHE[finrank ℝ E - 1]) =ᵐ[volume]
      (Set.Ioi (0 : ℝ)).indicator (fun E₀ ↦ (g E₀ : ℝ) * microcanonicalPartition H E₀) := by
    filter_upwards [restrict_levelSet_ae_eq_regular hH hdim] with E₀ hrest
    have hfib : MeasurableSet (R ∩ H ⁻¹' {E₀}) :=
      hR.inter ((measurableSet_singleton E₀).preimage hH.continuous.measurable)
    by_cases hE₀ : E₀ ∈ Set.Ioi (0 : ℝ)
    · rw [indicator_of_mem hE₀]
      have hcongr : EqOn (fun x ↦ (w x : ℝ)) (fun x ↦ (g E₀ : ℝ) * ‖fderiv ℝ H x‖⁻¹)
          (R ∩ H ⁻¹' {E₀}) := by
        intro x hx
        have hHx : H x = E₀ := hx.2
        have hxI : x ∈ H ⁻¹' Set.Ioi (0 : ℝ) ∩ R := ⟨by rwa [mem_preimage, hHx], hx.1⟩
        dsimp only [w]
        rw [indicator_of_mem hxI, hHx, NNReal.coe_div, coe_nnNorm, div_eq_mul_inv]
      rw [setIntegral_congr_fun hfib hcongr, integral_const_mul, hrest,
        microcanonicalPartition_eq_fderiv]
    · rw [indicator_of_notMem hE₀]
      have hcongr : EqOn (fun x ↦ (w x : ℝ)) (fun _ ↦ (0 : ℝ)) (R ∩ H ⁻¹' {E₀}) := by
        intro x hx
        have hHx : H x = E₀ := hx.2
        have hxI : x ∉ H ⁻¹' Set.Ioi (0 : ℝ) ∩ R := fun h' ↦ hE₀ (hHx ▸ h'.1)
        dsimp only [w]
        rw [indicator_of_notMem hxI, NNReal.coe_zero]
      rw [setIntegral_congr_fun hfib hcongr, integral_zero]
  have houter_int : IntegrableOn
      (fun E₀ ↦ (g E₀ : ℝ) * microcanonicalPartition H E₀) (Set.Ioi (0 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mp (houter_raw.congr houter_ae)
  have hlhs : ∫ x in R, (fderiv ℝ H x).adjoint.normDet * (w x : ℝ) = ∫ x, (g (H x) : ℝ) := by
    rw [setIntegral_congr_fun hR hprod_eq, integral_indicator (hHI.inter hR),
      Measure.restrict_restrict (hHI.inter hR)]
    have hset : (H ⁻¹' Set.Ioi (0 : ℝ) ∩ R) ∩ R = H ⁻¹' Set.Ioi (0 : ℝ) ∩ R := by
      rw [Set.inter_assoc, Set.inter_self]
    rw [hset, setIntegral_congr_set hae_univ, setIntegral_univ]
  have hrhs : ∫ E₀, ∫ x in R ∩ H ⁻¹' {E₀}, (w x : ℝ) ∂μHE[finrank ℝ E - 1] =
      ∫ E₀ in Set.Ioi (0 : ℝ), (g E₀ : ℝ) * microcanonicalPartition H E₀ := by
    rw [integral_congr_ae houter_ae, integral_indicator measurableSet_Ioi]
  rw [hlhs, hrhs] at hcoarea
  exact ⟨houter_int, hcoarea⟩

/-- Signed energy-weighted coarea integration over `(0, ∞)` by splitting `f = f⁺ - f⁻`. -/
private lemma integral_comp_hamiltonian_signed {H : E → ℝ} (hH : Differentiable ℝ H)
    (hH_nonneg : ∀ x, 0 ≤ H x) (hcrit : volume {x | gradient H x = 0} = 0)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hint : Integrable (fun x ↦ f (H x)) volume) :
    IntegrableOn (fun E₀ ↦ f E₀ * microcanonicalPartition H E₀) (Set.Ioi (0 : ℝ)) volume ∧
    ∫ x, f (H x) = ∫ E₀ in Set.Ioi (0 : ℝ), f E₀ * microcanonicalPartition H E₀ := by
  let gpos : ℝ → ℝ≥0 := fun E₀ ↦ Real.toNNReal (f E₀)
  let gneg : ℝ → ℝ≥0 := fun E₀ ↦ Real.toNNReal (-f E₀)
  have hgp_m : Measurable gpos := hf_meas.real_toNNReal
  have hgn_m : Measurable gneg := hf_meas.neg.real_toNNReal
  have hgp_i : Integrable (fun x ↦ (gpos (H x) : ℝ)) volume := by
    simpa only [gpos, Real.coe_toNNReal'] using hint.pos_part
  have hgn_i : Integrable (fun x ↦ (gneg (H x) : ℝ)) volume := by
    have hneg : Integrable (fun x ↦ -f (H x)) volume := hint.neg
    simpa only [gneg, Real.coe_toNNReal'] using hneg.pos_part
  obtain ⟨hp_int, hp_eq⟩ := integral_comp_hamiltonian_nonneg hH hH_nonneg hcrit hgp_m hgp_i
  obtain ⟨hn_int, hn_eq⟩ := integral_comp_hamiltonian_nonneg hH hH_nonneg hcrit hgn_m hgn_i
  have hf_split : ∀ E₀ : ℝ, f E₀ = (gpos E₀ : ℝ) - (gneg E₀ : ℝ) := fun E₀ ↦ by
    dsimp only [gpos, gneg]
    rw [Real.coe_toNNReal', Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]
  refine ⟨?_, ?_⟩
  · refine (hp_int.sub hn_int).congr (Eventually.of_forall fun E₀ ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [← sub_mul, ← hf_split E₀]
  · calc
      ∫ x, f (H x)
          = ∫ x, ((gpos (H x) : ℝ) - (gneg (H x) : ℝ)) :=
            integral_congr_ae (Eventually.of_forall fun x ↦ hf_split (H x))
      _ = (∫ x, (gpos (H x) : ℝ)) - ∫ x, (gneg (H x) : ℝ) := integral_sub hgp_i hgn_i
      _ = (∫ E₀ in Set.Ioi (0 : ℝ), (gpos E₀ : ℝ) * microcanonicalPartition H E₀) -
            ∫ E₀ in Set.Ioi (0 : ℝ), (gneg E₀ : ℝ) * microcanonicalPartition H E₀ := by
            rw [hp_eq, hn_eq]
      _ = ∫ E₀ in Set.Ioi (0 : ℝ),
            ((gpos E₀ : ℝ) * microcanonicalPartition H E₀ -
              (gneg E₀ : ℝ) * microcanonicalPartition H E₀) :=
            (integral_sub hp_int hn_int).symm
      _ = ∫ E₀ in Set.Ioi (0 : ℝ), f E₀ * microcanonicalPartition H E₀ := by
            refine integral_congr_ae (Eventually.of_forall fun E₀ ↦ ?_)
            dsimp only
            rw [← sub_mul, ← hf_split E₀]

/-- Integrability of `E₀ ↦ f E₀ * microcanonicalPartition H E₀` on `(0, ∞)` when `f ∘ H` is
integrable on phase space for a differentiable nonnegative Hamiltonian `H` with null critical
set. -/
theorem integrableOn_mul_microcanonicalPartition {H : E → ℝ} (hH : Differentiable ℝ H)
    (hH_nonneg : ∀ x, 0 ≤ H x) (hcrit : volume {x | gradient H x = 0} = 0)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hint : Integrable (fun x ↦ f (H x)) volume) :
    IntegrableOn (fun E₀ ↦ f E₀ * microcanonicalPartition H E₀) (Set.Ioi (0 : ℝ)) volume :=
  (integral_comp_hamiltonian_signed hH hH_nonneg hcrit hf_meas hint).1

/-- **Energy-weighted integration via the microcanonical partition function**:
for a differentiable nonnegative Hamiltonian `H` with null critical set and a measurable function
`f : ℝ → ℝ` with `f ∘ H` Lebesgue integrable,
`∫ x, f (H x) = ∫ E₀ in Set.Ioi 0, f E₀ * microcanonicalPartition H E₀`. -/
theorem integral_comp_hamiltonian {H : E → ℝ} (hH : Differentiable ℝ H)
    (hH_nonneg : ∀ x, 0 ≤ H x) (hcrit : volume {x | gradient H x = 0} = 0)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hint : Integrable (fun x ↦ f (H x)) volume) :
    ∫ x, f (H x) = ∫ E₀ in Set.Ioi (0 : ℝ), f E₀ * microcanonicalPartition H E₀ :=
  (integral_comp_hamiltonian_signed hH hH_nonneg hcrit hf_meas hint).2

/-- **Phase-space integral representation of the canonical partition function**: for a
differentiable nonnegative Hamiltonian `H` with null critical set and `β : ℝ` such that
`x ↦ exp (-(β * H x))` is integrable, `canonicalPartition H β = ∫ x, exp (-(β * H x))`. -/
theorem canonicalPartition_eq_integral_exp {H : E → ℝ} (hH : Differentiable ℝ H)
    (hH_nonneg : ∀ x, 0 ≤ H x) (hcrit : volume {x | gradient H x = 0} = 0)
    {β : ℝ} (hint : Integrable (fun x ↦ Real.exp (-(β * H x))) volume) :
    canonicalPartition H β = ∫ x, Real.exp (-(β * H x)) := by
  have h := integral_comp_hamiltonian hH hH_nonneg hcrit
    (f := fun E₀ ↦ Real.exp (-(β * E₀))) (by fun_prop) hint
  rw [canonicalPartition_def, h]
  refine integral_congr_ae (Eventually.of_forall fun E₀ ↦ ?_)
  exact mul_comm _ _

end EnergyIntegration

/-! ### 2. Compound Hamiltonians and Multiplicativity of the Canonical Partition Function -/

section CompoundCalculus

private lemma compoundHamiltonian_eq {E₁ E₂ : Type*} (H₁ : E₁ → ℝ) (H₂ : E₂ → ℝ) :
    compoundHamiltonian H₁ H₂ = fun x ↦ H₁ x.ofLp.1 + H₂ x.ofLp.2 :=
  funext (compoundHamiltonian_apply H₁ H₂)

private def withLpFst (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : WithLp 2 (E₁ × E₂) →L[ℝ] E₁ :=
  (ContinuousLinearMap.fst ℝ E₁ E₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap

private def withLpSnd (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : WithLp 2 (E₁ × E₂) →L[ℝ] E₂ :=
  (ContinuousLinearMap.snd ℝ E₁ E₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap

/-- The compound Hamiltonian of two differentiable Hamiltonians is differentiable. -/
theorem differentiable_compoundHamiltonian {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₁ : E₁ → ℝ} {H₂ : E₂ → ℝ}
    (hH₁ : Differentiable ℝ H₁) (hH₂ : Differentiable ℝ H₂) :
    Differentiable ℝ (compoundHamiltonian H₁ H₂) := by
  rw [compoundHamiltonian_eq]
  exact (hH₁.comp (withLpFst E₁ E₂).differentiable).add (hH₂.comp (withLpSnd E₁ E₂).differentiable)

/-- The compound Hamiltonian of two `Cⁿ` Hamiltonians is `Cⁿ`. -/
theorem contDiff_compoundHamiltonian {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {n : WithTop ℕ∞} {H₁ : E₁ → ℝ} {H₂ : E₂ → ℝ}
    (hH₁ : ContDiff ℝ n H₁) (hH₂ : ContDiff ℝ n H₂) :
    ContDiff ℝ n (compoundHamiltonian H₁ H₂) := by
  rw [compoundHamiltonian_eq]
  exact (hH₁.comp (withLpFst E₁ E₂).contDiff).add (hH₂.comp (withLpSnd E₁ E₂).contDiff)

/-- The gradient of `compoundHamiltonian H₁ H₂` at `x` splits componentwise as
`(gradient H₁ x.ofLp.1, gradient H₂ x.ofLp.2)`. -/
theorem gradient_compoundHamiltonian {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {H₁ : E₁ → ℝ} {H₂ : E₂ → ℝ} {x : WithLp 2 (E₁ × E₂)}
    (hH₁ : DifferentiableAt ℝ H₁ x.ofLp.1) (hH₂ : DifferentiableAt ℝ H₂ x.ofLp.2) :
    gradient (compoundHamiltonian H₁ H₂) x =
      WithLp.toLp 2 (gradient H₁ x.ofLp.1, gradient H₂ x.ofLp.2) := by
  have hd₁ : HasFDerivAt (fun y ↦ H₁ (withLpFst E₁ E₂ y))
      ((InnerProductSpace.toDual ℝ E₁ (gradient H₁ x.ofLp.1)).comp (withLpFst E₁ E₂)) x :=
    (hasGradientAt_iff_hasFDerivAt.mp hH₁.hasGradientAt).comp x (withLpFst E₁ E₂).hasFDerivAt
  have hd₂ : HasFDerivAt (fun y ↦ H₂ (withLpSnd E₁ E₂ y))
      ((InnerProductSpace.toDual ℝ E₂ (gradient H₂ x.ofLp.2)).comp (withLpSnd E₁ E₂)) x :=
    (hasGradientAt_iff_hasFDerivAt.mp hH₂.hasGradientAt).comp x (withLpSnd E₁ E₂).hasFDerivAt
  have hsum : HasFDerivAt (compoundHamiltonian H₁ H₂)
      ((InnerProductSpace.toDual ℝ E₁ (gradient H₁ x.ofLp.1)).comp (withLpFst E₁ E₂) +
        (InnerProductSpace.toDual ℝ E₂ (gradient H₂ x.ofLp.2)).comp (withLpSnd E₁ E₂)) x := by
    rw [compoundHamiltonian_eq]
    exact hd₁.add hd₂
  have hdual :
      (InnerProductSpace.toDual ℝ E₁ (gradient H₁ x.ofLp.1)).comp (withLpFst E₁ E₂) +
          (InnerProductSpace.toDual ℝ E₂ (gradient H₂ x.ofLp.2)).comp (withLpSnd E₁ E₂) =
        InnerProductSpace.toDual ℝ (WithLp 2 (E₁ × E₂))
          (WithLp.toLp 2 (gradient H₁ x.ofLp.1, gradient H₂ x.ofLp.2)) := by
    ext v
    simp [withLpFst, withLpSnd, WithLp.prod_inner_apply]
  rw [hdual] at hsum
  exact (hasGradientAt_iff_hasFDerivAt.mpr hsum).gradient

end CompoundCalculus

section CompoundMeasure

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]

/-- If `H₁` and `H₂` are differentiable with Lebesgue-null critical sets, then the critical set of
`compoundHamiltonian H₁ H₂` is also Lebesgue-null. -/
theorem volume_gradient_eq_zero_compoundHamiltonian {H₁ : E₁ → ℝ} {H₂ : E₂ → ℝ}
    (hH₁ : Differentiable ℝ H₁) (hH₂ : Differentiable ℝ H₂)
    (hcrit₁ : volume {x₁ | gradient H₁ x₁ = 0} = 0)
    (hcrit₂ : volume {x₂ | gradient H₂ x₂ = 0} = 0) :
    volume {x | gradient (compoundHamiltonian H₁ H₂) x = 0} = 0 := by
  let S₁ : Set E₁ := {x₁ | gradient H₁ x₁ = 0}
  let S₂ : Set E₂ := {x₂ | gradient H₂ x₂ = 0}
  have hpre : {x : WithLp 2 (E₁ × E₂) | gradient (compoundHamiltonian H₁ H₂) x = 0} =
      (MeasurableEquiv.toLp 2 (E₁ × E₂)).symm ⁻¹' (S₁ ×ˢ S₂) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, S₁, S₂,
      gradient_compoundHamiltonian (hH₁ x.ofLp.1) (hH₂ x.ofLp.2)]
    constructor
    · intro h
      have h' := congrArg WithLp.ofLp h
      exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
    · rintro ⟨h1, h2⟩
      simp only [MeasurableEquiv.toLp_symm_apply] at h1 h2
      change WithLp.toLp 2 (gradient H₁ x.ofLp.1, gradient H₂ x.ofLp.2) =
        WithLp.toLp 2 ((0 : E₁), (0 : E₂))
      rw [h1, h2]
  rw [hpre, (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E₁ E₂).measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, hcrit₁, hcrit₂, zero_mul]

/-- If `x₁ ↦ exp (-(β * H₁ x₁))` and `x₂ ↦ exp (-(β * H₂ x₂))` are integrable, then so is the
Boltzmann weight `x ↦ exp (-(β * compoundHamiltonian H₁ H₂ x))` on the compound phase space. -/
theorem integrable_exp_compoundHamiltonian {H₁ : E₁ → ℝ} {H₂ : E₂ → ℝ} {β : ℝ}
    (hint₁ : Integrable (fun x₁ ↦ Real.exp (-(β * H₁ x₁))) volume)
    (hint₂ : Integrable (fun x₂ ↦ Real.exp (-(β * H₂ x₂))) volume) :
    Integrable (fun x ↦ Real.exp (-(β * compoundHamiltonian H₁ H₂ x))) volume := by
  have hprod : Integrable
      (fun p : E₁ × E₂ ↦ Real.exp (-(β * H₁ p.1)) * Real.exp (-(β * H₂ p.2))) volume := by
    rw [Measure.volume_eq_prod]
    exact hint₁.mul_prod hint₂
  have hprod' : Integrable
      (fun p : E₁ × E₂ ↦ Real.exp (-(β * (H₁ p.1 + H₂ p.2)))) volume := by
    refine hprod.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  have hcomp :=
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E₁ E₂).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (E₁ × E₂)).symm.measurableEmbedding |>.mpr hprod'
  refine hcomp.congr (Eventually.of_forall fun x ↦ ?_)
  simp [compoundHamiltonian_apply]

/-- **Multiplicativity of the canonical partition function**: for differentiable nonnegative
Hamiltonians `H₁` and `H₂` with null critical sets and integrable Boltzmann weights at `β`,
`canonicalPartition (compoundHamiltonian H₁ H₂) β` equals
`canonicalPartition H₁ β * canonicalPartition H₂ β`. -/
theorem canonicalPartition_add_eq_mul {H₁ : E₁ → ℝ} {H₂ : E₂ → ℝ}
    (hH₁ : Differentiable ℝ H₁) (hH₂ : Differentiable ℝ H₂)
    (hH₁_nonneg : ∀ x₁, 0 ≤ H₁ x₁) (hH₂_nonneg : ∀ x₂, 0 ≤ H₂ x₂)
    (hcrit₁ : volume {x₁ | gradient H₁ x₁ = 0} = 0)
    (hcrit₂ : volume {x₂ | gradient H₂ x₂ = 0} = 0)
    {β : ℝ}
    (hint₁ : Integrable (fun x₁ ↦ Real.exp (-(β * H₁ x₁))) volume)
    (hint₂ : Integrable (fun x₂ ↦ Real.exp (-(β * H₂ x₂))) volume) :
    canonicalPartition (compoundHamiltonian H₁ H₂) β =
      canonicalPartition H₁ β * canonicalPartition H₂ β := by
  have hH₁₂ : Differentiable ℝ (compoundHamiltonian H₁ H₂) :=
    differentiable_compoundHamiltonian hH₁ hH₂
  have hH₁₂_nonneg : ∀ x, 0 ≤ compoundHamiltonian H₁ H₂ x := fun x ↦ by
    rw [compoundHamiltonian_apply]
    exact add_nonneg (hH₁_nonneg x.ofLp.1) (hH₂_nonneg x.ofLp.2)
  have hcrit₁₂ : volume {x | gradient (compoundHamiltonian H₁ H₂) x = 0} = 0 :=
    volume_gradient_eq_zero_compoundHamiltonian hH₁ hH₂ hcrit₁ hcrit₂
  have hint₁₂ : Integrable (fun x ↦ Real.exp (-(β * compoundHamiltonian H₁ H₂ x))) volume :=
    integrable_exp_compoundHamiltonian hint₁ hint₂
  rw [canonicalPartition_eq_integral_exp hH₁₂ hH₁₂_nonneg hcrit₁₂ hint₁₂,
    canonicalPartition_eq_integral_exp hH₁ hH₁_nonneg hcrit₁ hint₁,
    canonicalPartition_eq_integral_exp hH₂ hH₂_nonneg hcrit₂ hint₂]
  have heq : ∫ x : WithLp 2 (E₁ × E₂), Real.exp (-(β * compoundHamiltonian H₁ H₂ x)) =
      ∫ p : E₁ × E₂, Real.exp (-(β * H₁ p.1)) * Real.exp (-(β * H₂ p.2)) := by
    have hmp :=
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E₁ E₂).integral_comp'
        (g := fun p : E₁ × E₂ ↦ Real.exp (-(β * H₁ p.1)) * Real.exp (-(β * H₂ p.2)))
    rw [← hmp]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [compoundHamiltonian_apply, MeasurableEquiv.toLp_symm_apply, ← Real.exp_add]
    congr 1
    ring
  rw [heq, Measure.volume_eq_prod]
  exact integral_prod_mul (fun x₁ ↦ Real.exp (-(β * H₁ x₁))) (fun x₂ ↦ Real.exp (-(β * H₂ x₂)))

end CompoundMeasure

/-! ### 3. Half-Line Convolution Laplace Transform and Uniqueness -/

section HalfLineLaplace

private lemma convolution_indicator_exp_eq (Ω₁ Ω₂ : ℝ → ℝ) (β : ℝ) :
    convolution
        ((Set.Ioi (0 : ℝ)).indicator fun t ↦ Ω₁ t * Real.exp (-(β * t)))
        ((Set.Ioi (0 : ℝ)).indicator fun t ↦ Ω₂ t * Real.exp (-(β * t)))
        (ContinuousLinearMap.mul ℝ ℝ) volume =
      (Set.Ioi (0 : ℝ)).indicator
        (fun E ↦ halfLineConvolution Ω₁ Ω₂ E * Real.exp (-(β * E))) := by
  funext E
  rw [convolution_def]
  by_cases hE : E ∈ Set.Ioi (0 : ℝ)
  · rw [indicator_of_mem hE, halfLineConvolution_def]
    have hfun : (fun t : ℝ ↦
        (ContinuousLinearMap.mul ℝ ℝ)
          ((Set.Ioi (0 : ℝ)).indicator (fun s ↦ Ω₁ s * Real.exp (-(β * s))) t)
          ((Set.Ioi (0 : ℝ)).indicator (fun s ↦ Ω₂ s * Real.exp (-(β * s))) (E - t))) =
        (Set.Ioo (0 : ℝ) E).indicator
          (fun t ↦ (Ω₁ t * Ω₂ (E - t)) * Real.exp (-(β * E))) := by
      funext t
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) E
      · have ht0 : t ∈ Set.Ioi (0 : ℝ) := ht.1
        have htE : E - t ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr ht.2
        rw [indicator_of_mem ht, indicator_of_mem ht0, indicator_of_mem htE,
          ContinuousLinearMap.mul_apply']
        have hexp : Real.exp (-(β * t)) * Real.exp (-(β * (E - t))) = Real.exp (-(β * E)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          Ω₁ t * Real.exp (-(β * t)) * (Ω₂ (E - t) * Real.exp (-(β * (E - t))))
              = (Ω₁ t * Ω₂ (E - t)) * (Real.exp (-(β * t)) * Real.exp (-(β * (E - t)))) := by
                ring
          _ = (Ω₁ t * Ω₂ (E - t)) * Real.exp (-(β * E)) := by rw [hexp]
      · rw [indicator_of_notMem ht, ContinuousLinearMap.mul_apply']
        by_cases ht0 : t ∈ Set.Ioi (0 : ℝ)
        · have hnot : E - t ∉ Set.Ioi (0 : ℝ) := fun h ↦ ht ⟨ht0, sub_pos.mp h⟩
          rw [indicator_of_notMem hnot, mul_zero]
        · rw [indicator_of_notMem ht0, zero_mul]
    rw [hfun, integral_indicator measurableSet_Ioo, integral_mul_const,
      setIntegral_congr_set Ioo_ae_eq_Ioc]
  · rw [indicator_of_notMem hE]
    have hE_le : E ≤ 0 := le_of_not_gt hE
    have hzero : (fun t : ℝ ↦
        (ContinuousLinearMap.mul ℝ ℝ)
          ((Set.Ioi (0 : ℝ)).indicator (fun s ↦ Ω₁ s * Real.exp (-(β * s))) t)
          ((Set.Ioi (0 : ℝ)).indicator (fun s ↦ Ω₂ s * Real.exp (-(β * s))) (E - t))) =
        fun _ ↦ (0 : ℝ) := by
      funext t
      rw [ContinuousLinearMap.mul_apply']
      by_cases ht0 : t ∈ Set.Ioi (0 : ℝ)
      · have hnot : E - t ∉ Set.Ioi (0 : ℝ) := by
          rw [mem_Ioi, not_lt]
          linarith [mem_Ioi.mp ht0]
        rw [indicator_of_notMem hnot, mul_zero]
      · rw [indicator_of_notMem ht0, zero_mul]
    rw [hzero, integral_zero]

/-- If `E ↦ Ω₁ E * exp (-(β * E))` and `E ↦ Ω₂ E * exp (-(β * E))` are integrable on `(0, ∞)`,
then so is `E ↦ halfLineConvolution Ω₁ Ω₂ E * exp (-(β * E))`. -/
theorem integrableOn_halfLineConvolution_mul_exp {Ω₁ Ω₂ : ℝ → ℝ} {β : ℝ}
    (hΩ₁ : IntegrableOn (fun E ↦ Ω₁ E * Real.exp (-(β * E))) (Set.Ioi (0 : ℝ)) volume)
    (hΩ₂ : IntegrableOn (fun E ↦ Ω₂ E * Real.exp (-(β * E))) (Set.Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun E ↦ halfLineConvolution Ω₁ Ω₂ E * Real.exp (-(β * E)))
      (Set.Ioi (0 : ℝ)) volume := by
  have hf₁ := hΩ₁.integrable_indicator measurableSet_Ioi
  have hf₂ := hΩ₂.integrable_indicator measurableSet_Ioi
  have hconv := hf₁.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf₂
  rw [convolution_indicator_exp_eq] at hconv
  exact (integrable_indicator_iff measurableSet_Ioi).mp hconv

/-- **Laplace transform of a half-line convolution**: the Laplace integral of
`halfLineConvolution Ω₁ Ω₂` on `(0, ∞)` equals the product of the Laplace integrals of `Ω₁` and
`Ω₂`. -/
theorem integral_halfLineConvolution_mul_exp {Ω₁ Ω₂ : ℝ → ℝ} {β : ℝ}
    (hΩ₁ : IntegrableOn (fun E ↦ Ω₁ E * Real.exp (-(β * E))) (Set.Ioi (0 : ℝ)) volume)
    (hΩ₂ : IntegrableOn (fun E ↦ Ω₂ E * Real.exp (-(β * E))) (Set.Ioi (0 : ℝ)) volume) :
    ∫ E in Set.Ioi (0 : ℝ), halfLineConvolution Ω₁ Ω₂ E * Real.exp (-(β * E)) =
      (∫ E in Set.Ioi (0 : ℝ), Ω₁ E * Real.exp (-(β * E))) *
        (∫ E in Set.Ioi (0 : ℝ), Ω₂ E * Real.exp (-(β * E))) := by
  have hf₁ := hΩ₁.integrable_indicator measurableSet_Ioi
  have hf₂ := hΩ₂.integrable_indicator measurableSet_Ioi
  have hconv := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf₁ hf₂
  rw [convolution_indicator_exp_eq, ContinuousLinearMap.mul_apply',
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Ioi] at hconv
  exact hconv

/-- **Uniqueness of nonnegative densities on `(0, ∞)` from their Laplace transforms**:
if `f` and `g` are nonnegative on `(0, ∞)`, exponentially weighted integrable at `β₀`, and have
identical Laplace integrals at `β₀ + t` for all `t ≥ 0`, then `f = g` almost everywhere on
`(0, ∞)`. -/
theorem ae_eq_of_forall_laplace_eq {f g : ℝ → ℝ} {β₀ : ℝ}
    (hf_nn : ∀ E ∈ Set.Ioi (0 : ℝ), 0 ≤ f E)
    (hg_nn : ∀ E ∈ Set.Ioi (0 : ℝ), 0 ≤ g E)
    (hf_int : IntegrableOn (fun E ↦ f E * Real.exp (-(β₀ * E))) (Set.Ioi (0 : ℝ)) volume)
    (hg_int : IntegrableOn (fun E ↦ g E * Real.exp (-(β₀ * E))) (Set.Ioi (0 : ℝ)) volume)
    (hlap : ∀ t : ℝ, 0 ≤ t →
      ∫ E in Set.Ioi (0 : ℝ), f E * Real.exp (-((β₀ + t) * E)) =
        ∫ E in Set.Ioi (0 : ℝ), g E * Real.exp (-((β₀ + t) * E))) :
    f =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g := by
  set μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let wf : ℝ → ℝ≥0∞ := fun E ↦ ENNReal.ofReal (f E * Real.exp (-(β₀ * E)))
  let wg : ℝ → ℝ≥0∞ := fun E ↦ ENNReal.ofReal (g E * Real.exp (-(β₀ * E)))
  let ρf : Measure ℝ := μ₀.withDensity wf
  let ρg : Measure ℝ := μ₀.withDensity wg
  have hwf_meas : AEMeasurable wf μ₀ := hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hwg_meas : AEMeasurable wg μ₀ := hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hfin_of_int : ∀ {h : ℝ → ℝ},
      (∀ E ∈ Set.Ioi (0 : ℝ), 0 ≤ h E) →
      IntegrableOn (fun E ↦ h E * Real.exp (-(β₀ * E))) (Set.Ioi (0 : ℝ)) volume →
      IsFiniteMeasure (μ₀.withDensity fun E ↦ ENNReal.ofReal (h E * Real.exp (-(β₀ * E)))) := by
    intro h hh_nn hh_int
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hcongr : ∫⁻ E in Set.Ioi (0 : ℝ), ENNReal.ofReal (h E * Real.exp (-(β₀ * E))) =
        ∫⁻ E in Set.Ioi (0 : ℝ), ‖h E * Real.exp (-(β₀ * E))‖ₑ :=
      setLIntegral_congr_fun measurableSet_Ioi fun E hE ↦
        (Real.eNorm_of_nonneg (mul_nonneg (hh_nn E hE) (Real.exp_pos _).le)).symm
    rw [hcongr]
    exact hh_int.2
  have hρf_fin : IsFiniteMeasure ρf := hfin_of_int hf_nn hf_int
  have hρg_fin : IsFiniteMeasure ρg := hfin_of_int hg_nn hg_int
  let μf : Measure ℝ≥0 := ρf.map Real.toNNReal
  let μg : Measure ℝ≥0 := ρg.map Real.toNNReal
  have hμf_fin : IsFiniteMeasure μf := Measure.isFiniteMeasure_map ρf Real.toNNReal
  have hμg_fin : IsFiniteMeasure μg := Measure.isFiniteMeasure_map ρg Real.toNNReal
  have hlap_map : ∀ {h : ℝ → ℝ} (hh_nn : ∀ E ∈ Set.Ioi (0 : ℝ), 0 ≤ h E)
      (hh_int : IntegrableOn (fun E ↦ h E * Real.exp (-(β₀ * E))) (Set.Ioi (0 : ℝ)) volume)
      (t : ℝ),
      ∫ x : ℝ≥0, Real.exp (-t * (x : ℝ))
          ∂((μ₀.withDensity fun E ↦
            ENNReal.ofReal (h E * Real.exp (-(β₀ * E)))).map Real.toNNReal) =
        ∫ E in Set.Ioi (0 : ℝ), h E * Real.exp (-((β₀ + t) * E)) := by
    intro h hh_nn hh_int t
    have hcont : Continuous (fun x : ℝ≥0 ↦ Real.exp (-t * (x : ℝ))) :=
      Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
    rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hcont.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀
        hh_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioi fun E hE ↦ ?_
    have hE_pos : 0 < E := hE
    rw [smul_eq_mul,
      ENNReal.toReal_ofReal (mul_nonneg (hh_nn E hE) (Real.exp_pos _).le),
      Real.coe_toNNReal E hE_pos.le, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hmap_eq : μf = μg := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    rw [hlap_map hf_nn hf_int t, hlap_map hg_nn hg_int t]
    exact hlap t ht
  have hρ_eq : ρf = ρg := by
    ext S hS
    let T : Set ℝ≥0 := ((↑) : ℝ≥0 → ℝ) ⁻¹' (S ∩ Set.Ioi (0 : ℝ))
    have hT : MeasurableSet T :=
      (hS.inter measurableSet_Ioi).preimage NNReal.continuous_coe.measurable
    have hpre : Real.toNNReal ⁻¹' T = S ∩ Set.Ioi (0 : ℝ) := by
      ext x
      simp only [T, mem_preimage, mem_inter_iff, mem_Ioi]
      constructor
      · rintro ⟨hxS, hxpos⟩
        have hx0 : 0 < x := by
          by_contra hle
          have hzero : (Real.toNNReal x : ℝ) = 0 := by
            rw [Real.toNNReal_of_nonpos (le_of_not_gt hle), NNReal.coe_zero]
          linarith
        rw [Real.coe_toNNReal x hx0.le] at hxS
        exact ⟨hxS, hx0⟩
      · rintro ⟨hxS, hx0⟩
        rw [Real.coe_toNNReal x hx0.le]
        exact ⟨hxS, hx0⟩
    have hρ_inter : ∀ (w : ℝ → ℝ≥0∞), (μ₀.withDensity w) S = (μ₀.withDensity w) (S ∩ Set.Ioi 0) :=
      fun w ↦ by
        rw [withDensity_apply _ hS, withDensity_apply _ (hS.inter measurableSet_Ioi),
          Measure.restrict_restrict hS, Measure.restrict_restrict (hS.inter measurableSet_Ioi),
          Set.inter_assoc, Set.inter_self]
    calc
      ρf S = ρf (S ∩ Set.Ioi 0) := hρ_inter wf
      _ = ρf (Real.toNNReal ⁻¹' T) := by rw [hpre]
      _ = μf T := (Measure.map_apply continuous_real_toNNReal.measurable hT).symm
      _ = μg T := by rw [hmap_eq]
      _ = ρg (Real.toNNReal ⁻¹' T) := Measure.map_apply continuous_real_toNNReal.measurable hT
      _ = ρg (S ∩ Set.Ioi 0) := by rw [hpre]
      _ = ρg S := (hρ_inter wg).symm
  have hwf_ae : wf =ᵐ[μ₀] wg :=
    (withDensity_eq_iff_of_sigmaFinite hwf_meas hwg_meas).mp hρ_eq
  filter_upwards [hwf_ae, ae_restrict_mem measurableSet_Ioi] with E hEq hE
  have h1 : f E * Real.exp (-(β₀ * E)) = g E * Real.exp (-(β₀ * E)) :=
    (ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg (hf_nn E hE) (Real.exp_pos _).le)
      (mul_nonneg (hg_nn E hE) (Real.exp_pos _).le)).mp hEq
  exact mul_right_cancel₀ (Real.exp_pos _).ne' h1

end HalfLineLaplace

/-! ### 4. Convolutivity of the Microcanonical Partition Function -/

section Convolutivity

private lemma integrable_exp_add_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {H : E → ℝ} (hH : Differentiable ℝ H) (hH_nonneg : ∀ x, 0 ≤ H x)
    {β₀ t : ℝ} (ht : 0 ≤ t)
    (hint : Integrable (fun x ↦ Real.exp (-(β₀ * H x))) volume) :
    Integrable (fun x ↦ Real.exp (-((β₀ + t) * H x))) volume := by
  refine hint.mono'
    (Real.continuous_exp.comp
      ((continuous_const.mul hH.continuous).neg)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hprod : 0 ≤ t * H x := mul_nonneg ht (hH_nonneg x)
  linarith

private lemma integrableOn_microcanonicalPartition_mul_exp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {H : E → ℝ} (hH : Differentiable ℝ H) (hH_nonneg : ∀ x, 0 ≤ H x)
    (hcrit : volume {x | gradient H x = 0} = 0) {β : ℝ}
    (hint : Integrable (fun x ↦ Real.exp (-(β * H x))) volume) :
    IntegrableOn (fun E₀ ↦ microcanonicalPartition H E₀ * Real.exp (-(β * E₀)))
      (Set.Ioi (0 : ℝ)) volume := by
  have h := integrableOn_mul_microcanonicalPartition hH hH_nonneg hcrit
    (f := fun E₀ ↦ Real.exp (-(β * E₀))) (by fun_prop) hint
  exact h.congr (Eventually.of_forall fun E₀ ↦ mul_comm _ _)

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]

/-- **Convolutivity of the microcanonical partition function (almost everywhere)**:
for differentiable nonnegative Hamiltonians `H₁` and `H₂` with null critical sets whose Boltzmann
weights are integrable at some inverse temperature `β₀`, the microcanonical partition function of
`compoundHamiltonian H₁ H₂` agrees almost everywhere on `(0, ∞)` with
`halfLineConvolution (microcanonicalPartition H₁) (microcanonicalPartition H₂)`. -/
theorem microcanonicalPartition_add_ae_eq_convolution {H₁ : E₁ → ℝ} {H₂ : E₂ → ℝ}
    (hH₁ : Differentiable ℝ H₁) (hH₂ : Differentiable ℝ H₂)
    (hH₁_nonneg : ∀ x₁, 0 ≤ H₁ x₁) (hH₂_nonneg : ∀ x₂, 0 ≤ H₂ x₂)
    (hcrit₁ : volume {x₁ | gradient H₁ x₁ = 0} = 0)
    (hcrit₂ : volume {x₂ | gradient H₂ x₂ = 0} = 0)
    (hβ₀ : ∃ β₀ : ℝ,
      Integrable (fun x₁ ↦ Real.exp (-(β₀ * H₁ x₁))) volume ∧
      Integrable (fun x₂ ↦ Real.exp (-(β₀ * H₂ x₂))) volume) :
    microcanonicalPartition (compoundHamiltonian H₁ H₂) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      halfLineConvolution (microcanonicalPartition H₁) (microcanonicalPartition H₂) := by
  obtain ⟨β₀, hint₁, hint₂⟩ := hβ₀
  have hH₁₂ : Differentiable ℝ (compoundHamiltonian H₁ H₂) :=
    differentiable_compoundHamiltonian hH₁ hH₂
  have hH₁₂_nonneg : ∀ x, 0 ≤ compoundHamiltonian H₁ H₂ x := fun x ↦ by
    rw [compoundHamiltonian_apply]
    exact add_nonneg (hH₁_nonneg x.ofLp.1) (hH₂_nonneg x.ofLp.2)
  have hcrit₁₂ : volume {x | gradient (compoundHamiltonian H₁ H₂) x = 0} = 0 :=
    volume_gradient_eq_zero_compoundHamiltonian hH₁ hH₂ hcrit₁ hcrit₂
  have hΩ₁_int := integrableOn_microcanonicalPartition_mul_exp hH₁ hH₁_nonneg hcrit₁ hint₁
  have hΩ₂_int := integrableOn_microcanonicalPartition_mul_exp hH₂ hH₂_nonneg hcrit₂ hint₂
  have hΩ₁₂_int := integrableOn_microcanonicalPartition_mul_exp hH₁₂ hH₁₂_nonneg hcrit₁₂
    (integrable_exp_compoundHamiltonian hint₁ hint₂)
  have hconv_int := integrableOn_halfLineConvolution_mul_exp hΩ₁_int hΩ₂_int
  have hconv_nn : ∀ E ∈ Set.Ioi (0 : ℝ),
      0 ≤ halfLineConvolution (microcanonicalPartition H₁) (microcanonicalPartition H₂) E :=
    fun E _ ↦ by
      rw [halfLineConvolution_def]
      exact integral_nonneg fun u ↦
        mul_nonneg (microcanonicalPartition_nonneg H₁ u)
          (microcanonicalPartition_nonneg H₂ (E - u))
  refine ae_eq_of_forall_laplace_eq
    (fun E _ ↦ microcanonicalPartition_nonneg _ E) hconv_nn hΩ₁₂_int hconv_int fun t ht ↦ ?_
  have hint₁_t := integrable_exp_add_nonneg hH₁ hH₁_nonneg ht hint₁
  have hint₂_t := integrable_exp_add_nonneg hH₂ hH₂_nonneg ht hint₂
  have hΩ₁_t := integrableOn_microcanonicalPartition_mul_exp hH₁ hH₁_nonneg hcrit₁ hint₁_t
  have hΩ₂_t := integrableOn_microcanonicalPartition_mul_exp hH₂ hH₂_nonneg hcrit₂ hint₂_t
  calc
    ∫ E in Set.Ioi (0 : ℝ),
        microcanonicalPartition (compoundHamiltonian H₁ H₂) E * Real.exp (-((β₀ + t) * E))
        = canonicalPartition (compoundHamiltonian H₁ H₂) (β₀ + t) :=
          (canonicalPartition_def _ _).symm
    _ = canonicalPartition H₁ (β₀ + t) * canonicalPartition H₂ (β₀ + t) :=
          canonicalPartition_add_eq_mul hH₁ hH₂ hH₁_nonneg hH₂_nonneg hcrit₁ hcrit₂
            hint₁_t hint₂_t
    _ = (∫ E in Set.Ioi (0 : ℝ), microcanonicalPartition H₁ E * Real.exp (-((β₀ + t) * E))) *
          (∫ E in Set.Ioi (0 : ℝ), microcanonicalPartition H₂ E * Real.exp (-((β₀ + t) * E))) := by
          rw [canonicalPartition_def, canonicalPartition_def]
    _ = ∫ E in Set.Ioi (0 : ℝ),
          halfLineConvolution (microcanonicalPartition H₁) (microcanonicalPartition H₂) E *
            Real.exp (-((β₀ + t) * E)) :=
          (integral_halfLineConvolution_mul_exp hΩ₁_t hΩ₂_t).symm

/-- **Convolutivity of the microcanonical partition function (pointwise on `(0, ∞)`)**:
under the hypotheses of `microcanonicalPartition_add_ae_eq_convolution` together with continuity on
`(0, ∞)` of both sides, the equality holds for every `E > 0`. -/
theorem microcanonicalPartition_add_eq_convolution {H₁ : E₁ → ℝ} {H₂ : E₂ → ℝ}
    (hH₁ : Differentiable ℝ H₁) (hH₂ : Differentiable ℝ H₂)
    (hH₁_nonneg : ∀ x₁, 0 ≤ H₁ x₁) (hH₂_nonneg : ∀ x₂, 0 ≤ H₂ x₂)
    (hcrit₁ : volume {x₁ | gradient H₁ x₁ = 0} = 0)
    (hcrit₂ : volume {x₂ | gradient H₂ x₂ = 0} = 0)
    (hβ₀ : ∃ β₀ : ℝ,
      Integrable (fun x₁ ↦ Real.exp (-(β₀ * H₁ x₁))) volume ∧
      Integrable (fun x₂ ↦ Real.exp (-(β₀ * H₂ x₂))) volume)
    (hcont₁₂ : ContinuousOn (microcanonicalPartition (compoundHamiltonian H₁ H₂))
      (Set.Ioi (0 : ℝ)))
    (hcont_conv : ContinuousOn
      (halfLineConvolution (microcanonicalPartition H₁) (microcanonicalPartition H₂))
      (Set.Ioi (0 : ℝ))) :
    ∀ E ∈ Set.Ioi (0 : ℝ),
      microcanonicalPartition (compoundHamiltonian H₁ H₂) E =
        halfLineConvolution (microcanonicalPartition H₁) (microcanonicalPartition H₂) E :=
  eqOn_open_of_ae_eq
    (microcanonicalPartition_add_ae_eq_convolution hH₁ hH₂ hH₁_nonneg hH₂_nonneg
      hcrit₁ hcrit₂ hβ₀)
    isOpen_Ioi hcont₁₂ hcont_conv

end Convolutivity

end Papers.arxiv_2604_25066
