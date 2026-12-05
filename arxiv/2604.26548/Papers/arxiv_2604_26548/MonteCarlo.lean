module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aada Hakula, Pauliina Hirvi, Nuutti Hyvönen,
   Altti Jääskeläinen, Ville Kolehmainen, "Projections for handling uncertainties and enabling
   domain truncation in diffuse optical tomography", arXiv:2604.26548 (v1),
   https://arxiv.org/abs/2604.26548. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diffuse Optical Tomography: Forward Model and Monte Carlo Weights

This module formalizes Sections 2.1–2.3 of *Projections for handling uncertainties and enabling
domain truncation in diffuse optical tomography* (`arXiv:2604.26548v1`), covering:

1. **Uniformly positive bounded optical coefficients (`L^\infty_+(\Omega)`)**: the set
   `Papers.arxiv_2604_26548.essPositiveBounded` in `MeasureTheory.Lp ℝ ⊤ μ` consisting of
   essentially bounded functions bounded away from zero almost everywhere, its equivalence with
   `0 < MeasureTheory.essInf (v : Ω → ℝ) μ` for nonzero measures, positive scaling, and piecewise
   constant tissue segmentations `Papers.arxiv_2604_26548.segmentedCoeff`.
2. **Microscopic Beer–Lambert Monte Carlo forward model**: the complex photon packet weight
   `Papers.arxiv_2604_26548.packetWeight`, exact attenuation norm independence of modulation
   frequency `f` and refractive index `ν`, time-of-flight phase decomposition, frequency-domain
   relative intensities (`mcRealIntensity`, `mcImagIntensity`, `mcComplexIntensity`), log-amplitude
   and `atan2` phase observables (`fdLogAmplitude`, `fdPhase`, `fdMeasurementVector`), and
   Monte Carlo replay sensitivities (`HasDerivAt`) with respect to voxel absorption.
3. **ROI / RONI partitioned linearized forward model**: `fullLinearModel`, `reducedLinearModel`,
   exact additive splitting `J x + J̃ x̃ + e`, and unbiased reduction when the RONI is empty.

## Main declarations

* `Papers.arxiv_2604_26548.essPositiveBounded`,
  `Papers.arxiv_2604_26548.mem_essPositiveBounded_iff_pos_essInf`,
  `Papers.arxiv_2604_26548.segmentedCoeff`,
  `Papers.arxiv_2604_26548.segmentedCoeff_mem_essPositiveBounded`.
* `Papers.arxiv_2604_26548.packetWeight`, `Papers.arxiv_2604_26548.norm_packetWeight`,
  `Papers.arxiv_2604_26548.packetTimeOfFlight`,
  `Papers.arxiv_2604_26548.packetWeight_eq_norm_mul_exp`,
  `Papers.arxiv_2604_26548.mcRealIntensity`, `Papers.arxiv_2604_26548.mcImagIntensity`,
  `Papers.arxiv_2604_26548.mcComplexIntensity`, `Papers.arxiv_2604_26548.fdLogAmplitude`,
  `Papers.arxiv_2604_26548.fdPhase`, `Papers.arxiv_2604_26548.fdPhase_eq_arctan`,
  `Papers.arxiv_2604_26548.fdMeasurementVector`,
  `Papers.arxiv_2604_26548.hasDerivAt_norm_packetWeight_update`,
  `Papers.arxiv_2604_26548.hasDerivAt_mcRealIntensity_update`,
  `Papers.arxiv_2604_26548.hasDerivAt_mcImagIntensity_update`.
* `Papers.arxiv_2604_26548.fullLinearModel`, `Papers.arxiv_2604_26548.reducedLinearModel`,
  `Papers.arxiv_2604_26548.fullLinearModel_eq_add`,
  `Papers.arxiv_2604_26548.fullLinearModel_eq_reducedLinearModel_of_isEmpty`.

## Source correspondence

`arXiv:2604.26548v1`, Sections 2.1–2.3:

* Optical coefficient space `L^\infty_+(\Omega)` and tissue segmentation:
  `essPositiveBounded`, `mem_essPositiveBounded_iff_pos_essInf`, `segmentedCoeff`.
* Subsection `\label{sec:MC}`: `packetWeight`, `norm_packetWeight`,
  `packetWeight_eq_norm_mul_exp`.
* Subsection `\label{sec:MC}`: `mcRealIntensity`, `mcImagIntensity`,
  `mcComplexIntensity`, `hasDerivAt_mcRealIntensity_update`, `hasDerivAt_mcImagIntensity_update`.
* Subsection `\label{sec:MC}`: `fdLogAmplitude`, `fdPhase`,
  `fdPhase_eq_arctan`, `exp_fdLogAmplitude_mul_exp_fdPhase`,
  `complexLog_eq_mk_fdLogAmplitude_fdPhase`, `fdMeasurementVector`.
* Subsection `\label{sec:linear}`: `fullLinearModel`, `reducedLinearModel`,
  `fullLinearModel_eq_add`, `fullLinearModel_eq_reducedLinearModel_of_isEmpty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_26548

open MeasureTheory
open scoped Matrix

/-! ### 1. Optical coefficients in `L^\infty_+(\Omega)` -/

section OpticalCoefficients

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The cone `L^\infty_+(\Omega)` of essentially bounded real optical coefficients bounded away
from zero almost everywhere with respect to `μ`. Guarded against the degenerate `μ = 0` default of
`essInf` by requiring an explicit positive essential lower bound `c > 0`. -/
def essPositiveBounded (μ : Measure Ω) : Set (Lp ℝ ⊤ μ) :=
  {v | ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂μ, c ≤ v x}

/-- Definitional expansion of `Papers.arxiv_2604_26548.essPositiveBounded`. -/
theorem essPositiveBounded_def (μ : Measure Ω) :
    essPositiveBounded μ = {v : Lp ℝ ⊤ μ | ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂μ, c ≤ v x} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2604_26548.essPositiveBounded`. -/
@[simp, grind =]
theorem mem_essPositiveBounded_iff {μ : Measure Ω} {v : Lp ℝ ⊤ μ} :
    v ∈ essPositiveBounded μ ↔ ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂μ, c ≤ v x :=
  Iff.rfl

/-- Any function in `essPositiveBounded μ` is strictly positive `μ`-almost everywhere. -/
theorem essPositiveBounded.ae_pos {μ : Measure Ω} {v : Lp ℝ ⊤ μ}
    (hv : v ∈ essPositiveBounded μ) : ∀ᵐ x ∂μ, 0 < v x := by
  obtain ⟨c, hc, hle⟩ := hv
  exact hle.mono fun _ hx ↦ lt_of_lt_of_le hc hx

/-- Every function in `Lp ℝ ⊤ μ` is bounded in absolute value by `‖v‖` almost everywhere. -/
theorem lp_top_ae_abs_le_norm {μ : Measure Ω} (v : Lp ℝ ⊤ μ) :
    ∀ᵐ x ∂μ, |v x| ≤ ‖v‖ := by
  have hle : ∀ᵐ x ∂μ, ‖v x‖ₑ ≤ eLpNormEssSup (⇑v) μ := ae_le_eLpNormEssSup
  have hnorm : (eLpNormEssSup (⇑v) μ).toReal = ‖v‖ := by
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable v)]
  have hne : eLpNormEssSup (⇑v) μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable v)]
    exact Lp.eLpNorm_ne_top v
  filter_upwards [hle] with x hx
  have hx' := ENNReal.toReal_mono hne hx
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), hnorm] at hx'

private lemma lp_top_isBoundedUnder_ge {μ : Measure Ω} (v : Lp ℝ ⊤ μ) :
    Filter.IsBoundedUnder (· ≥ ·) (ae μ) (⇑v) := by
  refine Filter.isBoundedUnder_of_eventually_ge (a := -‖v‖) ?_
  filter_upwards [lp_top_ae_abs_le_norm v] with x hx
  exact neg_le_of_abs_le hx

private lemma lp_top_isCoboundedUnder_ge {μ : Measure Ω} [NeZero μ] (v : Lp ℝ ⊤ μ) :
    Filter.IsCoboundedUnder (· ≥ ·) (ae μ) (⇑v) := by
  have hne : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne μ)
  refine Filter.isCoboundedUnder_ge_of_eventually_le (x := ‖v‖) (ae μ) ?_
  filter_upwards [lp_top_ae_abs_le_norm v] with x hx
  exact le_of_abs_le hx

/-- For a nonzero measure `μ`, `v ∈ essPositiveBounded μ` holds if and only if
`0 < essInf (v : Ω → ℝ) μ`. -/
theorem mem_essPositiveBounded_iff_pos_essInf {μ : Measure Ω} [NeZero μ] {v : Lp ℝ ⊤ μ} :
    v ∈ essPositiveBounded μ ↔ 0 < essInf (⇑v) μ := by
  constructor
  · rintro ⟨c, hc, hle⟩
    exact lt_of_lt_of_le hc (le_essInf_of_ae_le c hle (lp_top_isCoboundedUnder_ge v))
  · intro hpos
    exact ⟨essInf (⇑v) μ, hpos, ae_essInf_le (lp_top_isBoundedUnder_ge v)⟩

/-- For a nonzero measure `μ`, any `v ∈ essPositiveBounded μ` has strictly positive `essInf`. -/
theorem essPositiveBounded.essInf_pos {μ : Measure Ω} [NeZero μ] {v : Lp ℝ ⊤ μ}
    (hv : v ∈ essPositiveBounded μ) : 0 < essInf (⇑v) μ :=
  mem_essPositiveBounded_iff_pos_essInf.mp hv

/-- Positive scalar multiplication preserves `essPositiveBounded μ`. -/
theorem essPositiveBounded.smul {μ : Measure Ω} {v : Lp ℝ ⊤ μ} (hv : v ∈ essPositiveBounded μ)
    {a : ℝ} (ha : 0 < a) : a • v ∈ essPositiveBounded μ := by
  obtain ⟨c, hc, hle⟩ := hv
  refine ⟨a * c, mul_pos ha hc, ?_⟩
  filter_upwards [Lp.coeFn_smul a v, hle] with x hx hcx
  rw [hx, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hcx ha.le

/-- Addition preserves `essPositiveBounded μ`. -/
theorem essPositiveBounded.add {μ : Measure Ω} {u v : Lp ℝ ⊤ μ}
    (hu : u ∈ essPositiveBounded μ) (hv : v ∈ essPositiveBounded μ) :
    u + v ∈ essPositiveBounded μ := by
  obtain ⟨c₁, hc₁, hle₁⟩ := hu
  obtain ⟨c₂, hc₂, hle₂⟩ := hv
  refine ⟨c₁ + c₂, add_pos hc₁ hc₂, ?_⟩
  filter_upwards [Lp.coeFn_add u v, hle₁, hle₂] with x hadd hx₁ hx₂
  rw [hadd, Pi.add_apply]
  exact add_le_add hx₁ hx₂

/-- A finite sum of scaled indicator functions over null-measurable sets belongs to
`MemLp ... ⊤ μ`. -/
theorem memLp_segmentedCoeff {T : Type*} [Fintype T] (μ : Measure Ω) (S : T → Set Ω)
    (hS : ∀ t, NullMeasurableSet (S t) μ) (c : T → ℝ) :
    MemLp (∑ t : T, c t • (S t).indicator (1 : Ω → ℝ)) ⊤ μ := by
  have hmeas : AEStronglyMeasurable (∑ t : T, c t • (S t).indicator (1 : Ω → ℝ)) μ := by
    rw [Finset.sum_fn]
    refine Finset.aestronglyMeasurable_fun_sum _ fun t _ ↦ ?_
    exact (aestronglyMeasurable_const.indicator₀ (hS t)).const_smul (c t)
  refine memLp_top_of_bound hmeas (∑ t : T, |c t|) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Finset.sum_apply, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  by_cases hx : x ∈ S t
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-- Piecewise constant coefficient in `Lp ℝ ⊤ μ` defined over a tissue segmentation `S : T → Set Ω`
with tissue-wise values `c : T → ℝ`. -/
noncomputable def segmentedCoeff {T : Type*} [Fintype T] (μ : Measure Ω) (S : T → Set Ω)
    (hS : ∀ t, NullMeasurableSet (S t) μ) (c : T → ℝ) : Lp ℝ ⊤ μ :=
  (memLp_segmentedCoeff μ S hS c).toLp (∑ t : T, c t • (S t).indicator (1 : Ω → ℝ))

/-- Definitional expansion of `Papers.arxiv_2604_26548.segmentedCoeff`. -/
theorem segmentedCoeff_def {T : Type*} [Fintype T] (μ : Measure Ω) (S : T → Set Ω)
    (hS : ∀ t, NullMeasurableSet (S t) μ) (c : T → ℝ) :
    segmentedCoeff μ S hS c =
      (memLp_segmentedCoeff μ S hS c).toLp (∑ t : T, c t • (S t).indicator (1 : Ω → ℝ)) :=
  rfl

/-- Almost-everywhere evaluation formula for `Papers.arxiv_2604_26548.segmentedCoeff`. -/
theorem segmentedCoeff_ae_eq {T : Type*} [Fintype T] (μ : Measure Ω) (S : T → Set Ω)
    (hS : ∀ t, NullMeasurableSet (S t) μ) (c : T → ℝ) :
    (segmentedCoeff μ S hS c : Ω → ℝ) =ᵐ[μ] ∑ t : T, c t • (S t).indicator (1 : Ω → ℝ) :=
  (memLp_segmentedCoeff μ S hS c).coeFn_toLp

@[simp, grind =]
theorem segmentedCoeff_zero {T : Type*} [Fintype T] (μ : Measure Ω) (S : T → Set Ω)
    (hS : ∀ t, NullMeasurableSet (S t) μ) :
    segmentedCoeff μ S hS 0 = 0 := by
  apply Lp.ext
  filter_upwards [segmentedCoeff_ae_eq μ S hS 0, Lp.coeFn_zero ℝ ⊤ μ] with x hx hz
  rw [hx, hz]
  simp

@[simp, grind =]
theorem segmentedCoeff_smul {T : Type*} [Fintype T] (μ : Measure Ω) (S : T → Set Ω)
    (hS : ∀ t, NullMeasurableSet (S t) μ) (a : ℝ) (c : T → ℝ) :
    segmentedCoeff μ S hS (a • c) = a • segmentedCoeff μ S hS c := by
  apply Lp.ext
  filter_upwards [segmentedCoeff_ae_eq μ S hS (a • c), Lp.coeFn_smul a (segmentedCoeff μ S hS c),
    segmentedCoeff_ae_eq μ S hS c] with x hx hsmul hc
  rw [hx, hsmul, Pi.smul_apply, hc, Finset.sum_apply, Finset.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

omit [MeasurableSpace Ω] in
/-- Evaluation of a partitioned piecewise constant function on each piece `S t`. -/
theorem sum_indicator_apply_of_mem {T : Type*} [Fintype T] {S : T → Set Ω}
    (hdisj : Pairwise (Function.onFun Disjoint S)) (c : T → ℝ) {t : T} {x : Ω} (hx : x ∈ S t) :
    (∑ t' : T, c t' • (S t').indicator (1 : Ω → ℝ)) x = c t := by
  rw [Finset.sum_apply, Finset.sum_eq_single t]
  · simp [Set.indicator_of_mem hx]
  · intro t' _ hne
    have hnot : x ∉ S t' := Set.disjoint_left.mp (hdisj hne.symm) hx
    simp [Set.indicator_of_notMem hnot]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

/-- Any `v ∈ Lp ℝ ⊤ μ` equal almost everywhere to a piecewise constant segmentation function
`∑ t, c t • (S t).indicator 1` with `0 < c t` on a partition `S` of `Ω` lies in
`essPositiveBounded μ`. -/
theorem mem_essPositiveBounded_of_ae_eq_sum_indicator {T : Type*} [Fintype T] {μ : Measure Ω}
    {v : Lp ℝ ⊤ μ} (S : T → Set Ω) (hdisj : Pairwise (Function.onFun Disjoint S))
    (hcov : ⋃ t : T, S t = Set.univ) (c : T → ℝ) (hc : ∀ t, 0 < c t)
    (hv : (v : Ω → ℝ) =ᵐ[μ] ∑ t : T, c t • (S t).indicator (1 : Ω → ℝ)) :
    v ∈ essPositiveBounded μ := by
  by_cases hT : Nonempty T
  · have hne : (Finset.univ : Finset T).Nonempty := Finset.univ_nonempty
    let cmin : ℝ := Finset.univ.inf' hne c
    have hcmin_pos : 0 < cmin := by
      rw [Finset.lt_inf'_iff]
      intro t _
      exact hc t
    refine ⟨cmin, hcmin_pos, ?_⟩
    filter_upwards [hv] with x hx
    have hx_univ : x ∈ ⋃ t : T, S t := hcov.symm ▸ Set.mem_univ x
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx_univ
    rw [hx, sum_indicator_apply_of_mem hdisj c ht]
    exact Finset.inf'_le c (Finset.mem_univ t)
  · have hEmptyΩ : IsEmpty Ω := ⟨fun x ↦ by
      have hx : x ∈ ⋃ t : T, S t := hcov.symm ▸ Set.mem_univ x
      obtain ⟨t, _⟩ := Set.mem_iUnion.mp hx
      exact hT ⟨t⟩⟩
    refine ⟨1, zero_lt_one, ?_⟩
    exact Filter.Eventually.of_forall fun x ↦ (IsEmpty.false x).elim

/-- A piecewise constant segmentation function `∑ t, c t • (S t).indicator 1` with strictly
positive tissue-wise constants `0 < c t` on a partition `S` of `Ω` lies in
`essPositiveBounded μ`. -/
theorem segmentedCoeff_mem_essPositiveBounded {T : Type*} [Fintype T] (μ : Measure Ω)
    (S : T → Set Ω) (hS : ∀ t, NullMeasurableSet (S t) μ)
    (hdisj : Pairwise (Function.onFun Disjoint S))
    (hcov : ⋃ t : T, S t = Set.univ) (c : T → ℝ) (hc : ∀ t, 0 < c t) :
    segmentedCoeff μ S hS c ∈ essPositiveBounded μ :=
  mem_essPositiveBounded_of_ae_eq_sum_indicator S hdisj hcov c hc
    (segmentedCoeff_ae_eq μ S hS c)

end OpticalCoefficients

/-! ### 2. Microscopic Beer–Lambert weights and frequency-domain intensities -/

section MonteCarloWeights

/-- Microscopic Beer–Lambert complex weight of a detected photon packet in frequency-domain DOT,
with modulation frequency `f`, vacuum speed of light `c₀`, voxel absorption `μa`, voxel refractive
index `ν`, and voxel intersection path lengths `l`. -/
noncomputable def packetWeight {V : Type*} [Fintype V] (f c₀ : ℝ) (μa ν l : V → ℝ) : ℂ :=
  Complex.exp (- ∑ j : V,
    ((μa j : ℂ) - Complex.I * ((2 * Real.pi * f * ν j / c₀ : ℝ) : ℂ)) * (l j : ℂ))

/-- Definitional expansion of `Papers.arxiv_2604_26548.packetWeight`. -/
theorem packetWeight_def {V : Type*} [Fintype V] (f c₀ : ℝ) (μa ν l : V → ℝ) :
    packetWeight f c₀ μa ν l = Complex.exp (- ∑ j : V,
      ((μa j : ℂ) - Complex.I * ((2 * Real.pi * f * ν j / c₀ : ℝ) : ℂ)) * (l j : ℂ)) :=
  rfl

/-- Total time-of-flight of a detected photon packet along voxel path lengths `l`. -/
noncomputable def packetTimeOfFlight {V : Type*} [Fintype V] (c₀ : ℝ) (ν l : V → ℝ) : ℝ :=
  ∑ j : V, ν j * l j / c₀

/-- Definitional expansion of `Papers.arxiv_2604_26548.packetTimeOfFlight`. -/
theorem packetTimeOfFlight_def {V : Type*} [Fintype V] (c₀ : ℝ) (ν l : V → ℝ) :
    packetTimeOfFlight c₀ ν l = ∑ j : V, ν j * l j / c₀ :=
  rfl

/-- Zero path lengths yield zero time-of-flight. -/
@[simp, grind =]
theorem packetTimeOfFlight_zero_length {V : Type*} [Fintype V] (c₀ : ℝ) (ν : V → ℝ) :
    packetTimeOfFlight c₀ ν 0 = 0 := by
  simp [packetTimeOfFlight_def]

/-- Zero refractive index yields zero time-of-flight. -/
@[simp, grind =]
theorem packetTimeOfFlight_zero_index {V : Type*} [Fintype V] (c₀ : ℝ) (l : V → ℝ) :
    packetTimeOfFlight c₀ 0 l = 0 := by
  simp [packetTimeOfFlight_def]

/-- A photon packet with zero path lengths retains initial weight `1`. -/
@[simp, grind =]
theorem packetWeight_zero_length {V : Type*} [Fintype V] (f c₀ : ℝ) (μa ν : V → ℝ) :
    packetWeight f c₀ μa ν 0 = 1 := by
  simp [packetWeight_def]

private lemma packetWeight_exponent_re {V : Type*} [Fintype V] (f c₀ : ℝ) (μa ν l : V → ℝ) :
    (- ∑ j : V, ((μa j : ℂ) -
      Complex.I * ((2 * Real.pi * f * ν j / c₀ : ℝ) : ℂ)) * (l j : ℂ)).re =
      - ∑ j : V, μa j * l j := by
  simp [Complex.neg_re, Complex.re_sum, Complex.mul_re, Complex.sub_re]

private lemma packetWeight_exponent_im {V : Type*} [Fintype V] (f c₀ : ℝ) (μa ν l : V → ℝ) :
    (- ∑ j : V, ((μa j : ℂ) -
      Complex.I * ((2 * Real.pi * f * ν j / c₀ : ℝ) : ℂ)) * (l j : ℂ)).im =
      2 * Real.pi * f * ∑ j : V, ν j * l j / c₀ := by
  rw [Complex.neg_im, Complex.im_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, one_mul, zero_sub, mul_zero, neg_mul]
  ring

/-- Beer–Lambert attenuation magnitude: `‖packetWeight f c₀ μa ν l‖ = exp (- ∑ j, μa j * l j)`,
which depends only on voxel absorption `μa` and path lengths `l`. -/
@[simp, grind =]
theorem norm_packetWeight {V : Type*} [Fintype V] (f c₀ : ℝ) (μa ν l : V → ℝ) :
    ‖packetWeight f c₀ μa ν l‖ = Real.exp (- ∑ j : V, μa j * l j) := by
  rw [packetWeight_def, Complex.norm_exp, packetWeight_exponent_re]

/-- Every complex packet weight is nonzero. -/
theorem packetWeight_ne_zero {V : Type*} [Fintype V] (f c₀ : ℝ) (μa ν l : V → ℝ) :
    packetWeight f c₀ μa ν l ≠ 0 :=
  Complex.exp_ne_zero _

/-- Every packet weight has strictly positive norm. -/
theorem norm_packetWeight_pos {V : Type*} [Fintype V] (f c₀ : ℝ) (μa ν l : V → ℝ) :
    0 < ‖packetWeight f c₀ μa ν l‖ := by
  rw [norm_packetWeight]
  exact Real.exp_pos _

/-- Nonnegative voxel absorptions and path lengths yield survival probability `‖w_p‖ ≤ 1`. -/
theorem norm_packetWeight_le_one {V : Type*} [Fintype V] (f c₀ : ℝ) {μa ν l : V → ℝ}
    (hμa : ∀ j, 0 ≤ μa j) (hl : ∀ j, 0 ≤ l j) :
    ‖packetWeight f c₀ μa ν l‖ ≤ 1 := by
  rw [norm_packetWeight, Real.exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hμa j) (hl j)

/-- Zero voxel absorption yields unit packet weight magnitude `‖w_p‖ = 1`. -/
theorem norm_packetWeight_zero_absorption {V : Type*} [Fintype V] (f c₀ : ℝ) (ν l : V → ℝ) :
    ‖packetWeight f c₀ 0 ν l‖ = 1 := by
  simp

/-- Explicit independence of `‖packetWeight‖` from modulation frequency `f`, refractive index `ν`,
and vacuum light speed `c₀`. -/
theorem norm_packetWeight_indep {V : Type*} [Fintype V] (f₁ f₂ c₁ c₂ : ℝ)
    (μa ν₁ ν₂ l : V → ℝ) :
    ‖packetWeight f₁ c₁ μa ν₁ l‖ = ‖packetWeight f₂ c₂ μa ν₂ l‖ := by
  simp only [norm_packetWeight]

/-- Exact time-of-flight polar decomposition of `packetWeight`:
when `tp = ∑ j, ν j * l j / c₀`, `w_p = ‖w_p‖ * exp (i * 2π f t_p)`. -/
theorem packetWeight_eq_norm_mul_exp {V : Type*} [Fintype V] (f c₀ : ℝ) (μa ν l : V → ℝ)
    {tp : ℝ} (htp : tp = ∑ j : V, ν j * l j / c₀) :
    packetWeight f c₀ μa ν l =
      (‖packetWeight f c₀ μa ν l‖ : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * f * tp : ℝ) : ℂ)) := by
  set z : ℂ := - ∑ j : V,
    ((μa j : ℂ) - Complex.I * ((2 * Real.pi * f * ν j / c₀ : ℝ) : ℂ)) * (l j : ℂ)
  have hzre : z.re = - ∑ j : V, μa j * l j := packetWeight_exponent_re f c₀ μa ν l
  have hzim : z.im = 2 * Real.pi * f * tp := by
    rw [htp]
    exact packetWeight_exponent_im f c₀ μa ν l
  have hzeq : - ∑ j : V, ((μa j : ℂ) -
      Complex.I * ((2 * Real.pi * f * ν j / c₀ : ℝ) : ℂ)) * (l j : ℂ) =
      (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  rw [norm_packetWeight, packetWeight_def, hzeq, Complex.exp_add, ← Complex.ofReal_exp,
    hzre, hzim, mul_comm ((2 * Real.pi * f * tp : ℝ) : ℂ) Complex.I]

/-- Real part of `packetWeight` in terms of `‖w_p‖` and total time-of-flight `t_p`. -/
theorem packetWeight_re_eq {V : Type*} [Fintype V] (f c₀ : ℝ) (μa ν l : V → ℝ) {tp : ℝ}
    (htp : tp = ∑ j : V, ν j * l j / c₀) :
    (packetWeight f c₀ μa ν l).re =
      ‖packetWeight f c₀ μa ν l‖ * Real.cos (2 * Real.pi * f * tp) := by
  conv_lhs => rw [packetWeight_eq_norm_mul_exp f c₀ μa ν l htp]
  rw [mul_comm Complex.I, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `packetWeight` in terms of `‖w_p‖` and total time-of-flight `t_p`. -/
theorem packetWeight_im_eq {V : Type*} [Fintype V] (f c₀ : ℝ) (μa ν l : V → ℝ) {tp : ℝ}
    (htp : tp = ∑ j : V, ν j * l j / c₀) :
    (packetWeight f c₀ μa ν l).im =
      ‖packetWeight f c₀ μa ν l‖ * Real.sin (2 * Real.pi * f * tp) := by
  conv_lhs => rw [packetWeight_eq_norm_mul_exp f c₀ μa ν l htp]
  rw [mul_comm Complex.I, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- Real part `X` of the frequency-domain Monte Carlo relative intensity for `N` launched photon
packets and detected packets indexed by `P`. -/
noncomputable def mcRealIntensity {P : Type*} [Fintype P] (N : ℕ) (f : ℝ) (w : P → ℂ)
    (t : P → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ p : P, ‖w p‖ * Real.cos (2 * Real.pi * f * t p)

/-- Definitional expansion of `Papers.arxiv_2604_26548.mcRealIntensity`. -/
theorem mcRealIntensity_def {P : Type*} [Fintype P] (N : ℕ) (f : ℝ) (w : P → ℂ) (t : P → ℝ) :
    mcRealIntensity N f w t = (N : ℝ)⁻¹ * ∑ p : P, ‖w p‖ * Real.cos (2 * Real.pi * f * t p) :=
  rfl

/-- Imaginary part `Y` of the frequency-domain Monte Carlo relative intensity for `N` launched
photon packets and detected packets indexed by `P`. -/
noncomputable def mcImagIntensity {P : Type*} [Fintype P] (N : ℕ) (f : ℝ) (w : P → ℂ)
    (t : P → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ p : P, ‖w p‖ * Real.sin (2 * Real.pi * f * t p)

/-- Definitional expansion of `Papers.arxiv_2604_26548.mcImagIntensity`. -/
theorem mcImagIntensity_def {P : Type*} [Fintype P] (N : ℕ) (f : ℝ) (w : P → ℂ) (t : P → ℝ) :
    mcImagIntensity N f w t = (N : ℝ)⁻¹ * ∑ p : P, ‖w p‖ * Real.sin (2 * Real.pi * f * t p) :=
  rfl

/-- Complex frequency-domain Monte Carlo relative intensity `X + i Y`. -/
noncomputable def mcComplexIntensity {P : Type*} [Fintype P] (N : ℕ) (f : ℝ) (w : P → ℂ)
    (t : P → ℝ) : ℂ :=
  ⟨mcRealIntensity N f w t, mcImagIntensity N f w t⟩

/-- Definitional expansion of `Papers.arxiv_2604_26548.mcComplexIntensity`. -/
theorem mcComplexIntensity_def {P : Type*} [Fintype P] (N : ℕ) (f : ℝ) (w : P → ℂ) (t : P → ℝ) :
    mcComplexIntensity N f w t = ⟨mcRealIntensity N f w t, mcImagIntensity N f w t⟩ :=
  rfl

@[simp, grind =]
theorem mcComplexIntensity_re {P : Type*} [Fintype P] (N : ℕ) (f : ℝ) (w : P → ℂ) (t : P → ℝ) :
    (mcComplexIntensity N f w t).re = mcRealIntensity N f w t :=
  rfl

@[simp, grind =]
theorem mcComplexIntensity_im {P : Type*} [Fintype P] (N : ℕ) (f : ℝ) (w : P → ℂ) (t : P → ℝ) :
    (mcComplexIntensity N f w t).im = mcImagIntensity N f w t :=
  rfl

@[simp, grind =]
theorem mcRealIntensity_zero_packets {P : Type*} [Fintype P] (f : ℝ) (w : P → ℂ) (t : P → ℝ) :
    mcRealIntensity 0 f w t = 0 := by
  simp [mcRealIntensity_def]

@[simp, grind =]
theorem mcImagIntensity_zero_packets {P : Type*} [Fintype P] (f : ℝ) (w : P → ℂ) (t : P → ℝ) :
    mcImagIntensity 0 f w t = 0 := by
  simp [mcImagIntensity_def]

@[simp, grind =]
theorem mcComplexIntensity_zero_packets {P : Type*} [Fintype P] (f : ℝ) (w : P → ℂ) (t : P → ℝ) :
    mcComplexIntensity 0 f w t = 0 := by
  apply Complex.ext <;> simp

/-- Exact complex exponential sum representation
`mcComplexIntensity N f w t = (1 / N) * ∑ p, ‖w p‖ * exp (i 2π f t_p)`. -/
theorem mcComplexIntensity_eq_sum_norm_mul_exp {P : Type*} [Fintype P] (N : ℕ) (f : ℝ)
    (w : P → ℂ) (t : P → ℝ) :
    mcComplexIntensity N f w t =
      ((N : ℝ)⁻¹ : ℂ) *
        ∑ p : P, (‖w p‖ : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * f * t p : ℝ) : ℂ)) := by
  apply Complex.ext
  · rw [mcComplexIntensity_re, mcRealIntensity_def, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  · rw [mcComplexIntensity_im, mcImagIntensity_def, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
      Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Complex.im_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]

/-- When `w` and `t` come from `packetWeight` and total time-of-flight along trajectories `l`,
`mcComplexIntensity` equals the normalized sum of complex packet weights `(1 / N) * ∑ p, w_p`. -/
theorem mcComplexIntensity_eq_sum_packetWeight {P V : Type*} [Fintype P] [Fintype V]
    (N : ℕ) (f c₀ : ℝ) (μa ν : V → ℝ) (l : P → V → ℝ) {t : P → ℝ}
    (ht : ∀ p : P, t p = ∑ j : V, ν j * l p j / c₀) :
    mcComplexIntensity N f (fun p ↦ packetWeight f c₀ μa ν (l p)) t =
      ((N : ℝ)⁻¹ : ℂ) * ∑ p : P, packetWeight f c₀ μa ν (l p) := by
  rw [mcComplexIntensity_eq_sum_norm_mul_exp]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact (packetWeight_eq_norm_mul_exp f c₀ μa ν (l p) (ht p)).symm

/-- When all packet weights satisfy `‖w_p‖ ≤ 1` and the detected packet count does not exceed
the launched packet count `0 < N`, the relative intensity has magnitude at most `1`. -/
theorem norm_mcComplexIntensity_le_one {P : Type*} [Fintype P] {N : ℕ} (hN : 0 < N) (f : ℝ)
    {w : P → ℂ} (hw : ∀ p : P, ‖w p‖ ≤ 1) (hP : Fintype.card P ≤ N) (t : P → ℝ) :
    ‖mcComplexIntensity N f w t‖ ≤ 1 := by
  rw [mcComplexIntensity_eq_sum_norm_mul_exp, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ p : P, (‖w p‖ : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * f * t p : ℝ) : ℂ))‖ ≤ (N : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p : P, ‖(‖w p‖ : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * f * t p : ℝ) : ℂ))‖
        = ∑ p : P, ‖w p‖ := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
              mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ ∑ _p : P, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ hw p
      _ = (Fintype.card P : ℝ) := by simp
      _ ≤ (N : ℝ) := by exact_mod_cast hP
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  calc (N : ℝ)⁻¹ * ‖∑ p : P, (‖w p‖ : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * f * t p : ℝ) : ℂ))‖
      ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hNpos.ne'

/-- Frequency-domain log-amplitude `ln(sqrt(X^2 + Y^2))`. -/
noncomputable def fdLogAmplitude (X Y : ℝ) : ℝ :=
  Real.log (Real.sqrt (X ^ 2 + Y ^ 2))

/-- Definitional expansion of `Papers.arxiv_2604_26548.fdLogAmplitude`. -/
theorem fdLogAmplitude_def (X Y : ℝ) :
    fdLogAmplitude X Y = Real.log (Real.sqrt (X ^ 2 + Y ^ 2)) :=
  rfl

/-- Frequency-domain phase shift `atan2(Y, X)` represented via `Complex.arg ⟨X, Y⟩`. -/
noncomputable def fdPhase (X Y : ℝ) : ℝ :=
  Complex.arg (⟨X, Y⟩ : ℂ)

/-- Definitional expansion of `Papers.arxiv_2604_26548.fdPhase`. -/
theorem fdPhase_def (X Y : ℝ) :
    fdPhase X Y = Complex.arg (⟨X, Y⟩ : ℂ) :=
  rfl

@[simp, grind =]
theorem fdLogAmplitude_zero : fdLogAmplitude 0 0 = 0 := by
  simp [fdLogAmplitude_def]

@[simp, grind =]
theorem fdPhase_zero : fdPhase 0 0 = 0 := by
  rw [fdPhase_def, show (⟨0, 0⟩ : ℂ) = 0 from rfl, Complex.arg_zero]

/-- `fdLogAmplitude X Y` equals `Real.log ‖(⟨X, Y⟩ : ℂ)‖`. -/
theorem fdLogAmplitude_eq_log_norm (X Y : ℝ) :
    fdLogAmplitude X Y = Real.log ‖(⟨X, Y⟩ : ℂ)‖ := by
  rw [fdLogAmplitude_def, Complex.norm_def, Complex.normSq_mk]
  ring_nf

/-- When `0 < X`, `fdPhase X Y = Real.arctan (Y / X)`. -/
theorem fdPhase_eq_arctan {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    fdPhase X Y = Real.arctan (Y / X) := by
  rw [fdPhase_def]
  have htan : Real.tan (Complex.arg (⟨X, Y⟩ : ℂ)) = Y / X := by
    simp [Complex.tan_arg]
  have hmem : Complex.arg (⟨X, Y⟩ : ℂ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hX))
  exact (Real.arctan_eq_of_tan_eq htan hmem).symm

/-- When `X < 0` and `0 ≤ Y`, `fdPhase X Y = Real.arctan (Y / X) + π`. -/
theorem fdPhase_of_re_neg_of_im_nonneg {X Y : ℝ} (hX : X < 0) (hY : 0 ≤ Y) :
    fdPhase X Y = Real.arctan (Y / X) + Real.pi := by
  rw [fdPhase_def]
  have hgt : Real.pi / 2 < Complex.arg (⟨X, Y⟩ : ℂ) := by
    by_contra hle
    push Not at hle
    rcases Complex.arg_le_pi_div_two_iff.mp hle with hre | him
    · exact hX.not_ge hre
    · exact hY.not_gt him
  have hlt : Complex.arg (⟨X, Y⟩ : ℂ) < 3 * Real.pi / 2 :=
    lt_of_le_of_lt (Complex.arg_le_pi _) (by linarith [Real.pi_pos])
  have htan : Real.tan (Complex.arg (⟨X, Y⟩ : ℂ) - Real.pi) = Y / X := by
    rw [Real.tan_sub_pi, Complex.tan_arg]
  have hmem : Complex.arg (⟨X, Y⟩ : ℂ) - Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  linarith [Real.arctan_eq_of_tan_eq htan hmem]

/-- When `X < 0` and `Y < 0`, `fdPhase X Y = Real.arctan (Y / X) - π`. -/
theorem fdPhase_of_re_neg_of_im_neg {X Y : ℝ} (hX : X < 0) (hY : Y < 0) :
    fdPhase X Y = Real.arctan (Y / X) - Real.pi := by
  rw [fdPhase_def]
  have hlt : Complex.arg (⟨X, Y⟩ : ℂ) < -(Real.pi / 2) := by
    by_contra hge
    push Not at hge
    rcases Complex.neg_pi_div_two_le_arg_iff.mp hge with hre | him
    · exact hX.not_ge hre
    · exact hY.not_ge him
  have hgt : -Real.pi < Complex.arg (⟨X, Y⟩ : ℂ) := Complex.neg_pi_lt_arg _
  have htan : Real.tan (Complex.arg (⟨X, Y⟩ : ℂ) + Real.pi) = Y / X := by
    rw [Real.tan_add_pi, Complex.tan_arg]
  have hmem : Complex.arg (⟨X, Y⟩ : ℂ) + Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  linarith [Real.arctan_eq_of_tan_eq htan hmem]

/-- When `X = 0` and `0 < Y`, `fdPhase 0 Y = π / 2`. -/
theorem fdPhase_of_re_zero_of_im_pos {Y : ℝ} (hY : 0 < Y) :
    fdPhase 0 Y = Real.pi / 2 := by
  rw [fdPhase_def, Complex.arg_eq_pi_div_two_iff]
  exact ⟨rfl, hY⟩

/-- When `X = 0` and `Y < 0`, `fdPhase 0 Y = -(π / 2)`. -/
theorem fdPhase_of_re_zero_of_im_neg {Y : ℝ} (hY : Y < 0) :
    fdPhase 0 Y = -(Real.pi / 2) := by
  rw [fdPhase_def, Complex.arg_eq_neg_pi_div_two_iff]
  exact ⟨rfl, hY⟩

/-- Exact polar reconstruction for nonzero `z : ℂ`:
`exp (fdLogAmplitude z.re z.im) * exp (i * fdPhase z.re z.im) = z`. -/
theorem exp_fdLogAmplitude_mul_exp_fdPhase {z : ℂ} (hz : z ≠ 0) :
    (Real.exp (fdLogAmplitude z.re z.im) : ℂ) *
      Complex.exp (Complex.I * (fdPhase z.re z.im : ℂ)) = z := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [show z = ⟨z.re, z.im⟩ from rfl, fdLogAmplitude_eq_log_norm, fdPhase_def,
    Real.exp_log hnorm_pos, mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]

/-- Principal complex logarithm in terms of log-amplitude and phase shift. -/
theorem complexLog_eq_mk_fdLogAmplitude_fdPhase (z : ℂ) :
    Complex.log z = ⟨fdLogAmplitude z.re z.im, fdPhase z.re z.im⟩ := by
  apply Complex.ext
  · simp [Complex.log_re, fdLogAmplitude_eq_log_norm]
  · simp [Complex.log_im, fdPhase_def]

/-- Stacked frequency-domain measurement vector `z ∈ ℝ^{M ⊕ M}` storing log-amplitude
measurements in the first block `Sum.inl` and phase measurements in the second block `Sum.inr`. -/
def fdMeasurementVector {M : Type*} (logAmp phase : M → ℝ) : M ⊕ M → ℝ :=
  Sum.elim logAmp phase

/-- Definitional expansion of `Papers.arxiv_2604_26548.fdMeasurementVector`. -/
theorem fdMeasurementVector_def {M : Type*} (logAmp phase : M → ℝ) :
    fdMeasurementVector logAmp phase = Sum.elim logAmp phase :=
  rfl

@[simp, grind =]
theorem fdMeasurementVector_apply_inl {M : Type*} (logAmp phase : M → ℝ) (k : M) :
    fdMeasurementVector logAmp phase (Sum.inl k) = logAmp k :=
  rfl

@[simp, grind =]
theorem fdMeasurementVector_apply_inr {M : Type*} (logAmp phase : M → ℝ) (k : M) :
    fdMeasurementVector logAmp phase (Sum.inr k) = phase k :=
  rfl

/-- Difference of two stacked measurement vectors splits blockwise. -/
theorem fdMeasurementVector_sub {M : Type*} (logAmp phase logAmp₀ phase₀ : M → ℝ) :
    fdMeasurementVector logAmp phase - fdMeasurementVector logAmp₀ phase₀ =
      fdMeasurementVector (logAmp - logAmp₀) (phase - phase₀) := by
  ext (k | k) <;> rfl

/-- Stacked measurement vector extracted from complex per-pair measurements `w : M → ℂ`. -/
noncomputable def fdMeasurementVectorOfComplex {M : Type*} (w : M → ℂ) : M ⊕ M → ℝ :=
  fdMeasurementVector (fun k ↦ fdLogAmplitude (w k).re (w k).im)
    (fun k ↦ fdPhase (w k).re (w k).im)

/-- Definitional expansion of `Papers.arxiv_2604_26548.fdMeasurementVectorOfComplex`. -/
theorem fdMeasurementVectorOfComplex_def {M : Type*} (w : M → ℂ) :
    fdMeasurementVectorOfComplex w =
      fdMeasurementVector (fun k ↦ fdLogAmplitude (w k).re (w k).im)
        (fun k ↦ fdPhase (w k).re (w k).im) :=
  rfl

@[simp, grind =]
theorem fdMeasurementVectorOfComplex_apply_inl {M : Type*} (w : M → ℂ) (k : M) :
    fdMeasurementVectorOfComplex w (Sum.inl k) = fdLogAmplitude (w k).re (w k).im :=
  rfl

@[simp, grind =]
theorem fdMeasurementVectorOfComplex_apply_inr {M : Type*} (w : M → ℂ) (k : M) :
    fdMeasurementVectorOfComplex w (Sum.inr k) = fdPhase (w k).re (w k).im :=
  rfl

private lemma sum_update_mul_eq {V : Type*} [Fintype V] [DecidableEq V]
    (μa l : V → ℝ) (j₀ : V) (s : ℝ) :
    ∑ j : V, Function.update μa j₀ s j * l j =
      (s - μa j₀) * l j₀ + ∑ j : V, μa j * l j := by
  have hpoint : ∀ j : V, Function.update μa j₀ s j * l j =
      (if j = j₀ then (s - μa j₀) * l j₀ else 0) + μa j * l j := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp [Function.update_self]
      ring
    · simp [hj]
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Monte Carlo replay sensitivity of `‖packetWeight‖` with respect to voxel absorption `μa j₀`:
`∂/∂μ_{a, j₀} ‖w_p(μ_a)‖ = - l_{p, j₀} ‖w_p(μ_a)‖`. -/
theorem hasDerivAt_norm_packetWeight_update {V : Type*} [Fintype V] [DecidableEq V]
    (f c₀ : ℝ) (μa ν l : V → ℝ) (j₀ : V) :
    HasDerivAt (fun s : ℝ ↦ ‖packetWeight f c₀ (Function.update μa j₀ s) ν l‖)
      (-l j₀ * ‖packetWeight f c₀ μa ν l‖) (μa j₀) := by
  let g : ℝ → ℝ := fun s ↦ -((s - μa j₀) * l j₀ + ∑ j : V, μa j * l j)
  have hg : HasDerivAt g (-l j₀) (μa j₀) := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s - μa j₀) 1 (μa j₀) := (hasDerivAt_id _).sub_const _
    have hmul : HasDerivAt (fun s : ℝ ↦ (s - μa j₀) * l j₀ + ∑ j : V, μa j * l j)
        (1 * l j₀) (μa j₀) := (hlin.mul_const (l j₀)).add_const (∑ j : V, μa j * l j)
    have hneg := hmul.neg
    rw [one_mul] at hneg
    exact hneg
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (g s))
      (Real.exp (g (μa j₀)) * (-l j₀)) (μa j₀) := hg.exp
  have hfun : (fun s : ℝ ↦ Real.exp (g s)) =
      (fun s : ℝ ↦ ‖packetWeight f c₀ (Function.update μa j₀ s) ν l‖) := by
    funext s
    rw [norm_packetWeight, sum_update_mul_eq]
  rw [hfun] at hexp
  have hval : Real.exp (g (μa j₀)) * (-l j₀) = -l j₀ * ‖packetWeight f c₀ μa ν l‖ := by
    rw [norm_packetWeight]
    simp only [g, sub_self, zero_mul, zero_add]
    ring
  rwa [hval] at hexp

/-- Monte Carlo replay sensitivity of `mcRealIntensity` with respect to voxel absorption `μa j₀`. -/
theorem hasDerivAt_mcRealIntensity_update {P V : Type*} [Fintype P] [Fintype V] [DecidableEq V]
    (N : ℕ) (f c₀ : ℝ) (μa ν : V → ℝ) (l : P → V → ℝ) (t : P → ℝ) (j₀ : V) :
    HasDerivAt
      (fun s : ℝ ↦ mcRealIntensity N f
        (fun p ↦ packetWeight f c₀ (Function.update μa j₀ s) ν (l p)) t)
      (-(N : ℝ)⁻¹ * ∑ p : P,
        l p j₀ * ‖packetWeight f c₀ μa ν (l p)‖ * Real.cos (2 * Real.pi * f * t p))
      (μa j₀) := by
  have hterm : ∀ p : P, HasDerivAt
      (fun s : ℝ ↦ ‖packetWeight f c₀ (Function.update μa j₀ s) ν (l p)‖ *
        Real.cos (2 * Real.pi * f * t p))
      ((-l p j₀ * ‖packetWeight f c₀ μa ν (l p)‖) * Real.cos (2 * Real.pi * f * t p))
      (μa j₀) := fun p ↦ (hasDerivAt_norm_packetWeight_update f c₀ μa ν (l p) j₀).mul_const _
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ p : P, ‖packetWeight f c₀ (Function.update μa j₀ s) ν (l p)‖ *
        Real.cos (2 * Real.pi * f * t p))
      (∑ p : P, (-l p j₀ * ‖packetWeight f c₀ μa ν (l p)‖) * Real.cos (2 * Real.pi * f * t p))
      (μa j₀) := by
    simpa using HasDerivAt.fun_sum fun p _ ↦ hterm p
  have hscaled := hsum.const_mul (N : ℝ)⁻¹
  have hfun : (fun s : ℝ ↦ (N : ℝ)⁻¹ * ∑ p : P,
      ‖packetWeight f c₀ (Function.update μa j₀ s) ν (l p)‖ *
        Real.cos (2 * Real.pi * f * t p)) =
      (fun s : ℝ ↦ mcRealIntensity N f
        (fun p ↦ packetWeight f c₀ (Function.update μa j₀ s) ν (l p)) t) := by
    funext s
    rfl
  rw [hfun] at hscaled
  have hval : (N : ℝ)⁻¹ * ∑ p : P,
      (-l p j₀ * ‖packetWeight f c₀ μa ν (l p)‖) * Real.cos (2 * Real.pi * f * t p) =
      -(N : ℝ)⁻¹ * ∑ p : P,
        l p j₀ * ‖packetWeight f c₀ μa ν (l p)‖ * Real.cos (2 * Real.pi * f * t p) := by
    have hneg : ∀ p : P,
        (-l p j₀ * ‖packetWeight f c₀ μa ν (l p)‖) * Real.cos (2 * Real.pi * f * t p) =
          -(l p j₀ * ‖packetWeight f c₀ μa ν (l p)‖ * Real.cos (2 * Real.pi * f * t p)) := by
      intro p
      ring
    simp_rw [hneg, Finset.sum_neg_distrib]
    ring
  rwa [hval] at hscaled

/-- Monte Carlo replay sensitivity of `mcImagIntensity` with respect to voxel absorption `μa j₀`. -/
theorem hasDerivAt_mcImagIntensity_update {P V : Type*} [Fintype P] [Fintype V] [DecidableEq V]
    (N : ℕ) (f c₀ : ℝ) (μa ν : V → ℝ) (l : P → V → ℝ) (t : P → ℝ) (j₀ : V) :
    HasDerivAt
      (fun s : ℝ ↦ mcImagIntensity N f
        (fun p ↦ packetWeight f c₀ (Function.update μa j₀ s) ν (l p)) t)
      (-(N : ℝ)⁻¹ * ∑ p : P,
        l p j₀ * ‖packetWeight f c₀ μa ν (l p)‖ * Real.sin (2 * Real.pi * f * t p))
      (μa j₀) := by
  have hterm : ∀ p : P, HasDerivAt
      (fun s : ℝ ↦ ‖packetWeight f c₀ (Function.update μa j₀ s) ν (l p)‖ *
        Real.sin (2 * Real.pi * f * t p))
      ((-l p j₀ * ‖packetWeight f c₀ μa ν (l p)‖) * Real.sin (2 * Real.pi * f * t p))
      (μa j₀) := fun p ↦ (hasDerivAt_norm_packetWeight_update f c₀ μa ν (l p) j₀).mul_const _
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ p : P, ‖packetWeight f c₀ (Function.update μa j₀ s) ν (l p)‖ *
        Real.sin (2 * Real.pi * f * t p))
      (∑ p : P, (-l p j₀ * ‖packetWeight f c₀ μa ν (l p)‖) * Real.sin (2 * Real.pi * f * t p))
      (μa j₀) := by
    simpa using HasDerivAt.fun_sum fun p _ ↦ hterm p
  have hscaled := hsum.const_mul (N : ℝ)⁻¹
  have hfun : (fun s : ℝ ↦ (N : ℝ)⁻¹ * ∑ p : P,
      ‖packetWeight f c₀ (Function.update μa j₀ s) ν (l p)‖ *
        Real.sin (2 * Real.pi * f * t p)) =
      (fun s : ℝ ↦ mcImagIntensity N f
        (fun p ↦ packetWeight f c₀ (Function.update μa j₀ s) ν (l p)) t) := by
    funext s
    rfl
  rw [hfun] at hscaled
  have hval : (N : ℝ)⁻¹ * ∑ p : P,
      (-l p j₀ * ‖packetWeight f c₀ μa ν (l p)‖) * Real.sin (2 * Real.pi * f * t p) =
      -(N : ℝ)⁻¹ * ∑ p : P,
        l p j₀ * ‖packetWeight f c₀ μa ν (l p)‖ * Real.sin (2 * Real.pi * f * t p) := by
    have : ∀ p : P, (-l p j₀ * ‖packetWeight f c₀ μa ν (l p)‖) * Real.sin (2 * Real.pi * f * t p) =
        -(l p j₀ * ‖packetWeight f c₀ μa ν (l p)‖ * Real.sin (2 * Real.pi * f * t p)) := by
      intro p
      ring
    simp_rw [this, Finset.sum_neg_distrib]
    ring
  rwa [hval] at hscaled

end MonteCarloWeights

/-! ### 3. ROI / RONI partitioned linearized forward model -/

section LinearizedModel

/-- Full FOV linearized forward model `y = [J, J̃] [x; x̃] + e` partitioned into the region of
interest (ROI, indexed by `n`) and region of non-interest (RONI, indexed by `nTilde`). -/
def fullLinearModel {m n nTilde : Type*} [Fintype n] [Fintype nTilde]
    (J : Matrix m n ℝ) (JTilde : Matrix m nTilde ℝ)
    (x : n → ℝ) (xTilde : nTilde → ℝ) (e : m → ℝ) : m → ℝ :=
  (Matrix.fromCols J JTilde).mulVec (Sum.elim x xTilde) + e

/-- Definitional expansion of `Papers.arxiv_2604_26548.fullLinearModel`. -/
theorem fullLinearModel_def {m n nTilde : Type*} [Fintype n] [Fintype nTilde]
    (J : Matrix m n ℝ) (JTilde : Matrix m nTilde ℝ)
    (x : n → ℝ) (xTilde : nTilde → ℝ) (e : m → ℝ) :
    fullLinearModel J JTilde x xTilde e =
      (Matrix.fromCols J JTilde).mulVec (Sum.elim x xTilde) + e :=
  rfl

/-- Reduced ROI-only linearized forward model `y = J x + e`. -/
def reducedLinearModel {m n : Type*} [Fintype n]
    (J : Matrix m n ℝ) (x : n → ℝ) (e : m → ℝ) : m → ℝ :=
  J.mulVec x + e

/-- Definitional expansion of `Papers.arxiv_2604_26548.reducedLinearModel`. -/
theorem reducedLinearModel_def {m n : Type*} [Fintype n]
    (J : Matrix m n ℝ) (x : n → ℝ) (e : m → ℝ) :
    reducedLinearModel J x e = J.mulVec x + e :=
  rfl

/-- Exact additive decomposition of the full FOV linearized model:
`[J, J̃] [x; x̃] + e = J x + J̃ x̃ + e`. -/
theorem fullLinearModel_eq_add {m n nTilde : Type*} [Fintype n] [Fintype nTilde]
    (J : Matrix m n ℝ) (JTilde : Matrix m nTilde ℝ)
    (x : n → ℝ) (xTilde : nTilde → ℝ) (e : m → ℝ) :
    fullLinearModel J JTilde x xTilde e = J.mulVec x + JTilde.mulVec xTilde + e := by
  rw [fullLinearModel_def, Matrix.fromCols_mulVec_sumElim]

@[simp, grind =]
theorem fullLinearModel_apply {m n nTilde : Type*} [Fintype n] [Fintype nTilde]
    (J : Matrix m n ℝ) (JTilde : Matrix m nTilde ℝ)
    (x : n → ℝ) (xTilde : nTilde → ℝ) (e : m → ℝ) (i : m) :
    fullLinearModel J JTilde x xTilde e i = (J.mulVec x) i + (JTilde.mulVec xTilde) i + e i := by
  rw [fullLinearModel_eq_add]
  rfl

@[simp, grind =]
theorem reducedLinearModel_apply {m n : Type*} [Fintype n]
    (J : Matrix m n ℝ) (x : n → ℝ) (e : m → ℝ) (i : m) :
    reducedLinearModel J x e i = (J.mulVec x) i + e i :=
  rfl

/-- Relationship between the full FOV linearized model and the reduced ROI-only model plus the
RONI nuisance contribution `J̃ x̃`. -/
theorem fullLinearModel_eq_reducedLinearModel_add {m n nTilde : Type*} [Fintype n] [Fintype nTilde]
    (J : Matrix m n ℝ) (JTilde : Matrix m nTilde ℝ)
    (x : n → ℝ) (xTilde : nTilde → ℝ) (e : m → ℝ) :
    fullLinearModel J JTilde x xTilde e = reducedLinearModel J x e + JTilde.mulVec xTilde := by
  rw [fullLinearModel_eq_add, reducedLinearModel_def]
  abel

/-- When the ROI equals the entire FOV (`IsEmpty nTilde`), `fullLinearModel` reduces identically
to the unbiased `reducedLinearModel`. -/
theorem fullLinearModel_eq_reducedLinearModel_of_isEmpty {m n nTilde : Type*}
    [Fintype n] [Fintype nTilde] [IsEmpty nTilde]
    (J : Matrix m n ℝ) (JTilde : Matrix m nTilde ℝ)
    (x : n → ℝ) (xTilde : nTilde → ℝ) (e : m → ℝ) :
    fullLinearModel J JTilde x xTilde e = reducedLinearModel J x e := by
  have hx0 : xTilde = 0 := funext fun j ↦ (IsEmpty.false j).elim
  rw [fullLinearModel_eq_add, hx0, Matrix.mulVec_zero, add_zero, reducedLinearModel_def]

/-- When there are no absorption changes in the RONI (`xTilde = 0`), `fullLinearModel` coincides
with `reducedLinearModel`. -/
@[simp, grind =]
theorem fullLinearModel_zero_roni {m n nTilde : Type*} [Fintype n] [Fintype nTilde]
    (J : Matrix m n ℝ) (JTilde : Matrix m nTilde ℝ) (x : n → ℝ) (e : m → ℝ) :
    fullLinearModel J JTilde x 0 e = reducedLinearModel J x e := by
  rw [fullLinearModel_eq_add, Matrix.mulVec_zero, add_zero, reducedLinearModel_def]

end LinearizedModel

end Papers.arxiv_2604_26548
