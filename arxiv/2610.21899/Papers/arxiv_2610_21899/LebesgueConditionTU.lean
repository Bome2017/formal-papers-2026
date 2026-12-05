module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralf Stephan, "Isaac's Condition (TU) is
   false", arXiv:2610.21899 (v1), https://arxiv.org/abs/2610.21899v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_21899/README.md.
-/

public import PaperLib.NumberTheory.NormalNumber.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2610_21899.Defs
public import Papers.arxiv_2610_21899.Setting
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Papers.arxiv_2610_21899.DavenportErdosLeVeque

/-!
# Lebesgue-Almost-Everywhere Normality and Condition (TU)

This module formalizes Remark 1.2 of Ralf Stephan,
*"Isaac's Condition (TU) is false"* (`arXiv:2610.21899v1`), unconditionally under standard Lean
axioms:

1. **Fourier decay of Lebesgue measure on `(0, 1]`**: the probability measure
   `volume.restrict (Set.Ioc 0 1)` has `O(|u|⁻¹)` Fourier–Stieltjes decay, whence almost every
   number in `(0, 1]`—and by integer translation invariance, Lebesgue-almost every real number
   (Borel's theorem in base `2`)—is simply normal and in fact normal in base `2`.
2. **Countable dyadic translates and differentiable null-set preservation**: since `dyadicSubring`
   is countable and each map `y ↦ y ^ 2 - d` is everywhere differentiable on `ℝ` (sending Lebesgue
   null sets to Lebesgue null sets), for Lebesgue-almost every `ν : ℝ`, `√(ν + d)` is simply normal
   (and normal) in base `2` simultaneously for all `d ∈ dyadicSubring` with `0 ≤ ν + d`.
3. **Condition (TU) almost everywhere under Lebesgue measure**: for Lebesgue-almost every
   `ν ∈ (0, 1)`, every `ν' ∈ (0, 1)` with `SameTail ν ν'` satisfies
   `Filter.limsup (fun i ↦ freq √ν (n i)) Filter.atTop =
   Filter.limsup (fun i ↦ freq √ν' (n i)) Filter.atTop` along every strictly increasing sequence
   `n : ℕ → ℕ`.

## Main declarations

* `Papers.arxiv_2610_21899.norm_fourierStieltjes_volume_Ioc_le`
* `Papers.arxiv_2610_21899.ae_isSimplyNormal_two_volume`,
  `Papers.arxiv_2610_21899.ae_isNormalInBase_two_volume`
* `Papers.arxiv_2610_21899.countable_dyadicSubring`,
  `Papers.arxiv_2610_21899.ae_isSimplyNormal_two_sqrt_add_dyadic_volume`
* `Papers.arxiv_2610_21899.ae_conditionTU_volume`

## Source correspondence

* `paper-Isaac-TU.tex`:
  * `\label{rem:lebesgue}` — `norm_fourierStieltjes_volume_Ioc_le`,
    `ae_isSimplyNormal_two_volume`, `ae_isNormalInBase_two_volume`,
    `ae_isSimplyNormal_two_sqrt_add_dyadic_volume`, `ae_conditionTU_volume`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21899

open Filter MeasureTheory
open scoped ENNReal

private noncomputable def lebesgueUnit : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

private instance instIsProbabilityMeasureLebesgueUnit : IsProbabilityMeasure lebesgueUnit := by
  refine ⟨?_⟩
  rw [lebesgueUnit, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]

/-- Polynomial `O(|u|⁻¹)` Fourier–Stieltjes decay of Lebesgue measure restricted to `(0, 1]`. -/
theorem norm_fourierStieltjes_volume_Ioc_le {u : ℝ} (hu : 1 ≤ |u|) :
    ‖fourierStieltjes (volume.restrict (Set.Ioc (0 : ℝ) 1)) u‖ ≤
      (1 / Real.pi) * |u| ^ (-1 : ℝ) := by
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hu
    linarith
  let c : ℂ := ((-2 * Real.pi * u : ℝ) : ℂ) * Complex.I
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero ?_ Complex.I_ne_zero
    exact_mod_cast (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hu0)
  have hint_eq : fourierStieltjes (volume.restrict (Set.Ioc (0 : ℝ) 1)) u =
      (Complex.exp c - 1) / c := by
    change realMeasureFourier (volume.restrict (Set.Ioc (0 : ℝ) 1)) u = (Complex.exp c - 1) / c
    rw [realMeasureFourier_def]
    have hfun : (fun x : ℝ ↦ Complex.exp (-((2 * Real.pi * x * u : ℝ) : ℂ) * Complex.I)) =
        fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) := by
      ext x
      congr 1
      dsimp [c]
      push_cast
      ring
    rw [hfun, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_exp_mul_complex hc0]
    simp
  rw [hint_eq, norm_div]
  have hnum : ‖Complex.exp c - 1‖ ≤ 2 := by
    refine (norm_sub_le (Complex.exp c) 1).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I, norm_one]
    norm_num
  have hden : ‖c‖ = 2 * Real.pi * |u| := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_mul, abs_mul, abs_neg, Nat.abs_ofNat, abs_of_pos Real.pi_pos]
  have hden_pos : 0 < ‖c‖ := by
    rw [hden]
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (by positivity)
  calc
    ‖Complex.exp c - 1‖ / ‖c‖ ≤ 2 / (2 * Real.pi * |u|) := by
      rw [hden]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    _ = (1 / Real.pi) * |u| ^ (-1 : ℝ) := by
      rw [Real.rpow_neg (abs_nonneg u), Real.rpow_one]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have habs : |u| ≠ 0 := abs_ne_zero.mpr hu0
      field_simp [hpi, habs]

private lemma ae_isNormalInBase_two_lebesgueUnit :
    ∀ᵐ x ∂lebesgueUnit, Real.IsNormalInBase 2 x :=
  ae_isNormalInBase_two_of_fourierDecay (σ := 1) (C := 1 / Real.pi) one_pos
    fun _ hu ↦ norm_fourierStieltjes_volume_Ioc_le hu

/-- Borel's normal number theorem in base `2`: Lebesgue-almost every real number is normal in
base `2`. -/
theorem ae_isNormalInBase_two_volume :
    ∀ᵐ x : ℝ ∂volume, Real.IsNormalInBase 2 x := by
  let E : Set ℝ := {x : ℝ | ¬ Real.IsNormalInBase 2 x}
  have hE_unit : volume (E ∩ Set.Ioc 0 1) = 0 := by
    have hae := ae_iff.mp ae_isNormalInBase_two_lebesgueUnit
    rw [lebesgueUnit, Measure.restrict_apply' measurableSet_Ioc] at hae
    exact hae
  have hE_shift : ∀ z : ℤ, volume (E ∩ Set.Ioc (z : ℝ) ((z : ℝ) + 1)) = 0 := by
    intro z
    have hpre : (fun x : ℝ ↦ x + (z : ℝ)) ⁻¹' (E ∩ Set.Ioc (z : ℝ) ((z : ℝ) + 1)) =
        E ∩ Set.Ioc 0 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, E,
        Real.isNormalInBase_add_intCast_iff]
      constructor <;> rintro ⟨hx, hlo, hhi⟩ <;> exact ⟨hx, by linarith, by linarith⟩
    rw [← hE_unit, ← hpre, MeasureTheory.measure_preimage_add_right]
  have hE_cover : E = ⋃ z : ℤ, E ∩ Set.Ioc (z : ℝ) ((z : ℝ) + 1) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioc]
    refine ⟨fun hx ↦ ?_, fun ⟨z, hx, _⟩ ↦ hx⟩
    refine ⟨⌈x⌉ - 1, hx, ?_⟩
    have h1 : (⌈x⌉ : ℝ) - 1 < x := by linarith [Int.ceil_lt_add_one x]
    have h2 : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
    push_cast
    exact ⟨h1, by linarith⟩
  rw [ae_iff]
  change volume E = 0
  rw [hE_cover]
  exact measure_iUnion_null hE_shift

/-- Borel's simple normality theorem in base `2`: Lebesgue-almost every real number is simply
normal in base `2`. -/
theorem ae_isSimplyNormal_two_volume :
    ∀ᵐ x : ℝ ∂volume, Real.IsSimplyNormal 2 x := by
  filter_upwards [ae_isNormalInBase_two_volume] with x hx
  exact hx.isSimplyNormal

/-- The subring `dyadicSubring` ($\mathbb{Z}[\tfrac{1}{2}] \subseteq \mathbb{R}$) is countable. -/
theorem countable_dyadicSubring : (dyadicSubring : Set ℝ).Countable := by
  let f : ℤ × ℕ → ℝ := fun p ↦ (p.1 : ℝ) / (2 : ℝ) ^ p.2
  have hsub : (dyadicSubring : Set ℝ) ⊆ Set.range f := by
    intro x hx
    obtain ⟨m, k, rfl⟩ := mem_dyadicSubring_iff.mp hx
    exact ⟨(m, k), rfl⟩
  exact (Set.countable_range f).mono hsub

/-- For Lebesgue-almost every `ν : ℝ`, `√(ν + d)` is simply normal in base `2` simultaneously
for all `d ∈ dyadicSubring` satisfying `0 ≤ ν + d`. -/
theorem ae_isSimplyNormal_two_sqrt_add_dyadic_volume :
    ∀ᵐ ν : ℝ ∂volume, ∀ d ∈ dyadicSubring, 0 ≤ ν + d → Real.IsSimplyNormal 2 √(ν + d) := by
  let E : Set ℝ := {y : ℝ | ¬ Real.IsSimplyNormal 2 y}
  have hE0 : volume E = 0 := ae_iff.mp ae_isSimplyNormal_two_volume
  have hsingle : ∀ d : ℝ,
      ∀ᵐ ν : ℝ ∂volume, 0 ≤ ν + d → Real.IsSimplyNormal 2 √(ν + d) := by
    intro d
    let φ : ℝ → ℝ := fun y ↦ y ^ 2 - d
    have hdiff : DifferentiableOn ℝ φ E :=
      ((differentiable_id.pow 2).sub (differentiable_const d)).differentiableOn
    have himg0 : volume (φ '' E) = 0 :=
      MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hE0
    have hsub : {ν : ℝ | ¬ (0 ≤ ν + d → Real.IsSimplyNormal 2 √(ν + d))} ⊆ φ '' E := by
      intro ν hν
      simp only [Set.mem_ofPred_eq, not_imp] at hν
      refine ⟨√(ν + d), hν.2, ?_⟩
      dsimp [φ]
      rw [Real.sq_sqrt hν.1]
      ring
    rw [ae_iff]
    exact measure_mono_null hsub himg0
  change ∀ᵐ ν : ℝ ∂volume,
    ∀ d ∈ (dyadicSubring : Set ℝ), 0 ≤ ν + d → Real.IsSimplyNormal 2 √(ν + d)
  rw [ae_ball_iff countable_dyadicSubring]
  exact fun d _ ↦ hsingle d

/-- Condition (TU) holds at Lebesgue-almost every `ν`: for `volume`-almost every `ν : ℝ`, if
`ν ∈ (0, 1)`, then every `ν' ∈ (0, 1)` with `SameTail ν ν'` satisfies
`Filter.limsup (fun i ↦ freq √ν (n i)) Filter.atTop =
Filter.limsup (fun i ↦ freq √ν' (n i)) Filter.atTop` along every strictly increasing sequence
`n : ℕ → ℕ`. -/
theorem ae_conditionTU_volume :
    ∀ᵐ ν : ℝ ∂volume, ν ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ ⦃ν' : ℝ⦄, ν' ∈ Set.Ioo (0 : ℝ) 1 → SameTail ν ν' →
        ∀ ⦃n : ℕ → ℕ⦄, StrictMono n →
          Filter.limsup (fun i ↦ freq √ν (n i)) Filter.atTop =
            Filter.limsup (fun i ↦ freq √ν' (n i)) Filter.atTop := by
  filter_upwards [ae_isSimplyNormal_two_sqrt_add_dyadic_volume] with ν hν hν_mem ν' hν'_mem
    htail n hn
  have hnorm_ν : Real.IsSimplyNormal 2 √ν := by
    have h0 := hν 0 dyadicSubring.zero_mem (by linarith [hν_mem.1])
    simpa using h0
  have hnorm_ν' : Real.IsSimplyNormal 2 √ν' := by
    have hd : ν' - ν ∈ dyadicSubring := sameTail_iff.mp htail
    have h1 := hν (ν' - ν) hd (by linarith [hν'_mem.1])
    simpa [add_sub_cancel] using h1
  have htend_ν : Filter.Tendsto (fun i ↦ freq √ν (n i)) Filter.atTop (nhds (1 / 2)) :=
    ((isSimplyNormal_two_iff_tendsto_freq √ν).mp hnorm_ν).comp hn.tendsto_atTop
  have htend_ν' : Filter.Tendsto (fun i ↦ freq √ν' (n i)) Filter.atTop (nhds (1 / 2)) :=
    ((isSimplyNormal_two_iff_tendsto_freq √ν').mp hnorm_ν').comp hn.tendsto_atTop
  rw [htend_ν.limsup_eq, htend_ν'.limsup_eq]

end Papers.arxiv_2610_21899
