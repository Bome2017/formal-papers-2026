module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Basic

import PaperLib.MeasureTheory.Group.TranslationOverlap
import PaperLib.MeasureTheory.Measure.Lattice
import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Probability-Scale Total Variation Distance Extensions

This module defines probability-scale total variation distance
`probTvDist μ ν := (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν` directly on Mathlib's canonical
`MeasureTheory.tvDist` (so `probTvDist P Q = sup_A |P(A) - Q(A)| ∈ [0, 1]` for probability
measures `P, Q`), matching `\dtv(P, Q)` in `arXiv:2602.05862v3`, and develops variational
duality, density, data-processing, product, coupling, and translation-invariance lemmas.

## Main declarations

- `Papers.«arxiv-2602.05862».probTvDist`
- `Papers.«arxiv-2602.05862».abs_measureReal_sub_le_probTvDist_of_eq_mass`
- `Papers.«arxiv-2602.05862».probTvDist_eq_iSup_sub`
- `Papers.«arxiv-2602.05862».sSup_abs_integral_sub_eq_probTvDist`
- `Papers.«arxiv-2602.05862».probTvDist_withDensity_eq_half_integral_abs_sub`
- `Papers.«arxiv-2602.05862».probTvDist_withDensity_eq_integral_posPart`
- `Papers.«arxiv-2602.05862».probTvDist_bind_le`
- `Papers.«arxiv-2602.05862».probTvDist_conv_right_le`
- `Papers.«arxiv-2602.05862».probTvDist_conv_left_le`
- `Papers.«arxiv-2602.05862».probTvDist_conv_le_integral_coupling`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - Section 1 (`\dtv(P, Q) = \sup_{A} |P(A) - Q(A)|`): `probTvDist`, `probTvDist_eq_iSup_sub`.
  - Equation `\label{eqn:TV_as_sup}`: `sSup_abs_integral_sub_eq_probTvDist`,
    `abs_integral_sub_le_probTvDist`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05862

section ProbTV

variable {α : Type*} [MeasurableSpace α]

/-- Probability-scale total variation distance `(1 / 2) * tvDist μ ν` on canonical Mathlib
`MeasureTheory.tvDist`, taking values in `[0, 1]` for probability measures. -/
def probTvDist (μ ν : Measure α) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν

theorem probTvDist_def (μ ν : Measure α) :
    probTvDist μ ν = (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by
  rfl

@[simp]
theorem probTvDist_self (μ : Measure α) : probTvDist μ μ = 0 := by
  simp [probTvDist_def]

theorem probTvDist_comm (μ ν : Measure α) : probTvDist μ ν = probTvDist ν μ := by
  rw [probTvDist_def, probTvDist_def, MeasureTheory.tvDist_comm]

theorem probTvDist_nonneg (μ ν : Measure α) : 0 ≤ probTvDist μ ν := by
  rw [probTvDist_def]
  exact mul_nonneg (by norm_num) MeasureTheory.tvDist_nonneg

theorem probTvDist_le_one (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν ≤ 1 := by
  rw [probTvDist_def]
  have h := MeasureTheory.tvDist_le_add (μ := μ) (ν := ν)
  rw [probReal_univ, probReal_univ] at h
  linarith

theorem probTvDist_triangle (μ ν ρ : Measure α) [IsFiniteMeasure ν] :
    probTvDist μ ρ ≤ probTvDist μ ν + probTvDist ν ρ := by
  rw [probTvDist_def, probTvDist_def, probTvDist_def]
  linarith [MeasureTheory.tvDist_triangle μ ν ρ]

theorem probTvDist_eq_zero_iff {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    probTvDist μ ν = 0 ↔ μ = ν := by
  rw [probTvDist_def, mul_eq_zero]
  simp [MeasureTheory.tvDist_eq_zero_iff]

private lemma measureReal_sub_le_probTvDist_of_eq_mass {P Q : Measure α} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hmass : P univ = Q univ) {A : Set α} (hA : MeasurableSet A) :
    P.real A - Q.real A ≤ probTvDist P Q := by
  have hle_etv : MeasureTheory.etvDist P Q ≤ 2 * ENNReal.ofReal (probTvDist P Q) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), probTvDist_def, ← mul_assoc]
    norm_num
    rw [MeasureTheory.ofReal_tvDist]
  have hA_le : P A ≤ Q A + ENNReal.ofReal (probTvDist P Q) :=
    (MeasureTheory.etvDist_le_two_mul_iff hmass).1 hle_etv A hA
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top Q A, ENNReal.ofReal_ne_top⟩)
    hA_le
  rw [ENNReal.toReal_add (measure_ne_top Q A) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (probTvDist_nonneg P Q), ← measureReal_def, ← measureReal_def] at hr
  linarith

/-- Eventwise discrepancy bound for equal-mass finite measures:
`|P.real A - Q.real A| ≤ probTvDist P Q` for measurable `A`. -/
theorem abs_measureReal_sub_le_probTvDist_of_eq_mass {P Q : Measure α} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hmass : P univ = Q univ) {A : Set α} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ probTvDist P Q := by
  refine abs_le.2 ⟨?_, measureReal_sub_le_probTvDist_of_eq_mass hmass hA⟩
  have h2 := measureReal_sub_le_probTvDist_of_eq_mass hmass.symm hA
  rw [probTvDist_comm] at h2
  linarith

/-- Eventwise discrepancy bound for `probTvDist` on probability measures. -/
theorem abs_measureReal_sub_le_probTvDist (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {A : Set α} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ probTvDist P Q :=
  abs_measureReal_sub_le_probTvDist_of_eq_mass (by simp) hA

/-- One-sided eventwise lower bound for `probTvDist` on probability measures. -/
theorem measureReal_sub_le_probTvDist (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {A : Set α} (hA : MeasurableSet A) :
    P.real A - Q.real A ≤ probTvDist P Q :=
  (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist P Q hA)

/-- Eventwise upper bound for `probTvDist` on equal-mass finite measures. -/
theorem probTvDist_le_of_forall_sub_le_of_eq_mass {P Q : Measure α} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hmass : P univ = Q univ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ A, MeasurableSet A → P.real A - Q.real A ≤ c) :
    probTvDist P Q ≤ c := by
  have hle : MeasureTheory.etvDist P Q ≤ 2 * ENNReal.ofReal c := by
    refine (MeasureTheory.etvDist_le_two_mul_iff hmass).2 fun A hA ↦ ?_
    have hA_le := h A hA
    rw [← ENNReal.ofReal_toReal (measure_ne_top P A), ← ENNReal.ofReal_toReal (measure_ne_top Q A),
      ← measureReal_def, ← measureReal_def, ← ENNReal.ofReal_add measureReal_nonneg hc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hle
  rw [← MeasureTheory.tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hc] at hr
  rw [probTvDist_def]
  linarith

/-- Eventwise upper bound for `probTvDist` on probability measures. -/
theorem probTvDist_le_of_forall_sub_le {P Q : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ A, MeasurableSet A → P.real A - Q.real A ≤ c) :
    probTvDist P Q ≤ c :=
  probTvDist_le_of_forall_sub_le_of_eq_mass (by simp) hc h

/-- Supremum-over-events characterization of `probTvDist` for equal-mass finite measures. -/
theorem probTvDist_eq_iSup_sub {P Q : Measure α} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hmass : P univ = Q univ) :
    probTvDist P Q = sSup { r : ℝ | ∃ A : Set α, MeasurableSet A ∧ r = P.real A - Q.real A } := by
  let S : Set ℝ := { r : ℝ | ∃ A : Set α, MeasurableSet A ∧ r = P.real A - Q.real A }
  have hne : S.Nonempty := ⟨0, ∅, MeasurableSet.empty, by simp⟩
  have hle : ∀ r ∈ S, r ≤ probTvDist P Q := by
    rintro _ ⟨A, hA, rfl⟩
    exact (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist_of_eq_mass hmass hA)
  refine le_antisymm ?_ (csSup_le hne hle)
  have hS0 : 0 ≤ sSup S := le_csSup ⟨probTvDist P Q, hle⟩ ⟨∅, .empty, by simp⟩
  refine probTvDist_le_of_forall_sub_le_of_eq_mass hmass hS0 fun A hA ↦ ?_
  exact le_csSup ⟨probTvDist P Q, hle⟩ ⟨A, hA, rfl⟩

/-- Variational upper bound for `probTvDist` against `[0, 1]`-valued test functions. -/
theorem abs_integral_sub_le_probTvDist {P Q : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : α → ℝ} (hf : Measurable f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ probTvDist P Q := by
  let g : α → ℝ := fun x ↦ f x - 1 / 2
  have hg : Measurable g := hf.sub_const _
  have hgb : ∀ x, |g x| ≤ 1 / 2 := fun x ↦ by
    dsimp only [g]
    exact abs_le.2 ⟨by linarith [(hf01 x).1], by linarith [(hf01 x).2]⟩
  have hf_int (μ : Measure α) [IsProbabilityMeasure μ] : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hf01 x).1], (hf01 x).2⟩)
  have hshift (μ : Measure α) [IsProbabilityMeasure μ] :
      ∫ x, g x ∂μ = (∫ x, f x ∂μ) - 1 / 2 := by
    dsimp only [g]
    rw [integral_sub (hf_int μ) (integrable_const _), integral_const, probReal_univ, one_smul]
  have htv := abs_integral_sub_le_mul_tvDist (μ := P) (ν := Q) hg hgb
  rw [hshift P, hshift Q, sub_sub_sub_cancel_right] at htv
  rw [probTvDist_def]
  linarith

/-- Variational duality of `probTvDist` over measurable functions `[0, 1]`. -/
theorem sSup_abs_integral_sub_eq_probTvDist (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    probTvDist P Q =
      sSup { r : ℝ | ∃ f : α → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
        r = |∫ x, f x ∂P - ∫ x, f x ∂Q| } := by
  let S : Set ℝ :=
    { r : ℝ | ∃ f : α → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      r = |∫ x, f x ∂P - ∫ x, f x ∂Q| }
  have hle : ∀ r ∈ S, r ≤ probTvDist P Q := by
    rintro _ ⟨f, hf, hf01, rfl⟩
    exact abs_integral_sub_le_probTvDist hf hf01
  have hne : S.Nonempty := ⟨0, fun _ ↦ 0, measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩
  refine le_antisymm ?_ (csSup_le hne hle)
  rw [probTvDist_eq_iSup_sub (by simp)]
  refine csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ fun r ⟨A, hA, hr⟩ ↦ ?_
  have hmem : |P.real A - Q.real A| ∈ S := by
    refine ⟨A.indicator (1 : α → ℝ), measurable_one.indicator hA, fun x ↦ ?_, ?_⟩
    · by_cases hx : x ∈ A <;> simp [hx]
    · rw [integral_indicator_one hA, integral_indicator_one hA]
  exact hr ▸ (le_abs_self _).trans (le_csSup ⟨probTvDist P Q, hle⟩ hmem)

/-- Data-processing inequality for measurable pushforwards on `probTvDist`. -/
theorem probTvDist_map_le {β : Type*} [MeasurableSpace β] {f : α → β} (hf : Measurable f)
    (μ ν : Measure α) : probTvDist (μ.map f) (ν.map f) ≤ probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def]
  exact mul_le_mul_of_nonneg_left (tvDist_map_le hf μ ν) (by norm_num)

/-- Exact invariance of `probTvDist` under a measurable equivalence. -/
theorem probTvDist_map_eq_of_measurableEquiv {β : Type*} [MeasurableSpace β] (e : α ≃ᵐ β)
    (μ ν : Measure α) : probTvDist (μ.map e) (ν.map e) = probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def, tvDist_map_eq_of_measurableEquiv]

/-- Data-processing inequality for Markov kernels on `probTvDist`. -/
theorem probTvDist_bind_le {β : Type*} [MeasurableSpace β] (κ : Kernel α β) [IsMarkovKernel κ]
    (μ ν : Measure α) : probTvDist (μ.bind κ) (ν.bind κ) ≤ probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def]
  exact mul_le_mul_of_nonneg_left (tvDist_bind_le κ μ ν) (by norm_num)

/-- Total variation distance between two Dirac measures on a measurable-singleton space. -/
theorem probTvDist_dirac_dirac [MeasurableSingletonClass α] [DecidableEq α] (x y : α) :
    probTvDist (Measure.dirac x) (Measure.dirac y) = if x = y then 0 else 1 := by
  rw [probTvDist_def, tvDist_dirac_dirac]
  split_ifs <;> norm_num

/-- Exact total-variation formula for two densities against a reference measure `ρ`. -/
theorem probTvDist_withDensity_eq_half_integral_abs_sub (ρ : Measure α) {f g : α → ℝ}
    (hf : Integrable f ρ) (hg : Integrable g ρ) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    probTvDist (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂ρ := by
  have hmass : ∀ (h : α → ℝ), Integrable h ρ → (∀ x, 0 ≤ h x) →
      IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (h x)) ∧
        (ρ.withDensity fun x ↦ ENNReal.ofReal (h x)).real univ = ∫ x, h x ∂ρ := by
    intro h hh hh0
    have hli : ∫⁻ x, ENNReal.ofReal (h x) ∂ρ = ENNReal.ofReal (∫ x, h x ∂ρ) :=
      (ofReal_integral_eq_lintegral_ofReal hh (Eventually.of_forall hh0)).symm
    refine ⟨isFiniteMeasure_withDensity (hli ▸ ENNReal.ofReal_ne_top), ?_⟩
    rw [measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hli,
      ENNReal.toReal_ofReal (integral_nonneg hh0)]
  obtain ⟨_, hμ_mass⟩ := hmass f hf hf0
  obtain ⟨_, hν_mass⟩ := hmass g hg hg0
  have hmin_int : Integrable (fun x ↦ min (f x) (g x)) ρ := hf.inf hg
  have hinf_eq :
      (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) ⊓
          (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) =
        ρ.withDensity fun x ↦ ENNReal.ofReal (min (f x) (g x)) := by
    rw [Measure.withDensity_inf_of_aemeasurable ρ hf.aemeasurable.ennreal_ofReal
      hg.aemeasurable.ennreal_ofReal]
    congr 1; ext x; exact (Monotone.map_min (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)).symm
  have hinf_mass := hinf_eq ▸ (hmass _ hmin_int fun x ↦ le_min (hf0 x) (hg0 x)).2
  have hid := ProbabilityTheory.two_mul_inf_real_univ_add_tvDist
    (μ := ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
    (ν := ρ.withDensity fun x ↦ ENNReal.ofReal (g x))
  rw [hμ_mass, hν_mass, hinf_mass] at hid
  rw [probTvDist_def]
  calc (1 / 2 : ℝ) * MeasureTheory.tvDist (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (ρ.withDensity fun x ↦ ENNReal.ofReal (g x))
      = ((∫ x, (f x + g x) ∂ρ) - ∫ x, 2 * min (f x) (g x) ∂ρ) / 2 := by
          rw [integral_add hf hg, integral_const_mul]; linarith
    _ = (1 / 2 : ℝ) * ∫ x, (f x + g x - 2 * min (f x) (g x)) ∂ρ := by
          have hs : (∫ x, f x + g x ∂ρ) - ∫ x, 2 * min (f x) (g x) ∂ρ =
              ∫ x, (f x + g x - 2 * min (f x) (g x)) ∂ρ :=
            (integral_sub (hf.add hg) (hmin_int.const_mul 2)).symm
          rw [hs, one_div_mul_eq_div]
    _ = (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂ρ := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rcases le_total (f x) (g x) with h | h
          · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
          · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring

/-- Positive-part integral representation of `probTvDist` for equal-mass densities. -/
theorem probTvDist_withDensity_eq_integral_posPart (ρ : Measure α) {f g : α → ℝ}
    (hf : Integrable f ρ) (hg : Integrable g ρ) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hmass : ∫ x, f x ∂ρ = ∫ x, g x ∂ρ) :
    probTvDist (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      ∫ x, max (f x - g x) 0 ∂ρ := by
  have hsub : ∫ x, (f x - g x) ∂ρ = 0 := by rw [integral_sub hf hg, hmass, sub_self]
  have hid : ∀ x, max (f x - g x) 0 = (1 / 2 : ℝ) * |f x - g x| + (1 / 2 : ℝ) * (f x - g x) := by
    intro x
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right (sub_nonpos.2 h), abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 h)]; ring
  rw [probTvDist_withDensity_eq_half_integral_abs_sub ρ hf hg hf0 hg0]
  have ha : ∫ x, ((1 / 2 : ℝ) * |f x - g x| + (1 / 2 : ℝ) * (f x - g x)) ∂ρ =
      (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂ρ + (1 / 2 : ℝ) * ∫ x, (f x - g x) ∂ρ := by
    have h1 := integral_add
      (f := fun x ↦ (1 / 2 : ℝ) * |f x - g x|)
      (g := fun x ↦ (1 / 2 : ℝ) * (f x - g x))
      ((hf.sub hg).abs.const_mul (1 / 2 : ℝ))
      ((hf.sub hg).const_mul (1 / 2 : ℝ))
    simpa only [integral_const_mul] using h1
  have h2 : ∫ x, max (f x - g x) 0 ∂ρ =
      (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂ρ + (1 / 2 : ℝ) * ∫ x, (f x - g x) ∂ρ := by
    simp_rw [hid]
    exact ha
  rw [h2, hsub, mul_zero, add_zero]

/-- Tensoring on the right by a probability measure preserves `probTvDist`. -/
theorem probTvDist_prod_right {β : Type*} [MeasurableSpace β] (μ ν : Measure α) (ρ : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure ρ] :
    probTvDist (μ.prod ρ) (ν.prod ρ) = probTvDist μ ν := by
  let lam : Measure α := μ + ν
  have hμ_ac : μ ≪ lam := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν_ac : ν ≪ lam := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let f : α → ℝ := fun x ↦ (μ.rnDeriv lam x).toReal
  let g : α → ℝ := fun x ↦ (ν.rnDeriv lam x).toReal
  have hf_meas : Measurable f := (μ.measurable_rnDeriv lam).ennreal_toReal
  have hg_meas : Measurable g := (ν.measurable_rnDeriv lam).ennreal_toReal
  have hf_ae : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[lam] μ.rnDeriv lam :=
    (μ.rnDeriv_lt_top lam).mono fun x hx ↦ ENNReal.ofReal_toReal hx.ne
  have hg_ae : (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[lam] ν.rnDeriv lam :=
    (ν.rnDeriv_lt_top lam).mono fun x hx ↦ ENNReal.ofReal_toReal hx.ne
  have hμ_eq : lam.withDensity (fun x ↦ ENNReal.ofReal (f x)) = μ := by
    rw [withDensity_congr_ae hf_ae, Measure.withDensity_rnDeriv_eq μ lam hμ_ac]
  have hν_eq : lam.withDensity (fun x ↦ ENNReal.ofReal (g x)) = ν := by
    rw [withDensity_congr_ae hg_ae, Measure.withDensity_rnDeriv_eq ν lam hν_ac]
  have hf_int : Integrable f lam :=
    integrable_toReal_of_lintegral_ne_top (μ.measurable_rnDeriv lam).aemeasurable
      ((Measure.lintegral_rnDeriv_le).trans_lt (measure_lt_top μ univ)).ne
  have hg_int : Integrable g lam :=
    integrable_toReal_of_lintegral_ne_top (ν.measurable_rnDeriv lam).aemeasurable
      ((Measure.lintegral_rnDeriv_le).trans_lt (measure_lt_top ν univ)).ne
  have hμ_prod : (lam.prod ρ).withDensity (fun p ↦ ENNReal.ofReal (f p.1)) = μ.prod ρ := by
    refine (Measure.ext_prod fun {S T} hS hT ↦ ?_).symm
    rw [Measure.prod_prod, withDensity_apply _ (hS.prod hT), ← Measure.prod_restrict,
      lintegral_prod (fun p : α × β ↦ ENNReal.ofReal (f p.1))
        (hf_meas.ennreal_ofReal.comp measurable_fst).aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ,
      lintegral_mul_const _ hf_meas.ennreal_ofReal, ← withDensity_apply _ hS, hμ_eq]
  have hν_prod : (lam.prod ρ).withDensity (fun p ↦ ENNReal.ofReal (g p.1)) = ν.prod ρ := by
    refine (Measure.ext_prod fun {S T} hS hT ↦ ?_).symm
    rw [Measure.prod_prod, withDensity_apply _ (hS.prod hT), ← Measure.prod_restrict,
      lintegral_prod (fun p : α × β ↦ ENNReal.ofReal (g p.1))
        (hg_meas.ennreal_ofReal.comp measurable_fst).aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ,
      lintegral_mul_const _ hg_meas.ennreal_ofReal, ← withDensity_apply _ hS, hν_eq]
  rw [← hμ_prod, ← hν_prod, probTvDist_withDensity_eq_half_integral_abs_sub (lam.prod ρ)
    (hf_int.comp_fst ρ) (hg_int.comp_fst ρ) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ ENNReal.toReal_nonneg),
    integral_prod (fun p : α × β ↦ |f p.1 - g p.1|)
      ((hf_int.comp_fst ρ).sub (hg_int.comp_fst ρ)).abs]
  simp only [integral_const, probReal_univ, one_smul]
  rw [← probTvDist_withDensity_eq_half_integral_abs_sub lam hf_int hg_int
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg), hμ_eq, hν_eq]

/-- Tensoring on the left by a probability measure preserves `probTvDist`. -/
theorem probTvDist_prod_left {β : Type*} [MeasurableSpace β] (ρ : Measure α) (μ ν : Measure β)
    [IsProbabilityMeasure ρ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    probTvDist (ρ.prod μ) (ρ.prod ν) = probTvDist μ ν := by
  have h := probTvDist_map_eq_of_measurableEquiv (MeasurableEquiv.prodComm (α := α) (β := β))
    (ρ.prod μ) (ρ.prod ν)
  have hcoe : (⇑(MeasurableEquiv.prodComm (α := α) (β := β))) = Prod.swap := rfl
  rw [hcoe, Measure.prod_swap, Measure.prod_swap, probTvDist_prod_right] at h
  exact h.symm

end ProbTV

section ProbTVAdditive

variable {α : Type*} [MeasurableSpace α] [AddCommMonoid α] [MeasurableAdd₂ α]

theorem probTvDist_conv_right_le (μ ν ρ : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsProbabilityMeasure ρ] : probTvDist (μ ∗ ρ) (ν ∗ ρ) ≤ probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def]
  exact mul_le_mul_of_nonneg_left (tvDist_conv_right_le μ ν ρ) (by norm_num)

theorem probTvDist_conv_left_le (ρ μ ν : Measure α) [IsProbabilityMeasure ρ] [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : probTvDist (ρ ∗ μ) (ρ ∗ ν) ≤ probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def]
  exact mul_le_mul_of_nonneg_left (tvDist_conv_left_le ρ μ ν) (by norm_num)

theorem probTvDist_conv_left_le_integral (μ ρ : Measure α) [IsProbabilityMeasure μ]
    [IsFiniteMeasure ρ]
    (hint : Integrable (fun x ↦ probTvDist (Measure.dirac x ∗ ρ) ρ) μ) :
    probTvDist (μ ∗ ρ) ρ ≤ ∫ x, probTvDist (Measure.dirac x ∗ ρ) ρ ∂μ := by
  have hint2 : Integrable (fun x ↦ MeasureTheory.tvDist (Measure.dirac x ∗ ρ) ρ) μ := by
    convert hint.const_mul 2 using 1
    ext x
    rw [probTvDist_def, ← mul_assoc]
    norm_num
  have htv := tvDist_conv_left_le_integral μ ρ hint2
  rw [probTvDist_def]
  have hhalf : (∫ x, probTvDist (Measure.dirac x ∗ ρ) ρ ∂μ) =
      (1 / 2 : ℝ) * (∫ x, MeasureTheory.tvDist (Measure.dirac x ∗ ρ) ρ ∂μ) := by
    simp_rw [probTvDist_def, integral_const_mul]
  linarith

/-- Coupling upper bound for total variation distance after convolution with a probability
measure `ρ`. -/
theorem probTvDist_conv_le_integral_coupling (P Q ρ : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure ρ] (π : Measure (α × α))
    (hπ1 : π.fst = P) (hπ2 : π.snd = Q)
    (hint : Integrable (fun p : α × α ↦
      probTvDist (Measure.dirac p.1 ∗ ρ) (Measure.dirac p.2 ∗ ρ)) π) :
    probTvDist (P ∗ ρ) (Q ∗ ρ) ≤
      ∫ p : α × α, probTvDist (Measure.dirac p.1 ∗ ρ) (Measure.dirac p.2 ∗ ρ) ∂π := by
  have hpi_univ : π univ = 1 := by
    have := Measure.fst_apply (ρ := π) MeasurableSet.univ
    rw [hπ1, measure_univ, preimage_univ] at this
    exact this.symm
  have : IsProbabilityMeasure π := ⟨hpi_univ⟩
  have hbound : 0 ≤ ∫ p : α × α,
      probTvDist (Measure.dirac p.1 ∗ ρ) (Measure.dirac p.2 ∗ ρ) ∂π :=
    integral_nonneg fun _ ↦ probTvDist_nonneg _ _
  refine probTvDist_le_of_forall_sub_le hbound fun A hA ↦ ?_
  let fA : α → ℝ := fun x ↦ (Measure.dirac x ∗ ρ).real A
  have hfA_eq (x : α) : fA x = ∫ y, A.indicator (1 : α → ℝ) (x + y) ∂ρ := by
    have hsm : Measurable fun y ↦ x + y := measurable_const_add x
    rw [show fA x = (Measure.dirac x ∗ ρ).real A from rfl, Measure.dirac_conv,
      ← integral_indicator_one hA, integral_map hsm.aemeasurable
        ((measurable_one.indicator hA).aestronglyMeasurable)]
  have hfA_meas : Measurable fA := by
    have hjoint : StronglyMeasurable
        (Function.uncurry fun x y : α ↦ A.indicator (1 : α → ℝ) (x + y)) :=
      ((measurable_one.indicator hA).comp measurable_add).stronglyMeasurable
    have hm := (hjoint.integral_prod_right (ν := ρ)).measurable
    convert hm using 1; ext x; exact hfA_eq x
  have hfA_bdd (x : α) : ‖fA x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hconv_real (μ : Measure α) [IsProbabilityMeasure μ] : (μ ∗ ρ).real A = ∫ x, fA x ∂μ := by
    have hjoint : Integrable (fun q : α × α ↦ A.indicator (1 : α → ℝ) (q.1 + q.2)) (μ.prod ρ) := by
      refine Integrable.of_bound
        (((measurable_one.indicator hA).comp measurable_add).aestronglyMeasurable) 1
        (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases hq : q.1 + q.2 ∈ A <;> simp [hq]
    rw [Measure.conv, ← integral_indicator_one hA, integral_map measurable_add.aemeasurable
        ((measurable_one.indicator hA).aestronglyMeasurable), integral_prod _ hjoint]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ (hfA_eq x).symm)
  have hP : (P ∗ ρ).real A = ∫ p : α × α, fA p.1 ∂π := by
    rw [hconv_real P, ← hπ1, Measure.fst,
      integral_map measurable_fst.aemeasurable hfA_meas.aestronglyMeasurable]
  have hQ : (Q ∗ ρ).real A = ∫ p : α × α, fA p.2 ∂π := by
    rw [hconv_real Q, ← hπ2, Measure.snd,
      integral_map measurable_snd.aemeasurable hfA_meas.aestronglyMeasurable]
  have hsub : (P ∗ ρ).real A - (Q ∗ ρ).real A = ∫ p : α × α, (fA p.1 - fA p.2) ∂π := by
    rw [hP, hQ, ← integral_sub]
    · exact Integrable.of_bound (hfA_meas.comp measurable_fst).aestronglyMeasurable 1
        (Eventually.of_forall fun p ↦ hfA_bdd p.1)
    · exact Integrable.of_bound (hfA_meas.comp measurable_snd).aestronglyMeasurable 1
        (Eventually.of_forall fun p ↦ hfA_bdd p.2)
  rw [hsub]
  refine integral_mono ?_ hint fun p ↦ ?_
  · refine Integrable.sub ?_ ?_
    · exact Integrable.of_bound (hfA_meas.comp measurable_fst).aestronglyMeasurable 1
        (Eventually.of_forall fun p ↦ hfA_bdd p.1)
    · exact Integrable.of_bound (hfA_meas.comp measurable_snd).aestronglyMeasurable 1
        (Eventually.of_forall fun p ↦ hfA_bdd p.2)
  · exact (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist_of_eq_mass (by
      rw [Measure.dirac_conv, Measure.dirac_conv,
        Measure.map_apply (measurable_const_add p.1) MeasurableSet.univ,
        Measure.map_apply (measurable_const_add p.2) MeasurableSet.univ,
        preimage_univ, preimage_univ]) hA)

end ProbTVAdditive

section ProbTVGroup

variable {α : Type*} [MeasurableSpace α] [AddCommGroup α] [MeasurableAdd₂ α]

theorem probTvDist_dirac_conv_dirac_conv (μ : Measure α) [SFinite μ] (x y : α) :
    probTvDist (Measure.dirac x ∗ μ) (Measure.dirac y ∗ μ) =
      probTvDist (Measure.dirac (x - y) ∗ μ) μ := by
  rw [probTvDist_def, probTvDist_def, tvDist_dirac_conv_dirac_conv]

theorem probTvDist_dirac_conv_self_neg (μ : Measure α) [SFinite μ] (a : α) :
    probTvDist (Measure.dirac a ∗ μ) μ = probTvDist (Measure.dirac (-a) ∗ μ) μ := by
  rw [probTvDist_def, probTvDist_def, tvDist_dirac_conv_self_neg]

end ProbTVGroup

end Papers.arxiv_2602_05862
