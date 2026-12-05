module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, Milan Korda,
   "Bounding extreme events in dynamical systems over an infinite time horizon",
   arXiv:2609.30821 (v1), https://arxiv.org/abs/2609.30821v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2609_30821.DiscountedLiouville

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Equivalence of Discounted and Artificial-Clock Liouville Equations

This module formalizes the one-to-one pushforward correspondence between weak solutions of the
time-discounted Liouville equation on `[0, ∞) × X` and weak solutions of the discounted clock
Liouville equation on `[0, 1] × X` from Section 4.3 of Sehnalová and Korda,
*Bounding extreme events in dynamical systems over an infinite time horizon*
(`arXiv:2609.30821v1`), under standard Lean axioms.

All results hold for arbitrary state constraint sets `X`, initial sets `X₀`, and vector fields `f`
assuming only positivity of the discount rate `0 < α`; no compactness, closedness, measurability,
or Lipschitz assumptions on `X`, `X₀`, or `f` are imposed.

## Main declarations

- `Papers.arxiv_2609_30821.clockPushTriple`: pushforward `(μ₀, ν, νT) ↦ (g_# μ₀, g_# ν, g_# νT)`
  under `clockMap α` (`(t, x) ↦ (e^{-α t}, x)`).
- `Papers.arxiv_2609_30821.IsDiscountedLiouvilleSolution.map_clockMap`,
  `Papers.arxiv_2609_30821.isProbSupported_map_clockMap_iff`: forward soundness of `clockMap α`
  from discounted Liouville solutions to discounted clock Liouville solutions and equivalence of
  initial probability-measure support on `{0} × X₀` and `{1} × X₀`.
- `Papers.arxiv_2609_30821.IsClockLiouvilleSolution.zero_slice_eq_zero`,
  `Papers.arxiv_2609_30821.IsClockLiouvilleSolution.zero_slice_state_eq_zero`: every solution of
  the discounted clock Liouville equation with `0 < α` assigns zero mass to `{0} × ℝⁿ` and hence
  to `{0} × X`.
- `Papers.arxiv_2609_30821.clockInvRestrict`,
  `Papers.arxiv_2609_30821.clockPullTriple`,
  `Papers.arxiv_2609_30821.IsClockLiouvilleSolution.map_clockInvRestrict`: inverse pushforward
  along `clockInvMap α` (`(s, x) ↦ (-α⁻¹ log s, x)`) after restricting occupation and terminal
  measures to `(0, 1] × ℝⁿ`, proved sound via smooth large-time cutoffs and dominated convergence.
- `Papers.arxiv_2609_30821.clockPullTriple_clockPushTriple`,
  `Papers.arxiv_2609_30821.clockPushTriple_clockPullTriple`,
  `Papers.arxiv_2609_30821.discountedClockSolutionEquiv`,
  `Papers.arxiv_2609_30821.discountedClockProbSolutionEquiv`: mutual-inverse identities and
  exact bijections between discounted Liouville solutions and discounted clock Liouville solutions
  (with and without probability normalization on the initial measure).

## Source correspondence

- `main_submitted.tex`, Section 4.3 (`\label{sec:discounted_clock}`,
  Proposition 5, lines 980–1182):
  - Forward pushforward correspondence (lines 988–998, 1020–1045): `clockPushTriple`,
    `IsDiscountedLiouvilleSolution.map_clockMap`, `isProbSupported_map_clockMap_iff`.
  - Zero mass at `s = 0` (`\eqref{eq:s_zero_masses}`, lines 999–1005, 1047–1095):
    `IsClockLiouvilleSolution.zero_slice_eq_zero`,
    `IsClockLiouvilleSolution.zero_slice_state_eq_zero`.
  - Inverse pushforward, smooth time-cutoff approximation, and mutual-inverse equivalence
    (lines 1006–1017, 1096–1182): `clockInvRestrict`, `clockPullTriple`,
    `IsClockLiouvilleSolution.map_clockInvRestrict`, `clockPullTriple_clockPushTriple`,
    `clockPushTriple_clockPullTriple`, `discountedClockSolutionEquiv`,
    `discountedClockProbSolutionEquiv`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_30821

private abbrev TimeState (n : ℕ) := ℝ × EuclideanSpace ℝ (Fin n)

/-- Product type of initial, occupation, and terminal Borel measures on `ℝ × ℝⁿ`. -/
abbrev ClockMeasureTriple (n : ℕ) :=
  Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
    Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
    Measure (ℝ × EuclideanSpace ℝ (Fin n))

/-! ### Part 1: Forward Pushforward, Inverse Restriction, and Support Transport -/

/-- Forward pushforward `(μ₀, ν, νT) ↦ (g_# μ₀, g_# ν, g_# νT)` of a measure triple along the
artificial-clock coordinate map `clockMap α` (`(t, x) ↦ (e^{-α t}, x)`). -/
noncomputable def clockPushTriple {n : ℕ} (α : ℝ)
    (t : Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
      Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
      Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
      Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
      Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (t.1.map (clockMap α), t.2.1.map (clockMap α), t.2.2.map (clockMap α))

theorem clockPushTriple_def {n : ℕ} (α : ℝ) (t : ClockMeasureTriple n) :
    clockPushTriple α t =
      (t.1.map (clockMap α), t.2.1.map (clockMap α), t.2.2.map (clockMap α)) := by rfl

@[simp, grind =]
theorem clockPushTriple_mk {n : ℕ} (α : ℝ) (μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    clockPushTriple α (μ₀, ν, νT) =
      (μ₀.map (clockMap α), ν.map (clockMap α), νT.map (clockMap α)) := by rfl

@[simp, grind =]
theorem clockPushTriple_fst {n : ℕ} (α : ℝ) (t : ClockMeasureTriple n) :
    (clockPushTriple α t).1 = t.1.map (clockMap α) := by rfl

@[simp, grind =]
theorem clockPushTriple_snd_fst {n : ℕ} (α : ℝ) (t : ClockMeasureTriple n) :
    (clockPushTriple α t).2.1 = t.2.1.map (clockMap α) := by rfl

@[simp, grind =]
theorem clockPushTriple_snd_snd {n : ℕ} (α : ℝ) (t : ClockMeasureTriple n) :
    (clockPushTriple α t).2.2 = t.2.2.map (clockMap α) := by rfl

/-- Pushing forward the all-zero measure triple along `clockMap α` yields `(0, 0, 0)`. -/
theorem clockPushTriple_zero {n : ℕ} (α : ℝ) :
    clockPushTriple (n := n) α (0, 0, 0) = (0, 0, 0) := by simp [clockPushTriple_def]

/-- Inverse pushforward `(g⁻¹)_# (ν₁|_{(0, 1] × ℝⁿ})` of a clock-space measure along
`clockInvMap α` (`(s, x) ↦ (-α⁻¹ log s, x)`) after restricting to `(0, 1] × ℝⁿ`. -/
noncomputable def clockInvRestrict {n : ℕ} (α : ℝ)
    (ν₁ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (ν₁.restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ)).map (clockInvMap α)

theorem clockInvRestrict_def {n : ℕ} (α : ℝ) (ν₁ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    clockInvRestrict α ν₁ =
      (ν₁.restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ)).map (clockInvMap α) := by rfl

@[simp]
theorem clockInvRestrict_zero {n : ℕ} (α : ℝ) :
    clockInvRestrict (n := n) α 0 = 0 := by simp [clockInvRestrict_def]

instance isFiniteMeasure_clockInvRestrict {n : ℕ} (α : ℝ)
    (ν₁ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν₁] :
    IsFiniteMeasure (clockInvRestrict α ν₁) := by
  rw [clockInvRestrict_def]; infer_instance

/-- Inverse pushforward
`(μ₁, ν₁, ν₁T) ↦ ((g⁻¹)_# μ₁, clockInvRestrict α ν₁, clockInvRestrict α ν₁T)`
from clock-space measure triples back to time-space measure triples. -/
noncomputable def clockPullTriple {n : ℕ} (α : ℝ)
    (t : Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
      Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
      Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
      Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
      Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (t.1.map (clockInvMap α), clockInvRestrict α t.2.1, clockInvRestrict α t.2.2)

theorem clockPullTriple_def {n : ℕ} (α : ℝ) (t : ClockMeasureTriple n) :
    clockPullTriple α t =
      (t.1.map (clockInvMap α), clockInvRestrict α t.2.1, clockInvRestrict α t.2.2) := by rfl

@[simp, grind =]
theorem clockPullTriple_mk {n : ℕ} (α : ℝ) (μ₁ ν₁ ν₁T : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    clockPullTriple α (μ₁, ν₁, ν₁T) =
      (μ₁.map (clockInvMap α), clockInvRestrict α ν₁, clockInvRestrict α ν₁T) := by rfl

@[simp, grind =]
theorem clockPullTriple_fst {n : ℕ} (α : ℝ) (t : ClockMeasureTriple n) :
    (clockPullTriple α t).1 = t.1.map (clockInvMap α) := by rfl

@[simp, grind =]
theorem clockPullTriple_snd_fst {n : ℕ} (α : ℝ) (t : ClockMeasureTriple n) :
    (clockPullTriple α t).2.1 = clockInvRestrict α t.2.1 := by rfl

@[simp, grind =]
theorem clockPullTriple_snd_snd {n : ℕ} (α : ℝ) (t : ClockMeasureTriple n) :
    (clockPullTriple α t).2.2 = clockInvRestrict α t.2.2 := by rfl

/-- Pulling back the all-zero measure triple along `clockInvMap α` yields `(0, 0, 0)`. -/
theorem clockPullTriple_zero {n : ℕ} (α : ℝ) :
    clockPullTriple (n := n) α (0, 0, 0) = (0, 0, 0) := by simp [clockPullTriple_def]

/-- Outer-null support transport under `Measure.map` via a measurable left inverse on `Ω₁`,
requiring no measurability assumption on `Ω₁` or `Ω₂`. -/
private theorem map_compl_eq_zero_of_leftInv {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g g_inv : α → α} (hg : Measurable g) (hg_inv : Measurable g_inv)
    {Ω₁ Ω₂ S : Set α} (hS : MeasurableSet S) (hΩ₁ : μ Ω₁ᶜ = 0)
    (hmaps : ∀ x ∈ Ω₁, g x ∈ S) (hleft : ∀ x ∈ Ω₁, g_inv (g x) = x)
    (hinv_sub : ∀ y ∈ S, g_inv y ∈ Ω₁ → y ∈ Ω₂) :
    (μ.map g) Ω₂ᶜ = 0 := by
  let E := toMeasurable μ Ω₁ᶜ
  let B : Set α := Sᶜ ∪ g_inv ⁻¹' E
  have hB_meas : MeasurableSet B :=
    hS.compl.union ((measurableSet_toMeasurable _ _).preimage hg_inv)
  have hsub : Ω₂ᶜ ⊆ B := fun y hy ↦ by
    by_cases hyS : y ∈ S
    · exact Or.inr (subset_toMeasurable _ _ fun hmem ↦ hy (hinv_sub y hyS hmem))
    · exact Or.inl hyS
  refine measure_mono_null hsub ?_
  rw [Measure.map_apply hg hB_meas]
  have hpre : g ⁻¹' B ⊆ Ω₁ᶜ ∪ E := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω₁
    · rcases hx with hx1 | hx2
      · exact False.elim (hx1 (hmaps x hxΩ))
      · exact Or.inr (by simpa [hleft x hxΩ] using hx2)
    · exact Or.inl hxΩ
  exact measure_mono_null hpre (measure_union_null hΩ₁ (by rw [measure_toMeasurable, hΩ₁]))

/-- Transferring a.e. strong measurability along `Measure.map` when `g_inv` is a measurable
a.e. left inverse of `g`. -/
private theorem aestronglyMeasurable_map_of_leftInv {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g g_inv : α → α} (hg : Measurable g) (hg_inv : Measurable g_inv)
    (hμS : ∀ {S : Set α}, MeasurableSet S → (∀ᵐ x ∂μ, g x ∈ S) → (μ.map g) Sᶜ = 0)
    {S : Set α} (hS : MeasurableSet S) (haeS : ∀ᵐ x ∂μ, g x ∈ S)
    (hleft : ∀ᵐ x ∂μ, g_inv (g x) = x) {G H : α → ℝ}
    (hH : AEStronglyMeasurable H μ) (heq : ∀ y ∈ S, H (g_inv y) = G y) :
    AEStronglyMeasurable G (μ.map g) := by
  let H₀ := hH.mk H
  have hH₀_meas : StronglyMeasurable H₀ := hH.stronglyMeasurable_mk
  refine (hH₀_meas.comp_measurable hg_inv).aestronglyMeasurable.congr ?_
  let N := {x | H x ≠ H₀ x}
  have hN_zero : μ N = 0 := ae_iff.mp hH.ae_eq_mk
  let E_N := toMeasurable μ N
  let B : Set α := Sᶜ ∪ g_inv ⁻¹' E_N
  have hB_zero : (μ.map g) B = 0 := by
    refine measure_union_null (hμS hS haeS) ?_
    rw [Measure.map_apply hg ((measurableSet_toMeasurable _ _).preimage hg_inv)]
    have hpre : g ⁻¹' (g_inv ⁻¹' E_N) ⊆ {x | g_inv (g x) ≠ x} ∪ E_N := fun x hx ↦ by
      by_cases hgx : g_inv (g x) = x
      · exact Or.inr (by simpa [hgx] using hx)
      · exact Or.inl hgx
    exact measure_mono_null hpre
      (measure_union_null (ae_iff.mp hleft) (by rw [measure_toMeasurable, hN_zero]))
  have hae_notB : ∀ᵐ y ∂(μ.map g), y ∉ B := ae_iff.mpr (by simpa using hB_zero)
  filter_upwards [hae_notB] with y hy
  have hyS : y ∈ S := by by_contra hnot; exact hy (Or.inl hnot)
  have hyN : g_inv y ∉ N := fun hmem ↦ hy (Or.inr (subset_toMeasurable _ _ hmem))
  have hHH₀ : H (g_inv y) = H₀ (g_inv y) := not_ne_iff.mp hyN
  rw [Function.comp_apply, ← hHH₀, heq y hyS]

private theorem map_compl_eq_zero_of_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → α} (hg : Measurable g) {S : Set α}
    (hS : MeasurableSet S) (hae : ∀ᵐ x ∂μ, g x ∈ S) : (μ.map g) Sᶜ = 0 := by
  rw [Measure.map_apply hg hS.compl]
  exact ae_iff.mp hae

private theorem map_clockMap_init_compl_eq_zero {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ} (hα : α ≠ 0)
    {μ₀ : Measure (TimeState n)} (hμ₀ : μ₀ ({(0 : ℝ)} ×ˢ X₀)ᶜ = 0) :
    (μ₀.map (clockMap α)) ({(1 : ℝ)} ×ˢ X₀)ᶜ = 0 :=
  map_compl_eq_zero_of_leftInv (measurable_clockMap α) (measurable_clockInvMap α)
    ((measurableSet_singleton (1 : ℝ)).prod MeasurableSet.univ) hμ₀
    (fun q hq ↦ ⟨by have h0 : q.1 = 0 := hq.1; simp [clockMap_fst, h0], trivial⟩)
    (fun q _ ↦ clockInvMap_clockMap hα q)
    (fun p hp hmem ↦ ⟨hp.1, by simpa [clockInvMap_snd] using hmem.2⟩)

private theorem init_compl_eq_zero_of_map_clockMap {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ} (hα : α ≠ 0)
    {μ₀ : Measure (TimeState n)} (hμ₁ : (μ₀.map (clockMap α)) ({(1 : ℝ)} ×ˢ X₀)ᶜ = 0) :
    μ₀ ({(0 : ℝ)} ×ˢ X₀)ᶜ = 0 := by
  let E := toMeasurable (μ₀.map (clockMap α)) ({(1 : ℝ)} ×ˢ X₀)ᶜ
  have hE_zero : μ₀ (clockMap α ⁻¹' E) = 0 := by
    rw [← Measure.map_apply (measurable_clockMap α) (measurableSet_toMeasurable _ _),
      measure_toMeasurable]
    exact hμ₁
  have hsub : ({(0 : ℝ)} ×ˢ X₀)ᶜ ⊆ clockMap α ⁻¹' E := fun q hq ↦
    subset_toMeasurable (μ₀.map (clockMap α)) ({(1 : ℝ)} ×ˢ X₀)ᶜ fun hmem ↦ hq <| by
      have hexp : Real.exp (-α * q.1) = 1 := by simpa [clockMap_fst] using hmem.1
      rw [Real.exp_eq_one_iff, mul_eq_zero, neg_eq_zero] at hexp
      exact ⟨hexp.resolve_left hα, by simpa [clockMap_snd] using hmem.2⟩
  exact measure_mono_null hsub hE_zero

/-- For `α ≠ 0`, `clockMap α` preserves Borel probability measures between `{0} × X₀` and
`{1} × X₀` without any measurability hypothesis on `X₀`. -/
theorem isProbSupported_map_clockMap_iff {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ} (hα : α ≠ 0)
    {μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} :
    IsProbSupported ({(1 : ℝ)} ×ˢ X₀) (μ₀.map (clockMap α)) ↔
      IsProbSupported ({(0 : ℝ)} ×ˢ X₀) μ₀ := by
  rw [isProbSupported_iff, isProbSupported_iff]
  refine ⟨fun ⟨hprob, hnull⟩ ↦ ⟨⟨?_⟩, init_compl_eq_zero_of_map_clockMap hα hnull⟩,
    fun ⟨hprob, hnull⟩ ↦ ⟨⟨?_⟩, map_clockMap_init_compl_eq_zero hα hnull⟩⟩
  · have huniv := hprob.measure_univ
    rwa [Measure.map_apply (measurable_clockMap α) MeasurableSet.univ, Set.preimage_univ] at huniv
  · rw [Measure.map_apply (measurable_clockMap α) MeasurableSet.univ, Set.preimage_univ]
    exact hprob.measure_univ

/-- Pushing a finite Radon measure supported on `{0} × X₀` forward along `clockMap α` (`α ≠ 0`)
yields a finite Radon measure supported on `{1} × X₀`. -/
theorem isRadonSupported_init_map_clockMap {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ} (hα : α ≠ 0)
    {μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ₀]
    (hμ₀ : IsRadonSupported ({(0 : ℝ)} ×ˢ X₀) μ₀) :
    IsRadonSupported ({(1 : ℝ)} ×ˢ X₀) (μ₀.map (clockMap α)) :=
  isRadonSupported_iff.mpr ⟨inferInstance, map_clockMap_init_compl_eq_zero hα hμ₀.compl_eq_zero⟩

/-- Pushing a finite Radon measure supported on `[0, ∞) × X` forward along `clockMap α` (`0 < α`)
yields a finite Radon measure supported on `(0, 1] × X`. -/
theorem isRadonSupported_Ioc_map_clockMap {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ} (hα : 0 < α)
    {ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν]
    (hν : IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) ν) :
    IsRadonSupported (Set.Ioc (0 : ℝ) 1 ×ˢ X) (ν.map (clockMap α)) :=
  isRadonSupported_iff.mpr ⟨inferInstance,
    map_compl_eq_zero_of_leftInv (measurable_clockMap α) (measurable_clockInvMap α)
      (measurableSet_Ioc.prod MeasurableSet.univ) hν.compl_eq_zero
      (fun q hq ↦ mapsTo_clockMap hα.le Set.univ ⟨hq.1, trivial⟩)
      (fun q _ ↦ clockInvMap_clockMap hα.ne' q)
      (fun p hp hmem ↦ ⟨hp.1, by simpa [clockInvMap_snd] using hmem.2⟩)⟩

/-- Pushing a finite Radon measure supported on `[0, ∞) × X` forward along `clockMap α` (`0 < α`)
yields a finite Radon measure supported on `[0, 1] × X`. -/
theorem isRadonSupported_Icc_map_clockMap {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ} (hα : 0 < α)
    {ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν]
    (hν : IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) ν) :
    IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ X) (ν.map (clockMap α)) :=
  (isRadonSupported_Ioc_map_clockMap hα hν).mono (Set.prod_mono_left Set.Ioc_subset_Icc_self)

/-- Pushing a finite Radon measure supported on `{1} × X₀` forward along `clockInvMap α` yields a
finite Radon measure supported on `{0} × X₀`. -/
theorem isRadonSupported_init_map_clockInvMap {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (α : ℝ)
    {μ₁ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ₁]
    (hμ₁ : IsRadonSupported ({(1 : ℝ)} ×ˢ X₀) μ₁) :
    IsRadonSupported ({(0 : ℝ)} ×ˢ X₀) (μ₁.map (clockInvMap α)) :=
  isRadonSupported_iff.mpr ⟨inferInstance,
    map_compl_eq_zero_of_leftInv (measurable_clockInvMap α) (measurable_clockMap α)
      ((measurableSet_singleton (0 : ℝ)).prod MeasurableSet.univ) hμ₁.compl_eq_zero
      (fun p hp ↦ ⟨by have h1 : p.1 = 1 := hp.1; simp [clockInvMap_fst, h1], trivial⟩)
      (fun p hp ↦ by
        have h1 : p.1 = 1 := hp.1
        have hinv : clockInvMap α p = (0, p.2) := by ext <;> simp [clockInvMap_fst, h1]
        rw [hinv, clockMap_zero_fst]; ext <;> simp [h1])
      (fun q hq hmem ↦ ⟨hq.1, by simpa [clockMap_snd] using hmem.2⟩)⟩

/-- Pulling back a finite Radon measure on `[0, 1] × X` via `clockInvRestrict α` (`0 < α`) yields
a finite Radon measure supported on `[0, ∞) × X`. -/
theorem isRadonSupported_clockInvRestrict {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ} (hα : 0 < α)
    {ν₁ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ν₁]
    (hν₁ : IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ X) ν₁) :
    IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) (clockInvRestrict α ν₁) := by
  let S₁ : Set (TimeState n) := Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ
  have hS₁_meas : MeasurableSet S₁ := measurableSet_Ioc.prod MeasurableSet.univ
  have hrest_null : (ν₁.restrict S₁) (Set.Ioc (0 : ℝ) 1 ×ˢ X)ᶜ = 0 := by
    have hsub : (Set.Ioc (0 : ℝ) 1 ×ˢ X)ᶜ ⊆ S₁ᶜ ∪ (Set.Icc (0 : ℝ) 1 ×ˢ X)ᶜ := fun p hp ↦ by
      by_cases hpS₁ : p ∈ S₁
      · exact Or.inr fun hIcc ↦ hp ⟨⟨hpS₁.1.1, hIcc.1.2⟩, hIcc.2⟩
      · exact Or.inl hpS₁
    have hS₁c : (ν₁.restrict S₁) S₁ᶜ = 0 := by
      rw [Measure.restrict_apply' hS₁_meas, Set.compl_inter_self, measure_empty]
    have hIccc : (ν₁.restrict S₁) (Set.Icc (0 : ℝ) 1 ×ˢ X)ᶜ = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq hν₁.compl_eq_zero)
    exact measure_mono_null hsub (measure_union_null hS₁c hIccc)
  refine isRadonSupported_iff.mpr ⟨inferInstance, ?_⟩
  rw [clockInvRestrict_def]
  exact map_compl_eq_zero_of_leftInv (measurable_clockInvMap α) (measurable_clockMap α)
    (measurableSet_Ici.prod MeasurableSet.univ) hrest_null
    (fun p hp ↦ mapsTo_clockInvMap hα Set.univ ⟨hp.1, trivial⟩)
    (fun p hp ↦ clockMap_clockInvMap hα.ne' hp.1.1)
    (fun q hq hmem ↦ ⟨hq.1, by simpa [clockMap_snd] using hmem.2⟩)

/-- Pushing any solution of the discounted Liouville equation (`0 < α`) forward under `clockMap α`
produces a solution of the discounted clock Liouville equation; no compactness or regularity on
`X`, `X₀`, or `f` is required. -/
theorem IsDiscountedLiouvilleSolution.map_clockMap {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsDiscountedLiouvilleSolution X X₀ f α μ₀ ν νT) (hα : 0 < α) :
    IsClockLiouvilleSolution X X₀ f α
      (μ₀.map (clockMap α)) (ν.map (clockMap α)) (νT.map (clockMap α)) := by
  have := h.isFiniteMeasure_init
  obtain ⟨_, _⟩ := h.isFiniteMeasure hα
  obtain ⟨h₀, hν, hνT, hsol⟩ := isDiscountedLiouvilleSolution_iff.mp h
  have hsupp₀ := isRadonSupported_init_map_clockMap hα.ne' h₀
  have hsupp_ν := isRadonSupported_Icc_map_clockMap hα hν
  have hsupp_νT := isRadonSupported_Icc_map_clockMap hα hνT
  refine isClockLiouvilleSolution_iff.mpr ⟨hsupp₀, hsupp_ν, hsupp_νT, fun φ hφ ↦ ?_⟩
  obtain ⟨hφ1, _, _⟩ := isClockTest_iff.mp hφ
  obtain ⟨hint_dop, hint_0, hint_T, heq_d⟩ := hsol (φ ∘ clockMap α) (hφ.comp_clockMap hα.le)
  have hs_meas : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    (isClosed_Icc.prod isClosed_univ).measurableSet
  have haesm_0 : AEStronglyMeasurable φ (μ₀.map (clockMap α)) :=
    aestronglyMeasurable_of_continuousOn_support hs_meas
      (hsupp₀.mono (Set.prod_mono (Set.singleton_subset_iff.mpr
        (Set.right_mem_Icc.mpr zero_le_one)) (Set.subset_univ _))).compl_eq_zero hφ1.continuousOn
  have haesm_T : AEStronglyMeasurable φ (νT.map (clockMap α)) :=
    aestronglyMeasurable_of_continuousOn_support hs_meas
      (hsupp_νT.mono (Set.prod_mono_right (Set.subset_univ _))).compl_eq_zero hφ1.continuousOn
  have haesm_cop : AEStronglyMeasurable (clockLiouvilleOp f α φ) (ν.map (clockMap α)) :=
    aestronglyMeasurable_map_of_leftInv (measurable_clockMap α) (measurable_clockInvMap α)
      (fun hS hae ↦ map_compl_eq_zero_of_ae (measurable_clockMap α) hS hae)
      (measurableSet_Ioc.prod MeasurableSet.univ)
      (hν.ae_mem.mono fun q hq ↦ mapsTo_clockMap hα.le Set.univ ⟨hq.1, trivial⟩)
      (Filter.Eventually.of_forall (clockInvMap_clockMap hα.ne'))
      hint_dop.aestronglyMeasurable (fun p hp ↦ by
        rw [discountedLiouvilleOp_comp_clockMap f hα.le hφ1
          (mapsTo_clockInvMap hα Set.univ hp).1, clockMap_clockInvMap hα.ne' hp.1.1])
  have hae_op : (fun q ↦ clockLiouvilleOp f α φ (clockMap α q))
      =ᵐ[ν] discountedLiouvilleOp f α (φ ∘ clockMap α) :=
    hν.ae_mem.mono fun q hq ↦ (discountedLiouvilleOp_comp_clockMap f hα.le hφ1 hq.1).symm
  refine ⟨(integrable_map_measure haesm_cop (measurable_clockMap α).aemeasurable).mpr
      (hint_dop.congr hae_op.symm),
    (integrable_map_measure haesm_0 (measurable_clockMap α).aemeasurable).mpr hint_0,
    (integrable_map_measure haesm_T (measurable_clockMap α).aemeasurable).mpr hint_T, ?_⟩
  rw [integral_map (measurable_clockMap α).aemeasurable haesm_cop, integral_congr_ae hae_op,
    integral_map (measurable_clockMap α).aemeasurable haesm_0,
    integral_map (measurable_clockMap α).aemeasurable haesm_T]
  exact heq_d

/-! ### Part 2: Vanishing Mass on the `s = 0` Slice -/

/-- Exponential clock test function `φ_m(s, x) = e^{-m s}` concentrating on `s = 0` as `m → ∞`. -/
private noncomputable def clockZeroTest {n : ℕ} (m : ℕ) (p : TimeState n) : ℝ :=
  Real.exp (-(m : ℝ) * p.1)

private theorem contDiff_clockZeroTest {n : ℕ} (m : ℕ) {k : ℕ∞} :
    ContDiff ℝ k (clockZeroTest (n := n) m) := (contDiff_const.mul contDiff_fst).exp

private theorem clockLiouvilleOp_clockZeroTest {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ) (m : ℕ)
    {p : TimeState n} (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :
    clockLiouvilleOp f α (clockZeroTest m) p =
      α * ((m : ℝ) * p.1 - 1) * Real.exp (-(m : ℝ) * p.1) := by
  have hd := ((((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt
    (x := p)).const_smul (-(m : ℝ))).exp).hasFDerivWithinAt (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)
  have hfderiv : fderivWithin ℝ (clockZeroTest (n := n) m) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) p = _ :=
    hd.fderivWithin (uniqueDiffOn_Icc_prod_univ n p hp)
  rw [clockLiouvilleOp_def, hfderiv]
  simp only [clockZeroTest, smul_apply, Pi.smul_apply, ContinuousLinearMap.coe_fst',
    smul_eq_mul, neg_mul]
  ring

private theorem abs_sub_one_mul_exp_neg_le_one {u : ℝ} (hu : 0 ≤ u) :
    |(u - 1) * Real.exp (-u)| ≤ 1 := by
  rw [abs_mul, abs_of_pos (Real.exp_pos (-u))]
  rcases le_or_gt u 1 with hu1 | hu1
  · exact (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
      (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos (-u)).le zero_le_one).trans_eq
      (one_mul 1)
  · rw [abs_of_nonneg (by linarith)]
    calc
      (u - 1) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u]) (Real.exp_pos (-u)).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private theorem isClockTest_clockZeroTest {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ) (m : ℕ) :
    IsClockTest X f α (clockZeroTest m) := by
  refine isClockTest_iff.mpr ⟨(contDiff_clockZeroTest m).contDiffOn,
    ⟨1, fun p hp ↦ ?_⟩, ⟨|α|, fun p hp ↦ ?_⟩⟩
  · rw [clockZeroTest, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) hp.1.1
  · rw [clockLiouvilleOp_clockZeroTest f α m ⟨hp.1, trivial⟩, mul_assoc, abs_mul, neg_mul]
    have hb := abs_sub_one_mul_exp_neg_le_one (mul_nonneg (Nat.cast_nonneg m) hp.1.1)
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg α)).trans_eq (mul_one |α|)

private theorem tendsto_mul_sub_one_mul_exp_neg_of_pos {s : ℝ} (hs : 0 < s) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) * s - 1) * Real.exp (-(m : ℝ) * s)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hs)
      (a := (5 : ℝ)))
  filter_upwards [Filter.Ici_mem_atTop 1] with m hm
  have hm1 : 1 ≤ m := hm
  let u : ℝ := (m : ℝ) * s
  have hu_pos : 0 < u := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) hs
  have hhalf : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have hsq : (1 + u / 2) ^ 2 ≤ Real.exp u := by
    calc
      (1 + u / 2) ^ 2 = (1 + u / 2) * (1 + u / 2) := sq _
      _ ≤ Real.exp (u / 2) * Real.exp (u / 2) := mul_self_le_mul_self (by positivity) hhalf
      _ = Real.exp u := by rw [← Real.exp_add]; ring_nf
  have hu_exp : u * Real.exp (-u) ≤ 4 / u := by
    rw [le_div_iff₀ hu_pos]
    have h1 := mul_le_mul_of_nonneg_right (show u ^ 2 / 4 ≤ Real.exp u by nlinarith)
      (Real.exp_pos (-u)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    nlinarith [Real.exp_pos (-u)]
  have hexp_inv : Real.exp (-u) ≤ 1 / u := by
    rw [le_div_iff₀ hu_pos]
    have h1 := mul_le_mul_of_nonneg_right (show u ≤ Real.exp u by linarith [Real.add_one_le_exp u])
      (Real.exp_pos (-u)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    linarith
  rw [Real.norm_eq_abs, neg_mul]
  have htri : |(u - 1) * Real.exp (-u)| ≤ u * Real.exp (-u) + Real.exp (-u) := by
    rw [sub_mul, one_mul]
    exact (abs_sub _ _).trans (by
      rw [abs_of_pos (mul_pos hu_pos (Real.exp_pos (-u))), abs_of_pos (Real.exp_pos (-u))])
  linarith [show 4 / u + 1 / u = 5 / u by ring]

/-- Every solution of the discounted clock Liouville equation with `0 < α` assigns zero mass to
the infinite-time slice `{0} × ℝⁿ`. -/
theorem IsClockLiouvilleSolution.zero_slice_eq_zero {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {μ₁ ν₁ ν₁T : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsClockLiouvilleSolution X X₀ f α μ₁ ν₁ ν₁T) (hα : 0 < α) :
    ν₁ ({(0 : ℝ)} ×ˢ Set.univ) = 0 ∧ ν₁T ({(0 : ℝ)} ×ˢ Set.univ) = 0 := by
  have := h.isFiniteMeasure_init
  obtain ⟨_, _⟩ := h.isFiniteMeasure hα
  obtain ⟨h₀, hν, hνT, hsol⟩ := isClockLiouvilleSolution_iff.mp h
  let Z : Set (TimeState n) := {(0 : ℝ)} ×ˢ Set.univ
  have hZ_meas : MeasurableSet Z := (measurableSet_singleton (0 : ℝ)).prod MeasurableSet.univ
  let gOp : ℕ → TimeState n → ℝ :=
    fun m p ↦ α * ((m : ℝ) * p.1 - 1) * Real.exp (-(m : ℝ) * p.1)
  have heq_m : ∀ m : ℕ, (∫ p, gOp m p ∂ν₁) + (∫ p, clockZeroTest m p ∂μ₁) -
      (∫ p, clockZeroTest m p ∂ν₁T) = 0 := fun m ↦ by
    have hm_sol := (hsol (clockZeroTest m) (isClockTest_clockZeroTest X f α m)).2.2.2
    rwa [integral_congr_ae (hν.ae_mem.mono fun p hp ↦
      clockLiouvilleOp_clockZeroTest f α m ⟨hp.1, trivial⟩)] at hm_sol
  have hlim_0 : Tendsto (fun m : ℕ ↦ ∫ p, clockZeroTest m p ∂μ₁) atTop (𝓝 0) := by
    have hval : ∀ m : ℕ, ∫ p, clockZeroTest m p ∂μ₁ = Real.exp (-(m : ℝ)) * μ₁.real Set.univ := by
      intro m
      have hae : clockZeroTest m =ᵐ[μ₁] fun _ ↦ Real.exp (-(m : ℝ)) := h₀.ae_mem.mono fun p hp ↦ by
        have hp1 : p.1 = 1 := hp.1; simp [clockZeroTest, hp1]
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_comm]
    simp_rw [hval]
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).mul_const (μ₁.real Set.univ)
  have hlim_T : Tendsto (fun m : ℕ ↦ ∫ p, clockZeroTest m p ∂ν₁T) atTop (𝓝 (ν₁T.real Z)) := by
    have hconv := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (F := clockZeroTest) (f := Z.indicator (fun _ ↦ (1 : ℝ))) (μ := ν₁T)
      (fun m ↦ (contDiff_clockZeroTest (k := 1) m).continuous.aestronglyMeasurable)
      (integrable_const 1)
      (fun m ↦ hνT.ae_mem.mono fun p hp ↦ by
        rw [Real.norm_eq_abs, clockZeroTest, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) hp.1.1)
      (hνT.ae_mem.mono fun p hp ↦ by
        by_cases hp0 : p.1 = 0
        · have hpZ : p ∈ Z := ⟨hp0, trivial⟩; simp [Z, hpZ, clockZeroTest, hp0]
        · have hpZ : p ∉ Z := fun hmem ↦ hp0 hmem.1
          have hp_pos : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hp0)
          simp only [hpZ, not_false_eq_true, indicator_of_notMem, clockZeroTest]
          have hbot : Tendsto (fun m : ℕ ↦ -(m : ℝ) * p.1) atTop atBot := by
            have h1 : (fun m : ℕ ↦ -(m : ℝ) * p.1) = fun m : ℕ ↦ (-p.1) * (m : ℝ) := by ext; ring
            rw [h1]
            exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hp_pos)
          exact Real.tendsto_exp_atBot.comp hbot)
    simpa [integral_indicator_const _ hZ_meas] using hconv
  have hlim_op : Tendsto (fun m : ℕ ↦ ∫ p, gOp m p ∂ν₁) atTop (𝓝 (-α * ν₁.real Z)) := by
    have hconv := tendsto_integral_of_dominated_convergence (fun _ ↦ |α|)
      (F := gOp) (f := Z.indicator (fun _ ↦ -α)) (μ := ν₁)
      (fun m ↦ (((continuous_const.mul ((continuous_const.mul continuous_fst).sub
        continuous_const)).mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_fst)))).aestronglyMeasurable)
      (integrable_const |α|)
      (fun m ↦ hν.ae_mem.mono fun p hp ↦ by
        rw [Real.norm_eq_abs]; dsimp [gOp]; rw [mul_assoc, abs_mul, neg_mul]
        exact (mul_le_mul_of_nonneg_left
          (abs_sub_one_mul_exp_neg_le_one (mul_nonneg (Nat.cast_nonneg m) hp.1.1))
          (abs_nonneg α)).trans_eq (mul_one |α|))
      (hν.ae_mem.mono fun p hp ↦ by
        by_cases hp0 : p.1 = 0
        · have hpZ : p ∈ Z := ⟨hp0, trivial⟩; simp [Z, hpZ, gOp, hp0]
        · have hpZ : p ∉ Z := fun hmem ↦ hp0 hmem.1
          have hp_pos : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hp0)
          simp only [hpZ, not_false_eq_true, indicator_of_notMem]
          simpa [gOp, mul_assoc] using
            (tendsto_mul_sub_one_mul_exp_neg_of_pos hp_pos).const_mul α)
    simpa [integral_indicator_const _ hZ_meas, smul_eq_mul, mul_comm] using hconv
  have hzero_lim : (-α * ν₁.real Z) + 0 - ν₁T.real Z = 0 :=
    tendsto_nhds_unique ((hlim_op.add hlim_0).sub hlim_T)
      (tendsto_const_nhds.congr fun m ↦ (heq_m m).symm)
  have hν_nonneg : 0 ≤ ν₁.real Z := measureReal_nonneg
  have hνT_nonneg : 0 ≤ ν₁T.real Z := measureReal_nonneg
  exact ⟨(measureReal_eq_zero_iff (μ := ν₁)).mp (by nlinarith),
    (measureReal_eq_zero_iff (μ := ν₁T)).mp (by nlinarith)⟩

/-- Every solution of the discounted clock Liouville equation with `0 < α` assigns zero outer mass
to `{0} × X`. -/
theorem IsClockLiouvilleSolution.zero_slice_state_eq_zero {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {μ₁ ν₁ ν₁T : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsClockLiouvilleSolution X X₀ f α μ₁ ν₁ ν₁T) (hα : 0 < α) :
    ν₁ ({(0 : ℝ)} ×ˢ X) = 0 ∧ ν₁T ({(0 : ℝ)} ×ˢ X) = 0 := by
  obtain ⟨hν, hνT⟩ := h.zero_slice_eq_zero hα
  have hsub : ({(0 : ℝ)} ×ˢ X) ⊆ ({(0 : ℝ)} ×ˢ Set.univ) := Set.prod_mono_right (Set.subset_univ X)
  exact ⟨measure_mono_null hsub hν, measure_mono_null hsub hνT⟩

/-- Every solution of the discounted clock Liouville equation with `0 < α` concentrates both `ν₁`
and `ν₁T` on `(0, 1] × ℝⁿ`, so restricting to `(0, 1] × ℝⁿ` leaves both measures unchanged. -/
theorem IsClockLiouvilleSolution.restrict_Ioc_eq_self {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {μ₁ ν₁ ν₁T : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsClockLiouvilleSolution X X₀ f α μ₁ ν₁ ν₁T) (hα : 0 < α) :
    ν₁.restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) = ν₁ ∧
      ν₁T.restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) = ν₁T := by
  obtain ⟨hν0, hνT0⟩ := h.zero_slice_eq_zero hα
  obtain ⟨_, hν, hνT, _⟩ := isClockLiouvilleSolution_iff.mp h
  have hsub : (Set.Ioc (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))))ᶜ ⊆
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)ᶜ ∪ ({(0 : ℝ)} ×ˢ Set.univ) := fun p hp ↦ by
    by_cases hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ
    · exact Or.inr ⟨le_antisymm (not_lt.mp fun hpos ↦ hp ⟨⟨hpos, hp_Icc.1.2⟩, trivial⟩)
        hp_Icc.1.1, trivial⟩
    · exact Or.inl hp_Icc
  have hν_compl : ν₁ (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ)ᶜ = 0 :=
    measure_mono_null hsub
      (measure_union_null (hν.mono (Set.prod_mono_right (Set.subset_univ X))).compl_eq_zero hν0)
  have hνT_compl : ν₁T (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ)ᶜ = 0 :=
    measure_mono_null hsub
      (measure_union_null (hνT.mono (Set.prod_mono_right (Set.subset_univ X))).compl_eq_zero hνT0)
  exact ⟨Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν_compl),
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hνT_compl)⟩

/-! ### Part 3: Smooth Time Cutoff and Inverse Pushforward -/

/-- Smooth cutoff `ρ(t) = smoothTransition (2 - t)` equal to `1` on `(-∞, 1]` and `0` on
`[2, ∞)` with values in `[0, 1]`. -/
private noncomputable def timeCutoff (t : ℝ) : ℝ := Real.smoothTransition (2 - t)

private theorem contDiff_timeCutoff {k : ℕ∞} : ContDiff ℝ k timeCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private theorem timeCutoff_nonneg (t : ℝ) : 0 ≤ timeCutoff t :=
  Real.smoothTransition.nonneg (2 - t)

private theorem timeCutoff_le_one (t : ℝ) : timeCutoff t ≤ 1 :=
  Real.smoothTransition.le_one (2 - t)

private theorem timeCutoff_eq_one_of_le {t : ℝ} (ht : t ≤ 1) : timeCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem timeCutoff_eq_zero_of_le {t : ℝ} (ht : 2 ≤ t) : timeCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem deriv_timeCutoff_eq_zero_of_lt_one {t : ℝ} (ht : t < 1) :
    deriv timeCutoff t = 0 := by
  have hev : timeCutoff =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with _ hs using timeCutoff_eq_one_of_le hs.out.le
  exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev).deriv

private theorem deriv_timeCutoff_eq_zero_of_two_lt {t : ℝ} (ht : 2 < t) :
    deriv timeCutoff t = 0 := by
  have hev : timeCutoff =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with _ hs using timeCutoff_eq_zero_of_le hs.out.le
  exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).deriv

private theorem exists_abs_deriv_timeCutoff_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |deriv timeCutoff t| ≤ C := by
  have hcont : Continuous (deriv timeCutoff) :=
    (contDiff_timeCutoff (k := 1)).continuous_deriv le_rfl
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Set.Icc (1 : ℝ) 2))
  refine ⟨max C₀ 0, le_max_right C₀ 0, fun t ↦ ?_⟩
  rcases lt_or_ge t 1 with ht1 | ht1
  · rw [deriv_timeCutoff_eq_zero_of_lt_one ht1, abs_zero]; exact le_max_right C₀ 0
  · rcases le_or_gt t 2 with ht2 | ht2
    · have ht_le : |deriv timeCutoff t| ≤ C₀ := by
        simpa [Real.norm_eq_abs] using hC₀ t ⟨ht1, ht2⟩
      exact ht_le.trans (le_max_left C₀ 0)
    · rw [deriv_timeCutoff_eq_zero_of_two_lt ht2, abs_zero]; exact le_max_right C₀ 0

/-- Scaled smooth time cutoff `ρ_R(t) = ρ(t / R)`. -/
private noncomputable def scaledTimeCutoff (R t : ℝ) : ℝ := timeCutoff (t / R)

private theorem contDiff_scaledTimeCutoff (R : ℝ) {k : ℕ∞} :
    ContDiff ℝ k (scaledTimeCutoff R) := contDiff_timeCutoff.comp (contDiff_id.div_const R)

private theorem scaledTimeCutoff_nonneg (R t : ℝ) : 0 ≤ scaledTimeCutoff R t :=
  timeCutoff_nonneg (t / R)

private theorem scaledTimeCutoff_le_one (R t : ℝ) : scaledTimeCutoff R t ≤ 1 :=
  timeCutoff_le_one (t / R)

private theorem scaledTimeCutoff_eq_one_of_le {R t : ℝ} (hR : 0 < R) (ht : t ≤ R) :
    scaledTimeCutoff R t = 1 := timeCutoff_eq_one_of_le ((div_le_one hR).mpr ht)

private theorem scaledTimeCutoff_eq_zero_of_le {R t : ℝ} (hR : 0 < R) (ht : 2 * R ≤ t) :
    scaledTimeCutoff R t = 0 := timeCutoff_eq_zero_of_le ((le_div_iff₀ hR).mpr (by linarith))

private theorem hasDerivAt_scaledTimeCutoff (R t : ℝ) :
    HasDerivAt (scaledTimeCutoff R) (deriv timeCutoff (t / R) / R) t :=
  ((((contDiff_timeCutoff (k := 1)).differentiable one_ne_zero (t / R)).hasDerivAt).comp t
    ((hasDerivAt_id t).div_const R)).congr_deriv (by ring)

private theorem deriv_scaledTimeCutoff (R t : ℝ) :
    deriv (scaledTimeCutoff R) t = deriv timeCutoff (t / R) / R :=
  (hasDerivAt_scaledTimeCutoff R t).deriv

private theorem deriv_scaledTimeCutoff_eq_zero_of_lt {R t : ℝ} (hR : 0 < R) (ht : t < R) :
    deriv (scaledTimeCutoff R) t = 0 := by
  rw [deriv_scaledTimeCutoff R t, deriv_timeCutoff_eq_zero_of_lt_one ((div_lt_one hR).mpr ht),
    zero_div]

/-- Truncated time-space test function `ψ_R(t, x) = ρ(t / R) ψ(t, x)`. -/
private noncomputable def truncDiscountedTest {n : ℕ} (R : ℝ)
    (ψ : TimeState n → ℝ) (p : TimeState n) : ℝ := scaledTimeCutoff R p.1 * ψ p

/-- Product-rule expansion `𝓛_α^t ψ_R(t, x) = ρ_R(t) 𝓛_α^t ψ(t, x) + ρ_R'(t) ψ(t, x)` for
`t ≥ 0`. -/
private theorem discountedLiouvilleOp_truncDiscountedTest {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α R : ℝ)
    {ψ : TimeState n → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    {p : TimeState n} (hp : 0 ≤ p.1) :
    discountedLiouvilleOp f α (truncDiscountedTest R ψ) p =
      scaledTimeCutoff R p.1 * discountedLiouvilleOp f α ψ p +
        deriv (scaledTimeCutoff R) p.1 * ψ p := by
  have hpS : p ∈ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := ⟨hp, trivial⟩
  have hd_ρ := ((hasDerivAt_scaledTimeCutoff R p.1).comp_hasFDerivAt p
    ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt
      (x := p))).hasFDerivWithinAt (s := Set.Ici (0 : ℝ) ×ˢ Set.univ)
  have hd_ψ := (hψ.differentiableOn one_ne_zero p hpS).hasFDerivWithinAt
  have hfderiv : fderivWithin ℝ (truncDiscountedTest R ψ) (Set.Ici (0 : ℝ) ×ˢ Set.univ) p = _ :=
    (hd_ρ.mul hd_ψ).fderivWithin (uniqueDiffOn_Ici_prod_univ n p hpS)
  simp only [discountedLiouvilleOp_def, liouvilleOp_def, hfderiv, truncDiscountedTest,
    Function.comp_apply, deriv_scaledTimeCutoff R p.1, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', smul_eq_mul]
  ring

private theorem abs_discountedLiouvilleOp_truncDiscountedTest_le {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α R M M' C_ρ : ℝ}
    (hR : 1 ≤ R) (hC_ρ0 : 0 ≤ C_ρ) (hC_ρ : ∀ t : ℝ, |deriv timeCutoff t| ≤ C_ρ)
    {ψ : TimeState n → ℝ} (hψ1 : ContDiffOn ℝ 1 ψ (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hM : ∀ q ∈ Set.Ici (0 : ℝ) ×ˢ X, |ψ q| ≤ M)
    (hM' : ∀ q ∈ Set.Ici (0 : ℝ) ×ˢ X, |discountedLiouvilleOp f α ψ q| ≤ M')
    {q : TimeState n} (hq : q ∈ Set.Ici (0 : ℝ) ×ˢ X) :
    |discountedLiouvilleOp f α (truncDiscountedTest R ψ) q| ≤ max M' 0 + C_ρ * max M 0 := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  rw [discountedLiouvilleOp_truncDiscountedTest f α R hψ1 hq.1]
  have h1 : |scaledTimeCutoff R q.1 * discountedLiouvilleOp f α ψ q| ≤ max M' 0 := by
    rw [abs_mul, abs_of_nonneg (scaledTimeCutoff_nonneg R _)]
    exact (mul_le_mul (scaledTimeCutoff_le_one R _) ((hM' q hq).trans (le_max_left M' 0))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hderiv_le : |deriv (scaledTimeCutoff R) q.1| ≤ C_ρ := by
    rw [deriv_scaledTimeCutoff R, abs_div, abs_of_pos hR_pos]
    exact (div_le_self (abs_nonneg _) hR).trans (hC_ρ _)
  have h2 : |deriv (scaledTimeCutoff R) q.1 * ψ q| ≤ C_ρ * max M 0 := by
    rw [abs_mul]
    exact mul_le_mul hderiv_le ((hM q hq).trans (le_max_left M 0)) (abs_nonneg _) hC_ρ0
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Clock-space pullback `φ_R(s, x) = ψ_R(-α⁻¹ log s, x)` for `s > 0` and `0` for `s ≤ 0`. -/
private noncomputable def pulledClockTest {n : ℕ} (α R : ℝ)
    (ψ : TimeState n → ℝ) (p : TimeState n) : ℝ :=
  if 0 < p.1 then truncDiscountedTest R ψ (clockInvMap α p) else 0

private theorem pulledClockTest_eq_zero_of_le_exp {n : ℕ}
    {α R : ℝ} (hα : 0 < α) (hR : 0 < R) (ψ : TimeState n → ℝ)
    {p : TimeState n} (hp : p.1 ≤ Real.exp (-2 * α * R)) :
    pulledClockTest α R ψ p = 0 := by
  dsimp [pulledClockTest]
  split_ifs with hp_pos
  · have hlog : Real.log p.1 ≤ -2 * α * R := by
      simpa [Real.log_exp] using Real.log_le_log hp_pos hp
    have ht_ge : 2 * R ≤ (clockInvMap α p).1 := by
      rw [clockInvMap_fst]
      have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (inv_pos.mpr hα).le)
      have hsimp : -α⁻¹ * (-2 * α * R) = 2 * R := by field_simp [hα.ne']
      linarith
    rw [truncDiscountedTest, scaledTimeCutoff_eq_zero_of_le hR ht_ge, zero_mul]
  · rfl

private theorem pulledClockTest_comp_clockMap {n : ℕ}
    {α : ℝ} (hα : α ≠ 0) (R : ℝ) (ψ : TimeState n → ℝ) :
    pulledClockTest α R ψ ∘ clockMap α = truncDiscountedTest R ψ := by
  ext q; simp [pulledClockTest, clockMap_fst, Real.exp_pos, clockInvMap_clockMap hα]

private theorem contDiffOn_pulledClockTest {n : ℕ}
    {α R : ℝ} (hα : 0 < α) (hR : 0 < R) {ψ : TimeState n → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici (0 : ℝ) ×ˢ Set.univ)) :
    ContDiffOn ℝ 1 (pulledClockTest α R ψ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  have hψR_c1 : ContDiffOn ℝ 1 (truncDiscountedTest R ψ) (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
    (((contDiff_scaledTimeCutoff (k := 1) R).comp contDiff_fst).contDiffOn).mul hψ
  have hinv_c1 : ContDiffOn ℝ 1 (clockInvMap (n := n) α) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) := by
    rw [show clockInvMap (n := n) α = fun q ↦ (-α⁻¹ * Real.log q.1, q.2) from
      funext (clockInvMap_def α)]
    intro p hp
    exact ((contDiffAt_const.mul ((Real.contDiffAt_log.mpr hp.1.1.ne').comp p
      contDiffAt_fst)).prodMk contDiffAt_snd).contDiffWithinAt
  have hφ_Ioc : ContDiffOn ℝ 1 (pulledClockTest α R ψ) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) :=
    (hψR_c1.comp hinv_c1 (mapsTo_clockInvMap hα Set.univ)).congr
      fun p hp ↦ by simp [pulledClockTest, hp.1.1]
  intro p hp
  rcases eq_or_lt_of_le hp.1.1 with hp0 | hp_pos
  · have hpU : p ∈ {q : TimeState n | q.1 < Real.exp (-2 * α * R)} := by
      change p.1 < Real.exp (-2 * α * R); rw [← hp0]; exact Real.exp_pos _
    have hev : pulledClockTest α R ψ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hpU] with q hq
      have hq_lt : q.1 < Real.exp (-2 * α * R) := hq
      exact pulledClockTest_eq_zero_of_le_exp hα hR ψ hq_lt.le
    exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev).contDiffWithinAt
  · have hmem : Set.Ioc (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ∈
        𝓝[Set.Icc (0 : ℝ) 1 ×ˢ Set.univ] p := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds hp_pos)]
        with q hq_Icc hq_pos using ⟨⟨hq_pos, hq_Icc.1.2⟩, trivial⟩
    exact (hφ_Ioc p ⟨⟨hp_pos, hp.1.2⟩, trivial⟩).mono_of_mem_nhdsWithin hmem

private theorem clockLiouvilleOp_pulledClockTest_of_pos {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {α R : ℝ} (hα : 0 < α) (hR : 0 < R) {ψ : TimeState n → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    {p : TimeState n} (hp : p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) :
    clockLiouvilleOp f α (pulledClockTest α R ψ) p =
      discountedLiouvilleOp f α (truncDiscountedTest R ψ) (clockInvMap α p) := by
  have hchain := discountedLiouvilleOp_comp_clockMap f hα.le
    (contDiffOn_pulledClockTest hα hR hψ) (mapsTo_clockInvMap hα Set.univ hp).1
  rwa [pulledClockTest_comp_clockMap hα.ne' R ψ, clockMap_clockInvMap hα.ne' hp.1.1, eq_comm]
    at hchain

private theorem clockLiouvilleOp_pulledClockTest_of_zero {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {α R : ℝ} (hα : 0 < α) (hR : 0 < R) (ψ : TimeState n → ℝ)
    {p : TimeState n} (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (hp0 : p.1 = 0) :
    clockLiouvilleOp f α (pulledClockTest α R ψ) p = 0 := by
  have hpU : p ∈ {q : TimeState n | q.1 < Real.exp (-2 * α * R)} := by
    change p.1 < Real.exp (-2 * α * R); rw [hp0]; exact Real.exp_pos _
  have hev : pulledClockTest α R ψ =ᶠ[𝓝[Set.Icc (0 : ℝ) 1 ×ˢ Set.univ] p] fun _ ↦ (0 : ℝ) := by
    filter_upwards [nhdsWithin_le_nhds
      ((isOpen_lt continuous_fst continuous_const).mem_nhds hpU)] with q hq
    have hq_lt : q.1 < Real.exp (-2 * α * R) := hq
    exact pulledClockTest_eq_zero_of_le_exp hα hR ψ hq_lt.le
  have hval0 := pulledClockTest_eq_zero_of_le_exp hα hR ψ (by rw [hp0]; exact (Real.exp_pos _).le)
  have hf0 := ((hasFDerivWithinAt_const (0 : ℝ) p _).congr_of_eventuallyEq hev hval0).fderivWithin
    (uniqueDiffOn_Icc_prod_univ n p hp)
  simp [clockLiouvilleOp_def, hf0, hval0]

private theorem isClockTest_pulledClockTest {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α R : ℝ} (hα : 0 < α) (hR : 1 ≤ R)
    {ψ : TimeState n → ℝ} (hψ : IsDiscountedTest X f α ψ) :
    IsClockTest X f α (pulledClockTest α R ψ) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  obtain ⟨hψ1, ⟨M, hM⟩, ⟨M', hM'⟩⟩ := isDiscountedTest_iff.mp hψ
  obtain ⟨C_ρ, hC_ρ0, hC_ρ⟩ := exists_abs_deriv_timeCutoff_le
  let B₀ : ℝ := max M 0
  let B₁ : ℝ := max M' 0 + C_ρ * B₀
  refine isClockTest_iff.mpr ⟨contDiffOn_pulledClockTest hα hR_pos hψ1,
    ⟨B₀, fun p hp ↦ ?_⟩, ⟨B₁, fun p hp ↦ ?_⟩⟩
  · rcases eq_or_lt_of_le hp.1.1 with hp0 | hp_pos
    · rw [pulledClockTest_eq_zero_of_le_exp hα hR_pos ψ
        (by rw [← hp0]; exact (Real.exp_pos _).le), abs_zero]
      exact le_max_right M 0
    · have hqX := mapsTo_clockInvMap hα X ⟨⟨hp_pos, hp.1.2⟩, hp.2⟩
      simp only [pulledClockTest, hp_pos, ↓reduceIte, truncDiscountedTest, abs_mul,
        abs_of_nonneg (scaledTimeCutoff_nonneg R _)]
      exact (mul_le_mul (scaledTimeCutoff_le_one R _)
        ((hM _ hqX).trans (le_max_left M 0)) (abs_nonneg _) zero_le_one).trans_eq (one_mul B₀)
  · rcases eq_or_lt_of_le hp.1.1 with hp0 | hp_pos
    · rw [clockLiouvilleOp_pulledClockTest_of_zero f hα hR_pos ψ ⟨hp.1, trivial⟩ hp0.symm,
        abs_zero]
      positivity
    · rw [clockLiouvilleOp_pulledClockTest_of_pos f hα hR_pos hψ1 ⟨⟨hp_pos, hp.1.2⟩, trivial⟩]
      exact abs_discountedLiouvilleOp_truncDiscountedTest_le hR hC_ρ0 hC_ρ hψ1 hM hM'
        (mapsTo_clockInvMap hα X ⟨⟨hp_pos, hp.1.2⟩, hp.2⟩)

/-- Pulling back any solution of the discounted clock Liouville equation (`0 < α`) via
`clockInvMap α` and `clockInvRestrict α` produces a solution of the discounted Liouville equation;
no compactness or regularity on `X`, `X₀`, or `f` is required. -/
theorem IsClockLiouvilleSolution.map_clockInvRestrict {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {μ₁ ν₁ ν₁T : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsClockLiouvilleSolution X X₀ f α μ₁ ν₁ ν₁T) (hα : 0 < α) :
    IsDiscountedLiouvilleSolution X X₀ f α
      (μ₁.map (clockInvMap α)) (clockInvRestrict α ν₁) (clockInvRestrict α ν₁T) := by
  have := h.isFiniteMeasure_init
  obtain ⟨_, _⟩ := h.isFiniteMeasure hα
  obtain ⟨h₀, hν, hνT, hsol⟩ := isClockLiouvilleSolution_iff.mp h
  let μ₀ := μ₁.map (clockInvMap α)
  let ν := clockInvRestrict α ν₁
  let νT := clockInvRestrict α ν₁T
  have hsupp₀ := isRadonSupported_init_map_clockInvMap α h₀
  have hsupp_ν := isRadonSupported_clockInvRestrict hα hν
  have hsupp_νT := isRadonSupported_clockInvRestrict hα hνT
  obtain ⟨hν_rest, hνT_rest⟩ := h.restrict_Ioc_eq_self hα
  refine isDiscountedLiouvilleSolution_iff.mpr ⟨hsupp₀, hsupp_ν, hsupp_νT, fun ψ hψ ↦ ?_⟩
  obtain ⟨hψ1, ⟨M, hM⟩, ⟨M', hM'⟩⟩ := isDiscountedTest_iff.mp hψ
  let S_t : Set (TimeState n) := Set.Ici (0 : ℝ) ×ˢ Set.univ
  have hSt_meas : MeasurableSet S_t := measurableSet_Ici.prod MeasurableSet.univ
  let S₁ : Set (TimeState n) := Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ
  have hS₁_meas : MeasurableSet S₁ := measurableSet_Ioc.prod MeasurableSet.univ
  have htrunc_eq : ∀ {R : ℝ}, 1 ≤ R →
      Integrable (discountedLiouvilleOp f α (truncDiscountedTest R ψ)) ν ∧
      (∫ q, discountedLiouvilleOp f α (truncDiscountedTest R ψ) q ∂ν) +
        (∫ q, ψ q ∂μ₀) - (∫ q, truncDiscountedTest R ψ q ∂νT) = 0 := fun {R} hR ↦ by
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
    obtain ⟨hint_cop, _, _, heq_R⟩ :=
      hsol (pulledClockTest α R ψ) (isClockTest_pulledClockTest hα hR hψ)
    have hψR_cont : ContinuousOn (truncDiscountedTest R ψ) S_t :=
      (((contDiff_scaledTimeCutoff R (k := 1)).continuous.comp continuous_fst).continuousOn.mul
        hψ1.continuousOn)
    have haesm_0 := aestronglyMeasurable_of_continuousOn_support hSt_meas
      (hsupp₀.mono (Set.prod_mono (Set.singleton_subset_iff.mpr le_rfl)
        (Set.subset_univ _))).compl_eq_zero hψR_cont
    have haesm_T := aestronglyMeasurable_of_continuousOn_support hSt_meas
      (hsupp_νT.mono (Set.prod_mono_right (Set.subset_univ _))).compl_eq_zero hψR_cont
    have haesm_dop :
        AEStronglyMeasurable (discountedLiouvilleOp f α (truncDiscountedTest R ψ)) ν :=
      aestronglyMeasurable_map_of_leftInv (measurable_clockInvMap α) (measurable_clockMap α)
        (fun hS hae ↦ map_compl_eq_zero_of_ae (measurable_clockInvMap α) hS hae) hSt_meas
        ((ae_restrict_mem hS₁_meas).mono fun p hp ↦ mapsTo_clockInvMap hα Set.univ hp)
        ((ae_restrict_mem hS₁_meas).mono fun p hp ↦ clockMap_clockInvMap hα.ne' hp.1.1)
        hint_cop.restrict.aestronglyMeasurable (fun q hq ↦ by
          rw [clockLiouvilleOp_pulledClockTest_of_pos f hα hR_pos hψ1
            (mapsTo_clockMap hα.le Set.univ hq), clockInvMap_clockMap hα.ne'])
    have hae_op : (fun p ↦ discountedLiouvilleOp f α (truncDiscountedTest R ψ) (clockInvMap α p))
        =ᵐ[ν₁.restrict S₁] clockLiouvilleOp f α (pulledClockTest α R ψ) :=
      (ae_restrict_mem hS₁_meas).mono fun p hp ↦
        (clockLiouvilleOp_pulledClockTest_of_pos f hα hR_pos hψ1 hp).symm
    have hint_dop : Integrable (discountedLiouvilleOp f α (truncDiscountedTest R ψ)) ν :=
      (integrable_map_measure haesm_dop (measurable_clockInvMap α).aemeasurable).mpr
        (hint_cop.restrict.congr hae_op.symm)
    have hi_op : ∫ q, discountedLiouvilleOp f α (truncDiscountedTest R ψ) q ∂ν =
        ∫ p, clockLiouvilleOp f α (pulledClockTest α R ψ) p ∂ν₁ := by
      dsimp only [ν]
      rw [clockInvRestrict_def, integral_map (measurable_clockInvMap α).aemeasurable haesm_dop,
        integral_congr_ae hae_op, hν_rest]
    have hi_0 : ∫ q, ψ q ∂μ₀ = ∫ p, pulledClockTest α R ψ p ∂μ₁ := by
      have hae_0_eq : truncDiscountedTest R ψ =ᵐ[μ₀] ψ := hsupp₀.ae_mem.mono fun q hq ↦ by
        have hq0 : q.1 = 0 := hq.1
        rw [truncDiscountedTest,
          scaledTimeCutoff_eq_one_of_le hR_pos (by rw [hq0]; exact hR_pos.le), one_mul]
      rw [← integral_congr_ae hae_0_eq,
        integral_map (measurable_clockInvMap α).aemeasurable haesm_0]
      exact integral_congr_ae (h₀.ae_mem.mono fun p hp ↦ by
        have hp1 : p.1 = 1 := hp.1
        have hp_pos : 0 < p.1 := by rw [hp1]; exact zero_lt_one
        simp [pulledClockTest, hp_pos])
    have hi_T : ∫ q, truncDiscountedTest R ψ q ∂νT = ∫ p, pulledClockTest α R ψ p ∂ν₁T := by
      dsimp only [νT]
      rw [clockInvRestrict_def, integral_map (measurable_clockInvMap α).aemeasurable haesm_T]
      have hae_T : (fun p ↦ truncDiscountedTest R ψ (clockInvMap α p))
          =ᵐ[ν₁T.restrict S₁] pulledClockTest α R ψ := by
        filter_upwards [ae_restrict_mem hS₁_meas] with p hp
        simp [pulledClockTest, hp.1.1]
      rw [integral_congr_ae hae_T, hνT_rest]
    refine ⟨hint_dop, ?_⟩
    rw [hi_op, hi_0, hi_T]; exact heq_R
  obtain ⟨C_ρ, hC_ρ0, hC_ρ⟩ := exists_abs_deriv_timeCutoff_le
  let B₀ : ℝ := max M 0
  let B₁ : ℝ := max M' 0 + C_ρ * B₀
  have haesm_ψ_0 := aestronglyMeasurable_of_continuousOn_support hSt_meas
    (hsupp₀.mono (Set.prod_mono (Set.singleton_subset_iff.mpr le_rfl)
      (Set.subset_univ _))).compl_eq_zero hψ1.continuousOn
  have haesm_ψ_T := aestronglyMeasurable_of_continuousOn_support hSt_meas
    (hsupp_νT.mono (Set.prod_mono_right (Set.subset_univ _))).compl_eq_zero hψ1.continuousOn
  have hint_0 : Integrable ψ μ₀ := by
    have hψ1_int := (hsol (pulledClockTest α 1 ψ) (isClockTest_pulledClockTest hα le_rfl hψ)).2.1
    have haesm_1 : AEStronglyMeasurable (truncDiscountedTest 1 ψ) μ₀ :=
      (((contDiff_scaledTimeCutoff 1 (k := 1)).continuous.comp
        continuous_fst).aestronglyMeasurable).mul haesm_ψ_0
    have hint_1 : Integrable (truncDiscountedTest 1 ψ) μ₀ :=
      (integrable_map_measure haesm_1 (measurable_clockInvMap α).aemeasurable).mpr
        (hψ1_int.congr (h₀.ae_mem.mono fun p hp ↦ by
          have hp1 : p.1 = 1 := hp.1
          have hp_pos : 0 < p.1 := by rw [hp1]; exact zero_lt_one
          simp [pulledClockTest, hp_pos]))
    exact hint_1.congr (hsupp₀.ae_mem.mono fun q hq ↦ by
      have hq0 : q.1 = 0 := hq.1
      rw [truncDiscountedTest, scaledTimeCutoff_eq_one_of_le zero_lt_one (by rw [hq0]; norm_num),
        one_mul])
  have hint_T : Integrable ψ νT := Integrable.of_bound haesm_ψ_T B₀ (hsupp_νT.ae_mem.mono
    fun q hq ↦ by rw [Real.norm_eq_abs]; exact (hM q hq).trans (le_max_left M 0))
  let Rseq : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hRseq_ge : ∀ k : ℕ, 1 ≤ Rseq k :=
    fun k ↦ by dsimp [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hRseq_pos : ∀ k : ℕ, 0 < Rseq k := fun k ↦ lt_of_lt_of_le zero_lt_one (hRseq_ge k)
  have haesm_G : ∀ k : ℕ,
      AEStronglyMeasurable (discountedLiouvilleOp f α (truncDiscountedTest (Rseq k) ψ)) ν :=
    fun k ↦ (htrunc_eq (hRseq_ge k)).1.aestronglyMeasurable
  have hev_dop : ∀ q, 0 ≤ q.1 → ∀ᶠ k : ℕ in atTop,
      discountedLiouvilleOp f α (truncDiscountedTest (Rseq k) ψ) q =
        discountedLiouvilleOp f α ψ q := fun q hq0 ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt q.1
    filter_upwards [Filter.Ici_mem_atTop N] with k hk
    have hlt : q.1 < Rseq k := by
      dsimp [Rseq]; linarith [show (N : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk]
    rw [discountedLiouvilleOp_truncDiscountedTest f α (Rseq k) hψ1 hq0,
      scaledTimeCutoff_eq_one_of_le (hRseq_pos k) hlt.le,
      deriv_scaledTimeCutoff_eq_zero_of_lt (hRseq_pos k) hlt]
    ring
  have haesm_dop : AEStronglyMeasurable (discountedLiouvilleOp f α ψ) ν :=
    aestronglyMeasurable_of_tendsto_ae atTop haesm_G (hsupp_ν.ae_mem.mono fun q hq ↦
      tendsto_const_nhds.congr' ((hev_dop q hq.1).mono fun _ hk ↦ hk.symm))
  have hint_dop : Integrable (discountedLiouvilleOp f α ψ) ν :=
    Integrable.of_bound haesm_dop (max M' 0) (hsupp_ν.ae_mem.mono fun q hq ↦ by
      rw [Real.norm_eq_abs]; exact (hM' q hq).trans (le_max_left M' 0))
  refine ⟨hint_dop, hint_0, hint_T, ?_⟩
  have hlim_dop : Tendsto
      (fun k : ℕ ↦ ∫ q, discountedLiouvilleOp f α (truncDiscountedTest (Rseq k) ψ) q ∂ν)
      atTop (𝓝 (∫ q, discountedLiouvilleOp f α ψ q ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B₁) haesm_G (integrable_const B₁)
      (fun k ↦ hsupp_ν.ae_mem.mono fun q hq ↦ by
        rw [Real.norm_eq_abs]
        exact abs_discountedLiouvilleOp_truncDiscountedTest_le
          (hRseq_ge k) hC_ρ0 hC_ρ hψ1 hM hM' hq)
      (hsupp_ν.ae_mem.mono fun q hq ↦
        tendsto_const_nhds.congr' ((hev_dop q hq.1).mono fun _ hk ↦ hk.symm))
  have hlim_T : Tendsto (fun k : ℕ ↦ ∫ q, truncDiscountedTest (Rseq k) ψ q ∂νT)
      atTop (𝓝 (∫ q, ψ q ∂νT)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B₀)
      (fun k ↦ (((contDiff_scaledTimeCutoff (Rseq k) (k := 1)).continuous.comp
        continuous_fst).aestronglyMeasurable).mul haesm_ψ_T)
      (integrable_const B₀)
      (fun k ↦ hsupp_νT.ae_mem.mono fun q hq ↦ by
        rw [Real.norm_eq_abs, truncDiscountedTest, abs_mul,
          abs_of_nonneg (scaledTimeCutoff_nonneg _ _)]
        exact (mul_le_mul (scaledTimeCutoff_le_one _ _) ((hM q hq).trans (le_max_left M 0))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      (hsupp_νT.ae_mem.mono fun q _ ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt q.1
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.Ici_mem_atTop N] with k hk
        have hle : q.1 ≤ Rseq k := by
          dsimp [Rseq]; linarith [show (N : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk]
        rw [truncDiscountedTest, scaledTimeCutoff_eq_one_of_le (hRseq_pos k) hle, one_mul])
  exact tendsto_nhds_unique ((hlim_dop.add tendsto_const_nhds).sub hlim_T)
    (tendsto_const_nhds.congr fun k ↦ ((htrunc_eq (hRseq_ge k)).2).symm)

/-! ### Part 4: Mutual-Inverse Identities and Solution Equivalences -/

/-- For `α ≠ 0`, pulling back `(μ.map (clockMap α))` along `clockInvMap α` recovers `μ` for
every measure `μ`. -/
@[simp]
theorem map_clockInvMap_map_clockMap {n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    (μ.map (clockMap α)).map (clockInvMap α) = μ := by
  rw [Measure.map_map (measurable_clockInvMap α) (measurable_clockMap α)]
  rw [show clockInvMap (n := n) α ∘ clockMap α = id from funext (clockInvMap_clockMap hα),
    Measure.map_id]

/-- For `0 < α`, `clockInvRestrict α` is a left inverse to `Measure.map (clockMap α)` on every
measure supported on `[0, ∞) × ℝⁿ`. -/
theorem clockInvRestrict_map_clockMap {n : ℕ} {α : ℝ} (hα : 0 < α)
    {ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hν : ν (Set.Ici (0 : ℝ) ×ˢ Set.univ)ᶜ = 0) :
    clockInvRestrict α (ν.map (clockMap α)) = ν := by
  let S₁ : Set (TimeState n) := Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ
  have hS₁_compl : (ν.map (clockMap α)) S₁ᶜ = 0 := by
    rw [Measure.map_apply (measurable_clockMap α) (measurableSet_Ioc.prod MeasurableSet.univ).compl]
    exact measure_mono_null (s := clockMap α ⁻¹' S₁ᶜ) (t := (Set.Ici (0 : ℝ) ×ˢ Set.univ)ᶜ)
      (fun q hq hmem ↦ hq (mapsTo_clockMap hα.le Set.univ hmem)) hν
  rw [clockInvRestrict_def, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hS₁_compl),
    map_clockInvMap_map_clockMap hα.ne']

/-- Pushing `(μ₁.map (clockInvMap α))` forward along `clockMap α` (`α ≠ 0`) recovers `μ₁`
whenever `μ₁` is supported on `{1} × ℝⁿ`. -/
theorem map_clockMap_map_clockInvMap_of_init {n : ℕ} {α : ℝ} (hα : α ≠ 0)
    {μ₁ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hμ₁ : μ₁ ({(1 : ℝ)} ×ˢ Set.univ)ᶜ = 0) :
    (μ₁.map (clockInvMap α)).map (clockMap α) = μ₁ := by
  rw [Measure.map_map (measurable_clockMap α) (measurable_clockInvMap α)]
  have hae_mem : ∀ᵐ p ∂μ₁, p ∈ ({(1 : ℝ)} ×ˢ Set.univ : Set (TimeState n)) := ae_iff.mpr hμ₁
  have hae : clockMap (n := n) α ∘ clockInvMap α =ᵐ[μ₁] id := hae_mem.mono fun p hp ↦ by
    have hp1 : p.1 = 1 := hp.1
    exact clockMap_clockInvMap hα (by rw [hp1]; exact zero_lt_one)
  rw [Measure.map_congr hae, Measure.map_id]

/-- Pushing `clockInvRestrict α ν₁` forward along `clockMap α` (`α ≠ 0`) recovers `ν₁` whenever
`ν₁` is supported on `[0, 1] × ℝⁿ` and assigns zero mass to `{0} × ℝⁿ`. -/
theorem map_clockMap_clockInvRestrict {n : ℕ} {α : ℝ} (hα : α ≠ 0)
    {ν₁ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hν₁ : ν₁ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)ᶜ = 0)
    (hν₁0 : ν₁ ({(0 : ℝ)} ×ˢ Set.univ) = 0) :
    (clockInvRestrict α ν₁).map (clockMap α) = ν₁ := by
  let S₁ : Set (TimeState n) := Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ
  have hS₁_meas : MeasurableSet S₁ := measurableSet_Ioc.prod MeasurableSet.univ
  have hae : clockMap (n := n) α ∘ clockInvMap α =ᵐ[ν₁.restrict S₁] id :=
    (ae_restrict_mem hS₁_meas).mono fun p hp ↦ clockMap_clockInvMap hα hp.1.1
  rw [clockInvRestrict_def, Measure.map_map (measurable_clockMap α) (measurable_clockInvMap α),
    Measure.map_congr hae, Measure.map_id]
  have hsub : S₁ᶜ ⊆ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)ᶜ ∪ ({(0 : ℝ)} ×ˢ Set.univ) := fun p hp ↦ by
    by_cases hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ
    · exact Or.inr ⟨le_antisymm (not_lt.mp fun hpos ↦ hp ⟨⟨hpos, hp_Icc.1.2⟩, trivial⟩)
        hp_Icc.1.1, trivial⟩
    · exact Or.inl hp_Icc
  exact Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr (measure_mono_null hsub (measure_union_null hν₁ hν₁0)))

/-- `clockPullTriple α` is a left inverse to `clockPushTriple α` on every solution of the
discounted Liouville equation (`0 < α`). -/
theorem clockPullTriple_clockPushTriple {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ} (hα : 0 < α)
    {t : ClockMeasureTriple n} (ht : IsDiscountedLiouvilleSolution X X₀ f α t.1 t.2.1 t.2.2) :
    clockPullTriple α (clockPushTriple α t) = t := by
  rcases t with ⟨μ₀, ν, νT⟩
  obtain ⟨_, hν, hνT, _⟩ := isDiscountedLiouvilleSolution_iff.mp ht
  simp only [clockPushTriple_mk, clockPullTriple_mk]
  rw [map_clockInvMap_map_clockMap hα.ne',
    clockInvRestrict_map_clockMap hα
      (hν.mono (Set.prod_mono_right (Set.subset_univ _))).compl_eq_zero,
    clockInvRestrict_map_clockMap hα
      (hνT.mono (Set.prod_mono_right (Set.subset_univ _))).compl_eq_zero]

/-- `clockPushTriple α` is a right inverse to `clockPullTriple α` on every solution of the
discounted clock Liouville equation (`0 < α`), because the `s = 0` slice carries zero mass. -/
theorem clockPushTriple_clockPullTriple {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ} (hα : 0 < α)
    {t : ClockMeasureTriple n} (ht : IsClockLiouvilleSolution X X₀ f α t.1 t.2.1 t.2.2) :
    clockPushTriple α (clockPullTriple α t) = t := by
  rcases t with ⟨μ₁, ν₁, ν₁T⟩
  obtain ⟨hν0, hνT0⟩ := ht.zero_slice_eq_zero hα
  obtain ⟨h₀, hν, hνT, _⟩ := isClockLiouvilleSolution_iff.mp ht
  simp only [clockPullTriple_mk, clockPushTriple_mk]
  rw [map_clockMap_map_clockInvMap_of_init hα.ne'
      (h₀.mono (Set.prod_mono_right (Set.subset_univ _))).compl_eq_zero,
    map_clockMap_clockInvRestrict hα.ne'
      (hν.mono (Set.prod_mono_right (Set.subset_univ _))).compl_eq_zero hν0,
    map_clockMap_clockInvRestrict hα.ne'
      (hνT.mono (Set.prod_mono_right (Set.subset_univ _))).compl_eq_zero hνT0]

/-- Complete pushforward characterization: for `0 < α`, a measure triple `(μ₀, ν, νT)` solves the
discounted Liouville equation if and only if its `clockMap α` pushforward solves the discounted
clock Liouville equation. -/
theorem isClockLiouvilleSolution_map_clockMap_iff {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ} (hα : 0 < α)
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))} :
    IsClockLiouvilleSolution X X₀ f α
        (μ₀.map (clockMap α)) (ν.map (clockMap α)) (νT.map (clockMap α)) ↔
      IsDiscountedLiouvilleSolution X X₀ f α μ₀ ν νT := by
  refine ⟨fun hclock ↦ ?_, fun hdisc ↦ hdisc.map_clockMap hα⟩
  have hpull := hclock.map_clockInvRestrict hα
  obtain ⟨_, hν_c, hνT_c, _⟩ := isClockLiouvilleSolution_iff.mp hclock
  have hpre : (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))))ᶜ ⊆
      clockMap α ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)ᶜ := fun q hq hmem ↦ by
    have hq_neg : q.1 < 0 := not_le.mp fun h0 ↦ hq ⟨h0, trivial⟩
    have hexp : 1 < Real.exp (-α * q.1) := Real.one_lt_exp_iff.mpr (by nlinarith)
    have hle1 : Real.exp (-α * q.1) ≤ 1 := by simpa [clockMap_fst] using hmem.1.2
    linarith
  have hnull : ∀ {μ : Measure (TimeState n)},
      IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ X) (μ.map (clockMap α)) →
        μ (Set.Ici (0 : ℝ) ×ˢ Set.univ)ᶜ = 0 := fun hsupp ↦ by
    have hmap0 := (hsupp.mono (Set.prod_mono_right (Set.subset_univ _))).compl_eq_zero
    rw [Measure.map_apply (measurable_clockMap α)
      (isClosed_Icc.prod isClosed_univ).measurableSet.compl] at hmap0
    exact measure_mono_null hpre hmap0
  rwa [map_clockInvMap_map_clockMap hα.ne', clockInvRestrict_map_clockMap hα (hnull hν_c),
    clockInvRestrict_map_clockMap hα (hnull hνT_c)] at hpull

/-- One-to-one pushforward equivalence `(μ₀, ν, νT) ↦ (g_# μ₀, g_# ν, g_# νT)` between solutions
of the discounted Liouville equation on `[0, ∞) × X` and solutions of the discounted clock
Liouville equation on `[0, 1] × X` for `0 < α`. -/
noncomputable def discountedClockSolutionEquiv {n : ℕ}
    (X X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α) :
    {t : Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) //
      IsDiscountedLiouvilleSolution X X₀ f α t.1 t.2.1 t.2.2} ≃
    {t : Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) //
      IsClockLiouvilleSolution X X₀ f α t.1 t.2.1 t.2.2} where
  toFun t := ⟨clockPushTriple α t.1, t.2.map_clockMap hα⟩
  invFun t := ⟨clockPullTriple α t.1, t.2.map_clockInvRestrict hα⟩
  left_inv t := Subtype.ext (clockPullTriple_clockPushTriple hα t.2)
  right_inv t := Subtype.ext (clockPushTriple_clockPullTriple hα t.2)

@[simp, grind =]
theorem discountedClockSolutionEquiv_apply_coe {n : ℕ}
    (X X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α)
    (t : {t : ClockMeasureTriple n // IsDiscountedLiouvilleSolution X X₀ f α t.1 t.2.1 t.2.2}) :
    (discountedClockSolutionEquiv X X₀ f hα t).1 = clockPushTriple α t.1 := by rfl

@[simp, grind =]
theorem discountedClockSolutionEquiv_symm_apply_coe {n : ℕ}
    (X X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α)
    (t : {t : ClockMeasureTriple n // IsClockLiouvilleSolution X X₀ f α t.1 t.2.1 t.2.2}) :
    ((discountedClockSolutionEquiv X X₀ f hα).symm t).1 = clockPullTriple α t.1 := by rfl

/-- One-to-one pushforward equivalence between probability-normalized discounted Liouville
solutions (with initial probability measure on `{0} × X₀`) and probability-normalized discounted
clock Liouville solutions (with initial probability measure on `{1} × X₀`) for `0 < α`. -/
noncomputable def discountedClockProbSolutionEquiv {n : ℕ}
    (X X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α) :
    {t : Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) //
      IsDiscountedLiouvilleSolution X X₀ f α t.1 t.2.1 t.2.2 ∧
        IsProbSupported ({(0 : ℝ)} ×ˢ X₀) t.1} ≃
    {t : Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) //
      IsClockLiouvilleSolution X X₀ f α t.1 t.2.1 t.2.2 ∧
        IsProbSupported ({(1 : ℝ)} ×ˢ X₀) t.1} where
  toFun t := ⟨clockPushTriple α t.1, t.2.1.map_clockMap hα,
    (isProbSupported_map_clockMap_iff hα.ne').mpr t.2.2⟩
  invFun t := ⟨clockPullTriple α t.1, t.2.1.map_clockInvRestrict hα, by
    obtain ⟨h₀, _, _, _⟩ := isClockLiouvilleSolution_iff.mp t.2.1
    have hmap : (t.1.1.map (clockInvMap α)).map (clockMap α) = t.1.1 :=
      map_clockMap_map_clockInvMap_of_init hα.ne'
        (h₀.mono (Set.prod_mono_right (Set.subset_univ _))).compl_eq_zero
    exact (isProbSupported_map_clockMap_iff hα.ne').mp (by simpa [hmap] using t.2.2)⟩
  left_inv t := Subtype.ext (clockPullTriple_clockPushTriple hα t.2.1)
  right_inv t := Subtype.ext (clockPushTriple_clockPullTriple hα t.2.1)

@[simp, grind =]
theorem discountedClockProbSolutionEquiv_apply_coe {n : ℕ}
    (X X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α)
    (t : {t : ClockMeasureTriple n // IsDiscountedLiouvilleSolution X X₀ f α t.1 t.2.1 t.2.2 ∧
      IsProbSupported ({(0 : ℝ)} ×ˢ X₀) t.1}) :
    (discountedClockProbSolutionEquiv X X₀ f hα t).1 = clockPushTriple α t.1 := by rfl

@[simp, grind =]
theorem discountedClockProbSolutionEquiv_symm_apply_coe {n : ℕ}
    (X X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α)
    (t : {t : ClockMeasureTriple n // IsClockLiouvilleSolution X X₀ f α t.1 t.2.1 t.2.2 ∧
      IsProbSupported ({(1 : ℝ)} ×ˢ X₀) t.1}) :
    ((discountedClockProbSolutionEquiv X X₀ f hα).symm t).1 = clockPullTriple α t.1 := by rfl

/-- Single-trajectory compatibility: `clockPushTriple α` maps the single-trajectory discounted
measure triple directly to the single-trajectory clock measure triple. -/
theorem clockPushTriple_trajDiscounted {n : ℕ} (α : ℝ) (τ : ℝ≥0∞)
    (x₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    clockPushTriple α
        (trajInitialMeasure x₀,
          trajDiscountedOccupationMeasure α τ γ,
          trajDiscountedTerminalMeasure α τ γ) =
      (trajClockInitialMeasure x₀,
        trajClockOccupationMeasure α τ γ,
        trajClockTerminalMeasure α τ γ) := by
  simp [clockPushTriple_mk, trajClockOccupationMeasure_def, trajClockTerminalMeasure_def]

/-- Single-trajectory inverse compatibility: for any admissible trajectory `γ` and `0 < α`,
`clockPullTriple α` recovers the single-trajectory discounted measure triple from the
single-trajectory clock measure triple. -/
theorem clockPullTriple_trajClock_of_admissible {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α : ℝ} (hα : 0 < α) {τ : ℝ≥0∞} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsAdmissibleTrajectory X X₀ f τ γ) :
    clockPullTriple α
        (trajClockInitialMeasure (γ 0),
          trajClockOccupationMeasure α τ γ,
          trajClockTerminalMeasure α τ γ) =
      (trajInitialMeasure (γ 0),
        trajDiscountedOccupationMeasure α τ γ,
        trajDiscountedTerminalMeasure α τ γ) := by
  rw [← clockPushTriple_trajDiscounted]
  exact clockPullTriple_clockPushTriple hα (isDiscountedLiouvilleSolution_of_admissible hα hγ)

end Papers.arxiv_2609_30821
