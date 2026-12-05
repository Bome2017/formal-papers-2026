module

/- Source paper attribution (adapted work): M. Hamamdjiev, N. Zlateva,
   "Hadamard inverse mapping theorem for certain continuously Gateaux differentiable mappings",
   arXiv:2611.22939 (v1), https://arxiv.org/abs/2611.22939.
   Copyright © 2026 M. Hamamdjiev, N. Zlateva.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/ (legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranty (CC BY 4.0 Section 5 disclaimer of warranties).
   This Lean 4 formalization is an AI-generated adapted work derived from the source preprint;
   attribution does not imply endorsement by the authors or licensor. -/

public import PaperLib.Analysis.Calculus.Gateaux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Continuously Gâteaux Differentiable Mappings

This module formalizes Section 2 ("Preliminaries and notation") of
M. Hamamdjiev and N. Zlateva, *Hadamard inverse mapping theorem for certain continuously Gâteaux
differentiable mappings* (`arXiv:2611.22939v1`).

We define the right-sided directional derivative `HasRightDirectionalDerivAt` and
`rightDirectionalDeriv`, continuous Gâteaux differentiability `IsContGateauxDiffOn` (`C^1_G` on an
open set) and `IsContGateauxDiff`, prove Hamilton's characterizations (every `C^1_G` map is
Gâteaux differentiable, satisfies the fundamental interval integral formula along segments, and is
locally Lipschitz), prove the uniform approximation lemma on compact sets along finite-dimensional
subspaces (`lem:Approx`), and derive the Ekeland-type zero-attainment lemma for lower
semicontinuous `ℝ≥0∞`-valued functionals (`lem:mu`).

## Main declarations

* `HasRightDirectionalDerivAt`, `rightDirectionalDeriv`: right-sided directional derivative
  `lim_{t ↓ 0} t⁻¹ • (f (x + t • h) - f x)` and its totalized selection.
* `hasGateauxDerivAt_iff_forall_hasRightDirectionalDerivAt`: equivalence between two-sided Gâteaux
  differentiability with derivative `f' : X →L[ℝ] Y` and existence of right directional
  derivatives equal to `f' h` in all directions `h`.
* `IsContGateauxDiffOn`, `IsContGateauxDiff`: continuous Gâteaux differentiability (`C^1_G`) via
  continuity on an open set `U` and joint continuity of the directional derivative on `U ×ˢ univ`.
* `IsContGateauxDiffOn.hasGateauxDerivAt`, `IsContGateauxDiffOn.gateauxDifferentiableAt`,
  `isContGateauxDiffOn_iff_gateauxDeriv`: Hamilton's Gâteaux differentiability theorem for `C^1_G`
  mappings into Banach spaces.
* `IsContGateauxDiffOn.intervalIntegral_eq`, `IsContGateauxDiff.intervalIntegral_eq`: Hamilton's
  integral formula
  `f (x + t • h) - f x = t • ∫ u in (0 : ℝ)..1, gateauxDeriv ℝ f (x + (u * t) • h) h`.
* `IsContGateauxDiffOn.exists_norm_gateauxDeriv_le_and_lipschitzOn`: local boundedness of the
  Gâteaux derivative and local Lipschitz continuity of `C^1_G` mappings (Hamilton Theorem 5.1.1).
* `IsContGateauxDiff.exists_tendsto_approx_le`: uniform directional approximation on a compact set
  along a finite-dimensional subspace.
* `exists_eq_zero_of_lowerSemicontinuous`: Ekeland-type zero-attainment lemma for lower
  semicontinuous `ℝ≥0∞`-valued functionals.

## Source correspondence

* `main_NNNMC.tex` (`arXiv:2611.22939v1`, Section 2
  `\label{sec:prelim}`):
  - `\eqref{dir_der}` (`HasRightDirectionalDerivAt`, `rightDirectionalDeriv`)
  - `C^1_G` definition (`IsContGateauxDiffOn`, `IsContGateauxDiff`)
  - `\cite[Lemma~3.2.3, Theorem~3.2.5]{Hamilton}` (`IsContGateauxDiffOn.hasGateauxDerivAt`,
    `isContGateauxDiffOn_iff_gateauxDeriv`)
  - `\cite[Theorem~5.1.1]{Hamilton}`
    (`IsContGateauxDiffOn.exists_norm_gateauxDeriv_le_and_lipschitzOn`)
  - `\eqref{int2}` (`IsContGateauxDiffOn.intervalIntegral_eq`,
    `IsContGateauxDiff.intervalIntegral_eq`)
  - `\label{lem:Approx}` (`IsContGateauxDiff.exists_tendsto_approx_le`)
  - `\label{lem:mu}` (`exists_eq_zero_of_lowerSemicontinuous`)
-/

@[expose] public section

open Filter Metric Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2611_22939

/-! ### Right directional derivatives -/

section RightDirectionalDeriv

section Defs

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- `f : X → Y` has right-sided directional derivative `d` at `x` in the direction `h` when
`t⁻¹ • (f (x + t • h) - f x)` converges to `d` as `t ↓ 0`. -/
def HasRightDirectionalDerivAt (f : X → Y) (d : Y) (x h : X) : Prop :=
  Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • h) - f x)) (𝓝[>] 0) (𝓝 d)

/-- Selected right-sided directional derivative of `f` at `x` in the direction `h`, returning `0`
if none exists. -/
noncomputable def rightDirectionalDeriv (f : X → Y) (x h : X) : Y := by
  classical exact if hd : ∃ d, HasRightDirectionalDerivAt f d x h then hd.choose else 0

/-- Definitional unfolding of `HasRightDirectionalDerivAt`. -/
theorem hasRightDirectionalDerivAt_def (f : X → Y) (d : Y) (x h : X) :
    HasRightDirectionalDerivAt f d x h =
      Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • h) - f x)) (𝓝[>] 0) (𝓝 d) := rfl

/-- Definitional unfolding of `rightDirectionalDeriv`. -/
theorem rightDirectionalDeriv_def (f : X → Y) (x h : X) :
    rightDirectionalDeriv f x h =
      by classical exact if hd : ∃ d, HasRightDirectionalDerivAt f d x h then hd.choose else 0 :=
  rfl

/-- Equivalence characterization of `HasRightDirectionalDerivAt`. -/
@[simp, grind =]
theorem hasRightDirectionalDerivAt_iff {f : X → Y} {d : Y} {x h : X} :
    HasRightDirectionalDerivAt f d x h ↔
      Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • h) - f x)) (𝓝[>] 0) (𝓝 d) := Iff.rfl

end Defs

section BasicAPI

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
variable {f g : X → Y} {d d₀ d₁ d₂ : Y} {x h : X}

/-- Uniqueness of the right directional derivative in a `T2Space`. -/
theorem HasRightDirectionalDerivAt.unique [T2Space Y]
    (h₀ : HasRightDirectionalDerivAt f d₀ x h) (h₁ : HasRightDirectionalDerivAt f d₁ x h) :
    d₀ = d₁ :=
  tendsto_nhds_unique h₀ h₁

/-- If `f` has right directional derivative `d` at `x` in direction `h`, then
`rightDirectionalDeriv f x h = d`. -/
theorem HasRightDirectionalDerivAt.rightDirectionalDeriv [T2Space Y]
    (hf : HasRightDirectionalDerivAt f d x h) :
    rightDirectionalDeriv f x h = d := by
  classical
  rw [rightDirectionalDeriv_def]
  split_ifs with hd
  · exact hd.choose_spec.unique hf
  · exact (hd ⟨d, hf⟩).elim

/-- Positive-scalar homogeneity of `HasRightDirectionalDerivAt` in the direction `h`. -/
theorem HasRightDirectionalDerivAt.smul_dir [ContinuousSMul ℝ Y]
    (hf : HasRightDirectionalDerivAt f d x h) {c : ℝ} (hc : 0 ≤ c) :
    HasRightDirectionalDerivAt f (c • d) x (c • h) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul, hasRightDirectionalDerivAt_iff]
    exact tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t _; simp)
  · rw [hasRightDirectionalDerivAt_iff] at hf ⊢
    have h0 : Tendsto (fun t : ℝ ↦ t * c) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id.mul tendsto_const_nhds : Tendsto (fun t : ℝ ↦ t * c) (𝓝 0) (𝓝 _))
    have htend : Tendsto (fun t : ℝ ↦ t * c) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact mul_pos ht hc_pos⟩
    refine ((hf.comp htend).const_smul c).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_def]
    rw [smul_smul, smul_smul, mul_comm t c]
    congr 1; field_simp [hc_pos.ne', (ne_of_gt ht)]

/-- Sum rule for `HasRightDirectionalDerivAt`. -/
theorem HasRightDirectionalDerivAt.add [ContinuousAdd Y]
    (hf : HasRightDirectionalDerivAt f d₁ x h) (hg : HasRightDirectionalDerivAt g d₂ x h) :
    HasRightDirectionalDerivAt (fun y ↦ f y + g y) (d₁ + d₂) x h := by
  rw [hasRightDirectionalDerivAt_iff] at hf hg ⊢
  exact (hf.add hg).congr'
    (Eventually.of_forall fun t ↦ by simp [add_sub_add_comm, smul_add])

/-- Negation rule for `HasRightDirectionalDerivAt`. -/
theorem HasRightDirectionalDerivAt.neg [ContinuousNeg Y]
    (hf : HasRightDirectionalDerivAt f d x h) :
    HasRightDirectionalDerivAt (fun y ↦ -f y) (-d) x h := by
  rw [hasRightDirectionalDerivAt_iff] at hf ⊢
  exact hf.neg.congr' (Eventually.of_forall fun t ↦ by simp [sub_eq_add_neg, add_comm])

/-- Subtraction rule for `HasRightDirectionalDerivAt`. -/
theorem HasRightDirectionalDerivAt.sub [IsTopologicalAddGroup Y]
    (hf : HasRightDirectionalDerivAt f d₁ x h) (hg : HasRightDirectionalDerivAt g d₂ x h) :
    HasRightDirectionalDerivAt (fun y ↦ f y - g y) (d₁ - d₂) x h := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Constant scalar multiplication rule for `HasRightDirectionalDerivAt`. -/
theorem HasRightDirectionalDerivAt.const_smul [ContinuousSMul ℝ Y]
    (hf : HasRightDirectionalDerivAt f d x h) (c : ℝ) :
    HasRightDirectionalDerivAt (fun y ↦ c • f y) (c • d) x h := by
  rw [hasRightDirectionalDerivAt_iff] at hf ⊢
  exact (hf.const_smul c).congr'
    (Eventually.of_forall fun t ↦ by rw [smul_comm c t⁻¹, smul_sub])

end BasicAPI

section NormedDirectional

/-- Every two-sided line derivative is a right directional derivative. -/
theorem HasLineDerivAt.hasRightDirectionalDerivAt
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {d : Y} {x h : X} (hf : HasLineDerivAt ℝ f d x h) :
    HasRightDirectionalDerivAt f d x h := by
  rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero] at hf
  rw [hasRightDirectionalDerivAt_iff]
  exact (hf.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))).congr'
    (Eventually.of_forall fun t ↦ by simp)

/-- Post-composition of a right directional derivative with a continuous linear map. -/
theorem ContinuousLinearMap.comp_hasRightDirectionalDerivAt
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (L : Y →L[ℝ] Z) {f : X → Y} {d : Y} {x h : X}
    (hf : HasRightDirectionalDerivAt f d x h) :
    HasRightDirectionalDerivAt (fun y ↦ L (f y)) (L d) x h := by
  rw [hasRightDirectionalDerivAt_iff] at hf ⊢
  exact (L.continuous.continuousAt.tendsto.comp hf).congr'
    (Eventually.of_forall fun t ↦ by simp [map_smul, map_sub])

/-- Pre-composition of a right directional derivative with a continuous linear map. -/
theorem HasRightDirectionalDerivAt.comp_continuousLinearMap
    {X₀ : Type*} [TopologicalSpace X₀] [AddCommGroup X₀] [Module ℝ X₀]
    {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (A : X₀ →L[ℝ] X) {f : X → Y} {d : Y} {x₀ h₀ : X₀}
    (hf : HasRightDirectionalDerivAt f d (A x₀) (A h₀)) :
    HasRightDirectionalDerivAt (fun y ↦ f (A y)) d x₀ h₀ := by
  rw [hasRightDirectionalDerivAt_iff] at hf ⊢
  exact hf.congr' (Eventually.of_forall fun t ↦ by simp [map_add, map_smul])

/-- For a continuous linear candidate `f' : X →L[ℝ] Y`, `HasGateauxDerivAt f f' x` is equivalent
to having right directional derivative `f' h` at `x` in every direction `h`. -/
theorem hasGateauxDerivAt_iff_forall_hasRightDirectionalDerivAt
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {f' : X →L[ℝ] Y} {x : X} :
    HasGateauxDerivAt f f' x ↔ ∀ h : X, HasRightDirectionalDerivAt f (f' h) x h := by
  constructor
  · intro hf h; exact HasLineDerivAt.hasRightDirectionalDerivAt (hf h)
  · intro hright h
    rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero]
    have hpos : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • h) - f x)) (𝓝[>] 0) (𝓝 (f' h)) :=
      hright h
    have hneg_lim : Tendsto (fun t : ℝ ↦ -((-t)⁻¹ • (f (x + (-t) • (-h)) - f x)))
        (𝓝[<] 0) (𝓝 (-f' (-h))) := by
      have h0 : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
        simpa using continuous_neg.tendsto (0 : ℝ)
      have htend : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0); exact neg_pos.mpr ht⟩
      exact ((hright (-h)).comp htend).neg
    have hneg : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • h) - f x))
        (𝓝[<] 0) (𝓝 (f' h)) := by
      rw [map_neg, neg_neg] at hneg_lim
      refine hneg_lim.congr' (Eventually.of_forall fun t ↦ ?_)
      rw [neg_smul, smul_neg, neg_neg, inv_neg, neg_smul, neg_neg]
    have hunion : 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
      rw [← nhdsWithin_union, Iio_union_Ioi]
    have hboth : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • h) - f x))
        (𝓝[≠] 0) (𝓝 (f' h)) := by
      rw [hunion]; exact hneg.sup hpos
    exact hboth.congr' (Eventually.of_forall fun t ↦ by simp)

end NormedDirectional

end RightDirectionalDeriv

/-! ### Continuous Gâteaux differentiability (`C^1_G`) -/

section ContGateauxDef

variable {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
variable {Y : Type*} [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]

/-- A mapping `f : X → Y` is continuously Gâteaux differentiable (`C^1_G`) on `U` if `U` is open,
`f` is continuous on `U`, the right directional derivatives `d x h` exist for all `x ∈ U` and
`h : X`, and `d` is jointly continuous on `U ×ˢ univ`. -/
def IsContGateauxDiffOn (f : X → Y) (U : Set X) : Prop :=
  IsOpen U ∧ ContinuousOn f U ∧
    ∃ d : X → X → Y, (∀ x ∈ U, ∀ h : X, HasRightDirectionalDerivAt f (d x h) x h) ∧
      ContinuousOn (fun p : X × X ↦ d p.1 p.2) (U ×ˢ univ)

/-- A mapping `f : X → Y` is globally continuously Gâteaux differentiable (`C^1_G`) on `X`. -/
def IsContGateauxDiff (f : X → Y) : Prop :=
  IsContGateauxDiffOn f univ

/-- Definitional unfolding of `IsContGateauxDiffOn`. -/
theorem isContGateauxDiffOn_def (f : X → Y) (U : Set X) :
    IsContGateauxDiffOn f U =
      (IsOpen U ∧ ContinuousOn f U ∧ ∃ d : X → X → Y,
        (∀ x ∈ U, ∀ h : X, HasRightDirectionalDerivAt f (d x h) x h) ∧
          ContinuousOn (fun p : X × X ↦ d p.1 p.2) (U ×ˢ univ)) := rfl

/-- Definitional unfolding of `IsContGateauxDiff`. -/
theorem isContGateauxDiff_def (f : X → Y) :
    IsContGateauxDiff f = IsContGateauxDiffOn f univ := rfl

/-- Characterization of `IsContGateauxDiffOn`. -/
theorem isContGateauxDiffOn_iff {f : X → Y} {U : Set X} :
    IsContGateauxDiffOn f U ↔
      IsOpen U ∧ ContinuousOn f U ∧ ∃ d : X → X → Y,
        (∀ x ∈ U, ∀ h : X, HasRightDirectionalDerivAt f (d x h) x h) ∧
          ContinuousOn (fun p : X × X ↦ d p.1 p.2) (U ×ˢ univ) := Iff.rfl

/-- Characterization of `IsContGateauxDiff` as `IsContGateauxDiffOn f univ`. -/
@[simp]
theorem isContGateauxDiff_iff {f : X → Y} :
    IsContGateauxDiff f ↔ IsContGateauxDiffOn f univ := Iff.rfl

variable {f : X → Y} {U V : Set X}

/-- The domain of a `C^1_G` mapping is open. -/
theorem IsContGateauxDiffOn.isOpen (hf : IsContGateauxDiffOn f U) : IsOpen U := hf.1

/-- A `C^1_G` mapping on `U` is continuous on `U`. -/
theorem IsContGateauxDiffOn.continuousOn (hf : IsContGateauxDiffOn f U) : ContinuousOn f U :=
  hf.2.1

/-- A globally `C^1_G` mapping is continuous. -/
theorem IsContGateauxDiff.continuous (hf : IsContGateauxDiff f) : Continuous f :=
  continuousOn_univ.mp hf.continuousOn

/-- Restriction of `IsContGateauxDiffOn` to an open subset. -/
theorem IsContGateauxDiffOn.mono (hf : IsContGateauxDiffOn f U) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsContGateauxDiffOn f V := by
  rcases hf with ⟨_, hcont, d, hder, hdcont⟩
  exact ⟨hV, hcont.mono hVU, d, fun x hx h ↦ hder x (hVU hx) h,
    hdcont.mono (prod_mono hVU Subset.rfl)⟩

/-- Locality of `IsContGateauxDiffOn`: if `U` is open and `f` is `C^1_G` on an open neighborhood of
every point of `U`, then `f` is `C^1_G` on `U`. -/
theorem IsContGateauxDiffOn.of_local [T2Space Y] (hU : IsOpen U)
    (hloc : ∀ x ∈ U, ∃ V, x ∈ V ∧ IsOpen V ∧ IsContGateauxDiffOn f V) :
    IsContGateauxDiffOn f U := by
  refine ⟨hU, ?_, rightDirectionalDeriv f, ?_, ?_⟩
  · intro x hx
    obtain ⟨V, hxV, hVopen, hfV⟩ := hloc x hx
    exact (hfV.continuousOn.continuousAt (hVopen.mem_nhds hxV)).continuousWithinAt
  · intro x hx h
    obtain ⟨V, hxV, _, _, _, d, hder, _⟩ := hloc x hx
    have hder_xh := hder x hxV h
    rw [hder_xh.rightDirectionalDeriv]
    exact hder_xh
  · intro p hp
    obtain ⟨V, hpV, hVopen, _, _, d, hder, hdcont⟩ := hloc p.1 hp.1
    have hnhds : V ×ˢ (univ : Set X) ∈ 𝓝 p :=
      (hVopen.prod isOpen_univ).mem_nhds ⟨hpV, mem_univ _⟩
    have hcongr : (fun q : X × X ↦ rightDirectionalDeriv f q.1 q.2) =ᶠ[𝓝 p]
        (fun q : X × X ↦ d q.1 q.2) := by
      filter_upwards [hnhds] with q hq
      exact (hder q.1 hq.1 q.2).rightDirectionalDeriv
    exact ((hdcont.continuousAt hnhds).congr hcongr.symm).continuousWithinAt

end ContGateauxDef

section OfHasGateauxDeriv

/-- Any mapping with continuous Gâteaux derivatives on an open set `U` is `C^1_G` on `U`. -/
theorem IsContGateauxDiffOn.of_hasGateauxDerivAt
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {U : Set X} {g' : X → X →L[ℝ] Y}
    (hU : IsOpen U) (hcont : ContinuousOn f U)
    (hder : ∀ x ∈ U, HasGateauxDerivAt f (g' x) x)
    (hg' : ContinuousOn (fun p : X × X ↦ g' p.1 p.2) (U ×ˢ univ)) :
    IsContGateauxDiffOn f U :=
  ⟨hU, hcont, fun x h ↦ g' x h,
    fun x hx h ↦ HasLineDerivAt.hasRightDirectionalDerivAt (hder x hx h), hg'⟩

/-- Any mapping with continuous Gâteaux derivatives everywhere is globally `C^1_G`. -/
theorem IsContGateauxDiff.of_hasGateauxDerivAt
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {g' : X → X →L[ℝ] Y}
    (hcont : Continuous f) (hder : ∀ x : X, HasGateauxDerivAt f (g' x) x)
    (hg' : Continuous (fun p : X × X ↦ g' p.1 p.2)) :
    IsContGateauxDiff f :=
  IsContGateauxDiffOn.of_hasGateauxDerivAt isOpen_univ hcont.continuousOn (fun x _ ↦ hder x)
    hg'.continuousOn

end OfHasGateauxDeriv

/-! ### Hamilton's theorem, integral formula, and local Lipschitzness -/

section Hamilton

private lemma norm_smul_add_smul_lt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {h₁ h₂ : X} {δ t c : ℝ} (hc : |c| ≤ 1)
    (ht : |t| < δ / (‖h₁‖ + ‖h₂‖ + 1)) :
    ‖t • h₁ + (c * t) • h₂‖ < δ := by
  have hpos : 0 < ‖h₁‖ + ‖h₂‖ + 1 := by positivity
  calc ‖t • h₁ + (c * t) • h₂‖
    _ ≤ ‖t • h₁‖ + ‖(c * t) • h₂‖ := norm_add_le _ _
    _ = |t| * ‖h₁‖ + |c| * |t| * ‖h₂‖ := by simp [norm_smul, mul_assoc]
    _ ≤ |t| * ‖h₁‖ + 1 * |t| * ‖h₂‖ := by gcongr
    _ ≤ |t| * (‖h₁‖ + ‖h₂‖ + 1) := by nlinarith [abs_nonneg t]
    _ < (δ / (‖h₁‖ + ‖h₂‖ + 1)) * (‖h₁‖ + ‖h₂‖ + 1) := mul_lt_mul_of_pos_right ht hpos
    _ = δ := div_mul_cancel₀ δ hpos.ne'

private lemma intervalIntegral_dirDeriv_eq_of_isContGateauxDiffOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} {U : Set X} {d : X → X → Y}
    (hcont : ContinuousOn f U)
    (hder : ∀ z ∈ U, ∀ v : X, HasRightDirectionalDerivAt f (d z v) z v)
    (hdcont : ContinuousOn (fun p : X × X ↦ d p.1 p.2) (U ×ˢ univ))
    {x h : X} {t : ℝ} (hseg : ∀ u ∈ Icc (0 : ℝ) 1, x + (u * t) • h ∈ U) :
    f (x + t • h) - f x = t • ∫ u in (0 : ℝ)..1, d (x + (u * t) • h) h := by
  have huIcc : ∀ s ∈ uIcc (0 : ℝ) t, x + s • h ∈ U := fun s hs ↦ by
    rcases eq_or_ne t 0 with rfl | ht
    · simp only [uIcc_self, mem_singleton_iff] at hs
      simpa [hs] using hseg 0 (left_mem_Icc.mpr zero_le_one)
    · have hst : s / t ∈ Icc (0 : ℝ) 1 := by
        rcases le_total 0 t with ht0 | ht0
        · rw [uIcc_of_le ht0] at hs
          exact ⟨div_nonneg hs.1 ht0, (div_le_one (lt_of_le_of_ne ht0 ht.symm)).mpr hs.2⟩
        · rw [uIcc_of_ge ht0] at hs
          exact ⟨div_nonneg_of_nonpos hs.2 ht0,
            (div_le_iff_of_neg (lt_of_le_of_ne ht0 ht)).mpr (by simpa using hs.1)⟩
      simpa [div_mul_cancel₀ s ht] using hseg (s / t) hst
  have hline : Continuous (fun s : ℝ ↦ x + s • h) := by fun_prop
  have hφ_cont : ContinuousOn (fun s : ℝ ↦ f (x + s • h)) (uIcc 0 t) :=
    hcont.comp hline.continuousOn fun s hs ↦ huIcc s hs
  have hψ_cont : ContinuousOn (fun s : ℝ ↦ d (x + s • h) h) (uIcc 0 t) :=
    hdcont.comp (hline.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨huIcc s hs, mem_univ _⟩
  have hderiv : ∀ s ∈ Ioo (min (0 : ℝ) t) (max (0 : ℝ) t),
      HasDerivWithinAt (fun v : ℝ ↦ f (x + v • h)) (d (x + s • h) h) (Ioi s) s := by
    intro s hs
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hright := hder (x + s • h) (huIcc s (Ioo_subset_Icc_self hs)) h
    rw [hasRightDirectionalDerivAt_iff] at hright
    have h0 : Tendsto (fun z : ℝ ↦ z - s) (𝓝 s) (𝓝 0) := by
      simpa using (continuous_sub_right s).tendsto s
    have hshift : Tendsto (fun z : ℝ ↦ z - s) (𝓝[Ioi s \ {s}] s) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with z hz; exact sub_pos.mpr hz.1⟩
    refine (hright.comp hshift).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    dsimp only [Function.comp_def, slope]
    have hadd : x + s • h + (z - s) • h = x + z • h := by rw [sub_smul]; abel
    rw [vsub_eq_sub, hadd]
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right hφ_cont hderiv
    hψ_cont.intervalIntegrable
  simp only [zero_smul, add_zero] at hint
  have hcomp := intervalIntegral.smul_integral_comp_mul_right (fun s ↦ d (x + s • h) h) t
    (a := 0) (b := 1)
  simp only [zero_mul, one_mul] at hcomp
  rw [← hint, hcomp]

private lemma tendsto_integral_unit_of_continuousOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {U : Set X} (hU : IsOpen U) {d : X → X → Y}
    (hdcont : ContinuousOn (fun p : X × X ↦ d p.1 p.2) (U ×ˢ univ))
    {x : X} (hx : x ∈ U) (h₁ h₂ : X) :
    Tendsto (fun t : ℝ ↦ ∫ u in (0 : ℝ)..1, d (x + t • h₁ + (u * t) • h₂) h₂)
      (𝓝 0) (𝓝 (d x h₂)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd_at : ContinuousAt (fun p : X × X ↦ d p.1 p.2) (x, h₂) :=
    hdcont.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hd_at (ε / 2) (half_pos hε)
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  set δ := min δ₁ δ₀
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₀_pos
  refine Metric.eventually_nhds_iff_ball.mpr ⟨δ / (‖h₁‖ + ‖h₂‖ + 1), by positivity, fun t ht ↦ ?_⟩
  have ht_abs : |t| < δ / (‖h₁‖ + ‖h₂‖ + 1) := by simpa [Real.dist_eq] using ht
  have hbound : ∀ u ∈ Icc (0 : ℝ) 1, ‖t • h₁ + (u * t) • h₂‖ < δ := fun u hu ↦
    norm_smul_add_smul_lt (by rw [abs_of_nonneg hu.1]; exact hu.2) ht_abs
  have hmemU : ∀ u ∈ Icc (0 : ℝ) 1, x + t • h₁ + (u * t) • h₂ ∈ U := fun u hu ↦
    hball (by
      rw [mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
      exact (hbound u hu).trans_le (min_le_right _ _))
  have hpoint : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖d (x + t • h₁ + (u * t) • h₂) h₂ - d x h₂‖ ≤ ε / 2 := fun u hu ↦ by
    rw [← dist_eq_norm]
    refine (hδ₁ (x := (x + t • h₁ + (u * t) • h₂, h₂)) ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, add_assoc,
      add_sub_cancel_left]
    exact (hbound u hu).trans_le (min_le_left _ _)
  have hcont_u :
      ContinuousOn (fun u : ℝ ↦ d (x + t • h₁ + (u * t) • h₂) h₂) (Icc 0 1) :=
    hdcont.comp ((continuous_const.add ((continuous_id.mul continuous_const).smul
      continuous_const)).prodMk continuous_const).continuousOn
      fun u hu ↦ ⟨hmemU u hu, mem_univ _⟩
  have hint_norm : IntervalIntegrable
      (fun u : ℝ ↦ ‖d (x + t • h₁ + (u * t) • h₂) h₂ - d x h₂‖)
      MeasureTheory.volume 0 1 :=
    (hcont_u.sub continuousOn_const).norm.intervalIntegrable_of_Icc zero_le_one
  rw [dist_eq_norm]
  calc ‖(∫ u in (0 : ℝ)..1, d (x + t • h₁ + (u * t) • h₂) h₂) - d x h₂‖
    _ = ‖∫ u in (0 : ℝ)..1, (d (x + t • h₁ + (u * t) • h₂) h₂ - d x h₂)‖ := by
      rw [intervalIntegral.integral_sub (hcont_u.intervalIntegrable_of_Icc zero_le_one)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul]
    _ ≤ ∫ u in (0 : ℝ)..1, ‖d (x + t • h₁ + (u * t) • h₂) h₂ - d x h₂‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, (ε / 2) :=
      intervalIntegral.integral_mono_on zero_le_one hint_norm intervalIntegrable_const hpoint
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

private lemma hasLineDerivAt_of_isContGateauxDiffOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} {U : Set X} {d : X → X → Y}
    (hU : IsOpen U) (hcont : ContinuousOn f U)
    (hder : ∀ z ∈ U, ∀ v : X, HasRightDirectionalDerivAt f (d z v) z v)
    (hdcont : ContinuousOn (fun p : X × X ↦ d p.1 p.2) (U ×ˢ univ))
    {x : X} (hx : x ∈ U) (h : X) :
    HasLineDerivAt ℝ f (d x h) x h := by
  rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have htend := tendsto_integral_unit_of_continuousOn hU hdcont hx 0 h
  have hev : (fun t : ℝ ↦ t⁻¹ • (f (x + t • h) - f x)) =ᶠ[𝓝[≠] 0]
      (fun t : ℝ ↦ ∫ u in (0 : ℝ)..1, d (x + t • (0 : X) + (u * t) • h) h) := by
    have hball_t : ball (0 : ℝ) (δ / (‖(0 : X)‖ + ‖h‖ + 1)) ∈ 𝓝 (0 : ℝ) :=
      ball_mem_nhds 0 (by positivity)
    filter_upwards [nhdsWithin_le_nhds hball_t, self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
    have ht_abs : |t| < δ / (‖(0 : X)‖ + ‖h‖ + 1) := by simpa [Real.dist_eq] using ht
    have hseg : ∀ u ∈ Icc (0 : ℝ) 1, x + (u * t) • h ∈ U := fun u hu ↦ by
      apply hball
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      simpa using norm_smul_add_smul_lt (by rw [abs_of_nonneg hu.1]; exact hu.2) ht_abs
    rw [intervalIntegral_dirDeriv_eq_of_isContGateauxDiffOn hcont hder hdcont hseg,
      smul_smul, inv_mul_cancel₀ ht0, one_smul]
    simp only [smul_zero, add_zero]
  exact ((htend.mono_left nhdsWithin_le_nhds).congr' hev.symm).congr'
    (Eventually.of_forall fun t ↦ by simp)

private lemma isContGateauxDiffOn_exists_clm
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} {U : Set X} {d : X → X → Y}
    (hU : IsOpen U) (hcont : ContinuousOn f U)
    (hder : ∀ z ∈ U, ∀ v : X, HasRightDirectionalDerivAt f (d z v) z v)
    (hdcont : ContinuousOn (fun p : X × X ↦ d p.1 p.2) (U ×ˢ univ))
    {x : X} (hx : x ∈ U) :
    ∃ f' : X →L[ℝ] Y, HasGateauxDerivAt f f' x ∧ ∀ h : X, f' h = d x h := by
  have hline : ∀ h : X, HasLineDerivAt ℝ f (d x h) x h :=
    fun h ↦ hasLineDerivAt_of_isContGateauxDiffOn hU hcont hder hdcont hx h
  have hadd : ∀ h₁ h₂ : X, d x (h₁ + h₂) = d x h₁ + d x h₂ := by
    intro h₁ h₂
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    have hrhs : Tendsto (fun t : ℝ ↦
        (∫ u in (0 : ℝ)..1, d (x + t • h₁ + (u * t) • h₂) h₂) +
        (∫ u in (0 : ℝ)..1, d (x + t • (0 : X) + (u * t) • h₁) h₁))
        (𝓝[>] 0) (𝓝 (d x h₂ + d x h₁)) :=
      ((tendsto_integral_unit_of_continuousOn hU hdcont hx h₁ h₂).add
        (tendsto_integral_unit_of_continuousOn hU hdcont hx 0 h₁)).mono_left nhdsWithin_le_nhds
    have hev : (fun t : ℝ ↦ t⁻¹ • (f (x + t • (h₁ + h₂)) - f x)) =ᶠ[𝓝[>] 0]
        (fun t : ℝ ↦
          (∫ u in (0 : ℝ)..1, d (x + t • h₁ + (u * t) • h₂) h₂) +
          (∫ u in (0 : ℝ)..1, d (x + t • (0 : X) + (u * t) • h₁) h₁)) := by
      have hball_t : ball (0 : ℝ) (δ / (‖h₁‖ + ‖h₂‖ + 1)) ∈ 𝓝 (0 : ℝ) :=
        ball_mem_nhds 0 (by positivity)
      filter_upwards [nhdsWithin_le_nhds hball_t, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      have ht_abs : |t| < δ / (‖h₁‖ + ‖h₂‖ + 1) := by simpa [Real.dist_eq] using ht
      have hden_le : ‖(0 : X)‖ + ‖h₁‖ + 1 ≤ ‖h₁‖ + ‖h₂‖ + 1 := by
        simp only [norm_zero, zero_add]; linarith [norm_nonneg h₂]
      have ht_abs₁ : |t| < δ / (‖(0 : X)‖ + ‖h₁‖ + 1) :=
        ht_abs.trans_le (div_le_div_of_nonneg_left hδ_pos.le (by positivity) hden_le)
      have hseg1 : ∀ u ∈ Icc (0 : ℝ) 1, x + (u * t) • h₁ ∈ U := fun u hu ↦ by
        apply hball
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        simpa using norm_smul_add_smul_lt (by rw [abs_of_nonneg hu.1]; exact hu.2) ht_abs₁
      have hseg2 : ∀ u ∈ Icc (0 : ℝ) 1,
          (x + t • h₁) + (u * t) • h₂ ∈ U := fun u hu ↦ by
        apply hball
        rw [mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
        exact norm_smul_add_smul_lt (by rw [abs_of_nonneg hu.1]; exact hu.2) ht_abs
      have hint1 := intervalIntegral_dirDeriv_eq_of_isContGateauxDiffOn hcont hder hdcont hseg1
      have hint2 := intervalIntegral_dirDeriv_eq_of_isContGateauxDiffOn hcont hder hdcont hseg2
      have hsplit : f (x + t • (h₁ + h₂)) - f x =
          (f ((x + t • h₁) + t • h₂) - f (x + t • h₁)) + (f (x + t • h₁) - f x) := by
        rw [smul_add, ← add_assoc]; abel
      rw [hsplit, hint1, hint2, ← smul_add, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
      simp only [smul_zero, add_zero]
    rw [add_comm (d x h₁) (d x h₂)]
    exact tendsto_nhds_unique ((hder x hx (h₁ + h₂)).congr' hev) hrhs
  have hneg : ∀ h : X, d x (-h) = -d x h := fun h ↦ by
    have h2 : HasLineDerivAt ℝ f (-d x h) x (-h) := by
      rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero]
      have h0 : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
        simpa using continuous_neg.tendsto (0 : ℝ)
      have hneg_t : Tendsto (fun t : ℝ ↦ -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with t ht; exact neg_ne_zero.mpr ht⟩
      exact (((hasDerivAt_iff_tendsto_slope_zero.mp (hline h)).comp hneg_t).neg).congr'
        (Eventually.of_forall fun t ↦ by simp [neg_smul])
    exact (hline (-h)).unique h2
  have hsmul : ∀ c : ℝ, ∀ h : X, d x (c • h) = c • d x h := fun c h ↦ by
    rcases le_or_gt 0 c with hc | hc
    · exact (hder x hx (c • h)).unique ((hder x hx h).smul_dir hc)
    · simpa [hneg h] using (hder x hx ((-c) • (-h))).unique
        ((hder x hx (-h)).smul_dir (le_of_lt (neg_pos.mpr hc)))
  have hcont_h : Continuous (fun h : X ↦ d x h) :=
    continuous_iff_continuousAt.mpr fun h ↦
      (hdcont.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)).comp
        (continuous_const.prodMk continuous_id).continuousAt
  exact ⟨⟨{ toFun := d x, map_add' := hadd, map_smul' := hsmul }, hcont_h⟩,
    fun h ↦ hline h, fun _ ↦ rfl⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {f : X → Y} {U : Set X}

/-- **Hamilton's theorem**: any `C^1_G` mapping `f : X → Y` on an open set `U` is Gâteaux
differentiable at every `x ∈ U`, with Gâteaux derivative `gateauxDeriv ℝ f x`. -/
theorem IsContGateauxDiffOn.hasGateauxDerivAt (hf : IsContGateauxDiffOn f U) {x : X}
    (hx : x ∈ U) : HasGateauxDerivAt f (gateauxDeriv ℝ f x) x := by
  rcases hf with ⟨hU, hcont, d, hder, hdcont⟩
  obtain ⟨f', hf', _⟩ := isContGateauxDiffOn_exists_clm hU hcont hder hdcont hx
  rw [hf'.gateauxDeriv]
  exact hf'

/-- Any `C^1_G` mapping on `U` is `GateauxDifferentiableAt` at every `x ∈ U`. -/
theorem IsContGateauxDiffOn.gateauxDifferentiableAt (hf : IsContGateauxDiffOn f U) {x : X}
    (hx : x ∈ U) : GateauxDifferentiableAt ℝ f x :=
  (hf.hasGateauxDerivAt hx).gateauxDifferentiableAt

/-- For a `C^1_G` mapping on `U`, `(x, h) ↦ gateauxDeriv ℝ f x h` is jointly continuous on
`U ×ˢ univ`. -/
theorem IsContGateauxDiffOn.continuousOn_gateauxDeriv_prod (hf : IsContGateauxDiffOn f U) :
    ContinuousOn (fun p : X × X ↦ gateauxDeriv ℝ f p.1 p.2) (U ×ˢ univ) := by
  rcases hf with ⟨hU, hcont, d, hder, hdcont⟩
  refine hdcont.congr fun p hp ↦ ?_
  obtain ⟨f', hf', hfeq⟩ := isContGateauxDiffOn_exists_clm hU hcont hder hdcont hp.1
  rw [hf'.gateauxDeriv, hfeq p.2]

/-- Characterization of `IsContGateauxDiffOn` in terms of `GateauxDifferentiableAt` and joint
continuity of `(x, h) ↦ gateauxDeriv ℝ f x h` on `U ×ˢ univ`. -/
theorem isContGateauxDiffOn_iff_gateauxDeriv :
    IsContGateauxDiffOn f U ↔
      IsOpen U ∧ ContinuousOn f U ∧ (∀ x ∈ U, GateauxDifferentiableAt ℝ f x) ∧
        ContinuousOn (fun p : X × X ↦ gateauxDeriv ℝ f p.1 p.2) (U ×ˢ univ) := by
  constructor
  · intro hf
    exact ⟨hf.isOpen, hf.continuousOn, fun x hx ↦ hf.gateauxDifferentiableAt hx,
      hf.continuousOn_gateauxDeriv_prod⟩
  · rintro ⟨hU, hcont, hgat, hcont_prod⟩
    exact IsContGateauxDiffOn.of_hasGateauxDerivAt hU hcont
      (fun x hx ↦ (hgat x hx).hasGateauxDerivAt) hcont_prod

/-- **Hamilton's integral formula**: for a `C^1_G` mapping `f : X → Y` from an open subset `U`
of a real normed space `X` into a real Banach space `Y`, if the segment `u ↦ x + (u * t) • h`
for `u ∈ [0, 1]` lies in `U`, then
`f (x + t • h) - f x = t • ∫ u in (0 : ℝ)..1, gateauxDeriv ℝ f (x + (u * t) • h) h`. -/
theorem IsContGateauxDiffOn.intervalIntegral_eq (hf : IsContGateauxDiffOn f U)
    {x h : X} {t : ℝ} (hx : ∀ u ∈ Icc (0 : ℝ) 1, x + (u * t) • h ∈ U) :
    f (x + t • h) - f x = t • ∫ u in (0 : ℝ)..1, gateauxDeriv ℝ f (x + (u * t) • h) h :=
  intervalIntegral_dirDeriv_eq_of_isContGateauxDiffOn hf.continuousOn
    (fun _ hz v ↦ HasLineDerivAt.hasRightDirectionalDerivAt ((hf.hasGateauxDerivAt hz) v))
    hf.continuousOn_gateauxDeriv_prod hx

/-- Global version of Hamilton's integral formula for `IsContGateauxDiff`. -/
theorem IsContGateauxDiff.intervalIntegral_eq (hf : IsContGateauxDiff f) (x h : X) (t : ℝ) :
    f (x + t • h) - f x = t • ∫ u in (0 : ℝ)..1, gateauxDeriv ℝ f (x + (u * t) • h) h :=
  (isContGateauxDiff_iff.mp hf).intervalIntegral_eq (fun _ _ ↦ mem_univ _)

/-- **Hamilton's local Lipschitz theorem**: for a `C^1_G` mapping `f : X → Y` from an open subset
`U` of a real normed space `X` into a real Banach space `Y`, around every `x₀ ∈ U` there exist
`δ > 0` and `L > 0` such that `ball x₀ δ ⊆ U`, `‖gateauxDeriv ℝ f x‖ ≤ L` on `ball x₀ δ`, and
`f` is `L`-Lipschitz on `ball x₀ δ`. -/
theorem IsContGateauxDiffOn.exists_norm_gateauxDeriv_le_and_lipschitzOn
    (hf : IsContGateauxDiffOn f U) {x₀ : X} (hx₀ : x₀ ∈ U) :
    ∃ δ > 0, ∃ (L : ℝ) (hL : 0 < L), ball x₀ δ ⊆ U ∧
      (∀ x ∈ ball x₀ δ, ‖gateauxDeriv ℝ f x‖ ≤ L) ∧
      LipschitzOnWith (⟨L, hL.le⟩ : ℝ≥0) f (ball x₀ δ) := by
  have hd_at : ContinuousAt (fun p : X × X ↦ gateauxDeriv ℝ f p.1 p.2) (x₀, 0) :=
    hf.continuousOn_gateauxDeriv_prod.continuousAt
      ((hf.isOpen.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hd_at 1 one_pos
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhds_iff.mp (hf.isOpen.mem_nhds hx₀)
  set δ := min δ₁ δ₀
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₀_pos
  set r := δ₁ / 2
  have hr_pos : 0 < r := half_pos hδ₁_pos
  set L := 1 / r
  have hL_pos : 0 < L := one_div_pos.mpr hr_pos
  have hsub : ball x₀ δ ⊆ U := (Metric.ball_subset_ball (min_le_right _ _)).trans hball
  have hnorm : ∀ x ∈ ball x₀ δ, ‖gateauxDeriv ℝ f x‖ ≤ L := fun x hx ↦
    ContinuousLinearMap.opNorm_le_bound _ hL_pos.le fun v ↦ by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · set s := r / ‖v‖
        have hs_pos : 0 < s := div_pos hr_pos (norm_pos_iff.mpr hv)
        have hdist : dist (x, s • v) (x₀, 0) < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨(mem_ball.mp hx).trans_le (min_le_left _ _), ?_⟩
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le,
            div_mul_cancel₀ _ (norm_pos_iff.mpr hv).ne']
          exact half_lt_self hδ₁_pos
        have hle1 : ‖gateauxDeriv ℝ f x (s • v)‖ ≤ 1 := by
          simpa [dist_eq_norm] using (hδ₁ hdist).le
        rw [map_smul, norm_smul, Real.norm_of_nonneg hs_pos.le] at hle1
        have hmul := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hs_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul, mul_one] at hmul
        calc ‖gateauxDeriv ℝ f x v‖ ≤ s⁻¹ := hmul
          _ = (1 / r) * ‖v‖ := by simp [s, div_eq_mul_inv, mul_comm]
  refine ⟨δ, hδ_pos, L, hL_pos, hsub, hnorm,
    lipschitzOnWith_iff_norm_sub_le.mpr fun x hx y hy ↦ ?_⟩
  have hseg : segment ℝ y x ⊆ ball x₀ δ := (convex_ball x₀ δ).segment_subset hy hx
  change ‖f x - f y‖ ≤ L * ‖x - y‖
  exact (convex_ball x₀ δ).norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_le hy hx
    (fun z hz ↦ (hf.hasGateauxDerivAt (hsub (hseg hz))).hasGateauxDerivWithinAt (ball x₀ δ))
    (fun z hz ↦ hnorm z (hseg hz))

omit [CompleteSpace Y] in
/-- Global Lipschitzness from a uniform operator-norm bound on Gâteaux derivatives. -/
theorem lipschitzWith_of_forall_hasGateauxDerivAt_norm_le
    {f : X → Y} {g' : X → X →L[ℝ] Y} (hf : ∀ y : X, HasGateauxDerivAt f (g' y) y)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ y : X, ‖g' y‖ ≤ M) :
    LipschitzWith (⟨M, hM⟩ : ℝ≥0) f := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_
  change ‖f x - f y‖ ≤ M * ‖x - y‖
  exact convex_univ.norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_le
    (mem_univ y) (mem_univ x) (fun z _ ↦ (hf z).hasGateauxDerivWithinAt univ)
    (fun _ _ ↦ hbound _)

end Hamilton

/-! ### Algebraic and functorial closure of `C^1_G` -/

section Closure

variable {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
variable {Y : Type*} [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]

/-- The identity map is globally `C^1_G`. -/
theorem isContGateauxDiff_id : IsContGateauxDiff (id : X → X) := by
  refine ⟨isOpen_univ, continuous_id.continuousOn, fun _ h ↦ h, ?_,
    continuous_snd.continuousOn⟩
  intro x _ h
  rw [hasRightDirectionalDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [smul_smul, inv_mul_cancel₀ ht.ne']

/-- Constant maps are globally `C^1_G`. -/
theorem isContGateauxDiff_const (c : Y) : IsContGateauxDiff (fun _ : X ↦ c) := by
  refine ⟨isOpen_univ, continuous_const.continuousOn, fun _ _ ↦ 0, ?_,
    continuous_const.continuousOn⟩
  intro _ _ _
  rw [hasRightDirectionalDerivAt_iff]
  simp only [sub_self, smul_zero]
  exact tendsto_const_nhds

/-- Every continuous linear map is globally `C^1_G`. -/
theorem ContinuousLinearMap.isContGateauxDiff (L : X →L[ℝ] Y) : IsContGateauxDiff L := by
  refine ⟨isOpen_univ, L.continuous.continuousOn, fun _ h ↦ L h, ?_,
    (L.continuous.comp continuous_snd).continuousOn⟩
  intro x _ h
  rw [hasRightDirectionalDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [map_add, map_smul, smul_smul, inv_mul_cancel₀ ht.ne']

/-- Sum of two `C^1_G` maps on `U`. -/
theorem IsContGateauxDiffOn.add [ContinuousAdd Y] {f g : X → Y} {U : Set X}
    (hf : IsContGateauxDiffOn f U) (hg : IsContGateauxDiffOn g U) :
    IsContGateauxDiffOn (fun x ↦ f x + g x) U := by
  rcases hf with ⟨hU, hfcont, df, hfder, hf_dcont⟩
  rcases hg with ⟨_, hgcont, dg, hgder, hg_dcont⟩
  exact ⟨hU, hfcont.add hgcont, fun x h ↦ df x h + dg x h,
    fun x hx h ↦ (hfder x hx h).add (hgder x hx h), hf_dcont.add hg_dcont⟩

/-- Negation of a `C^1_G` map on `U`. -/
theorem IsContGateauxDiffOn.neg [ContinuousNeg Y] {f : X → Y} {U : Set X}
    (hf : IsContGateauxDiffOn f U) :
    IsContGateauxDiffOn (fun x ↦ -f x) U := by
  rcases hf with ⟨hU, hfcont, df, hfder, hf_dcont⟩
  exact ⟨hU, hfcont.neg, fun x h ↦ -df x h, fun x hx h ↦ (hfder x hx h).neg, hf_dcont.neg⟩

/-- Difference of two `C^1_G` maps on `U`. -/
theorem IsContGateauxDiffOn.sub [IsTopologicalAddGroup Y] {f g : X → Y} {U : Set X}
    (hf : IsContGateauxDiffOn f U) (hg : IsContGateauxDiffOn g U) :
    IsContGateauxDiffOn (fun x ↦ f x - g x) U := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Constant scalar multiple of a `C^1_G` map on `U`. -/
theorem IsContGateauxDiffOn.const_smul [ContinuousSMul ℝ Y] {f : X → Y} {U : Set X}
    (hf : IsContGateauxDiffOn f U) (c : ℝ) :
    IsContGateauxDiffOn (fun x ↦ c • f x) U := by
  rcases hf with ⟨hU, hfcont, df, hfder, hf_dcont⟩
  exact ⟨hU, hfcont.const_smul c, fun x h ↦ c • df x h,
    fun x hx h ↦ (hfder x hx h).const_smul c, hf_dcont.const_smul c⟩

/-- Adding a constant on the left preserves `C^1_G` on `U`. -/
theorem IsContGateauxDiffOn.const_add [ContinuousAdd Y] {f : X → Y} {U : Set X}
    (hf : IsContGateauxDiffOn f U) (c : Y) :
    IsContGateauxDiffOn (fun x ↦ c + f x) U := by
  simpa using ((isContGateauxDiff_const c).mono hf.isOpen (subset_univ _)).add hf

/-- Adding a constant on the right preserves `C^1_G` on `U`. -/
theorem IsContGateauxDiffOn.add_const [ContinuousAdd Y] {f : X → Y} {U : Set X}
    (hf : IsContGateauxDiffOn f U) (c : Y) :
    IsContGateauxDiffOn (fun x ↦ f x + c) U := by
  simpa using hf.add ((isContGateauxDiff_const c).mono hf.isOpen (subset_univ _))

/-- Post-composition of a `C^1_G` map with a continuous linear map is `C^1_G`. -/
theorem ContinuousLinearMap.comp_isContGateauxDiffOn
    {Z : Type*} [TopologicalSpace Z] [AddCommGroup Z] [Module ℝ Z]
    (L : Y →L[ℝ] Z) {f : X → Y} {U : Set X} (hf : IsContGateauxDiffOn f U) :
    IsContGateauxDiffOn (fun x ↦ L (f x)) U := by
  rcases hf with ⟨hU, hfcont, df, hfder, hf_dcont⟩
  exact ⟨hU, L.continuous.comp_continuousOn hfcont, fun x h ↦ L (df x h),
    fun x hx h ↦ ContinuousLinearMap.comp_hasRightDirectionalDerivAt L (hfder x hx h),
    L.continuous.comp_continuousOn hf_dcont⟩

/-- Pre-composition of a `C^1_G` map with a continuous linear map `A : X₀ →L[ℝ] X` is `C^1_G`
on `A ⁻¹' U`. -/
theorem IsContGateauxDiffOn.comp_continuousLinearMap
    {X₀ : Type*} [TopologicalSpace X₀] [AddCommGroup X₀] [Module ℝ X₀]
    {f : X → Y} {U : Set X} (hf : IsContGateauxDiffOn f U) (A : X₀ →L[ℝ] X) :
    IsContGateauxDiffOn (fun x ↦ f (A x)) (A ⁻¹' U) := by
  rcases hf with ⟨hU, hfcont, df, hfder, hf_dcont⟩
  exact ⟨hU.preimage A.continuous, hfcont.comp A.continuous.continuousOn (mapsTo_preimage _ _),
    fun x h ↦ df (A x) (A h), fun x hx h ↦ (hfder (A x) hx (A h)).comp_continuousLinearMap A,
    hf_dcont.comp (A.continuous.prodMap A.continuous).continuousOn fun _ hp ↦ ⟨hp.1, mem_univ _⟩⟩

/-- Pre-composition of a globally `C^1_G` map with an affine translation `x ↦ b + x`. -/
theorem IsContGateauxDiff.comp_add_left [ContinuousAdd X] {f : X → Y}
    (hf : IsContGateauxDiff f) (b : X) :
    IsContGateauxDiff (fun x ↦ f (b + x)) := by
  rcases hf with ⟨_, hfcont, df, hfder, hf_dcont⟩
  refine ⟨isOpen_univ,
    hfcont.comp (continuous_const.add continuous_id).continuousOn (mapsTo_univ _ _),
    fun x h ↦ df (b + x) h, fun x _ h ↦ ?_,
    hf_dcont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩⟩
  rw [hasRightDirectionalDerivAt_iff]
  exact (hfder (b + x) (mem_univ _) h).congr' (Eventually.of_forall fun t ↦ by rw [add_assoc])

/-- Pre-composition of a globally `C^1_G` map with an affine reflection `x ↦ a - x`. -/
theorem IsContGateauxDiff.comp_sub_left [IsTopologicalAddGroup X] {f : X → Y}
    (hf : IsContGateauxDiff f) (a : X) :
    IsContGateauxDiff (fun x ↦ f (a - x)) := by
  rcases hf with ⟨_, hfcont, df, hfder, hf_dcont⟩
  refine ⟨isOpen_univ,
    hfcont.comp (continuous_const.sub continuous_id).continuousOn (mapsTo_univ _ _),
    fun x h ↦ df (a - x) (-h), fun x _ h ↦ ?_,
    hf_dcont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd.neg).continuousOn
      fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩⟩
  rw [hasRightDirectionalDerivAt_iff]
  exact (hfder (a - x) (mem_univ _) (-h)).congr'
    (Eventually.of_forall fun t ↦ by simp only [smul_neg, ← sub_eq_add_neg, sub_sub])

end Closure

/-! ### Lemma 2.1: uniform directional approximation (`lem:Approx`) -/

section Approx

private lemma approx_bddAbove
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y]
    {D : X × X → Y} (hgcont : Continuous D)
    {K B : Set X} (hKB_comp : IsCompact (K ×ˢ B)) (hKB_ne : (K ×ˢ B).Nonempty) (t : ℝ) :
    BddAbove ((fun p : X × X ↦
      ∫ u in (0 : ℝ)..1, ‖D (p.1 + (u * t) • p.2, p.2) - D p‖) '' (K ×ˢ B)) := by
  have hcont_pu : Continuous (fun q : (X × X) × ℝ ↦
      ‖D (q.1.1 + (q.2 * t) • q.1.2, q.1.2) - D q.1‖) :=
    ((hgcont.comp ((continuous_fst.fst.add ((continuous_snd.mul continuous_const).smul
      continuous_fst.snd)).prodMk continuous_fst.snd)).sub (hgcont.comp continuous_fst)).norm
  obtain ⟨q₀, _, hq₀⟩ := (hKB_comp.prod isCompact_Icc).exists_isMaxOn
    (hKB_ne.prod ⟨0, left_mem_Icc.mpr zero_le_one⟩) hcont_pu.continuousOn
  refine ⟨‖D (q₀.1.1 + (q₀.2 * t) • q₀.1.2, q₀.1.2) - D q₀.1‖, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hcont_u : Continuous (fun u : ℝ ↦ ‖D (p.1 + (u * t) • p.2, p.2) - D p‖) :=
    hcont_pu.comp (continuous_const.prodMk continuous_id)
  calc ∫ u in (0 : ℝ)..1, ‖D (p.1 + (u * t) • p.2, p.2) - D p‖
    _ ≤ ∫ _ in (0 : ℝ)..1, ‖D (q₀.1.1 + (q₀.2 * t) • q₀.1.2, q₀.1.2) - D q₀.1‖ :=
      intervalIntegral.integral_mono_on zero_le_one (hcont_u.intervalIntegrable 0 1)
        intervalIntegrable_const fun u hu ↦ by
          have hmem : (p, u) ∈ (K ×ˢ B) ×ˢ Icc (0 : ℝ) 1 := ⟨hp, hu⟩
          exact hq₀ hmem
    _ = _ := by simp

private lemma approx_tendsto_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y]
    {D : X × X → Y} (hgcont : Continuous D)
    {K B : Set X} (hKcomp : IsCompact K) (hB_comp : IsCompact B) (hKB_ne : (K ×ˢ B).Nonempty)
    {r : ℝ} (hr : 0 < r) (hBr : ∀ v ∈ B, ‖v‖ ≤ r) :
    Tendsto (fun t : ℝ ↦ sSup ((fun p : X × X ↦
      ∫ u in (0 : ℝ)..1, ‖D (p.1 + (u * t) • p.2, p.2) - D p‖) '' (K ×ˢ B))) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let Kplus : Set X :=
    (fun q : (X × ℝ) × X ↦ q.1.1 + q.1.2 • q.2) '' ((K ×ˢ Icc (-1 : ℝ) 1) ×ˢ B)
  have hKplus_comp : IsCompact Kplus :=
    ((hKcomp.prod isCompact_Icc).prod hB_comp).image
      (continuous_fst.fst.add (continuous_fst.snd.smul continuous_snd))
  have hunif : UniformContinuousOn D (Kplus ×ˢ B) :=
    (hKplus_comp.prod hB_comp).uniformContinuousOn_of_continuous hgcont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  refine Metric.eventually_nhds_iff_ball.mpr
    ⟨min 1 (δ / r), lt_min one_pos (div_pos hδ_pos hr), fun t ht ↦ ?_⟩
  have ht_abs : |t| < min 1 (δ / r) := by simpa [Real.dist_eq] using ht
  have ht1 : |t| < 1 := ht_abs.trans_le (min_le_left _ _)
  have htr : |t| < δ / r := ht_abs.trans_le (min_le_right _ _)
  have hnonneg : 0 ≤ sSup ((fun p : X × X ↦
      ∫ u in (0 : ℝ)..1, ‖D (p.1 + (u * t) • p.2, p.2) - D p‖) '' (K ×ˢ B)) := by
    have ⟨p₀, hp₀⟩ := hKB_ne
    exact (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _).trans
      (le_csSup (approx_bddAbove hgcont (hKcomp.prod hB_comp) hKB_ne t) (mem_image_of_mem _ hp₀))
  have hle : sSup ((fun p : X × X ↦
      ∫ u in (0 : ℝ)..1, ‖D (p.1 + (u * t) • p.2, p.2) - D p‖) '' (K ×ˢ B)) ≤ ε / 2 := by
    refine csSup_le (hKB_ne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hp1_mem : p.1 ∈ Kplus := ⟨((p.1, 0), p.2), ⟨⟨hp.1, by simp⟩, hp.2⟩, by simp⟩
    have hpu_mem : ∀ u ∈ Icc (0 : ℝ) 1, p.1 + (u * t) • p.2 ∈ Kplus := fun u hu ↦ by
      have hut : u * t ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_left (abs_nonneg t) hu.2).trans ht1.le
      exact ⟨((p.1, u * t), p.2), ⟨⟨hp.1, hut⟩, hp.2⟩, rfl⟩
    have hpoint_u : ∀ u ∈ Icc (0 : ℝ) 1,
        ‖D (p.1 + (u * t) • p.2, p.2) - D p‖ ≤ ε / 2 := fun u hu ↦ by
      rw [← dist_eq_norm]
      refine (hδ (p.1 + (u * t) • p.2, p.2) ⟨hpu_mem u hu, hp.2⟩
        p ⟨hp1_mem, hp.2⟩ ?_).le
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1]
      have hp2_norm : ‖p.2‖ ≤ r := hBr p.2 hp.2
      calc u * |t| * ‖p.2‖ ≤ 1 * |t| * r := by gcongr; exact hu.2
        _ = |t| * r := by rw [one_mul]
        _ < (δ / r) * r := by gcongr
        _ = δ := div_mul_cancel₀ _ hr.ne'
    have hcont_u : Continuous (fun u : ℝ ↦ ‖D (p.1 + (u * t) • p.2, p.2) - D p‖) :=
      ((hgcont.comp ((continuous_const.add ((continuous_id.mul continuous_const).smul
        continuous_const)).prodMk continuous_const)).sub continuous_const).norm
    calc ∫ u in (0 : ℝ)..1, ‖D (p.1 + (u * t) • p.2, p.2) - D p‖
      _ ≤ ∫ _ in (0 : ℝ)..1, (ε / 2) :=
        intervalIntegral.integral_mono_on zero_le_one (hcont_u.intervalIntegrable 0 1)
          intervalIntegrable_const hpoint_u
      _ = ε / 2 := by simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hle.trans_lt (half_lt_self hε)

/-- Let `X` be a real normed space and `Y` be a real Banach space. If `f : X → Y` is globally
`C^1_G`, `K ⊆ X` is nonempty and compact, `E ⊆ X` is a finite-dimensional subspace, and `r > 0`,
then there exists a nonnegative function `α : ℝ → ℝ` on `[-1, 1]` vanishing at `0` such that
`‖f (x + t • h) - f x - t • gateauxDeriv ℝ f x h‖ ≤ |t| * α t` uniformly for `t ∈ [-1, 1]`,
`x ∈ K`, and `h ∈ E ∩ closedBall 0 r` (and hence the `sSup` over `(x, h)` is at most
`|t| * α t`). -/
theorem IsContGateauxDiff.exists_tendsto_approx_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} (hf : IsContGateauxDiff f)
    {K : Set X} (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    {r : ℝ} (hr : 0 < r) :
    ∃ α : ℝ → ℝ,
      (∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ α t) ∧
      Tendsto α (𝓝 0) (𝓝 0) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ x ∈ K, ∀ h ∈ E, ‖h‖ ≤ r →
        ‖f (x + t • h) - f x - t • gateauxDeriv ℝ f x h‖ ≤ |t| * α t) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1,
        sSup ((fun p : X × X ↦
          ‖f (p.1 + t • p.2) - f p.1 - t • gateauxDeriv ℝ f p.1 p.2‖) ''
            (K ×ˢ ((E : Set X) ∩ closedBall 0 r))) ≤ |t| * α t) := by
  let B : Set X := (E : Set X) ∩ closedBall 0 r
  have hB_eq : B = Subtype.val '' closedBall (0 : E) r := by
    ext v
    simp only [B, mem_inter_iff, SetLike.mem_coe, mem_closedBall_zero_iff, mem_image,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hB_comp : IsCompact B := by
    rw [hB_eq]; exact (isCompact_closedBall (0 : E) r).image continuous_subtype_val
  have hB_ne : B.Nonempty := ⟨0, E.zero_mem, by simp [hr.le]⟩
  have hKB_comp : IsCompact (K ×ˢ B) := hKcomp.prod hB_comp
  have hKB_ne : (K ×ˢ B).Nonempty := hKne.prod hB_ne
  let D : X × X → Y := fun p ↦ gateauxDeriv ℝ f p.1 p.2
  have hgcont : Continuous D := by
    have hprod := (isContGateauxDiff_iff.mp hf).continuousOn_gateauxDeriv_prod
    rw [univ_prod_univ] at hprod
    exact continuousOn_univ.mp hprod
  let g : ℝ → X × X → ℝ :=
    fun t p ↦ ∫ u in (0 : ℝ)..1, ‖D (p.1 + (u * t) • p.2, p.2) - D p‖
  let α : ℝ → ℝ := fun t ↦ sSup (g t '' (K ×ˢ B))
  have hα_nonneg : ∀ t : ℝ, 0 ≤ α t := fun t ↦ by
    have ⟨p₀, hp₀⟩ := hKB_ne
    exact (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _).trans
      (le_csSup (approx_bddAbove hgcont hKB_comp hKB_ne t) (mem_image_of_mem _ hp₀))
  have hpoint : ∀ t : ℝ, ∀ p ∈ K ×ˢ B,
      ‖f (p.1 + t • p.2) - f p.1 - t • D p‖ ≤ |t| * α t := fun t p hp ↦ by
    have hcont_u : Continuous (fun u : ℝ ↦ D (p.1 + (u * t) • p.2, p.2)) :=
      hgcont.comp ((continuous_const.add ((continuous_id.mul continuous_const).smul
        continuous_const)).prodMk continuous_const)
    have hsub : f (p.1 + t • p.2) - f p.1 - t • D p =
        t • ∫ u in (0 : ℝ)..1, (D (p.1 + (u * t) • p.2, p.2) - D p) := by
      rw [hf.intervalIntegral_eq p.1 p.2 t,
        intervalIntegral.integral_sub (hcont_u.intervalIntegrable 0 1) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul, smul_sub]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
        (le_csSup (approx_bddAbove hgcont hKB_comp hKB_ne t) (mem_image_of_mem _ hp)))
      (abs_nonneg t)
  refine ⟨α, fun t _ ↦ hα_nonneg t,
    approx_tendsto_zero hgcont hKcomp hB_comp hKB_ne hr
      (fun _ hv ↦ mem_closedBall_zero_iff.mp hv.2),
    fun t _ x hx h hhE hhr ↦ hpoint t (x, h) ⟨hx, hhE, mem_closedBall_zero_iff.mpr hhr⟩,
    fun t _ ↦ csSup_le (hKB_ne.image _) fun _ ⟨p, hp, heq⟩ ↦ heq ▸ hpoint t p hp⟩

end Approx

/-! ### Lemma 2.2: Ekeland-type zero-attainment lemma (`lem:mu`) -/

section MuLemma

/-- Let `X` be a complete normed additive commutative group and `μ : X → ℝ≥0∞` be a lower
semicontinuous functional. Suppose `r > 0` is such that whenever `0 < μ x < ⊤` there exists `y`
with `μ y < μ x - ENNReal.ofReal (r * ‖y - x‖)`. Then for every `x` with `μ x < ⊤`, there exists
`y` such that `μ y = 0` and `ENNReal.ofReal (r * ‖y - x‖) ≤ μ x`. -/
theorem exists_eq_zero_of_lowerSemicontinuous
    {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {μ : X → ℝ≥0∞} (hμ : LowerSemicontinuous μ) {r : ℝ} (hr : 0 < r)
    (hdec : ∀ x, 0 < μ x → μ x < ⊤ →
      ∃ y, μ y < μ x - ENNReal.ofReal (r * ‖y - x‖))
    {x : X} (hx : μ x < ⊤) :
    ∃ y, μ y = 0 ∧ ENNReal.ofReal (r * ‖y - x‖) ≤ μ x := by
  let S : Set X := {z : X | μ z + ENNReal.ofReal (r * ‖z - x‖) ≤ μ x}
  have hxS : x ∈ S := by simp [S]
  have hS_lsc : LowerSemicontinuous (fun z : X ↦ μ z + ENNReal.ofReal (r * ‖z - x‖)) :=
    hμ.add (ENNReal.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.sub continuous_const).norm)).lowerSemicontinuous
  have hS_closed : IsClosed S := hS_lsc.isClosed_preimage (μ x)
  let φ : S → ℝ := fun z ↦ (μ z).toReal
  have hφ_lsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    rcases lt_or_ge c 0 with hc | hc
    · have hempty : φ ⁻¹' Iic c = ∅ := by
        ext z
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact hc.trans_le ENNReal.toReal_nonneg
      rw [hempty]; exact isClosed_empty
    · have heq : φ ⁻¹' Iic c = Subtype.val ⁻¹' {z : X | μ z ≤ ENNReal.ofReal c} := by
        ext ⟨z, hz⟩
        have hz_lt : μ z < ⊤ := (le_self_add.trans hz).trans_lt hx
        simp only [φ, mem_preimage, mem_Iic, mem_ofPred_eq]
        exact ⟨fun h ↦ ENNReal.ofReal_toReal hz_lt.ne ▸ ENNReal.ofReal_le_ofReal h,
          fun h ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
            (ENNReal.toReal_ofReal hc)⟩
      rw [heq]
      exact (hμ.isClosed_preimage (ENNReal.ofReal c)).preimage continuous_subtype_val
  have hφ_bdd : BddBelow (range φ) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact ENNReal.toReal_nonneg⟩
  obtain ⟨⟨y, hyS⟩, _, hy_strict⟩ :=
    @LowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist S _
      hS_closed.completeSpace_coe φ hφ_lsc hφ_bdd r hr ⟨x, hxS⟩
  have hy_lt : μ y < ⊤ := (le_self_add.trans hyS).trans_lt hx
  have hy_zero : μ y = 0 := by
    by_contra hne
    obtain ⟨w, hw⟩ := hdec y (pos_iff_ne_zero.mpr hne) hy_lt
    have hwy_fin : ENNReal.ofReal (r * ‖w - y‖) < ⊤ := ENNReal.ofReal_lt_top
    have hw_add : μ w + ENNReal.ofReal (r * ‖w - y‖) < μ y := by
      have hpos_sub : 0 < μ y - ENNReal.ofReal (r * ‖w - y‖) := bot_le.trans_lt hw
      have hle : ENNReal.ofReal (r * ‖w - y‖) ≤ μ y := by
        by_contra hnot
        rw [not_le] at hnot
        rw [tsub_eq_zero_of_le hnot.le] at hpos_sub
        exact lt_irrefl 0 hpos_sub
      calc μ w + ENNReal.ofReal (r * ‖w - y‖)
        _ < (μ y - ENNReal.ofReal (r * ‖w - y‖)) + ENNReal.ofReal (r * ‖w - y‖) :=
          ENNReal.add_lt_add_right hwy_fin.ne hw
        _ = μ y := tsub_add_cancel_of_le hle
    have htri : ENNReal.ofReal (r * ‖w - x‖) ≤
        ENNReal.ofReal (r * ‖w - y‖) + ENNReal.ofReal (r * ‖y - x‖) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hr.le (norm_nonneg _))
        (mul_nonneg hr.le (norm_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub w y x) hr.le
    have hwS : w ∈ S := by
      change μ w + ENNReal.ofReal (r * ‖w - x‖) ≤ μ x
      calc μ w + ENNReal.ofReal (r * ‖w - x‖)
        _ ≤ μ w + (ENNReal.ofReal (r * ‖w - y‖) + ENNReal.ofReal (r * ‖y - x‖)) := by
          gcongr
        _ = (μ w + ENNReal.ofReal (r * ‖w - y‖)) + ENNReal.ofReal (r * ‖y - x‖) := by
          rw [add_assoc]
        _ ≤ μ y + ENNReal.ofReal (r * ‖y - x‖) := by gcongr
        _ ≤ μ x := hyS
    have hne_wy : (⟨w, hwS⟩ : S) ≠ ⟨y, hyS⟩ := fun heq ↦ by
      have hwy : w = y := congrArg Subtype.val heq
      rw [hwy, sub_self, norm_zero, mul_zero, ENNReal.ofReal_zero, tsub_zero] at hw
      exact lt_irrefl _ hw
    have hlt_real :
        φ ⟨w, hwS⟩ + r * dist (⟨w, hwS⟩ : S) ⟨y, hyS⟩ < φ ⟨y, hyS⟩ := by
      have hw_lt : μ w < ⊤ := (le_self_add.trans hw_add.le).trans_lt hy_lt
      have htoReal := ENNReal.toReal_strict_mono hy_lt.ne hw_add
      rw [ENNReal.toReal_add hw_lt.ne hwy_fin.ne,
        ENNReal.toReal_ofReal (mul_nonneg hr.le (norm_nonneg _))] at htoReal
      simpa [φ, Subtype.dist_eq, dist_eq_norm] using htoReal
    exact not_lt.mpr (hy_strict ⟨w, hwS⟩ hne_wy).le hlt_real
  exact ⟨y, hy_zero, le_add_self.trans hyS⟩

end MuLemma

end Papers.arxiv_2611_22939
