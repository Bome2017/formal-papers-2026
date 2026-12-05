module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import Papers.arxiv_2609_37584.BoundedCorrector
public import Papers.arxiv_2609_37584.HalfSpace

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Sobolev.Trace.Extension
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bounded-Domain Mixed Dirichlet--Neumann Subspace, Image Representation, and Erratum 2

This module establishes the mixed Dirichlet--Neumann Sobolev subspace on half-bounded domains
`Ω = O ∩ ℝ²₊`, the repaired method-of-images representation for `displacementUpdate`, the repaired
reduced-energy identities `\eqref{eq:quadcorr2}` and `\eqref{eq:enboundneumann}`, and the
Section 6.2 Erratum 2 compiling counterexample for Heiner Olbermann and Hidde Schönberger,
*Formation of shear bands through discrete localized plastic increments*, `arXiv:2609.37584v1`
(2026-09-29), Section 6.2 (lines 1763--1795), under standard Lean axioms.

## Main declarations

* `BoundedDomains.halfBoundedOpen`, `BoundedDomains.mem_omegaDelta_halfBoundedOpen_iff`,
  `BoundedDomains.infDist_frontier_ball`.
* `BoundedDomains.halfBoundedNeumannSubmodule`, `BoundedDomains.evenReflect`,
  `BoundedDomains.isClosed_halfBoundedNeumannSubmodule`,
  `BoundedDomains.poincare_halfBoundedNeumannSubmodule`,
  `BoundedDomains.halfBoundedNeumannSubmodule_eq_closure_testFunctions`,
  `BoundedDomains.halfBoundedNeumannSubmodule_le_mixedLipschitz`,
  `BoundedDomains.halfBoundedNeumann`.
* `BoundedDomains.antiPlaneDisplacement_halfBoundedNeumann_linearShearW1p_zero`,
  `BoundedDomains.displacementUpdate_halfBoundedNeumann_eq`, `BoundedDomains.neumannUpdateGrad`,
  `BoundedDomains.harmonicUpdateGrad_halfBoundedNeumann_eq`.
* `BoundedDomains.antiPlaneJ0_halfBoundedNeumann_eq`,
  `BoundedDomains.antiPlaneJ0_halfBoundedNeumann_bounds`,
  `BoundedDomains.erratum2_boundedNeumann_counterexample`.

## Source correspondence

Corresponds to `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, 2026-09-29), Section 6.2
(lines 1763--1795): mixed subspace on `Ω = O ∩ ℝ²₊` (`halfBoundedOpen`, `halfBoundedNeumann`),
repaired method-of-images update (`displacementUpdate_halfBoundedNeumann_eq`, `neumannUpdateGrad`),
repaired `\eqref{eq:quadcorr2}` (`antiPlaneJ0_halfBoundedNeumann_eq`), and repaired
`\eqref{eq:enboundneumann}` (`antiPlaneJ0_halfBoundedNeumann_bounds`).

## Formalization notes

In Section 6.2 (`OlbermannSchonberger26.tex`, lines 1775--1794), the preprint carries forward the
Section 5 unreflected image ansatz (`ν` instead of `R ν = (-ν₁, ν₂)`), producing a spurious
`+(δ² / (8 y₁²)) (ν₁² - ν₂²)` term in `\eqref{eq:quadcorr2}` and `\eqref{eq:enboundneumann}`.
The true mixed-Neumann displacement update reflects the shear direction (`R ν`), giving
`-δ² / (8 y₁²)` uniformly for all unit `ν`; `erratum2_boundedNeumann_counterexample` exhibits a
doubly symmetric ball `O = B_{10}(0)` where the true reduced energy at `y = e₁`, `ν = e₁`, `δ = 1`
is strictly below the literal `\eqref{eq:enboundneumann}` lower bound.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_37584.BoundedDomains

open Papers.arxiv_2609_37584.AntiPlaneShear
open Papers.arxiv_2609_37584.ShearBand.FullSpace
open Papers.arxiv_2609_37584.ShearBand.HalfSpace
open TauCeti TauCeti.PDE

/-! ### 1. Half-bounded domain `Ω = O ∩ ℝ²₊` and mixed Dirichlet--Neumann subspace -/

section MixedSubspace

/-- The half-bounded open planar domain `Ω = O ∩ ℝ²₊`. -/
@[expose] def halfBoundedOpen (O : Opens Plane) : Opens Plane :=
  ⟨(O : Set Plane) ∩ (halfSpaceOpen : Set Plane), O.isOpen.inter halfSpaceOpen.isOpen⟩

/-- Membership characterization for `halfBoundedOpen O`. -/
theorem mem_halfBoundedOpen_iff {O : Opens Plane} {x : Plane} :
    x ∈ (halfBoundedOpen O : Set Plane) ↔ x ∈ (O : Set Plane) ∧ 0 < x 0 :=
  Iff.rfl

/-- `halfBoundedOpen O` is contained in `O`. -/
theorem halfBoundedOpen_le (O : Opens Plane) : halfBoundedOpen O ≤ O :=
  Set.inter_subset_left

/-- `halfBoundedOpen O` is contained in `halfSpaceOpen`. -/
theorem halfBoundedOpen_le_halfSpace (O : Opens Plane) : halfBoundedOpen O ≤ halfSpaceOpen :=
  Set.inter_subset_right

/-- If `O` is bounded, then `halfBoundedOpen O` is bounded. -/
theorem isBounded_halfBoundedOpen {O : Opens Plane} (hO : Bornology.IsBounded (O : Set Plane)) :
    Bornology.IsBounded (halfBoundedOpen O : Set Plane) :=
  hO.subset (halfBoundedOpen_le O)

/-- Any point `y ∈ omegaDelta (halfBoundedOpen O) δ` satisfies `δ ≤ y 0`. -/
theorem le_fst_of_mem_omegaDelta_halfBoundedOpen {O : Opens Plane} {δ : ℝ} {y : Plane}
    (hy : y ∈ omegaDelta (halfBoundedOpen O) δ) : δ ≤ y 0 := by
  by_contra hlt
  push Not at hlt
  have hy0 : 0 < y 0 := (mem_halfBoundedOpen_iff.mp hy.1).2
  let z : Plane := !₂[0, y 1]
  have hz_ball : z ∈ ball y δ := by
    rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [z, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_sub, sub_self, Real.norm_eq_abs, abs_neg, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs, abs_of_pos hy0]
    exact hlt
  have hz_mem : z ∈ (halfBoundedOpen O : Set Plane) := ball_subset_of_mem_omegaDelta hy hz_ball
  have hz0 : 0 < z 0 := (mem_halfBoundedOpen_iff.mp hz_mem).2
  simp [z] at hz0

private lemma frontier_nonempty_of_isBounded {U : Opens Plane}
    (hU : Bornology.IsBounded (U : Set Plane)) {x : Plane} (hx : x ∈ (U : Set Plane)) :
    (frontier (U : Set Plane)).Nonempty := by
  refine nonempty_frontier_iff.mpr ⟨⟨x, hx⟩, fun huniv ↦ ?_⟩
  obtain ⟨R, hR⟩ := (huniv ▸ hU).subset_ball (0 : Plane)
  have hz : ((|R| + 1) • e₁) ∈ ball (0 : Plane) R := hR (mem_univ _)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), norm_e₁, mul_one] at hz
  linarith [le_abs_self R]

/-- On a bounded open set `O`, an interior point `x ∈ halfBoundedOpen O` lies in
`omegaDelta (halfBoundedOpen O) δ` if and only if `δ ≤ x 0` and `δ ≤ dist(x, ∂O)`. -/
theorem mem_omegaDelta_halfBoundedOpen_iff {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane)) {δ : ℝ} {x : Plane}
    (hx : x ∈ (halfBoundedOpen O : Set Plane)) :
    x ∈ omegaDelta (halfBoundedOpen O) δ ↔
      δ ≤ x 0 ∧ δ ≤ Metric.infDist x (frontier (O : Set Plane)) := by
  constructor
  · intro h
    refine ⟨le_fst_of_mem_omegaDelta_halfBoundedOpen h, ?_⟩
    have hball : ball x δ ⊆ (O : Set Plane) :=
      (ball_subset_of_mem_omegaDelta h).trans (halfBoundedOpen_le O)
    rw [Metric.le_infDist (frontier_nonempty_of_isBounded hO hx.1)]
    intro z hz
    have hz_not : z ∉ (O : Set Plane) := by simpa [O.isOpen.interior_eq] using hz.2
    by_contra hlt
    push Not at hlt
    rw [dist_comm] at hlt
    exact hz_not (hball (mem_ball.mpr hlt))
  · rintro ⟨hx0, hdist⟩
    refine ⟨hx, ?_⟩
    have hball_O : ball x δ ⊆ (O : Set Plane) := ball_subset_of_mem_omegaDelta ⟨hx.1, hdist⟩
    have hball_H : ball x δ ⊆ (halfSpaceOpen : Set Plane) := ball_subset_halfSpaceOpen_of_le hx0
    have hball : ball x δ ⊆ (halfBoundedOpen O : Set Plane) := subset_inter hball_O hball_H
    rw [Metric.le_infDist (frontier_nonempty_of_isBounded (isBounded_halfBoundedOpen hO) hx)]
    intro z hz
    have hz_not : z ∉ (halfBoundedOpen O : Set Plane) := by
      simpa [(halfBoundedOpen O).isOpen.interior_eq] using hz.2
    by_contra hlt
    push Not at hlt
    rw [dist_comm] at hlt
    exact hz_not (hball (mem_ball.mpr hlt))

/-- Distance from an interior point `x ∈ ball 0 R` (`0 < R`) to `frontier (ball 0 R)` equals
`R - ‖x‖`. -/
theorem infDist_frontier_ball {R : ℝ} (hR : 0 < R) {x : Plane} (hx : ‖x‖ < R) :
    Metric.infDist x (frontier (ball (0 : Plane) R)) = R - ‖x‖ := by
  rw [frontier_ball (0 : Plane) hR.ne']
  have hRe₁ : R • e₁ ∈ sphere (0 : Plane) R := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR.le, norm_e₁, mul_one]
  apply le_antisymm
  · by_cases hx0 : x = 0
    · subst hx0; rw [norm_zero, sub_zero]
      exact (Metric.infDist_le_dist_of_mem hRe₁).trans_eq (by
        rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hR.le, norm_e₁, mul_one])
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hz : (R / ‖x‖) • x ∈ sphere (0 : Plane) R := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hxn.ne']
      refine (Metric.infDist_le_dist_of_mem hz).trans_eq ?_
      rw [dist_comm, dist_eq_norm, show (R / ‖x‖) • x - x = (R / ‖x‖ - 1) • x by module,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((one_le_div hxn).mpr hx.le)),
        sub_mul, div_mul_cancel₀ _ hxn.ne', one_mul]
  · rw [Metric.le_infDist ⟨R • e₁, hRe₁⟩]
    intro z hz; rw [mem_sphere_zero_iff_norm] at hz
    rw [dist_comm, dist_eq_norm, ← hz]; exact norm_sub_norm_le z x

/-- The mixed Dirichlet--Neumann Sobolev subspace on `Ω = halfBoundedOpen O`, defined as the
restriction of `W^{1,2}_0(O)` to `Ω`. -/
def halfBoundedNeumannSubmodule (O : Opens Plane) :
    Submodule ℝ (W1p volume (halfBoundedOpen O) 2) :=
  LinearMap.range ((W1p.restrictL (halfBoundedOpen_le O)).toLinearMap.comp
    (w1p0Submodule volume O 2).toSubmodule.subtype)

/-- Membership characterization for `halfBoundedNeumannSubmodule O`. -/
theorem mem_halfBoundedNeumannSubmodule_iff {O : Opens Plane}
    {u : W1p volume (halfBoundedOpen O) 2} :
    u ∈ halfBoundedNeumannSubmodule O ↔
      ∃ U ∈ w1p0Submodule volume O 2, W1p.restrictL (halfBoundedOpen_le O) U = u := by
  constructor
  · rintro ⟨⟨U, hU⟩, h⟩; exact ⟨U, hU, h⟩
  · rintro ⟨U, hU, h⟩; exact ⟨⟨U, hU⟩, h⟩

private lemma volume_x0_eq_zero : (volume : Measure Plane) { x : Plane | x 0 = 0 } = 0 := by
  have hpre : { p : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp p).1 = 0 } =
      planeProdEquiv ⁻¹' { x : Plane | x 0 = 0 } := by
    ext p; exact Iff.rfl
  have hm : MeasurableSet ({ x : Plane | x 0 = 0 } : Set Plane) := by
    change MeasurableSet ((fun x : Plane ↦ x 0) ⁻¹' {0})
    exact (PiLp.continuous_apply 2 _ 0).measurable (measurableSet_singleton 0)
  rw [← planeProdEquiv.measurePreserving.measure_preimage hm.nullMeasurableSet, ← hpre]
  exact MeasureTheory.Measure.addHaar_setOf_fst_eq (E := ℝ)
    (volume : Measure (WithLp 2 (ℝ × ℝ))) 0

private lemma planeProdEquiv_preimage_halfSpace :
    (TauCeti.normalHalfSpace (E := ℝ) 0 : Set (WithLp 2 (ℝ × ℝ))) =
      planeProdEquiv.toAffineIsometryEquiv ⁻¹' (halfSpaceOpen : Set Plane) := by
  ext p; exact (planeProdEquiv_mem_halfSpaceOpen_iff p).symm

private lemma planeProdEquiv_symm_preimage_top :
    ((⊤ : Opens Plane) : Set Plane) =
      planeProdEquiv.toAffineIsometryEquiv.symm ⁻¹'
        ((⊤ : Opens (WithLp 2 (ℝ × ℝ))) : Set (WithLp 2 (ℝ × ℝ))) := by
  ext x; simp

private def planeEvenReflectL :
    W1p (volume : Measure Plane) halfSpaceOpen 2 →L[ℝ] W1p (volume : Measure Plane) ⊤ 2 :=
  (W1p.compAffineIsometryEquivL planeProdEquiv.toAffineIsometryEquiv.symm
      planeProdEquiv_symm_preimage_top).comp
    ((W1p.extendByReflectionL 0).comp
      (W1p.compAffineIsometryEquivL planeProdEquiv.toAffineIsometryEquiv
        planeProdEquiv_preimage_halfSpace))

private lemma value_planeEvenReflectL_ae (w : W1p (volume : Measure Plane) halfSpaceOpen 2) :
    (W1p.value (planeEvenReflectL w) : Plane → ℝ) =ᵐ[volume] fun x ↦
      (halfSpaceOpen : Set Plane).indicator (W1p.value w : Plane → ℝ) x +
        (halfSpaceOpen : Set Plane).indicator (W1p.value w : Plane → ℝ) (reflX₁ x) := by
  let eAff := planeProdEquiv.toAffineIsometryEquiv
  let u := W1p.compAffineIsometryEquivL eAff planeProdEquiv_preimage_halfSpace w
  let U := W1p.extendByReflectionL 0 u
  have h1 := W1p.value_compAffineIsometryEquivL_ae eAff.symm planeProdEquiv_symm_preimage_top U
  simp only [Opens.coe_top, Measure.restrict_univ] at h1
  have h2 := planeProdEquiv.symm.measurePreserving.quasiMeasurePreserving.ae
    (W1p.value_extendByReflectionL_ae 0 u)
  have h3 : (fun x : Plane ↦
        (TauCeti.normalHalfSpace (E := ℝ) 0 : Set _).indicator
          (W1p.value u : WithLp 2 (ℝ × ℝ) → ℝ) (planeProdEquiv.symm x)) =ᵐ[volume]
      (halfSpaceOpen : Set Plane).indicator (W1p.value w : Plane → ℝ) := by
    have hu := (ae_restrict_iff' (TauCeti.normalHalfSpace (E := ℝ) 0).isOpen.measurableSet).mp
      (show ∀ᵐ x ∂_, _ from
        W1p.value_compAffineIsometryEquivL_ae eAff planeProdEquiv_preimage_halfSpace w)
    filter_upwards [planeProdEquiv.symm.measurePreserving.quasiMeasurePreserving.ae hu] with x hx
    by_cases hxH : x ∈ (halfSpaceOpen : Set Plane)
    · have hpH : planeProdEquiv.symm x ∈
          (TauCeti.normalHalfSpace (E := ℝ) 0 : Set (WithLp 2 (ℝ × ℝ))) := by
        simpa using (planeProdEquiv_mem_halfSpaceOpen_iff (planeProdEquiv.symm x)).mp
          (by simpa using hxH)
      rw [indicator_of_mem hpH, indicator_of_mem hxH, hx hpH]
      simp [eAff]
    · have hpH : planeProdEquiv.symm x ∉
          (TauCeti.normalHalfSpace (E := ℝ) 0 : Set (WithLp 2 (ℝ × ℝ))) := fun hm ↦
        hxH (by simpa using (planeProdEquiv_mem_halfSpaceOpen_iff (planeProdEquiv.symm x)).mpr hm)
      rw [indicator_of_notMem hpH, indicator_of_notMem hxH]
  filter_upwards [h1, h2, h3, reflX₁.measurePreserving.quasiMeasurePreserving.ae h3]
    with x hx1 hx2 hx3 hx4
  have hsymm_refl : TauCeti.normalReflection ℝ 0 (planeProdEquiv.symm x) =
      planeProdEquiv.symm (reflX₁ x) := by
    apply planeProdEquiv.injective
    rw [planeProdEquiv_normalReflection_zero, planeProdEquiv.apply_symm_apply,
      planeProdEquiv.apply_symm_apply]
  change W1p.value (W1p.compAffineIsometryEquivL eAff.symm planeProdEquiv_symm_preimage_top U) x = _
  rw [hx1, show (eAff.symm x : WithLp 2 (ℝ × ℝ)) = planeProdEquiv.symm x from rfl, hx2,
    hsymm_refl]
  exact congrArg₂ (· + ·) hx3 hx4

private lemma gradient_planeEvenReflectL_ae (w : W1p (volume : Measure Plane) halfSpaceOpen 2) :
    (W1p.gradient (planeEvenReflectL w) : Plane → Plane) =ᵐ[volume] fun x ↦
      (halfSpaceOpen : Set Plane).indicator (W1p.gradient w : Plane → Plane) x +
        reflX₁ ((halfSpaceOpen : Set Plane).indicator (W1p.gradient w : Plane → Plane)
          (reflX₁ x)) := by
  let eAff := planeProdEquiv.toAffineIsometryEquiv
  let u := W1p.compAffineIsometryEquivL eAff planeProdEquiv_preimage_halfSpace w
  let U := W1p.extendByReflectionL 0 u
  have h1 := W1p.gradient_compAffineIsometryEquivL_ae eAff.symm planeProdEquiv_symm_preimage_top U
  simp only [Opens.coe_top, Measure.restrict_univ] at h1
  have h2 := planeProdEquiv.symm.measurePreserving.quasiMeasurePreserving.ae
    (W1p.gradient_extendByReflectionL_ae 0 u)
  have h3 : (fun x : Plane ↦ planeProdEquiv
        ((TauCeti.normalHalfSpace (E := ℝ) 0 : Set _).indicator
          (W1p.gradient u : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ))
          (planeProdEquiv.symm x))) =ᵐ[volume]
      (halfSpaceOpen : Set Plane).indicator (W1p.gradient w : Plane → Plane) := by
    have hu := (ae_restrict_iff' (TauCeti.normalHalfSpace (E := ℝ) 0).isOpen.measurableSet).mp
      (show ∀ᵐ x ∂_, _ from
        W1p.gradient_compAffineIsometryEquivL_ae eAff planeProdEquiv_preimage_halfSpace w)
    filter_upwards [planeProdEquiv.symm.measurePreserving.quasiMeasurePreserving.ae hu] with x hx
    by_cases hxH : x ∈ (halfSpaceOpen : Set Plane)
    · have hpH : planeProdEquiv.symm x ∈
          (TauCeti.normalHalfSpace (E := ℝ) 0 : Set (WithLp 2 (ℝ × ℝ))) := by
        simpa using (planeProdEquiv_mem_halfSpaceOpen_iff (planeProdEquiv.symm x)).mp
          (by simpa using hxH)
      rw [indicator_of_mem hpH, indicator_of_mem hxH, hx hpH]
      simp [eAff]
    · have hpH : planeProdEquiv.symm x ∉
          (TauCeti.normalHalfSpace (E := ℝ) 0 : Set (WithLp 2 (ℝ × ℝ))) := fun hm ↦
        hxH (by simpa using (planeProdEquiv_mem_halfSpaceOpen_iff (planeProdEquiv.symm x)).mpr hm)
      rw [indicator_of_notMem hpH, indicator_of_notMem hxH, map_zero]
  filter_upwards [h1, h2, h3, reflX₁.measurePreserving.quasiMeasurePreserving.ae h3]
    with x hx1 hx2 hx3 hx4
  have hsymm_refl : TauCeti.normalReflection ℝ 0 (planeProdEquiv.symm x) =
      planeProdEquiv.symm (reflX₁ x) := by
    apply planeProdEquiv.injective
    rw [planeProdEquiv_normalReflection_zero, planeProdEquiv.apply_symm_apply,
      planeProdEquiv.apply_symm_apply]
  have hlins : (eAff.symm.linearIsometryEquiv.symm : WithLp 2 (ℝ × ℝ) → Plane) =
      planeProdEquiv := rfl
  change W1p.gradient
      (W1p.compAffineIsometryEquivL eAff.symm planeProdEquiv_symm_preimage_top U) x = _
  rw [hx1, hlins, show (eAff.symm x : WithLp 2 (ℝ × ℝ)) = planeProdEquiv.symm x from rfl, hx2,
    map_add, planeProdEquiv_normalLinearReflection, hsymm_refl]
  exact congrArg₂ (· + reflX₁ ·) hx3 hx4

private def evenReflectTopFromW1p0 (O : Opens Plane) (U : W1p0 (volume : Measure Plane) O 2) :
    W1p (volume : Measure Plane) ⊤ 2 :=
  planeEvenReflectL (W1p.restrictL (le_top : halfSpaceOpen ≤ ⊤)
    (W1p0.extendByZeroL (le_top : O ≤ ⊤) U : W1p volume ⊤ 2))

private def evenReflectFromW1p0 (O : Opens Plane) (U : W1p0 (volume : Measure Plane) O 2) :
    W1p (volume : Measure Plane) O 2 :=
  W1p.restrictL (le_top : O ≤ ⊤) (evenReflectTopFromW1p0 O U)

private lemma continuous_evenReflectFromW1p0 (O : Opens Plane) :
    Continuous (evenReflectFromW1p0 O) :=
  (W1p.restrictL (le_top : O ≤ ⊤)).continuous.comp <| planeEvenReflectL.continuous.comp <|
    (W1p.restrictL (le_top : halfSpaceOpen ≤ ⊤)).continuous.comp <|
      continuous_subtype_val.comp (W1p0.extendByZeroL (le_top : O ≤ ⊤)).continuous

private lemma evenReflectFromW1p0_sub (O : Opens Plane)
    (U₁ U₂ : W1p0 (volume : Measure Plane) O 2) :
    evenReflectFromW1p0 O (U₁ - U₂) = evenReflectFromW1p0 O U₁ - evenReflectFromW1p0 O U₂ := by
  simp only [evenReflectFromW1p0, evenReflectTopFromW1p0, map_sub, AddSubgroupClass.coe_sub]

private lemma indicator_restrict_halfSpace_value_ae (O : Opens Plane)
    (U : W1p0 (volume : Measure Plane) O 2) :
    (halfSpaceOpen : Set Plane).indicator
        (W1p.value (W1p.restrictL (le_top : halfSpaceOpen ≤ ⊤)
          (W1p0.extendByZeroL (le_top : O ≤ ⊤) U : W1p volume ⊤ 2)) : Plane → ℝ) =ᵐ[volume]
      (halfBoundedOpen O : Set Plane).indicator
        (W1p.value (W1p.restrictL (halfBoundedOpen_le O) (U : W1p volume O 2)) : Plane → ℝ) := by
  let Utop : W1p (volume : Measure Plane) ⊤ 2 := W1p0.extendByZeroL (le_top : O ≤ ⊤) U
  have hUtop_val : (W1p.value Utop : Plane → ℝ) =ᵐ[volume]
      (O : Set Plane).indicator (W1p.value (U : W1p volume O 2) : Plane → ℝ) := by
    rw [W1p0.value_extendByZeroL]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ ℝ O.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : O ≤ ⊤)) (W1p.value (U : W1p volume O 2))
  have hresH := (ae_restrict_iff' halfSpaceOpen.isOpen.measurableSet).mp
    (W1p.value_restrictL_ae (le_top : halfSpaceOpen ≤ ⊤) Utop)
  have hresΩ := (ae_restrict_iff' (halfBoundedOpen O).isOpen.measurableSet).mp
    (W1p.value_restrictL_ae (halfBoundedOpen_le O) (U : W1p volume O 2))
  filter_upwards [hUtop_val, hresH, hresΩ] with x h1 h2 h3
  by_cases hxH : x ∈ (halfSpaceOpen : Set Plane)
  · rw [indicator_of_mem hxH, h2 hxH, h1]
    by_cases hxO : x ∈ (O : Set Plane)
    · have hxΩ : x ∈ (halfBoundedOpen O : Set Plane) := ⟨hxO, hxH⟩
      rw [indicator_of_mem hxO, indicator_of_mem hxΩ, h3 hxΩ]
    · have hxΩ : x ∉ (halfBoundedOpen O : Set Plane) := fun h ↦ hxO h.1
      rw [indicator_of_notMem hxO, indicator_of_notMem hxΩ]
  · have hxΩ : x ∉ (halfBoundedOpen O : Set Plane) := fun h ↦ hxH h.2
    rw [indicator_of_notMem hxH, indicator_of_notMem hxΩ]

private lemma indicator_restrict_halfSpace_gradient_ae (O : Opens Plane)
    (U : W1p0 (volume : Measure Plane) O 2) :
    (halfSpaceOpen : Set Plane).indicator
        (W1p.gradient (W1p.restrictL (le_top : halfSpaceOpen ≤ ⊤)
          (W1p0.extendByZeroL (le_top : O ≤ ⊤) U : W1p volume ⊤ 2)) : Plane → Plane) =ᵐ[volume]
      (halfBoundedOpen O : Set Plane).indicator
        (W1p.gradient (W1p.restrictL (halfBoundedOpen_le O) (U : W1p volume O 2)) :
          Plane → Plane) := by
  let Utop : W1p (volume : Measure Plane) ⊤ 2 := W1p0.extendByZeroL (le_top : O ≤ ⊤) U
  have hUtop_grad : (W1p.gradient Utop : Plane → Plane) =ᵐ[volume]
      (O : Set Plane).indicator (W1p.gradient (U : W1p volume O 2) : Plane → Plane) := by
    rw [W1p0.gradient_extendByZeroL]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ ℝ O.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : O ≤ ⊤)) (W1p.gradient (U : W1p volume O 2))
  have hresH := (ae_restrict_iff' halfSpaceOpen.isOpen.measurableSet).mp
    (W1p.gradient_restrictL_ae (le_top : halfSpaceOpen ≤ ⊤) Utop)
  have hresΩ := (ae_restrict_iff' (halfBoundedOpen O).isOpen.measurableSet).mp
    (W1p.gradient_restrictL_ae (halfBoundedOpen_le O) (U : W1p volume O 2))
  filter_upwards [hUtop_grad, hresH, hresΩ] with x h1 h2 h3
  by_cases hxH : x ∈ (halfSpaceOpen : Set Plane)
  · rw [indicator_of_mem hxH, h2 hxH, h1]
    by_cases hxO : x ∈ (O : Set Plane)
    · have hxΩ : x ∈ (halfBoundedOpen O : Set Plane) := ⟨hxO, hxH⟩
      rw [indicator_of_mem hxO, indicator_of_mem hxΩ, h3 hxΩ]
    · have hxΩ : x ∉ (halfBoundedOpen O : Set Plane) := fun h ↦ hxO h.1
      rw [indicator_of_notMem hxO, indicator_of_notMem hxΩ]
  · have hxΩ : x ∉ (halfBoundedOpen O : Set Plane) := fun h ↦ hxH h.2
    rw [indicator_of_notMem hxH, indicator_of_notMem hxΩ]

private lemma value_evenReflectTopFromW1p0_ae (O : Opens Plane)
    (U : W1p0 (volume : Measure Plane) O 2) :
    (W1p.value (evenReflectTopFromW1p0 O U) : Plane → ℝ) =ᵐ[volume] fun x ↦
      (halfBoundedOpen O : Set Plane).indicator
          (W1p.value (W1p.restrictL (halfBoundedOpen_le O) (U : W1p volume O 2)) : Plane → ℝ) x +
        (halfBoundedOpen O : Set Plane).indicator
          (W1p.value (W1p.restrictL (halfBoundedOpen_le O) (U : W1p volume O 2)) : Plane → ℝ)
          (reflX₁ x) := by
  have h1 := value_planeEvenReflectL_ae (W1p.restrictL (le_top : halfSpaceOpen ≤ ⊤)
    (W1p0.extendByZeroL (le_top : O ≤ ⊤) U : W1p volume ⊤ 2))
  have h2 := indicator_restrict_halfSpace_value_ae O U
  filter_upwards [h1, h2, reflX₁.measurePreserving.quasiMeasurePreserving.ae h2] with x hx1 hx2 hx3
  exact hx1.trans (congrArg₂ (· + ·) hx2 hx3)

private lemma gradient_evenReflectTopFromW1p0_ae (O : Opens Plane)
    (U : W1p0 (volume : Measure Plane) O 2) :
    (W1p.gradient (evenReflectTopFromW1p0 O U) : Plane → Plane) =ᵐ[volume] fun x ↦
      (halfBoundedOpen O : Set Plane).indicator
          (W1p.gradient (W1p.restrictL (halfBoundedOpen_le O) (U : W1p volume O 2)) :
            Plane → Plane) x +
        reflX₁ ((halfBoundedOpen O : Set Plane).indicator
          (W1p.gradient (W1p.restrictL (halfBoundedOpen_le O) (U : W1p volume O 2)) :
            Plane → Plane) (reflX₁ x)) := by
  have h1 := gradient_planeEvenReflectL_ae (W1p.restrictL (le_top : halfSpaceOpen ≤ ⊤)
    (W1p0.extendByZeroL (le_top : O ≤ ⊤) U : W1p volume ⊤ 2))
  have h2 := indicator_restrict_halfSpace_gradient_ae O U
  filter_upwards [h1, h2, reflX₁.measurePreserving.quasiMeasurePreserving.ae h2] with x hx1 hx2 hx3
  exact hx1.trans (congrArg₂ (· + reflX₁ ·) hx2 hx3)

private lemma setIntegral_O_eq_two_mul_halfBounded {O : Opens Plane}
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane)) {g : Plane → ℝ}
    (hg : IntegrableOn g (O : Set Plane) volume)
    (heven : ∀ x ∈ (O : Set Plane), g (reflX₁ x) = g x) :
    ∫ x in (O : Set Plane), g x = 2 * ∫ x in (halfBoundedOpen O : Set Plane), g x := by
  let Ω := (halfBoundedOpen O : Set Plane)
  let Ωneg : Set Plane := reflX₁ ⁻¹' Ω
  have hΩneg_meas : MeasurableSet Ωneg :=
    (halfBoundedOpen O).isOpen.measurableSet.preimage reflX₁.continuous.measurable
  have hΩneg_sub : Ωneg ⊆ (O : Set Plane) := fun x hx ↦ by
    have h1 : reflX₁ x ∈ (O : Set Plane) := hx.1; rw [← hO₁]; exact h1
  have hdisj : Disjoint Ω Ωneg := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hpos : 0 < x 0 := hx1.2
    have hneg : 0 < -x 0 := by
      have h := mem_halfSpaceOpen_iff.mp hx2.2; rwa [reflX₁_apply_zero] at h
    linarith
  have hunion_ae : (Ω ∪ Ωneg : Set Plane) =ᵐ[volume] (O : Set Plane) := by
    rw [ae_eq_set]
    have h1 : (Ω ∪ Ωneg) \ (O : Set Plane) = ∅ :=
      Set.sdiff_eq_empty.mpr (union_subset (halfBoundedOpen_le O) hΩneg_sub)
    have h2 : (O : Set Plane) \ (Ω ∪ Ωneg) ⊆ { x : Plane | x 0 = 0 } := by
      intro x ⟨hxO, hnot⟩
      simp only [mem_union, not_or] at hnot
      have hle : x 0 ≤ 0 := by
        by_contra hpos; push Not at hpos; exact hnot.1 ⟨hxO, hpos⟩
      have hge : 0 ≤ x 0 := by
        by_contra hneg; push Not at hneg
        have hRxO : reflX₁ x ∈ (O : Set Plane) := by rw [← hO₁]; simpa using hxO
        exact hnot.2 ⟨hRxO, by rw [mem_halfSpaceOpen_iff, reflX₁_apply_zero]; linarith⟩
      exact le_antisymm hle hge
    rw [h1, measure_empty]
    exact ⟨rfl, le_antisymm ((measure_mono h2).trans_eq volume_x0_eq_zero) bot_le⟩
  have hneg_eq : ∫ x in Ωneg, g x = ∫ x in Ω, g x := by
    rw [setIntegral_congr_fun hΩneg_meas fun x hx ↦ (heven x (hΩneg_sub hx)).symm]
    exact reflX₁.measurePreserving.setIntegral_preimage_emb
      reflX₁.toHomeomorph.measurableEmbedding g Ω
  rw [← setIntegral_congr_set hunion_ae,
    setIntegral_union hdisj hΩneg_meas (hg.mono_set (halfBoundedOpen_le O))
      (hg.mono_set hΩneg_sub), hneg_eq, two_mul]

private lemma reflX₁_notMem_halfBoundedOpen {O : Opens Plane} {x : Plane}
    (hx : x ∈ (halfBoundedOpen O : Set Plane)) : reflX₁ x ∉ (halfBoundedOpen O : Set Plane) :=
  fun h ↦ by
    have h1 : 0 < x 0 := hx.2
    have h2 : 0 < -x 0 := by
      have h' := mem_halfSpaceOpen_iff.mp h.2; rwa [reflX₁_apply_zero] at h'
    linarith

private lemma evenReflectFromW1p0_apply (O : Opens Plane)
    (U : W1p0 (volume : Measure Plane) O 2) :
    evenReflectFromW1p0 O U = W1p.restrictL (le_top : O ≤ ⊤) (evenReflectTopFromW1p0 O U) := rfl

private lemma restrictL_top_mem_w1p0Submodule_of_isCompact {O : Opens Plane} {K : Set Plane}
    (hK : IsCompact K) (hKO : K ⊆ (O : Set Plane)) {W : W1p (volume : Measure Plane) ⊤ 2}
    (hW : W ∈ w1p0Submodule (volume : Measure Plane) ⊤ 2)
    (hW0 : ∀ᵐ x ∂volume.restrict ((⊤ : Opens Plane) : Set Plane), x ∉ K → W1p.value W x = 0) :
    W1p.restrictL (le_top : O ≤ ⊤) W ∈ w1p0Submodule (volume : Measure Plane) O 2 := by
  have hloc := W1p.restrictL_mem_w1p0Submodule_of_isCompact (V := O) hK hKO hW hW0
  have htr : ∀ (V : Opens Plane) (hV : V = O) (hsub : V ≤ ⊤),
      W1p.restrictL hsub W ∈ w1p0Submodule (volume : Measure Plane) V 2 →
      W1p.restrictL (le_top : O ≤ ⊤) W ∈ w1p0Submodule (volume : Measure Plane) O 2 := by
    rintro _ rfl _; exact id
  exact htr (⊤ ⊓ O) (top_inf_eq O) inf_le_left hloc

private lemma restrictL_evenReflectFromW1p0 (O : Opens Plane)
    (U : W1p0 (volume : Measure Plane) O 2) :
    W1p.restrictL (halfBoundedOpen_le O) (evenReflectFromW1p0 O U) =
      W1p.restrictL (halfBoundedOpen_le O) (U : W1p volume O 2) := by
  apply W1p.ext_value; apply Lp.ext
  have h1 := W1p.value_restrictL_ae (halfBoundedOpen_le O) (evenReflectFromW1p0 O U)
  have h2 := ae_restrict_of_ae_restrict_of_subset (halfBoundedOpen_le O)
    (W1p.value_restrictL_ae (le_top : O ≤ ⊤) (evenReflectTopFromW1p0 O U))
  have h3 := ae_restrict_of_ae (s := (halfBoundedOpen O : Set Plane))
    (value_evenReflectTopFromW1p0_ae O U)
  filter_upwards [h1, h2, h3, ae_restrict_mem (halfBoundedOpen O).isOpen.measurableSet]
    with x hx1 hx2 hx3 hxΩ
  rw [hx1, evenReflectFromW1p0_apply, hx2, hx3, indicator_of_mem hxΩ,
    indicator_of_notMem (reflX₁_notMem_halfBoundedOpen hxΩ), add_zero]

private lemma norm_value_sq_evenReflectFromW1p0 {O : Opens Plane}
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    (U : W1p0 (volume : Measure Plane) O 2) :
    ‖W1p.value (evenReflectFromW1p0 O U)‖ ^ 2 =
      2 * ‖W1p.value (W1p.restrictL (halfBoundedOpen_le O) (U : W1p volume O 2))‖ ^ 2 := by
  set E : W1p (volume : Measure Plane) O 2 := evenReflectFromW1p0 O U
  set u : W1p (volume : Measure Plane) (halfBoundedOpen O) 2 :=
    W1p.restrictL (halfBoundedOpen_le O) (U : W1p volume O 2)
  let g : Plane → ℝ := fun x ↦
    ((halfBoundedOpen O : Set Plane).indicator (W1p.value u : Plane → ℝ) x +
      (halfBoundedOpen O : Set Plane).indicator (W1p.value u : Plane → ℝ) (reflX₁ x)) ^ 2
  have hae : (fun x ↦ ‖W1p.value E x‖ ^ 2) =ᵐ[volume.restrict (O : Set Plane)] g := by
    filter_upwards [W1p.value_restrictL_ae (le_top : O ≤ ⊤) (evenReflectTopFromW1p0 O U),
      ae_restrict_of_ae (value_evenReflectTopFromW1p0_ae O U)] with x h1 h2
    rw [Real.norm_eq_abs, sq_abs]
    exact congrArg (· ^ 2) (h1.trans h2)
  have hint_lp : IntegrableOn (fun x ↦ ‖W1p.value E x‖ ^ 2) (O : Set Plane) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (W1p.value E))).mp
      (Lp.memLp (W1p.value E))
  have hg_int : IntegrableOn g (O : Set Plane) volume := hint_lp.congr_fun_ae hae
  have hg_even : ∀ x ∈ (O : Set Plane), g (reflX₁ x) = g x := fun x _ ↦ by
    dsimp only [g]; rw [reflX₁_reflX₁, add_comm]
  have hg_on_Ω : ∀ x ∈ (halfBoundedOpen O : Set Plane), g x = ‖W1p.value u x‖ ^ 2 := fun x hx ↦ by
    dsimp only [g]
    rw [indicator_of_mem hx, indicator_of_notMem (reflX₁_notMem_halfBoundedOpen hx), add_zero,
      Real.norm_eq_abs, sq_abs]
  rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.value E),
    ← Lp.integral_norm_sq_eq_norm_sq (W1p.value u),
    integral_congr_ae hae, setIntegral_O_eq_two_mul_halfBounded hO₁ hg_int hg_even,
    setIntegral_congr_fun (halfBoundedOpen O).isOpen.measurableSet hg_on_Ω]

private lemma norm_gradient_sq_evenReflectFromW1p0 {O : Opens Plane}
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    (U : W1p0 (volume : Measure Plane) O 2) :
    ‖W1p.gradient (evenReflectFromW1p0 O U)‖ ^ 2 =
      2 * ‖W1p.gradient (W1p.restrictL (halfBoundedOpen_le O) (U : W1p volume O 2))‖ ^ 2 := by
  set E : W1p (volume : Measure Plane) O 2 := evenReflectFromW1p0 O U
  set u : W1p (volume : Measure Plane) (halfBoundedOpen O) 2 :=
    W1p.restrictL (halfBoundedOpen_le O) (U : W1p volume O 2)
  let g : Plane → ℝ := fun x ↦
    ‖(halfBoundedOpen O : Set Plane).indicator (W1p.gradient u : Plane → Plane) x +
      reflX₁ ((halfBoundedOpen O : Set Plane).indicator (W1p.gradient u : Plane → Plane)
        (reflX₁ x))‖ ^ 2
  have hae : (fun x ↦ ‖W1p.gradient E x‖ ^ 2) =ᵐ[volume.restrict (O : Set Plane)] g := by
    filter_upwards [W1p.gradient_restrictL_ae (le_top : O ≤ ⊤) (evenReflectTopFromW1p0 O U),
      ae_restrict_of_ae (gradient_evenReflectTopFromW1p0_ae O U)] with x h1 h2
    exact congrArg (fun v ↦ ‖v‖ ^ 2) (h1.trans h2)
  have hint_lp : IntegrableOn (fun x ↦ ‖W1p.gradient E x‖ ^ 2) (O : Set Plane) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (W1p.gradient E))).mp
      (Lp.memLp (W1p.gradient E))
  have hg_int : IntegrableOn g (O : Set Plane) volume := hint_lp.congr_fun_ae hae
  have hg_even : ∀ x ∈ (O : Set Plane), g (reflX₁ x) = g x := fun x _ ↦ by
    dsimp only [g]
    rw [reflX₁_reflX₁,
      show (halfBoundedOpen O : Set Plane).indicator (W1p.gradient u : Plane → Plane) (reflX₁ x) +
          reflX₁ ((halfBoundedOpen O : Set Plane).indicator (W1p.gradient u : Plane → Plane) x) =
        reflX₁ ((halfBoundedOpen O : Set Plane).indicator (W1p.gradient u : Plane → Plane) x +
          reflX₁ ((halfBoundedOpen O : Set Plane).indicator (W1p.gradient u : Plane → Plane)
            (reflX₁ x))) by rw [map_add, reflX₁_reflX₁, add_comm],
      reflX₁.norm_map]
  have hg_on_Ω : ∀ x ∈ (halfBoundedOpen O : Set Plane), g x = ‖W1p.gradient u x‖ ^ 2 :=
    fun x hx ↦ by
      dsimp only [g]
      rw [indicator_of_mem hx, indicator_of_notMem (reflX₁_notMem_halfBoundedOpen hx), map_zero,
        add_zero]
  rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient E),
    ← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient u),
    integral_congr_ae hae, setIntegral_O_eq_two_mul_halfBounded hO₁ hg_int hg_even,
    setIntegral_congr_fun (halfBoundedOpen O).isOpen.measurableSet hg_on_Ω]

private lemma norm_sq_evenReflectFromW1p0 {O : Opens Plane}
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    (U : W1p0 (volume : Measure Plane) O 2) :
    ‖evenReflectFromW1p0 O U‖ ^ 2 =
      2 * ‖W1p.restrictL (halfBoundedOpen_le O) (U : W1p volume O 2)‖ ^ 2 := by
  have h1 := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (evenReflectFromW1p0 O U)
  have h2 := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
    (W1p.restrictL (halfBoundedOpen_le O) (U : W1p volume O 2))
  have hv := norm_value_sq_evenReflectFromW1p0 hO₁ U
  have hg := norm_gradient_sq_evenReflectFromW1p0 hO₁ U
  linarith

private lemma evenReflectFromW1p0_mem_w1p0 {O : Opens Plane}
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    (U : W1p0 (volume : Measure Plane) O 2) :
    evenReflectFromW1p0 O U ∈ w1p0Submodule volume O 2 := by
  let S : Set (W1p0 volume O 2) :=
    evenReflectFromW1p0 O ⁻¹' (w1p0Submodule volume O 2 : Set (W1p volume O 2))
  let F : Set (W1p volume O 2) := Subtype.val '' S
  have hS_closed : IsClosed S :=
    (w1p0Submodule volume O 2).isClosed.preimage (continuous_evenReflectFromW1p0 O)
  have hF_closed : IsClosed F :=
    ((w1p0Submodule volume O 2).isClosed.isClosedEmbedding_subtypeVal).isClosedMap S hS_closed
  have hsub : (w1p0Submodule volume O 2 : Set (W1p volume O 2)) ⊆ F := by
    refine w1p0Submodule_subset_of_isClosed hF_closed fun φ ↦ ?_
    let Uφ : W1p0 volume O 2 :=
      ⟨W1p.ofTestFunctionₗ volume O 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    refine ⟨Uφ, ?_, rfl⟩
    change evenReflectFromW1p0 O Uφ ∈ w1p0Submodule volume O 2
    let K : Set Plane := tsupport (φ : Plane → ℝ) ∪ reflX₁ '' tsupport (φ : Plane → ℝ)
    have hK_comp : IsCompact K :=
      φ.hasCompactSupport.union (φ.hasCompactSupport.image reflX₁.continuous)
    have hK_sub : K ⊆ (O : Set Plane) := by
      refine union_subset φ.tsupport_subset ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [← hO₁]; simpa using φ.tsupport_subset hx
    let W : W1p (volume : Measure Plane) ⊤ 2 := evenReflectTopFromW1p0 O Uφ
    have hW_mem : W ∈ w1p0Submodule (volume : Measure Plane) ⊤ 2 := by
      rw [w1p0Submodule_top_eq_top (p := 2) ENNReal.ofNat_ne_top]; trivial
    have hW_zero_vol : ∀ᵐ x ∂volume, x ∉ K → W1p.value W x = 0 := by
      have hφ_ae : (W1p.value (W1p.restrictL (halfBoundedOpen_le O) (Uφ : W1p volume O 2)) :
          Plane → ℝ) =ᵐ[volume.restrict (halfBoundedOpen O : Set Plane)] (φ : Plane → ℝ) := by
        filter_upwards [W1p.value_restrictL_ae (halfBoundedOpen_le O) (Uφ : W1p volume O 2),
          ae_restrict_of_ae_restrict_of_subset (halfBoundedOpen_le O)
            (testFunctionLp_apply_ae (mu := volume) (Omega := O) 2 φ)] with x h1 h2
        rw [h1]
        simpa only [Uφ, W1p.value_ofTestFunctionₗ] using h2
      have hind := (ae_eq_restrict_iff_indicator_ae_eq
        (halfBoundedOpen O).isOpen.measurableSet).mp hφ_ae
      filter_upwards [value_evenReflectTopFromW1p0_ae O Uφ, hind,
        reflX₁.measurePreserving.quasiMeasurePreserving.ae hind] with x h1 h2 h3 hxK
      rw [h1, h2, h3]
      have hφ1 : (φ : Plane → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hxK (Or.inl h)
      have hφ2 : (φ : Plane → ℝ) (reflX₁ x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hxK (Or.inr ⟨reflX₁ x, h, reflX₁_reflX₁ x⟩)
      by_cases hxΩ : x ∈ (halfBoundedOpen O : Set Plane)
      · rw [indicator_of_mem hxΩ,
          indicator_of_notMem (reflX₁_notMem_halfBoundedOpen hxΩ), hφ1, add_zero]
      · by_cases hRxΩ : reflX₁ x ∈ (halfBoundedOpen O : Set Plane)
        · rw [indicator_of_notMem hxΩ, indicator_of_mem hRxΩ, hφ2, zero_add]
        · rw [indicator_of_notMem hxΩ, indicator_of_notMem hRxΩ, add_zero]
    have hW_zero : ∀ᵐ x ∂volume.restrict ((⊤ : Opens Plane) : Set Plane),
        x ∉ K → W1p.value W x = 0 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hW_zero_vol
    rw [evenReflectFromW1p0_apply]
    exact restrictL_top_mem_w1p0Submodule_of_isCompact hK_comp hK_sub hW_mem hW_zero
  obtain ⟨U', hU'S, hU'eq⟩ := hsub U.2
  have hUU' : U' = U := Subtype.ext hU'eq
  exact hUU' ▸ hU'S

/-- Even-reflection right inverse sending `u ∈ halfBoundedNeumannSubmodule O` to its even
reflection in `W^{1,2}_0(O)`. -/
def evenReflect (O : Opens Plane) {u : W1p volume (halfBoundedOpen O) 2}
    (hu : u ∈ halfBoundedNeumannSubmodule O) : W1p volume O 2 :=
  evenReflectFromW1p0 O ⟨(mem_halfBoundedNeumannSubmodule_iff.mp hu).choose,
    (mem_halfBoundedNeumannSubmodule_iff.mp hu).choose_spec.1⟩

private lemma evenReflect_eq_of_lift {O : Opens Plane}
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {u : W1p volume (halfBoundedOpen O) 2} (hu : u ∈ halfBoundedNeumannSubmodule O)
    {U : W1p volume O 2} (hU : U ∈ w1p0Submodule volume O 2)
    (hres : W1p.restrictL (halfBoundedOpen_le O) U = u) :
    evenReflect O hu = evenReflectFromW1p0 O ⟨U, hU⟩ := by
  let U₀ : W1p0 volume O 2 := ⟨(mem_halfBoundedNeumannSubmodule_iff.mp hu).choose,
    (mem_halfBoundedNeumannSubmodule_iff.mp hu).choose_spec.1⟩
  have hres₀ : W1p.restrictL (halfBoundedOpen_le O) (U₀ : W1p volume O 2) = u :=
    (mem_halfBoundedNeumannSubmodule_iff.mp hu).choose_spec.2
  have hdiff : W1p.restrictL (halfBoundedOpen_le O) ((U₀ - ⟨U, hU⟩ : W1p0 volume O 2) :
      W1p volume O 2) = 0 := by
    change W1p.restrictL (halfBoundedOpen_le O) ((U₀ : W1p volume O 2) - U) = 0
    rw [map_sub, hres₀, hres, sub_self]
  have hsq : ‖evenReflectFromW1p0 O (U₀ - ⟨U, hU⟩)‖ ^ 2 = 0 := by
    rw [norm_sq_evenReflectFromW1p0 hO₁, hdiff, norm_zero]; norm_num
  have hzero : evenReflectFromW1p0 O (U₀ - ⟨U, hU⟩) = 0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg (evenReflectFromW1p0 O (U₀ - ⟨U, hU⟩))])
  rw [evenReflectFromW1p0_sub] at hzero
  exact sub_eq_zero.mp hzero

/-- `evenReflect O hu` lies in `W^{1,2}_0(O)` for every `reflX₁`-symmetric open set `O`. -/
theorem evenReflect_mem_w1p0 {O : Opens Plane}
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {u : W1p volume (halfBoundedOpen O) 2} (hu : u ∈ halfBoundedNeumannSubmodule O) :
    evenReflect O hu ∈ w1p0Submodule volume O 2 :=
  evenReflectFromW1p0_mem_w1p0 hO₁ _

/-- Restricting `evenReflect O hu` back to `halfBoundedOpen O` recovers `u`. -/
theorem restrictL_evenReflect {O : Opens Plane} {u : W1p volume (halfBoundedOpen O) 2}
    (hu : u ∈ halfBoundedNeumannSubmodule O) :
    W1p.restrictL (halfBoundedOpen_le O) (evenReflect O hu) = u := by
  rw [evenReflect, restrictL_evenReflectFromW1p0]
  exact (mem_halfBoundedNeumannSubmodule_iff.mp hu).choose_spec.2

/-- Exact `W^{1,2}` norm doubling: `‖evenReflect O hu‖² = 2 ‖u‖²`. -/
theorem norm_sq_evenReflect {O : Opens Plane}
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {u : W1p volume (halfBoundedOpen O) 2} (hu : u ∈ halfBoundedNeumannSubmodule O) :
    ‖evenReflect O hu‖ ^ 2 = 2 * ‖u‖ ^ 2 := by
  rw [evenReflect, norm_sq_evenReflectFromW1p0 hO₁,
    (mem_halfBoundedNeumannSubmodule_iff.mp hu).choose_spec.2]

/-- Exact gradient `L²` norm doubling: `‖∇(evenReflect O hu)‖² = 2 ‖∇u‖²`. -/
theorem norm_gradient_sq_evenReflect {O : Opens Plane}
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {u : W1p volume (halfBoundedOpen O) 2} (hu : u ∈ halfBoundedNeumannSubmodule O) :
    ‖W1p.gradient (evenReflect O hu)‖ ^ 2 = 2 * ‖W1p.gradient u‖ ^ 2 := by
  rw [evenReflect, norm_gradient_sq_evenReflectFromW1p0 hO₁,
    (mem_halfBoundedNeumannSubmodule_iff.mp hu).choose_spec.2]

/-- `evenReflect` respects subtraction on `halfBoundedNeumannSubmodule O`. -/
theorem evenReflect_sub {O : Opens Plane}
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {u₁ u₂ : W1p volume (halfBoundedOpen O) 2}
    (hu₁ : u₁ ∈ halfBoundedNeumannSubmodule O) (hu₂ : u₂ ∈ halfBoundedNeumannSubmodule O) :
    evenReflect O ((halfBoundedNeumannSubmodule O).sub_mem hu₁ hu₂) =
      evenReflect O hu₁ - evenReflect O hu₂ := by
  let U₁ : W1p0 volume O 2 := ⟨(mem_halfBoundedNeumannSubmodule_iff.mp hu₁).choose,
    (mem_halfBoundedNeumannSubmodule_iff.mp hu₁).choose_spec.1⟩
  let U₂ : W1p0 volume O 2 := ⟨(mem_halfBoundedNeumannSubmodule_iff.mp hu₂).choose,
    (mem_halfBoundedNeumannSubmodule_iff.mp hu₂).choose_spec.1⟩
  have hres : W1p.restrictL (halfBoundedOpen_le O) ((U₁ - U₂ : W1p0 volume O 2) :
      W1p volume O 2) = u₁ - u₂ := by
    change W1p.restrictL (halfBoundedOpen_le O)
      ((U₁ : W1p volume O 2) - (U₂ : W1p volume O 2)) = u₁ - u₂
    rw [map_sub, (mem_halfBoundedNeumannSubmodule_iff.mp hu₁).choose_spec.2,
      (mem_halfBoundedNeumannSubmodule_iff.mp hu₂).choose_spec.2]
  rw [evenReflect_eq_of_lift hO₁ _ (U₁ - U₂).2 hres, evenReflectFromW1p0_sub]
  rfl

/-- Almost-everywhere gradient representation of `evenReflect O hu` on `O`. -/
theorem evenReflect_gradient_ae {O : Opens Plane} {u : W1p volume (halfBoundedOpen O) 2}
    (hu : u ∈ halfBoundedNeumannSubmodule O) :
    (W1p.gradient (evenReflect O hu) : Plane → Plane) =ᵐ[volume.restrict (O : Set Plane)]
      fun x ↦ (halfBoundedOpen O : Set Plane).indicator (W1p.gradient u : Plane → Plane) x +
        reflX₁ ((halfBoundedOpen O : Set Plane).indicator (W1p.gradient u : Plane → Plane)
          (reflX₁ x)) := by
  let U₀ : W1p0 volume O 2 := ⟨(mem_halfBoundedNeumannSubmodule_iff.mp hu).choose,
    (mem_halfBoundedNeumannSubmodule_iff.mp hu).choose_spec.1⟩
  have hres : W1p.restrictL (halfBoundedOpen_le O) (U₀ : W1p volume O 2) = u :=
    (mem_halfBoundedNeumannSubmodule_iff.mp hu).choose_spec.2
  filter_upwards [W1p.gradient_restrictL_ae (le_top : O ≤ ⊤) (evenReflectTopFromW1p0 O U₀),
    ae_restrict_of_ae (gradient_evenReflectTopFromW1p0_ae O U₀)] with x h1 h2
  rw [evenReflect, evenReflectFromW1p0_apply, h1, h2, hres]

/-- Integral folding identity: for any `reflX₁`-covariant vector field `F ∈ L²(O; ℝ²)` and any
`u ∈ halfBoundedNeumannSubmodule O`,
`∫_O ⟪F, ∇(evenReflect u)⟫ = 2 ∫_{O ∩ ℝ²₊} ⟪F, ∇u⟫`. -/
theorem integral_inner_evenReflect_gradient_eq {O : Opens Plane}
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane)) {F : Plane → Plane}
    (hF_mem : MemLp F 2 (volume.restrict (O : Set Plane)))
    (hF_cov : ∀ᵐ x ∂volume.restrict (O : Set Plane), F (reflX₁ x) = reflX₁ (F x))
    {u : W1p volume (halfBoundedOpen O) 2} (hu : u ∈ halfBoundedNeumannSubmodule O) :
    ∫ x in (O : Set Plane), ⟪F x, W1p.gradient (evenReflect O hu) x⟫_ℝ =
      2 * ∫ x in (halfBoundedOpen O : Set Plane), ⟪F x, W1p.gradient u x⟫_ℝ := by
  let G : Plane → Plane := fun x ↦
    (halfBoundedOpen O : Set Plane).indicator (W1p.gradient u : Plane → Plane) x +
      reflX₁ ((halfBoundedOpen O : Set Plane).indicator (W1p.gradient u : Plane → Plane) (reflX₁ x))
  have hG_cov : ∀ x, G (reflX₁ x) = reflX₁ (G x) := fun x ↦ by
    dsimp only [G]; rw [reflX₁_reflX₁, map_add, reflX₁_reflX₁, add_comm]
  have hint_orig : Integrable (fun x ↦ ⟪F x, W1p.gradient (evenReflect O hu) x⟫_ℝ)
      (volume.restrict (O : Set Plane)) :=
    memLp_one_iff_integrable.mp <| (innerSL ℝ).memLp_of_bilin 1 hF_mem (Lp.memLp _)
  let H : Plane → ℝ := fun x ↦ (1 / 2 : ℝ) * (⟪F x, G x⟫_ℝ + ⟪F (reflX₁ x), G (reflX₁ x)⟫_ℝ)
  have hH_ae : (fun x ↦ ⟪F x, W1p.gradient (evenReflect O hu) x⟫_ℝ)
      =ᵐ[volume.restrict (O : Set Plane)] H := by
    filter_upwards [evenReflect_gradient_ae hu, hF_cov] with x hx1 hx2
    dsimp only [H]
    rw [hx1, hx2, hG_cov x, reflX₁.inner_map_map]; ring
  have hH_int : IntegrableOn H (O : Set Plane) volume := hint_orig.congr hH_ae
  have hH_even : ∀ x ∈ (O : Set Plane), H (reflX₁ x) = H x := fun x _ ↦ by
    dsimp only [H]; rw [reflX₁_reflX₁, add_comm]
  have hH_Ω : (fun x ↦ H x) =ᵐ[volume.restrict (halfBoundedOpen O : Set Plane)]
      fun x ↦ ⟪F x, W1p.gradient u x⟫_ℝ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (halfBoundedOpen_le O) hF_cov,
      ae_restrict_mem (halfBoundedOpen O).isOpen.measurableSet] with x hxF hxΩ
    have hGx : G x = W1p.gradient u x := by
      dsimp only [G]
      rw [indicator_of_mem hxΩ, indicator_of_notMem (reflX₁_notMem_halfBoundedOpen hxΩ), map_zero,
        add_zero]
    dsimp only [H]
    rw [hxF, hG_cov x, reflX₁.inner_map_map, hGx]; ring
  rw [integral_congr_ae hH_ae, setIntegral_O_eq_two_mul_halfBounded hO₁ hH_int hH_even,
    integral_congr_ae hH_Ω]

/-- `halfBoundedNeumannSubmodule O` is norm-closed in `W^{1,2}(halfBoundedOpen O)` whenever `O`
is `reflX₁`-symmetric. -/
theorem isClosed_halfBoundedNeumannSubmodule {O : Opens Plane}
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane)) :
    IsClosed (halfBoundedNeumannSubmodule O : Set (W1p volume (halfBoundedOpen O) 2)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq u hseq hlim
  let U : ℕ → W1p volume O 2 := fun n ↦ evenReflect O (hseq n)
  have hU_mem : ∀ n, U n ∈ w1p0Submodule volume O 2 := fun n ↦ evenReflect_mem_w1p0 hO₁ (hseq n)
  have hU_dist : ∀ m n, ‖U m - U n‖ ^ 2 = 2 * ‖seq m - seq n‖ ^ 2 := fun m n ↦ by
    dsimp only [U]
    rw [← evenReflect_sub hO₁ (hseq m) (hseq n), norm_sq_evenReflect hO₁]
  have hU_cauchy : CauchySeq U := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt : ‖seq m - seq n‖ < ε / 2 := by simpa [dist_eq_norm] using hN m hm n hn
    have hsq := hU_dist m n
    rw [dist_eq_norm]
    have hnn : 0 ≤ ‖U m - U n‖ := norm_nonneg _
    have hnn' : 0 ≤ ‖seq m - seq n‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖U m - U n‖ - ε)]
  obtain ⟨Ulim, hUlim⟩ := cauchySeq_tendsto_of_complete hU_cauchy
  have hUlim_mem : Ulim ∈ w1p0Submodule volume O 2 :=
    (w1p0Submodule volume O 2).isClosed.mem_of_tendsto hUlim (Eventually.of_forall hU_mem)
  have hres_lim : Tendsto (fun n ↦ W1p.restrictL (halfBoundedOpen_le O) (U n)) atTop
      (𝓝 (W1p.restrictL (halfBoundedOpen_le O) Ulim)) :=
    (W1p.restrictL (halfBoundedOpen_le O)).continuous.continuousAt.tendsto.comp hUlim
  have hres_eq : (fun n ↦ W1p.restrictL (halfBoundedOpen_le O) (U n)) = seq :=
    funext fun n ↦ restrictL_evenReflect (hseq n)
  rw [hres_eq] at hres_lim
  have hu_eq : W1p.restrictL (halfBoundedOpen_le O) Ulim = u := tendsto_nhds_unique hres_lim hlim
  exact mem_halfBoundedNeumannSubmodule_iff.mpr ⟨Ulim, hUlim_mem, hu_eq⟩

/-- `W^{1,2}_0(halfBoundedOpen O)` is contained in `halfBoundedNeumannSubmodule O`. -/
theorem w1p0Submodule_le_halfBoundedNeumannSubmodule (O : Opens Plane) :
    (w1p0Submodule volume (halfBoundedOpen O) 2).toSubmodule ≤ halfBoundedNeumannSubmodule O := by
  intro u hu
  rw [ClosedSubmodule.mem_toSubmodule_iff] at hu
  refine mem_halfBoundedNeumannSubmodule_iff.mpr
    ⟨(W1p0.extendByZeroL (halfBoundedOpen_le O) ⟨u, hu⟩ : W1p volume O 2),
      (W1p0.extendByZeroL (halfBoundedOpen_le O) ⟨u, hu⟩).2, ?_⟩
  exact W1p0.restrictL_extendByZeroL (halfBoundedOpen_le O) ⟨u, hu⟩

/-- Poincaré coercivity on `halfBoundedNeumannSubmodule O` for any bounded `reflX₁`-symmetric
open set `O`. -/
theorem poincare_halfBoundedNeumannSubmodule {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ halfBoundedNeumannSubmodule O,
      C * ‖v‖ ^ 2 ≤ ‖W1p.gradient v‖ ^ 2 := by
  obtain ⟨C, hC, hpoinc⟩ := (DirichletSubspace.pureDirichlet hO).poincare
  refine ⟨C, hC, fun v hv ↦ ?_⟩
  have hU := hpoinc (evenReflect O hv)
    ((mem_pureDirichlet_iff hO).mpr (evenReflect_mem_w1p0 hO₁ hv))
  rw [norm_sq_evenReflect hO₁ hv, norm_gradient_sq_evenReflect hO₁ hv] at hU
  linarith

/-- Density characterization: `halfBoundedNeumannSubmodule O` is the closure in `W^{1,2}(Ω)` of
the restrictions of smooth compactly supported test functions `φ ∈ 𝓓(O, ℝ)`. -/
theorem halfBoundedNeumannSubmodule_eq_closure_testFunctions {O : Opens Plane}
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane)) :
    (halfBoundedNeumannSubmodule O : Set (W1p volume (halfBoundedOpen O) 2)) =
      closure (Set.range fun φ : 𝓓(O, ℝ) ↦
        W1p.restrictL (halfBoundedOpen_le O) (W1p.ofTestFunctionₗ volume O 2 φ)) := by
  apply Subset.antisymm
  · rintro u hu
    obtain ⟨U, hU, rfl⟩ := mem_halfBoundedNeumannSubmodule_iff.mp hu
    have hU_cl : U ∈ closure (Set.range (W1p.ofTestFunctionₗ volume O 2)) := by
      rwa [← coe_w1p0Submodule]
    have himg := image_closure_subset_closure_image
      (W1p.restrictL (halfBoundedOpen_le O)).continuous (mem_image_of_mem _ hU_cl)
    rwa [← Set.range_comp] at himg
  · refine (isClosed_halfBoundedNeumannSubmodule hO₁).closure_subset_iff.mpr ?_
    rintro _ ⟨φ, rfl⟩
    exact mem_halfBoundedNeumannSubmodule_iff.mpr
      ⟨W1p.ofTestFunctionₗ volume O 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ, rfl⟩

/-- Whenever `Ω = halfBoundedOpen O` is a bounded Lipschitz domain and `O` is `reflX₁`-symmetric,
`halfBoundedNeumannSubmodule O` lies inside the trace-defined mixed Dirichlet subspace with
homogeneous Dirichlet boundary `Γ = ∂Ω ∩ ℝ²₊`. -/
theorem halfBoundedNeumannSubmodule_le_mixedLipschitz {O : Opens Plane}
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    (hΩLip : IsBoundedLipschitzDomain (halfBoundedOpen O : Set Plane)) :
    halfBoundedNeumannSubmodule O ≤
      scalarMixedDirichletSubmodule zero_lt_two hΩLip
        (frontier (halfBoundedOpen O : Set Plane) ∩ (halfSpaceOpen : Set Plane)) := by
  let Ω := halfBoundedOpen O
  let Γ : Set Plane := frontier (Ω : Set Plane) ∩ (halfSpaceOpen : Set Plane)
  have hcl : (halfBoundedNeumannSubmodule O : Set (W1p volume Ω 2)) ⊆
      (scalarMixedDirichletSubmodule zero_lt_two hΩLip Γ : Set (W1p volume Ω 2)) := by
    rw [halfBoundedNeumannSubmodule_eq_closure_testFunctions hO₁]
    refine (isClosed_scalarMixedDirichletSubmodule zero_lt_two hΩLip Γ).closure_subset_iff.mpr ?_
    rintro _ ⟨φ, rfl⟩
    change W1p.restrictL (halfBoundedOpen_le O) (W1p.ofTestFunctionₗ volume O 2 φ) ∈
      scalarMixedDirichletSubmodule zero_lt_two hΩLip Γ
    rw [mem_scalarMixedDirichletSubmodule_iff]
    let u := W1p.restrictL (halfBoundedOpen_le O) (W1p.ofTestFunctionₗ volume O 2 φ)
    have hu_ae : (W1p.value u : Plane → ℝ) =ᵐ[volume.restrict (Ω : Set Plane)] (φ : Plane → ℝ) := by
      filter_upwards [W1p.value_restrictL_ae (halfBoundedOpen_le O)
          (W1p.ofTestFunctionₗ volume O 2 φ),
        ae_restrict_of_ae_restrict_of_subset (halfBoundedOpen_le O)
          (testFunctionLp_apply_ae (mu := volume) (Omega := O) 2 φ)] with x h1 h2
      rw [h1, W1p.value_ofTestFunctionₗ, h2]
    have htr := frontierTraceEuclidL_ae_eq_of_continuousOn zero_lt_two hΩLip
      φ.contDiff.continuous.continuousOn hu_ae
    have hΓ_meas : MeasurableSet Γ :=
      isClosed_frontier.measurableSet.inter halfSpaceOpen.isOpen.measurableSet
    refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    filter_upwards [partialBoundaryTraceL_ae_eq zero_lt_two hΩLip Γ u,
      ae_restrict_of_ae htr, ae_restrict_mem hΓ_meas] with x h1 h2 hxΓ
    rw [h1, h2]
    have hx_not_O : x ∉ (O : Set Plane) := fun hxO ↦
      (by simpa [Ω.isOpen.interior_eq] using hxΓ.1.2 : x ∉ (Ω : Set Plane)) ⟨hxO, hxΓ.2⟩
    exact image_eq_zero_of_notMem_tsupport fun hts ↦ hx_not_O (φ.tsupport_subset hts)
  exact hcl

/-- Canonical mixed Dirichlet--Neumann `DirichletSubspace` on `Ω = O ∩ ℝ²₊` for any bounded,
`reflX₁`-symmetric open domain `O ⊂ ℝ²` (homogeneous Dirichlet BC on `∂Ω ∩ ℝ²₊`, natural Neumann
BC on `∂Ω ∩ {x₁ = 0}`). -/
@[expose] def halfBoundedNeumann (O : Opens Plane) (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane)) :
    DirichletSubspace (halfBoundedOpen O) where
  sub := halfBoundedNeumannSubmodule O
  isClosed := isClosed_halfBoundedNeumannSubmodule hO₁
  w1p0_le := w1p0Submodule_le_halfBoundedNeumannSubmodule O
  poincare := poincare_halfBoundedNeumannSubmodule hO hO₁

/-- The underlying submodule of `halfBoundedNeumann O hO hO₁` is `halfBoundedNeumannSubmodule O`. -/
theorem halfBoundedNeumann_sub_eq (O : Opens Plane) (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane)) :
    (halfBoundedNeumann O hO hO₁).sub = halfBoundedNeumannSubmodule O := rfl

/-- Membership in `(halfBoundedNeumann O hO hO₁).sub`. -/
theorem mem_halfBoundedNeumann_iff (O : Opens Plane) (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {v : W1p volume (halfBoundedOpen O) 2} :
    v ∈ (halfBoundedNeumann O hO hO₁).sub ↔ v ∈ halfBoundedNeumannSubmodule O := Iff.rfl

end MixedSubspace

/-! ### 2. Repaired image representation, `\eqref{eq:quadcorr2}`, `\eqref{eq:enboundneumann}`, and
Erratum 2 counterexample -/

section ImageRepresentationAndErratum2

/-- Under mixed Dirichlet--Neumann boundary conditions on `Ω = O ∩ ℝ²₊`, the equilibrium
displacement at zero plasticity for linear shear data `g(x) = γ x₂` equals `g` itself. -/
theorem antiPlaneDisplacement_halfBoundedNeumann_linearShearW1p_zero (O : Opens Plane)
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane)) (γ : ℝ) :
    antiPlaneDisplacement (halfBoundedNeumann O hO hO₁)
        (linearShearW1p (halfBoundedOpen O) (isBounded_halfBoundedOpen hO) γ) 0 =
      linearShearW1p (halfBoundedOpen O) (isBounded_halfBoundedOpen hO) γ := by
  let Ω := halfBoundedOpen O
  let hΩ := isBounded_halfBoundedOpen hO
  symm; rw [eq_antiPlaneDisplacement_iff]
  refine ⟨by rw [sub_self]; exact (halfBoundedNeumann O hO hO₁).sub.zero_mem, fun v hv ↦ ?_⟩
  have hv' : v ∈ halfBoundedNeumannSubmodule O := (mem_halfBoundedNeumann_iff O hO hO₁).mp hv
  rw [sub_zero, L2.inner_def]
  have hae : (fun x ↦ ⟪W1p.gradient (linearShearW1p Ω hΩ γ) x, W1p.gradient v x⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set Plane)] fun x ↦ ⟪γ • e₂, W1p.gradient v x⟫_ℝ :=
    (linearShearW1p_gradient_ae Ω hΩ γ).mono fun x hx ↦ by dsimp only; rw [hx]
  rw [integral_congr_ae hae]
  have hfin : IsFiniteMeasure (volume.restrict (O : Set Plane)) :=
    isFiniteMeasure_restrict.mpr hO.measure_lt_top.ne
  have hconst_mem : MemLp (fun _ : Plane ↦ γ • e₂) 2 (volume.restrict (O : Set Plane)) :=
    memLp_const _
  have hfold := integral_inner_evenReflect_gradient_eq hO₁ hconst_mem
    (Eventually.of_forall fun _ ↦ by simp [map_smul]) hv'
  have hzero : ∫ x in (O : Set Plane), ⟪γ • e₂, W1p.gradient (evenReflect O hv') x⟫_ℝ = 0 := by
    rw [show (fun x ↦ ⟪γ • e₂, W1p.gradient (evenReflect O hv') x⟫_ℝ) =
      fun x ↦ ⟪W1p.gradient (evenReflect O hv') x, γ • e₂⟫_ℝ from
        funext fun _ ↦ real_inner_comm _ _]
    exact W1p0.setIntegral_inner_gradient_eq_zero hO
      ⟨evenReflect O hv', evenReflect_mem_w1p0 hO₁ hv'⟩ (γ • e₂)
  linarith

/-- **Repaired method-of-images displacement update** (Section 6.2, line 1775):
for any bounded `reflX₁`-symmetric open set `O ⊂ ℝ²`, `δ ≤ y 0`, and any `ν : Plane`, the mixed
Dirichlet--Neumann displacement update on `Ω = O ∩ ℝ²₊` equals the restriction to `Ω` of
`w^O_{ν, y} + w^O_{R ν, R y}`, where `R = reflX₁` reflects both the center `y` and the shear
direction `ν`. -/
theorem displacementUpdate_halfBoundedNeumann_eq {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {δ : ℝ} {y : Plane} (hy : δ ≤ y 0) (ν : Plane) :
    displacementUpdate (halfBoundedNeumann O hO hO₁) y ν δ =
      W1p.restrictL (halfBoundedOpen_le O)
        (displacementUpdate (DirichletSubspace.pureDirichlet hO) y ν δ +
          displacementUpdate (DirichletSubspace.pureDirichlet hO) (reflX₁ y) (reflX₁ ν) δ) := by
  let w₁ := displacementUpdate (DirichletSubspace.pureDirichlet hO) y ν δ
  let w₂ := displacementUpdate (DirichletSubspace.pureDirichlet hO) (reflX₁ y) (reflX₁ ν) δ
  let W : W1p volume O 2 := w₁ + w₂
  have hW_mem : W ∈ w1p0Submodule volume O 2 :=
    (w1p0Submodule volume O 2).add_mem
      ((mem_pureDirichlet_iff hO).mp (displacementUpdate_mem _ y ν δ))
      ((mem_pureDirichlet_iff hO).mp (displacementUpdate_mem _ (reflX₁ y) (reflX₁ ν) δ))
  symm; rw [eq_displacementUpdate_iff]
  refine ⟨mem_halfBoundedNeumannSubmodule_iff.mpr ⟨W, hW_mem, rfl⟩, fun v hv ↦ ?_⟩
  let q₁ : AntiPlanePlasticity O := ballPlasticIncrement y ν 1 δ
  let q₂ : AntiPlanePlasticity O := ballPlasticIncrement (reflX₁ y) (reflX₁ ν) 1 δ
  let F_lp : AntiPlanePlasticity O := W1p.gradient W - (q₁ + q₂)
  have hO₁' : (O : Set Plane) = reflX₁.toAffineIsometryEquiv ⁻¹' (O : Set Plane) := hO₁.symm
  have hW_symm : W1p.compAffineIsometryEquivL reflX₁.toAffineIsometryEquiv hO₁' W = W := by
    dsimp only [W, w₁, w₂]
    rw [map_add, displacementUpdate_comp_isometry hO reflX₁ hO₁' y ν δ,
      displacementUpdate_comp_isometry hO reflX₁ hO₁' (reflX₁ y) (reflX₁ ν) δ]
    simp only [reflX₁_symm, reflX₁_reflX₁, add_comm]
  have hmp : MeasurePreserving reflX₁ (volume.restrict (O : Set Plane))
      (volume.restrict (O : Set Plane)) := by
    have hm := reflX₁.measurePreserving.restrict_preimage O.isOpen.measurableSet
    rwa [hO₁] at hm
  have hF_cov : ∀ᵐ x ∂volume.restrict (O : Set Plane), F_lp (reflX₁ x) = reflX₁ (F_lp x) := by
    have hgrad_symm := W1p.gradient_compAffineIsometryEquivL_ae reflX₁.toAffineIsometryEquiv hO₁' W
    rw [hW_symm] at hgrad_symm
    filter_upwards [Lp.coeFn_sub (W1p.gradient W) (q₁ + q₂),
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_sub (W1p.gradient W) (q₁ + q₂)),
      Lp.coeFn_add q₁ q₂, hmp.quasiMeasurePreserving.ae (Lp.coeFn_add q₁ q₂),
      ballPlasticIncrement_coeFn (Ω := O) y ν 1 δ,
      hmp.quasiMeasurePreserving.ae (ballPlasticIncrement_coeFn (Ω := O) y ν 1 δ),
      ballPlasticIncrement_coeFn (Ω := O) (reflX₁ y) (reflX₁ ν) 1 δ,
      hmp.quasiMeasurePreserving.ae (ballPlasticIncrement_coeFn (Ω := O) (reflX₁ y) (reflX₁ ν) 1 δ),
      hgrad_symm] with x hsub hsubR hadd haddR hq1 hq1R hq2 hq2R hgw
    have hgw' : W1p.gradient W (reflX₁ x) = reflX₁ (W1p.gradient W x) := by
      have h' : W1p.gradient W x = reflX₁ (W1p.gradient W (reflX₁ x)) := hgw
      rw [h', reflX₁_reflX₁]
    have hmem1 : reflX₁ x ∈ ball y δ ↔ x ∈ ball (reflX₁ y) δ := by
      rw [mem_ball, mem_ball, ← reflX₁.dist_map x (reflX₁ y), reflX₁_reflX₁]
    have hmem2 : reflX₁ x ∈ ball (reflX₁ y) δ ↔ x ∈ ball y δ := by
      rw [mem_ball, mem_ball, reflX₁.dist_map]
    have hq_cov : (q₁ + q₂ : AntiPlanePlasticity O) (reflX₁ x) =
        reflX₁ ((q₁ + q₂ : AntiPlanePlasticity O) x) := by
      rw [haddR, hadd, Pi.add_apply, Pi.add_apply, hq1R, hq2R, hq1, hq2, one_smul, one_smul,
        map_add]
      have ha : (ball y δ).indicator (fun _ ↦ ν) (reflX₁ x) =
          reflX₁ ((ball (reflX₁ y) δ).indicator (fun _ ↦ reflX₁ ν) x) := by
        by_cases hx : x ∈ ball (reflX₁ y) δ
        · rw [indicator_of_mem (hmem1.mpr hx), indicator_of_mem hx, reflX₁_reflX₁]
        · rw [indicator_of_notMem (mt hmem1.mp hx), indicator_of_notMem hx, map_zero]
      have hb : (ball (reflX₁ y) δ).indicator (fun _ ↦ reflX₁ ν) (reflX₁ x) =
          reflX₁ ((ball y δ).indicator (fun _ ↦ ν) x) := by
        by_cases hx : x ∈ ball y δ
        · rw [indicator_of_mem (hmem2.mpr hx), indicator_of_mem hx]
        · rw [indicator_of_notMem (mt hmem2.mp hx), indicator_of_notMem hx, map_zero]
      rw [ha, hb, add_comm]
    dsimp only [F_lp]
    rw [hsubR, hsub, Pi.sub_apply, Pi.sub_apply, hgw', hq_cov, map_sub]
  have hF_O_zero : ∫ x in (O : Set Plane),
      ⟪F_lp x, W1p.gradient (evenReflect O hv) x⟫_ℝ = 0 := by
    rw [← L2.inner_def]
    have hsplit : F_lp = (W1p.gradient w₁ - q₁) + (W1p.gradient w₂ - q₂) := by
      dsimp only [F_lp, W]; rw [W1p.gradient_add]; abel
    rw [hsplit, inner_add_left,
      displacementUpdate_weak (DirichletSubspace.pureDirichlet hO) y ν δ (evenReflect O hv)
        ((mem_pureDirichlet_iff hO).mpr (evenReflect_mem_w1p0 hO₁ hv)),
      displacementUpdate_weak (DirichletSubspace.pureDirichlet hO) (reflX₁ y) (reflX₁ ν) δ
        (evenReflect O hv) ((mem_pureDirichlet_iff hO).mpr (evenReflect_mem_w1p0 hO₁ hv)),
      add_zero]
  have hfold := integral_inner_evenReflect_gradient_eq hO₁ (Lp.memLp F_lp) hF_cov hv
  have hhalf_zero : ∫ x in (halfBoundedOpen O : Set Plane),
      ⟪F_lp x, W1p.gradient v x⟫_ℝ = 0 := by linarith
  have hcongr : (fun x ↦ ⟪(W1p.gradient (W1p.restrictL (halfBoundedOpen_le O) W) -
        ballPlasticIncrement y ν 1 δ : AntiPlanePlasticity (halfBoundedOpen O)) x,
        W1p.gradient v x⟫_ℝ) =ᵐ[volume.restrict (halfBoundedOpen O : Set Plane)]
      fun x ↦ ⟪F_lp x, W1p.gradient v x⟫_ℝ := by
    filter_upwards [Lp.coeFn_sub (W1p.gradient (W1p.restrictL (halfBoundedOpen_le O) W))
        (ballPlasticIncrement y ν 1 δ),
      W1p.gradient_restrictL_ae (halfBoundedOpen_le O) W,
      ballPlasticIncrement_coeFn (Ω := halfBoundedOpen O) y ν 1 δ,
      ae_restrict_of_ae_restrict_of_subset (halfBoundedOpen_le O)
        (Lp.coeFn_sub (W1p.gradient W) (q₁ + q₂)),
      ae_restrict_of_ae_restrict_of_subset (halfBoundedOpen_le O) (Lp.coeFn_add q₁ q₂),
      ae_restrict_of_ae_restrict_of_subset (halfBoundedOpen_le O)
        (ballPlasticIncrement_coeFn (Ω := O) y ν 1 δ),
      ae_restrict_of_ae_restrict_of_subset (halfBoundedOpen_le O)
        (ballPlasticIncrement_coeFn (Ω := O) (reflX₁ y) (reflX₁ ν) 1 δ),
      ae_restrict_mem (halfBoundedOpen O).isOpen.measurableSet]
      with x h1 h2 h3 h4 h5 h6 h7 hxΩ
    have hnot : x ∉ ball (reflX₁ y) δ :=
      Set.disjoint_right.mp (disjoint_ball_reflX₁_halfSpaceOpen hy) hxΩ.2
    dsimp only [F_lp]
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, h5, Pi.add_apply, h6, h7,
      indicator_of_notMem hnot, add_zero]
  rw [L2.inner_def, integral_congr_ae hcongr, hhalf_zero]

/-- Smooth pointwise gradient of the repaired mixed Dirichlet--Neumann displacement update:
`halfSpaceGrad δ ν y x + ∇(ν · V_y)(x) + ∇((R ν) · V_{R y})(x)`. -/
@[expose] def neumannUpdateGrad (O : Opens Plane) (hO : Bornology.IsBounded (O : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y x : Plane) : Plane :=
  halfSpaceGrad δ ν y x +
    dirichletCorrectorGrad O hO δ hδ ν y x +
    dirichletCorrectorGrad O hO δ hδ (reflX₁ ν) (reflX₁ y) x

/-- Definitional expansion of `neumannUpdateGrad`. -/
theorem neumannUpdateGrad_def (O : Opens Plane) (hO : Bornology.IsBounded (O : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y x : Plane) :
    neumannUpdateGrad O hO δ hδ ν y x =
      halfSpaceGrad δ ν y x +
        dirichletCorrectorGrad O hO δ hδ ν y x +
        dirichletCorrectorGrad O hO δ hδ (reflX₁ ν) (reflX₁ y) x := rfl

/-- Almost-everywhere gradient representation of `displacementUpdate (halfBoundedNeumann O hO hO₁)`
on `halfBoundedOpen O`. -/
theorem displacementUpdate_halfBoundedNeumann_gradient_ae_eq {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {δ : ℝ} (hδ : 0 < δ) {y : Plane} (hy : δ ≤ y 0) (ν : Plane) :
    (W1p.gradient (displacementUpdate (halfBoundedNeumann O hO hO₁) y ν δ) : Plane → Plane)
      =ᵐ[volume.restrict (halfBoundedOpen O : Set Plane)] neumannUpdateGrad O hO δ hδ ν y := by
  rw [displacementUpdate_halfBoundedNeumann_eq hO hO₁ hy ν]
  let w₁ := displacementUpdate (DirichletSubspace.pureDirichlet hO) y ν δ
  let w₂ := displacementUpdate (DirichletSubspace.pureDirichlet hO) (reflX₁ y) (reflX₁ ν) δ
  have hadd : (W1p.gradient (w₁ + w₂) : Plane → Plane) =ᵐ[volume.restrict (O : Set Plane)]
      (W1p.gradient w₁ : Plane → Plane) + (W1p.gradient w₂ : Plane → Plane) := by
    rw [W1p.gradient_add]; exact Lp.coeFn_add (W1p.gradient w₁) (W1p.gradient w₂)
  filter_upwards [W1p.gradient_restrictL_ae (halfBoundedOpen_le O) (w₁ + w₂),
    ae_restrict_of_ae_restrict_of_subset (halfBoundedOpen_le O) hadd,
    ae_restrict_of_ae_restrict_of_subset (halfBoundedOpen_le O)
      (displacementUpdate_pureDirichlet_gradient_ae_eq O hO δ hδ ν y),
    ae_restrict_of_ae_restrict_of_subset (halfBoundedOpen_le O)
      (displacementUpdate_pureDirichlet_gradient_ae_eq O hO δ hδ (reflX₁ ν) (reflX₁ y))]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, neumannUpdateGrad_def, halfSpaceGrad_def]; abel

/-- On `ball y δ` (`y ∈ omegaDelta (halfBoundedOpen O) δ`), `neumannUpdateGrad O hO δ hδ ν y` is
harmonic. -/
theorem harmonicOnNhd_neumannUpdateGrad_ball {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane)) {δ : ℝ} (hδ : 0 < δ) (ν : Plane)
    {y : Plane} (hy : y ∈ omegaDelta (halfBoundedOpen O) δ) :
    HarmonicOnNhd (neumannUpdateGrad O hO δ hδ ν y) (ball y δ) := by
  have hy0 : δ ≤ y 0 := le_fst_of_mem_omegaDelta_halfBoundedOpen hy
  have hball_O : ball y δ ⊆ (O : Set Plane) :=
    (ball_subset_of_mem_omegaDelta hy).trans (halfBoundedOpen_le O)
  have hdisj : Disjoint (ball y δ) (ball (reflX₁ y) δ) :=
    (disjoint_ball_reflX₁_halfSpaceOpen hy0).symm.mono_left
      ((ball_subset_of_mem_omegaDelta hy).trans (halfBoundedOpen_le_halfSpace O))
  have h1 : HarmonicOnNhd (fun x ↦ (1 / 2 : ℝ) • ν + dirichletCorrectorGrad O hO δ hδ ν y x)
      (ball y δ) :=
    (harmonicOnNhd_const _).add ((dirichletCorrectorGrad_harmonicOnNhd O hO δ hδ ν y).mono hball_O)
  have h2 := harmonicOnNhd_eshelbyGrad_add_dirichletCorrectorGrad_of_disjoint hO hδ (reflX₁ ν)
    hdisj hball_O
  intro x hx
  refine (harmonicAt_congr_nhds ?_).mpr ((h1.add h2) x hx)
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  simp only [Pi.add_apply]
  rw [neumannUpdateGrad_def, halfSpaceGrad_def,
    eshelbyGrad_ball (by simpa [mem_ball, dist_eq_norm] using hz)]
  abel

/-- Inside `ball y δ` (`y ∈ omegaDelta (halfBoundedOpen O) δ`), `harmonicUpdateGrad` for
`halfBoundedNeumann` agrees everywhere with `neumannUpdateGrad`. -/
theorem harmonicUpdateGrad_halfBoundedNeumann_eq {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {δ : ℝ} (hδ : 0 < δ) {ν y : Plane}
    (hy : y ∈ omegaDelta (halfBoundedOpen O) δ) {x : Plane} (hx : x ∈ ball y δ) :
    harmonicUpdateGrad (halfBoundedNeumann O hO hO₁) y ν δ hy x =
      neumannUpdateGrad O hO δ hδ ν y x := by
  have hball : ball y δ ⊆ (halfBoundedOpen O : Set Plane) := ball_subset_of_mem_omegaDelta hy
  have hy0 : δ ≤ y 0 := le_fst_of_mem_omegaDelta_halfBoundedOpen hy
  have hae : harmonicUpdateGrad (halfBoundedNeumann O hO hO₁) y ν δ hy
      =ᵐ[volume.restrict (ball y δ)] neumannUpdateGrad O hO δ hδ ν y :=
    (harmonicUpdateGrad_ae_eq (halfBoundedNeumann O hO hO₁) y ν δ hy).symm.trans
      (ae_restrict_of_ae_restrict_of_subset hball
        (displacementUpdate_halfBoundedNeumann_gradient_ae_eq hO hO₁ hδ hy0 ν))
  exact Measure.eqOn_of_ae_eq hae
    (harmonicUpdateGrad_harmonicOnNhd (halfBoundedNeumann O hO hO₁) y ν δ hy).continuousOn
    (harmonicOnNhd_neumannUpdateGrad_ball hO hδ ν hy).continuousOn
    (by rw [isOpen_ball.interior_eq]; exact subset_closure) hx

private lemma eshelbyGrad_reflX₁_sub_self {δ : ℝ} (hδ : 0 < δ) {y : Plane} (hy : δ ≤ y 0)
    (ν : Plane) :
    eshelbyGrad δ (reflX₁ ν) (y - reflX₁ y) = (δ ^ 2 / (8 * (y 0) ^ 2)) • ν := by
  have hy0 : 0 < y 0 := lt_of_lt_of_le hδ hy
  have hdiff : y - reflX₁ y = (2 * y 0) • e₁ := by
    ext i; fin_cases i
    · simp; ring
    · simp
  have hnorm : ‖y - reflX₁ y‖ = 2 * y 0 := by
    rw [hdiff, norm_smul, norm_e₁, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnot : y - reflX₁ y ∉ ball (0 : Plane) δ := by
    rw [mem_ball_zero_iff, hnorm, not_lt]; linarith
  rw [eshelbyGrad_notMem_ball hnot, hnorm, hdiff, real_inner_smul_right, inner_e₁_right,
    reflX₁_apply_zero]
  have hvec : (2 * y 0) ^ 2 • reflX₁ ν - (2 * (2 * y 0 * -ν 0)) • (2 * y 0) • e₁ =
      (4 * (y 0) ^ 2) • ν := by
    ext i; fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, e₁_apply_zero,
        smul_eq_mul, mul_one, reflX₁_apply_zero]; ring
    · simp only [Fin.isValue, Fin.reduceFinMk, PiLp.sub_apply, PiLp.smul_apply, e₁_apply_one,
        smul_eq_mul, mul_zero, sub_zero, reflX₁_apply_one]; ring
  rw [hvec, smul_smul]; congr 1; field_simp [hy0.ne']; ring

/-- **Repaired `\eqref{eq:quadcorr2}`**: for `0 < δ`, unit `ν`, and
`y ∈ omegaDelta (halfBoundedOpen O) δ`, expresses `𝒥₀(1_{B_δ(y)} ν)` via the reflected-direction
half-space term `1/2 - δ² / (8 y₀²)` and the two Dirichlet harmonic corrector gradients. -/
theorem antiPlaneJ0_halfBoundedNeumann_eq {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    (μ : ℝ) {δ : ℝ} (hδ : 0 < δ) {ν y : Plane} (hν : ‖ν‖ = 1)
    (hy : y ∈ omegaDelta (halfBoundedOpen O) δ) :
    antiPlaneJ0 (halfBoundedNeumann O hO hO₁) μ (ballPlasticIncrement y ν 1 δ) =
      (μ / 2) * volume.real (ball (0 : Plane) δ) *
        (1 / 2 - δ ^ 2 / (8 * (y 0) ^ 2) -
          ⟪dirichletCorrectorGrad O hO δ hδ ν y y, ν⟫_ℝ -
          ⟪dirichletCorrectorGrad O hO δ hδ (reflX₁ ν) (reflX₁ y) y, ν⟫_ℝ) := by
  have hy0 : δ ≤ y 0 := le_fst_of_mem_omegaDelta_halfBoundedOpen hy
  rw [antiPlaneJ0_ballPlasticIncrement_eq (halfBoundedNeumann O hO hO₁) μ hδ
      (mem_sphere_zero_iff_norm.mpr hν) hy,
    harmonicUpdateGrad_halfBoundedNeumann_eq hO hO₁ hδ hy (mem_ball_self hδ),
    neumannUpdateGrad_def, halfSpaceGrad_def, sub_self, eshelbyGrad_ball (mem_ball_self hδ),
    eshelbyGrad_reflX₁_sub_self hδ hy0 ν, inner_add_right, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν, one_pow,
    mul_one, mul_one, real_inner_comm ν, real_inner_comm ν, ← Measure.real_def]
  ring

/-- **Lower bound of repaired `\eqref{eq:enboundneumann}`**: extending a `W^{1,2}_0(O)` lift of
`w_{ν,y}` by zero to `ℝ²` and restricting to `ℝ²₊` compares `antiPlaneJ0` against `halfSpaceJ0`.
-/
theorem antiPlaneJ0_halfBoundedNeumann_ge {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {μ : ℝ} (hμ : 0 ≤ μ) {δ : ℝ} (hδ : 0 < δ) {ν y : Plane} (hν : ‖ν‖ = 1)
    (hy : y ∈ omegaDelta (halfBoundedOpen O) δ) :
    (μ / 2) * volume.real (ball (0 : Plane) δ) * (1 / 2 - δ ^ 2 / (8 * (y 0) ^ 2)) ≤
      antiPlaneJ0 (halfBoundedNeumann O hO hO₁) μ (ballPlasticIncrement y ν 1 δ) := by
  have hy0 : δ ≤ y 0 := le_fst_of_mem_omegaDelta_halfBoundedOpen hy
  have hball : ball y δ ⊆ (halfBoundedOpen O : Set Plane) := ball_subset_of_mem_omegaDelta hy
  let w := displacementUpdate (halfBoundedNeumann O hO hO₁) y ν δ
  obtain ⟨U, hU_mem, hU_res⟩ := mem_halfBoundedNeumannSubmodule_iff.mp
    (displacementUpdate_mem (halfBoundedNeumann O hO hO₁) y ν δ)
  let Utop : W1p (volume : Measure Plane) ⊤ 2 := W1p0.extendByZeroL (le_top : O ≤ ⊤) ⟨U, hU_mem⟩
  let wH : W1p (volume : Measure Plane) halfSpaceOpen 2 :=
    W1p.restrictL (le_top : halfSpaceOpen ≤ ⊤) Utop
  have hnorm_eq : ‖W1p.gradient wH - ballIncHalfSpace y ν 1 δ‖ ^ 2 =
      ‖W1p.gradient w - ballPlasticIncrement y ν 1 δ‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    have hgrad_H : (W1p.gradient wH : Plane → Plane)
        =ᵐ[volume.restrict (halfSpaceOpen : Set Plane)]
        (halfBoundedOpen O : Set Plane).indicator (W1p.gradient w : Plane → Plane) := by
      filter_upwards [ae_restrict_of_ae (indicator_restrict_halfSpace_gradient_ae O ⟨U, hU_mem⟩),
        ae_restrict_mem halfSpaceOpen.isOpen.measurableSet] with x hx hxH
      rw [indicator_of_mem hxH] at hx; dsimp only [wH, Utop]; rw [hx, hU_res]
    have hqH_ae : (ballIncHalfSpace y ν 1 δ : Plane → Plane)
        =ᵐ[volume.restrict (halfSpaceOpen : Set Plane)]
        (ball y δ).indicator (fun _ ↦ (1 : ℝ) • ν) := by
      rw [ballIncHalfSpace_def]; exact indicatorConstLp_coeFn
    have h1 : (fun x ↦ ‖(W1p.gradient wH - ballIncHalfSpace y ν 1 δ : HalfSpacePlasticity) x‖ ^ 2)
        =ᵐ[volume.restrict (halfSpaceOpen : Set Plane)]
        (halfBoundedOpen O : Set Plane).indicator
          (fun x ↦ ‖(W1p.gradient w - ballPlasticIncrement y ν 1 δ :
            AntiPlanePlasticity (halfBoundedOpen O)) x‖ ^ 2) := by
      have hsubΩ := (ae_eq_restrict_iff_indicator_ae_eq
        (halfBoundedOpen O).isOpen.measurableSet).mp
          (Lp.coeFn_sub (W1p.gradient w) (ballPlasticIncrement y ν 1 δ))
      have hballΩ := (ae_eq_restrict_iff_indicator_ae_eq
        (halfBoundedOpen O).isOpen.measurableSet).mp
          (ballPlasticIncrement_coeFn (Ω := halfBoundedOpen O) y ν 1 δ)
      filter_upwards [Lp.coeFn_sub (W1p.gradient wH) (ballIncHalfSpace y ν 1 δ), hgrad_H, hqH_ae,
        ae_restrict_of_ae hsubΩ, ae_restrict_of_ae hballΩ] with x hsub hgw hqH hsubO hqO
      rw [hsub, Pi.sub_apply, hgw, hqH]
      by_cases hxΩ : x ∈ (halfBoundedOpen O : Set Plane)
      · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ] at hsubO hqO ⊢
        rw [hsubO, Pi.sub_apply, hqO]
      · have hxnot : x ∉ ball y δ := fun hb ↦ hxΩ (hball hb)
        rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, indicator_of_notMem hxnot,
          sub_self, norm_zero, zero_pow two_ne_zero]
    rw [integral_congr_ae h1, integral_indicator (halfBoundedOpen O).isOpen.measurableSet,
      Measure.restrict_restrict_of_subset (halfBoundedOpen_le_halfSpace O)]
  have hmin := halfSpaceJ0_le_energy hμ hδ hy0 ν wH
  rw [halfSpaceJ0_eq μ hδ hy0 hν, ← Measure.real_def, hnorm_eq] at hmin
  simpa only [antiPlaneJ0_def, ← displacementUpdate_def] using hmin

/-- **Repaired `\eqref{eq:enboundneumann}`**: two-sided bound on `antiPlaneJ0` for mixed
Dirichlet--Neumann boundary conditions on `Ω = O ∩ ℝ²₊`. -/
theorem antiPlaneJ0_halfBoundedNeumann_bounds {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {μ : ℝ} (hμ : 0 ≤ μ) {δ : ℝ} (hδ : 0 < δ) {ν y : Plane} (hν : ‖ν‖ = 1)
    (hy : y ∈ omegaDelta (halfBoundedOpen O) δ) :
    (μ / 2) * volume.real (ball (0 : Plane) δ) * (1 / 2 - δ ^ 2 / (8 * (y 0) ^ 2)) ≤
        antiPlaneJ0 (halfBoundedNeumann O hO hO₁) μ (ballPlasticIncrement y ν 1 δ) ∧
      antiPlaneJ0 (halfBoundedNeumann O hO hO₁) μ (ballPlasticIncrement y ν 1 δ) ≤
        (μ / 2) * volume.real (ball (0 : Plane) δ) *
          (1 / 2 - δ ^ 2 / (8 * (y 0) ^ 2) +
            2 * δ ^ 2 / Metric.infDist y (frontier (O : Set Plane)) ^ 2) := by
  refine ⟨antiPlaneJ0_halfBoundedNeumann_ge hO hO₁ hμ hδ hν hy, ?_⟩
  rw [antiPlaneJ0_halfBoundedNeumann_eq hO hO₁ μ hδ hν hy]
  have hyO : y ∈ (O : Set Plane) := hy.1.1
  have hRyO : reflX₁ y ∈ (O : Set Plane) := by rw [← hO₁]; simpa using hyO
  have hRν : ‖reflX₁ ν‖ = 1 := by rw [reflX₁.norm_map, hν]
  have hc1 : |⟪dirichletCorrectorGrad O hO δ hδ ν y y, ν⟫_ℝ| ≤
      δ ^ 2 / Metric.infDist y (frontier (O : Set Plane)) ^ 2 := by
    simpa [sq] using abs_inner_dirichletCorrectorGrad_le hO hδ hyO hν hν hyO
  have hc2 : |⟪dirichletCorrectorGrad O hO δ hδ (reflX₁ ν) (reflX₁ y) y, ν⟫_ℝ| ≤
      δ ^ 2 / Metric.infDist y (frontier (O : Set Plane)) ^ 2 := by
    have h := abs_inner_dirichletCorrectorGrad_le hO hδ hRyO hRν hν hyO
    rwa [infDist_frontier_comp_isometry reflX₁ hO₁ y, ← sq] at h
  have hsum : -(⟪dirichletCorrectorGrad O hO δ hδ ν y y, ν⟫_ℝ) -
      ⟪dirichletCorrectorGrad O hO δ hδ (reflX₁ ν) (reflX₁ y) y, ν⟫_ℝ ≤
      2 * δ ^ 2 / Metric.infDist y (frontier (O : Set Plane)) ^ 2 := by
    have h1 := (neg_le_abs _).trans hc1
    have h2 := (neg_le_abs _).trans hc2
    linarith [show 2 * δ ^ 2 / Metric.infDist y (frontier (O : Set Plane)) ^ 2 =
      δ ^ 2 / Metric.infDist y (frontier (O : Set Plane)) ^ 2 +
        δ ^ 2 / Metric.infDist y (frontier (O : Set Plane)) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) measureReal_nonneg)

/-- **Erratum 2 (Section 6.2) compiling counterexample**: on the doubly symmetric bounded open ball
`O = B_{10}(0)` with `δ = 1`, `μ = 1`, `y = e₁ ∈ Ω₁`, and `ν = e₁`, the true mixed-Neumann
reduced energy `antiPlaneJ0 (halfBoundedNeumann O ...) 1 (ballPlasticIncrement e₁ e₁ 1 1)` is
strictly less than the literal preprint lower bound `\eqref{eq:enboundneumann}`,
`(1/2) |B₁(0)| (1/2 + (1² / (8 · 1²)) (1² - 0²)) = (5/16) |B₁(0)|`. -/
theorem erratum2_boundedNeumann_counterexample :
    let O : Opens Plane := ⟨ball (0 : Plane) 10, isOpen_ball⟩
    let hO : Bornology.IsBounded (O : Set Plane) := isBounded_ball
    have hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane) := by ext x; simp [O]
    reflX₂ ⁻¹' (O : Set Plane) = (O : Set Plane) ∧
      e₁ ∈ omegaDelta (halfBoundedOpen O) 1 ∧
      Metric.infDist e₁ (frontier (O : Set Plane)) = 9 ∧
      antiPlaneJ0 (halfBoundedNeumann O hO hO₁) 1 (ballPlasticIncrement e₁ e₁ 1 1) <
        (1 / 2 : ℝ) * volume.real (ball (0 : Plane) 1) *
          (1 / 2 + (1 ^ 2 / (8 * (e₁ 0) ^ 2)) * ((e₁ 0) ^ 2 - (e₁ 1) ^ 2)) := by
  intro O hO hO₁
  have hO₂ : reflX₂ ⁻¹' (O : Set Plane) = (O : Set Plane) := by ext x; simp [O]
  have he₁_dist : Metric.infDist e₁ (frontier (O : Set Plane)) = 9 := by
    have h := infDist_frontier_ball (R := 10) (by norm_num) (x := e₁) (by rw [norm_e₁]; norm_num)
    rw [norm_e₁] at h; exact h.trans (by norm_num)
  have he₁_Ω : e₁ ∈ (halfBoundedOpen O : Set Plane) :=
    ⟨by change e₁ ∈ ball (0 : Plane) 10; rw [mem_ball_zero_iff, norm_e₁]; norm_num,
      by rw [mem_halfSpaceOpen_iff, e₁_apply_zero]; norm_num⟩
  have he₁_mem : e₁ ∈ omegaDelta (halfBoundedOpen O) 1 :=
    (mem_omegaDelta_halfBoundedOpen_iff hO he₁_Ω).mpr
      ⟨by rw [e₁_apply_zero], by rw [he₁_dist]; norm_num⟩
  have hupper := (antiPlaneJ0_halfBoundedNeumann_bounds hO hO₁ zero_le_one one_pos norm_e₁
    he₁_mem).2
  have hvol_pos : 0 < volume.real (ball (0 : Plane) 1) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  refine ⟨hO₂, he₁_mem, he₁_dist, ?_⟩
  rw [he₁_dist, e₁_apply_zero] at hupper
  rw [e₁_apply_zero, e₁_apply_one]
  nlinarith

end ImageRepresentationAndErratum2

end Papers.arxiv_2609_37584.BoundedDomains

end
