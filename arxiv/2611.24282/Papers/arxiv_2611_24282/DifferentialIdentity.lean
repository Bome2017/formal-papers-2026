module

/- Source paper attribution (adapted work):
Author: Abhishek Pandey
Title: A complete classification of isometries of quasihyperbolic domains
Source: arXiv:2611.24282 (v1), https://arxiv.org/abs/2611.24282v1
Copyright © 2026 Abhishek Pandey (retained under CC BY 4.0)
License: CC BY 4.0 — https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Provided as-is without warranties (CC BY 4.0 Sec. 5); no author endorsement is implied.
-/

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicSpace
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.InfDist
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# The Differential Identity for Holomorphic Quasihyperbolic Isometries

This module formalizes the differential-identity analysis (`sec:differential-identity`) of
Abhishek Pandey's preprint *A complete classification of isometries of quasihyperbolic domains*
(`arXiv:2611.24282v1`), establishing:

- **Boundary-distance scaling equivalence (`lem:density`)**: a holomorphic bijection
  $f : \Omega \to \Omega'$ between proper planar domains is a quasihyperbolic isometry if and only
  if $\delta_{\Omega'}(f(z)) = |f'(z)| \delta_\Omega(z)$ for all $z \in \Omega$.
- **Nearest-boundary segment regularity (`lem:nearest-segment`)**: along any open line segment
  joining a point $x \in \Omega$ of an open proper subset $\Omega \subsetneq E$ of a real inner
  product space $E$ to a nearest boundary point $\xi \in \partial\Omega$, every interior point
  $z_t = \xi + t \nu$ ($0 < t < \delta_\Omega(x)$) has $\xi$ as its unique nearest boundary point,
  satisfies $\delta_\Omega(z_t) = t$, and has $\nabla\delta_\Omega(z_t) = \nu$.
- **Differential and vector identities (`lem:identity`)**: for a holomorphic bijection
  $f : \Omega \to \Omega'$ satisfying $\delta_{\Omega'}(f(z)) = |f'(z)| \delta_\Omega(z)$, writing
  $u(z) = \log |f'(z)|$ and $P(z) = f''(z)/f'(z)$, at every differentiability point $z \in \Omega$
  of $\delta_\Omega$ one has
  $\langle \nabla\delta_\Omega(z), \nabla u(z) \rangle = -\frac{1}{2} \delta_\Omega(z)
  \|\nabla u(z)\|^2$, and where $P(z) \neq 0$,
  $\langle \nabla\delta_\Omega(z), -2 / P(z) \rangle = \delta_\Omega(z)$.

## Main declarations

- `Arxiv261124282.boundaryDist_eq_norm_deriv_mul_iff_isQuasihyperbolicIsometry`: equivalence
  between quasihyperbolic isometry and boundary-distance scaling (`lem:density`).
- `Arxiv261124282.unique_nearest_boundary_on_segment`,
  `Arxiv261124282.hasFDerivAt_boundaryDist_on_segment`,
  `Arxiv261124282.hasGradientAt_boundaryDist_on_segment`,
  `Arxiv261124282.boundaryDist_and_gradient_on_segment`: uniqueness of nearest boundary point and
  differentiability of $\delta_\Omega$ along a minimizing boundary segment (`lem:nearest-segment`).
- `Arxiv261124282.hasGradientAt_log_norm_deriv`, `Arxiv261124282.differential_identity`,
  `Arxiv261124282.differential_identity_of_isQuasihyperbolicIsometry`,
  `Arxiv261124282.vector_identity`,
  `Arxiv261124282.vector_identity_of_isQuasihyperbolicIsometry`: gradient formula for $\log |f'|$
  and the differential and vector identities (`lem:identity`).

## Source correspondence

Read against `arXiv_QH-isometries.tex` (`arXiv:2611.24282v1`):

- `\label{lem:density}`, `\label{eq:density}`:
  `Arxiv261124282.boundaryDist_eq_norm_deriv_mul_iff_isQuasihyperbolicIsometry`
- `\label{lem:nearest-segment}`, `\label{eq:nearest-segment}`:
  `Arxiv261124282.unique_nearest_boundary_on_segment`,
  `Arxiv261124282.hasFDerivAt_boundaryDist_on_segment`,
  `Arxiv261124282.hasGradientAt_boundaryDist_on_segment`,
  `Arxiv261124282.boundaryDist_and_gradient_on_segment`
- `\label{lem:identity}`, `\label{eq:vector-identity}`:
  `Arxiv261124282.hasGradientAt_log_norm_deriv`, `Arxiv261124282.differential_identity`,
  `Arxiv261124282.differential_identity_of_isQuasihyperbolicIsometry`,
  `Arxiv261124282.vector_identity`,
  `Arxiv261124282.vector_identity_of_isQuasihyperbolicIsometry`

## Formalization Notes

None.
-/

namespace Arxiv261124282

@[expose] public section

open Complex Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Boundary-distance scaling characterization (`lem:density`) -/

section Density

/-- **Boundary-distance density characterization (`lem:density`)**: a holomorphic bijection
$f : \Omega \to \Omega'$ between open connected proper subsets of $\mathbb{C}$ is a
quasihyperbolic isometry if and only if $\delta_{\Omega'}(f(z)) = \|f'(z)\| \delta_\Omega(z)$ for
all $z \in \Omega$. -/
theorem boundaryDist_eq_norm_deriv_mul_iff_isQuasihyperbolicIsometry {Ω Ω' : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hbij : Set.BijOn f Ω Ω') :
    (∀ x ∈ Ω, ∀ y ∈ Ω,
      Metric.quasihyperbolicDist Ω' (f x) (f y) = Metric.quasihyperbolicDist Ω x y) ↔
      (∀ z ∈ Ω,
        Metric.boundaryDist Ω' (f z) = ‖deriv f z‖ * Metric.boundaryDist Ω z) := by
  constructor
  · intro hiso z hz
    have hfz : f z ∈ Ω' := hbij.mapsTo hz
    have hδ : 0 < Metric.boundaryDist Ω z := Metric.boundaryDist_pos_of_isOpen hΩo hΩne hz
    have hδ' : 0 < Metric.boundaryDist Ω' (f z) :=
      Metric.boundaryDist_pos_of_isOpen hΩ'o hΩ'ne hfz
    have hlimΩ : Tendsto (fun w : ℂ ↦ Metric.quasihyperbolicDist Ω z w / dist z w)
        (𝓝[≠] z) (𝓝 (Metric.quasihyperbolicDensity Ω z)) :=
      Metric.tendsto_quasihyperbolicDist_div_dist hΩo hΩc hΩne hz
    have hlimΩ' :
        Tendsto (fun w' : ℂ ↦ Metric.quasihyperbolicDist Ω' (f z) w' / dist (f z) w')
          (𝓝[≠] (f z)) (𝓝 (Metric.quasihyperbolicDensity Ω' (f z))) :=
      Metric.tendsto_quasihyperbolicDist_div_dist hΩ'o hΩ'c hΩ'ne hfz
    have hfdiff : DifferentiableAt ℂ f z := hf.differentiableAt (hΩo.mem_nhds hz)
    have hf_within : Tendsto f (𝓝[≠] z) (𝓝[≠] (f z)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hfdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (hΩo.mem_nhds hz), self_mem_nhdsWithin] with w hw hne
      exact fun heq ↦ hne (hbij.injOn hw hz heq)
    have hcomp_lim :
        Tendsto (fun w : ℂ ↦ Metric.quasihyperbolicDist Ω' (f z) (f w) / dist (f z) (f w))
          (𝓝[≠] z) (𝓝 (Metric.quasihyperbolicDensity Ω' (f z))) :=
      hlimΩ'.comp hf_within
    have hslope : Tendsto (fun w : ℂ ↦ dist (f z) (f w) / dist z w) (𝓝[≠] z)
        (𝓝 ‖deriv f z‖) := by
      have hsl := (continuous_norm.tendsto (deriv f z)).comp hfdiff.hasDerivAt.tendsto_slope
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hne
      simp only [Function.comp_apply, slope_def_field, norm_div, dist_comm (f z) (f w),
        dist_comm z w, dist_eq_norm]
    have hprod_lim :
        Tendsto (fun w : ℂ ↦
          (Metric.quasihyperbolicDist Ω' (f z) (f w) / dist (f z) (f w)) *
            (dist (f z) (f w) / dist z w))
          (𝓝[≠] z) (𝓝 (Metric.quasihyperbolicDensity Ω' (f z) * ‖deriv f z‖)) :=
      hcomp_lim.mul hslope
    have hprod_eq : Tendsto (fun w : ℂ ↦ Metric.quasihyperbolicDist Ω z w / dist z w)
        (𝓝[≠] z) (𝓝 (Metric.quasihyperbolicDensity Ω' (f z) * ‖deriv f z‖)) := by
      refine hprod_lim.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hΩo.mem_nhds hz), self_mem_nhdsWithin] with w hw hne
      have hne' : f w ≠ f z := fun heq ↦ hne (hbij.injOn hw hz heq)
      have hdne : dist (f z) (f w) ≠ 0 := dist_ne_zero.mpr hne'.symm
      rw [hiso z hz w hw, div_mul_div_cancel₀ hdne]
    have heq : Metric.quasihyperbolicDensity Ω z =
        Metric.quasihyperbolicDensity Ω' (f z) * ‖deriv f z‖ :=
      tendsto_nhds_unique hlimΩ hprod_eq
    rw [Metric.quasihyperbolicDensity_def, Metric.quasihyperbolicDensity_def] at heq
    have hδne : Metric.boundaryDist Ω z ≠ 0 := hδ.ne'
    have hδ'ne : Metric.boundaryDist Ω' (f z) ≠ 0 := hδ'.ne'
    field_simp at heq
    linarith
  · intro hbd x hx y hy
    let g : ℂ → ℂ := Function.invFunOn f Ω
    have hg_diff : DifferentiableOn ℂ g Ω' := by
      simpa only [g, hbij.image_eq] using DifferentiableOn.invFunOn hf hΩo hbij.injOn
    have hf_an : AnalyticOnNhd ℂ f Ω := fun z hz ↦ hf.analyticAt (hΩo.mem_nhds hz)
    have hg_an : AnalyticOnNhd ℂ g Ω' := fun w hw ↦ hg_diff.analyticAt (hΩ'o.mem_nhds hw)
    have hf_c1 : ContDiffOn ℝ 1 f Ω := hf_an.contDiffOn_of_completeSpace.restrict_scalars ℝ
    have hg_c1 : ContDiffOn ℝ 1 g Ω' := hg_an.contDiffOn_of_completeSpace.restrict_scalars ℝ
    have hg_maps : MapsTo g Ω' Ω := fun w hw ↦ Function.invFunOn_mem (hbij.surjOn hw)
    have hgf : LeftInvOn g f Ω := hbij.injOn.leftInvOn_invFunOn
    have hfg : RightInvOn g f Ω' := hbij.surjOn.rightInvOn_invFunOn
    have hlam : ∀ z ∈ Ω, 0 < ‖deriv f z‖ := by
      intro z hz
      have hδ' : 0 < Metric.boundaryDist Ω' (f z) :=
        Metric.boundaryDist_pos_of_isOpen hΩ'o hΩ'ne (hbij.mapsTo hz)
      have hne0 : ‖deriv f z‖ ≠ 0 := by
        intro h0
        have hbdz := hbd z hz
        rw [h0, zero_mul] at hbdz
        linarith
      exact lt_of_le_of_ne (norm_nonneg _) hne0.symm
    have hdf : ∀ z ∈ Ω, ∀ v : ℂ, ‖fderiv ℝ f z v‖ = ‖deriv f z‖ * ‖v‖ := by
      intro z hz v
      have hfdiff : DifferentiableAt ℂ f z := hf.differentiableAt (hΩo.mem_nhds hz)
      have hf' := (hfdiff.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hf']
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, norm_mul, mul_comm]
    exact Metric.quasihyperbolicDist_eq_of_c1_diffeo hΩo hΩ'o hf_c1 hg_c1 hbij.mapsTo hg_maps hgf
      hfg hlam hdf hbd hx hy

end Density

/-! ### Regularity along a nearest-boundary segment (`lem:nearest-segment`) -/

section NearestSegment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma nearestSegment_basics {Ω : Set E} (hΩo : IsOpen Ω) (hΩne : Ωᶜ.Nonempty)
    {x ξ : E} (hx : x ∈ Ω) (hξ : ξ ∈ frontier Ω)
    (hdist : dist x ξ = Metric.boundaryDist Ω x) :
    0 < Metric.boundaryDist Ω x ∧
      ‖(Metric.boundaryDist Ω x)⁻¹ • (x - ξ)‖ = 1 ∧
      ξ ∈ Ωᶜ ∧
      x = ξ + (Metric.boundaryDist Ω x) • ((Metric.boundaryDist Ω x)⁻¹ • (x - ξ)) := by
  have hr : 0 < Metric.boundaryDist Ω x := Metric.boundaryDist_pos_of_isOpen hΩo hΩne hx
  have hnorm : ‖x - ξ‖ = Metric.boundaryDist Ω x := by rw [← dist_eq_norm, hdist]
  have hν : ‖(Metric.boundaryDist Ω x)⁻¹ • (x - ξ)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hnorm, inv_mul_cancel₀ hr.ne']
  have hξc : ξ ∈ Ωᶜ := by
    have hnot : ξ ∉ interior Ω := hξ.2
    rwa [hΩo.interior_eq] at hnot
  have hxeq :
      x = ξ + (Metric.boundaryDist Ω x) • ((Metric.boundaryDist Ω x)⁻¹ • (x - ξ)) := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  exact ⟨hr, hν, hξc, hxeq⟩

/-- Along a segment from a nearest boundary point $\xi \in \partial\Omega$ to $x \in \Omega$,
every interior point $z_t = \xi + t \nu$ ($0 < t < \delta_\Omega(x)$) lies in $\Omega$, has
$\delta_\Omega(z_t) = t$, and has $\xi$ as its unique nearest boundary point (`lem:nearest-segment`,
parts (a)–(c)). -/
theorem unique_nearest_boundary_on_segment {Ω : Set E} (hΩo : IsOpen Ω) (hΩne : Ωᶜ.Nonempty)
    {x ξ : E} (hx : x ∈ Ω) (hξ : ξ ∈ frontier Ω)
    (hdist : dist x ξ = Metric.boundaryDist Ω x)
    {t : ℝ} (ht0 : 0 < t) (htr : t < Metric.boundaryDist Ω x) :
    let r := Metric.boundaryDist Ω x
    let ν := r⁻¹ • (x - ξ)
    let z := ξ + t • ν
    z ∈ Ω ∧ Metric.boundaryDist Ω z = t ∧
      ∀ η ∈ frontier Ω, dist z η = t → η = ξ := by
  intro r ν z
  obtain ⟨hr, hν, hξc, hxeq⟩ := nearestSegment_basics hΩo hΩne hx hξ hdist
  have hxz : dist x z = r - t := by
    have hdiff : x - z = (r - t) • ν := by
      dsimp only [z]
      nth_rw 1 [hxeq]
      rw [sub_smul]
      abel
    rw [dist_eq_norm, hdiff, norm_smul, hν, mul_one, Real.norm_of_nonneg (sub_pos.mpr htr).le]
  have hzmem : z ∈ Ω := by
    by_contra hznot
    have hle : r ≤ dist x z := Metric.boundaryDist_le_dist_of_notMem hznot
    rw [hxz] at hle
    linarith
  have hzbd : Metric.boundaryDist Ω z = t := by
    refine le_antisymm ?_ ?_
    · have hle : Metric.boundaryDist Ω z ≤ dist z ξ :=
        Metric.boundaryDist_le_dist_of_notMem hξc
      have hdzξ : dist z ξ = t := by
        rw [dist_eq_norm, show z - ξ = t • ν from by simp [z], norm_smul, hν, mul_one,
          Real.norm_of_nonneg ht0.le]
      exact hle.trans_eq hdzξ
    · rw [Metric.boundaryDist_def, Metric.le_infDist hΩne]
      intro η hη
      have hrle : r ≤ dist x η := Metric.boundaryDist_le_dist_of_notMem hη
      have htri : dist x η ≤ dist x z + dist z η := dist_triangle x z η
      rw [hxz] at htri
      linarith
  refine ⟨hzmem, hzbd, fun η hη hηdist ↦ ?_⟩
  have hηc : η ∈ Ωᶜ := by
    have hnot : η ∉ interior Ω := hη.2
    rwa [hΩo.interior_eq] at hnot
  have hrle : r ≤ ‖x - η‖ := by
    rw [← dist_eq_norm]
    exact Metric.boundaryDist_le_dist_of_notMem hηc
  have hux : x - η = (r - t) • ν + (z - η) := by
    dsimp only [z]
    nth_rw 1 [hxeq]
    rw [sub_smul]
    abel
  have hnorm_u : ‖z - η‖ = t := by rwa [← dist_eq_norm]
  have hr2 : r ^ 2 ≤ ‖(r - t) • ν + (z - η)‖ ^ 2 := by
    rw [← hux]
    exact pow_le_pow_left₀ hr.le hrle 2
  have hexp : ‖(r - t) • ν + (z - η)‖ ^ 2 =
      (r - t) ^ 2 + 2 * (r - t) * ⟪ν, z - η⟫ + t ^ 2 := by
    rw [norm_add_sq_real, norm_smul, hν, mul_one, Real.norm_of_nonneg (sub_pos.mpr htr).le,
      hnorm_u, real_inner_smul_left]
    ring
  rw [hexp] at hr2
  have hr_split : r ^ 2 = (r - t) ^ 2 + 2 * (r - t) * t + t ^ 2 := by ring
  have hrt_pos : 0 < r - t := sub_pos.mpr htr
  have hinner_ge : t ≤ ⟪ν, z - η⟫ := by
    have hmul : 2 * (r - t) * t ≤ 2 * (r - t) * ⟪ν, z - η⟫ := by linarith
    exact le_of_mul_le_mul_left hmul (by linarith)
  have hdiff_sq : ‖(z - η) - t • ν‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hnorm_u, norm_smul, hν, mul_one, Real.norm_of_nonneg ht0.le,
      real_inner_smul_right]
    rw [real_inner_comm] at hinner_ge
    nlinarith only [hinner_ge, ht0]
  have hdiff_zero : (z - η) - t • ν = 0 := by
    rw [← norm_eq_zero]
    have hnn := norm_nonneg ((z - η) - t • ν)
    nlinarith only [hdiff_sq, hnn]
  have hzeq : z - η = t • ν := sub_eq_zero.mp hdiff_zero
  have hξη : ξ - η = 0 := by
    calc ξ - η = (ξ + t • ν - η) - t • ν := by abel
      _ = 0 := by dsimp only [z] at hzeq; rw [hzeq, sub_self]
  exact (sub_eq_zero.mp hξη).symm

/-- Along a segment from a nearest boundary point $\xi \in \partial\Omega$ to $x \in \Omega$, the
boundary distance function $\delta_\Omega$ is Fréchet differentiable at every interior point
$z_t = \xi + t \nu$ ($0 < t < \delta_\Omega(x)$) with derivative `toDualMap ℝ E ν` (valid in any
real inner product space without completeness). -/
theorem hasFDerivAt_boundaryDist_on_segment {Ω : Set E} (hΩo : IsOpen Ω) (hΩne : Ωᶜ.Nonempty)
    {x ξ : E} (hx : x ∈ Ω) (hξ : ξ ∈ frontier Ω)
    (hdist : dist x ξ = Metric.boundaryDist Ω x)
    {t : ℝ} (ht0 : 0 < t) (htr : t < Metric.boundaryDist Ω x) :
    let r := Metric.boundaryDist Ω x
    let ν := r⁻¹ • (x - ξ)
    let z := ξ + t • ν
    HasFDerivAt (Metric.boundaryDist Ω) (InnerProductSpace.toDualMap ℝ E ν) z := by
  intro r ν z
  obtain ⟨hr, hν, hξc, hxeq⟩ := nearestSegment_basics hΩo hΩne hx hξ hdist
  obtain ⟨hzmem, hzbd, _⟩ := unique_nearest_boundary_on_segment hΩo hΩne hx hξ hdist ht0 htr
  have hnorm_zξ : ‖z - ξ‖ = t := by
    rw [show z - ξ = t • ν from by simp [z], norm_smul, hν, mul_one,
      Real.norm_of_nonneg ht0.le]
  have hsq_deriv : HasFDerivAt (fun y : E ↦ ‖y - ξ‖ ^ 2) (2 • innerSL ℝ (z - ξ)) z := by
    have hid : HasFDerivAt (fun y : E ↦ y - ξ) (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).sub_const ξ
    simpa using hid.norm_sq
  have hsqrt_deriv :
      HasFDerivAt (fun y : E ↦ ‖y - ξ‖) (InnerProductSpace.toDualMap ℝ E ν) z := by
    have ht2_pos : 0 < ‖z - ξ‖ ^ 2 := by rw [hnorm_zξ]; positivity
    have hcomp := (Real.hasDerivAt_sqrt ht2_pos.ne').comp_hasFDerivAt z hsq_deriv
    have heq_fun :
        ((fun x : ℝ ↦ √x) ∘ fun y : E ↦ ‖y - ξ‖ ^ 2) = fun y ↦ ‖y - ξ‖ :=
      funext fun y ↦ Real.sqrt_sq (norm_nonneg _)
    have heq_deriv : (1 / (2 * Real.sqrt (‖z - ξ‖ ^ 2))) • (2 • innerSL ℝ (z - ξ)) =
        InnerProductSpace.toDualMap ℝ E ν := by
      ext h
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
        InnerProductSpace.toDualMap_apply_apply]
      rw [hnorm_zξ, Real.sqrt_sq ht0.le, show z - ξ = t • ν from by simp [z],
        real_inner_smul_left]
      have htne : t ≠ 0 := ht0.ne'
      change 1 / (2 * t) * (2 • (t * ⟪ν, h⟫)) = ⟪ν, h⟫
      rw [nsmul_eq_mul]
      push_cast
      field_simp
    rwa [heq_fun, heq_deriv] at hcomp
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let ε₁ : ℝ := min ε 1
  have hε₁ : 0 < ε₁ := lt_min hε zero_lt_one
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  have hε₁_le_one : ε₁ ≤ 1 := min_le_right _ _
  have hupper_ev :
      ∀ᶠ h in 𝓝 (0 : E), ‖z + h - ξ‖ - t - ⟪ν, h⟫ ≤ ε₁ * ‖h‖ := by
    have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hsqrt_deriv).bound hε₁
    filter_upwards [ho] with h hh
    rw [hnorm_zξ, InnerProductSpace.toDualMap_apply_apply, Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh
  obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.eventually_nhds_iff_ball.mp hupper_ev
  let C₀ : ℝ := (r / (r - t)) * (3 * (2 * t + 3))
  have hC₀_nonneg : 0 ≤ C₀ := by
    have hrt : 0 < r - t := sub_pos.mpr htr
    positivity
  let δ : ℝ := min δ₁ (min (t / 4) (min (ε₁ / 2) ((ε₁ * t / 2) ^ 2 / (4 * C₀ + 1))))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min (by linarith) (lt_min (by linarith) (by positivity)))
  refine Metric.eventually_nhds_iff_ball.mpr ⟨δ, hδ, fun h hh ↦ ?_⟩
  rw [mem_ball_zero_iff] at hh
  have hupper : Metric.boundaryDist Ω (z + h) - Metric.boundaryDist Ω z -
      (InnerProductSpace.toDualMap ℝ E ν) h ≤ ε₁ * ‖h‖ := by
    rw [hzbd, InnerProductSpace.toDualMap_apply_apply]
    have hh₁ : dist h 0 < δ₁ := by
      rw [dist_zero_right]
      exact hh.trans_le (min_le_left _ _)
    have hle_dist : Metric.boundaryDist Ω (z + h) ≤ ‖z + h - ξ‖ := by
      rw [← dist_eq_norm]
      exact Metric.boundaryDist_le_dist_of_notMem hξc
    linarith [hδ₁_ball h hh₁]
  have hlower : -(ε₁ * ‖h‖) ≤ Metric.boundaryDist Ω (z + h) - Metric.boundaryDist Ω z -
      (InnerProductSpace.toDualMap ℝ E ν) h := by
    rw [hzbd, InnerProductSpace.toDualMap_apply_apply]
    rcases eq_or_ne h 0 with rfl | hhne
    · rw [add_zero, hzbd]
      simp
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hhne
    have hh_t4 : ‖h‖ < t / 4 := hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hh_ε : ‖h‖ < ε₁ / 2 :=
      hh.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hh_one : ‖h‖ < 1 := hh_ε.trans_le (by linarith)
    have hh_C₀ : ‖h‖ < (ε₁ * t / 2) ^ 2 / (4 * C₀ + 1) :=
      hh.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    let d : ℝ := Metric.boundaryDist Ω (z + h)
    have hd_lt : d < d + ‖h‖ ^ 2 := lt_add_of_pos_right d (sq_pos_of_pos hh_pos)
    obtain ⟨η, hηc, hη_dist⟩ := (Metric.infDist_lt_iff hΩne).mp hd_lt
    let u : E := z - η
    let s : ℝ := ‖u‖
    have hu_h : dist (z + h) η = ‖u + h‖ := by
      rw [dist_eq_norm]
      congr 1
      dsimp only [u]
      abel
    rw [hu_h] at hη_dist
    have hd_le_t : d ≤ t + ‖h‖ := by
      have h1 : d ≤ ‖z + h - ξ‖ := by
        rw [← dist_eq_norm]
        exact Metric.boundaryDist_le_dist_of_notMem hξc
      have h2 : ‖z + h - ξ‖ ≤ ‖z - ξ‖ + ‖h‖ := by
        rw [show z + h - ξ = (z - ξ) + h by abel]
        exact norm_add_le _ _
      linarith [hnorm_zξ]
    have hs_ge : t ≤ s := by
      rw [← hzbd]
      exact (Metric.boundaryDist_le_dist_of_notMem hηc).trans_eq (dist_eq_norm z η)
    have hs_le : s ≤ t + 2 * ‖h‖ + ‖h‖ ^ 2 := by
      have htri : ‖u‖ ≤ ‖u + h‖ + ‖h‖ := by
        calc ‖u‖ = ‖(u + h) - h‖ := by simp
          _ ≤ ‖u + h‖ + ‖h‖ := norm_sub_le _ _
      linarith
    have hs_le3 : s - t ≤ 3 * ‖h‖ := by
      have hh2 : ‖h‖ ^ 2 ≤ ‖h‖ := by nlinarith
      linarith
    have hs2_t2 : s ^ 2 - t ^ 2 ≤ 3 * (2 * t + 3) * ‖h‖ := by
      have hs_add : s + t ≤ 2 * t + 3 := by nlinarith
      have hfact : s ^ 2 - t ^ 2 = (s - t) * (s + t) := by ring
      rw [hfact]
      nlinarith
    have hux : x - η = (r - t) • ν + u := by
      dsimp only [u, z]
      nth_rw 1 [hxeq]
      rw [sub_smul]
      abel
    have hrle : r ≤ ‖x - η‖ :=
      (Metric.boundaryDist_le_dist_of_notMem hηc).trans_eq (dist_eq_norm x η)
    have hr2 : r ^ 2 ≤ ‖(r - t) • ν + u‖ ^ 2 := by
      rw [← hux]
      exact pow_le_pow_left₀ hr.le hrle 2
    have hrt_pos : 0 < r - t := sub_pos.mpr htr
    have hexp1 :
        ‖(r - t) • ν + u‖ ^ 2 = (r - t) ^ 2 + 2 * (r - t) * ⟪ν, u⟫ + s ^ 2 := by
      rw [norm_add_sq_real, norm_smul, hν, mul_one, Real.norm_of_nonneg hrt_pos.le,
        real_inner_smul_left]
      dsimp only [s]
      ring
    rw [hexp1] at hr2
    have hr_split : r ^ 2 = (r - t) ^ 2 + 2 * (r - t) * t + t ^ 2 := by ring
    have hinner_diff : 2 * (r - t) * (t - ⟪ν, u⟫) ≤ s ^ 2 - t ^ 2 := by linarith
    let w : E := u - t • ν
    have hw_sq_mul : (r - t) * ‖w‖ ^ 2 ≤ r * (s ^ 2 - t ^ 2) := by
      have hw_exp : ‖w‖ ^ 2 = (s ^ 2 - t ^ 2) + 2 * t * (t - ⟪ν, u⟫) := by
        dsimp only [w, s]
        rw [norm_sub_sq_real, norm_smul, hν, mul_one, Real.norm_of_nonneg ht0.le,
          real_inner_smul_right, real_inner_comm u ν]
        ring
      have h1 :
          (r - t) * ‖w‖ ^ 2 =
            (r - t) * (s ^ 2 - t ^ 2) + t * (2 * (r - t) * (t - ⟪ν, u⟫)) := by
        rw [hw_exp]; ring
      have h2 : t * (2 * (r - t) * (t - ⟪ν, u⟫)) ≤ t * (s ^ 2 - t ^ 2) :=
        mul_le_mul_of_nonneg_left hinner_diff ht0.le
      linarith
    have hw_sq_le : ‖w‖ ^ 2 ≤ C₀ * ‖h‖ := by
      have hdiv : ‖w‖ ^ 2 ≤ (r / (r - t)) * (s ^ 2 - t ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hrt_pos, mul_comm]
        exact hw_sq_mul
      have hmul : (r / (r - t)) * (s ^ 2 - t ^ 2) ≤ C₀ * ‖h‖ := by
        dsimp only [C₀]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hs2_t2 (div_nonneg hr.le hrt_pos.le)
      exact hdiv.trans hmul
    have hw_bound : 2 * ‖w‖ ≤ ε₁ * t / 2 := by
      have h4w : (2 * ‖w‖) ^ 2 ≤ (ε₁ * t / 2) ^ 2 := by
        have h1 : 4 * C₀ * ‖h‖ ≤ (4 * C₀ + 1) * ‖h‖ := by nlinarith only [hh_pos]
        have h2 : (4 * C₀ + 1) * ‖h‖ ≤ (ε₁ * t / 2) ^ 2 := by
          rw [← le_div_iff₀' (by positivity)]
          exact hh_C₀.le
        nlinarith only [hw_sq_le, h1, h2]
      exact (abs_le_of_sq_le_sq' h4w (by positivity)).2
    have hinner_vh : |⟪ν, h⟫| ≤ ‖h‖ := by
      have h := abs_real_inner_le_norm ν h
      rwa [hν, one_mul] at h
    have hinner_wh : -‖w‖ * ‖h‖ ≤ ⟪w, h⟫ := by
      have h := (abs_le.mp (abs_real_inner_le_norm w h)).1
      linarith
    have huh_sq : (t + ⟪ν, h⟫) ^ 2 - 2 * ‖w‖ * ‖h‖ ≤ ‖u + h‖ ^ 2 := by
      have hu_eq : u = t • ν + w := by dsimp only [w]; abel
      have h1 : ‖u + h‖ ^ 2 = s ^ 2 + 2 * (t * ⟪ν, h⟫ + ⟪w, h⟫) + ‖h‖ ^ 2 := by
        rw [norm_add_sq_real]
        nth_rw 2 [hu_eq]
        rw [inner_add_left, real_inner_smul_left]
      have hs2_ge : t ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ ht0.le hs_ge 2
      have hvh2_le : ⟪ν, h⟫ ^ 2 ≤ ‖h‖ ^ 2 := by
        rw [← sq_abs ⟪ν, h⟫]
        exact pow_le_pow_left₀ (abs_nonneg _) hinner_vh 2
      have hcross : -2 * ‖w‖ * ‖h‖ ≤ 2 * ⟪w, h⟫ := by linarith
      calc (t + ⟪ν, h⟫) ^ 2 - 2 * ‖w‖ * ‖h‖
          = t ^ 2 + 2 * t * ⟪ν, h⟫ + ⟪ν, h⟫ ^ 2 - 2 * ‖w‖ * ‖h‖ := by ring
        _ ≤ s ^ 2 + 2 * t * ⟪ν, h⟫ + ‖h‖ ^ 2 + 2 * ⟪w, h⟫ := by linarith
        _ = s ^ 2 + 2 * (t * ⟪ν, h⟫ + ⟪w, h⟫) + ‖h‖ ^ 2 := by ring
        _ = ‖u + h‖ ^ 2 := h1.symm
    let a : ℝ := t + ⟪ν, h⟫ - (ε₁ / 2) * ‖h‖
    have ha_pos : 0 ≤ a := by
      have h1 : -‖h‖ ≤ ⟪ν, h⟫ := (abs_le.mp hinner_vh).1
      have hεh : (ε₁ / 2) * ‖h‖ ≤ (1 / 2) * (t / 4) :=
        mul_le_mul (by linarith only [hε₁_le_one]) hh_t4.le hh_pos.le (by positivity)
      dsimp only [a]
      linarith only [h1, hh_t4, hεh, ht0]
    have ha_sq : a ^ 2 ≤ (t + ⟪ν, h⟫) ^ 2 - 2 * ‖w‖ * ‖h‖ := by
      have ht_vh : 3 * t / 4 ≤ t + ⟪ν, h⟫ := by
        have h1 : -‖h‖ ≤ ⟪ν, h⟫ := (abs_le.mp hinner_vh).1
        linarith only [h1, hh_t4]
      have ha_exp : a ^ 2 = (t + ⟪ν, h⟫) ^ 2 - ε₁ * (t + ⟪ν, h⟫) * ‖h‖ +
          (ε₁ / 2) ^ 2 * ‖h‖ ^ 2 := by
        dsimp only [a]; ring
      have hterm1 : ε₁ * (3 * t / 4) * ‖h‖ ≤ ε₁ * (t + ⟪ν, h⟫) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_vh hε₁.le) hh_pos.le
      have hterm2 : (ε₁ / 2) ^ 2 * ‖h‖ ^ 2 ≤ ε₁ * (t / 4) * ‖h‖ := by
        have hε_sq : (ε₁ / 2) ^ 2 ≤ ε₁ / 4 := by nlinarith only [hε₁, hε₁_le_one]
        have hmul1 : (ε₁ / 2) ^ 2 * ‖h‖ ≤ (ε₁ / 4) * (t / 4) :=
          mul_le_mul hε_sq hh_t4.le hh_pos.le (by positivity)
        have hmul2 : (ε₁ / 4) * (t / 4) ≤ ε₁ * (t / 4) := by nlinarith only [hε₁, ht0]
        have hmul3 : (ε₁ / 2) ^ 2 * ‖h‖ ≤ ε₁ * (t / 4) := hmul1.trans hmul2
        rw [sq ‖h‖, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hmul3 hh_pos.le
      have hterm3 : 2 * ‖w‖ * ‖h‖ ≤ ε₁ * (t / 2) * ‖h‖ := by
        have h : 2 * ‖w‖ ≤ ε₁ * (t / 2) := by linarith only [hw_bound]
        exact mul_le_mul_of_nonneg_right h hh_pos.le
      linarith only [ha_exp, hterm1, hterm2, hterm3]
    have ha_le_uh : a ≤ ‖u + h‖ := by
      have ha2 : a ^ 2 ≤ ‖u + h‖ ^ 2 := ha_sq.trans huh_sq
      have huh_nn := norm_nonneg (u + h)
      nlinarith only [ha2, ha_pos, huh_nn]
    have hh2_le : ‖h‖ ^ 2 ≤ (ε₁ / 2) * ‖h‖ := by nlinarith only [hh_pos, hh_ε]
    dsimp only [d, a] at ha_le_uh hη_dist
    linarith only [ha_le_uh, hη_dist, hh2_le]
  have hε_mul : ε₁ * ‖h‖ ≤ ε * ‖h‖ :=
    mul_le_mul_of_nonneg_right hε₁_le (norm_nonneg h)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith only [hlower, hε_mul], by linarith only [hupper, hε_mul]⟩

/-- Along a segment from a nearest boundary point $\xi \in \partial\Omega$ to $x \in \Omega$, the
boundary distance function $\delta_\Omega$ has gradient $\nu = \delta_\Omega(x)^{-1}(x - \xi)$ at
every interior point $z_t = \xi + t \nu$ ($0 < t < \delta_\Omega(x)$) (`lem:nearest-segment`,
part (d)). -/
theorem hasGradientAt_boundaryDist_on_segment [CompleteSpace E] {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩne : Ωᶜ.Nonempty) {x ξ : E} (hx : x ∈ Ω) (hξ : ξ ∈ frontier Ω)
    (hdist : dist x ξ = Metric.boundaryDist Ω x) {t : ℝ} (ht0 : 0 < t)
    (htr : t < Metric.boundaryDist Ω x) :
    let r := Metric.boundaryDist Ω x
    let ν := r⁻¹ • (x - ξ)
    let z := ξ + t • ν
    HasGradientAt (Metric.boundaryDist Ω) ν z := by
  intro r ν z
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_boundaryDist_on_segment hΩo hΩne hx hξ hdist ht0 htr

/-- Combined statement of `lem:nearest-segment`: for $x \in \Omega$, $\xi \in \partial\Omega$ with
$\|x - \xi\| = \delta_\Omega(x) = r$, $\nu = r^{-1}(x - \xi)$, and $0 < t < r$, the point
$z_t = \xi + t \nu$ satisfies $z_t \in \Omega$, $\delta_\Omega(z_t) = t$, $\xi$ is the unique
nearest boundary point to $z_t$, and $\delta_\Omega$ is differentiable at $z_t$ with
$\nabla \delta_\Omega(z_t) = \nu$. -/
theorem boundaryDist_and_gradient_on_segment [CompleteSpace E] {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩne : Ωᶜ.Nonempty) {x ξ : E} (hx : x ∈ Ω) (hξ : ξ ∈ frontier Ω)
    (hdist : dist x ξ = Metric.boundaryDist Ω x) {t : ℝ} (ht0 : 0 < t)
    (htr : t < Metric.boundaryDist Ω x) :
    let r := Metric.boundaryDist Ω x
    let ν := r⁻¹ • (x - ξ)
    let z := ξ + t • ν
    z ∈ Ω ∧ Metric.boundaryDist Ω z = t ∧
      (∀ η ∈ frontier Ω, dist z η = t → η = ξ) ∧
      HasGradientAt (Metric.boundaryDist Ω) ν z ∧
      DifferentiableAt ℝ (Metric.boundaryDist Ω) z ∧
      gradient (Metric.boundaryDist Ω) z = ν := by
  intro r ν z
  obtain ⟨hzmem, hzbd, huniq⟩ :=
    unique_nearest_boundary_on_segment hΩo hΩne hx hξ hdist ht0 htr
  have hgrad := hasGradientAt_boundaryDist_on_segment hΩo hΩne hx hξ hdist ht0 htr
  exact ⟨hzmem, hzbd, huniq, hgrad, hgrad.differentiableAt, hgrad.gradient⟩

end NearestSegment

/-! ### The differential and vector identities (`lem:identity`) -/

section DifferentialIdentity

/-- For a function $f$ holomorphic on an open set $\Omega \subseteq \mathbb{C}$ with
$f'(z) \neq 0$ at $z \in \Omega$, the gradient of $w \mapsto \log \|f'(w)\|$ at $z$ is
$\overline{f''(z) / f'(z)}$. -/
theorem hasGradientAt_log_norm_deriv {Ω : Set ℂ} (hΩo : IsOpen Ω) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) {z : ℂ} (hz : z ∈ Ω) (hd : deriv f z ≠ 0) :
    HasGradientAt (fun w : ℂ ↦ Real.log ‖deriv f w‖)
      (star (deriv (deriv f) z / deriv f z)) z := by
  have hf_an : AnalyticAt ℂ f z := hf.analyticAt (hΩo.mem_nhds hz)
  have hdf_diff : DifferentiableAt ℂ (deriv f) z := hf_an.deriv.differentiableAt
  have hdf_fderiv : HasFDerivAt (deriv f)
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv f) z)).restrictScalars ℝ) z :=
    hdf_diff.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hsq_deriv : HasFDerivAt (fun w : ℂ ↦ ‖deriv f w‖ ^ 2)
      ((2 • innerSL ℝ (deriv f z)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv f) z)).restrictScalars ℝ)) z :=
    hdf_fderiv.norm_sq
  have hnorm2_pos : 0 < ‖deriv f z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hlog_sq : HasFDerivAt (fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (‖deriv f w‖ ^ 2))
      ((1 / 2 : ℝ) • ((‖deriv f z‖ ^ 2)⁻¹ •
        ((2 • innerSL ℝ (deriv f z)).comp
          ((ContinuousLinearMap.toSpanSingleton ℂ
            (deriv (deriv f) z)).restrictScalars ℝ)))) z :=
    ((Real.hasDerivAt_log hnorm2_pos.ne').comp_hasFDerivAt z hsq_deriv).const_mul (1 / 2 : ℝ)
  have heq_fun : (fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (‖deriv f w‖ ^ 2)) =
      fun w : ℂ ↦ Real.log ‖deriv f w‖ := by
    ext w
    rw [Real.log_pow]
    ring
  have heq_grad :
      ((1 / 2 : ℝ) • ((‖deriv f z‖ ^ 2)⁻¹ •
        ((2 • innerSL ℝ (deriv f z)).comp
          ((ContinuousLinearMap.toSpanSingleton ℂ
            (deriv (deriv f) z)).restrictScalars ℝ)))) =
        InnerProductSpace.toDual ℝ ℂ (star (deriv (deriv f) z / deriv f z)) := by
    ext h
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, Complex.inner,
      starRingEnd_apply, star_star]
    have hmul_conj : deriv f z * star (deriv f z) = (‖deriv f z‖ ^ 2 : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hdiv_eq : (deriv (deriv f) z / deriv f z) =
        deriv (deriv f) z * star (deriv f z) / (‖deriv f z‖ ^ 2 : ℂ) := by
      have hnorm_ne : (‖deriv f z‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hnorm2_pos.ne'
      rw [div_eq_div_iff hd hnorm_ne, ← hmul_conj]
      ring
    rw [hdiv_eq]
    have hre_eq : (h * (deriv (deriv f) z * star (deriv f z) / (‖deriv f z‖ ^ 2 : ℂ))).re =
        (‖deriv f z‖ ^ 2)⁻¹ * (h * deriv (deriv f) z * star (deriv f z)).re := by
      rw [show h * (deriv (deriv f) z * star (deriv f z) / (‖deriv f z‖ ^ 2 : ℂ)) =
          ((‖deriv f z‖ ^ 2)⁻¹ : ℝ) • (h * deriv (deriv f) z * star (deriv f z)) by
        rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
        ring]
      rw [Complex.smul_re, smul_eq_mul]
    rw [hre_eq, nsmul_eq_mul]
    push_cast
    ring
  rw [hasGradientAt_iff_hasFDerivAt, ← heq_fun, ← heq_grad]
  exact hlog_sq

/-- **Differential identity (`lem:identity`, first statement)**: if $f : \Omega \to \Omega'$ is a
holomorphic bijection between open proper subsets of $\mathbb{C}$ satisfying
$\delta_{\Omega'}(f(z)) = \|f'(z)\| \delta_\Omega(z)$, then at every differentiability point
$z \in \Omega$ of $\delta_\Omega$, writing $u(w) = \log \|f'(w)\|$,
$$\langle \nabla\delta_\Omega(z), \nabla u(z) \rangle_{\mathbb{R}} =
-\frac{\delta_\Omega(z)}{2} \|\nabla u(z)\|^2.$$ -/
theorem differential_identity {Ω Ω' : Set ℂ} (hΩo : IsOpen Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'ne : Ω'ᶜ.Nonempty) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hbij : Set.BijOn f Ω Ω')
    (hbd : ∀ z ∈ Ω, Metric.boundaryDist Ω' (f z) = ‖deriv f z‖ * Metric.boundaryDist Ω z)
    {z : ℂ} (hz : z ∈ Ω) (hdiff : DifferentiableAt ℝ (Metric.boundaryDist Ω) z) :
    let u := fun w : ℂ ↦ Real.log ‖deriv f w‖
    ⟪gradient (Metric.boundaryDist Ω) z, gradient u z⟫ =
      -(Metric.boundaryDist Ω z / 2) * ‖gradient u z‖ ^ 2 := by
  intro u
  have hfz : f z ∈ Ω' := hbij.mapsTo hz
  have hδ : 0 < Metric.boundaryDist Ω z := Metric.boundaryDist_pos_of_isOpen hΩo hΩne hz
  have hδ' : 0 < Metric.boundaryDist Ω' (f z) :=
    Metric.boundaryDist_pos_of_isOpen hΩ'o hΩ'ne hfz
  have hd_ne : deriv f z ≠ 0 := by
    intro hd0
    have heq := hbd z hz
    rw [hd0, norm_zero, zero_mul] at heq
    linarith
  have hd_pos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr hd_ne
  let g : ℂ → ℂ := Function.invFunOn f Ω
  have hg_diff : DifferentiableOn ℂ g Ω' := by
    simpa only [g, hbij.image_eq] using DifferentiableOn.invFunOn hf hΩo hbij.injOn
  have hg_maps : MapsTo g Ω' Ω := fun w hw ↦ Function.invFunOn_mem (hbij.surjOn hw)
  have hf_an : AnalyticAt ℂ f z := hf.analyticAt (hΩo.mem_nhds hz)
  have hdf_diff_at : DifferentiableAt ℂ (deriv f) z := hf_an.deriv.differentiableAt
  have hprod_diff :
      DifferentiableAt ℝ (fun w : ℂ ↦ ‖deriv f w‖ * Metric.boundaryDist Ω w) z :=
    ((hdf_diff_at.restrictScalars ℝ).norm ℂ hd_ne).mul hdiff
  have hδ'_diff : DifferentiableAt ℝ (Metric.boundaryDist Ω') (f z) := by
    have hg_at : DifferentiableAt ℝ g (f z) :=
      (hg_diff.differentiableAt (hΩ'o.mem_nhds hfz)).restrictScalars ℝ
    have hgf : g (f z) = z := hbij.injOn.leftInvOn_invFunOn hz
    have hprod_diff' : DifferentiableAt ℝ
        (fun w : ℂ ↦ ‖deriv f w‖ * Metric.boundaryDist Ω w) (g (f z)) := by
      rwa [hgf]
    have hcomp_diff : DifferentiableAt ℝ
        (fun w' : ℂ ↦ ‖deriv f (g w')‖ * Metric.boundaryDist Ω (g w')) (f z) :=
      hprod_diff'.comp (f z) hg_at
    refine hcomp_diff.congr_of_eventuallyEq ?_
    filter_upwards [hΩ'o.mem_nhds hfz] with w' hw'
    have hfgw : f (g w') = w' := hbij.surjOn.rightInvOn_invFunOn hw'
    have hbd_gw := hbd (g w') (hg_maps hw')
    rwa [hfgw] at hbd_gw
  have hnorm_grad_Ω : ‖gradient (Metric.boundaryDist Ω) z‖ = 1 := by
    have hnotcl : z ∉ closure (Ωᶜ) := by
      rw [hΩo.isClosed_compl.closure_eq]
      exact Set.notMem_compl_iff.mpr hz
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact TauCeti.norm_fderiv_infDist_eq_one hΩne hnotcl hdiff
  have hnorm_grad_Ω' : ‖gradient (Metric.boundaryDist Ω') (f z)‖ = 1 := by
    have hnotcl' : f z ∉ closure (Ω'ᶜ) := by
      rw [hΩ'o.isClosed_compl.closure_eq]
      exact Set.notMem_compl_iff.mpr hfz
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact TauCeti.norm_fderiv_infDist_eq_one hΩ'ne hnotcl' hδ'_diff
  let v' : ℂ := gradient (Metric.boundaryDist Ω') (f z)
  have hf_at : DifferentiableAt ℂ f z := hf.differentiableAt (hΩo.mem_nhds hz)
  have hgrad_comp : HasGradientAt (fun w : ℂ ↦ Metric.boundaryDist Ω' (f w))
      (star (deriv f z) * v') z := by
    have hf_fderiv : HasFDerivAt f
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ) z :=
      hf_at.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hcomp := hδ'_diff.hasGradientAt.hasFDerivAt.comp z hf_fderiv
    have heq_fderiv :
        (InnerProductSpace.toDual ℝ ℂ v').comp
            ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ) =
          InnerProductSpace.toDual ℝ ℂ (star (deriv f z) * v') := by
      ext h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, InnerProductSpace.toDual_apply_apply,
        smul_eq_mul, Complex.inner, starRingEnd_apply]
      rw [star_mul, star_star]
      ring_nf
    rw [hasGradientAt_iff_hasFDerivAt, ← heq_fderiv]
    exact hcomp
  have hu_grad : HasGradientAt u (gradient u z) z :=
    (hasGradientAt_log_norm_deriv hΩo hf hz hd_ne).differentiableAt.hasGradientAt
  have hnorm_deriv_grad : HasGradientAt (fun w : ℂ ↦ ‖deriv f w‖)
      (‖deriv f z‖ • gradient u z) z := by
    have hexp_grad : HasGradientAt (fun w : ℂ ↦ Real.exp (u w))
        (Real.exp (u z) • gradient u z) z := by
      have hcomp := (Real.hasDerivAt_exp (u z)).comp_hasFDerivAt z hu_grad.hasFDerivAt
      have heq : InnerProductSpace.toDual ℝ ℂ (Real.exp (u z) • gradient u z) =
          Real.exp (u z) • InnerProductSpace.toDual ℝ ℂ (gradient u z) := map_smul _ _ _
      rw [hasGradientAt_iff_hasFDerivAt, heq]
      exact hcomp
    have hnorm_ev :
        (fun w : ℂ ↦ ‖deriv f w‖) =ᶠ[𝓝 z] fun w : ℂ ↦ Real.exp (u w) := by
      have hcont : ContinuousAt (fun w : ℂ ↦ ‖deriv f w‖) z :=
        hdf_diff_at.continuousAt.norm
      have hpos_ev : ∀ᶠ w in 𝓝 z, 0 < ‖deriv f w‖ :=
        hcont.eventually (lt_mem_nhds hd_pos)
      filter_upwards [hpos_ev] with w hw
      exact (Real.exp_log hw).symm
    have hgrad' := hexp_grad.congr_of_eventuallyEq hnorm_ev
    simpa only [u, Real.exp_log hd_pos] using hgrad'
  have hgrad_prod : HasGradientAt (fun w : ℂ ↦ ‖deriv f w‖ * Metric.boundaryDist Ω w)
      (‖deriv f z‖ • (gradient (Metric.boundaryDist Ω) z +
        Metric.boundaryDist Ω z • gradient u z)) z := by
    have hprod := hnorm_deriv_grad.hasFDerivAt.mul hdiff.hasGradientAt.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hprod using 1
    ext h
    simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, smul_eq_mul,
      inner_add_left, real_inner_smul_left]
    ring
  have hgrad_eq : star (deriv f z) * v' =
      ‖deriv f z‖ • (gradient (Metric.boundaryDist Ω) z +
        Metric.boundaryDist Ω z • gradient u z) := by
    have hcomp_ev : (fun w : ℂ ↦ ‖deriv f w‖ * Metric.boundaryDist Ω w) =ᶠ[𝓝 z]
        fun w : ℂ ↦ Metric.boundaryDist Ω' (f w) := by
      filter_upwards [hΩo.mem_nhds hz] with w hw
      exact (hbd w hw).symm
    exact (hgrad_comp.congr_of_eventuallyEq hcomp_ev).unique hgrad_prod
  have hnorm_eq : ‖star (deriv f z) * v'‖ =
      ‖‖deriv f z‖ • (gradient (Metric.boundaryDist Ω) z +
        Metric.boundaryDist Ω z • gradient u z)‖ := congrArg norm hgrad_eq
  rw [norm_mul, norm_star, hnorm_grad_Ω', mul_one, norm_smul, Real.norm_of_nonneg hd_pos.le]
    at hnorm_eq
  have hunit :
      ‖gradient (Metric.boundaryDist Ω) z + Metric.boundaryDist Ω z • gradient u z‖ = 1 :=
    mul_left_cancel₀ hd_pos.ne' (by linarith)
  have hsq : ‖gradient (Metric.boundaryDist Ω) z +
      Metric.boundaryDist Ω z • gradient u z‖ ^ 2 = 1 := by
    rw [hunit, one_pow]
  rw [norm_add_sq_real, hnorm_grad_Ω, one_pow, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hδ.le] at hsq
  have hlin :
      2 * Metric.boundaryDist Ω z * ⟪gradient (Metric.boundaryDist Ω) z, gradient u z⟫ =
        -(Metric.boundaryDist Ω z ^ 2 * ‖gradient u z‖ ^ 2) := by
    linarith
  have hδne : Metric.boundaryDist Ω z ≠ 0 := hδ.ne'
  calc ⟪gradient (Metric.boundaryDist Ω) z, gradient u z⟫
      = (2 * Metric.boundaryDist Ω z *
          ⟪gradient (Metric.boundaryDist Ω) z, gradient u z⟫) /
          (2 * Metric.boundaryDist Ω z) := by field_simp
    _ = (-(Metric.boundaryDist Ω z ^ 2 * ‖gradient u z‖ ^ 2)) /
          (2 * Metric.boundaryDist Ω z) := by rw [hlin]
    _ = -(Metric.boundaryDist Ω z / 2) * ‖gradient u z‖ ^ 2 := by field_simp

/-- **Differential identity (`lem:identity`, first statement, from quasihyperbolic isometry)**:
if $f : \Omega \to \Omega'$ is a holomorphic quasihyperbolic isometry between open connected
proper subsets of $\mathbb{C}$, then at every differentiability point $z \in \Omega$ of
$\delta_\Omega$, writing $u(w) = \log \|f'(w)\|$,
$$\langle \nabla\delta_\Omega(z), \nabla u(z) \rangle_{\mathbb{R}} =
-\frac{\delta_\Omega(z)}{2} \|\nabla u(z)\|^2.$$ -/
theorem differential_identity_of_isQuasihyperbolicIsometry {Ω Ω' : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty) (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω')
    (hΩ'ne : Ω'ᶜ.Nonempty) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hbij : Set.BijOn f Ω Ω')
    (hiso : ∀ x ∈ Ω, ∀ y ∈ Ω,
      Metric.quasihyperbolicDist Ω' (f x) (f y) = Metric.quasihyperbolicDist Ω x y)
    {z : ℂ} (hz : z ∈ Ω) (hdiff : DifferentiableAt ℝ (Metric.boundaryDist Ω) z) :
    let u := fun w : ℂ ↦ Real.log ‖deriv f w‖
    ⟪gradient (Metric.boundaryDist Ω) z, gradient u z⟫ =
      -(Metric.boundaryDist Ω z / 2) * ‖gradient u z‖ ^ 2 :=
  differential_identity hΩo hΩne hΩ'o hΩ'ne hf hbij
    ((boundaryDist_eq_norm_deriv_mul_iff_isQuasihyperbolicIsometry hΩo hΩc hΩne hΩ'o hΩ'c
      hΩ'ne hf hbij).mp hiso)
    hz hdiff

/-- **Vector identity (`lem:identity`, second statement)**: if $f : \Omega \to \Omega'$ is a
holomorphic bijection between open proper subsets of $\mathbb{C}$ satisfying
$\delta_{\Omega'}(f(z)) = \|f'(z)\| \delta_\Omega(z)$, then at every differentiability point
$z \in \Omega$ of $\delta_\Omega$ where $P(z) = f''(z)/f'(z) \neq 0$, setting $q(z) = -2 / P(z)$,
$$\langle \nabla\delta_\Omega(z), q(z) \rangle_{\mathbb{R}} = \delta_\Omega(z).$$ -/
theorem vector_identity {Ω Ω' : Set ℂ} (hΩo : IsOpen Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'ne : Ω'ᶜ.Nonempty) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hbij : Set.BijOn f Ω Ω')
    (hbd : ∀ z ∈ Ω, Metric.boundaryDist Ω' (f z) = ‖deriv f z‖ * Metric.boundaryDist Ω z)
    {z : ℂ} (hz : z ∈ Ω) (hdiff : DifferentiableAt ℝ (Metric.boundaryDist Ω) z)
    (hP : deriv (deriv f) z / deriv f z ≠ 0) :
    let P := deriv (deriv f) z / deriv f z
    let q := -2 / P
    ⟪gradient (Metric.boundaryDist Ω) z, q⟫ = Metric.boundaryDist Ω z := by
  intro P q
  have hfz : f z ∈ Ω' := hbij.mapsTo hz
  have hδ' : 0 < Metric.boundaryDist Ω' (f z) :=
    Metric.boundaryDist_pos_of_isOpen hΩ'o hΩ'ne hfz
  have hd_ne : deriv f z ≠ 0 := by
    intro hd0
    have heq := hbd z hz
    rw [hd0, norm_zero, zero_mul] at heq
    linarith
  have hgrad_u : gradient (fun w : ℂ ↦ Real.log ‖deriv f w‖) z = star P :=
    (hasGradientAt_log_norm_deriv hΩo hf hz hd_ne).gradient
  have hdiff_id := differential_identity hΩo hΩne hΩ'o hΩ'ne hf hbij hbd hz hdiff
  dsimp only at hdiff_id
  rw [hgrad_u, norm_star] at hdiff_id
  have hPnorm_ne : ‖P‖ ≠ 0 := norm_ne_zero_iff.mpr hP
  have hq_eq : q = (-2 / ‖P‖ ^ 2) • star P := by
    dsimp only [q]
    have hmul : P * star P = (‖P‖ ^ 2 : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hnorm2_ne : (‖P‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hPnorm_ne
    rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_pow, div_mul_eq_mul_div, div_eq_div_iff hP hnorm2_ne]
    calc (-2 : ℂ) * (‖P‖ ^ 2 : ℂ) = (-2 : ℂ) * (P * star P) := by rw [hmul]
      _ = (-2 : ℂ) * star P * P := by ring
  rw [hq_eq, real_inner_smul_right, hdiff_id]
  field_simp

/-- **Vector identity (`lem:identity`, second statement, from quasihyperbolic isometry)**: if
$f : \Omega \to \Omega'$ is a holomorphic quasihyperbolic isometry between open connected proper
subsets of $\mathbb{C}$, then at every differentiability point $z \in \Omega$ of $\delta_\Omega$
where $P(z) = f''(z)/f'(z) \neq 0$, setting $q(z) = -2 / P(z)$,
$$\langle \nabla\delta_\Omega(z), q(z) \rangle_{\mathbb{R}} = \delta_\Omega(z).$$ -/
theorem vector_identity_of_isQuasihyperbolicIsometry {Ω Ω' : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty) (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω')
    (hΩ'ne : Ω'ᶜ.Nonempty) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hbij : Set.BijOn f Ω Ω')
    (hiso : ∀ x ∈ Ω, ∀ y ∈ Ω,
      Metric.quasihyperbolicDist Ω' (f x) (f y) = Metric.quasihyperbolicDist Ω x y)
    {z : ℂ} (hz : z ∈ Ω) (hdiff : DifferentiableAt ℝ (Metric.boundaryDist Ω) z)
    (hP : deriv (deriv f) z / deriv f z ≠ 0) :
    let P := deriv (deriv f) z / deriv f z
    let q := -2 / P
    ⟪gradient (Metric.boundaryDist Ω) z, q⟫ = Metric.boundaryDist Ω z :=
  vector_identity hΩo hΩne hΩ'o hΩ'ne hf hbij
    ((boundaryDist_eq_norm_deriv_mul_iff_isQuasihyperbolicIsometry hΩo hΩc hΩne hΩ'o hΩ'c
      hΩ'ne hf hbij).mp hiso)
    hz hdiff hP

end DifferentialIdentity

end

end Arxiv261124282
