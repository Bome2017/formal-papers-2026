module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikel Landajuela, "Robin-Neumann Coupling
   of PINN and FEM Solvers: A Steklov-Poincaré View, with Application to Fluid-Structure
   Interaction with Contact", arXiv:2606.14181 (v1), https://arxiv.org/abs/2606.14181v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuum Steklov Spectra and Large-Added-Mass Asymptotics

This module formalizes under standard Lean axioms the continuum harmonic extensions, boundary
value problems, Dirichlet-to-Neumann (Steklov-Poincaré) eigenvalues, and large-added-mass
convergence asymptotics from Mikel Landajuela, *Robin-Neumann Coupling of PINN and FEM Solvers:
A Steklov-Poincaré View, with Application to Fluid-Structure Interaction with Contact*,
`arXiv:2606.14181v1`.

## Main declarations

* **1D split-segment Poisson geometry on `(0, 1)` split at `L ∈ (0, 1)`**:
  `leftSegmentHarmonic`, `rightSegmentHarmonic`, `segmentFemSteklov`, `segmentPinnSteklov`,
  `harmonic1d_unique_affine`, `leftSegmentHarmonic_unique`, `rightSegmentHarmonic_unique`,
  `segmentSteklov_ratio`, `one_lt_segmentSteklov_ratio_iff`, and `segmentOptimalImpedance`.
* **2D circular disc of radius `R > 0`**:
  `discRadialMode`, `discSteklov`, `hasDerivAt_discRadialMode`, `deriv_discRadialMode_at_radius`,
  and `discRadialMode_laplace_ode`.
* **2D concentric circular annulus `{R ≤ s ≤ r}` (`0 < R < r`)**:
  `annulusRadialModeZero`, `annulusSteklovZero`, `annulusRadialModePos`, `annulusSteklovPos`,
  `annulusRadialModeZero_laplace_ode`, `annulusRadialModePos_laplace_ode`,
  `neg_deriv_annulusRadialModeZero_inner`, `neg_deriv_annulusRadialModePos_inner`,
  `discSteklov_div_annulusSteklovPos`, and `tendsto_annulusSteklovPos_atTop`.
* **2D stacked-slab added-mass geometry**:
  `slabWavenumber`, `slabLateralMode`, `slabLateralMode_orthogonal`, `slabLateralMode_sq_integral`,
  `slabVerticalMode`, `slabSteklov`, `slabVerticalMode_ode`, `slabSteklov_ge_div`, and
  `tendsto_slabSteklov_lumped`.
* **Large-added-mass relaxation saturation versus Robin-Neumann decay**:
  `lumpedFluidSpec`, `linearSolidSpec`, `relaxedDnRate`, `optimalRelaxationParam`,
  `optimalRelaxedDnRate`, `optimalRelaxedDnRate_le_relaxedDnRate`,
  `tendsto_optimalRelaxedDnRate_atTop`, `addedMassRnRate`, `midpointImpedance`,
  `sweepFreeImpedance`, `addedMassRnRate_midpoint`, `addedMassRnRate_sweepFree`, and
  `eventually_addedMassRnRate_lt_relaxedDnRate`.

## Source correspondence

* Section 2.3 & Section 2.4: continuum polar Steklov spectra on the disc and circular annulus.
* Section 3 & Appendix O: 1D split-segment Steklov
  eigenvalues `1 / L` and `1 / (1 - L)`, DN amplification `(1 - L) / L`, crossover at `L = 1 / 2`,
  and symmetric impedance `1 / √(L (1 - L))`.
* Section 3.1 (`\label{sec:exp:2d}`, line 813): FSI-aligned continuum per-mode ratio
  `|σ_F(k) / σ_P(k)| = (1 - ρ^{2k}) / (1 + ρ^{2k}) < 1`.
* Section 3.2, Appendix H (`\label{app:addedmass-config}`,
  `\label{eq:addedmass-pde}`–`\label{eq:addedmass-qk}`), & Appendix J:
  2D stacked-slab Neumann cosine eigenbasis, hyperbolic vertical profiles, `κ q coth(q L)` Steklov
  spectrum, thin-slab lumped limit `m_A`, and `(K - 1) / (K + 1)` relaxation saturation versus
  `O(1 / Ma)` and `O(1 / √Ma)` RN decay.

## Formalization Notes

* Equation (8) (`\label{eq:sn-annulus}`, `main.tex` lines 680–685) prints the outer Dirichlet
  radius `r` rather than the inner interface radius `R` in the prefactor `-k / r` and
  `-1 / (r ln ρ)` of the circular-annulus Steklov eigenvalues. Differentiating the exact radial
  harmonic extensions at `s = R` yields `-k / R * (ρ^{2k} + 1) / (ρ^{2k} - 1)` and `-1 / (R ln ρ)`
  (whose `r → ∞` limit recovers `k / R` and whose continuum DN ratio with the inner disc is
  `(1 - ρ^{2k}) / (1 + ρ^{2k})` strictly below `1`, matching Section 3.1 line 813). The
  discrepancy between the true normal flux and the printed `1 / r` formula is formalized in
  `printedAnnulusSteklovPos`, `printedAnnulusSteklovZero`, and `annulus_prefactor_discrepancy`.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_14181

/-! ### 1. 1D Split-Segment Harmonic Extensions and Steklov Spectrum -/

/-- Any continuous function on `[a, b]` (`a < b`) that is twice differentiable on `(a, b)` with
vanishing second derivative and homogeneous Dirichlet boundary values vanishes on `[a, b]`. -/
theorem harmonic1d_eq_zero_of_boundary_zero {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hu_diff : DifferentiableOn ℝ u (Set.Ioo a b))
    (hu'_diff : DifferentiableOn ℝ (deriv u) (Set.Ioo a b))
    (hu'' : ∀ x ∈ Set.Ioo a b, deriv (deriv u) x = 0) (hua : u a = 0) (hub : u b = 0) :
    ∀ x ∈ Set.Icc a b, u x = 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact hua
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · exact hub
  obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_deriv_eq_slope u hax
    (hu_cont.mono (Set.Icc_subset_Icc_right hxb.le))
    (hu_diff.mono (Set.Ioo_subset_Ioo_right hxb.le))
  obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_deriv_eq_slope u hxb
    (hu_cont.mono (Set.Icc_subset_Icc_left hax.le))
    (hu_diff.mono (Set.Ioo_subset_Ioo_left hax.le))
  have hc₁c₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have h_sub : Set.Icc c₁ c₂ ⊆ Set.Ioo a b := fun z hz ↦
    ⟨hc₁.1.trans_le hz.1, hz.2.trans_lt hc₂.2⟩
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (deriv u) hc₁c₂
    (hu'_diff.mono h_sub).continuousOn (hu'_diff.mono (Set.Ioo_subset_Icc_self.trans h_sub))
  rw [hu'' ξ (h_sub (Set.Ioo_subset_Icc_self hξ))] at hξ_eq
  have h_slope : deriv u c₂ - deriv u c₁ = 0 :=
    (div_eq_zero_iff.mp hξ_eq.symm).resolve_right (sub_ne_zero.mpr hc₁c₂.ne')
  have h_deriv_eq : deriv u c₁ = deriv u c₂ := (sub_eq_zero.mp h_slope).symm
  rw [hc₁_eq, hc₂_eq, hua, hub, sub_zero, zero_sub] at h_deriv_eq
  have h_cross : u x * (b - x) = -u x * (x - a) :=
    (div_eq_div_iff (sub_pos.mpr hax).ne' (sub_pos.mpr hxb).ne').mp h_deriv_eq
  exact (mul_eq_zero.mp (show u x * (b - a) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr hab.ne')

/-- Uniqueness for the 1D Dirichlet Laplace problem on `[a, b]` (`a < b`): any continuous function
on `[a, b]` whose second derivative vanishes on `(a, b)` equals the affine endpoint interpolant. -/
theorem harmonic1d_unique_affine {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hu_diff : DifferentiableOn ℝ u (Set.Ioo a b))
    (hu'_diff : DifferentiableOn ℝ (deriv u) (Set.Ioo a b))
    (hu'' : ∀ x ∈ Set.Ioo a b, deriv (deriv u) x = 0) :
    ∀ x ∈ Set.Icc a b, u x = u a + ((u b - u a) / (b - a)) * (x - a) := by
  let m : ℝ := (u b - u a) / (b - a)
  let aff : ℝ → ℝ := fun x ↦ u a + m * (x - a)
  let w : ℝ → ℝ := fun x ↦ u x - aff x
  have haff_deriv : ∀ x : ℝ, HasDerivAt aff m x := fun x ↦ by
    have hraw : HasDerivAt aff _ x :=
      (hasDerivAt_const x (u a)).add (((hasDerivAt_id x).sub_const a).const_mul m)
    convert hraw using 1; ring
  have hw_cont : ContinuousOn w (Set.Icc a b) :=
    hu_cont.sub (Continuous.continuousOn (by continuity))
  have hw_hasDeriv : ∀ x ∈ Set.Ioo a b, HasDerivAt w (deriv u x - m) x := fun x hx ↦
    ((hu_diff x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt.sub (haff_deriv x)
  have hw_diff : DifferentiableOn ℝ w (Set.Ioo a b) := fun x hx ↦
    (hw_hasDeriv x hx).differentiableAt.differentiableWithinAt
  have hw'_hasDeriv : ∀ x ∈ Set.Ioo a b, HasDerivAt (deriv w) (deriv (deriv u) x) x := fun x hx ↦ by
    have h_base : HasDerivAt (fun z ↦ deriv u z - m) (deriv (deriv u) x) x :=
      ((hu'_diff x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt.sub_const m
    refine h_base.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz using (hw_hasDeriv z hz).deriv
  have hw'_diff : DifferentiableOn ℝ (deriv w) (Set.Ioo a b) := fun x hx ↦
    (hw'_hasDeriv x hx).differentiableAt.differentiableWithinAt
  have hw'' : ∀ x ∈ Set.Ioo a b, deriv (deriv w) x = 0 := fun x hx ↦ by
    rw [(hw'_hasDeriv x hx).deriv, hu'' x hx]
  have hwa : w a = 0 := by simp [w, aff]
  have hwb : w b = 0 := by simp [w, aff, m, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  exact fun x hx ↦ sub_eq_zero.mp
    (harmonic1d_eq_zero_of_boundary_zero hab hw_cont hw_diff hw'_diff hw'' hwa hwb x hx)

/-- Harmonic extension on `[0, L]` with `u(0) = 0` and interface trace `u(L) = lam`. -/
def leftSegmentHarmonic (L lam x : ℝ) : ℝ := (lam / L) * x
theorem leftSegmentHarmonic_def (L lam x : ℝ) : leftSegmentHarmonic L lam x = (lam / L) * x := by
  rfl

/-- Harmonic extension on `[L, 1]` with interface trace `u(L) = lam` and `u(1) = 0`. -/
def rightSegmentHarmonic (L lam x : ℝ) : ℝ := lam * (1 - x) / (1 - L)
theorem rightSegmentHarmonic_def (L lam x : ℝ) :
    rightSegmentHarmonic L lam x = lam * (1 - x) / (1 - L) := by rfl

/-- Continuum Steklov eigenvalue `1 / L` of the left segment `(0, L)` at `x = L`. -/
def segmentFemSteklov (L : ℝ) : ℝ := 1 / L
theorem segmentFemSteklov_def (L : ℝ) : segmentFemSteklov L = 1 / L := by rfl
@[simp, grind =] theorem segmentFemSteklov_apply (L : ℝ) : segmentFemSteklov L = 1 / L := by rfl

/-- Continuum Steklov eigenvalue `1 / (1 - L)` of the right segment `(L, 1)` at `x = L`. -/
def segmentPinnSteklov (L : ℝ) : ℝ := 1 / (1 - L)
theorem segmentPinnSteklov_def (L : ℝ) : segmentPinnSteklov L = 1 / (1 - L) := by rfl
@[simp, grind =] theorem segmentPinnSteklov_apply (L : ℝ) :
    segmentPinnSteklov L = 1 / (1 - L) := by rfl

@[simp, grind =]
theorem leftSegmentHarmonic_zero (L lam : ℝ) : leftSegmentHarmonic L lam 0 = 0 := by
  simp [leftSegmentHarmonic]

/-- The left harmonic extension attains `lam` at `x = L` for `0 < L`. -/
theorem leftSegmentHarmonic_at_interface {L : ℝ} (hL : 0 < L) (lam : ℝ) :
    leftSegmentHarmonic L lam L = lam := by
  rw [leftSegmentHarmonic_def, div_mul_cancel₀ _ hL.ne']

/-- The right harmonic extension attains `lam` at `x = L` for `L < 1`. -/
theorem rightSegmentHarmonic_at_interface {L : ℝ} (hL1 : L < 1) (lam : ℝ) :
    rightSegmentHarmonic L lam L = lam := by
  rw [rightSegmentHarmonic_def, mul_div_assoc, div_self (sub_ne_zero.mpr hL1.ne'), mul_one]

@[simp, grind =]
theorem rightSegmentHarmonic_one (L lam : ℝ) : rightSegmentHarmonic L lam 1 = 0 := by
  simp [rightSegmentHarmonic]

/-- Trace continuity of left and right harmonic extensions across `x = L` for `L ∈ (0, 1)`. -/
theorem leftSegmentHarmonic_eq_rightSegmentHarmonic_at_interface {L : ℝ} (hL : 0 < L)
    (hL1 : L < 1) (lam : ℝ) :
    leftSegmentHarmonic L lam L = rightSegmentHarmonic L lam L := by
  rw [leftSegmentHarmonic_at_interface hL, rightSegmentHarmonic_at_interface hL1]

/-- Exact derivative of `leftSegmentHarmonic L lam` on `ℝ`. -/
theorem hasDerivAt_leftSegmentHarmonic (L lam x : ℝ) :
    HasDerivAt (leftSegmentHarmonic L lam) (lam / L) x := by
  have hraw : HasDerivAt (leftSegmentHarmonic L lam) _ x := (hasDerivAt_id x).const_mul (lam / L)
  convert hraw using 1; ring

@[simp, grind =]
theorem deriv_leftSegmentHarmonic (L lam x : ℝ) :
    deriv (leftSegmentHarmonic L lam) x = lam / L :=
  (hasDerivAt_leftSegmentHarmonic L lam x).deriv

/-- The left harmonic extension satisfies `u''(x) = 0` everywhere. -/
theorem deriv_deriv_leftSegmentHarmonic (L lam x : ℝ) :
    deriv (deriv (leftSegmentHarmonic L lam)) x = 0 := by
  rw [funext (deriv_leftSegmentHarmonic L lam), deriv_const]

/-- Exact derivative of `rightSegmentHarmonic L lam` on `ℝ`. -/
theorem hasDerivAt_rightSegmentHarmonic (L lam x : ℝ) :
    HasDerivAt (rightSegmentHarmonic L lam) (-lam / (1 - L)) x := by
  have hraw : HasDerivAt (rightSegmentHarmonic L lam) _ x :=
    (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul lam).div_const (1 - L)
  convert hraw using 1; ring

@[simp, grind =]
theorem deriv_rightSegmentHarmonic (L lam x : ℝ) :
    deriv (rightSegmentHarmonic L lam) x = -lam / (1 - L) :=
  (hasDerivAt_rightSegmentHarmonic L lam x).deriv

/-- The right harmonic extension satisfies `u''(x) = 0` everywhere. -/
theorem deriv_deriv_rightSegmentHarmonic (L lam x : ℝ) :
    deriv (deriv (rightSegmentHarmonic L lam)) x = 0 := by
  rw [funext (deriv_rightSegmentHarmonic L lam), deriv_const]

/-- Uniqueness of the harmonic extension on `[0, L]` (`0 < L`) with `u 0 = 0` and `u L = lam`. -/
theorem leftSegmentHarmonic_unique {L lam : ℝ} (hL : 0 < L) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 L)) (hu_diff : DifferentiableOn ℝ u (Set.Ioo 0 L))
    (hu'_diff : DifferentiableOn ℝ (deriv u) (Set.Ioo 0 L))
    (hu'' : ∀ x ∈ Set.Ioo 0 L, deriv (deriv u) x = 0) (hu0 : u 0 = 0) (huL : u L = lam) :
    ∀ x ∈ Set.Icc 0 L, u x = leftSegmentHarmonic L lam x := fun x hx ↦ by
  rw [harmonic1d_unique_affine hL hu_cont hu_diff hu'_diff hu'' x hx, hu0, huL,
    leftSegmentHarmonic_def]; ring

/-- Uniqueness of the harmonic extension on `[L, 1]` (`L < 1`) with `u L = lam` and `u 1 = 0`. -/
theorem rightSegmentHarmonic_unique {L lam : ℝ} (hL1 : L < 1) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc L 1)) (hu_diff : DifferentiableOn ℝ u (Set.Ioo L 1))
    (hu'_diff : DifferentiableOn ℝ (deriv u) (Set.Ioo L 1))
    (hu'' : ∀ x ∈ Set.Ioo L 1, deriv (deriv u) x = 0) (huL : u L = lam) (hu1 : u 1 = 0) :
    ∀ x ∈ Set.Icc L 1, u x = rightSegmentHarmonic L lam x := fun x hx ↦ by
  rw [harmonic1d_unique_affine hL1 hu_cont hu_diff hu'_diff hu'' x hx, huL, hu1,
    rightSegmentHarmonic_def]
  field_simp [sub_ne_zero.mpr hL1.ne']; ring

/-- Outward normal flux derivative of `leftSegmentHarmonic` at `x = L`. -/
theorem deriv_leftSegmentHarmonic_interface (L lam : ℝ) :
    deriv (leftSegmentHarmonic L lam) L = segmentFemSteklov L * lam := by
  rw [deriv_leftSegmentHarmonic, segmentFemSteklov_def]; ring

/-- Outward normal flux derivative `-u'(L)` of `rightSegmentHarmonic` at `x = L`. -/
theorem neg_deriv_rightSegmentHarmonic_interface (L lam : ℝ) :
    -deriv (rightSegmentHarmonic L lam) L = segmentPinnSteklov L * lam := by
  rw [deriv_rightSegmentHarmonic, segmentPinnSteklov_def]; ring

/-- Strict positivity of `segmentFemSteklov L` for `0 < L`. -/
theorem segmentFemSteklov_pos {L : ℝ} (hL : 0 < L) : 0 < segmentFemSteklov L := one_div_pos.mpr hL

/-- Strict positivity of `segmentPinnSteklov L` for `L < 1`. -/
theorem segmentPinnSteklov_pos {L : ℝ} (hL1 : L < 1) : 0 < segmentPinnSteklov L :=
  one_div_pos.mpr (sub_pos.mpr hL1)

/-- Monolithic Steklov sum `1 / L + 1 / (1 - L) = 1 / (L * (1 - L))` on `(0, 1)`. -/
theorem segmentSteklov_add {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) :
    segmentFemSteklov L + segmentPinnSteklov L = 1 / (L * (1 - L)) := by
  rw [segmentFemSteklov_def, segmentPinnSteklov_def]
  field_simp [hL0.ne', (sub_pos.mpr hL1).ne']; ring

/-- Exact 1D Dirichlet-Neumann Steklov ratio `(1 - L) / L` for `L ∈ (0, 1)`. -/
theorem segmentSteklov_ratio {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) :
    segmentFemSteklov L / segmentPinnSteklov L = (1 - L) / L := by
  rw [segmentFemSteklov_def, segmentPinnSteklov_def]
  field_simp [hL0.ne', (sub_pos.mpr hL1).ne']

/-- Strict positivity of the 1D DN amplification ratio on `(0, 1)`. -/
theorem segmentSteklov_ratio_pos {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) :
    0 < segmentFemSteklov L / segmentPinnSteklov L :=
  div_pos (segmentFemSteklov_pos hL0) (segmentPinnSteklov_pos hL1)

/-- On `L ∈ (0, 1)`, unrelaxed DN amplification exceeds `1` if and only if `L < 1 / 2`. -/
theorem one_lt_segmentSteklov_ratio_iff {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) :
    1 < segmentFemSteklov L / segmentPinnSteklov L ↔ L < 1 / 2 := by
  rw [segmentSteklov_ratio hL0 hL1, one_lt_div hL0]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- On `L ∈ (0, 1)`, unrelaxed DN amplification is below `1` if and only if `1 / 2 < L`. -/
theorem segmentSteklov_ratio_lt_one_iff {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) :
    segmentFemSteklov L / segmentPinnSteklov L < 1 ↔ 1 / 2 < L := by
  rw [segmentSteklov_ratio hL0 hL1, div_lt_one hL0]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Midpoint spectral crossover `segmentFemSteklov (1 / 2) / segmentPinnSteklov (1 / 2) = 1`. -/
theorem segmentSteklov_ratio_half :
    segmentFemSteklov (1 / 2) / segmentPinnSteklov (1 / 2) = 1 := by
  norm_num [segmentFemSteklov, segmentPinnSteklov]

/-- Geometric-mean Robin impedance `√(σ_F * σ_P) = 1 / √(L * (1 - L))` for `L ∈ (0, 1)`. -/
theorem segmentOptimalImpedance {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) :
    Real.sqrt (segmentFemSteklov L * segmentPinnSteklov L) = 1 / Real.sqrt (L * (1 - L)) := by
  have h1L : 0 < 1 - L := sub_pos.mpr hL1
  apply eq_one_div_of_mul_eq_one_left
  have h_nonneg : 0 ≤ segmentFemSteklov L * segmentPinnSteklov L :=
    mul_nonneg (segmentFemSteklov_pos hL0).le (segmentPinnSteklov_pos hL1).le
  rw [← Real.sqrt_mul h_nonneg, segmentFemSteklov_def, segmentPinnSteklov_def]
  have h_one : 1 / L * (1 / (1 - L)) * (L * (1 - L)) = 1 := by field_simp [hL0.ne', h1L.ne']
  rw [h_one, Real.sqrt_one]

/-! ### 2. 2D Disc Polar Radial Modes and Steklov Eigenvalues -/

/-- Normalized polar radial harmonic mode `(s / R) ^ k` on the disc of radius `R`. -/
def discRadialMode (R : ℝ) (k : ℕ) (s : ℝ) : ℝ := (s / R) ^ k
theorem discRadialMode_def (R : ℝ) (k : ℕ) (s : ℝ) : discRadialMode R k s = (s / R) ^ k := by rfl

/-- Continuum Steklov eigenvalue `k / R` of angular Fourier mode `k` on the disc of radius `R`. -/
def discSteklov (R : ℝ) (k : ℕ) : ℝ := (k : ℝ) / R
theorem discSteklov_def (R : ℝ) (k : ℕ) : discSteklov R k = (k : ℝ) / R := by rfl
@[simp, grind =] theorem discSteklov_apply (R : ℝ) (k : ℕ) : discSteklov R k = (k : ℝ) / R := by rfl

@[simp, grind =]
theorem discRadialMode_zero_mode (R s : ℝ) : discRadialMode R 0 s = 1 := by simp [discRadialMode]

/-- For `1 ≤ k`, the `k`-th radial mode on the disc vanishes at `s = 0`. -/
theorem discRadialMode_at_origin (R : ℝ) {k : ℕ} (hk : 1 ≤ k) : discRadialMode R k 0 = 0 := by
  simp [discRadialMode, zero_pow (show k ≠ 0 by omega)]

/-- Every radial harmonic mode on the disc of radius `R > 0` has unit trace at `s = R`. -/
theorem discRadialMode_at_radius {R : ℝ} (hR : 0 < R) (k : ℕ) : discRadialMode R k R = 1 := by
  rw [discRadialMode_def, div_self hR.ne', one_pow]

/-- Exact radial derivative of `discRadialMode R k`, valid uniformly for all `k : ℕ`. -/
theorem hasDerivAt_discRadialMode (R : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (discRadialMode R k) ((k : ℝ) / R * (s / R) ^ (k - 1)) s := by
  have hraw : HasDerivAt (discRadialMode R k) _ s := ((hasDerivAt_id s).div_const R).pow k
  convert hraw using 1; dsimp; ring

@[simp, grind =]
theorem deriv_discRadialMode (R : ℝ) (k : ℕ) (s : ℝ) :
    deriv (discRadialMode R k) s = (k : ℝ) / R * (s / R) ^ (k - 1) :=
  (hasDerivAt_discRadialMode R k s).deriv

/-- Outward radial normal derivative of `discRadialMode R k` at `s = R` (`0 < R`). -/
theorem deriv_discRadialMode_at_radius {R : ℝ} (hR : 0 < R) (k : ℕ) :
    deriv (discRadialMode R k) R = discSteklov R k := by
  rw [deriv_discRadialMode, div_self hR.ne', one_pow, mul_one, discSteklov_def]

/-- Exact second radial derivative of `discRadialMode R k`. -/
theorem deriv_deriv_discRadialMode (R : ℝ) (k : ℕ) (s : ℝ) :
    deriv (deriv (discRadialMode R k)) s =
      (k : ℝ) / R * (((k - 1 : ℕ) : ℝ) / R * (s / R) ^ (k - 2)) := by
  have hfn : deriv (discRadialMode R k) = fun x ↦ (k : ℝ) / R * discRadialMode R (k - 1) x := by
    ext x; rw [deriv_discRadialMode, discRadialMode_def]
  rw [hfn]
  have hsub := (hasDerivAt_discRadialMode R (k - 1) s).const_mul ((k : ℝ) / R)
  rw [show k - 1 - 1 = k - 2 by omega] at hsub
  exact hsub.deriv

/-- For `0 < R`, `discRadialMode R k` satisfies the polar radial Laplace ODE
`s ^ 2 * u''(s) + s * u'(s) - k ^ 2 * u(s) = 0` for all `k : ℕ` and `s : ℝ`. -/
theorem discRadialMode_laplace_ode {R : ℝ} (hR : 0 < R) (k : ℕ) (s : ℝ) :
    s ^ 2 * deriv (deriv (discRadialMode R k)) s + s * deriv (discRadialMode R k) s -
      (k : ℝ) ^ 2 * discRadialMode R k s = 0 := by
  have hR_ne : R ≠ 0 := hR.ne'
  rw [deriv_deriv_discRadialMode, deriv_discRadialMode, discRadialMode_def]
  set q := s / R with hq
  rw [show s = R * q by rw [hq, mul_div_cancel₀ s hR_ne]]
  rcases k with _ | _ | m
  · simp
  · simp; field_simp [hR_ne]; ring
  · rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
    push_cast; field_simp [hR_ne]; ring

/-- Nonnegativity of all disc Steklov eigenvalues for `0 < R`. -/
theorem discSteklov_nonneg {R : ℝ} (hR : 0 < R) (k : ℕ) : 0 ≤ discSteklov R k :=
  div_nonneg (Nat.cast_nonneg k) hR.le

/-- Strict positivity of the disc Steklov eigenvalues for `0 < R` and `1 ≤ k`. -/
theorem discSteklov_pos {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k) : 0 < discSteklov R k :=
  div_pos (by exact_mod_cast (show 0 < k by omega)) hR

/-- Strict monotonicity of `discSteklov R` in `k` for `0 < R`. -/
theorem discSteklov_strictMono {R : ℝ} (hR : 0 < R) : StrictMono (discSteklov R) := fun _ _ hjk ↦
  div_lt_div_of_pos_right (by exact_mod_cast hjk) hR

/-! ### 3. 2D Circular Annulus `{R ≤ s ≤ r}` and Prefactor Discrepancy -/

/-- Logarithmic axisymmetric (`k = 0`) radial harmonic mode on `{R ≤ s ≤ r}`. -/
def annulusRadialModeZero (R r s : ℝ) : ℝ := Real.log (s / r) / Real.log (R / r)
theorem annulusRadialModeZero_def (R r s : ℝ) :
    annulusRadialModeZero R r s = Real.log (s / r) / Real.log (R / r) := by rfl

/-- Continuum Steklov eigenvalue `-1 / (R * log (R / r))` of mode `k = 0` on `{R ≤ s ≤ r}`. -/
def annulusSteklovZero (R r : ℝ) : ℝ := -1 / (R * Real.log (R / r))
theorem annulusSteklovZero_def (R r : ℝ) :
    annulusSteklovZero R r = -1 / (R * Real.log (R / r)) := by rfl

private theorem log_ratio_neg {R r : ℝ} (hR : 0 < R) (hRr : R < r) : Real.log (R / r) < 0 :=
  Real.log_neg (div_pos hR (hR.trans hRr)) ((div_lt_one (hR.trans hRr)).mpr hRr)

/-- Unit Dirichlet trace of `annulusRadialModeZero` on the inner interface `s = R`. -/
theorem annulusRadialModeZero_inner {R r : ℝ} (hR : 0 < R) (hRr : R < r) :
    annulusRadialModeZero R r R = 1 :=
  div_self (log_ratio_neg hR hRr).ne

/-- Homogeneous Dirichlet trace of `annulusRadialModeZero` on the outer boundary `s = r`. -/
theorem annulusRadialModeZero_outer {R r : ℝ} (hR : 0 < R) (hRr : R < r) :
    annulusRadialModeZero R r r = 0 := by
  rw [annulusRadialModeZero_def, div_self (hR.trans hRr).ne', Real.log_one, zero_div]

/-- Exact first radial derivative of `annulusRadialModeZero R r` for `0 < s`. -/
theorem hasDerivAt_annulusRadialModeZero {R r s : ℝ} (hR : 0 < R) (hRr : R < r) (hs : 0 < s) :
    HasDerivAt (annulusRadialModeZero R r) (1 / (s * Real.log (R / r))) s := by
  have hr : 0 < r := hR.trans hRr
  have hraw : HasDerivAt (annulusRadialModeZero R r) _ s :=
    (((hasDerivAt_id s).div_const r).log (div_pos hs hr).ne').div_const (Real.log (R / r))
  convert hraw using 1; dsimp; field_simp [hr.ne', hs.ne']

/-- Exact radial derivative formula for `annulusRadialModeZero R r` (`0 < R < r`, `0 < s`). -/
theorem deriv_annulusRadialModeZero {R r s : ℝ} (hR : 0 < R) (hRr : R < r) (hs : 0 < s) :
    deriv (annulusRadialModeZero R r) s = 1 / (s * Real.log (R / r)) :=
  (hasDerivAt_annulusRadialModeZero hR hRr hs).deriv

/-- Exact second radial derivative of `annulusRadialModeZero R r` for `0 < s`. -/
theorem deriv_deriv_annulusRadialModeZero {R r s : ℝ} (hR : 0 < R) (hRr : R < r) (hs : 0 < s) :
    deriv (deriv (annulusRadialModeZero R r)) s = -1 / (s ^ 2 * Real.log (R / r)) := by
  have hg : HasDerivAt (fun x : ℝ ↦ (Real.log (R / r))⁻¹ * x⁻¹)
      (-1 / (s ^ 2 * Real.log (R / r))) s := by
    convert (hasDerivAt_inv hs.ne').const_mul (Real.log (R / r))⁻¹ using 1; ring
  refine (hg.congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
  rw [deriv_annulusRadialModeZero hR hRr hx]; ring

/-- Axisymmetric polar Laplace ODE `s * u''(s) + u'(s) = 0` for `annulusRadialModeZero`. -/
theorem annulusRadialModeZero_laplace_ode {R r s : ℝ} (hR : 0 < R) (hRr : R < r) (hs : 0 < s) :
    s * deriv (deriv (annulusRadialModeZero R r)) s + deriv (annulusRadialModeZero R r) s = 0 := by
  rw [deriv_deriv_annulusRadialModeZero hR hRr hs, deriv_annulusRadialModeZero hR hRr hs]
  field_simp [hs.ne', (log_ratio_neg hR hRr).ne]; ring

/-- Outward normal flux `-u'(R)` from the annulus into the disc at `s = R` for `k = 0`. -/
theorem neg_deriv_annulusRadialModeZero_inner {R r : ℝ} (hR : 0 < R) (hRr : R < r) :
    -deriv (annulusRadialModeZero R r) R = annulusSteklovZero R r := by
  rw [deriv_annulusRadialModeZero hR hRr hR, annulusSteklovZero_def]; ring

/-- Strict positivity of `annulusSteklovZero R r` for `0 < R < r`. -/
theorem annulusSteklovZero_pos {R r : ℝ} (hR : 0 < R) (hRr : R < r) :
    0 < annulusSteklovZero R r :=
  div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg hR (log_ratio_neg hR hRr))

/-- Non-axisymmetric (`k ≥ 1`) polar radial harmonic mode on `{R ≤ s ≤ r}`. -/
def annulusRadialModePos (R r : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ((s / r) ^ (k : ℤ) - (s / r) ^ (-(k : ℤ))) / ((R / r) ^ (k : ℤ) - (R / r) ^ (-(k : ℤ)))
theorem annulusRadialModePos_def (R r : ℝ) (k : ℕ) (s : ℝ) :
    annulusRadialModePos R r k s =
      ((s / r) ^ (k : ℤ) - (s / r) ^ (-(k : ℤ))) /
        ((R / r) ^ (k : ℤ) - (R / r) ^ (-(k : ℤ))) := by rfl

/-- Continuum Steklov eigenvalue `-(k / R) * ((R / r) ^ (2 * k) + 1) / ((R / r) ^ (2 * k) - 1)`
of angular mode `k ≥ 1` on `{R ≤ s ≤ r}`. -/
def annulusSteklovPos (R r : ℝ) (k : ℕ) : ℝ :=
  -((k : ℝ) / R) * (((R / r) ^ (2 * k) + 1) / ((R / r) ^ (2 * k) - 1))
theorem annulusSteklovPos_def (R r : ℝ) (k : ℕ) :
    annulusSteklovPos R r k =
      -((k : ℝ) / R) * (((R / r) ^ (2 * k) + 1) / ((R / r) ^ (2 * k) - 1)) := by rfl

private theorem ratio_zpow_sub_neg {R r : ℝ} {k : ℕ} (hR : 0 < R) (hRr : R < r) (hk : 1 ≤ k) :
    (R / r) ^ (k : ℤ) - (R / r) ^ (-(k : ℤ)) < 0 := by
  have hr : 0 < r := hR.trans hRr
  have hρ_pos : 0 < R / r := div_pos hR hr
  have hpow_lt : (R / r) ^ k < 1 :=
    pow_lt_one₀ hρ_pos.le ((div_lt_one hr).mpr hRr) (show k ≠ 0 by omega)
  have hinv_gt : 1 < ((R / r) ^ k)⁻¹ := (one_lt_inv₀ (pow_pos hρ_pos k)).mpr hpow_lt
  rw [zpow_neg, zpow_natCast]; linarith

private theorem hasDerivAt_div_zpow {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (m : ℤ) :
    HasDerivAt (fun x : ℝ ↦ (x / r) ^ m) ((m : ℝ) / s * (s / r) ^ m) s := by
  have hsr_ne : s / r ≠ 0 := (div_pos hs hr).ne'
  have hlin : HasDerivAt (fun x : ℝ ↦ x / r) (1 / r) s := (hasDerivAt_id s).div_const r
  have hzpow : HasDerivAt (fun y : ℝ ↦ y ^ m) ((m : ℝ) * (s / r) ^ (m - 1)) (s / r) :=
    hasDerivAt_zpow m (s / r) (Or.inl hsr_ne)
  have hcomp := hzpow.comp s hlin
  rw [Function.comp_def] at hcomp
  convert hcomp using 1
  rw [zpow_sub_one₀ hsr_ne m]; field_simp [hr.ne', hs.ne']

/-- Unit Dirichlet trace of `annulusRadialModePos R r k` on `s = R` (`0 < R < r`, `1 ≤ k`). -/
theorem annulusRadialModePos_inner {R r : ℝ} {k : ℕ} (hR : 0 < R) (hRr : R < r) (hk : 1 ≤ k) :
    annulusRadialModePos R r k R = 1 :=
  div_self (ratio_zpow_sub_neg hR hRr hk).ne

/-- Homogeneous Dirichlet trace of `annulusRadialModePos R r k` on `s = r` (`0 < R < r`). -/
theorem annulusRadialModePos_outer {R r : ℝ} (hR : 0 < R) (hRr : R < r) (k : ℕ) :
    annulusRadialModePos R r k r = 0 := by
  rw [annulusRadialModePos_def, div_self (hR.trans hRr).ne', one_zpow, one_zpow, sub_self, zero_div]

/-- Exact first radial derivative of `annulusRadialModePos R r k` for `0 < R < r` and `0 < s`. -/
theorem hasDerivAt_annulusRadialModePos {R r s : ℝ} (hR : 0 < R) (hRr : R < r) (k : ℕ)
    (hs : 0 < s) :
    HasDerivAt (annulusRadialModePos R r k)
      (((k : ℝ) / s * ((s / r) ^ (k : ℤ) + (s / r) ^ (-(k : ℤ)))) /
        ((R / r) ^ (k : ℤ) - (R / r) ^ (-(k : ℤ)))) s := by
  have hr : 0 < r := hR.trans hRr
  have hraw : HasDerivAt (annulusRadialModePos R r k) _ s :=
    ((hasDerivAt_div_zpow hr hs (k : ℤ)).sub
      (hasDerivAt_div_zpow hr hs (-(k : ℤ)))).div_const ((R / r) ^ (k : ℤ) - (R / r) ^ (-(k : ℤ)))
  convert hraw using 1; push_cast; ring

/-- Exact radial derivative formula for `annulusRadialModePos R r k` (`0 < R < r`, `0 < s`). -/
theorem deriv_annulusRadialModePos {R r s : ℝ} (hR : 0 < R) (hRr : R < r) (k : ℕ) (hs : 0 < s) :
    deriv (annulusRadialModePos R r k) s =
      (((k : ℝ) / s * ((s / r) ^ (k : ℤ) + (s / r) ^ (-(k : ℤ)))) /
        ((R / r) ^ (k : ℤ) - (R / r) ^ (-(k : ℤ)))) :=
  (hasDerivAt_annulusRadialModePos hR hRr k hs).deriv

/-- Exact second radial derivative of `annulusRadialModePos R r k` for `0 < R < r` and `0 < s`. -/
theorem deriv_deriv_annulusRadialModePos {R r s : ℝ} (hR : 0 < R) (hRr : R < r) (k : ℕ)
    (hs : 0 < s) :
    deriv (deriv (annulusRadialModePos R r k)) s =
      ((((k : ℝ) * ((k : ℝ) - 1) / s ^ 2) * (s / r) ^ (k : ℤ) -
        ((k : ℝ) * ((k : ℝ) + 1) / s ^ 2) * (s / r) ^ (-(k : ℤ))) /
          ((R / r) ^ (k : ℤ) - (R / r) ^ (-(k : ℤ)))) := by
  have hr : 0 < r := hR.trans hRr
  have hsum := (hasDerivAt_div_zpow hr hs (k : ℤ)).add (hasDerivAt_div_zpow hr hs (-(k : ℤ)))
  have hdiv := (((hasDerivAt_inv hs.ne').mul hsum).const_mul (k : ℝ)).div_const
    ((R / r) ^ (k : ℤ) - (R / r) ^ (-(k : ℤ)))
  refine ((hdiv.congr_of_eventuallyEq ?_).deriv).trans ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    rw [deriv_annulusRadialModePos hR hRr k hx]
    simp only [Pi.mul_apply, Pi.add_apply]; ring
  · simp only [Pi.add_apply]; push_cast; field_simp [hs.ne']; ring

/-- Polar radial Laplace ODE `s ^ 2 * u''(s) + s * u'(s) - k ^ 2 * u(s) = 0` for
`annulusRadialModePos R r k` (`0 < R < r`, `0 < s`). -/
theorem annulusRadialModePos_laplace_ode {R r s : ℝ} (hR : 0 < R) (hRr : R < r) (k : ℕ)
    (hs : 0 < s) :
    s ^ 2 * deriv (deriv (annulusRadialModePos R r k)) s +
      s * deriv (annulusRadialModePos R r k) s -
        (k : ℝ) ^ 2 * annulusRadialModePos R r k s = 0 := by
  rw [deriv_deriv_annulusRadialModePos hR hRr k hs, deriv_annulusRadialModePos hR hRr k hs,
    annulusRadialModePos_def]
  field_simp [hs.ne']; ring

/-- Outward normal flux `-u'(R)` of `annulusRadialModePos R r k` at `s = R` (`0 < R < r`,
`1 ≤ k`), recovering `annulusSteklovPos R r k`. -/
theorem neg_deriv_annulusRadialModePos_inner {R r : ℝ} {k : ℕ} (hR : 0 < R) (hRr : R < r)
    (hk : 1 ≤ k) :
    -deriv (annulusRadialModePos R r k) R = annulusSteklovPos R r k := by
  have hr : 0 < r := hR.trans hRr
  have hρ_pos : 0 < R / r := div_pos hR hr
  have hden_ne : (R / r) ^ (k : ℤ) - (R / r) ^ (-(k : ℤ)) ≠ 0 :=
    (ratio_zpow_sub_neg hR hRr hk).ne
  have h2k_neg : (R / r) ^ (2 * k) - 1 < 0 :=
    sub_neg.mpr (pow_lt_one₀ hρ_pos.le ((div_lt_one hr).mpr hRr) (by omega))
  rw [deriv_annulusRadialModePos hR hRr k hR, annulusSteklovPos_def]
  rw [zpow_neg, zpow_natCast] at hden_ne ⊢
  have hsq : (R / r) ^ (2 * k) = ((R / r) ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
  rw [hsq] at h2k_neg ⊢
  field_simp [hR.ne', (pow_pos hρ_pos k).ne', hden_ne, h2k_neg.ne]

/-- Positive-denominator rewriting of `annulusSteklovPos R r k`. -/
theorem annulusSteklovPos_eq_pos_div {R r : ℝ} {k : ℕ} (hR : 0 < R) (hRr : R < r) (hk : 1 ≤ k) :
    annulusSteklovPos R r k =
      ((k : ℝ) / R) * ((1 + (R / r) ^ (2 * k)) / (1 - (R / r) ^ (2 * k))) := by
  have hr : 0 < r := hR.trans hRr
  have hpow_lt : (R / r) ^ (2 * k) < 1 :=
    pow_lt_one₀ (div_pos hR hr).le ((div_lt_one hr).mpr hRr) (by omega)
  rw [annulusSteklovPos_def]
  field_simp [hR.ne', (show (R / r) ^ (2 * k) - 1 ≠ 0 by linarith),
    (show 1 - (R / r) ^ (2 * k) ≠ 0 by linarith)]; ring

/-- Strict positivity of `annulusSteklovPos R r k` for `0 < R < r` and `1 ≤ k`. -/
theorem annulusSteklovPos_pos {R r : ℝ} {k : ℕ} (hR : 0 < R) (hRr : R < r) (hk : 1 ≤ k) :
    0 < annulusSteklovPos R r k := by
  rw [annulusSteklovPos_eq_pos_div hR hRr hk]
  have hr : 0 < r := hR.trans hRr
  have hρ_pos : 0 < R / r := div_pos hR hr
  have hpow_pos : 0 < (R / r) ^ (2 * k) := pow_pos hρ_pos (2 * k)
  have hpow_lt : (R / r) ^ (2 * k) < 1 :=
    pow_lt_one₀ hρ_pos.le ((div_lt_one hr).mpr hRr) (by omega)
  exact mul_pos (discSteklov_pos hR hk) (div_pos (by linarith) (by linarith))

/-- Continuum FSI-aligned per-mode DN ratio `discSteklov R k / annulusSteklovPos R r k` for
`0 < R < r` and `1 ≤ k`. -/
theorem discSteklov_div_annulusSteklovPos {R r : ℝ} {k : ℕ} (hR : 0 < R) (hRr : R < r)
    (hk : 1 ≤ k) :
    discSteklov R k / annulusSteklovPos R r k =
      (1 - (R / r) ^ (2 * k)) / (1 + (R / r) ^ (2 * k)) := by
  rw [discSteklov_def, annulusSteklovPos_eq_pos_div hR hRr hk]
  have hr : 0 < r := hR.trans hRr
  have hρ_pos : 0 < R / r := div_pos hR hr
  have hpow_pos : 0 < (R / r) ^ (2 * k) := pow_pos hρ_pos (2 * k)
  have hpow_lt : (R / r) ^ (2 * k) < 1 :=
    pow_lt_one₀ hρ_pos.le ((div_lt_one hr).mpr hRr) (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp [hk_ne, hR.ne', (show 1 - (R / r) ^ (2 * k) ≠ 0 by linarith),
    (show 1 + (R / r) ^ (2 * k) ≠ 0 by linarith)]

/-- Strict positivity of the continuum FSI-aligned per-mode DN ratio (`0 < R < r`, `1 ≤ k`). -/
theorem discSteklov_div_annulusSteklovPos_pos {R r : ℝ} {k : ℕ} (hR : 0 < R) (hRr : R < r)
    (hk : 1 ≤ k) :
    0 < discSteklov R k / annulusSteklovPos R r k :=
  div_pos (discSteklov_pos hR hk) (annulusSteklovPos_pos hR hRr hk)

/-- Every angular mode `k ≥ 1` on a concentric circular disc-annulus pair satisfies
`discSteklov R k / annulusSteklovPos R r k < 1`. -/
theorem discSteklov_div_annulusSteklovPos_lt_one {R r : ℝ} {k : ℕ} (hR : 0 < R) (hRr : R < r)
    (hk : 1 ≤ k) :
    discSteklov R k / annulusSteklovPos R r k < 1 := by
  rw [discSteklov_div_annulusSteklovPos hR hRr hk]
  have hpow_pos : 0 < (R / r) ^ (2 * k) := pow_pos (div_pos hR (hR.trans hRr)) (2 * k)
  rw [div_lt_one (by linarith)]; linarith

/-- Exterior-domain limit: as `r → +∞`, `annulusSteklovPos R r k` converges to `discSteklov R k`. -/
theorem tendsto_annulusSteklovPos_atTop {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun r ↦ annulusSteklovPos R r k) Filter.atTop (nhds (discSteklov R k)) := by
  have h_pow : Filter.Tendsto (fun r : ℝ ↦ (R / r) ^ (2 * k)) Filter.atTop (nhds 0) := by
    simpa [zero_pow (show 2 * k ≠ 0 by omega)] using
      (tendsto_const_nhds.div_atTop (Filter.tendsto_id (α := ℝ))).pow (2 * k)
  have h_num : Filter.Tendsto (fun r : ℝ ↦ 1 + (R / r) ^ (2 * k)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h_pow
  have h_den : Filter.Tendsto (fun r : ℝ ↦ 1 - (R / r) ^ (2 * k)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_pow
  have h_quot := (h_num.div h_den one_ne_zero).const_mul ((k : ℝ) / R)
  rw [div_one, mul_one, ← discSteklov_def] at h_quot
  refine h_quot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop R] with r hRr
  exact (annulusSteklovPos_eq_pos_div hR hRr hk).symm

/-- Printed `k ≥ 1` annulus formula using the outer Dirichlet radius `r` in the prefactor. -/
def printedAnnulusSteklovPos (R r : ℝ) (k : ℕ) : ℝ :=
  -((k : ℝ) / r) * (((R / r) ^ (2 * k) + 1) / ((R / r) ^ (2 * k) - 1))
theorem printedAnnulusSteklovPos_def (R r : ℝ) (k : ℕ) :
    printedAnnulusSteklovPos R r k =
      -((k : ℝ) / r) * (((R / r) ^ (2 * k) + 1) / ((R / r) ^ (2 * k) - 1)) := by rfl

/-- Printed `k = 0` annulus formula using the outer Dirichlet radius `r` in the prefactor. -/
def printedAnnulusSteklovZero (R r : ℝ) : ℝ := -1 / (r * Real.log (R / r))
theorem printedAnnulusSteklovZero_def (R r : ℝ) :
    printedAnnulusSteklovZero R r = -1 / (r * Real.log (R / r)) := by rfl

/-- Exact `(R / r)` prefactor scaling between `printedAnnulusSteklovPos` and `annulusSteklovPos`. -/
theorem printedAnnulusSteklovPos_eq_mul {R r : ℝ} (hR : 0 < R) (k : ℕ) :
    printedAnnulusSteklovPos R r k = (R / r) * annulusSteklovPos R r k := by
  rw [printedAnnulusSteklovPos_def, annulusSteklovPos_def]; field_simp [hR.ne']

/-- For every `0 < R < r` and `1 ≤ k`, the true outward normal flux at `s = R` differs from
`printedAnnulusSteklovPos R r k`. -/
theorem neg_deriv_annulusRadialModePos_ne_printed {R r : ℝ} {k : ℕ} (hR : 0 < R) (hRr : R < r)
    (hk : 1 ≤ k) :
    -deriv (annulusRadialModePos R r k) R ≠ printedAnnulusSteklovPos R r k := by
  rw [neg_deriv_annulusRadialModePos_inner hR hRr hk, printedAnnulusSteklovPos_eq_mul hR k]
  have hρ_lt : R / r < 1 := (div_lt_one (hR.trans hRr)).mpr hRr
  intro heq
  linarith [mul_lt_mul_of_pos_right hρ_lt (annulusSteklovPos_pos hR hRr hk)]

/-- Concrete annulus benchmark at `R = 1 / 4`, `r = 1`, `k = 1` exhibiting the prefactor
discrepancy in both `k = 1` and `k = 0`, together with the sign reversal of `σ_F / σ_P - 1`. -/
theorem annulus_prefactor_discrepancy :
    -deriv (annulusRadialModePos (1 / 4) 1 1) (1 / 4) = 68 / 15 ∧
      printedAnnulusSteklovPos (1 / 4) 1 1 = 17 / 15 ∧
      printedAnnulusSteklovPos (1 / 4) 1 1 ≠
        -deriv (annulusRadialModePos (1 / 4) 1 1) (1 / 4) ∧
      discSteklov (1 / 4) 1 / annulusSteklovPos (1 / 4) 1 1 = 15 / 17 ∧
      discSteklov (1 / 4) 1 / printedAnnulusSteklovPos (1 / 4) 1 1 = 60 / 17 ∧
      -deriv (annulusRadialModeZero (1 / 4) 1) (1 / 4) ≠
        printedAnnulusSteklovZero (1 / 4) 1 := by
  have hR : (0 : ℝ) < 1 / 4 := by norm_num
  have hRr : (1 / 4 : ℝ) < 1 := by norm_num
  have h_true_pos : annulusSteklovPos (1 / 4) 1 1 = 68 / 15 := by norm_num [annulusSteklovPos]
  have h_print_pos : printedAnnulusSteklovPos (1 / 4) 1 1 = 17 / 15 := by
    norm_num [printedAnnulusSteklovPos]
  have h_flux_pos : -deriv (annulusRadialModePos (1 / 4) 1 1) (1 / 4) = 68 / 15 := by
    rw [neg_deriv_annulusRadialModePos_inner hR hRr le_rfl, h_true_pos]
  have h_log_ne : Real.log ((1 / 4 : ℝ) / 1) ≠ 0 := (log_ratio_neg hR hRr).ne
  refine ⟨h_flux_pos, h_print_pos, ?_, ?_, ?_, ?_⟩
  · rw [h_flux_pos, h_print_pos]; norm_num
  · rw [h_true_pos]; norm_num [discSteklov]
  · rw [h_print_pos]; norm_num [discSteklov]
  · rw [neg_deriv_annulusRadialModeZero_inner hR hRr, annulusSteklovZero_def,
      printedAnnulusSteklovZero_def]
    intro h_eq
    have h1 : (-1 : ℝ) / ((1 / 4) * Real.log ((1 / 4) / 1)) = -4 / Real.log ((1 / 4) / 1) := by
      field_simp [h_log_ne]
    have h2 : (-1 : ℝ) / (1 * Real.log ((1 / 4) / 1)) = -1 / Real.log ((1 / 4) / 1) := by ring
    rw [h1, h2, div_eq_div_iff h_log_ne h_log_ne] at h_eq
    norm_num at h_eq

/-! ### 4. 2D Stacked-Slab Neumann-Dirichlet Modes and Thin-Slab Added-Mass Limit -/

/-- Lateral Neumann wavenumber `q_k = k * π / W` on a slab of width `W`. -/
def slabWavenumber (W : ℝ) (k : ℕ) : ℝ := (k : ℝ) * Real.pi / W
theorem slabWavenumber_def (W : ℝ) (k : ℕ) : slabWavenumber W k = (k : ℝ) * Real.pi / W := by rfl
@[simp, grind =] theorem slabWavenumber_zero (W : ℝ) : slabWavenumber W 0 = 0 := by
  simp [slabWavenumber]

/-- Lateral cosine eigenmode `cos(q_k * x)` on `[0, W]` selected by homogeneous Neumann walls. -/
def slabLateralMode (W : ℝ) (k : ℕ) (x : ℝ) : ℝ := Real.cos (slabWavenumber W k * x)
theorem slabLateralMode_def (W : ℝ) (k : ℕ) (x : ℝ) :
    slabLateralMode W k x = Real.cos (slabWavenumber W k * x) := by rfl
@[simp, grind =] theorem slabLateralMode_zero_mode (W x : ℝ) : slabLateralMode W 0 x = 1 := by
  simp [slabLateralMode]
@[simp, grind =] theorem slabLateralMode_at_zero (W : ℝ) (k : ℕ) : slabLateralMode W k 0 = 1 := by
  simp [slabLateralMode]

/-- Exact first lateral derivative of `slabLateralMode W k`. -/
theorem hasDerivAt_slabLateralMode (W : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (slabLateralMode W k)
      (-slabWavenumber W k * Real.sin (slabWavenumber W k * x)) x := by
  have hlin : HasDerivAt (fun z ↦ slabWavenumber W k * z) (slabWavenumber W k) x := by
    simpa using (hasDerivAt_id x).const_mul (slabWavenumber W k)
  have hraw : HasDerivAt (slabLateralMode W k) _ x := hlin.cos
  convert hraw using 1; ring

/-- Exact lateral derivative formula for `slabLateralMode W k`. -/
theorem deriv_slabLateralMode (W : ℝ) (k : ℕ) (x : ℝ) :
    deriv (slabLateralMode W k) x =
      -slabWavenumber W k * Real.sin (slabWavenumber W k * x) :=
  (hasDerivAt_slabLateralMode W k x).deriv

private theorem hasDerivAt_deriv_slabLateralMode (W : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (slabLateralMode W k))
      (-(slabWavenumber W k ^ 2) * Real.cos (slabWavenumber W k * x)) x := by
  rw [funext (deriv_slabLateralMode W k)]
  have hlin : HasDerivAt (fun z ↦ slabWavenumber W k * z) (slabWavenumber W k) x := by
    simpa using (hasDerivAt_id x).const_mul (slabWavenumber W k)
  have hraw : HasDerivAt (fun z ↦ -slabWavenumber W k * Real.sin (slabWavenumber W k * z)) _ x :=
    hlin.sin.const_mul (-slabWavenumber W k)
  convert hraw using 1; ring

/-- Exact second lateral derivative of `slabLateralMode W k`. -/
theorem deriv_deriv_slabLateralMode (W : ℝ) (k : ℕ) (x : ℝ) :
    deriv (deriv (slabLateralMode W k)) x =
      -(slabWavenumber W k ^ 2) * Real.cos (slabWavenumber W k * x) :=
  (hasDerivAt_deriv_slabLateralMode W k x).deriv

/-- Neumann Sturm-Liouville eigenvalue equation `-X''(x) = q_k^2 X(x)` on `ℝ`. -/
theorem neg_deriv_deriv_slabLateralMode (W : ℝ) (k : ℕ) (x : ℝ) :
    -deriv (deriv (slabLateralMode W k)) x = slabWavenumber W k ^ 2 * slabLateralMode W k x := by
  rw [deriv_deriv_slabLateralMode, slabLateralMode_def]; ring

/-- Homogeneous Neumann boundary condition `X'(0) = 0` at `x = 0`. -/
@[simp, grind =]
theorem deriv_slabLateralMode_zero (W : ℝ) (k : ℕ) : deriv (slabLateralMode W k) 0 = 0 := by
  rw [deriv_slabLateralMode, mul_zero, Real.sin_zero, mul_zero]

/-- Homogeneous Neumann boundary condition `X'(W) = 0` at `x = W` (`0 < W`). -/
theorem deriv_slabLateralMode_width {W : ℝ} (hW : 0 < W) (k : ℕ) :
    deriv (slabLateralMode W k) W = 0 := by
  rw [deriv_slabLateralMode, slabWavenumber_def, div_mul_cancel₀ _ hW.ne',
    Real.sin_nat_mul_pi, mul_zero]

/-- Continuity and interval integrability of pairwise products of lateral cosine modes. -/
theorem intervalIntegrable_slabLateralMode_mul (W : ℝ) (j k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ slabLateralMode W j x * slabLateralMode W k x)
      MeasureTheory.volume a b :=
  (by unfold slabLateralMode; continuity : Continuous _).intervalIntegrable a b

private theorem integral_slabLateralMode_pos {W : ℝ} (hW : 0 < W) (m : ℕ) (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..W, slabLateralMode W m x = 0 := by
  let q := slabWavenumber W m
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hq_ne : q ≠ 0 := (div_pos (mul_pos hm_pos Real.pi_pos) hW).ne'
  let F : ℝ → ℝ := fun x ↦ Real.sin (q * x) / q
  have hF_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) W, HasDerivAt F (slabLateralMode W m x) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun z ↦ q * z) q x := by simpa using (hasDerivAt_id x).const_mul q
    have hraw : HasDerivAt F _ x := hlin.sin.div_const q
    convert hraw using 1
    rw [slabLateralMode_def, mul_div_cancel_right₀ _ hq_ne]
  have hint : IntervalIntegrable (slabLateralMode W m) MeasureTheory.volume 0 W :=
    (by unfold slabLateralMode; continuity : Continuous _).intervalIntegrable 0 W
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  have hqW : q * W = (m : ℝ) * Real.pi := by
    dsimp [q]; rw [slabWavenumber_def, div_mul_cancel₀ _ hW.ne']
  simp [F, hqW, Real.sin_nat_mul_pi]

private theorem slabLateralMode_mul_eq_half_add (W : ℝ) (j k : ℕ) (hjk : k ≤ j) (x : ℝ) :
    slabLateralMode W j x * slabLateralMode W k x =
      (slabLateralMode W (j - k) x + slabLateralMode W (j + k) x) / 2 := by
  have hsub : slabWavenumber W j * x - slabWavenumber W k * x = slabWavenumber W (j - k) * x := by
    rw [slabWavenumber_def, slabWavenumber_def, slabWavenumber_def, Nat.cast_sub hjk]; ring
  have hadd : slabWavenumber W j * x + slabWavenumber W k * x = slabWavenumber W (j + k) * x := by
    rw [slabWavenumber_def, slabWavenumber_def, slabWavenumber_def, Nat.cast_add]; ring
  have htrig : Real.cos (slabWavenumber W j * x) * Real.cos (slabWavenumber W k * x) =
      (Real.cos (slabWavenumber W j * x - slabWavenumber W k * x) +
        Real.cos (slabWavenumber W j * x + slabWavenumber W k * x)) / 2 := by
    rw [Real.cos_sub, Real.cos_add]; ring
  rw [slabLateralMode_def, slabLateralMode_def, slabLateralMode_def, slabLateralMode_def,
    htrig, hsub, hadd]

/-- Exact `L^2(0, W)` orthogonality of distinct lateral Neumann cosine modes (`0 < W`, `j ≠ k`). -/
theorem slabLateralMode_orthogonal {W : ℝ} (hW : 0 < W) {j k : ℕ} (hjk : j ≠ k) :
    (∫ x in (0 : ℝ)..W, slabLateralMode W j x * slabLateralMode W k x) = 0 := by
  have h_gt : ∀ {a b : ℕ}, b < a →
      (∫ x in (0 : ℝ)..W, slabLateralMode W a x * slabLateralMode W b x) = 0 := by
    intro a b hab
    have h_eq : (fun x ↦ slabLateralMode W a x * slabLateralMode W b x) =
        fun x ↦ (slabLateralMode W (a - b) x + slabLateralMode W (a + b) x) / 2 :=
      funext (slabLateralMode_mul_eq_half_add W a b hab.le)
    have hint1 : IntervalIntegrable (slabLateralMode W (a - b)) MeasureTheory.volume 0 W :=
      (by unfold slabLateralMode; continuity : Continuous _).intervalIntegrable 0 W
    have hint2 : IntervalIntegrable (slabLateralMode W (a + b)) MeasureTheory.volume 0 W :=
      (by unfold slabLateralMode; continuity : Continuous _).intervalIntegrable 0 W
    rw [h_eq, intervalIntegral.integral_div, intervalIntegral.integral_add hint1 hint2,
      integral_slabLateralMode_pos hW (a - b) (by omega),
      integral_slabLateralMode_pos hW (a + b) (by omega)]
    norm_num
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · rw [show (fun x ↦ slabLateralMode W j x * slabLateralMode W k x) =
        fun x ↦ slabLateralMode W k x * slabLateralMode W j x from funext fun _ ↦ mul_comm _ _]
    exact h_gt hlt
  · exact h_gt hgt

/-- `L^2(0, W)` squared norm of the constant `k = 0` Neumann mode equals `W`. -/
theorem slabLateralMode_sq_integral_zero (W : ℝ) :
    (∫ x in (0 : ℝ)..W, slabLateralMode W 0 x * slabLateralMode W 0 x) = W := by simp

/-- `L^2(0, W)` squared norm of every oscillatory Neumann cosine mode `k ≥ 1` equals `W / 2`. -/
theorem slabLateralMode_sq_integral_pos {W : ℝ} (hW : 0 < W) {k : ℕ} (hk : 1 ≤ k) :
    (∫ x in (0 : ℝ)..W, slabLateralMode W k x * slabLateralMode W k x) = W / 2 := by
  have h_eq : (fun x ↦ slabLateralMode W k x * slabLateralMode W k x) =
      fun x ↦ (slabLateralMode W 0 x + slabLateralMode W (k + k) x) / 2 := by
    ext x; simpa using slabLateralMode_mul_eq_half_add W k k le_rfl x
  have hint1 : IntervalIntegrable (slabLateralMode W 0) MeasureTheory.volume 0 W :=
    (by unfold slabLateralMode; continuity : Continuous _).intervalIntegrable 0 W
  have hint2 : IntervalIntegrable (slabLateralMode W (k + k)) MeasureTheory.volume 0 W :=
    (by unfold slabLateralMode; continuity : Continuous _).intervalIntegrable 0 W
  have h0 : (∫ x in (0 : ℝ)..W, slabLateralMode W 0 x) = W := by simp
  rw [h_eq, intervalIntegral.integral_div, intervalIntegral.integral_add hint1 hint2, h0,
    integral_slabLateralMode_pos hW (k + k) (by omega), add_zero]

/-- Combined `L^2(0, W)` squared-norm formula for all lateral Neumann modes `k : ℕ`. -/
theorem slabLateralMode_sq_integral {W : ℝ} (hW : 0 < W) (k : ℕ) :
    (∫ x in (0 : ℝ)..W, slabLateralMode W k x * slabLateralMode W k x) =
      if k = 0 then W else W / 2 := by
  split_ifs with hk
  · subst hk; exact slabLateralMode_sq_integral_zero W
  · exact slabLateralMode_sq_integral_pos hW (Nat.one_le_iff_ne_zero.mpr hk)

/-- Vertical hyperbolic harmonic amplitude `sinh(q * (L - y)) / sinh(q * L)` across `[0, L]`. -/
def slabVerticalMode (L q y : ℝ) : ℝ := Real.sinh (q * (L - y)) / Real.sinh (q * L)
theorem slabVerticalMode_def (L q y : ℝ) :
    slabVerticalMode L q y = Real.sinh (q * (L - y)) / Real.sinh (q * L) := by rfl

/-- Continuum flat-slab Steklov eigenvalue `κ * q * (cosh(q * L) / sinh(q * L))`. -/
def slabSteklov (κ L q : ℝ) : ℝ := κ * q * (Real.cosh (q * L) / Real.sinh (q * L))
theorem slabSteklov_def (κ L q : ℝ) :
    slabSteklov κ L q = κ * q * (Real.cosh (q * L) / Real.sinh (q * L)) := by rfl

/-- Unit interface trace of `slabVerticalMode L q` at `y = 0` (`0 < L`, `0 < q`). -/
theorem slabVerticalMode_zero {L q : ℝ} (hL : 0 < L) (hq : 0 < q) :
    slabVerticalMode L q 0 = 1 := by
  rw [slabVerticalMode_def, sub_zero, div_self (Real.sinh_pos_iff.mpr (mul_pos hq hL)).ne']

/-- Homogeneous Dirichlet trace of `slabVerticalMode L q` on the far face `y = L`. -/
@[simp, grind =]
theorem slabVerticalMode_far_face (L q : ℝ) : slabVerticalMode L q L = 0 := by
  simp [slabVerticalMode]

/-- Exact first vertical derivative of `slabVerticalMode L q`. -/
theorem hasDerivAt_slabVerticalMode (L q y : ℝ) :
    HasDerivAt (slabVerticalMode L q) (-q * Real.cosh (q * (L - y)) / Real.sinh (q * L)) y := by
  have hlin : HasDerivAt (fun z ↦ q * (L - z)) (-q) y := by
    have hraw : HasDerivAt (fun z ↦ q * (L - z)) _ y :=
      ((hasDerivAt_const y L).sub (hasDerivAt_id y)).const_mul q
    convert hraw using 1; ring
  have hraw : HasDerivAt (slabVerticalMode L q) _ y := hlin.sinh.div_const (Real.sinh (q * L))
  convert hraw using 1; ring

/-- Exact vertical derivative formula for `slabVerticalMode L q`. -/
theorem deriv_slabVerticalMode (L q y : ℝ) :
    deriv (slabVerticalMode L q) y = -q * Real.cosh (q * (L - y)) / Real.sinh (q * L) :=
  (hasDerivAt_slabVerticalMode L q y).deriv

private theorem hasDerivAt_deriv_slabVerticalMode (L q y : ℝ) :
    HasDerivAt (deriv (slabVerticalMode L q))
      (q ^ 2 * Real.sinh (q * (L - y)) / Real.sinh (q * L)) y := by
  rw [funext (deriv_slabVerticalMode L q)]
  have hlin : HasDerivAt (fun z ↦ q * (L - z)) (-q) y := by
    have hraw : HasDerivAt (fun z ↦ q * (L - z)) _ y :=
      ((hasDerivAt_const y L).sub (hasDerivAt_id y)).const_mul q
    convert hraw using 1; ring
  have hraw : HasDerivAt (fun z ↦ -q * Real.cosh (q * (L - z)) / Real.sinh (q * L)) _ y :=
    (hlin.cosh.const_mul (-q)).div_const (Real.sinh (q * L))
  convert hraw using 1; ring

/-- Exact second vertical derivative of `slabVerticalMode L q`. -/
theorem deriv_deriv_slabVerticalMode (L q y : ℝ) :
    deriv (deriv (slabVerticalMode L q)) y =
      q ^ 2 * Real.sinh (q * (L - y)) / Real.sinh (q * L) :=
  (hasDerivAt_deriv_slabVerticalMode L q y).deriv

/-- Vertical harmonic amplitude ODE `Y''(y) = q ^ 2 * Y(y)`. -/
theorem slabVerticalMode_ode (L q y : ℝ) :
    deriv (deriv (slabVerticalMode L q)) y = q ^ 2 * slabVerticalMode L q y := by
  rw [deriv_deriv_slabVerticalMode, slabVerticalMode_def, mul_div_assoc]

/-- Every separated mode `cos(q_k * x) * sinh(q_k * (L - y)) / sinh(q_k * L)` satisfies the 2D
Laplace PDE `∂_x^2 u + ∂_y^2 u = 0` on the slab. -/
theorem slabSeparatedMode_laplace_pde (W L : ℝ) (k : ℕ) (x y : ℝ) :
    deriv (deriv (fun ξ ↦ slabLateralMode W k ξ * slabVerticalMode L (slabWavenumber W k) y)) x +
      deriv (deriv (fun η ↦ slabLateralMode W k x * slabVerticalMode L (slabWavenumber W k) η)) y =
        0 := by
  let q := slabWavenumber W k
  let V := slabVerticalMode L q y
  let X := slabLateralMode W k x
  have hx1 : (deriv fun ξ ↦ slabLateralMode W k ξ * V) =
      fun ξ ↦ deriv (slabLateralMode W k) ξ * V := by
    ext ξ; rw [((hasDerivAt_slabLateralMode W k ξ).mul_const V).deriv, deriv_slabLateralMode]
  have hy1 : (deriv fun η ↦ X * slabVerticalMode L q η) =
      fun η ↦ X * deriv (slabVerticalMode L q) η := by
    ext η; rw [((hasDerivAt_slabVerticalMode L q η).const_mul X).deriv, deriv_slabVerticalMode]
  change deriv (deriv (fun ξ ↦ slabLateralMode W k ξ * V)) x +
    deriv (deriv (fun η ↦ X * slabVerticalMode L q η)) y = 0
  rw [hx1, ((hasDerivAt_deriv_slabLateralMode W k x).mul_const V).deriv,
    hy1, ((hasDerivAt_deriv_slabVerticalMode L q y).const_mul X).deriv]
  dsimp [X, V, q]; rw [slabLateralMode_def, slabVerticalMode_def]; ring

/-- Outward interface diffusive flux `-κ * Y'(0)` at `y = 0` equals `slabSteklov κ L q`. -/
theorem neg_mul_deriv_slabVerticalMode_zero (κ L q : ℝ) :
    -κ * deriv (slabVerticalMode L q) 0 = slabSteklov κ L q := by
  rw [deriv_slabVerticalMode, sub_zero, slabSteklov_def]; ring

/-- Strict positivity of `slabSteklov κ L q` for `0 < κ`, `0 < L`, and `0 < q`. -/
theorem slabSteklov_pos {κ L q : ℝ} (hκ : 0 < κ) (hL : 0 < L) (hq : 0 < q) :
    0 < slabSteklov κ L q :=
  mul_pos (mul_pos hκ hq)
    (div_pos (Real.cosh_pos (q * L)) (Real.sinh_pos_iff.mpr (mul_pos hq hL)))

/-- Hyperbolic convexity bound `sinh t ≤ t * cosh t` for all `0 ≤ t`. -/
theorem sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  let g : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (s * Real.sinh s) s := fun s ↦ by
    have hraw : HasDerivAt g _ s :=
      ((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)
    convert hraw using 1; dsimp; ring
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_deriv s).hasDerivWithinAt)
      (fun s hs ↦ mul_nonneg (interior_subset hs) (Real.sinh_nonneg_iff.mpr (interior_subset hs)))
  have h0 : g 0 ≤ g t := hg_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp only [g, zero_mul, Real.sinh_zero, sub_zero] at h0; linarith

/-- Lower bound `κ / L ≤ slabSteklov κ L q` (`0 < κ`, `0 < L`, `0 < q`). -/
theorem slabSteklov_ge_div {κ L q : ℝ} (hκ : 0 < κ) (hL : 0 < L) (hq : 0 < q) :
    κ / L ≤ slabSteklov κ L q := by
  have ht : 0 < q * L := mul_pos hq hL
  rw [slabSteklov_def, div_le_iff₀ hL]
  have h1 : 1 ≤ (q * L) * (Real.cosh (q * L) / Real.sinh (q * L)) := by
    rw [← mul_div_assoc, one_le_div (Real.sinh_pos_iff.mpr ht)]
    exact sinh_le_mul_cosh ht.le
  linarith [mul_le_mul_of_nonneg_left h1 hκ.le]

/-- Two-sided thin-slab enclosure `m_A ≤ slabSteklov (m_A * L) L q ≤ m_A * cosh(q * L)`. -/
theorem slabSteklov_lumped_bounds {m_A L q : ℝ} (hm_A : 0 < m_A) (hL : 0 < L) (hq : 0 < q) :
    m_A ≤ slabSteklov (m_A * L) L q ∧
      slabSteklov (m_A * L) L q ≤ m_A * Real.cosh (q * L) := by
  refine ⟨?_, ?_⟩
  · have hlow := slabSteklov_ge_div (mul_pos hm_A hL) hL hq
    rwa [mul_div_cancel_right₀ _ hL.ne'] at hlow
  · have ht : 0 < q * L := mul_pos hq hL
    have hdiv_le : (q * L) / Real.sinh (q * L) ≤ 1 :=
      (div_le_one (Real.sinh_pos_iff.mpr ht)).mpr (Real.self_le_sinh_iff.mpr ht.le)
    have hcosh_pos : 0 < m_A * Real.cosh (q * L) := mul_pos hm_A (Real.cosh_pos (q * L))
    rw [slabSteklov_def]
    calc
      m_A * L * q * (Real.cosh (q * L) / Real.sinh (q * L)) =
          (m_A * Real.cosh (q * L)) * ((q * L) / Real.sinh (q * L)) := by ring
      _ ≤ (m_A * Real.cosh (q * L)) * 1 := mul_le_mul_of_nonneg_left hdiv_le hcosh_pos.le
      _ = m_A * Real.cosh (q * L) := mul_one _

/-- Thin-slab lumped added-mass limit: holding `κ / L = m_A > 0` and `q > 0` fixed as `L → 0⁺`,
`slabSteklov (m_A * L) L q` converges to `m_A`. -/
theorem tendsto_slabSteklov_lumped {m_A q : ℝ} (hm_A : 0 < m_A) (hq : 0 < q) :
    Filter.Tendsto (fun L ↦ slabSteklov (m_A * L) L q)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds m_A) := by
  have h_upper_cont : Continuous (fun L : ℝ ↦ m_A * Real.cosh (q * L)) := by continuity
  have h_upper_lim : Filter.Tendsto (fun L : ℝ ↦ m_A * Real.cosh (q * L))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds m_A) := by
    simpa using (h_upper_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with L hL using (slabSteklov_lumped_bounds hm_A hL hq).1
  · filter_upwards [self_mem_nhdsWithin] with L hL using (slabSteklov_lumped_bounds hm_A hL hq).2

/-! ### 5. Large-Added-Mass Regime: Scalar Relaxation Saturation vs RN Decay -/

/-- Mode-independent lumped fluid Steklov spectrum `σ_{F, k} = Ma * σ₁` across `K` modes. -/
def lumpedFluidSpec {K : ℕ} (Ma σ₁ : ℝ) : Fin K → ℝ := fun _ ↦ Ma * σ₁
theorem lumpedFluidSpec_def {K : ℕ} (Ma σ₁ : ℝ) (k : Fin K) :
    lumpedFluidSpec Ma σ₁ k = Ma * σ₁ := by rfl
@[simp, grind =] theorem lumpedFluidSpec_apply {K : ℕ} (Ma σ₁ : ℝ) (k : Fin K) :
    lumpedFluidSpec Ma σ₁ k = Ma * σ₁ := by rfl

/-- Linearly growing solid Steklov spectrum `σ_{P, k} = (k + 1) * σ₁` for `k : Fin K`. -/
def linearSolidSpec {K : ℕ} (σ₁ : ℝ) (k : Fin K) : ℝ := ((k.1 : ℝ) + 1) * σ₁
theorem linearSolidSpec_def {K : ℕ} (σ₁ : ℝ) (k : Fin K) :
    linearSolidSpec σ₁ k = ((k.1 : ℝ) + 1) * σ₁ := by rfl
@[simp, grind =] theorem linearSolidSpec_apply {K : ℕ} (σ₁ : ℝ) (k : Fin K) :
    linearSolidSpec σ₁ k = ((k.1 : ℝ) + 1) * σ₁ := by rfl

/-- Unrelaxed DN spectral amplification on the `K`-mode lumped added-mass model equals `Ma`. -/
theorem unrelaxedDn_lumped_eq_Ma {K : ℕ} (hK : 1 ≤ K) {Ma σ₁ : ℝ} (hMa : 0 < Ma)
    (hσ₁ : 0 < σ₁) :
    (Finset.univ : Finset (Fin K)).sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      (fun k ↦ lumpedFluidSpec Ma σ₁ k / linearSolidSpec σ₁ k) = Ma := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    rw [lumpedFluidSpec_def, linearSolidSpec_def, mul_div_mul_right _ _ hσ₁.ne']
    exact div_le_self hMa.le (by linarith [Nat.cast_nonneg (α := ℝ) k.1])
  · let k₀ : Fin K := ⟨0, hK⟩
    have hle := Finset.le_sup'
      (f := fun k : Fin K ↦ lumpedFluidSpec Ma σ₁ k / linearSolidSpec σ₁ k)
      (Finset.mem_univ k₀)
    have hlhs : lumpedFluidSpec Ma σ₁ k₀ / linearSolidSpec σ₁ k₀ = Ma := by simp [k₀, hσ₁.ne']
    rwa [hlhs] at hle

/-- Spectral contraction factor of scalar-relaxed DN (`(1 - ω) I + ω T_DN`) with parameter `ω`. -/
def relaxedDnRate (K : ℕ) (hK : 1 ≤ K) (Ma ω : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin K)).sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    (fun k : Fin K ↦ |1 - ω * (1 + Ma / ((k.1 : ℝ) + 1))|)
theorem relaxedDnRate_def (K : ℕ) (hK : 1 ≤ K) (Ma ω : ℝ) :
    relaxedDnRate K hK Ma ω =
      (Finset.univ : Finset (Fin K)).sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        (fun k : Fin K ↦ |1 - ω * (1 + Ma / ((k.1 : ℝ) + 1))|) := by rfl

/-- Optimal constant scalar relaxation weight `ω_opt = 2 / ((1 + Ma / K) + (1 + Ma))`. -/
def optimalRelaxationParam (K : ℕ) (Ma : ℝ) : ℝ := 2 / ((1 + Ma / (K : ℝ)) + (1 + Ma))
theorem optimalRelaxationParam_def (K : ℕ) (Ma : ℝ) :
    optimalRelaxationParam K Ma = 2 / ((1 + Ma / (K : ℝ)) + (1 + Ma)) := by rfl

/-- Minimax scalar-relaxed DN contraction rate `((K - 1) * Ma) / (2 * K + (K + 1) * Ma)`. -/
def optimalRelaxedDnRate (K : ℕ) (Ma : ℝ) : ℝ :=
  ((K : ℝ) - 1) * Ma / (2 * (K : ℝ) + ((K : ℝ) + 1) * Ma)
theorem optimalRelaxedDnRate_def (K : ℕ) (Ma : ℝ) :
    optimalRelaxedDnRate K Ma =
      ((K : ℝ) - 1) * Ma / (2 * (K : ℝ) + ((K : ℝ) + 1) * Ma) := by rfl

/-- Universal minimax lower bound: no scalar relaxation weight `ω : ℝ` can achieve a smaller
`K`-mode amplification factor than `optimalRelaxedDnRate K Ma` (`1 ≤ K`, `0 < Ma`). -/
theorem optimalRelaxedDnRate_le_relaxedDnRate {K : ℕ} (hK : 1 ≤ K) {Ma : ℝ} (hMa : 0 < Ma)
    (ω : ℝ) :
    optimalRelaxedDnRate K Ma ≤ relaxedDnRate K hK Ma ω := by
  let k₀ : Fin K := ⟨0, by omega⟩
  let k₁ : Fin K := ⟨K - 1, by omega⟩
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hb₀ : |1 - ω * (1 + Ma)| ≤ relaxedDnRate K hK Ma ω := by
    rw [relaxedDnRate_def]
    have h := Finset.le_sup' (f := fun k : Fin K ↦ |1 - ω * (1 + Ma / ((k.1 : ℝ) + 1))|)
      (Finset.mem_univ k₀)
    rwa [show |1 - ω * (1 + Ma / ((k₀.1 : ℝ) + 1))| = |1 - ω * (1 + Ma)| by simp [k₀]] at h
  have hb₁ : |1 - ω * (1 + Ma / (K : ℝ))| ≤ relaxedDnRate K hK Ma ω := by
    rw [relaxedDnRate_def]
    have h := Finset.le_sup' (f := fun k : Fin K ↦ |1 - ω * (1 + Ma / ((k.1 : ℝ) + 1))|)
      (Finset.mem_univ k₁)
    rwa [show ((k₁.1 : ℝ) + 1) = (K : ℝ) by dsimp [k₁]; rw [Nat.cast_sub hK]; ring] at h
  have h_low₀ : ω * (1 + Ma) - 1 ≤ relaxedDnRate K hK Ma ω := by linarith [(abs_le.mp hb₀).1]
  have h_low₁ : 1 - ω * (1 + Ma / (K : ℝ)) ≤ relaxedDnRate K hK Ma ω := (abs_le.mp hb₁).2
  have hc₁ : 0 < 1 + Ma / (K : ℝ) := add_pos zero_lt_one (div_pos hMa hK_pos)
  have hcomb : (1 + Ma / (K : ℝ)) * (ω * (1 + Ma) - 1) +
      (1 + Ma) * (1 - ω * (1 + Ma / (K : ℝ))) ≤
      ((1 + Ma / (K : ℝ)) + (1 + Ma)) * relaxedDnRate K hK Ma ω := by nlinarith
  rw [show (1 + Ma / (K : ℝ)) * (ω * (1 + Ma) - 1) + (1 + Ma) * (1 - ω * (1 + Ma / (K : ℝ))) =
        ((K : ℝ) - 1) * Ma / (K : ℝ) by field_simp [hK_ne]; ring,
      show (1 + Ma / (K : ℝ)) + (1 + Ma) =
        (2 * (K : ℝ) + ((K : ℝ) + 1) * Ma) / (K : ℝ) by field_simp [hK_ne]; ring] at hcomb
  rw [optimalRelaxedDnRate_def, div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hcomb hK_pos.le
  have hsimp1 : (K : ℝ) * (((K : ℝ) - 1) * Ma / (K : ℝ)) = ((K : ℝ) - 1) * Ma :=
    mul_div_cancel₀ _ hK_ne
  have hsimp2 : (K : ℝ) * ((2 * (K : ℝ) + ((K : ℝ) + 1) * Ma) / (K : ℝ) *
      relaxedDnRate K hK Ma ω) =
      relaxedDnRate K hK Ma ω * (2 * (K : ℝ) + ((K : ℝ) + 1) * Ma) := by field_simp [hK_ne]
  linarith

/-- Exact attainment of the minimax scalar-relaxed DN rate at `optimalRelaxationParam K Ma`. -/
theorem relaxedDnRate_optimal {K : ℕ} (hK : 1 ≤ K) {Ma : ℝ} (hMa : 0 < Ma) :
    relaxedDnRate K hK Ma (optimalRelaxationParam K Ma) = optimalRelaxedDnRate K Ma := by
  apply le_antisymm _ (optimalRelaxedDnRate_le_relaxedDnRate hK hMa _)
  rw [relaxedDnRate_def]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hk_ge : (1 : ℝ) ≤ (k.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k.1]
  have hk_le : (k.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast k.2
  have hdiv_ge : Ma / (K : ℝ) ≤ Ma / ((k.1 : ℝ) + 1) :=
    div_le_div_of_nonneg_left hMa.le (by linarith) hk_le
  have hdiv_le : Ma / ((k.1 : ℝ) + 1) ≤ Ma := div_le_self hMa.le hk_ge
  have hc₁ : 0 < 1 + Ma / (K : ℝ) := add_pos zero_lt_one (div_pos hMa hK_pos)
  have hω_pos : 0 < optimalRelaxationParam K Ma := by rw [optimalRelaxationParam_def]; positivity
  have hden_pos : 0 < 2 * (K : ℝ) + ((K : ℝ) + 1) * Ma := by positivity
  have hsum_ne : (1 + Ma / (K : ℝ)) + (1 + Ma) ≠ 0 := by linarith
  have hend_top : 1 - optimalRelaxationParam K Ma * (1 + Ma / (K : ℝ)) =
      optimalRelaxedDnRate K Ma := by
    rw [optimalRelaxationParam_def, optimalRelaxedDnRate_def]
    field_simp [hK_ne, hsum_ne, hden_pos.ne']; ring
  have hend_bot : 1 - optimalRelaxationParam K Ma * (1 + Ma) = -optimalRelaxedDnRate K Ma := by
    rw [optimalRelaxationParam_def, optimalRelaxedDnRate_def]
    field_simp [hK_ne, hsum_ne, hden_pos.ne']; ring
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- High-added-mass saturation: as `Ma → +∞`, `optimalRelaxedDnRate K Ma` converges to
`(K - 1) / (K + 1)`. -/
theorem tendsto_optimalRelaxedDnRate_atTop (K : ℕ) :
    Filter.Tendsto (fun Ma ↦ optimalRelaxedDnRate K Ma)
      Filter.atTop (nhds (((K : ℝ) - 1) / ((K : ℝ) + 1))) := by
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have h_den : Filter.Tendsto (fun Ma : ℝ ↦ 2 * (K : ℝ) / Ma + ((K : ℝ) + 1))
      Filter.atTop (nhds ((K : ℝ) + 1)) := by
    simpa using (tendsto_const_nhds.div_atTop (Filter.tendsto_id (α := ℝ))).add
      (tendsto_const_nhds (x := (K : ℝ) + 1))
  have h_quot := (tendsto_const_nhds (x := (K : ℝ) - 1)).div h_den hK1_pos.ne'
  refine h_quot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Ma hMa
  simp only [Pi.div_apply, optimalRelaxedDnRate_def]
  field_simp [hMa.ne', (show 2 * (K : ℝ) + ((K : ℝ) + 1) * Ma ≠ 0 by positivity),
    (show 2 * (K : ℝ) / Ma + ((K : ℝ) + 1) ≠ 0 by positivity)]

private theorem relaxation_saturation_pos {K : ℕ} (hK2 : 2 ≤ K) :
    0 < ((K : ℝ) - 1) / ((K : ℝ) + 1) := by
  have hK_ge : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  exact div_pos (by linarith) (by linarith)

/-- Spectral contraction factor of Robin-Neumann coupling at impedance `α` on the `K`-mode lumped
added-mass model. -/
def addedMassRnRate (K : ℕ) (hK : 1 ≤ K) (Ma σ₁ α : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin K)).sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    (fun k : Fin K ↦ |α - linearSolidSpec σ₁ k| / (α + lumpedFluidSpec Ma σ₁ k))
theorem addedMassRnRate_def (K : ℕ) (hK : 1 ≤ K) (Ma σ₁ α : ℝ) :
    addedMassRnRate K hK Ma σ₁ α =
      (Finset.univ : Finset (Fin K)).sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        (fun k : Fin K ↦ |α - linearSolidSpec σ₁ k| / (α + lumpedFluidSpec Ma σ₁ k)) := by rfl

/-- Endpoint characterization reducing `addedMassRnRate` to the extreme modes `1` and `K`. -/
theorem addedMassRnRate_eq_max {K : ℕ} (hK : 1 ≤ K) {Ma σ₁ α : ℝ} (hσ₁ : 0 < σ₁)
    (hden : 0 < α + Ma * σ₁) :
    addedMassRnRate K hK Ma σ₁ α =
      max |α - σ₁| |α - (K : ℝ) * σ₁| / (α + Ma * σ₁) := by
  rw [addedMassRnRate_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    rw [lumpedFluidSpec_def, linearSolidSpec_def]
    refine div_le_div_of_nonneg_right ?_ hden.le
    have hk_low : σ₁ ≤ ((k.1 : ℝ) + 1) * σ₁ := by nlinarith [Nat.cast_nonneg (α := ℝ) k.1]
    have hk_high : ((k.1 : ℝ) + 1) * σ₁ ≤ (K : ℝ) * σ₁ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast k.2) hσ₁.le
    exact abs_le.mpr
      ⟨by linarith [neg_le_neg (le_max_right |α - σ₁| |α - (K : ℝ) * σ₁|),
          neg_abs_le (α - (K : ℝ) * σ₁)],
        by linarith [le_abs_self (α - σ₁), le_max_left |α - σ₁| |α - (K : ℝ) * σ₁|]⟩
  · rw [div_le_iff₀ hden]
    apply max_le
    · let k₀ : Fin K := ⟨0, by omega⟩
      have hle := Finset.le_sup'
        (f := fun k : Fin K ↦ |α - linearSolidSpec σ₁ k| / (α + lumpedFluidSpec Ma σ₁ k))
        (Finset.mem_univ k₀)
      rw [show |α - linearSolidSpec σ₁ k₀| / (α + lumpedFluidSpec Ma σ₁ k₀) =
          |α - σ₁| / (α + Ma * σ₁) by simp [k₀]] at hle
      exact (div_le_iff₀ hden).mp hle
    · let k₁ : Fin K := ⟨K - 1, by omega⟩
      have hle := Finset.le_sup'
        (f := fun k : Fin K ↦ |α - linearSolidSpec σ₁ k| / (α + lumpedFluidSpec Ma σ₁ k))
        (Finset.mem_univ k₁)
      have hk₁_val : linearSolidSpec σ₁ k₁ = (K : ℝ) * σ₁ := by
        rw [linearSolidSpec_def]; dsimp [k₁]; rw [Nat.cast_sub hK]; ring
      rw [hk₁_val, lumpedFluidSpec_def] at hle
      exact (div_le_iff₀ hden).mp hle

/-- Midpoint Robin impedance `α_mid = ((K + 1) / 2) * σ₁`. -/
def midpointImpedance (K : ℕ) (σ₁ : ℝ) : ℝ := (((K : ℝ) + 1) / 2) * σ₁
theorem midpointImpedance_def (K : ℕ) (σ₁ : ℝ) :
    midpointImpedance K σ₁ = (((K : ℝ) + 1) / 2) * σ₁ := by rfl
@[simp, grind =] theorem midpointImpedance_apply (K : ℕ) (σ₁ : ℝ) :
    midpointImpedance K σ₁ = (((K : ℝ) + 1) / 2) * σ₁ := by rfl

/-- Sweep-free Robin impedance `α⋆(Ma) = σ₁ * √(K * Ma)`. -/
def sweepFreeImpedance (K : ℕ) (Ma σ₁ : ℝ) : ℝ := σ₁ * Real.sqrt ((K : ℝ) * Ma)
theorem sweepFreeImpedance_def (K : ℕ) (Ma σ₁ : ℝ) :
    sweepFreeImpedance K Ma σ₁ = σ₁ * Real.sqrt ((K : ℝ) * Ma) := by rfl
@[simp, grind =] theorem sweepFreeImpedance_apply (K : ℕ) (Ma σ₁ : ℝ) :
    sweepFreeImpedance K Ma σ₁ = σ₁ * Real.sqrt ((K : ℝ) * Ma) := by rfl

/-- Equivalence of `sweepFreeImpedance` with the geometric mean `√((Ma * σ₁) * (K * σ₁))`. -/
theorem sweepFreeImpedance_eq_sqrt (K : ℕ) {Ma σ₁ : ℝ} (hMa : 0 ≤ Ma) (hσ₁ : 0 ≤ σ₁) :
    Real.sqrt ((Ma * σ₁) * ((K : ℝ) * σ₁)) = sweepFreeImpedance K Ma σ₁ := by
  have hmul : (Ma * σ₁) * ((K : ℝ) * σ₁) = ((K : ℝ) * Ma) * σ₁ ^ 2 := by ring
  rw [hmul, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg K) hMa), Real.sqrt_sq hσ₁,
    sweepFreeImpedance_def, mul_comm]

/-- Exact RN contraction rate `(K - 1) / (K + 1 + 2 * Ma)` at `midpointImpedance K σ₁`. -/
theorem addedMassRnRate_midpoint {K : ℕ} (hK : 1 ≤ K) {Ma σ₁ : ℝ} (hMa : 0 < Ma) (hσ₁ : 0 < σ₁) :
    addedMassRnRate K hK Ma σ₁ (midpointImpedance K σ₁) =
      ((K : ℝ) - 1) / ((K : ℝ) + 1 + 2 * Ma) := by
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hden : 0 < midpointImpedance K σ₁ + Ma * σ₁ := by rw [midpointImpedance_def]; nlinarith
  rw [addedMassRnRate_eq_max hK hσ₁ hden, midpointImpedance_def]
  have hnonneg : 0 ≤ (((K : ℝ) - 1) / 2) * σ₁ := by nlinarith
  have h1 : |(((K : ℝ) + 1) / 2) * σ₁ - σ₁| = (((K : ℝ) - 1) / 2) * σ₁ := by
    rw [show (((K : ℝ) + 1) / 2) * σ₁ - σ₁ = (((K : ℝ) - 1) / 2) * σ₁ by ring,
      abs_of_nonneg hnonneg]
  have h2 : |(((K : ℝ) + 1) / 2) * σ₁ - (K : ℝ) * σ₁| = (((K : ℝ) - 1) / 2) * σ₁ := by
    rw [show (((K : ℝ) + 1) / 2) * σ₁ - (K : ℝ) * σ₁ = -((((K : ℝ) - 1) / 2) * σ₁) by ring,
      abs_neg, abs_of_nonneg hnonneg]
  rw [h1, h2, max_self]
  field_simp [hσ₁.ne', (show (K : ℝ) + 1 + 2 * Ma ≠ 0 by linarith)]

/-- Global optimality of `midpointImpedance K σ₁` among all positive Robin impedances `α > 0`. -/
theorem addedMassRnRate_midpoint_le {K : ℕ} (hK : 1 ≤ K) {Ma σ₁ α : ℝ} (hMa : 0 < Ma)
    (hσ₁ : 0 < σ₁) (hα : 0 < α) :
    addedMassRnRate K hK Ma σ₁ (midpointImpedance K σ₁) ≤ addedMassRnRate K hK Ma σ₁ α := by
  have hden : 0 < α + Ma * σ₁ := by nlinarith
  rw [addedMassRnRate_midpoint hK hMa hσ₁, addedMassRnRate_eq_max hK hσ₁ hden,
    div_le_div_iff₀ (by positivity) hden]
  rcases le_or_gt α (midpointImpedance K σ₁) with hle | hgt
  · have h_abs : (K : ℝ) * σ₁ - α ≤ max |α - σ₁| |α - (K : ℝ) * σ₁| :=
      (by rw [abs_sub_comm]; exact le_abs_self _ : (K : ℝ) * σ₁ - α ≤ |α - (K : ℝ) * σ₁|).trans
        (le_max_right _ _)
    rw [midpointImpedance_def] at hle
    have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  · have h_abs : α - σ₁ ≤ max |α - σ₁| |α - (K : ℝ) * σ₁| :=
      (le_abs_self _).trans (le_max_left _ _)
    rw [midpointImpedance_def] at hgt
    nlinarith

/-- `O(1 / Ma)` convergence to `0` of the RN contraction rate at `midpointImpedance K σ₁`. -/
theorem tendsto_addedMassRnRate_midpoint_atTop {K : ℕ} (hK : 1 ≤ K) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) :
    Filter.Tendsto (fun Ma ↦ addedMassRnRate K hK Ma σ₁ (midpointImpedance K σ₁))
      Filter.atTop (nhds 0) := by
  have h_inv : Filter.Tendsto (fun Ma : ℝ ↦ ((K : ℝ) + 1) / Ma + 2) Filter.atTop (nhds 2) := by
    simpa using (tendsto_const_nhds.div_atTop (Filter.tendsto_id (α := ℝ))).add
      (tendsto_const_nhds (x := (2 : ℝ)))
  have h_num : Filter.Tendsto (fun Ma : ℝ ↦ ((K : ℝ) - 1) / Ma) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_id (α := ℝ))
  have h_quot := h_num.div h_inv two_ne_zero
  rw [zero_div] at h_quot
  refine h_quot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Ma hMa
  simp only [Pi.div_apply]
  rw [addedMassRnRate_midpoint hK hMa hσ₁]
  field_simp [hMa.ne', (show (K : ℝ) + 1 + 2 * Ma ≠ 0 by positivity),
    (show ((K : ℝ) + 1) / Ma + 2 ≠ 0 by positivity)]

/-- Exact RN contraction rate `(√(K * Ma) - 1) / (√(K * Ma) + Ma)` at `sweepFreeImpedance` for
`(K : ℝ) ≤ Ma`. -/
theorem addedMassRnRate_sweepFree {K : ℕ} (hK : 1 ≤ K) {Ma σ₁ : ℝ} (hKMa : (K : ℝ) ≤ Ma)
    (hσ₁ : 0 < σ₁) :
    addedMassRnRate K hK Ma σ₁ (sweepFreeImpedance K Ma σ₁) =
      (Real.sqrt ((K : ℝ) * Ma) - 1) / (Real.sqrt ((K : ℝ) * Ma) + Ma) := by
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hMa_pos : 0 < Ma := by linarith
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt ((K : ℝ) * Ma) := by
    have h1 := Real.sqrt_le_sqrt (show (K : ℝ) ^ 2 ≤ (K : ℝ) * Ma by nlinarith)
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hden : 0 < sweepFreeImpedance K Ma σ₁ + Ma * σ₁ := by
    rw [sweepFreeImpedance_def]; positivity
  rw [addedMassRnRate_eq_max hK hσ₁ hden, sweepFreeImpedance_def]
  have h_abs1 : |σ₁ * Real.sqrt ((K : ℝ) * Ma) - σ₁| = (Real.sqrt ((K : ℝ) * Ma) - 1) * σ₁ := by
    rw [show σ₁ * Real.sqrt ((K : ℝ) * Ma) - σ₁ = (Real.sqrt ((K : ℝ) * Ma) - 1) * σ₁ by ring,
      abs_of_nonneg (by nlinarith)]
  have h_abs2 : |σ₁ * Real.sqrt ((K : ℝ) * Ma) - (K : ℝ) * σ₁| =
      (Real.sqrt ((K : ℝ) * Ma) - (K : ℝ)) * σ₁ := by
    rw [show σ₁ * Real.sqrt ((K : ℝ) * Ma) - (K : ℝ) * σ₁ =
        (Real.sqrt ((K : ℝ) * Ma) - (K : ℝ)) * σ₁ by ring, abs_of_nonneg (by nlinarith)]
  rw [h_abs1, h_abs2, max_eq_left (by nlinarith)]
  field_simp [hσ₁.ne', (show Real.sqrt ((K : ℝ) * Ma) + Ma ≠ 0 by positivity)]

/-- `O(1 / √Ma)` convergence to `0` of the RN contraction rate at `sweepFreeImpedance K Ma σ₁`. -/
theorem tendsto_addedMassRnRate_sweepFree_atTop {K : ℕ} (hK : 1 ≤ K) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) :
    Filter.Tendsto (fun Ma ↦ addedMassRnRate K hK Ma σ₁ (sweepFreeImpedance K Ma σ₁))
      Filter.atTop (nhds 0) := by
  have h_sqrt_atTop : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    refine fun b ↦ ⟨max 0 b ^ 2, fun x hx ↦ ?_⟩
    calc
      b ≤ max 0 b := le_max_right 0 b
      _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have h_term1 : Filter.Tendsto (fun Ma : ℝ ↦ Real.sqrt (K : ℝ) / Real.sqrt Ma)
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop h_sqrt_atTop
  have h_term2 : Filter.Tendsto (fun Ma : ℝ ↦ (1 : ℝ) / Ma) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_id (α := ℝ))
  have h_num := h_term1.sub h_term2
  rw [sub_zero] at h_num
  have h_den := h_term1.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at h_den
  have h_quot := h_num.div h_den one_ne_zero
  rw [zero_div] at h_quot
  refine h_quot.congr' ?_
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  filter_upwards [Filter.eventually_ge_atTop (K : ℝ)] with Ma hKMa
  have hMa_pos : 0 < Ma := by linarith
  simp only [Pi.div_apply]
  rw [addedMassRnRate_sweepFree hK hKMa hσ₁, Real.sqrt_mul (Nat.cast_nonneg K) Ma]
  set s := Real.sqrt Ma
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hMa_pos
  have hMa_eq : Ma = s ^ 2 := (Real.sq_sqrt hMa_pos.le).symm
  rw [hMa_eq]
  field_simp [hs_pos.ne', (show Real.sqrt (K : ℝ) * s + s ^ 2 ≠ 0 by positivity),
    (show Real.sqrt (K : ℝ) / s + 1 ≠ 0 by positivity)]

/-- Asymptotic crossover dominance: for `2 ≤ K` and `0 < σ₁`, eventually in `Filter.atTop`, both
`midpointImpedance` and `sweepFreeImpedance` achieve strictly smaller RN contraction rates than
`optimalRelaxedDnRate K Ma`. -/
theorem eventually_addedMassRnRate_lt_optimalRelaxedDnRate {K : ℕ} (hK2 : 2 ≤ K) {σ₁ : ℝ}
    (hσ₁ : 0 < σ₁) :
    ∀ᶠ Ma in Filter.atTop,
      addedMassRnRate K (by omega) Ma σ₁ (midpointImpedance K σ₁) < optimalRelaxedDnRate K Ma ∧
        addedMassRnRate K (by omega) Ma σ₁ (sweepFreeImpedance K Ma σ₁) <
          optimalRelaxedDnRate K Ma := by
  have hK1 : 1 ≤ K := by omega
  have hsat_pos : 0 < ((K : ℝ) - 1) / ((K : ℝ) + 1) := relaxation_saturation_pos hK2
  filter_upwards [(tendsto_addedMassRnRate_midpoint_atTop hK1 hσ₁).eventually_lt
      (tendsto_optimalRelaxedDnRate_atTop K) hsat_pos,
    (tendsto_addedMassRnRate_sweepFree_atTop hK1 hσ₁).eventually_lt
      (tendsto_optimalRelaxedDnRate_atTop K) hsat_pos] with Ma h1 h2
  exact ⟨h1, h2⟩

/-- Uniform high-added-mass dominance of RN (at both `midpointImpedance` and `sweepFreeImpedance`)
over every constant scalar DN relaxation parameter `ω : ℝ`. -/
theorem eventually_addedMassRnRate_lt_relaxedDnRate {K : ℕ} (hK2 : 2 ≤ K) {σ₁ : ℝ}
    (hσ₁ : 0 < σ₁) :
    ∀ᶠ Ma in Filter.atTop, ∀ ω : ℝ,
      addedMassRnRate K (by omega) Ma σ₁ (midpointImpedance K σ₁) <
          relaxedDnRate K (by omega) Ma ω ∧
        addedMassRnRate K (by omega) Ma σ₁ (sweepFreeImpedance K Ma σ₁) <
          relaxedDnRate K (by omega) Ma ω := by
  have hK1 : 1 ≤ K := by omega
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    eventually_addedMassRnRate_lt_optimalRelaxedDnRate hK2 hσ₁] with Ma hMa hlt ω
  have hmin := optimalRelaxedDnRate_le_relaxedDnRate hK1 hMa ω
  exact ⟨hlt.1.trans_le hmin, hlt.2.trans_le hmin⟩

end Papers.arxiv_2606_14181

end
end
