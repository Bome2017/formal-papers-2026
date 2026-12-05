module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Mykhailo Potomkin, "Kinetics of an
   Expanding Bacterial Colony: Continuum Modeling and Analysis", arXiv:2608.22640 (v1),
   https://arxiv.org/abs/2608.22640. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22640.RadialProfile

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2608_22640.VerticalAsymptotics

/-!
# Radial Profile Comparison, Uniform Flux Bounds, and Peripheral Growth Layer

Domain-radius monotonicity, large-disk interior nutrient depletion, uniform positive lower and
upper bounds on the outer boundary nutrient flux `c_R'(R)`, uniform `O(1)` bounds on the
peripheral active-growth ring width `R - R_α`, and the Section 4.2 boundary-layer problem
`\eqref{bar_bar_C}` with exact large-radius outer-flux convergence `\eqref{exact_asymptotics}`
(`arXiv:2608.22640v1`).

## Main declarations

* `isRadialSteadySol_restrict`, `radialSteadySol_restrict_eq`, `radialUnitSol`: sub-disk
  consistency and rescaled unit-disk steady profile `ĉ_R(s) = c_R(R s)`.
* `radialSteadySol_lt_of_lt`, `derivWithin_radialSteadySol_lt_of_lt`,
  `mul_derivWithin_radialSteadySol_lt_of_lt`, `radialSteadySol_comparison_of_lt`: strict
  domain-radius comparison of `c_R`, `c_R'`, and total boundary flux `R c_R'(R)`.
* `tendsto_radialSteadySol_atTop`, `tendsto_sSup_radialSteadySol_atTop`: uniform interior decay of
  `c_R` to `0` on compact intervals `[0, R₀]` as `R → ∞`.
* `radialFluxLower`, `radialFluxUpper`, `radialEnergy`, `radialQuadEnergy`,
  `derivWithin_radialSteadySol_bounds_of_radialEnergy`, `radialEnergy_radialSteadySol_bounds`,
  `derivWithin_radialSteadySol_at_radius_bounds`: radial energy functional and uniform two-sided
  bounds on `c_R'(R)` for `R > 1`.
* `peripheral_ring_width_bounds`, `eventually_exists_peripheral_ring_radius`: uniform `O(1)` width
  estimates and asymptotic existence for the peripheral active-growth ring `[R_α, R]`.
* `IsRadialBoundaryLayerSol`, `isRadialBoundaryLayerSol_def`, `isRadialBoundaryLayerSol_iff`,
  `radialBoundaryLayerSol`, `isRadialBoundaryLayerSol_radialBoundaryLayerSol`,
  `isRadialBoundaryLayerSol_unique`, `existsUnique_isRadialBoundaryLayerSol`,
  `derivWithin_radialBoundaryLayerSol_zero`, `neg_derivWithin_radialBoundaryLayerSol_zero`:
  existence, uniqueness, positivity, strict monotonicity, and exact boundary slope `-c̄'(0) =
  √(2 Λ(c₀))` for `\eqref{bar_bar_C}`.
* `derivWithin_radialSteadySol_at_radius_lt_sqrt`,
  `tendsto_derivWithin_radialSteadySol_at_radius_atTop`,
  `tendsto_derivWithin_radialSteadySol_at_radius_boundaryLayer`: strict upper bound `c_R'(R) <
  √(2 Λ(c₀))` for all `R > 0` and exact asymptotic convergence `\eqref{exact_asymptotics}`.

## Source correspondence

* `li2026bacterial.tex` (`arXiv:2608.22640v1`):
  - Section 4.2 (`\label{bar_bar_C}`, lines 3483–3522):
    `IsRadialBoundaryLayerSol`, `radialBoundaryLayerSol`,
    `isRadialBoundaryLayerSol_radialBoundaryLayerSol`, `isRadialBoundaryLayerSol_unique`,
    `existsUnique_isRadialBoundaryLayerSol`, `derivWithin_radialBoundaryLayerSol_zero`,
    `derivWithin_radialSteadySol_at_radius_lt_sqrt`,
    `tendsto_derivWithin_radialSteadySol_at_radius_atTop`,
    `tendsto_derivWithin_radialSteadySol_at_radius_boundaryLayer`.
  - Section 4.2 & 4.3 (`\label{barbarc}`, lines 3459–3470, 3854–3861): `radialUnitSol`,
    `deriv_mul_deriv_radialUnitSol`, `derivWithin_radialUnitSol_one`.
  - Section 4.3 (`\label{p:cDisk}`, lines 3735–3922): `radialSteadySol_lt_of_lt`,
    `derivWithin_radialSteadySol_lt_of_lt`, `mul_derivWithin_radialSteadySol_lt_of_lt`,
    `radialSteadySol_comparison_of_lt`, `tendsto_radialSteadySol_atTop`,
    `tendsto_sSup_radialSteadySol_atTop`.
  - Section 4.3 (`\label{t:radialexp}`, lines 3960–4163): `radialFluxLower`,
    `radialFluxUpper`, `radialEnergy`, `radialQuadEnergy`,
    `mul_radius_mul_derivWithin_radialSteadySol_eq`,
    `derivWithin_radialSteadySol_bounds_of_radialEnergy`, `radialEnergy_radialSteadySol_bounds`,
    `derivWithin_radialSteadySol_at_radius_bounds`.
  - Section 4.3 (`\label{c:boundarylayer}`, lines 4166–4204):
    `isRadialSteadySol_restrict`, `radialSteadySol_restrict_eq`, `peripheral_ring_width_bounds`,
    `eventually_exists_peripheral_ring_radius`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Papers.arxiv_2608_22640

/-! ### Sub-disk restriction and rescaled unit-disk steady profile -/

/-- For `0 < R` and `0 < c₀`, `deriv (radialSteadySol R c₀)` is continuous on `[0, R]`. -/
theorem continuousOn_deriv_radialSteadySol {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    ContinuousOn (deriv (radialSteadySol R c₀)) (Icc 0 R) :=
  (((contDiffOn_radialSteadySol_Icc hR hc₀).of_le one_le_two).continuousOn_derivWithin
    (uniqueDiffOn_Icc hR) le_rfl).congr fun _ hr ↦
      (derivWithin_radialSteadySol_eq_deriv hR hc₀ hr).symm

/-- For `0 < R` and `0 < c₀`, `s ↦ monodRate (radialSteadySol R c₀ s)` is continuous on `[0, R]`. -/
theorem continuousOn_monodRate_radialSteadySol {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    ContinuousOn (fun s ↦ monodRate (radialSteadySol R c₀ s)) (Icc 0 R) :=
  contDiffOn_monodRate.continuousOn.comp (continuousOn_radialSteadySol hR hc₀)
    fun s _ ↦ mem_Ioi.mpr (by linarith [radialSteadySol_pos (r := s) hR hc₀])

/-- For `0 < R` and `0 < c₀`, `s ↦ s * monodRate (radialSteadySol R c₀ s)` is continuous on
`[0, R]`. -/
theorem continuousOn_mul_monodRate_radialSteadySol {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    ContinuousOn (fun s ↦ s * monodRate (radialSteadySol R c₀ s)) (Icc 0 R) :=
  continuousOn_id.mul (continuousOn_monodRate_radialSteadySol hR hc₀)

private lemma continuous_deriv_besselRadialSol (c₀ α R : ℝ) :
    Continuous (deriv (besselRadialSol c₀ α R)) := by
  have hc2 : ContDiff ℝ 2 (besselRadialSol c₀ α R) :=
    (contDiff_besselRadialSol c₀ α R).of_le (by norm_cast)
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hc2
  exact hc2.2.2.continuous

/-- Restriction of `radialSteadySol R c₀` to any sub-disk `[0, r]` (`0 < r ≤ R`) solves the radial
steady-state BVP with boundary value `radialSteadySol R c₀ r`. -/
theorem isRadialSteadySol_restrict {R c₀ r : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (hr₀ : 0 < r)
    (hrR : r ≤ R) :
    IsRadialSteadySol r (radialSteadySol R c₀ r) (radialSteadySol R c₀) := by
  rw [isRadialSteadySol_iff]
  have hc₂ := contDiffOn_radialSteadySol_Icc hR hc₀
  refine ⟨hc₂.mono (Ioo_subset_Ioo_right hrR |>.trans Ioo_subset_Icc_self),
    (hc₂.of_le one_le_two).mono (Icc_subset_Icc_right hrR),
    fun s hs ↦ deriv_mul_deriv_radialSteadySol hR hc₀ ⟨hs.1, hs.2.trans_le hrR⟩, ?_, rfl⟩
  rw [(hasDerivAt_radialSteadySol hR hc₀).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hr₀ 0 ⟨le_rfl, hr₀.le⟩), deriv_radialSteadySol_zero hR hc₀]

/-- Sub-disk consistency: `radialSteadySol r (radialSteadySol R c₀ r)` coincides with
`radialSteadySol R c₀` on `[0, r]` whenever `0 < r ≤ R`. -/
theorem radialSteadySol_restrict_eq {R c₀ r s : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (hr₀ : 0 < r)
    (hrR : r ≤ R) (hs : s ∈ Icc 0 r) :
    radialSteadySol r (radialSteadySol R c₀ r) s = radialSteadySol R c₀ s :=
  (eq_radialSteadySol_of_isRadialSteadySol hr₀ (radialSteadySol_pos hR hc₀)
    (isRadialSteadySol_restrict hR hc₀ hr₀ hrR) (fun _ _ ↦ radialSteadySol_nonneg hR hc₀) hs).symm

/-- Rescaled unit-disk radial nutrient profile `radialSteadySol R c₀ (R * s)` on `[0, 1]`. -/
def radialUnitSol (R c₀ s : ℝ) : ℝ := radialSteadySol R c₀ (R * s)

/-- Unfolds `radialUnitSol` to `radialSteadySol R c₀ (R * s)`. -/
theorem radialUnitSol_def (R c₀ s : ℝ) : radialUnitSol R c₀ s = radialSteadySol R c₀ (R * s) := by
  rfl

/-- For `0 < R` and `0 < c₀`, `radialUnitSol R c₀` is `C²` on `[0, 1]`. -/
theorem contDiffOn_radialUnitSol {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    ContDiffOn ℝ 2 (radialUnitSol R c₀) (Icc 0 1) := by
  rw [funext (radialUnitSol_def R c₀)]
  exact (contDiffOn_radialSteadySol_Icc hR hc₀).comp (contDiffOn_const.mul contDiffOn_id)
    fun s hs ↦ ⟨mul_nonneg hR.le hs.1, mul_le_of_le_one_right hR.le hs.2⟩

/-- Derivative of `radialUnitSol R c₀` at any `s : ℝ`. -/
theorem hasDerivAt_radialUnitSol {R c₀ s : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    HasDerivAt (radialUnitSol R c₀) (R * deriv (radialSteadySol R c₀) (R * s)) s := by
  have hinner : HasDerivAt (fun τ ↦ R * τ) R s :=
    ((hasDerivAt_id' s).const_mul R).congr_deriv (mul_one R)
  exact (((hasDerivAt_radialSteadySol hR hc₀).comp s hinner).congr_of_eventuallyEq
    (Eventually.of_forall (radialUnitSol_def R c₀))).congr_deriv (mul_comm _ R)

/-- Formula `deriv (radialUnitSol R c₀) s = R * deriv (radialSteadySol R c₀) (R * s)`. -/
theorem deriv_radialUnitSol {R c₀ s : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    deriv (radialUnitSol R c₀) s = R * deriv (radialSteadySol R c₀) (R * s) :=
  (hasDerivAt_radialUnitSol hR hc₀).deriv

/-- On `[0, 1]`, `derivWithin (radialUnitSol R c₀) (Icc 0 1)` agrees with `deriv`. -/
theorem derivWithin_radialUnitSol_eq_deriv {R c₀ s : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀)
    (hs : s ∈ Icc 0 1) :
    derivWithin (radialUnitSol R c₀) (Icc 0 1) s = deriv (radialUnitSol R c₀) s := by
  rw [deriv_radialUnitSol hR hc₀]
  exact (hasDerivAt_radialUnitSol hR hc₀).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs)

/-- Outer boundary value `radialUnitSol R c₀ 1 = c₀`. -/
theorem radialUnitSol_one {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) : radialUnitSol R c₀ 1 = c₀ := by
  rw [radialUnitSol_def, mul_one, radialSteadySol_at_radius hR hc₀]

/-- Symmetry boundary condition `derivWithin (radialUnitSol R c₀) (Icc 0 1) 0 = 0`. -/
theorem derivWithin_radialUnitSol_zero {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    derivWithin (radialUnitSol R c₀) (Icc 0 1) 0 = 0 := by
  rw [derivWithin_radialUnitSol_eq_deriv hR hc₀ ⟨le_rfl, zero_le_one⟩, deriv_radialUnitSol hR hc₀,
    mul_zero, deriv_radialSteadySol_zero hR hc₀, mul_zero]

/-- Rescaled outer flux `ĉ_R'(1) = R c_R'(R)`. -/
theorem derivWithin_radialUnitSol_one {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    derivWithin (radialUnitSol R c₀) (Icc 0 1) 1 =
      R * derivWithin (radialSteadySol R c₀) (Icc 0 R) R := by
  rw [derivWithin_radialUnitSol_eq_deriv hR hc₀ ⟨zero_le_one, le_rfl⟩, deriv_radialUnitSol hR hc₀,
    mul_one, derivWithin_radialSteadySol_eq_deriv hR hc₀ ⟨hR.le, le_rfl⟩]

/-- Derivative of `τ ↦ τ * deriv (radialUnitSol R c₀) τ` at every `s ∈ [0, 1]`. -/
theorem hasDerivAt_mul_deriv_radialUnitSol {R c₀ s : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀)
    (hs : s ∈ Icc 0 1) :
    HasDerivAt (fun τ ↦ τ * deriv (radialUnitSol R c₀) τ)
      (R ^ 2 * s * monodRate (radialUnitSol R c₀ s)) s := by
  have hRs : R * s ∈ Icc 0 R := ⟨mul_nonneg hR.le hs.1, mul_le_of_le_one_right hR.le hs.2⟩
  have hinner : HasDerivAt (fun τ ↦ R * τ) R s :=
    ((hasDerivAt_id' s).const_mul R).congr_deriv (mul_one R)
  have hcomp := (hasDerivAt_mul_deriv_radialSteadySol hR hc₀ hRs).comp s hinner
  have heq : ∀ τ, τ * deriv (radialUnitSol R c₀) τ =
      (R * τ) * deriv (radialSteadySol R c₀) (R * τ) := fun τ ↦ by
    rw [deriv_radialUnitSol hR hc₀]; ring
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall heq)).congr_deriv ?_
  rw [radialUnitSol_def]; ring

/-- Rescaled ODE `(s ĉ_R'(s))' = R² s * monodRate (ĉ_R(s))` on `(0, 1)`. -/
theorem deriv_mul_deriv_radialUnitSol {R c₀ s : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (hs : s ∈ Ioo 0 1) :
    deriv (fun τ ↦ τ * deriv (radialUnitSol R c₀) τ) s =
      R ^ 2 * s * monodRate (radialUnitSol R c₀ s) :=
  (hasDerivAt_mul_deriv_radialUnitSol hR hc₀ (Ioo_subset_Icc_self hs)).deriv

/-- Strict positivity `0 < radialUnitSol R c₀ s` for `0 < R` and `0 < c₀`. -/
theorem radialUnitSol_pos {R c₀ s : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) : 0 < radialUnitSol R c₀ s := by
  rw [radialUnitSol_def]; exact radialSteadySol_pos hR hc₀

/-- Upper bound `radialUnitSol R c₀ s ≤ c₀` for `s ∈ [0, 1]`. -/
theorem radialUnitSol_le_c₀ {R c₀ s : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (hs : s ∈ Icc 0 1) :
    radialUnitSol R c₀ s ≤ c₀ := by
  rw [radialUnitSol_def]
  exact radialSteadySol_le_c₀ hR hc₀ ⟨mul_nonneg hR.le hs.1, mul_le_of_le_one_right hR.le hs.2⟩

/-! ### Domain-radius comparison and large-disk interior decay -/

private lemma nonneg_of_radial_subsol {a : ℝ} (ha : 0 < a) {u : ℝ → ℝ}
    (hu_diff : ∀ r ∈ Icc 0 a, DifferentiableAt ℝ u r)
    (hm_cont : ContinuousOn (fun s ↦ s * deriv u s) (Icc 0 a)) (hua : 0 ≤ u a)
    (hneg : ∀ r ∈ Ioo 0 a, u r < 0 → ∃ d < 0, HasDerivAt (fun s ↦ s * deriv u s) d r) :
    ∀ r ∈ Icc 0 a, 0 ≤ u r := by
  have hu_cont : ContinuousOn u (Icc 0 a) :=
    fun r hr ↦ (hu_diff r hr).continuousAt.continuousWithinAt
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, ha.le⟩ hu_cont
  suffices h0 : 0 ≤ u r₀ from fun r hr ↦ h0.trans (isMinOn_iff.mp hmin r hr)
  by_contra! hlt
  have hr₀_lt : r₀ < a := lt_of_le_of_ne hr₀.2 (by rintro rfl; linarith)
  let m : ℝ → ℝ := fun s ↦ s * deriv u s
  have hm₀ : m r₀ = 0 := by
    rcases eq_or_lt_of_le hr₀.1 with rfl | hr₀_pos; · simp [m]
    exact mul_eq_zero_of_right r₀ ((hmin.isLocalMin (Icc_mem_nhds hr₀_pos hr₀_lt)).deriv_eq_zero)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hu_cont r₀ hr₀).eventually (gt_mem_nhds hlt))
  let δ : ℝ := r₀ + min (a - r₀) ε / 2
  have hmin_pos : 0 < min (a - r₀) ε := lt_min (sub_pos.mpr hr₀_lt) hε
  have hδ_gt : r₀ < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < a := by dsimp [δ]; linarith [min_le_left (a - r₀) ε]
  have hsub : Icc r₀ δ ⊆ Icc 0 a := Icc_subset_Icc hr₀.1 hδ_lt.le
  have hu_neg : ∀ s ∈ Icc r₀ δ, u s < 0 := fun s hs ↦ hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    dsimp [δ] at hs; linarith [hs.2, min_le_right (a - r₀) ε], hsub hs⟩
  have hm_anti : StrictAntiOn m (Icc r₀ δ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc r₀ δ) (hm_cont.mono hsub) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    obtain ⟨d, hd_neg, hd⟩ := hneg s ⟨lt_of_le_of_lt hr₀.1 hs.1, lt_trans hs.2 hδ_lt⟩
      (hu_neg s (Ioo_subset_Icc_self hs))
    rwa [hd.deriv]
  have hu_anti : StrictAntiOn u (Icc r₀ δ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc r₀ δ) (hu_cont.mono hsub) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hms : s * deriv u s < 0 :=
      hm₀ ▸ hm_anti ⟨le_rfl, hδ_gt.le⟩ (Ioo_subset_Icc_self hs) hs.1
    nlinarith [lt_of_le_of_lt hr₀.1 hs.1]
  exact not_lt_of_ge (isMinOn_iff.mp hmin δ (hsub ⟨hδ_gt.le, le_rfl⟩))
    (hu_anti ⟨le_rfl, hδ_gt.le⟩ ⟨hδ_gt.le, le_rfl⟩ hδ_gt)

private lemma hasDerivAt_mul_deriv_besselRadialSol (c₀ R : ℝ) {α r : ℝ} (hα : 0 < α)
    (hr : 0 ≤ r) :
    HasDerivAt (fun s ↦ s * deriv (besselRadialSol c₀ α R) s)
      (α * r * besselRadialSol c₀ α R r) r := by
  have hc2 : ContDiff ℝ 2 (besselRadialSol c₀ α R) :=
    (contDiff_besselRadialSol c₀ α R).of_le (by norm_cast)
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hc2
  have hd1 : Differentiable ℝ (deriv (besselRadialSol c₀ α R)) := hc2.2.2.differentiable one_ne_zero
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · refine ((hasDerivAt_id' 0).mul (hd1 0).hasDerivAt).congr_deriv ?_
    simp [deriv_besselRadialSol_zero]
  · have hd : HasDerivAt (fun s ↦ s * deriv (besselRadialSol c₀ α R) s)
        (deriv (fun s ↦ s * deriv (besselRadialSol c₀ α R) s) r) r :=
      ((hasDerivAt_id' r).mul (hd1 r).hasDerivAt).differentiableAt.hasDerivAt
    rwa [deriv_mul_deriv_besselRadialSol c₀ R hα hr_pos] at hd

private lemma integral_id_eq_sub_sq_div_two (a b : ℝ) :
    (∫ s in a..b, s) = (b ^ 2 - a ^ 2) / 2 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun t ↦ t ^ 2 / 2) s s := fun s ↦
    (((hasDerivAt_id' s).pow 2).div_const 2).congr_deriv (by dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (continuous_id.intervalIntegrable a b)]; ring

/-- For `0 < c₀` and `0 < R₁ < R₂`, `radialSteadySol R₂ c₀ r < radialSteadySol R₁ c₀ r` for all
`r ∈ [0, R₁]`. -/
theorem radialSteadySol_lt_of_lt {c₀ R₁ R₂ : ℝ} (hc₀ : 0 < c₀) (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ∀ r ∈ Icc 0 R₁, radialSteadySol R₂ c₀ r < radialSteadySol R₁ c₀ r := by
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  let c₁ := radialSteadySol R₁ c₀; let c₂ := radialSteadySol R₂ c₀
  let u : ℝ → ℝ := fun r ↦ c₁ r - c₂ r
  have hdu : ∀ r, HasDerivAt u (deriv c₁ r - deriv c₂ r) r := fun r ↦
    (hasDerivAt_radialSteadySol hR₁ hc₀).sub (hasDerivAt_radialSteadySol hR₂ hc₀)
  have hdu_eq : ∀ r, deriv u r = deriv c₁ r - deriv c₂ r := fun r ↦ (hdu r).deriv
  have hm_cont : ContinuousOn (fun s ↦ s * deriv u s) (Icc 0 R₁) :=
    (continuousOn_id.mul ((continuousOn_deriv_radialSteadySol hR₁ hc₀).sub
      ((continuousOn_deriv_radialSteadySol hR₂ hc₀).mono (Icc_subset_Icc_right hR₁₂.le)))).congr
      fun s _ ↦ by dsimp [c₁, c₂]; rw [hdu_eq]
  have huR₁_pos : 0 < u R₁ := by
    dsimp [u, c₁, c₂]; rw [radialSteadySol_at_radius hR₁ hc₀]
    exact sub_pos.mpr (radialSteadySol_lt_c₀ hR₂ hc₀ ⟨hR₁.le, hR₁₂⟩)
  have hu_nn : ∀ r ∈ Icc 0 R₁, 0 ≤ u r := nonneg_of_radial_subsol hR₁
    (fun r _ ↦ (hdu r).differentiableAt) hm_cont huR₁_pos.le fun r hr hur ↦ by
      refine ⟨r * (monodRate (c₁ r) - monodRate (c₂ r)), ?_, ?_⟩
      · exact mul_neg_of_pos_of_neg hr.1 (sub_neg.mpr (strictMonoOn_monodRate
          (mem_Ioi.mpr (by linarith [radialSteadySol_pos (R := R₁) (c₀ := c₀) (r := r) hR₁ hc₀]))
          (mem_Ioi.mpr (by linarith [radialSteadySol_pos (R := R₂) (c₀ := c₀) (r := r) hR₂ hc₀]))
          (by dsimp [u] at hur; linarith)))
      · have hd1 := hasDerivAt_mul_deriv_radialSteadySol hR₁ hc₀ (Ioo_subset_Icc_self hr)
        have hd2 := hasDerivAt_mul_deriv_radialSteadySol hR₂ hc₀ ⟨hr.1.le, hr.2.le.trans hR₁₂.le⟩
        exact ((hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          dsimp [c₁, c₂] at hdu_eq ⊢; rw [hdu_eq]; ring)).congr_deriv (by dsimp [c₁, c₂]; ring)
  have hmul_int : ∀ r ∈ Icc 0 R₁,
      r * deriv u r = ∫ s in (0 : ℝ)..r, s * (monodRate (c₁ s) - monodRate (c₂ s)) := fun r hr ↦ by
    have h1 := mul_derivWithin_radialSteadySol_eq_integral hR₁ hc₀ hr
    have h2 := mul_derivWithin_radialSteadySol_eq_integral hR₂ hc₀ ⟨hr.1, hr.2.trans hR₁₂.le⟩
    rw [derivWithin_radialSteadySol_eq_deriv hR₁ hc₀ hr] at h1
    rw [derivWithin_radialSteadySol_eq_deriv hR₂ hc₀ ⟨hr.1, hr.2.trans hR₁₂.le⟩] at h2
    have hi1 := ((continuousOn_mul_monodRate_radialSteadySol hR₁ hc₀).mono
      (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc (μ := volume) hr.1
    have hi2 := ((continuousOn_mul_monodRate_radialSteadySol hR₂ hc₀).mono
      (Icc_subset_Icc_right (hr.2.trans hR₁₂.le))).intervalIntegrable_of_Icc (μ := volume) hr.1
    rw [hdu_eq, mul_sub]; dsimp [c₁, c₂]
    rw [h1, h2, ← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hu_mono : MonotoneOn u (Icc 0 R₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R₁)
      (fun r _ ↦ (hdu r).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Icc]
    · exact fun r _ ↦ (hdu r).differentiableAt.differentiableWithinAt
    · intro r hr
      have hmr : 0 ≤ r * deriv u r := by
        rw [hmul_int r (Ioo_subset_Icc_self hr)]
        refine intervalIntegral.integral_nonneg hr.1.le fun s hs ↦
          mul_nonneg hs.1 (sub_nonneg.mpr ?_)
        have hus := hu_nn s ⟨hs.1, hs.2.trans hr.2.le⟩
        exact monotoneOn_monodRate (radialSteadySol_nonneg hR₂ hc₀) (radialSteadySol_nonneg hR₁ hc₀)
          (by dsimp [u] at hus; linarith)
      nlinarith [hr.1]
  have hgron : AntitoneOn (fun r ↦ Real.exp (-(r ^ 2 / 4)) * u r) (Icc 0 R₁) := by
    have hcont : ContinuousOn (fun r ↦ Real.exp (-(r ^ 2 / 4)) * u r) (Icc 0 R₁) :=
      (Real.continuous_exp.comp ((continuous_id.pow 2).div_const 4).neg).continuousOn.mul
        (fun r _ ↦ (hdu r).continuousAt.continuousWithinAt)
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 R₁) hcont ?_ ?_ <;> rw [interior_Icc]
    · intro r _
      exact (((((hasDerivAt_id' r).pow 2).div_const 4).neg.exp).mul (hdu r)).differentiableAt
        |>.differentiableWithinAt
    · intro r hr
      have hd_g : HasDerivAt (fun s ↦ Real.exp (-(s ^ 2 / 4)) * u s)
          (Real.exp (-(r ^ 2 / 4)) * (deriv u r - (r / 2) * u r)) r :=
        (((((hasDerivAt_id' r).pow 2).div_const 4).neg.exp).mul (hdu r)).congr_deriv
          (by dsimp [u]; rw [hdu_eq]; ring)
      rw [hd_g.deriv]
      have hbound : r * deriv u r ≤ (r ^ 2 / 2) * u r := by
        rw [hmul_int r (Ioo_subset_Icc_self hr)]
        have hf_cont : ContinuousOn (fun s ↦ s * (monodRate (c₁ s) - monodRate (c₂ s))) (Icc 0 r) :=
          continuousOn_id.mul (((continuousOn_monodRate_radialSteadySol hR₁ hc₀).mono
            (Icc_subset_Icc_right hr.2.le)).sub
              ((continuousOn_monodRate_radialSteadySol hR₂ hc₀).mono
                (Icc_subset_Icc_right (hr.2.le.trans hR₁₂.le))))
        have hle := intervalIntegral.integral_mono_on (μ := volume) (g := fun s ↦ s * u r) hr.1.le
          (hf_cont.intervalIntegrable_of_Icc (μ := volume) hr.1.le)
          ((continuous_id'.mul continuous_const).intervalIntegrable (μ := volume) 0 r) fun s hs ↦ by
            have hus := hu_nn s ⟨hs.1, hs.2.trans hr.2.le⟩
            have hlip := abs_monodRate_sub_le (radialSteadySol_nonneg (r := s) hR₁ hc₀)
              (radialSteadySol_nonneg (r := s) hR₂ hc₀)
            have hdiff_le : monodRate (c₁ s) - monodRate (c₂ s) ≤ u r :=
              (le_abs_self _).trans (hlip.trans ((abs_of_nonneg hus).trans_le
                (hu_mono ⟨hs.1, hs.2.trans hr.2.le⟩ (Ioo_subset_Icc_self hr) hs.2)))
            exact mul_le_mul_of_nonneg_left hdiff_le hs.1
        rwa [intervalIntegral.integral_mul_const, integral_id_eq_sub_sq_div_two,
          zero_pow two_ne_zero, sub_zero] at hle
      have hdu_le : deriv u r ≤ (r / 2) * u r := by nlinarith [hr.1]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hu0_pos : 0 < u 0 := by
    have h0R := hgron ⟨le_rfl, hR₁.le⟩ ⟨hR₁.le, le_rfl⟩ hR₁.le; dsimp at h0R
    simp only [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, one_mul] at h0R
    exact (mul_pos (Real.exp_pos _) huR₁_pos).trans_le h0R
  intro r hr
  have hur : 0 < u r := hu0_pos.trans_le (hu_mono ⟨le_rfl, hR₁.le⟩ hr hr.1)
  dsimp [u, c₁, c₂] at hur; linarith

/-- For `0 < c₀` and `0 < R₁ < R₂`, `c_{R₂}'(r) < c_{R₁}'(r)` for all `r ∈ (0, R₁]`. -/
theorem derivWithin_radialSteadySol_lt_of_lt {c₀ R₁ R₂ : ℝ} (hc₀ : 0 < c₀) (hR₁ : 0 < R₁)
    (hR₁₂ : R₁ < R₂) :
    ∀ r ∈ Ioc 0 R₁,
      derivWithin (radialSteadySol R₂ c₀) (Icc 0 R₂) r <
        derivWithin (radialSteadySol R₁ c₀) (Icc 0 R₁) r := by
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  intro r hr
  have h1 := mul_derivWithin_radialSteadySol_eq_integral hR₁ hc₀ ⟨hr.1.le, hr.2⟩
  have h2 := mul_derivWithin_radialSteadySol_eq_integral hR₂ hc₀ ⟨hr.1.le, hr.2.trans hR₁₂.le⟩
  have hc1 := (continuousOn_mul_monodRate_radialSteadySol hR₁ hc₀).mono (Icc_subset_Icc_right hr.2)
  have hc2 := (continuousOn_mul_monodRate_radialSteadySol hR₂ hc₀).mono
    (Icc_subset_Icc_right (hr.2.trans hR₁₂.le))
  have hdiff : r * (derivWithin (radialSteadySol R₁ c₀) (Icc 0 R₁) r -
      derivWithin (radialSteadySol R₂ c₀) (Icc 0 R₂) r) =
      ∫ s in (0 : ℝ)..r, s * (monodRate (radialSteadySol R₁ c₀ s) -
        monodRate (radialSteadySol R₂ c₀ s)) := by
    rw [mul_sub, h1, h2, ← intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hr.1.le)
      (hc2.intervalIntegrable_of_Icc hr.1.le)]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hpos : 0 < ∫ s in (0 : ℝ)..r, s * (monodRate (radialSteadySol R₁ c₀ s) -
      monodRate (radialSteadySol R₂ c₀ s)) := by
    refine intervalIntegral.integral_pos hr.1
      ((hc1.sub hc2).congr fun s _ ↦ by dsimp; ring) (fun s hs ↦ ?_)
      ⟨r / 2, ⟨(half_pos hr.1).le, by linarith [hr.1]⟩, ?_⟩
    · exact mul_nonneg hs.1.le (sub_nonneg.mpr (monotoneOn_monodRate
        (radialSteadySol_nonneg hR₂ hc₀) (radialSteadySol_nonneg hR₁ hc₀)
        (radialSteadySol_lt_of_lt hc₀ hR₁ hR₁₂ s ⟨hs.1.le, hs.2.trans hr.2⟩).le))
    · exact mul_pos (half_pos hr.1) (sub_pos.mpr (strictMonoOn_monodRate
        (mem_Ioi.mpr (by linarith [radialSteadySol_pos (r := r / 2) hR₂ hc₀]))
        (mem_Ioi.mpr (by linarith [radialSteadySol_pos (r := r / 2) hR₁ hc₀]))
        (radialSteadySol_lt_of_lt hc₀ hR₁ hR₁₂ (r / 2)
          ⟨(half_pos hr.1).le, by linarith [hr.1, hr.2]⟩)))
  have hmul_pos : 0 < r * (derivWithin (radialSteadySol R₁ c₀) (Icc 0 R₁) r -
      derivWithin (radialSteadySol R₂ c₀) (Icc 0 R₂) r) := hdiff ▸ hpos
  nlinarith [hr.1]

/-- For `0 < c₀` and `0 < R₁ < R₂`, `R₁ * c_{R₁}'(R₁) < R₂ * c_{R₂}'(R₂)`. -/
theorem mul_derivWithin_radialSteadySol_lt_of_lt {c₀ R₁ R₂ : ℝ} (hc₀ : 0 < c₀) (hR₁ : 0 < R₁)
    (hR₁₂ : R₁ < R₂) :
    R₁ * derivWithin (radialSteadySol R₁ c₀) (Icc 0 R₁) R₁ <
      R₂ * derivWithin (radialSteadySol R₂ c₀) (Icc 0 R₂) R₂ := by
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  let u₁ := radialUnitSol R₁ c₀; let u₂ := radialUnitSol R₂ c₀
  let u : ℝ → ℝ := fun s ↦ u₁ s - u₂ s
  have hdu : ∀ s, HasDerivAt u (deriv u₁ s - deriv u₂ s) s := fun s ↦
    ((hasDerivAt_radialUnitSol hR₁ hc₀).differentiableAt.hasDerivAt).sub
      ((hasDerivAt_radialUnitSol hR₂ hc₀).differentiableAt.hasDerivAt)
  have hdu_eq : ∀ s, deriv u s = deriv u₁ s - deriv u₂ s := fun s ↦ (hdu s).deriv
  have hu_cont : ContinuousOn u (Icc 0 1) := fun s _ ↦ (hdu s).continuousAt.continuousWithinAt
  have hdu_cont : ContinuousOn (deriv u) (Icc 0 1) := by
    have hc (R : ℝ) (hR : 0 < R) : ContinuousOn (deriv (radialUnitSol R c₀)) (Icc 0 1) :=
      (continuousOn_const.mul ((continuousOn_deriv_radialSteadySol hR hc₀).comp
        (continuousOn_const.mul continuousOn_id) fun s (hs : s ∈ Icc 0 1) ↦
          ⟨mul_nonneg hR.le hs.1, mul_le_of_le_one_right hR.le hs.2⟩)).congr
        fun s _ ↦ by dsimp; exact deriv_radialUnitSol hR hc₀
    exact ((hc R₁ hR₁).sub (hc R₂ hR₂)).congr fun s _ ↦ hdu_eq s
  have hu1 : u 1 = 0 := by simp [u, u₁, u₂, radialUnitSol_one hR₁ hc₀, radialUnitSol_one hR₂ hc₀]
  have hd_mu : ∀ s ∈ Icc 0 1, HasDerivAt (fun τ ↦ τ * deriv u τ)
      (R₁ ^ 2 * s * monodRate (u₁ s) - R₂ ^ 2 * s * monodRate (u₂ s)) s := fun s hs ↦
    (((hasDerivAt_mul_deriv_radialUnitSol hR₁ hc₀ hs).sub
      (hasDerivAt_mul_deriv_radialUnitSol hR₂ hc₀ hs)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by dsimp [u₁, u₂] at hdu_eq ⊢; rw [hdu_eq]; ring))
  have hu_nn : ∀ s ∈ Icc 0 1, 0 ≤ u s := nonneg_of_radial_subsol zero_lt_one
    (fun s _ ↦ (hdu s).differentiableAt) (continuousOn_id.mul hdu_cont) (by simp [hu1])
    fun s hs hus ↦ by
      refine ⟨R₁ ^ 2 * s * monodRate (u₁ s) - R₂ ^ 2 * s * monodRate (u₂ s), ?_,
        hd_mu s (Ioo_subset_Icc_self hs)⟩
      have hm_lt : monodRate (u₁ s) < monodRate (u₂ s) := strictMonoOn_monodRate
        (mem_Ioi.mpr (by linarith [radialUnitSol_pos (R := R₁) (c₀ := c₀) (s := s) hR₁ hc₀]))
        (mem_Ioi.mpr (by linarith [radialUnitSol_pos (R := R₂) (c₀ := c₀) (s := s) hR₂ hc₀]))
        (by dsimp [u] at hus; linarith)
      have hsq : R₁ ^ 2 < R₂ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hR₁, abs_of_pos hR₂])
      have hprod_lt : R₁ ^ 2 * monodRate (u₁ s) < R₂ ^ 2 * monodRate (u₂ s) :=
        mul_lt_mul'' hsq hm_lt (sq_nonneg R₁)
          (monodRate_nonneg (radialUnitSol_pos (s := s) hR₁ hc₀).le)
      nlinarith [mul_lt_mul_of_pos_left hprod_lt hs.1]
  let M : ℝ := R₁ ^ 2
  have hM : 0 < M := sq_pos_of_pos hR₁
  let ψ : ℝ → ℝ := besselRadialSol 1 M 1
  let W : ℝ → ℝ := fun s ↦ (s * deriv u s) * ψ s - u s * (s * deriv ψ s)
  have hψ_diff : ∀ s, HasDerivAt ψ (deriv ψ s) s := fun s ↦
    (hasDerivAt_besselRadialSol 1 M 1 s).differentiableAt.hasDerivAt
  have hW_cont : ContinuousOn W (Icc 0 1) :=
    ((continuousOn_id.mul hdu_cont).mul
      (contDiff_besselRadialSol 1 M 1).continuous.continuousOn).sub
      (hu_cont.mul (continuousOn_id.mul (continuous_deriv_besselRadialSol 1 M 1).continuousOn))
  have hW_anti : StrictAntiOn W (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hW_cont fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hdW : HasDerivAt W
        (((R₁ ^ 2 * s * monodRate (u₁ s) - R₂ ^ 2 * s * monodRate (u₂ s)) * ψ s +
          s * deriv u s * deriv ψ s) -
          (deriv u s * (s * deriv ψ s) + u s * (M * s * ψ s))) s :=
      (((hd_mu s (Ioo_subset_Icc_self hs)).mul (hψ_diff s)).sub
        ((hdu s).mul (hasDerivAt_mul_deriv_besselRadialSol 1 1 hM hs.1.le))).congr_deriv
        (by dsimp [ψ]; rw [hdu_eq])
    rw [hdW.deriv]
    have hψ_pos : 0 < ψ s := by
      dsimp [ψ]; rw [besselRadialSol_def]
      exact div_pos (by linarith [besselI_zero_pos (Real.sqrt M * s)]) (besselI_zero_pos _)
    have hus := hu_nn s (Ioo_subset_Icc_self hs)
    have hlip : monodRate (u₁ s) - monodRate (u₂ s) ≤ u s :=
      (le_abs_self _).trans ((abs_monodRate_sub_le (radialUnitSol_pos hR₁ hc₀).le
        (radialUnitSol_pos hR₂ hc₀).le).trans_eq (abs_of_nonneg hus))
    have hsq : R₁ ^ 2 < R₂ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hR₁, abs_of_pos hR₂])
    have halg : ((R₁ ^ 2 * s * monodRate (u₁ s) - R₂ ^ 2 * s * monodRate (u₂ s)) * ψ s +
        s * deriv u s * deriv ψ s) - (deriv u s * (s * deriv ψ s) + u s * (M * s * ψ s)) =
        s * ψ s * (M * (monodRate (u₁ s) - monodRate (u₂ s) - u s) +
          (R₁ ^ 2 - R₂ ^ 2) * monodRate (u₂ s)) := by dsimp [M]; ring
    rw [halg]
    exact mul_neg_of_pos_of_neg (mul_pos hs.1 hψ_pos)
      (by nlinarith [monodRate_pos (radialUnitSol_pos (s := s) hR₂ hc₀)])
  have hW_lt : W 1 < W 0 := hW_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have hW0 : W 0 = 0 := by simp [W]
  have hW1 : W 1 = deriv u₁ 1 - deriv u₂ 1 := by
    simp [W, hu1, ψ, besselRadialSol_at_radius, hdu_eq]
  rw [hW0, hW1, ← derivWithin_radialUnitSol_eq_deriv hR₁ hc₀ ⟨zero_le_one, le_rfl⟩,
    ← derivWithin_radialUnitSol_eq_deriv hR₂ hc₀ ⟨zero_le_one, le_rfl⟩,
    derivWithin_radialUnitSol_one hR₁ hc₀, derivWithin_radialUnitSol_one hR₂ hc₀] at hW_lt
  linarith

/-- Combined domain-radius comparison for `radialSteadySol` (`0 < c₀`, `0 < R₁ < R₂`). -/
theorem radialSteadySol_comparison_of_lt {c₀ R₁ R₂ : ℝ} (hc₀ : 0 < c₀) (hR₁ : 0 < R₁)
    (hR₁₂ : R₁ < R₂) :
    (∀ r ∈ Icc 0 R₁, radialSteadySol R₂ c₀ r < radialSteadySol R₁ c₀ r) ∧
      (∀ r ∈ Ioc 0 R₁, derivWithin (radialSteadySol R₂ c₀) (Icc 0 R₂) r <
        derivWithin (radialSteadySol R₁ c₀) (Icc 0 R₁) r) ∧
      R₁ * derivWithin (radialSteadySol R₁ c₀) (Icc 0 R₁) R₁ <
        R₂ * derivWithin (radialSteadySol R₂ c₀) (Icc 0 R₂) R₂ :=
  ⟨radialSteadySol_lt_of_lt hc₀ hR₁ hR₁₂, derivWithin_radialSteadySol_lt_of_lt hc₀ hR₁ hR₁₂,
    mul_derivWithin_radialSteadySol_lt_of_lt hc₀ hR₁ hR₁₂⟩

/-- Pointwise interior nutrient depletion `lim_{R → ∞} c_R(R₀) = 0` for fixed `0 < R₀`. -/
theorem tendsto_radialSteadySol_atTop {c₀ R₀ : ℝ} (hc₀ : 0 < c₀) (hR₀ : 0 < R₀) :
    Tendsto (fun R ↦ radialSteadySol R c₀ R₀) atTop (𝓝 0) := by
  have hupper : Tendsto (fun R : ℝ ↦ 16 * c₀ * (1 + c₀) / (3 * (R ^ 2 - 4 * R₀ ^ 2)))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun R : ℝ ↦ R * R) atTop atTop := tendsto_id.atTop_mul_atTop₀ tendsto_id
    have hsub : Tendsto (fun R : ℝ ↦ R ^ 2 - 4 * R₀ ^ 2) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-(4 * R₀ ^ 2)) hsq).congr fun R ↦ by ring
    exact tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) hsub)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact radialSteadySol_nonneg hR hc₀
  · filter_upwards [eventually_gt_atTop (2 * R₀)] with R hR
    have hR_pos : 0 < R := (by positivity : 0 < 2 * R₀).trans hR
    let c := radialSteadySol R c₀; let m₀ := monodRate (c R₀)
    have hm₀_nn : 0 ≤ m₀ := monodRate_nonneg (radialSteadySol_nonneg hR_pos hc₀)
    have hg_mono : MonotoneOn (fun r ↦ c r - (3 / 16) * m₀ * r ^ 2) (Icc (2 * R₀) R) := by
      have hcont : ContinuousOn (fun r ↦ c r - (3 / 16) * m₀ * r ^ 2) (Icc (2 * R₀) R) :=
        ((continuousOn_radialSteadySol hR_pos hc₀).mono
          (Icc_subset_Icc (by positivity) le_rfl)).sub
          (continuousOn_const.mul (continuousOn_id.pow 2))
      refine monotoneOn_of_deriv_nonneg (convex_Icc (2 * R₀) R) hcont ?_ ?_ <;> rw [interior_Icc]
      · intro r _
        exact ((hasDerivAt_radialSteadySol hR_pos hc₀).sub
          (((hasDerivAt_id' r).pow 2).const_mul ((3 / 16) * m₀))).differentiableAt
          |>.differentiableWithinAt
      · intro r hr
        have hr_pos : 0 < r := (by positivity : 0 < 2 * R₀).trans hr.1
        have hR₀_lt_r : R₀ < r := by linarith [hr.1]
        have hd : HasDerivAt (fun s ↦ c s - (3 / 16) * m₀ * s ^ 2)
            (deriv c r - (3 / 8) * m₀ * r) r :=
          ((hasDerivAt_radialSteadySol hR_pos hc₀).sub
            (((hasDerivAt_id' r).pow 2).const_mul ((3 / 16) * m₀))).congr_deriv (by dsimp; ring)
        rw [hd.deriv]
        have hmul_eq : r * deriv c r = ∫ s in (0 : ℝ)..r, s * monodRate (c s) :=
          derivWithin_radialSteadySol_eq_deriv hR_pos hc₀ ⟨hr_pos.le, hr.2.le⟩ ▸
            mul_derivWithin_radialSteadySol_eq_integral hR_pos hc₀ ⟨hr_pos.le, hr.2.le⟩
        have hf_cont := (continuousOn_mul_monodRate_radialSteadySol hR_pos hc₀).mono
          (Icc_subset_Icc_right hr.2.le)
        have hi_0R0 := (hf_cont.mono (Icc_subset_Icc_right hR₀_lt_r.le)).intervalIntegrable_of_Icc
          (μ := volume) hR₀.le
        have hi_R0r := (hf_cont.mono (Icc_subset_Icc hR₀.le le_rfl)).intervalIntegrable_of_Icc
          (μ := volume) hR₀_lt_r.le
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_0R0 hi_R0r
        have h1_nn : 0 ≤ ∫ s in (0 : ℝ)..R₀, s * monodRate (c s) :=
          intervalIntegral.integral_nonneg hR₀.le fun s hs ↦
            mul_nonneg hs.1 (monodRate_nonneg (radialSteadySol_nonneg hR_pos hc₀))
        have h2_ge : ((r ^ 2 - R₀ ^ 2) / 2) * m₀ ≤ ∫ s in R₀..r, s * monodRate (c s) := by
          have hle := intervalIntegral.integral_mono_on (f := fun s ↦ s * m₀) hR₀_lt_r.le
            ((continuous_id'.mul continuous_const).intervalIntegrable R₀ r) hi_R0r fun s hs ↦
              mul_le_mul_of_nonneg_left (monotoneOn_monodRate
                (radialSteadySol_nonneg hR_pos hc₀) (radialSteadySol_nonneg hR_pos hc₀)
                ((strictMonoOn_radialSteadySol hR_pos hc₀).monotoneOn
                  ⟨hR₀.le, by linarith [hr.1, hr.2]⟩ ⟨hR₀.le.trans hs.1, hs.2.trans hr.2.le⟩ hs.1))
                (hR₀.le.trans hs.1)
          rwa [intervalIntegral.integral_mul_const, integral_id_eq_sub_sq_div_two] at hle
        have hr_dc : (3 / 8) * m₀ * r ^ 2 ≤ r * deriv c r := by
          have hsq3 : (3 / 8) * r ^ 2 ≤ (r ^ 2 - R₀ ^ 2) / 2 := by nlinarith [hr.1]
          linarith [hmul_eq, hsplit, mul_le_mul_of_nonneg_right hsq3 hm₀_nn]
        nlinarith [hr_pos]
    have hg_le := hg_mono ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR.le; dsimp at hg_le
    have hc_2R0 : 0 ≤ c (2 * R₀) := radialSteadySol_nonneg hR_pos hc₀
    have hc_R : c R = c₀ := radialSteadySol_at_radius hR_pos hc₀
    have hm_bound : 3 * (R ^ 2 - 4 * R₀ ^ 2) * m₀ ≤ 16 * c₀ := by nlinarith
    have hc_le_m : c R₀ ≤ (1 + c₀) * m₀ := by
      have hcR0_nn : 0 ≤ c R₀ := radialSteadySol_nonneg hR_pos hc₀
      have hcR0_le : c R₀ ≤ c₀ := radialSteadySol_le_c₀ hR_pos hc₀ ⟨hR₀.le, by linarith⟩
      dsimp [m₀]; rw [monodRate_def, mul_div_assoc', le_div_iff₀ (by linarith)]
      nlinarith
    have hden_pos : 0 < 3 * (R ^ 2 - 4 * R₀ ^ 2) := by nlinarith [hR₀]
    rw [le_div_iff₀ hden_pos]
    calc c R₀ * (3 * (R ^ 2 - 4 * R₀ ^ 2))
        ≤ ((1 + c₀) * m₀) * (3 * (R ^ 2 - 4 * R₀ ^ 2)) :=
          mul_le_mul_of_nonneg_right hc_le_m hden_pos.le
      _ = (1 + c₀) * (3 * (R ^ 2 - 4 * R₀ ^ 2) * m₀) := by ring
      _ ≤ (1 + c₀) * (16 * c₀) := mul_le_mul_of_nonneg_left hm_bound (by positivity)
      _ = 16 * c₀ * (1 + c₀) := by ring

/-- Uniform interior nutrient depletion `lim_{R → ∞} sup_{r ∈ [0, R₀]} c_R(r) = 0` for `0 < R₀`. -/
theorem tendsto_sSup_radialSteadySol_atTop {c₀ R₀ : ℝ} (hc₀ : 0 < c₀) (hR₀ : 0 < R₀) :
    Tendsto (fun R ↦ sSup (radialSteadySol R c₀ '' Icc 0 R₀)) atTop (𝓝 0) := by
  refine (tendsto_radialSteadySol_atTop hc₀ hR₀).congr' ?_
  filter_upwards [eventually_ge_atTop R₀] with R hR
  have hR_pos : 0 < R := hR₀.trans_le hR
  have hgr : IsGreatest (radialSteadySol R c₀ '' Icc 0 R₀) (radialSteadySol R c₀ R₀) :=
    ⟨⟨R₀, ⟨hR₀.le, le_rfl⟩, rfl⟩, fun _ ⟨r, hr, hval⟩ ↦ hval ▸
      (strictMonoOn_radialSteadySol hR_pos hc₀).monotoneOn
        ⟨hr.1, hr.2.trans hR⟩ ⟨hR₀.le, hR⟩ hr.2⟩
  exact hgr.csSup_eq.symm

/-! ### Radial energy functional and uniform outer boundary flux bounds -/

/-- Uniform positive lower flux constant
`C₁(c₀) = c₀ √(1 / (1 + c₀)) I₁(√(1 / (1 + c₀))) / (2 I₀(√(1 / (1 + c₀))))`. -/
def radialFluxLower (c₀ : ℝ) : ℝ :=
  c₀ * Real.sqrt (1 / (1 + c₀)) * besselIRatio (Real.sqrt (1 / (1 + c₀))) / 2

/-- Unfolds `radialFluxLower`. -/
theorem radialFluxLower_def (c₀ : ℝ) :
    radialFluxLower c₀ =
      c₀ * Real.sqrt (1 / (1 + c₀)) * besselIRatio (Real.sqrt (1 / (1 + c₀))) / 2 := by rfl

/-- For `0 < c₀`, `0 < radialFluxLower c₀`. -/
theorem radialFluxLower_pos {c₀ : ℝ} (hc₀ : 0 < c₀) : 0 < radialFluxLower c₀ := by
  rw [radialFluxLower_def]
  have hsqrt : 0 < Real.sqrt (1 / (1 + c₀)) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos (mul_pos (mul_pos hc₀ hsqrt) (besselIRatio_pos hsqrt)) two_pos

/-- Uniform positive upper flux constant `C₂(c₀) = c₀ + 2`. -/
def radialFluxUpper (c₀ : ℝ) : ℝ := c₀ + 2

/-- Unfolds `radialFluxUpper`. -/
theorem radialFluxUpper_def (c₀ : ℝ) : radialFluxUpper c₀ = c₀ + 2 := by rfl

/-- For `0 < c₀`, `0 < radialFluxUpper c₀`. -/
theorem radialFluxUpper_pos {c₀ : ℝ} (hc₀ : 0 < c₀) : 0 < radialFluxUpper c₀ := by
  rw [radialFluxUpper_def]; positivity

/-- Radial energy functional `2π ∫₀ᴿ ((u'(r))² / 2 + monodPotential (u r)) r dr`. -/
def radialEnergy (R : ℝ) (u : ℝ → ℝ) : ℝ :=
  2 * Real.pi * ∫ r in (0 : ℝ)..R, ((derivWithin u (Icc 0 R) r) ^ 2 / 2 + monodPotential (u r)) * r

/-- Unfolds `radialEnergy`. -/
theorem radialEnergy_def (R : ℝ) (u : ℝ → ℝ) :
    radialEnergy R u = 2 * Real.pi *
      ∫ r in (0 : ℝ)..R, ((derivWithin u (Icc 0 R) r) ^ 2 / 2 + monodPotential (u r)) * r := by rfl

/-- Quadratic comparison radial energy `2π ∫₀ᴿ ((u'(r))² / 2 + (α / 2) (u r)²) r dr`. -/
def radialQuadEnergy (α R : ℝ) (u : ℝ → ℝ) : ℝ :=
  2 * Real.pi * ∫ r in (0 : ℝ)..R, ((derivWithin u (Icc 0 R) r) ^ 2 / 2 + α / 2 * (u r) ^ 2) * r

/-- Unfolds `radialQuadEnergy`. -/
theorem radialQuadEnergy_def (α R : ℝ) (u : ℝ → ℝ) :
    radialQuadEnergy α R u = 2 * Real.pi *
      ∫ r in (0 : ℝ)..R, ((derivWithin u (Icc 0 R) r) ^ 2 / 2 + α / 2 * (u r) ^ 2) * r := by rfl

private lemma radialEnergy_eq_of_differentiable {R : ℝ} (hR : 0 < R) {u : ℝ → ℝ}
    (hu : ∀ r ∈ Icc 0 R, DifferentiableAt ℝ u r) :
    radialEnergy R u =
      2 * Real.pi * ∫ r in (0 : ℝ)..R, ((deriv u r) ^ 2 / 2 + monodPotential (u r)) * r := by
  rw [radialEnergy_def]; congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hR.le] at hr
  rw [(hu r hr).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hR r hr)]

private lemma radialQuadEnergy_eq_of_differentiable {α R : ℝ} (hR : 0 < R) {u : ℝ → ℝ}
    (hu : ∀ r ∈ Icc 0 R, DifferentiableAt ℝ u r) :
    radialQuadEnergy α R u =
      2 * Real.pi * ∫ r in (0 : ℝ)..R, ((deriv u r) ^ 2 / 2 + α / 2 * (u r) ^ 2) * r := by
  rw [radialQuadEnergy_def]; congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hR.le] at hr
  rw [(hu r hr).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hR r hr)]

private lemma continuousOn_energyIntegrand_radialSteadySol {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    ContinuousOn (fun r ↦ ((deriv (radialSteadySol R c₀) r) ^ 2 / 2 +
      monodPotential (radialSteadySol R c₀ r)) * r) (Icc 0 R) :=
  ((((continuousOn_deriv_radialSteadySol hR hc₀).pow 2).div_const 2).add
    (contDiffOn_monodPotential.continuousOn.comp (continuousOn_radialSteadySol hR hc₀)
      fun r _ ↦ mem_Ioi.mpr (by linarith [radialSteadySol_pos (r := r) hR hc₀]))).mul
    continuousOn_id

private lemma continuousOn_ibpIntegrand_radialSteadySol {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    ContinuousOn (fun r ↦ ((deriv (radialSteadySol R c₀) r) ^ 2 +
      monodRate (radialSteadySol R c₀ r) * radialSteadySol R c₀ r) * r) (Icc 0 R) :=
  (((continuousOn_deriv_radialSteadySol hR hc₀).pow 2).add
    ((continuousOn_monodRate_radialSteadySol hR hc₀).mul
      (continuousOn_radialSteadySol hR hc₀))).mul continuousOn_id

/-- Radial integration-by-parts identity
`c₀ R c_R'(R) = ∫₀ᴿ ((c_R'(r))² + monodRate (c_R(r)) c_R(r)) r dr`. -/
theorem mul_radius_mul_derivWithin_radialSteadySol_eq {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    c₀ * R * derivWithin (radialSteadySol R c₀) (Icc 0 R) R =
      ∫ r in (0 : ℝ)..R, ((derivWithin (radialSteadySol R c₀) (Icc 0 R) r) ^ 2 +
        monodRate (radialSteadySol R c₀ r) * radialSteadySol R c₀ r) * r := by
  let c := radialSteadySol R c₀
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r ↦ (r * deriv c r) * c r)
    (f' := fun r ↦ ((deriv c r) ^ 2 + monodRate (c r) * c r) * r)
    (fun r hr ↦ by
      rw [uIcc_of_le hR.le] at hr
      exact ((hasDerivAt_mul_deriv_radialSteadySol hR hc₀ hr).mul
        (hasDerivAt_radialSteadySol hR hc₀)).congr_deriv (by dsimp [c]; ring))
    ((continuousOn_ibpIntegrand_radialSteadySol hR hc₀).intervalIntegrable_of_Icc hR.le)
  have hcongr : (∫ r in (0 : ℝ)..R, ((derivWithin c (Icc 0 R) r) ^ 2 +
      monodRate (c r) * c r) * r) =
      ∫ r in (0 : ℝ)..R, ((deriv c r) ^ 2 + monodRate (c r) * c r) * r :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hR.le] at hr; rw [derivWithin_radialSteadySol_eq_deriv hR hc₀ hr]
  rw [hcongr, hftc]; dsimp [c]
  rw [zero_mul, zero_mul, sub_zero, radialSteadySol_at_radius hR hc₀,
    ← derivWithin_radialSteadySol_eq_deriv hR hc₀ ⟨hR.le, le_rfl⟩]; ring

/-- Two-sided variational bounds `Ê_R[c_R] / (2π c₀ R) ≤ c_R'(R) ≤ Ê_R[c_R] / (π c₀ R)`. -/
theorem derivWithin_radialSteadySol_bounds_of_radialEnergy {R c₀ : ℝ} (hR : 0 < R)
    (hc₀ : 0 < c₀) :
    radialEnergy R (radialSteadySol R c₀) / (2 * Real.pi * c₀ * R) ≤
        derivWithin (radialSteadySol R c₀) (Icc 0 R) R ∧
      derivWithin (radialSteadySol R c₀) (Icc 0 R) R ≤
        radialEnergy R (radialSteadySol R c₀) / (Real.pi * c₀ * R) := by
  let c := radialSteadySol R c₀
  have hE := radialEnergy_eq_of_differentiable hR fun r _ ↦
    (hasDerivAt_radialSteadySol (R := R) (c₀ := c₀) (r := r) hR hc₀).differentiableAt
  have hc0R' : c₀ * R * derivWithin c (Icc 0 R) R =
      ∫ r in (0 : ℝ)..R, ((deriv c r) ^ 2 + monodRate (c r) * c r) * r := by
    rw [mul_radius_mul_derivWithin_radialSteadySol_eq hR hc₀]
    exact intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hR.le] at hr; rw [derivWithin_radialSteadySol_eq_deriv hR hc₀ hr]
  have hfE := continuousOn_energyIntegrand_radialSteadySol hR hc₀
  have hfI := continuousOn_ibpIntegrand_radialSteadySol hR hc₀
  have hle1 : (∫ r in (0 : ℝ)..R, ((deriv c r) ^ 2 / 2 + monodPotential (c r)) * r) ≤
      c₀ * R * derivWithin c (Icc 0 R) R := by
    rw [hc0R']
    refine intervalIntegral.integral_mono_on hR.le (hfE.intervalIntegrable_of_Icc hR.le)
      (hfI.intervalIntegrable_of_Icc hR.le) fun r hr ↦ mul_le_mul_of_nonneg_right ?_ hr.1
    linarith [sq_nonneg (deriv c r),
      monodPotential_le_mul_monodRate (radialSteadySol_nonneg (r := r) hR hc₀),
      mul_comm (c r) (monodRate (c r))]
  have hle2 : c₀ * R * derivWithin c (Icc 0 R) R ≤
      2 * ∫ r in (0 : ℝ)..R, ((deriv c r) ^ 2 / 2 + monodPotential (c r)) * r := by
    rw [hc0R', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hR.le (hfI.intervalIntegrable_of_Icc hR.le)
      ((hfE.const_mul 2).intervalIntegrable_of_Icc hR.le) fun r hr ↦ ?_
    have hmr := mul_monodRate_le_two_mul_monodPotential (radialSteadySol_nonneg (r := r) hR hc₀)
    nlinarith [hr.1, mul_comm (c r) (monodRate (c r))]
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨by rw [div_le_iff₀ (by positivity), hE]; nlinarith,
    by rw [le_div_iff₀ (by positivity), hE]; nlinarith⟩

/-- Two-sided linear-in-`R` bounds on the radial energy `radialEnergy R (radialSteadySol R c₀)`
for `0 < c₀` and `1 ≤ R`. -/
theorem radialEnergy_radialSteadySol_bounds {R c₀ : ℝ} (hc₀ : 0 < c₀) (hR₁ : 1 ≤ R) :
    Real.pi * c₀ ^ 2 * Real.sqrt (1 / (1 + c₀)) *
        besselIRatio (Real.sqrt (1 / (1 + c₀))) * R ≤
      radialEnergy R (radialSteadySol R c₀) ∧
      radialEnergy R (radialSteadySol R c₀) ≤ Real.pi * c₀ * (c₀ + 2) * R := by
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  let c := radialSteadySol R c₀
  have hEc := radialEnergy_eq_of_differentiable hR fun r _ ↦
    (hasDerivAt_radialSteadySol (R := R) (c₀ := c₀) (r := r) hR hc₀).differentiableAt
  have hf_c := continuousOn_energyIntegrand_radialSteadySol hR hc₀
  constructor
  · let α : ℝ := 1 / (1 + c₀); have hα : 0 < α := by positivity
    let b := besselRadialSol c₀ α R
    have hdb : ∀ r, HasDerivAt b (deriv b r) r := fun r ↦
      (hasDerivAt_besselRadialSol c₀ α R r).differentiableAt.hasDerivAt
    have hdb_cont : Continuous (deriv b) := continuous_deriv_besselRadialSol c₀ α R
    have hb_cont : Continuous b := (contDiff_besselRadialSol c₀ α R).continuous
    have hQb := radialQuadEnergy_eq_of_differentiable (α := α) hR fun r _ ↦ (hdb r).differentiableAt
    have hQc := radialQuadEnergy_eq_of_differentiable (α := α) hR fun r _ ↦
      (hasDerivAt_radialSteadySol (R := R) (c₀ := c₀) (r := r) hR hc₀).differentiableAt
    have hf_qc : ContinuousOn (fun r ↦ ((deriv c r) ^ 2 / 2 + α / 2 * (c r) ^ 2) * r) (Icc 0 R) :=
      ((((continuousOn_deriv_radialSteadySol hR hc₀).pow 2).div_const 2).add
        (continuousOn_const.mul ((continuousOn_radialSteadySol hR hc₀).pow 2))).mul continuousOn_id
    have hf_qb : Continuous (fun r ↦ ((deriv b r) ^ 2 / 2 + α / 2 * (b r) ^ 2) * r) :=
      (((hdb_cont.pow 2).div_const 2).add (continuous_const.mul (hb_cont.pow 2))).mul continuous_id
    have hQc_le_Ec : radialQuadEnergy α R c ≤ radialEnergy R c := by
      rw [hQc, hEc]
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hR.le
        (hf_qc.intervalIntegrable_of_Icc hR.le) (hf_c.intervalIntegrable_of_Icc hR.le) fun r hr ↦
          mul_le_mul_of_nonneg_right ?_ hr.1) (by positivity)
      have hquad := sq_div_two_mul_one_add_le_monodPotential
        (radialSteadySol_nonneg (r := r) hR hc₀) (radialSteadySol_le_c₀ hR hc₀ hr)
      have heq : α / 2 * (c r) ^ 2 = (c r) ^ 2 / (2 * (1 + c₀)) := by
        dsimp [α]; field_simp [(by positivity : 1 + c₀ ≠ 0)]
      dsimp [c] at heq ⊢; linarith
    have hQb_eq : radialQuadEnergy α R b = Real.pi * c₀ * R * deriv b R := by
      have hcont_b2 : Continuous (fun r ↦ ((deriv b r) ^ 2 + α * (b r) ^ 2) * r) :=
        (((hdb_cont.pow 2).add (continuous_const.mul (hb_cont.pow 2))).mul continuous_id)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r ↦ (r * deriv b r) * b r) (f' := fun r ↦ ((deriv b r) ^ 2 + α * (b r) ^ 2) * r)
        (fun r hr ↦ by
          rw [uIcc_of_le hR.le] at hr
          exact ((hasDerivAt_mul_deriv_besselRadialSol c₀ R hα hr.1).mul (hdb r)).congr_deriv
            (by dsimp [b]; ring))
        (hcont_b2.intervalIntegrable 0 R)
      have h2 : 2 * (∫ r in (0 : ℝ)..R, ((deriv b r) ^ 2 / 2 + α / 2 * (b r) ^ 2) * r) =
          ∫ r in (0 : ℝ)..R, ((deriv b r) ^ 2 + α * (b r) ^ 2) * r := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun r _ ↦ by ring
      rw [hQb, show 2 * Real.pi * ∫ r in (0 : ℝ)..R, ((deriv b r) ^ 2 / 2 + α / 2 * (b r) ^ 2) * r =
        Real.pi * (2 * ∫ r in (0 : ℝ)..R, ((deriv b r) ^ 2 / 2 + α / 2 * (b r) ^ 2) * r) by ring,
        h2, hftc, zero_mul, zero_mul, sub_zero, show b R = c₀ from besselRadialSol_at_radius c₀ α R]
      ring
    have hQb_le_Qc : radialQuadEnergy α R b ≤ radialQuadEnergy α R c := by
      rw [hQb, hQc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcont_lin : ContinuousOn (fun r ↦
          (deriv b r * (deriv c r - deriv b r) + α * b r * (c r - b r)) * r) (Icc 0 R) :=
        ((hdb_cont.continuousOn.mul ((continuousOn_deriv_radialSteadySol hR hc₀).sub
          hdb_cont.continuousOn)).add ((continuousOn_const.mul hb_cont.continuousOn).mul
            ((continuousOn_radialSteadySol hR hc₀).sub hb_cont.continuousOn))).mul continuousOn_id
      have hlin_zero : (∫ r in (0 : ℝ)..R,
          (deriv b r * (deriv c r - deriv b r) + α * b r * (c r - b r)) * r) = 0 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun r ↦ (r * deriv b r) * (c r - b r))
          (f' := fun r ↦ (deriv b r * (deriv c r - deriv b r) + α * b r * (c r - b r)) * r)
          (fun r hr ↦ by
            rw [uIcc_of_le hR.le] at hr
            exact ((hasDerivAt_mul_deriv_besselRadialSol c₀ R hα hr.1).mul
              ((hasDerivAt_radialSteadySol hR hc₀).sub (hdb r))).congr_deriv
              (by dsimp [b, c]; ring))
          (hcont_lin.intervalIntegrable_of_Icc hR.le)
        rw [hftc]; dsimp [c, b]
        rw [radialSteadySol_at_radius hR hc₀, besselRadialSol_at_radius c₀ α R]; ring
      have hsub_ge : 0 ≤ ∫ r in (0 : ℝ)..R,
          (((deriv c r) ^ 2 / 2 + α / 2 * (c r) ^ 2) * r -
            ((deriv b r) ^ 2 / 2 + α / 2 * (b r) ^ 2) * r) := by
        refine hlin_zero.symm.trans_le
          (intervalIntegral.integral_mono_on (μ := volume) hR.le
            (hcont_lin.intervalIntegrable_of_Icc (μ := volume) hR.le)
            ((hf_qc.intervalIntegrable_of_Icc (μ := volume) hR.le).sub
              (hf_qb.intervalIntegrable 0 R)) fun r hr ↦ ?_)
        have hsq1 : 0 ≤ (deriv c r - deriv b r) ^ 2 / 2 := by positivity
        have hsq2 : 0 ≤ α / 2 * (c r - b r) ^ 2 := by positivity
        have hid : ((deriv c r) ^ 2 / 2 + α / 2 * (c r) ^ 2) * r -
            ((deriv b r) ^ 2 / 2 + α / 2 * (b r) ^ 2) * r -
            (deriv b r * (deriv c r - deriv b r) + α * b r * (c r - b r)) * r =
            ((deriv c r - deriv b r) ^ 2 / 2 + α / 2 * (c r - b r) ^ 2) * r := by ring
        nlinarith [hr.1]
      rw [intervalIntegral.integral_sub (hf_qc.intervalIntegrable_of_Icc hR.le)
        (hf_qb.intervalIntegrable 0 R)] at hsub_ge
      dsimp [c] at hsub_ge; linarith
    have hdb_ge : c₀ * Real.sqrt α * besselIRatio (Real.sqrt α) ≤ deriv b R :=
      le_deriv_besselRadialSol_at_radius hc₀.le hα hR₁
    have hlow : Real.pi * c₀ ^ 2 * Real.sqrt α * besselIRatio (Real.sqrt α) * R ≤
        Real.pi * c₀ * R * deriv b R := by
      have : Real.pi * c₀ ^ 2 * Real.sqrt α * besselIRatio (Real.sqrt α) * R =
          (Real.pi * c₀ * R) * (c₀ * Real.sqrt α * besselIRatio (Real.sqrt α)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hdb_ge (by positivity)
    exact hlow.trans ((hQb_eq ▸ hQb_le_Qc).trans hQc_le_Ec)
  · let ĉ : ℝ → ℝ := fun r ↦ c₀ * Real.exp (r - R)
    have hd_ĉ : ∀ r, HasDerivAt ĉ (ĉ r) r := fun r ↦
      ((((hasDerivAt_id' r).sub_const R).exp).const_mul c₀).congr_deriv (by dsimp [ĉ]; ring)
    have hĉ_cont : Continuous ĉ := continuous_const.mul (Real.continuous_exp.comp
      (continuous_id.sub continuous_const))
    have hĉ_pos : ∀ r, 0 < ĉ r := fun r ↦ mul_pos hc₀ (Real.exp_pos _)
    have hf_ĉ : Continuous (fun r ↦ ((ĉ r) ^ 2 / 2 + monodPotential (ĉ r)) * r) :=
      ((((hĉ_cont.pow 2).div_const 2).add (contDiffOn_monodPotential.continuousOn.comp_continuous
        hĉ_cont fun r ↦ mem_Ioi.mpr (by linarith [hĉ_pos r]))).mul continuous_id)
    have hEc_le_Eĉ :
        (∫ r in (0 : ℝ)..R, ((deriv c r) ^ 2 / 2 + monodPotential (c r)) * r) ≤
          ∫ r in (0 : ℝ)..R, ((ĉ r) ^ 2 / 2 + monodPotential (ĉ r)) * r := by
      have hcont_lin : ContinuousOn (fun r ↦
          (deriv c r * (ĉ r - deriv c r) + monodRate (c r) * (ĉ r - c r)) * r) (Icc 0 R) :=
        (((continuousOn_deriv_radialSteadySol hR hc₀).mul (hĉ_cont.continuousOn.sub
          (continuousOn_deriv_radialSteadySol hR hc₀))).add
          ((continuousOn_monodRate_radialSteadySol hR hc₀).mul
            (hĉ_cont.continuousOn.sub (continuousOn_radialSteadySol hR hc₀)))).mul continuousOn_id
      have hlin_zero : (∫ r in (0 : ℝ)..R,
          (deriv c r * (ĉ r - deriv c r) + monodRate (c r) * (ĉ r - c r)) * r) = 0 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun r ↦ (r * deriv c r) * (ĉ r - c r))
          (f' := fun r ↦ (deriv c r * (ĉ r - deriv c r) + monodRate (c r) * (ĉ r - c r)) * r)
          (fun r hr ↦ by
            rw [uIcc_of_le hR.le] at hr
            exact ((hasDerivAt_mul_deriv_radialSteadySol hR hc₀ hr).mul
              ((hd_ĉ r).sub (hasDerivAt_radialSteadySol hR hc₀))).congr_deriv
              (by dsimp [c, ĉ]; ring))
          (hcont_lin.intervalIntegrable_of_Icc hR.le)
        rw [hftc]; dsimp [c, ĉ]; rw [radialSteadySol_at_radius hR hc₀, sub_self, Real.exp_zero]
        ring
      have hsub_ge : 0 ≤ ∫ r in (0 : ℝ)..R,
          (((ĉ r) ^ 2 / 2 + monodPotential (ĉ r)) * r -
            ((deriv c r) ^ 2 / 2 + monodPotential (c r)) * r) := by
        refine hlin_zero.symm.trans_le
          (intervalIntegral.integral_mono_on (μ := volume) hR.le
            (hcont_lin.intervalIntegrable_of_Icc (μ := volume) hR.le)
            ((hf_ĉ.intervalIntegrable 0 R).sub
              (hf_c.intervalIntegrable_of_Icc (μ := volume) hR.le)) fun r hr ↦ ?_)
        have hconv := monodRate_mul_sub_le_monodPotential_sub (u := c r) (v := ĉ r)
          (by linarith [radialSteadySol_pos (r := r) hR hc₀]) (by linarith [hĉ_pos r])
        have hsq : deriv c r * (ĉ r - deriv c r) ≤ (ĉ r) ^ 2 / 2 - (deriv c r) ^ 2 / 2 := by
          nlinarith [sq_nonneg (ĉ r - deriv c r)]
        rw [← sub_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) hr.1
      rw [intervalIntegral.integral_sub (hf_ĉ.intervalIntegrable 0 R)
        (hf_c.intervalIntegrable_of_Icc hR.le)] at hsub_ge
      linarith
    have hint_exp : (∫ r in (0 : ℝ)..R, r * Real.exp (r - R)) = R + Real.exp (-R) - 1 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r ↦ (r - 1) * Real.exp (r - R)) (f' := fun r ↦ r * Real.exp (r - R))
        (fun r _ ↦ ((((hasDerivAt_id' r).sub_const 1).mul
          (((hasDerivAt_id' r).sub_const R).exp)).congr_deriv (by ring)))
        ((continuous_id.mul (Real.continuous_exp.comp
          (continuous_id.sub continuous_const))).intervalIntegrable 0 R)
      rw [hftc, sub_self, Real.exp_zero, zero_sub R]; ring
    have hEĉ_le : (∫ r in (0 : ℝ)..R, ((ĉ r) ^ 2 / 2 + monodPotential (ĉ r)) * r) ≤
        (c₀ * (c₀ + 2) / 2) * R := by
      have hle := intervalIntegral.integral_mono_on (μ := volume)
        (g := fun r ↦ (c₀ * (c₀ + 2) / 2) * (r * Real.exp (r - R))) hR.le
        (hf_ĉ.intervalIntegrable (μ := volume) 0 R)
        ((continuous_const.mul (continuous_id'.mul (Real.continuous_exp.comp
          (continuous_id'.sub continuous_const)))).intervalIntegrable (μ := volume) 0 R)
        fun r hr ↦ by
          have hexp_le : Real.exp (r - R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hr.2])
          have hexp_pos : 0 ≤ Real.exp (r - R) := (Real.exp_pos _).le
          have hsq_exp : (Real.exp (r - R)) ^ 2 ≤ Real.exp (r - R) := by
            nlinarith [mul_le_mul_of_nonneg_left hexp_le hexp_pos]
          have hpot : monodPotential (ĉ r) ≤ ĉ r := monodPotential_le_self (hĉ_pos r).le
          have h1 : (ĉ r) ^ 2 / 2 + monodPotential (ĉ r) ≤ (c₀ * (c₀ + 2) / 2) * Real.exp (r - R) :=
            by dsimp [ĉ] at hpot ⊢; nlinarith [sq_pos_of_pos hc₀]
          calc ((ĉ r) ^ 2 / 2 + monodPotential (ĉ r)) * r
              ≤ ((c₀ * (c₀ + 2) / 2) * Real.exp (r - R)) * r :=
                mul_le_mul_of_nonneg_right h1 hr.1
            _ = (c₀ * (c₀ + 2) / 2) * (r * Real.exp (r - R)) := by ring
      rw [intervalIntegral.integral_const_mul, hint_exp] at hle
      have hexp_lt : Real.exp (-R) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hc0_pos : 0 < c₀ * (c₀ + 2) / 2 := by positivity
      nlinarith
    rw [hEc]; have hcomb := hEc_le_Eĉ.trans hEĉ_le; dsimp [c] at hcomb; nlinarith [Real.pi_pos]

/-- Uniform positive outer boundary flux bounds `radialFluxLower c₀ ≤ c_R'(R) ≤ radialFluxUpper c₀`
for all `c₀ > 0` and `R > 1`. -/
theorem derivWithin_radialSteadySol_at_radius_bounds {R c₀ : ℝ} (hc₀ : 0 < c₀) (hR : 1 < R) :
    radialFluxLower c₀ ≤ derivWithin (radialSteadySol R c₀) (Icc 0 R) R ∧
      derivWithin (radialSteadySol R c₀) (Icc 0 R) R ≤ radialFluxUpper c₀ := by
  have hR₀ : 0 < R := zero_lt_one.trans hR
  obtain ⟨hI1_lo, hI1_hi⟩ := derivWithin_radialSteadySol_bounds_of_radialEnergy hR₀ hc₀
  obtain ⟨hI2_lo, hI2_hi⟩ := radialEnergy_radialSteadySol_bounds hc₀ hR.le
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨le_trans ?_ hI1_lo, hI1_hi.trans ?_⟩
  · rw [radialFluxLower_def, le_div_iff₀ (by positivity)]
    exact (by ring : c₀ * Real.sqrt (1 / (1 + c₀)) * besselIRatio (Real.sqrt (1 / (1 + c₀))) / 2 *
      (2 * Real.pi * c₀ * R) = Real.pi * c₀ ^ 2 * Real.sqrt (1 / (1 + c₀)) *
        besselIRatio (Real.sqrt (1 / (1 + c₀))) * R).trans_le hI2_lo
  · rw [radialFluxUpper_def, div_le_iff₀ (by positivity)]
    exact hI2_hi.trans_eq (by ring)

/-! ### Uniform peripheral active-growth ring width -/

/-- Uniform two-sided `O(1)` bounds on the peripheral ring width `R - R_α` where
`radialSteadySol R c₀ R_α = α * c₀` with `0 < α < 1` and `1 < R_α < R`. -/
theorem peripheral_ring_width_bounds {c₀ R α R_α : ℝ} (hc₀ : 0 < c₀) (hR : 1 < R)
    (hα : α ∈ Ioo 0 1) (hRα_mem : R_α ∈ Ioo 0 R)
    (hRα_val : radialSteadySol R c₀ R_α = α * c₀) (hRα_gt : 1 < R_α) :
    (1 - α) * c₀ / radialFluxUpper c₀ ≤ R - R_α ∧
      R - R_α ≤ (1 - α) * c₀ / (α * radialFluxLower c₀) := by
  have hR₀ : 0 < R := zero_lt_one.trans hR
  let c := radialSteadySol R c₀
  obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope c (deriv c) hRα_mem.2
    ((continuousOn_radialSteadySol hR₀ hc₀).mono (Icc_subset_Icc hRα_mem.1.le le_rfl))
    fun s _ ↦ hasDerivAt_radialSteadySol hR₀ hc₀
  have hr_pos : 0 < r := hRα_mem.1.trans hr.1
  have hcr_pos : 0 < c r := radialSteadySol_pos hR₀ hc₀
  have hd_sub : derivWithin (radialSteadySol r (c r)) (Icc 0 r) r = deriv c r := by
    have hcongr : EqOn (radialSteadySol r (c r)) c (Icc 0 r) :=
      fun s hs ↦ radialSteadySol_restrict_eq hR₀ hc₀ hr_pos hr.2.le hs
    exact (((hasDerivAt_radialSteadySol hR₀ hc₀).hasDerivWithinAt (s := Icc 0 r)).congr hcongr
      (hcongr ⟨hr_pos.le, le_rfl⟩)).derivWithin (uniqueDiffOn_Icc hr_pos r ⟨hr_pos.le, le_rfl⟩)
  obtain ⟨hlo_r, hhi_r⟩ := derivWithin_radialSteadySol_at_radius_bounds hcr_pos (hRα_gt.trans hr.1)
  rw [hd_sub] at hlo_r hhi_r
  have hcr_le : c r ≤ c₀ := radialSteadySol_le_c₀ hR₀ hc₀ ⟨hr_pos.le, hr.2.le⟩
  have hcr_ge : α * c₀ ≤ c r := hRα_val ▸ (strictMonoOn_radialSteadySol hR₀ hc₀).monotoneOn
    ⟨hRα_mem.1.le, hRα_mem.2.le⟩ ⟨hr_pos.le, hr.2.le⟩ hr.1.le
  have hC2_le : radialFluxUpper (c r) ≤ radialFluxUpper c₀ := by
    rw [radialFluxUpper_def, radialFluxUpper_def]; linarith
  have hC1_ge : α * radialFluxLower c₀ ≤ radialFluxLower (c r) := by
    rw [radialFluxLower_def, radialFluxLower_def]
    have hsq_le : Real.sqrt (1 / (1 + c₀)) ≤ Real.sqrt (1 / (1 + c r)) :=
      Real.sqrt_le_sqrt (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hsq0_pos : 0 < Real.sqrt (1 / (1 + c₀)) := Real.sqrt_pos.mpr (by positivity)
    have hsq_r_pos : 0 < Real.sqrt (1 / (1 + c r)) := Real.sqrt_pos.mpr (by positivity)
    have hbes_le := strictMonoOn_besselIRatio.monotoneOn hsq0_pos hsq_r_pos hsq_le
    have hprod_le := mul_le_mul hcr_ge
      (mul_le_mul hsq_le hbes_le (besselIRatio_pos hsq0_pos).le hsq_r_pos.le)
      (mul_nonneg hsq0_pos.le (besselIRatio_pos hsq0_pos).le) hcr_pos.le
    linarith
  have hslope_eq : deriv c r = (1 - α) * c₀ / (R - R_α) := by
    rw [hslope]; dsimp [c]; rw [radialSteadySol_at_radius hR₀ hc₀, hRα_val]; ring
  have hdR_pos : 0 < R - R_α := sub_pos.mpr hRα_mem.2
  constructor
  · rw [div_le_iff₀ (radialFluxUpper_pos hc₀)]
    linarith [(div_le_iff₀ hdR_pos).mp ((hslope_eq ▸ hhi_r).trans hC2_le)]
  · rw [le_div_iff₀ (mul_pos hα.1 (radialFluxLower_pos hc₀))]
    linarith [(le_div_iff₀ hdR_pos).mp (hC1_ge.trans (hslope_eq ▸ hlo_r))]

/-- For any `c₀ > 0` and `α ∈ (0, 1)`, every sufficiently large colony radius `R` admits a
threshold radius `R_α ∈ (0, R)` with `1 < R_α` and `radialSteadySol R c₀ R_α = α * c₀`. -/
theorem eventually_exists_peripheral_ring_radius {c₀ α : ℝ} (hc₀ : 0 < c₀) (hα : α ∈ Ioo 0 1) :
    ∀ᶠ R in atTop, 1 < R ∧ ∃ R_α ∈ Ioo 0 R, radialSteadySol R c₀ R_α = α * c₀ ∧ 1 < R_α := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_radialSteadySol_atTop hc₀
    zero_lt_one).eventually (gt_mem_nhds (mul_pos hα.1 hc₀))] with R hR hval1
  have hR₀ : 0 < R := zero_lt_one.trans hR
  obtain ⟨R_α, hRα_Ioo, hRα_eq⟩ := intermediate_value_Ioo hR.le
    ((continuousOn_radialSteadySol hR₀ hc₀).mono (Icc_subset_Icc zero_le_one le_rfl))
    ⟨hval1, (radialSteadySol_at_radius hR₀ hc₀).symm ▸ mul_lt_of_lt_one_left hc₀ hα.2⟩
  exact ⟨hR, R_α, ⟨zero_lt_one.trans hRα_Ioo.1, hRα_Ioo.2⟩, hRα_eq, hRα_Ioo.1⟩

/-! ### Radial boundary-layer problem `\eqref{bar_bar_C}` and `\eqref{exact_asymptotics}` -/

/-- Solution predicate for the dimensionless radial boundary-layer problem `\eqref{bar_bar_C}`:
`u ∈ C²([0, ∞))`, `0 ≤ u` on `[0, ∞)`, `u''(η) = monodRate (u η)` for `η > 0`, `u(0) = c₀`,
and `u(η) → 0` as `η → ∞`. -/
def IsRadialBoundaryLayerSol (c₀ : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Ici 0) ∧ (∀ η ≥ 0, 0 ≤ u η) ∧
    (∀ η > 0, deriv (deriv u) η = monodRate (u η)) ∧ u 0 = c₀ ∧ Tendsto u atTop (𝓝 0)

/-- Unfolds `IsRadialBoundaryLayerSol`. -/
theorem isRadialBoundaryLayerSol_def (c₀ : ℝ) (u : ℝ → ℝ) :
    IsRadialBoundaryLayerSol c₀ u = (ContDiffOn ℝ 2 u (Ici 0) ∧ (∀ η ≥ 0, 0 ≤ u η) ∧
      (∀ η > 0, deriv (deriv u) η = monodRate (u η)) ∧ u 0 = c₀ ∧ Tendsto u atTop (𝓝 0)) := by rfl

/-- Equivalence form of `IsRadialBoundaryLayerSol`. -/
theorem isRadialBoundaryLayerSol_iff {c₀ : ℝ} {u : ℝ → ℝ} :
    IsRadialBoundaryLayerSol c₀ u ↔ ContDiffOn ℝ 2 u (Ici 0) ∧ (∀ η ≥ 0, 0 ≤ u η) ∧
      (∀ η > 0, deriv (deriv u) η = monodRate (u η)) ∧ u 0 = c₀ ∧ Tendsto u atTop (𝓝 0) := by rfl

private lemma c2_hasDerivAt_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) {z : ℝ} (hz : 0 < z) :
    HasDerivAt f (derivWithin f (Ici 0) z) z :=
  ((((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).mp
    (show ContDiffOn ℝ (1 + 1) f (Ici 0) from hf)).1 z hz.le).hasDerivWithinAt).hasDerivAt
    (Ici_mem_nhds hz)

private lemma c2_contDiffOn_derivWithin_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) :
    ContDiffOn ℝ 1 (derivWithin f (Ici 0)) (Ici 0) :=
  hf.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)

private lemma c2_hasDerivAt_derivWithin_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0))
    {z : ℝ} (hz : 0 < z) : HasDerivAt (derivWithin f (Ici 0)) (deriv (deriv f) z) z := by
  have hg_diff := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp
    (c2_contDiffOn_derivWithin_Ici hf)).1
  have hd := ((hg_diff z hz.le).differentiableAt (Ici_mem_nhds hz)).hasDerivAt
  have hev : derivWithin f (Ici 0) =ᶠ[𝓝 z] deriv f := by
    filter_upwards [isOpen_Ioi.mem_nhds hz] with w hw; exact (c2_hasDerivAt_Ici hf hw).deriv.symm
  rwa [Filter.EventuallyEq.deriv_eq hev] at hd

private lemma c2_integral_derivWithin_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0))
    {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) :
    (∫ s in z₁..z₂, derivWithin f (Ici 0) s) = f z₂ - f z₁ :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz₁₂
    (hf.continuousOn.mono fun _ hs ↦ hz₁.trans hs.1)
    (fun _ hs ↦ c2_hasDerivAt_Ici hf (hz₁.trans_lt hs.1))
    (((c2_contDiffOn_derivWithin_Ici hf).continuousOn.mono
      (by rw [uIcc_of_le hz₁₂]; exact fun _ hs ↦ hz₁.trans hs.1)).intervalIntegrable)

private lemma boundaryLayer_derivWithin_nonpos {c₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialBoundaryLayerSol c₀ u) {η : ℝ} (hη : 0 ≤ η) : derivWithin u (Ici 0) η ≤ 0 := by
  by_contra hpos; push Not at hpos; set θ := derivWithin u (Ici 0) η
  have hψ : ContinuousOn (fun s ↦ monodRate (u s)) (Ici 0) :=
    contDiffOn_monodRate.continuousOn.comp hu.1.continuousOn fun s hs ↦
      mem_Ioi.mpr (by linarith [hu.2.1 s hs])
  have hge : ∀ s ≥ η, θ ≤ derivWithin u (Ici 0) s := fun s hs ↦ by
    have hsub : Icc η s ⊆ Ici 0 := fun _ ht ↦ hη.trans ht.1
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
      ((c2_contDiffOn_derivWithin_Ici hu.1).continuousOn.mono hsub)
      (fun t ht ↦ by
        rw [← hu.2.2.1 t (hη.trans_lt ht.1)]
        exact c2_hasDerivAt_derivWithin_Ici hu.1 (hη.trans_lt ht.1))
      ((hψ.mono (by rw [uIcc_of_le hs]; exact hsub)).intervalIntegrable)
    have hnn : 0 ≤ ∫ t in η..s, monodRate (u t) :=
      intervalIntegral.integral_nonneg hs fun t ht ↦ monodRate_nonneg (hu.2.1 t (hη.trans ht.1))
    linarith
  have hgrow : ∀ s ≥ η, u η + θ * (s - η) ≤ u s := fun s hs ↦ by
    have hint := c2_integral_derivWithin_Ici hu.1 hη hs
    have hle : (∫ _ in η..s, θ) ≤ ∫ t in η..s, derivWithin u (Ici 0) t :=
      intervalIntegral.integral_mono_on hs intervalIntegrable_const
        (((c2_contDiffOn_derivWithin_Ici hu.1).continuousOn.mono
          (by rw [uIcc_of_le hs]; exact fun _ ht ↦ hη.trans ht.1)).intervalIntegrable)
        fun t ht ↦ hge t ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  have hutop := tendsto_atTop_mono' atTop
    (by filter_upwards [eventually_ge_atTop η] with s hs; exact hgrow s hs)
    (tendsto_atTop_add_const_left atTop (u η)
      ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hpos))
  exact not_tendsto_nhds_of_tendsto_atTop hutop 0 hu.2.2.2.2

private lemma boundaryLayer_derivWithin_eq_neg_sqrt {c₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsRadialBoundaryLayerSol c₀ u) {η : ℝ} (hη : 0 ≤ η) :
    derivWithin u (Ici 0) η = -Real.sqrt (2 * monodPotential (u η)) := by
  let g := derivWithin u (Ici 0); let E : ℝ → ℝ := fun s ↦ (g s) ^ 2 - 2 * monodPotential (u s)
  have hE_const : ∀ z ≥ 0, E z = E 0 := fun z hz ↦ by
    have hE_cont : ContinuousOn E (Icc 0 z) :=
      (((c2_contDiffOn_derivWithin_Ici hu.1).continuousOn.pow 2).sub (continuousOn_const.mul
        (contDiffOn_monodPotential.continuousOn.comp hu.1.continuousOn fun s hs ↦
          mem_Ioi.mpr (by linarith [hu.2.1 s hs])))).mono fun _ hs ↦ hs.1
    have hE_deriv : ∀ s ∈ Ioo 0 z, HasDerivAt E 0 s := fun s hs ↦ by
      have hdg : HasDerivAt g (monodRate (u s)) s := by
        rw [← hu.2.2.1 s hs.1]; exact c2_hasDerivAt_derivWithin_Ici hu.1 hs.1
      have hdP := (hasDerivAt_monodPotential (by linarith [hu.2.1 s hs.1.le])).comp s
        (c2_hasDerivAt_Ici hu.1 hs.1)
      exact ((hdg.pow 2).sub (hdP.const_mul 2)).congr_deriv (by
        change (2 : ℕ) * g s ^ (2 - 1) * monodRate (u s) - 2 * (monodRate (u s) * g s) = 0
        push_cast; ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz hE_cont hE_deriv
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hint; linarith
  have hE0_zero : E 0 = 0 := by
    have hP0 : Tendsto (fun z ↦ monodPotential (u z)) atTop (𝓝 0) := by
      simpa [Function.comp_def, monodPotential_zero] using
        (contDiffOn_monodPotential.continuousOn.continuousAt
          (Ioi_mem_nhds (by norm_num))).tendsto.comp hu.2.2.2.2
    have hg_sq : Tendsto (fun z ↦ (g z) ^ 2) atTop (𝓝 (E 0)) := by
      have hlim : Tendsto (fun z ↦ E 0 + 2 * monodPotential (u z)) atTop (𝓝 (E 0)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hP0)
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
      have := hE_const z hz; dsimp [E] at this; linarith
    have hE0_nn : 0 ≤ E 0 := ge_of_tendsto hg_sq (Eventually.of_forall fun z ↦ sq_nonneg (g z))
    by_contra hne; have hE0_pos : 0 < E 0 := lt_of_le_of_ne hE0_nn (Ne.symm hne)
    have hlim_neg : Tendsto g atTop (𝓝 (-Real.sqrt (E 0))) := by
      refine (((Real.continuous_sqrt.tendsto (E 0)).comp hg_sq).neg).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
      rw [Function.comp_apply, Real.sqrt_sq_eq_abs,
        abs_of_nonpos (boundaryLayer_derivWithin_nonpos hu hz), neg_neg]
    set θ := Real.sqrt (E 0) / 2; have hθ_pos : 0 < θ := half_pos (Real.sqrt_pos.mpr hE0_pos)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim_neg.eventually (Iio_mem_nhds
      (show -Real.sqrt (E 0) < -θ by dsimp [θ]; linarith [Real.sqrt_pos.mpr hE0_pos])))
    set z₀ := max M 0; have hz₀_nn : 0 ≤ z₀ := le_max_right M 0
    set s₁ := z₀ + (u z₀ + 1) / θ
    have hs₁_ge : z₀ ≤ s₁ := by
      have := div_nonneg (show 0 ≤ u z₀ + 1 by linarith [hu.2.1 z₀ hz₀_nn]) hθ_pos.le; linarith
    have hint := c2_integral_derivWithin_Ici hu.1 hz₀_nn hs₁_ge
    have hle : (∫ t in z₀..s₁, g t) ≤ ∫ _ in z₀..s₁, (-θ) :=
      intervalIntegral.integral_mono_on hs₁_ge
        (((c2_contDiffOn_derivWithin_Ici hu.1).continuousOn.mono
          (by rw [uIcc_of_le hs₁_ge]; exact fun _ ht ↦ hz₀_nn.trans ht.1)).intervalIntegrable)
        intervalIntegrable_const fun t ht ↦ (hM t ((le_max_left M 0).trans ht.1)).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hcalc : u z₀ - θ * (s₁ - z₀) = -1 := by dsimp [s₁]; field_simp [hθ_pos.ne']; ring
    linarith [hu.2.1 s₁ (hz₀_nn.trans hs₁_ge)]
  have hsq : (g η) ^ 2 = 2 * monodPotential (u η) := by
    have := hE_const η hη; rw [hE0_zero] at this; dsimp [E] at this; linarith
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonpos (boundaryLayer_derivWithin_nonpos hu hη), neg_neg]

/-- Canonical solution `c̄(η)` to the dimensionless radial boundary-layer problem
`\eqref{bar_bar_C}` for `0 < c₀` (and `0` for `c₀ ≤ 0`). -/
def radialBoundaryLayerSol (c₀ : ℝ) : ℝ → ℝ :=
  if 0 < c₀ then verticalInfSol 1 1 (c₀ + Real.sqrt (2 * monodPotential c₀)) else fun _ ↦ 0

private lemma radialBoundaryLayerSol_aux {c₀ : ℝ} (hc₀ : 0 < c₀) :
    0 < c₀ + Real.sqrt (2 * monodPotential c₀) ∧
      verticalLimZero 1 1 (c₀ + Real.sqrt (2 * monodPotential c₀)) = c₀ ∧
      radialBoundaryLayerSol c₀ = verticalInfSol 1 1 (c₀ + Real.sqrt (2 * monodPotential c₀)) := by
  have hC : 0 < c₀ + Real.sqrt (2 * monodPotential c₀) := by positivity
  refine ⟨hC, ?_, by rw [radialBoundaryLayerSol, ite_eq_left_iff.mpr fun h ↦ absurd hc₀ h]⟩
  symm; refine verticalLimZero_eq_of_sqrt_eq zero_lt_one zero_lt_one hC hc₀.le ?_; ring

/-- `C^∞` smoothness of `radialBoundaryLayerSol c₀` on `[0, ∞)` for `0 < c₀`. -/
theorem contDiffOn_radialBoundaryLayerSol {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ContDiffOn ℝ ∞ (radialBoundaryLayerSol c₀) (Ici 0) := by
  have h := radialBoundaryLayerSol_aux hc₀; rw [h.2.2]
  exact contDiffOn_verticalInfSol_colony zero_lt_one zero_lt_one h.1

/-- Boundary value `radialBoundaryLayerSol c₀ 0 = c₀` for `0 < c₀`. -/
theorem radialBoundaryLayerSol_at_zero {c₀ : ℝ} (hc₀ : 0 < c₀) :
    radialBoundaryLayerSol c₀ 0 = c₀ := by
  have h := radialBoundaryLayerSol_aux hc₀
  rw [h.2.2, verticalInfSol_at_zero zero_lt_one zero_lt_one h.1, h.2.1]

/-- Strict positivity `0 < radialBoundaryLayerSol c₀ η` for `0 < c₀` and `0 ≤ η`. -/
theorem radialBoundaryLayerSol_pos {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη : 0 ≤ η) :
    0 < radialBoundaryLayerSol c₀ η := by
  have h := radialBoundaryLayerSol_aux hc₀; rw [h.2.2]
  exact (verticalInfSol_bounds zero_lt_one zero_lt_one h.1 (by linarith)).1

/-- Strict monotonicity `StrictAntiOn (radialBoundaryLayerSol c₀) (Ici 0)` for `0 < c₀`. -/
theorem strictAntiOn_radialBoundaryLayerSol {c₀ : ℝ} (hc₀ : 0 < c₀) :
    StrictAntiOn (radialBoundaryLayerSol c₀) (Ici 0) := by
  have h := radialBoundaryLayerSol_aux hc₀; rw [h.2.2]
  exact strictAntiOn_verticalInfSol_colony zero_lt_one zero_lt_one h.1

/-- Upper bound `radialBoundaryLayerSol c₀ η ≤ c₀` for `0 < c₀` and `0 ≤ η`. -/
theorem radialBoundaryLayerSol_le_c₀ {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη : 0 ≤ η) :
    radialBoundaryLayerSol c₀ η ≤ c₀ := by
  have hle := (strictAntiOn_radialBoundaryLayerSol hc₀).antitoneOn le_rfl hη hη
  rwa [radialBoundaryLayerSol_at_zero hc₀] at hle

/-- Boundary-layer ODE `c̄''(η) = monodRate (c̄(η))` for `0 < c₀` and `η > 0`. -/
theorem deriv2_radialBoundaryLayerSol {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η) :
    deriv (deriv (radialBoundaryLayerSol c₀)) η = monodRate (radialBoundaryLayerSol c₀ η) := by
  have h := radialBoundaryLayerSol_aux hc₀; rw [h.2.2]
  exact deriv2_verticalInfSol_colony zero_lt_one zero_lt_one h.1 hη

/-- Far-field decay `radialBoundaryLayerSol c₀ η → 0` as `η → ∞` for `0 < c₀`. -/
theorem tendsto_radialBoundaryLayerSol_atTop {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (radialBoundaryLayerSol c₀) atTop (𝓝 0) := by
  have h := radialBoundaryLayerSol_aux hc₀; rw [h.2.2]
  exact tendsto_verticalInfSol_atTop zero_lt_one zero_lt_one h.1

/-- For `0 < c₀`, `radialBoundaryLayerSol c₀` solves `IsRadialBoundaryLayerSol c₀`. -/
theorem isRadialBoundaryLayerSol_radialBoundaryLayerSol {c₀ : ℝ} (hc₀ : 0 < c₀) :
    IsRadialBoundaryLayerSol c₀ (radialBoundaryLayerSol c₀) :=
  ⟨(contDiffOn_radialBoundaryLayerSol hc₀).of_le (by simp),
    fun _ hη ↦ (radialBoundaryLayerSol_pos hc₀ hη).le,
    fun _ hη ↦ deriv2_radialBoundaryLayerSol hc₀ hη,
    radialBoundaryLayerSol_at_zero hc₀, tendsto_radialBoundaryLayerSol_atTop hc₀⟩

/-- First-order reduction `c̄'(η) = -√(2 Λ(c̄(η)))` on `[0, ∞)` for `0 < c₀`. -/
theorem derivWithin_radialBoundaryLayerSol_eq_neg_sqrt {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη : 0 ≤ η) :
    derivWithin (radialBoundaryLayerSol c₀) (Ici 0) η =
      -Real.sqrt (2 * monodPotential (radialBoundaryLayerSol c₀ η)) := by
  have h := radialBoundaryLayerSol_aux hc₀; rw [h.2.2]
  exact derivWithin_verticalInfSol_colony_eq_neg_sqrt zero_lt_one zero_lt_one h.1 hη

/-- Boundary derivative formula `c̄'(0) = -√(2 Λ(c₀))` for `0 < c₀`. -/
theorem derivWithin_radialBoundaryLayerSol_zero {c₀ : ℝ} (hc₀ : 0 < c₀) :
    derivWithin (radialBoundaryLayerSol c₀) (Ici 0) 0 = -Real.sqrt (2 * monodPotential c₀) := by
  rw [derivWithin_radialBoundaryLayerSol_eq_neg_sqrt hc₀ le_rfl, radialBoundaryLayerSol_at_zero hc₀]

/-- Positive boundary slope `-c̄'(0) = √(2 Λ(c₀))` for `0 < c₀`. -/
theorem neg_derivWithin_radialBoundaryLayerSol_zero {c₀ : ℝ} (hc₀ : 0 < c₀) :
    -derivWithin (radialBoundaryLayerSol c₀) (Ici 0) 0 = Real.sqrt (2 * monodPotential c₀) := by
  rw [derivWithin_radialBoundaryLayerSol_zero hc₀, neg_neg]

/-- Every solution of `IsRadialBoundaryLayerSol c₀` agrees with `radialBoundaryLayerSol c₀` on
`[0, ∞)`. -/
theorem radialBoundaryLayerSol_eq {c₀ : ℝ} (hc₀ : 0 < c₀) {u : ℝ → ℝ}
    (hu : IsRadialBoundaryLayerSol c₀ u) : EqOn u (radialBoundaryLayerSol c₀) (Ici 0) := by
  set C := c₀ + Real.sqrt (2 * monodPotential c₀); have hC : 0 < C := by positivity
  let v : ℝ → ℝ := fun η ↦ if η ≤ 0 then (c₀ - C) * η + c₀ else u η
  have hv_agar : ∀ η ≤ 0, v η = (c₀ - C) * η + c₀ := fun _ hη ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hη h
  have hv_col : EqOn v u (Ici 0) := fun η hη ↦ by
    rcases (mem_Ici.mp hη).eq_or_lt with rfl | hpos
    · exact (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h :
        v 0 = (c₀ - C) * 0 + c₀).trans (by rw [mul_zero, zero_add, hu.2.2.2.1])
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos)
  have hv_cont : ContinuousOn v (Ici (-1)) := by
    rw [← Icc_union_Ici_eq_Ici (by norm_num : (-1 : ℝ) ≤ 0)]
    have hv1 : ContinuousOn v (Icc (-1 : ℝ) 0) :=
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const).congr
        fun η hη ↦ hv_agar η hη.2
    exact hv1.union_of_isClosed (hu.1.continuousOn.congr hv_col) isClosed_Icc isClosed_Ici
  have hv_nn : ∀ η ≥ -1, 0 ≤ v η := fun η _ ↦ by
    rcases le_or_gt η 0 with hη0 | hη0
    · rw [hv_agar η hη0]
      have hsub : 0 ≤ C - c₀ := by dsimp [C]; linarith [Real.sqrt_nonneg (2 * monodPotential c₀)]
      have hneg : 0 ≤ -η := by linarith
      nlinarith
    · rw [hv_col hη0.le]; exact hu.2.1 η hη0.le
  have hv_ode_agar : ∀ η ∈ Ioo (-1 : ℝ) 0, deriv (deriv v) η = 0 := fun η hη ↦ by
    have hev : deriv v =ᶠ[𝓝 η] fun _ ↦ c₀ - C := by
      filter_upwards [isOpen_Ioo.mem_nhds hη] with s hs
      have hlin : HasDerivAt (fun t : ℝ ↦ (c₀ - C) * t + c₀) (c₀ - C) s := by
        simpa using ((hasDerivAt_id' s).const_mul (c₀ - C)).add_const c₀
      exact (hlin.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_Iio.mem_nhds hs.2)
        fun t ht ↦ hv_agar t ht.le)).deriv
    rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]
  have hv_ode_col : ∀ η > 0, deriv (deriv v) η = monodRate (v η) := fun η hη ↦ by
    have hev : deriv v =ᶠ[𝓝 η] deriv u := by
      filter_upwards [isOpen_Ioi.mem_nhds hη] with s hs
      exact Filter.EventuallyEq.deriv_eq (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs)
        fun t ht ↦ hv_col (mem_Ioi.mp ht).le)
    rw [Filter.EventuallyEq.deriv_eq hev, hu.2.2.1 η hη, hv_col hη.le]
  have hv_flux : derivWithin v (Ici 0) 0 = 1 * derivWithin v (Icc (-1) 0) 0 := by
    have hdv_col : derivWithin v (Ici 0) 0 = -Real.sqrt (2 * monodPotential c₀) := by
      rw [derivWithin_congr hv_col (hv_col le_rfl), boundaryLayer_derivWithin_eq_neg_sqrt hu le_rfl,
        hu.2.2.2.1]
    have hlin : HasDerivAt (fun s : ℝ ↦ (c₀ - C) * s + c₀) (c₀ - C) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (c₀ - C)).add_const c₀
    have hdv_agar : derivWithin v (Icc (-1) 0) 0 = c₀ - C :=
      (hlin.hasDerivWithinAt.congr (fun s (hs : s ∈ Icc (-1) 0) ↦ hv_agar s hs.2)
        (hv_agar 0 le_rfl)).derivWithin
        (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) 0 ⟨by norm_num, le_rfl⟩)
    rw [hdv_col, hdv_agar]; dsimp [C]; ring
  have hv : IsVerticalInfSol 1 1 C v :=
    (isVerticalInfSol_def 1 1 C v).mpr
      ⟨hv_cont, hv_nn, ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).congr
        fun η hη ↦ hv_agar η hη.2, hv_ode_agar, hu.1.congr hv_col, hv_ode_col, hv_flux,
        by rw [hv_agar (-1) (by norm_num)]; ring,
        hu.2.2.2.2.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with η hη
                              exact (hv_col hη).symm)⟩
  have heq := verticalInfSol_eq zero_lt_one zero_lt_one hC hv
  intro η hη
  have h3 : radialBoundaryLayerSol c₀ η = verticalInfSol 1 1 C η := by
    rw [radialBoundaryLayerSol, ite_eq_left_iff.mpr fun h ↦ absurd hc₀ h]
  exact (hv_col hη).symm.trans ((heq (show (-1 : ℝ) ≤ η by linarith [mem_Ici.mp hη])).trans h3.symm)

/-- Any two solutions of `IsRadialBoundaryLayerSol c₀` agree on `[0, ∞)` when `0 < c₀`. -/
theorem isRadialBoundaryLayerSol_unique {c₀ : ℝ} (hc₀ : 0 < c₀) {u₁ u₂ : ℝ → ℝ}
    (h₁ : IsRadialBoundaryLayerSol c₀ u₁) (h₂ : IsRadialBoundaryLayerSol c₀ u₂) :
    EqOn u₁ u₂ (Ici 0) :=
  (radialBoundaryLayerSol_eq hc₀ h₁).trans (radialBoundaryLayerSol_eq hc₀ h₂).symm

/-- Existence and `[0, ∞)`-uniqueness for `\eqref{bar_bar_C}` when `0 < c₀`. -/
theorem existsUnique_isRadialBoundaryLayerSol {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ u : ℝ → ℝ, IsRadialBoundaryLayerSol c₀ u ∧
      ∀ u' : ℝ → ℝ, IsRadialBoundaryLayerSol c₀ u' → EqOn u' u (Ici 0) :=
  ⟨radialBoundaryLayerSol c₀, isRadialBoundaryLayerSol_radialBoundaryLayerSol hc₀,
    fun _ hu' ↦ radialBoundaryLayerSol_eq hc₀ hu'⟩

private lemma continuousOn_radialFirstIntegral {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    ContinuousOn (fun r ↦
      (deriv (radialSteadySol R c₀) r) ^ 2 / 2 - monodPotential (radialSteadySol R c₀ r))
      (Icc 0 R) :=
  (((continuousOn_deriv_radialSteadySol hR hc₀).pow 2).div_const 2).sub
    (contDiffOn_monodPotential.continuousOn.comp (continuousOn_radialSteadySol hR hc₀)
      fun r _ ↦ mem_Ioi.mpr (by linarith [radialSteadySol_pos (r := r) hR hc₀]))

private lemma hasDerivAt_radialFirstIntegral {R c₀ r : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀)
    (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun s ↦
        (deriv (radialSteadySol R c₀) s) ^ 2 / 2 - monodPotential (radialSteadySol R c₀ s))
      (-((deriv (radialSteadySol R c₀) r) ^ 2 / r)) r := by
  let c := radialSteadySol R c₀
  have hquot := (hasDerivAt_mul_deriv_radialSteadySol hR hc₀ (Ioo_subset_Icc_self hr)).div
    (hasDerivAt_id' r) hr.1.ne'
  have hev : deriv c =ᶠ[𝓝 r] fun s ↦ (s * deriv c s) / s :=
    (eventually_ne_nhds hr.1.ne').mono fun s hs ↦ (mul_div_cancel_left₀ _ hs).symm
  have hdc' : HasDerivAt (deriv c) (monodRate (c r) - deriv c r / r) r :=
    (hquot.congr_of_eventuallyEq hev).congr_deriv (by dsimp [c]; field_simp [hr.1.ne'])
  have hdP := (hasDerivAt_monodPotential (u := c r)
    (by linarith [radialSteadySol_pos (r := r) hR hc₀])).comp r
    (hasDerivAt_radialSteadySol hR hc₀)
  refine (((hdc'.pow 2).div_const 2).sub hdP).congr_deriv ?_
  change ((2 : ℕ) * deriv c r ^ (2 - 1) * (monodRate (c r) - deriv c r / r)) / 2 -
    monodRate (c r) * deriv c r = -((deriv c r) ^ 2 / r)
  push_cast; field_simp [hr.1.ne']; ring

/-- Strict upper bound `c_R'(R) < √(2 Λ(c₀))` for all `R > 0` and `c₀ > 0`. -/
theorem derivWithin_radialSteadySol_at_radius_lt_sqrt {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    derivWithin (radialSteadySol R c₀) (Icc 0 R) R < Real.sqrt (2 * monodPotential c₀) := by
  let c := radialSteadySol R c₀
  let E : ℝ → ℝ := fun r ↦ (deriv c r) ^ 2 / 2 - monodPotential (c r)
  have hE_anti : StrictAntiOn E (Icc 0 R) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 R)
      (continuousOn_radialFirstIntegral hR hc₀) fun r hr ↦ ?_
    rw [interior_Icc] at hr; rw [(hasDerivAt_radialFirstIntegral hR hc₀ hr).deriv]
    exact neg_lt_zero.mpr (div_pos (sq_pos_of_pos (deriv_radialSteadySol_pos hR hc₀ hr)) hr.1)
  have hER_lt : E R < E 0 := hE_anti ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR
  have hc0_pos : 0 < c 0 := (radialSteadySol_zero_bounds hR hc₀).1
  have hP0_pos : 0 < monodPotential (c 0) :=
    (monodPotential_pos_iff (by linarith)).mpr hc0_pos.ne'
  have hE0_neg : E 0 < 0 := by dsimp [E, c]; rw [deriv_radialSteadySol_zero hR hc₀]; linarith
  have hER_neg : E R < 0 := hER_lt.trans hE0_neg
  have hsq_lt : (derivWithin c (Icc 0 R) R) ^ 2 < 2 * monodPotential c₀ := by
    rw [derivWithin_radialSteadySol_eq_deriv hR hc₀ ⟨hR.le, le_rfl⟩]
    dsimp [E, c] at hER_neg; rw [radialSteadySol_at_radius hR hc₀] at hER_neg; linarith
  rw [← Real.sqrt_sq (derivWithin_radialSteadySol_at_radius_pos hR hc₀).le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt

/-- Strict boundary-layer comparison `c_R'(R) < -c̄'(0)` for all `R > 0` and `c₀ > 0`. -/
theorem derivWithin_radialSteadySol_at_radius_lt_boundaryLayer {R c₀ : ℝ} (hR : 0 < R)
    (hc₀ : 0 < c₀) :
    derivWithin (radialSteadySol R c₀) (Icc 0 R) R <
      -derivWithin (radialBoundaryLayerSol c₀) (Ici 0) 0 := by
  rw [neg_derivWithin_radialBoundaryLayerSol_zero hc₀]
  exact derivWithin_radialSteadySol_at_radius_lt_sqrt hR hc₀

private lemma radialFirstIntegral_ge_of_one_le {R c₀ : ℝ} (hc₀ : 0 < c₀) (hR₁ : 1 ≤ R) :
    2 * monodPotential c₀ - (32 / 3) * c₀ * (c₀ + 2) / R ≤
      (derivWithin (radialSteadySol R c₀) (Icc 0 R) R) ^ 2 := by
  have hR : 0 < R := zero_lt_one.trans_le hR₁; have hR2_pos : 0 < R / 2 := half_pos hR
  have hR2_le : R / 2 ≤ R := by linarith
  let c := radialSteadySol R c₀; let E : ℝ → ℝ := fun r ↦ (deriv c r) ^ 2 / 2 - monodPotential (c r)
  let f : ℝ → ℝ := fun r ↦ ((deriv c r) ^ 2 / 2 + monodPotential (c r)) * r
  have hf_cont := continuousOn_energyIntegrand_radialSteadySol hR hc₀
  have hi_half : IntervalIntegrable f volume (R / 2) R :=
    (hf_cont.mono (Icc_subset_Icc_left hR2_pos.le)).intervalIntegrable_of_Icc hR2_le
  have hE_int : (∫ r in (R / 2)..R, -((deriv c r) ^ 2 / r)) = E R - E (R / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR2_le
      ((continuousOn_radialFirstIntegral hR hc₀).mono (Icc_subset_Icc_left hR2_pos.le))
      (fun r hr ↦ hasDerivAt_radialFirstIntegral hR hc₀ ⟨lt_trans hR2_pos hr.1, hr.2⟩)
      ((((((continuousOn_deriv_radialSteadySol hR hc₀).mono
        (Icc_subset_Icc_left hR2_pos.le)).pow 2).div continuousOn_id
        fun r hr ↦ (lt_of_lt_of_le hR2_pos hr.1).ne').neg).intervalIntegrable_of_Icc hR2_le)
  have hER_lower : monodPotential c₀ - monodPotential (c (R / 2)) -
      (∫ r in (R / 2)..R, (deriv c r) ^ 2 / r) ≤ (deriv c R) ^ 2 / 2 := by
    rw [intervalIntegral.integral_neg] at hE_int
    dsimp [E, c] at hE_int; rw [radialSteadySol_at_radius hR hc₀] at hE_int
    linarith [sq_nonneg (deriv c (R / 2))]
  have hEc_le : (∫ r in (0 : ℝ)..R, f r) ≤ (c₀ * (c₀ + 2) / 2) * R := by
    have hE_eq := radialEnergy_eq_of_differentiable hR fun r _ ↦
      (hasDerivAt_radialSteadySol (R := R) (c₀ := c₀) (r := r) hR hc₀).differentiableAt
    have hE_bd := (radialEnergy_radialSteadySol_bounds hc₀ hR₁).2
    rw [hE_eq] at hE_bd; have hpi : 0 < Real.pi := Real.pi_pos; nlinarith
  have h_half_le : (∫ r in (R / 2)..R, f r) ≤ (c₀ * (c₀ + 2) / 2) * R := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hf_cont.mono (Icc_subset_Icc_right hR2_le)).intervalIntegrable_of_Icc hR2_pos.le) hi_half
    have h0_nn : 0 ≤ ∫ r in (0 : ℝ)..(R / 2), f r :=
      intervalIntegral.integral_nonneg hR2_pos.le fun r hr ↦ by
        have := monodPotential_nonneg (by linarith [radialSteadySol_pos (r := r) hR hc₀] : -1 < c r)
        exact mul_nonneg (by positivity) hr.1
    linarith
  have hgrad_le : (∫ r in (R / 2)..R, (deriv c r) ^ 2 / r) ≤ 4 * c₀ * (c₀ + 2) / R := by
    have hcont_g : ContinuousOn (fun r ↦ (deriv c r) ^ 2 / r) (Icc (R / 2) R) :=
      (((continuousOn_deriv_radialSteadySol hR hc₀).mono
        (Icc_subset_Icc_left hR2_pos.le)).pow 2).div continuousOn_id
        fun r hr ↦ (lt_of_lt_of_le hR2_pos hr.1).ne'
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hR2_le
      (hcont_g.intervalIntegrable_of_Icc hR2_le) (hi_half.const_mul (8 / R ^ 2)) fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_lt_of_le hR2_pos hr.1
      have := monodPotential_nonneg (by linarith [radialSteadySol_pos (r := r) hR hc₀] : -1 < c r)
      have hsq_le : R ^ 2 ≤ 4 * r ^ 2 := by nlinarith [hr.1]
      rw [div_le_iff₀ hr_pos]
      have h1 := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg (deriv c r))
      have h2 : (8 / R ^ 2) * f r * r =
          (4 * (deriv c r) ^ 2 * r ^ 2 + 8 * monodPotential (c r) * r ^ 2) / R ^ 2 := by
        dsimp [f]; field_simp [hR.ne']; ring
      rw [h2, le_div_iff₀ (sq_pos_of_pos hR)]
      have h3 : 0 ≤ 8 * monodPotential (c r) * r ^ 2 := by positivity
      linarith
    rw [intervalIntegral.integral_const_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left h_half_le (by positivity : 0 ≤ 8 / R ^ 2)
    have halg : (8 / R ^ 2) * ((c₀ * (c₀ + 2) / 2) * R) = 4 * c₀ * (c₀ + 2) / R := by
      field_simp [hR.ne']; ring
    linarith
  have hpot_le : monodPotential (c (R / 2)) ≤ 4 * c₀ * (c₀ + 2) / (3 * R) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun r ↦ monodPotential (c (R / 2)) * r) hR2_le
      ((continuous_const.mul continuous_id).intervalIntegrable (R / 2) R) hi_half fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_lt_of_le hR2_pos hr.1
      have hP_le := strictMonoOn_monodPotential_Ici.monotoneOn
        (mem_Ici.mpr (radialSteadySol_nonneg hR hc₀)) (mem_Ici.mpr (radialSteadySol_nonneg hR hc₀))
        ((strictMonoOn_radialSteadySol hR hc₀).monotoneOn ⟨hR2_pos.le, hR2_le⟩
          ⟨hr_pos.le, hr.2⟩ hr.1)
      dsimp [f]; exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (deriv c r)]) hr_pos.le
    rw [intervalIntegral.integral_const_mul, integral_id_eq_sub_sq_div_two] at hmono
    have h38 : (R ^ 2 - (R / 2) ^ 2) / 2 = 3 / 8 * R ^ 2 := by ring
    rw [h38] at hmono; have hmul := hmono.trans h_half_le
    rw [le_div_iff₀ (by positivity : 0 < 3 * R)]
    exact le_of_mul_le_mul_right (by linarith : (monodPotential (c (R / 2)) * (3 * R)) * R ≤
      (4 * c₀ * (c₀ + 2)) * R) hR
  rw [derivWithin_radialSteadySol_eq_deriv hR hc₀ ⟨hR.le, le_rfl⟩]
  have halg : (32 / 3) * c₀ * (c₀ + 2) / R =
      2 * (4 * c₀ * (c₀ + 2) / (3 * R)) + 2 * (4 * c₀ * (c₀ + 2) / R) := by
    field_simp [hR.ne']; ring
  linarith

/-- Exact large-radius boundary-flux asymptotics `\eqref{exact_asymptotics}`:
`lim_{R → ∞} c_R'(R) = √(2 Λ(c₀))`. -/
theorem tendsto_derivWithin_radialSteadySol_at_radius_atTop {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (fun R ↦ derivWithin (radialSteadySol R c₀) (Icc 0 R) R) atTop
      (𝓝 (Real.sqrt (2 * monodPotential c₀))) := by
  have hlower : Tendsto (fun R : ℝ ↦ 2 * monodPotential c₀ - (32 / 3) * c₀ * (c₀ + 2) / R)
      atTop (𝓝 (2 * monodPotential c₀)) := by
    have hdiv : Tendsto (fun R : ℝ ↦ (32 / 3) * c₀ * (c₀ + 2) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using tendsto_const_nhds.sub hdiv
  have hsq_lim : Tendsto (fun R ↦ (derivWithin (radialSteadySol R c₀) (Icc 0 R) R) ^ 2)
      atTop (𝓝 (2 * monodPotential c₀)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact radialFirstIntegral_ge_of_one_le hc₀ hR
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hlt := derivWithin_radialSteadySol_at_radius_lt_sqrt hR hc₀
      have hpos := derivWithin_radialSteadySol_at_radius_pos hR hc₀
      have hP_nn : 0 ≤ 2 * monodPotential c₀ := by
        linarith [monodPotential_nonneg (by linarith : (-1 : ℝ) < c₀)]
      have hsq : (derivWithin (radialSteadySol R c₀) (Icc 0 R) R) ^ 2 ≤
          (Real.sqrt (2 * monodPotential c₀)) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (2 * monodPotential c₀)]
      rwa [Real.sq_sqrt hP_nn] at hsq
  refine ((Real.continuous_sqrt.tendsto _).comp hsq_lim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact Real.sqrt_sq (derivWithin_radialSteadySol_at_radius_pos hR hc₀).le

/-- Exact large-radius boundary-flux convergence `\eqref{exact_asymptotics}` in terms of the
boundary-layer solution: `lim_{R → ∞} c_R'(R) = -c̄'(0)`. -/
theorem tendsto_derivWithin_radialSteadySol_at_radius_boundaryLayer {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (fun R ↦ derivWithin (radialSteadySol R c₀) (Icc 0 R) R) atTop
      (𝓝 (-derivWithin (radialBoundaryLayerSol c₀) (Ici 0) 0)) := by
  rw [neg_derivWithin_radialBoundaryLayerSol_zero hc₀]
  exact tendsto_derivWithin_radialSteadySol_at_radius_atTop hc₀

end Papers.arxiv_2608_22640

end
