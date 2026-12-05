module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rafael López,
"Generalization of Newton's minimal resistance problem to Riemannian surfaces",
arXiv:2605.27029 (v1), https://arxiv.org/abs/2605.27029.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Order.Interval.Finite

/-!
# Geodesic-Coordinate Riemannian Surfaces and Newton's Resistance Functional

Geometric setup, elastic impact derivation, space-form models, resistance functionals, conformal
radial potential, and admissible loxodrome profiles for Newton's minimal resistance problem on
Riemannian surfaces with geodesic coordinates $ds^2 = du^2 + f(u)^2\,dv^2$.

## Main declarations

- **Piecewise-$C^1$ calculus**: `Papers.arxiv_2605_27029.IsPiecewiseC1On.integral_deriv_eq_sub`,
  `Papers.arxiv_2605_27029.IsPiecewiseC1On.eq_affine_of_ae_deriv_eq_const`,
  `Papers.arxiv_2605_27029.IsPiecewiseC1On.monotoneOn_iff_deriv_nonneg`,
  `Papers.arxiv_2605_27029.IsPiecewiseC1On.ae_deriv_nonneg_of_monotoneOn`.
- **Geodesic surfaces & elastic impact**: `Papers.arxiv_2605_27029.GeodesicSurface`,
  `Papers.arxiv_2605_27029.GeodesicSurface.metricInner`,
  `Papers.arxiv_2605_27029.GeodesicSurface.metricNorm`,
  `Papers.arxiv_2605_27029.incidentVelocity`,
  `Papers.arxiv_2605_27029.GeodesicSurface.curveUnitTangent`,
  `Papers.arxiv_2605_27029.GeodesicSurface.curveUnitNormal`,
  `Papers.arxiv_2605_27029.GeodesicSurface.reflectedVelocity`,
  `Papers.arxiv_2605_27029.GeodesicSurface.metricInner_reflectedVelocity_sub_incidentVelocity`,
  `Papers.arxiv_2605_27029.GeodesicSurface.divergence_radialFlow_eq_zero_iff`.
- **Space-form models**: `Papers.arxiv_2605_27029.sphereGeodesicSurface`,
  `Papers.arxiv_2605_27029.sphereImmersion`,
  `Papers.arxiv_2605_27029.firstFundForm_sphereImmersion`,
  `Papers.arxiv_2605_27029.euclideanGeodesicSurface`,
  `Papers.arxiv_2605_27029.euclideanPolarImmersion`,
  `Papers.arxiv_2605_27029.firstFundForm_euclideanPolarImmersion`,
  `Papers.arxiv_2605_27029.hyperbolicGeodesicSurface`,
  `Papers.arxiv_2605_27029.lorentzInner3`,
  `Papers.arxiv_2605_27029.hyperbolicImmersion`,
  `Papers.arxiv_2605_27029.lorentzInner3_deriv_hyperbolicImmersion_left`,
  `Papers.arxiv_2605_27029.lorentzInner3_deriv_hyperbolicImmersion_right`,
  `Papers.arxiv_2605_27029.lorentzInner3_deriv_hyperbolicImmersion_mixed`.
- **Resistance functionals, conformal potential & profiles**:
  `Papers.arxiv_2605_27029.GeodesicSurface.paramLagrangian`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistanceParametric`,
  `Papers.arxiv_2605_27029.GeodesicSurface.graphLagrangian`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistance`,
  `Papers.arxiv_2605_27029.GeodesicSurface.radialPotential`,
  `Papers.arxiv_2605_27029.GeodesicSurface.radialDistance`,
  `Papers.arxiv_2605_27029.GeodesicSurface.invRadialPotential`,
  `Papers.arxiv_2605_27029.GeodesicSurface.IsSingleImpactCurve`,
  `Papers.arxiv_2605_27029.GeodesicSurface.AdmissibleInitial`,
  `Papers.arxiv_2605_27029.GeodesicSurface.AdmissibleBounded`,
  `Papers.arxiv_2605_27029.GeodesicSurface.AdmissibleMonotone`,
  `Papers.arxiv_2605_27029.GeodesicSurface.loxodromeProfile`,
  `Papers.arxiv_2605_27029.GeodesicSurface.truncatedLoxodrome`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistance_eq_potential_integral`.

## Source correspondence

Corresponds to Sections 2 and 4 of Rafael López, *Generalization of Newton's minimal resistance
problem to Riemannian surfaces*, `arXiv:2605.27029v1`:
- Section 2 and Section 3: `GeodesicSurface`, space-form immersions (`sphereImmersion`,
  `euclideanPolarImmersion`, `hyperbolicImmersion`), elastic reflection (`reflectedVelocity`),
  divergence conservation (`divergence_radialFlow_eq_zero_iff`), and resistance functionals
  (`resistanceParametric`, `resistance`, `resistanceParametric_comp`).
- Section 4: conformal potential (`radialPotential`,
  `invRadialPotential`), admissible classes (`IsSingleImpactCurve`, `AdmissibleInitial`,
  `AdmissibleBounded`, `AdmissibleMonotone`), `loxodromeProfile`, `truncatedLoxodrome`, and
  `resistance_eq_potential_integral`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2605_27029

open ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Piecewise-`C¹` calculus helpers -/

section PiecewiseC1Helpers

private lemma ae_restrict_Icc_of_off_finset {a b : ℝ} (p : Finset ℝ) {P : ℝ → Prop}
    (hP : ∀ t ∈ Ioo a b \ (p : Set ℝ), P t) : ∀ᵐ t ∂volume.restrict (Icc a b), P t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hnull : volume (({a, b} ∪ (p : Set ℝ)) : Set ℝ) = 0 :=
    ((Set.Finite.insert a (Set.finite_singleton b)).union p.finite_toSet).measure_zero volume
  refine Filter.mem_of_superset (compl_mem_ae_iff.mpr hnull) fun t ht hmem ↦ hP t
    ⟨⟨lt_of_le_of_ne hmem.1 fun h ↦ ht (Or.inl (by simp [h.symm])),
      lt_of_le_of_ne hmem.2 fun h ↦ ht (Or.inl (by simp [h]))⟩, fun hp ↦ ht (Or.inr hp)⟩

private lemma ae_restrict_Ioc_of_off_finset {a b : ℝ} (p : Finset ℝ) {P : ℝ → Prop}
    (hP : ∀ t ∈ Ioo a b \ (p : Set ℝ), P t) : ∀ᵐ t ∂volume.restrict (Ioc a b), P t := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hnull : volume (({b} ∪ (p : Set ℝ)) : Set ℝ) = 0 :=
    ((Set.finite_singleton b).union p.finite_toSet).measure_zero volume
  refine Filter.mem_of_superset (compl_mem_ae_iff.mpr hnull) fun t ht hmem ↦ hP t
    ⟨⟨hmem.1, lt_of_le_of_ne hmem.2 fun h ↦ ht (Or.inl (by simp [h]))⟩, fun hp ↦ ht (Or.inr hp)⟩

/-- **Fundamental theorem of calculus for scalar piecewise-`C¹` functions.** -/
theorem IsPiecewiseC1On.integral_deriv_eq_sub {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : TauCeti.IsPiecewiseC1On g a b) : ∫ t in a..b, deriv g t = g b - g a := by
  obtain ⟨p, -, hC1⟩ := hg.exists_breakpoints
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := p) (s := uIcc a b)
    (Q := fun c d ↦ ∫ t in c..d, deriv g t = g d - g c)
    (fun c d hcd hsub hdisj ↦ ?_) (fun c m d hcm hmd hsub h1 h2 ↦ ?_) hab (by rw [uIcc_of_le hab])
  · refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd (hg.continuousOn.mono hsub)
      (fun t ht ↦ (((hC1 c d hsub hdisj).differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivAt) (hg.intervalIntegrable_deriv.mono_set ?_)
    rwa [uIcc_of_le hcd]
  · have hsub1 : uIcc c m ⊆ uIcc a b :=
      (uIcc_of_le hcm).symm ▸ (Icc_subset_Icc_right hmd).trans hsub
    have hsub2 : uIcc m d ⊆ uIcc a b :=
      (uIcc_of_le hmd).symm ▸ (Icc_subset_Icc_left hcm).trans hsub
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable_deriv.mono_set hsub1) (hg.intervalIntegrable_deriv.mono_set hsub2)]

/-- **Affine characterization from almost-everywhere constant derivative.** -/
theorem IsPiecewiseC1On.eq_affine_of_ae_deriv_eq_const {g : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hg : TauCeti.IsPiecewiseC1On g a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv g t = k) :
    ∀ t ∈ Icc a b, g t = g a + k * (t - a) := by
  intro t ht
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  have hftc := IsPiecewiseC1On.integral_deriv_eq_sub ht.1 (hg.mono hsub)
  have hae : ∀ᵐ s ∂volume.restrict (uIoc a t), deriv g s = k := by
    rw [uIoc_of_le ht.1]
    exact ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hderiv
  have hint : ∫ s in a..t, deriv g s = ∫ _s in a..t, k :=
    intervalIntegral.integral_congr_ae_restrict hae
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint; linarith

/-- **Monotonicity criterion for piecewise-`C¹` functions.** -/
theorem IsPiecewiseC1On.monotoneOn_iff_deriv_nonneg {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : TauCeti.IsPiecewiseC1On g a b) :
    MonotoneOn g (Icc a b) ↔ ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t → 0 ≤ deriv g t := by
  refine ⟨fun hmono t ht _ ↦ ?_, fun hnonneg x hx y hy hxy ↦ ?_⟩
  · rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]; exact hmono.derivWithin_nonneg
  · have hsub : uIcc x y ⊆ uIcc a b := by
      rw [uIcc_of_le hxy, uIcc_of_le hab]; exact Icc_subset_Icc hx.1 hy.2
    have hftc := IsPiecewiseC1On.integral_deriv_eq_sub hxy (hg.mono hsub)
    obtain ⟨p, hp⟩ := hg.exists_finset_differentiableAt
    rw [min_eq_left hab, max_eq_right hab] at hp
    have hae : ∀ᵐ t ∂volume.restrict (Ioc x y), 0 ≤ deriv g t :=
      ae_restrict_Ioc_of_off_finset p fun t ht ↦
        let ht_ab : t ∈ Ioo a b := ⟨hx.1.trans_lt ht.1.1, ht.1.2.trans_le hy.2⟩
        hnonneg t ht_ab (hp t ⟨ht_ab, ht.2⟩)
    have hint : 0 ≤ ∫ t in x..y, deriv g t := by
      rw [intervalIntegral.integral_of_le hxy]; exact integral_nonneg_of_ae hae
    linarith

/-- Almost-everywhere nonnegativity of `deriv g` on `[a, b]` for monotone piecewise-`C¹` `g`. -/
theorem IsPiecewiseC1On.ae_deriv_nonneg_of_monotoneOn {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : TauCeti.IsPiecewiseC1On g a b) (hmono : MonotoneOn g (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ deriv g t := by
  have hd := (IsPiecewiseC1On.monotoneOn_iff_deriv_nonneg hab hg).mp hmono
  obtain ⟨p, hp⟩ := hg.exists_finset_differentiableAt
  rw [min_eq_left hab, max_eq_right hab] at hp
  exact ae_restrict_Icc_of_off_finset p fun t ht ↦ hd t ht.1 (hp t ht)

end PiecewiseC1Helpers

/-! ### Geodesic-coordinate Riemannian surfaces and elastic impact mechanics -/

/-- A Riemannian surface coordinate patch carrying a smooth geodesic metric
$ds^2 = du^2 + f(u)^2\,dv^2$ over a nonempty open convex radial interval `radialDomain`. -/
@[ext]
structure GeodesicSurface where
  /-- Open interval of admissible radial geodesic coordinates `u`. -/
  radialDomain : Set ℝ
  /-- Smooth positive metric warping function `f(u)` in $ds^2 = du^2 + f(u)^2\,dv^2$. -/
  warping : ℝ → ℝ
  /-- Openness of `radialDomain`. -/
  isOpen_radialDomain : IsOpen radialDomain
  /-- Convexity of `radialDomain`. -/
  convex_radialDomain : Convex ℝ radialDomain
  /-- Nonemptiness of `radialDomain`. -/
  nonempty_radialDomain : radialDomain.Nonempty
  /-- Smoothness (`C^∞`) of `warping` on `radialDomain`. -/
  contDiffOn_warping : ContDiffOn ℝ ∞ warping radialDomain
  /-- Strict positivity of `warping` on `radialDomain`. -/
  warping_pos : ∀ u ∈ radialDomain, 0 < warping u

/-- Incident meridian particle velocity $\vec{v}_i = -\partial_u = (-1, 0)$. -/
def incidentVelocity : ℝ × ℝ := (-1, 0)
theorem incidentVelocity_def : incidentVelocity = (-1, 0) := rfl
@[simp, grind =] theorem incidentVelocity_fst : incidentVelocity.1 = -1 := rfl
@[simp, grind =] theorem incidentVelocity_snd : incidentVelocity.2 = 0 := rfl

namespace GeodesicSurface

section MetricAndImpact

variable (S : GeodesicSurface)

/-- `S.warping` is nonzero at every point of `S.radialDomain`. -/
theorem warping_ne_zero {u : ℝ} (hu : u ∈ S.radialDomain) : S.warping u ≠ 0 :=
  (S.warping_pos u hu).ne'
/-- `(S.warping u) ^ 2` is strictly positive on `S.radialDomain`. -/
theorem warping_sq_pos {u : ℝ} (hu : u ∈ S.radialDomain) : 0 < (S.warping u) ^ 2 :=
  sq_pos_of_pos (S.warping_pos u hu)
/-- `S.warping` is `C^∞` at every point of `S.radialDomain`. -/
theorem contDiffAt_warping {u : ℝ} (hu : u ∈ S.radialDomain) : ContDiffAt ℝ ∞ S.warping u :=
  S.contDiffOn_warping.contDiffAt (S.isOpen_radialDomain.mem_nhds hu)
/-- `S.warping` is differentiable at every point of `S.radialDomain`. -/
theorem differentiableAt_warping {u : ℝ} (hu : u ∈ S.radialDomain) :
    DifferentiableAt ℝ S.warping u := (S.contDiffAt_warping hu).differentiableAt (by simp)
/-- `S.warping` is continuous at every point of `S.radialDomain`. -/
theorem continuousAt_warping {u : ℝ} (hu : u ∈ S.radialDomain) : ContinuousAt S.warping u :=
  (S.differentiableAt_warping hu).continuousAt
/-- Closed subintervals between points of `S.radialDomain` stay inside `S.radialDomain`. -/
theorem Icc_subset_radialDomain {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hle : u₀ ≤ u₁) : Icc u₀ u₁ ⊆ S.radialDomain :=
  segment_eq_Icc hle ▸ S.convex_radialDomain.segment_subset hu₀ hu₁

private lemma uIcc_subset_radialDomain {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) : uIcc u₀ u₁ ⊆ S.radialDomain := by
  rcases le_total u₀ u₁ with hle | hle
  · exact (uIcc_of_le hle).symm ▸ S.Icc_subset_radialDomain hu₀ hu₁ hle
  · exact (uIcc_of_ge hle).symm ▸ S.Icc_subset_radialDomain hu₁ hu₀ hle

/-- First fundamental form inner product $\langle X, Y \rangle_u = X_1 Y_1 + f(u)^2 X_2 Y_2$. -/
def metricInner (u : ℝ) (X Y : ℝ × ℝ) : ℝ := X.1 * Y.1 + (S.warping u) ^ 2 * X.2 * Y.2
theorem metricInner_def : S.metricInner = fun u X Y ↦ X.1 * Y.1 + (S.warping u) ^ 2 * X.2 * Y.2 :=
  rfl
@[simp, grind =] theorem metricInner_apply (u : ℝ) (X Y : ℝ × ℝ) :
    S.metricInner u X Y = X.1 * Y.1 + (S.warping u) ^ 2 * X.2 * Y.2 := rfl

/-- Squared Riemannian norm $\|X\|_u^2 = \langle X, X \rangle_u$. -/
def metricNormSq (u : ℝ) (X : ℝ × ℝ) : ℝ := S.metricInner u X X
theorem metricNormSq_def : S.metricNormSq = fun u X ↦ S.metricInner u X X := rfl
@[simp, grind =] theorem metricNormSq_apply (u : ℝ) (X : ℝ × ℝ) :
    S.metricNormSq u X = X.1 ^ 2 + (S.warping u) ^ 2 * X.2 ^ 2 := by simp [metricNormSq_def]; ring

/-- Riemannian norm $\|X\|_u = \sqrt{\langle X, X \rangle_u}$. -/
def metricNorm (u : ℝ) (X : ℝ × ℝ) : ℝ := √(S.metricNormSq u X)
theorem metricNorm_def : S.metricNorm = fun u X ↦ √(S.metricNormSq u X) := rfl
@[simp, grind =] theorem metricNorm_apply (u : ℝ) (X : ℝ × ℝ) :
    S.metricNorm u X = √(X.1 ^ 2 + (S.warping u) ^ 2 * X.2 ^ 2) := by simp [metricNorm_def]

/-- Symmetry of `GeodesicSurface.metricInner`. -/
theorem metricInner_comm (u : ℝ) (X Y : ℝ × ℝ) : S.metricInner u X Y = S.metricInner u Y X := by
  simp only [metricInner_apply]; ring
/-- Left additivity of `GeodesicSurface.metricInner`. -/
theorem metricInner_add_left (u : ℝ) (X Y Z : ℝ × ℝ) :
    S.metricInner u (X + Y) Z = S.metricInner u X Z + S.metricInner u Y Z := by
  simp only [metricInner_apply, Prod.fst_add, Prod.snd_add]; ring
/-- Right additivity of `GeodesicSurface.metricInner`. -/
theorem metricInner_add_right (u : ℝ) (X Y Z : ℝ × ℝ) :
    S.metricInner u X (Y + Z) = S.metricInner u X Y + S.metricInner u X Z := by
  simp only [metricInner_apply, Prod.fst_add, Prod.snd_add]; ring
/-- Left scalar linearity of `GeodesicSurface.metricInner`. -/
theorem metricInner_smul_left (u c : ℝ) (X Y : ℝ × ℝ) :
    S.metricInner u (c • X) Y = c * S.metricInner u X Y := by
  simp only [metricInner_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
/-- Right scalar linearity of `GeodesicSurface.metricInner`. -/
theorem metricInner_smul_right (u c : ℝ) (X Y : ℝ × ℝ) :
    S.metricInner u X (c • Y) = c * S.metricInner u X Y := by
  simp only [metricInner_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Nonnegativity of `GeodesicSurface.metricNormSq`. -/
theorem metricNormSq_nonneg (u : ℝ) (X : ℝ × ℝ) : 0 ≤ S.metricNormSq u X := by
  rw [metricNormSq_apply]; positivity
/-- Positive definiteness of `GeodesicSurface.metricNormSq` on `S.radialDomain`. -/
theorem metricNormSq_eq_zero_iff {u : ℝ} (hu : u ∈ S.radialDomain) (X : ℝ × ℝ) :
    S.metricNormSq u X = 0 ↔ X = 0 := by
  rw [metricNormSq_apply]; have hf2 := S.warping_sq_pos hu
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 : X.1 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg X.2]) (sq_nonneg X.1)
  have h2 : X.2 ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : (S.warping u) ^ 2 * X.2 ^ 2 = 0)).resolve_left hf2.ne'
  exact Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2)
/-- Strict positivity of `GeodesicSurface.metricNormSq` for nonzero vectors on `S.radialDomain`. -/
theorem metricNormSq_pos_iff {u : ℝ} (hu : u ∈ S.radialDomain) (X : ℝ × ℝ) :
    0 < S.metricNormSq u X ↔ X ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, S.metricNormSq_eq_zero_iff hu]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨S.metricNormSq_nonneg u X, h⟩⟩

/-- First fundamental form basis identity $\langle \Psi_u, \Psi_u \rangle = 1$. -/
theorem metricInner_e1_self (u : ℝ) : S.metricInner u (1, 0) (1, 0) = 1 := by simp
/-- First fundamental form basis identity $\langle \Psi_v, \Psi_v \rangle = f(u)^2$. -/
theorem metricInner_e2_self (u : ℝ) : S.metricInner u (0, 1) (0, 1) = (S.warping u) ^ 2 := by simp
/-- Orthogonality of coordinate basis vectors $\langle \Psi_u, \Psi_v \rangle = 0$. -/
theorem metricInner_e1_e2 (u : ℝ) : S.metricInner u (1, 0) (0, 1) = 0 := by simp
/-- Unit Riemannian speed $\|\vec{v}_i\|_u = 1$ of the incident meridian flow. -/
theorem metricNorm_incidentVelocity (u : ℝ) : S.metricNorm u incidentVelocity = 1 := by simp

/-- Unit tangent vector $T = (u'^2 + v'^2 f(u)^2)^{-1/2}(u', v')$ in `(u, v)` coordinates. -/
def curveUnitTangent (u u' v' : ℝ) : ℝ × ℝ :=
  (u' / √(u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2), v' / √(u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2))
theorem curveUnitTangent_def : S.curveUnitTangent = fun u u' v' ↦
    (u' / √(u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2),
      v' / √(u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2)) := rfl
@[simp, grind =] theorem curveUnitTangent_apply (u u' v' : ℝ) :
    S.curveUnitTangent u u' v' = (u' / √(u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2),
      v' / √(u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2)) := rfl

/-- Unit outward normal vector $N = (u'^2 + v'^2 f(u)^2)^{-1/2}(v' f(u), -u' / f(u))$. -/
def curveUnitNormal (u u' v' : ℝ) : ℝ × ℝ :=
  (v' * S.warping u / √(u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2),
    -(u' / S.warping u) / √(u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2))
theorem curveUnitNormal_def : S.curveUnitNormal = fun u u' v' ↦
    (v' * S.warping u / √(u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2),
      -(u' / S.warping u) / √(u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2)) := rfl
@[simp, grind =] theorem curveUnitNormal_apply (u u' v' : ℝ) :
    S.curveUnitNormal u u' v' =
      (v' * S.warping u / √(u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2),
        -(u' / S.warping u) / √(u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2)) := rfl

/-- Unit metric norm of `GeodesicSurface.curveUnitTangent` at regular velocities. -/
theorem metricNorm_curveUnitTangent {u u' v' : ℝ}
    (hreg : 0 < u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2) :
    S.metricNorm u (S.curveUnitTangent u u' v') = 1 := by
  rw [metricNorm_apply, curveUnitTangent_apply, div_pow, div_pow, Real.sq_sqrt hreg.le]
  have h1 : u' ^ 2 / (u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2) +
      (S.warping u) ^ 2 * (v' ^ 2 / (u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2)) = 1 := by
    field_simp [hreg.ne']
  rw [h1, Real.sqrt_one]

/-- Unit metric norm of `GeodesicSurface.curveUnitNormal` at regular velocities on
`S.radialDomain`. -/
theorem metricNorm_curveUnitNormal {u u' v' : ℝ} (hu : u ∈ S.radialDomain)
    (hreg : 0 < u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2) :
    S.metricNorm u (S.curveUnitNormal u u' v') = 1 := by
  have hf := S.warping_ne_zero hu
  rw [metricNorm_apply, curveUnitNormal_apply, div_pow, div_pow, Real.sq_sqrt hreg.le]
  have h1 : (v' * S.warping u) ^ 2 / (u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2) +
      (S.warping u) ^ 2 * ((-(u' / S.warping u)) ^ 2 /
        (u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2)) = 1 := by field_simp [hreg.ne', hf]; ring
  rw [h1, Real.sqrt_one]

/-- Orthogonality $\langle T, N \rangle_u = 0$ between `curveUnitTangent` and `curveUnitNormal`. -/
theorem metricInner_curveUnitTangent_curveUnitNormal {u : ℝ} (hu : u ∈ S.radialDomain)
    (u' v' : ℝ) : S.metricInner u (S.curveUnitTangent u u' v') (S.curveUnitNormal u u' v') = 0 := by
  have hf := S.warping_ne_zero hu
  rw [metricInner_apply, curveUnitTangent_apply, curveUnitNormal_apply]; field_simp [hf]; norm_num

/-- Elastic reflection velocity $\vec{v}_f = \vec{v}_i - 2\langle \vec{v}_i, N \rangle_u N$. -/
def reflectedVelocity (u u' v' : ℝ) : ℝ × ℝ :=
  incidentVelocity -
    (2 * S.metricInner u incidentVelocity (S.curveUnitNormal u u' v')) • S.curveUnitNormal u u' v'
theorem reflectedVelocity_def : S.reflectedVelocity = fun u u' v' ↦
    incidentVelocity - (2 * S.metricInner u incidentVelocity (S.curveUnitNormal u u' v')) •
      S.curveUnitNormal u u' v' := rfl

/-- Momentum transfer identity
$\langle \vec{v}_f - \vec{v}_i, -\vec{v}_i \rangle_u = 2\langle \vec{v}_i, N \rangle_u^2$. -/
theorem metricInner_reflectedVelocity_sub_incidentVelocity_eq_two_sq (u u' v' : ℝ) :
    S.metricInner u (S.reflectedVelocity u u' v' - incidentVelocity) (-incidentVelocity) =
      2 * (S.metricInner u incidentVelocity (S.curveUnitNormal u u' v')) ^ 2 := by
  rw [reflectedVelocity_def, sub_sub_cancel_left]
  simp only [metricInner_apply, curveUnitNormal_apply, incidentVelocity_fst, incidentVelocity_snd,
    Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Explicit coordinate formula for the elastic impact resistance density:
$\langle \vec{v}_f - \vec{v}_i, -\vec{v}_i \rangle_u = \frac{2 v'^2 f(u)^2}{u'^2 + v'^2 f(u)^2}$. -/
theorem metricInner_reflectedVelocity_sub_incidentVelocity (u u' v' : ℝ) :
    S.metricInner u (S.reflectedVelocity u u' v' - incidentVelocity) (-incidentVelocity) =
      2 * v' ^ 2 * (S.warping u) ^ 2 / (u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2) := by
  rw [S.metricInner_reflectedVelocity_sub_incidentVelocity_eq_two_sq]
  have hnonneg : 0 ≤ u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2 := by positivity
  simp only [metricInner_apply, curveUnitNormal_apply, incidentVelocity_fst, incidentVelocity_snd]
  have hsq : (-1 * (v' * S.warping u / √(u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2)) +
      (S.warping u) ^ 2 * 0 *
        (-(u' / S.warping u) / √(u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2))) ^ 2 =
      (v' * S.warping u) ^ 2 / (√(u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2)) ^ 2 := by ring
  rw [hsq, Real.sq_sqrt hnonneg]; ring

/-- **Steady-flow mass conservation (`div (ρ v_i) = 0`).** On `S.radialDomain`,
`(1 / f(u)) (ρ f)'(u) = 0` holds everywhere iff `ρ(u) = c / f(u)` for a constant `c : ℝ`. -/
theorem divergence_radialFlow_eq_zero_iff {ρ : ℝ → ℝ}
    (hρ : DifferentiableOn ℝ ρ S.radialDomain) :
    (∀ u ∈ S.radialDomain, (1 / S.warping u) * deriv (fun s ↦ ρ s * S.warping s) u = 0) ↔
      ∃ c : ℝ, ∀ u ∈ S.radialDomain, ρ u = c / S.warping u := by
  refine ⟨fun hdiv ↦ ?_, ?_⟩
  · let g : ℝ → ℝ := fun s ↦ ρ s * S.warping s
    have hg_at : ∀ u ∈ S.radialDomain, DifferentiableAt ℝ g u := fun u hu ↦
      (hρ.differentiableAt (S.isOpen_radialDomain.mem_nhds hu)).mul (S.differentiableAt_warping hu)
    have hg_fderiv : ∀ u ∈ S.radialDomain, fderivWithin ℝ g S.radialDomain u = 0 := fun u hu ↦ by
      have hd0 := (mul_eq_zero.mp (hdiv u hu)).resolve_left (one_div_ne_zero (S.warping_ne_zero hu))
      have h0 : HasDerivAt g 0 u := hd0 ▸ (hg_at u hu).hasDerivAt
      rw [fderivWithin_of_isOpen S.isOpen_radialDomain hu, h0.hasFDerivAt.fderiv]; ext; simp
    obtain ⟨u₀, hu₀⟩ := S.nonempty_radialDomain
    exact ⟨g u₀, fun u hu ↦ (eq_div_iff (S.warping_ne_zero hu)).mpr
      (S.convex_radialDomain.is_const_of_fderivWithin_eq_zero
        (fun x hx ↦ (hg_at x hx).differentiableWithinAt) hg_fderiv hu hu₀)⟩
  · rintro ⟨c, hc⟩ u hu
    have hev : (fun s ↦ ρ s * S.warping s) =ᶠ[𝓝 u] fun _ ↦ c := by
      filter_upwards [S.isOpen_radialDomain.mem_nhds hu] with s hs
      rw [hc s hs, div_mul_cancel₀ _ (S.warping_ne_zero hs)]
    rw [hev.deriv_eq, deriv_const, mul_zero]

end MetricAndImpact

end GeodesicSurface

/-! ### Canonical two-dimensional space-form models -/

section SpaceForms

/-- Unit sphere $\mathbb{S}^2$ ($c = 1$) on $(-\pi/2, \pi/2)$ with warping $f(u) = \cos u$. -/
def sphereGeodesicSurface : GeodesicSurface where
  radialDomain := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  warping := Real.cos
  isOpen_radialDomain := isOpen_Ioo
  convex_radialDomain := convex_Ioo _ _
  nonempty_radialDomain := ⟨0, by constructor <;> linarith [Real.pi_pos]⟩
  contDiffOn_warping := Real.contDiff_cos.contDiffOn
  warping_pos := fun _ hu ↦ Real.cos_pos_of_mem_Ioo hu
@[simp, grind =] theorem sphereGeodesicSurface_radialDomain :
    sphereGeodesicSurface.radialDomain = Ioo (-(Real.pi / 2)) (Real.pi / 2) := rfl
@[simp, grind =] theorem sphereGeodesicSurface_warping :
    sphereGeodesicSurface.warping = Real.cos := rfl

/-- Geographical parametrization $\Psi(u, v) = (\cos u \cos v, \cos u \sin v, \sin u)$ of
$\mathbb{S}^2$. -/
def sphereImmersion (p : ℝ²) : ℝ³ :=
  toLp 2 ![Real.cos (p 0) * Real.cos (p 1), Real.cos (p 0) * Real.sin (p 1), Real.sin (p 0)]
theorem sphereImmersion_def (p : ℝ²) : sphereImmersion p =
    toLp 2 ![Real.cos (p 0) * Real.cos (p 1), Real.cos (p 0) * Real.sin (p 1),
      Real.sin (p 0)] := rfl

/-- Every point of `sphereImmersion` lies on `Metric.sphere 0 1` in `ℝ³`. -/
theorem sphereImmersion_mem_sphere (p : ℝ²) : sphereImmersion p ∈ Metric.sphere (0 : ℝ³) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖sphereImmersion p i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_three]
    simp only [sphereImmersion_def, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    linear_combination Real.cos (p 0) ^ 2 * Real.cos_sq_add_sin_sq (p 1) +
      Real.cos_sq_add_sin_sq (p 0)
  rw [hsum, Real.sqrt_one]

private lemma paramTangent_sphereImmersion (p : ℝ²) :
    paramTangent sphereImmersion p 0 =
        toLp 2 ![-Real.sin (p 0) * Real.cos (p 1), -Real.sin (p 0) * Real.sin (p 1),
          Real.cos (p 0)] ∧
      paramTangent sphereImmersion p 1 =
        toLp 2 ![-Real.cos (p 0) * Real.sin (p 1), Real.cos (p 0) * Real.cos (p 1), 0] := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hc0 := (Real.hasDerivAt_cos (p 0)).comp_hasFDerivAt p P0.hasFDerivAt
  have hs0 := (Real.hasDerivAt_sin (p 0)).comp_hasFDerivAt p P0.hasFDerivAt
  have hc1 := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p P1.hasFDerivAt
  have hs1 := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p P1.hasFDerivAt
  have hfderiv : HasFDerivAt sphereImmersion _ p :=
    ((((hc0.mul hc1).smul_const e0).add ((hc0.mul hs1).smul_const e1)).add
      (hs0.smul_const e2)).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
        ext k; fin_cases k <;> simp [sphereImmersion_def, P0, P1, e0, e1, e2])
  constructor <;>
    · rw [paramTangent_def, hfderiv.fderiv]
      ext k; fin_cases k <;> simp [P0, P1, e0, e1, e2] <;> ring

/-- First fundamental form of `sphereImmersion`: $\mathrm{diag}(1, \cos^2 u)$. -/
theorem firstFundForm_sphereImmersion (p : ℝ²) :
    firstFundForm sphereImmersion p = Matrix.of ![![1, 0], ![0, Real.cos (p 0) ^ 2]] := by
  obtain ⟨ht0, ht1⟩ := paramTangent_sphereImmersion p
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, firstFundForm_apply, ht0, ht1, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
  · linear_combination Real.sin (p 0) ^ 2 * Real.cos_sq_add_sin_sq (p 1) +
      Real.sin_sq_add_cos_sq (p 0)
  · ring
  · ring
  · linear_combination Real.cos (p 0) ^ 2 * Real.sin_sq_add_cos_sq (p 1)

/-- Euclidean plane $\mathbb{R}^2$ ($c = 0$) in polar coordinates $(0, \infty)$ with $f(u) = u$. -/
def euclideanGeodesicSurface : GeodesicSurface where
  radialDomain := Ioi 0
  warping := fun u ↦ u
  isOpen_radialDomain := isOpen_Ioi
  convex_radialDomain := convex_Ioi 0
  nonempty_radialDomain := ⟨1, mem_Ioi.mpr zero_lt_one⟩
  contDiffOn_warping := contDiff_id.contDiffOn
  warping_pos := fun _ hu ↦ hu
@[simp, grind =] theorem euclideanGeodesicSurface_radialDomain :
    euclideanGeodesicSurface.radialDomain = Ioi 0 := rfl
@[simp, grind =] theorem euclideanGeodesicSurface_warping :
    euclideanGeodesicSurface.warping = fun u ↦ u := rfl

/-- Polar immersion $\Psi(u, v) = (u \cos v, u \sin v, 0)$ of $\mathbb{R}^2$ into `ℝ³`. -/
def euclideanPolarImmersion (p : ℝ²) : ℝ³ := toLp 2 ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1), 0]
theorem euclideanPolarImmersion_def (p : ℝ²) :
    euclideanPolarImmersion p = toLp 2 ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1), 0] := rfl

private lemma paramTangent_euclideanPolarImmersion (p : ℝ²) :
    paramTangent euclideanPolarImmersion p 0 = toLp 2 ![Real.cos (p 1), Real.sin (p 1), 0] ∧
      paramTangent euclideanPolarImmersion p 1 =
        toLp 2 ![-p 0 * Real.sin (p 1), p 0 * Real.cos (p 1), 0] := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  have hc1 := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p P1.hasFDerivAt
  have hs1 := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p P1.hasFDerivAt
  have hfderiv : HasFDerivAt euclideanPolarImmersion _ p :=
    (((P0.hasFDerivAt.mul hc1).smul_const e0).add
      ((P0.hasFDerivAt.mul hs1).smul_const e1)).congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ by
          ext k; fin_cases k <;> simp [euclideanPolarImmersion_def, P0, P1, e0, e1])
  constructor <;>
    · rw [paramTangent_def, hfderiv.fderiv]; ext k; fin_cases k <;> simp [P0, P1, e0, e1]

/-- First fundamental form of `euclideanPolarImmersion`: $\mathrm{diag}(1, u^2)$. -/
theorem firstFundForm_euclideanPolarImmersion (p : ℝ²) :
    firstFundForm euclideanPolarImmersion p = Matrix.of ![![1, 0], ![0, (p 0) ^ 2]] := by
  obtain ⟨ht0, ht1⟩ := paramTangent_euclideanPolarImmersion p
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, firstFundForm_apply, ht0, ht1, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
  · linear_combination Real.cos_sq_add_sin_sq (p 1)
  · ring
  · ring
  · linear_combination (p 0) ^ 2 * Real.sin_sq_add_cos_sq (p 1)

/-- Hyperbolic plane $\mathbb{H}^2$ ($c = -1$) on $(0, \infty)$ with warping $f(u) = \sinh u$. -/
def hyperbolicGeodesicSurface : GeodesicSurface where
  radialDomain := Ioi 0
  warping := Real.sinh
  isOpen_radialDomain := isOpen_Ioi
  convex_radialDomain := convex_Ioi 0
  nonempty_radialDomain := ⟨1, mem_Ioi.mpr zero_lt_one⟩
  contDiffOn_warping := by
    rw [funext Real.sinh_eq]
    exact ((Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2).contDiffOn
  warping_pos := fun u hu ↦ by rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (neg_lt_self hu)]
@[simp, grind =] theorem hyperbolicGeodesicSurface_radialDomain :
    hyperbolicGeodesicSurface.radialDomain = Ioi 0 := rfl
@[simp, grind =] theorem hyperbolicGeodesicSurface_warping :
    hyperbolicGeodesicSurface.warping = Real.sinh := rfl

/-- Minkowski pairing $\langle x, y \rangle_{2,1} = x_0 y_0 + x_1 y_1 - x_2 y_2$ on
$\mathbb{R}^{2,1}$. -/
def lorentzInner3 (x y : Fin 3 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1 - x 2 * y 2
theorem lorentzInner3_def : lorentzInner3 = fun x y ↦ x 0 * y 0 + x 1 * y 1 - x 2 * y 2 := rfl
@[simp, grind =] theorem lorentzInner3_apply (x y : Fin 3 → ℝ) :
    lorentzInner3 x y = x 0 * y 0 + x 1 * y 1 - x 2 * y 2 := rfl

/-- Hyperboloid parametrization $\Psi(u, v) = (\sinh u \cos v, \sinh u \sin v, \cosh u)$. -/
def hyperbolicImmersion (u v : ℝ) : Fin 3 → ℝ :=
  ![Real.sinh u * Real.cos v, Real.sinh u * Real.sin v, Real.cosh u]
theorem hyperbolicImmersion_def (u v : ℝ) :
    hyperbolicImmersion u v = ![Real.sinh u * Real.cos v, Real.sinh u * Real.sin v, Real.cosh u] :=
  rfl

/-- Hyperboloid identity $\langle \Psi(u, v), \Psi(u, v) \rangle_{2,1} = -1$. -/
theorem lorentzInner3_hyperbolicImmersion_self (u v : ℝ) :
    lorentzInner3 (hyperbolicImmersion u v) (hyperbolicImmersion u v) = -1 := by
  simp only [lorentzInner3_apply, hyperbolicImmersion_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  linear_combination Real.sinh u ^ 2 * Real.cos_sq_add_sin_sq v - Real.cosh_sq_sub_sinh_sq u

/-- Upper-sheet positivity $0 < \Psi(u, v)_2 = \cosh u$. -/
theorem hyperbolicImmersion_two_pos (u v : ℝ) : 0 < hyperbolicImmersion u v 2 := by
  simp only [hyperbolicImmersion_def, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact Real.cosh_pos u

private lemma deriv_hyperbolicImmersion_left (u v : ℝ) :
    deriv (fun s ↦ hyperbolicImmersion s v) u =
      ![Real.cosh u * Real.cos v, Real.cosh u * Real.sin v, Real.sinh u] := by
  refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv; fin_cases i
  · simpa [hyperbolicImmersion_def] using (Real.hasDerivAt_sinh u).mul_const (Real.cos v)
  · simpa [hyperbolicImmersion_def] using (Real.hasDerivAt_sinh u).mul_const (Real.sin v)
  · simpa [hyperbolicImmersion_def] using Real.hasDerivAt_cosh u

private lemma deriv_hyperbolicImmersion_right (u v : ℝ) :
    deriv (fun t ↦ hyperbolicImmersion u t) v =
      ![-Real.sinh u * Real.sin v, Real.sinh u * Real.cos v, 0] := by
  refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv; fin_cases i
  · convert (Real.hasDerivAt_cos v).const_mul (Real.sinh u) using 1 <;>
      simp [hyperbolicImmersion_def]
  · simpa [hyperbolicImmersion_def] using (Real.hasDerivAt_sin v).const_mul (Real.sinh u)
  · simpa [hyperbolicImmersion_def] using hasDerivAt_const v (Real.cosh u)

/-- Lorentzian pullback identity $\langle \Psi_u, \Psi_u \rangle_{2,1} = 1$. -/
theorem lorentzInner3_deriv_hyperbolicImmersion_left (u v : ℝ) :
    lorentzInner3 (deriv (fun s ↦ hyperbolicImmersion s v) u)
      (deriv (fun s ↦ hyperbolicImmersion s v) u) = 1 := by
  rw [deriv_hyperbolicImmersion_left]
  simp only [lorentzInner3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  linear_combination Real.cosh u ^ 2 * Real.cos_sq_add_sin_sq v + Real.cosh_sq_sub_sinh_sq u

/-- Lorentzian pullback identity $\langle \Psi_v, \Psi_v \rangle_{2,1} = \sinh^2 u$. -/
theorem lorentzInner3_deriv_hyperbolicImmersion_right (u v : ℝ) :
    lorentzInner3 (deriv (fun t ↦ hyperbolicImmersion u t) v)
      (deriv (fun t ↦ hyperbolicImmersion u t) v) = Real.sinh u ^ 2 := by
  rw [deriv_hyperbolicImmersion_right]
  simp only [lorentzInner3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  linear_combination Real.sinh u ^ 2 * Real.sin_sq_add_cos_sq v

/-- Lorentzian pullback orthogonality $\langle \Psi_u, \Psi_v \rangle_{2,1} = 0$. -/
theorem lorentzInner3_deriv_hyperbolicImmersion_mixed (u v : ℝ) :
    lorentzInner3 (deriv (fun s ↦ hyperbolicImmersion s v) u)
      (deriv (fun t ↦ hyperbolicImmersion u t) v) = 0 := by
  rw [deriv_hyperbolicImmersion_left, deriv_hyperbolicImmersion_right]
  simp only [lorentzInner3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]; ring

end SpaceForms

namespace GeodesicSurface

/-! ### Parametric and graph resistance functionals -/

section ResistanceFunctionals

variable (S : GeodesicSurface)

/-- Parametric resistance Lagrangian $\frac{v'^3 f(u)^2}{u'^2 + v'^2 f(u)^2}$. -/
def paramLagrangian (u u' v' : ℝ) : ℝ :=
  v' ^ 3 * (S.warping u) ^ 2 / (u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2)
theorem paramLagrangian_def : S.paramLagrangian = fun u u' v' ↦
    v' ^ 3 * (S.warping u) ^ 2 / (u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2) := rfl
@[simp, grind =] theorem paramLagrangian_apply (u u' v' : ℝ) :
    S.paramLagrangian u u' v' =
      v' ^ 3 * (S.warping u) ^ 2 / (u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2) := rfl

/-- Degree-one homogeneity $\mathcal{L}(u, c u', c v') = c\,\mathcal{L}(u, u', v')$. -/
theorem paramLagrangian_smul (u c u' v' : ℝ) :
    S.paramLagrangian u (c * u') (c * v') = c * S.paramLagrangian u u' v' := by
  by_cases hc : c = 0
  · simp [hc]
  · simp only [paramLagrangian_apply]
    have hnum : (c * v') ^ 3 * (S.warping u) ^ 2 = c ^ 2 * (c * (v' ^ 3 * (S.warping u) ^ 2)) := by
      ring
    have hden : (c * u') ^ 2 + (c * v') ^ 2 * (S.warping u) ^ 2 =
        c ^ 2 * (u' ^ 2 + v' ^ 2 * (S.warping u) ^ 2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc), mul_div_assoc]

/-- Parametric resistance functional $\mathcal{R}[\gamma]$ on `[a, b]`. -/
def resistanceParametric (γ : ℝ → ℝ × ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, S.paramLagrangian (γ t).1 (deriv (Prod.fst ∘ γ) t) (deriv (Prod.snd ∘ γ) t)
theorem resistanceParametric_def (γ : ℝ → ℝ × ℝ) (a b : ℝ) : S.resistanceParametric γ a b =
    ∫ t in a..b, S.paramLagrangian (γ t).1 (deriv (Prod.fst ∘ γ) t) (deriv (Prod.snd ∘ γ) t) := rfl
theorem resistanceParametric_apply (γ : ℝ → ℝ × ℝ) (a b : ℝ) : S.resistanceParametric γ a b =
    ∫ t in a..b, (deriv (Prod.snd ∘ γ) t) ^ 3 * (S.warping (γ t).1) ^ 2 /
      ((deriv (Prod.fst ∘ γ) t) ^ 2 + (deriv (Prod.snd ∘ γ) t) ^ 2 * (S.warping (γ t).1) ^ 2) := rfl

/-- Graph resistance Lagrangian $\mathcal{L}(u, u') = \frac{f(u)^2}{u'^2 + f(u)^2}$. -/
def graphLagrangian (u u' : ℝ) : ℝ := (S.warping u) ^ 2 / (u' ^ 2 + (S.warping u) ^ 2)
theorem graphLagrangian_def :
    S.graphLagrangian = fun u u' ↦ (S.warping u) ^ 2 / (u' ^ 2 + (S.warping u) ^ 2) := rfl
@[simp, grind =] theorem graphLagrangian_apply (u u' : ℝ) :
    S.graphLagrangian u u' = (S.warping u) ^ 2 / (u' ^ 2 + (S.warping u) ^ 2) := rfl

private lemma graphLagrangian_bounds (u u' : ℝ) :
    0 ≤ S.graphLagrangian u u' ∧ S.graphLagrangian u u' ≤ 1 := by
  rw [graphLagrangian_apply]; refine ⟨by positivity, ?_⟩
  by_cases hden : u' ^ 2 + (S.warping u) ^ 2 = 0
  · rw [hden, div_zero]; exact zero_le_one
  · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hden))).mpr
      (by linarith [sq_nonneg u'])

/-- Graph resistance functional $\int_{v_0}^{v_1} \frac{f(u)^2}{u'^2 + f(u)^2}\,dv$. -/
def resistance (u : ℝ → ℝ) (v₀ v₁ : ℝ) : ℝ := ∫ v in v₀..v₁, S.graphLagrangian (u v) (deriv u v)
theorem resistance_def (u : ℝ → ℝ) (v₀ v₁ : ℝ) :
    S.resistance u v₀ v₁ = ∫ v in v₀..v₁, S.graphLagrangian (u v) (deriv u v) := rfl
theorem resistance_apply (u : ℝ → ℝ) (v₀ v₁ : ℝ) : S.resistance u v₀ v₁ =
    ∫ v in v₀..v₁, (S.warping (u v)) ^ 2 / ((deriv u v) ^ 2 + (S.warping (u v)) ^ 2) := rfl

/-- Agreement of `resistanceParametric` on `v ↦ (u v, v)` with `resistance`. -/
@[simp] theorem resistanceParametric_graph (u : ℝ → ℝ) (v₀ v₁ : ℝ) :
    S.resistanceParametric (fun v ↦ (u v, v)) v₀ v₁ = S.resistance u v₀ v₁ := by
  rw [resistanceParametric_def, resistance_def]
  have hfst : Prod.fst ∘ (fun v ↦ (u v, v)) = u := rfl
  have hsnd : Prod.snd ∘ (fun v ↦ (u v, v)) = id := rfl
  simp [hfst, hsnd]

/-- Congruence of `GeodesicSurface.resistance` for profiles agreeing on `[v₀, v₁]` (`v₀ ≤ v₁`). -/
theorem resistance_congr {u₁ u₂ : ℝ → ℝ} {v₀ v₁ : ℝ} (heq : EqOn u₁ u₂ (Icc v₀ v₁))
    (hv : v₀ ≤ v₁) : S.resistance u₁ v₀ v₁ = S.resistance u₂ v₀ v₁ := by
  rw [resistance_def, resistance_def]; refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le hv]; refine ae_restrict_Ioc_of_off_finset ∅ fun v hv_mem ↦ ?_; dsimp only
  have hnhds : u₁ =ᶠ[𝓝 v] u₂ := Filter.eventuallyEq_of_mem (Icc_mem_nhds hv_mem.1.1 hv_mem.1.2) heq
  rw [heq (Ioo_subset_Icc_self hv_mem.1), hnhds.deriv_eq]

private lemma intervalIntegrable_graphLagrangian {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : TauCeti.IsPiecewiseC1On u a b) (hdom : ∀ v ∈ Icc a b, u v ∈ S.radialDomain) :
    IntervalIntegrable (fun v ↦ S.graphLagrangian (u v) (deriv u v)) volume a b := by
  have hu_cont : ContinuousOn u (Icc a b) := by simpa only [uIcc_of_le hab] using hu.continuousOn
  have hwinv_cont : ContinuousOn (fun v ↦ (S.warping (u v))⁻¹) (Icc a b) :=
    (S.contDiffOn_warping.continuousOn.comp hu_cont hdom).inv₀
      fun v hv ↦ S.warping_ne_zero (hdom v hv)
  have hwinv_meas : AEStronglyMeasurable (fun v ↦ (S.warping (u v))⁻¹)
      (volume.restrict (uIoc a b)) :=
    (hwinv_cont.mono (uIoc_of_le hab ▸ Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hd_meas := hu.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc
  have hψ : Continuous (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) :=
    (continuous_const.add (continuous_id.pow 2)).inv₀ fun x ↦ (by positivity : 0 < 1 + x ^ 2).ne'
  have hmeas : AEStronglyMeasurable (fun v ↦ S.graphLagrangian (u v) (deriv u v))
      (volume.restrict (uIoc a b)) := by
    refine (hψ.comp_aestronglyMeasurable (hd_meas.mul hwinv_meas)).congr
      (ae_restrict_of_forall_mem measurableSet_uIoc fun v hv ↦ ?_)
    dsimp only [Function.comp_apply, Pi.mul_apply]
    have hf := S.warping_ne_zero (hdom v (Ioc_subset_Icc_self (uIoc_of_le hab ▸ hv)))
    rw [graphLagrangian_apply]; field_simp [hf]; ring
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas (.of_forall fun v ↦ ?_)
  dsimp only; obtain ⟨h0, h1⟩ := S.graphLagrangian_bounds (u v) (deriv u v)
  rwa [Real.norm_of_nonneg h0]

/-- Interval splitting of `GeodesicSurface.resistance` at `v_c ∈ [v₀, v₁]`. -/
theorem resistance_split {u : ℝ → ℝ} {v₀ v_c v₁ : ℝ} (hu : TauCeti.IsPiecewiseC1On u v₀ v₁)
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) (hv₀c : v₀ ≤ v_c) (hvc₁ : v_c ≤ v₁) :
    S.resistance u v₀ v₁ = S.resistance u v₀ v_c + S.resistance u v_c v₁ := by
  have hv₀₁ : v₀ ≤ v₁ := hv₀c.trans hvc₁
  have hint := S.intervalIntegrable_graphLagrangian hv₀₁ hu hdom
  have h1 : uIcc v₀ v_c ⊆ uIcc v₀ v₁ := by
    rw [uIcc_of_le hv₀c, uIcc_of_le hv₀₁]; exact Icc_subset_Icc_right hvc₁
  have h2 : uIcc v_c v₁ ⊆ uIcc v₀ v₁ := by
    rw [uIcc_of_le hvc₁, uIcc_of_le hv₀₁]; exact Icc_subset_Icc_left hv₀c
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set h1) (hint.mono_set h2)).symm

/-- **Orientation-preserving `C¹` reparametrization invariance of `resistanceParametric`.** -/
theorem resistanceParametric_comp {γ : ℝ → ℝ × ℝ} {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ContDiffOn ℝ 1 φ (Icc a b)) (hφ_pos : ∀ t ∈ Ioo a b, 0 < deriv φ t)
    (hγ : TauCeti.IsPiecewiseC1On γ (φ a) (φ b)) :
    S.resistanceParametric (γ ∘ φ) a b = S.resistanceParametric γ (φ a) (φ b) := by
  have hφ_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t := fun t ht ↦
    (hφ.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  have hφ_smono : StrictMonoOn φ (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hφ.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; exact hφ_pos t ht
  have hφ_ab : φ a ≤ φ b := hφ_smono.monotoneOn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  obtain ⟨P, hP⟩ := hγ.exists_finset_differentiableAt
  rw [min_eq_left hφ_ab, max_eq_right hφ_ab] at hP
  have hfin_pre : (Ioo a b ∩ φ ⁻¹' (P : Set ℝ)).Finite :=
    (P.finite_toSet.subset (image_subset_iff.mpr inter_subset_right)).of_finite_image
      (hφ_smono.injOn.mono (inter_subset_left.trans Ioo_subset_Icc_self))
  let g : ℝ → ℝ := fun s ↦
    S.paramLagrangian (γ s).1 (deriv (Prod.fst ∘ γ) s) (deriv (Prod.snd ∘ γ) s)
  have hae : ∀ᵐ t ∂volume.restrict (uIoc a b),
      S.paramLagrangian ((γ ∘ φ) t).1 (deriv (Prod.fst ∘ (γ ∘ φ)) t)
          (deriv (Prod.snd ∘ (γ ∘ φ)) t) = (g ∘ φ) t * deriv φ t := by
    rw [uIoc_of_le hab]; refine ae_restrict_Ioc_of_off_finset hfin_pre.toFinset fun t ht ↦ ?_
    have hφt_Ioo : φ t ∈ Ioo (φ a) (φ b) :=
      ⟨hφ_smono ⟨le_rfl, hab⟩ (Ioo_subset_Icc_self ht.1) ht.1.1,
        hφ_smono (Ioo_subset_Icc_self ht.1) ⟨hab, le_rfl⟩ ht.1.2⟩
    have hγ_diff := hP (φ t) ⟨hφt_Ioo, fun hp ↦ ht.2 (hfin_pre.mem_toFinset.mpr ⟨ht.1, hp⟩)⟩
    have hfst : DifferentiableAt ℝ (Prod.fst ∘ γ) (φ t) := hγ_diff.fst
    have hsnd : DifferentiableAt ℝ (Prod.snd ∘ γ) (φ t) := hγ_diff.snd
    have hd1 : deriv ((Prod.fst ∘ γ) ∘ φ) t = deriv φ t * deriv (Prod.fst ∘ γ) (φ t) := by
      rw [deriv_comp t hfst (hφ_diff t ht.1), mul_comm]
    have hd2 : deriv ((Prod.snd ∘ γ) ∘ φ) t = deriv φ t * deriv (Prod.snd ∘ γ) (φ t) := by
      rw [deriv_comp t hsnd (hφ_diff t ht.1), mul_comm]
    change S.paramLagrangian (γ (φ t)).1 (deriv ((Prod.fst ∘ γ) ∘ φ) t)
      (deriv ((Prod.snd ∘ γ) ∘ φ) t) = g (φ t) * deriv φ t
    rw [hd1, hd2, S.paramLagrangian_smul, mul_comm]
  rw [resistanceParametric_def, resistanceParametric_def,
    intervalIntegral.integral_congr_ae_restrict hae]
  refine intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    ((uIcc_of_le hab).symm ▸ hφ.continuousOn) ?_ ?_ <;> rw [min_eq_left hab, max_eq_right hab]
  · exact fun t ht ↦ (hφ_diff t ht).hasDerivAt
  · exact fun t ht ↦ (hφ_pos t ht).le

end ResistanceFunctionals

/-! ### Conformal / tortoise radial coordinate potential and its inverse -/

section RadialPotential

variable (S : GeodesicSurface)

/-- Conformal (tortoise) radial potential $\Phi_{u_0}(u) = \int_{u_0}^u f(s)^{-1}\,ds$. -/
def radialPotential (u₀ u : ℝ) : ℝ := ∫ s in u₀..u, (S.warping s)⁻¹
theorem radialPotential_def (u₀ u : ℝ) : S.radialPotential u₀ u = ∫ s in u₀..u, (S.warping s)⁻¹ :=
  rfl
@[simp, grind =] theorem radialPotential_self (u₀ : ℝ) : S.radialPotential u₀ u₀ = 0 := by
  simp [radialPotential_def]

/-- Conformal radial distance $L = \Phi_{u_0}(u_1) = \int_{u_0}^{u_1} f(s)^{-1}\,ds$. -/
def radialDistance (u₀ u₁ : ℝ) : ℝ := S.radialPotential u₀ u₁
theorem radialDistance_def (u₀ u₁ : ℝ) : S.radialDistance u₀ u₁ = S.radialPotential u₀ u₁ := rfl
@[simp, grind =] theorem radialDistance_self (u₀ : ℝ) : S.radialDistance u₀ u₀ = 0 := by
  simp [radialDistance_def]

private lemma contDiffOn_inv_warping : ContDiffOn ℝ ∞ (fun s ↦ (S.warping s)⁻¹) S.radialDomain :=
  S.contDiffOn_warping.inv fun _ hs ↦ S.warping_ne_zero hs
private lemma intervalIntegrable_inv_warping {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ S.radialDomain)
    (hu₂ : u₂ ∈ S.radialDomain) : IntervalIntegrable (fun s ↦ (S.warping s)⁻¹) volume u₁ u₂ :=
  (S.contDiffOn_inv_warping.continuousOn.mono
    (S.uIcc_subset_radialDomain hu₁ hu₂)).intervalIntegrable

/-- Basepoint shift identity $\Phi_b(u_2) - \Phi_b(u_1) = \Phi_{u_1}(u_2)$ on `S.radialDomain`. -/
theorem radialPotential_sub {b u₁ u₂ : ℝ} (hb : b ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain)
    (hu₂ : u₂ ∈ S.radialDomain) :
    S.radialPotential b u₂ - S.radialPotential b u₁ = S.radialDistance u₁ u₂ := by
  rw [radialPotential_def, radialPotential_def, radialDistance_def, radialPotential_def]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (S.intervalIntegrable_inv_warping hb hu₁) (S.intervalIntegrable_inv_warping hu₁ hu₂)]

/-- Strict differentiability of `S.radialPotential u₀` on `S.radialDomain`. -/
theorem hasStrictDerivAt_radialPotential {u₀ u : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu : u ∈ S.radialDomain) : HasStrictDerivAt (S.radialPotential u₀) (S.warping u)⁻¹ u :=
  intervalIntegral.integral_hasStrictDerivAt_right (S.intervalIntegrable_inv_warping hu₀ hu)
    ⟨S.radialDomain, S.isOpen_radialDomain.mem_nhds hu,
      S.contDiffOn_inv_warping.continuousOn.aestronglyMeasurable
        S.isOpen_radialDomain.measurableSet⟩
    ((S.continuousAt_warping hu).inv₀ (S.warping_ne_zero hu))

/-- Differentiability of `S.radialPotential u₀` at `u ∈ S.radialDomain`. -/
theorem hasDerivAt_radialPotential {u₀ u : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu : u ∈ S.radialDomain) : HasDerivAt (S.radialPotential u₀) (S.warping u)⁻¹ u :=
  (S.hasStrictDerivAt_radialPotential hu₀ hu).hasDerivAt
/-- Pointwise derivative `deriv (S.radialPotential u₀) u = (S.warping u)⁻¹` on `S.radialDomain`. -/
theorem deriv_radialPotential {u₀ u : ℝ} (hu₀ : u₀ ∈ S.radialDomain) (hu : u ∈ S.radialDomain) :
    deriv (S.radialPotential u₀) u = (S.warping u)⁻¹ :=
  (S.hasDerivAt_radialPotential hu₀ hu).deriv

/-- `S.radialPotential u₀` is `C^∞` on `S.radialDomain`. -/
theorem contDiffOn_radialPotential {u₀ : ℝ} (hu₀ : u₀ ∈ S.radialDomain) :
    ContDiffOn ℝ ∞ (S.radialPotential u₀) S.radialDomain :=
  (contDiffOn_infty_iff_deriv_of_isOpen S.isOpen_radialDomain).mpr
    ⟨fun _ hu ↦ (S.hasDerivAt_radialPotential hu₀ hu).differentiableAt.differentiableWithinAt,
      S.contDiffOn_inv_warping.congr fun _ hu ↦ S.deriv_radialPotential hu₀ hu⟩

/-- Strict monotonicity of `S.radialPotential u₀` on `S.radialDomain`. -/
theorem strictMonoOn_radialPotential {u₀ : ℝ} (hu₀ : u₀ ∈ S.radialDomain) :
    StrictMonoOn (S.radialPotential u₀) S.radialDomain :=
  strictMonoOn_of_deriv_pos S.convex_radialDomain
    (S.contDiffOn_radialPotential hu₀).continuousOn fun u hu ↦ by
      rw [S.deriv_radialPotential hu₀ (interior_subset hu)]
      exact inv_pos.mpr (S.warping_pos u (interior_subset hu))

/-- Strict positivity `0 < S.radialDistance u₀ u₁` when `u₀ < u₁` in `S.radialDomain`. -/
theorem radialDistance_pos {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain)
    (hlt : u₀ < u₁) : 0 < S.radialDistance u₀ u₁ := by
  rw [radialDistance_def, ← S.radialPotential_self u₀]
  exact S.strictMonoOn_radialPotential hu₀ hu₀ hu₁ hlt
/-- Nonnegativity `0 ≤ S.radialDistance u₀ u₁` when `u₀ ≤ u₁` in `S.radialDomain`. -/
theorem radialDistance_nonneg {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hle : u₀ ≤ u₁) : 0 ≤ S.radialDistance u₀ u₁ := by
  rcases hle.eq_or_lt with rfl | hlt; · simp
  · exact (S.radialDistance_pos hu₀ hu₁ hlt).le

/-- Openness of the image `S.radialPotential u₀ '' S.radialDomain`. -/
theorem isOpen_image_radialPotential {u₀ : ℝ} (hu₀ : u₀ ∈ S.radialDomain) :
    IsOpen (S.radialPotential u₀ '' S.radialDomain) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨u, hu, rfl⟩
  rw [← (S.hasStrictDerivAt_radialPotential hu₀ hu).map_nhds_eq
    (inv_ne_zero (S.warping_ne_zero hu))]
  exact image_mem_map (S.isOpen_radialDomain.mem_nhds hu)

/-- Inclusion `Icc 0 (S.radialDistance u₀ u₁) ⊆ S.radialPotential u₀ '' S.radialDomain` for
`u₀ ≤ u₁` in `S.radialDomain`. -/
theorem Icc_radialDistance_subset_image_radialPotential {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hle : u₀ ≤ u₁) :
    Icc 0 (S.radialDistance u₀ u₁) ⊆ S.radialPotential u₀ '' S.radialDomain := by
  have hsub := S.Icc_subset_radialDomain hu₀ hu₁ hle
  have hivt := intermediate_value_Icc hle
    ((S.contDiffOn_radialPotential hu₀).continuousOn.mono hsub)
  rw [S.radialPotential_self, ← radialDistance_def] at hivt
  exact hivt.trans (image_mono hsub)

/-- Inverse radial potential $\Phi_{u_0}^{-1} : \mathbb{R} \to \mathbb{R}$ on `S.radialDomain`. -/
def invRadialPotential (u₀ y : ℝ) : ℝ := invFunOn (S.radialPotential u₀) S.radialDomain y
theorem invRadialPotential_def (u₀ y : ℝ) :
    S.invRadialPotential u₀ y = invFunOn (S.radialPotential u₀) S.radialDomain y := rfl

/-- Left inverse `S.invRadialPotential u₀ (S.radialPotential u₀ u) = u` on `S.radialDomain`. -/
theorem invRadialPotential_radialPotential {u₀ u : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu : u ∈ S.radialDomain) : S.invRadialPotential u₀ (S.radialPotential u₀ u) = u :=
  (S.strictMonoOn_radialPotential hu₀).injOn.leftInvOn_invFunOn hu
/-- Range membership and right inverse of `S.invRadialPotential u₀` on the image. -/
theorem invRadialPotential_mem_and_eq {u₀ y : ℝ} (hy : y ∈ S.radialPotential u₀ '' S.radialDomain) :
    S.invRadialPotential u₀ y ∈ S.radialDomain ∧
      S.radialPotential u₀ (S.invRadialPotential u₀ y) = y := ⟨invFunOn_mem hy, invFunOn_eq hy⟩
/-- Range membership `S.invRadialPotential u₀ y ∈ S.radialDomain` on the image. -/
theorem invRadialPotential_mem_radialDomain {u₀ y : ℝ}
    (hy : y ∈ S.radialPotential u₀ '' S.radialDomain) :
    S.invRadialPotential u₀ y ∈ S.radialDomain := invFunOn_mem hy
/-- Right inverse `S.radialPotential u₀ (S.invRadialPotential u₀ y) = y` on the image. -/
theorem radialPotential_invRadialPotential {u₀ y : ℝ}
    (hy : y ∈ S.radialPotential u₀ '' S.radialDomain) :
    S.radialPotential u₀ (S.invRadialPotential u₀ y) = y := invFunOn_eq hy

/-- Initial value `S.invRadialPotential u₀ 0 = u₀`. -/
@[simp] theorem invRadialPotential_zero {u₀ : ℝ} (hu₀ : u₀ ∈ S.radialDomain) :
    S.invRadialPotential u₀ 0 = u₀ := by
  simpa only [S.radialPotential_self u₀] using S.invRadialPotential_radialPotential hu₀ hu₀
/-- Terminal value `S.invRadialPotential u₀ (S.radialDistance u₀ u₁) = u₁`. -/
theorem invRadialPotential_radialDistance {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) : S.invRadialPotential u₀ (S.radialDistance u₀ u₁) = u₁ :=
  S.invRadialPotential_radialPotential hu₀ hu₁

/-- Strict monotonicity of `S.invRadialPotential u₀` on `S.radialPotential u₀ '' S.radialDomain`. -/
theorem strictMonoOn_invRadialPotential {u₀ : ℝ} (hu₀ : u₀ ∈ S.radialDomain) :
    StrictMonoOn (S.invRadialPotential u₀) (S.radialPotential u₀ '' S.radialDomain) := by
  intro y₁ hy₁ y₂ hy₂ hlt; by_contra hnot
  have hmono := (S.strictMonoOn_radialPotential hu₀).monotoneOn
    (S.invRadialPotential_mem_radialDomain hy₂) (S.invRadialPotential_mem_radialDomain hy₁)
    (le_of_not_gt hnot)
  rw [S.radialPotential_invRadialPotential hy₂, S.radialPotential_invRadialPotential hy₁] at hmono
  exact hlt.not_ge hmono

/-- Interval mapping of `[0, S.radialDistance u₀ u₁]` into `[u₀, u₁]` under
`S.invRadialPotential u₀`. -/
theorem invRadialPotential_mem_Icc {u₀ u₁ y : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hle : u₀ ≤ u₁) (hy : y ∈ Icc 0 (S.radialDistance u₀ u₁)) :
    S.invRadialPotential u₀ y ∈ Icc u₀ u₁ := by
  have hsub := S.Icc_radialDistance_subset_image_radialPotential hu₀ hu₁ hle
  have hL := S.radialDistance_nonneg hu₀ hu₁ hle
  have hmono := (S.strictMonoOn_invRadialPotential hu₀).monotoneOn
  refine ⟨?_, ?_⟩
  · simpa only [S.invRadialPotential_zero hu₀] using hmono (hsub ⟨le_rfl, hL⟩) (hsub hy) hy.1
  · simpa only [S.invRadialPotential_radialDistance hu₀ hu₁] using
      hmono (hsub hy) (hsub ⟨hL, le_rfl⟩) hy.2

/-- Strict differentiability of `S.invRadialPotential u₀` on the open image. -/
theorem hasStrictDerivAt_invRadialPotential {u₀ y : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hy : y ∈ S.radialPotential u₀ '' S.radialDomain) :
    HasStrictDerivAt (S.invRadialPotential u₀) (S.warping (S.invRadialPotential u₀ y)) y := by
  have hu : S.invRadialPotential u₀ y ∈ S.radialDomain := S.invRadialPotential_mem_radialDomain hy
  have hev : ∀ᶠ x in 𝓝 (S.invRadialPotential u₀ y),
      S.invRadialPotential u₀ (S.radialPotential u₀ x) = x := by
    filter_upwards [S.isOpen_radialDomain.mem_nhds hu] with x hx
    exact S.invRadialPotential_radialPotential hu₀ hx
  have hloc := (S.hasStrictDerivAt_radialPotential hu₀ hu).to_local_left_inverse
    (inv_ne_zero (S.warping_ne_zero hu)) hev
  rwa [inv_inv, S.radialPotential_invRadialPotential hy] at hloc

/-- Differentiability of `S.invRadialPotential u₀` on `S.radialPotential u₀ '' S.radialDomain`. -/
theorem hasDerivAt_invRadialPotential {u₀ y : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hy : y ∈ S.radialPotential u₀ '' S.radialDomain) :
    HasDerivAt (S.invRadialPotential u₀) (S.warping (S.invRadialPotential u₀ y)) y :=
  (S.hasStrictDerivAt_invRadialPotential hu₀ hy).hasDerivAt

/-- Smoothness (`C^∞`) of `S.invRadialPotential u₀` on `S.radialPotential u₀ '' S.radialDomain`. -/
theorem contDiffOn_invRadialPotential {u₀ : ℝ} (hu₀ : u₀ ∈ S.radialDomain) :
    ContDiffOn ℝ ∞ (S.invRadialPotential u₀) (S.radialPotential u₀ '' S.radialDomain) := by
  let U := S.radialPotential u₀ '' S.radialDomain
  have hU : IsOpen U := S.isOpen_image_radialPotential hu₀
  have hdiff : DifferentiableOn ℝ (S.invRadialPotential u₀) U := fun y hy ↦
    (S.hasDerivAt_invRadialPotential hu₀ hy).differentiableAt.differentiableWithinAt
  have hmaps : MapsTo (S.invRadialPotential u₀) U S.radialDomain :=
    fun _ hy ↦ S.invRadialPotential_mem_radialDomain hy
  rw [contDiffOn_infty]; intro n; induction n with
  | zero => exact contDiffOn_zero.mpr hdiff.continuousOn
  | succ n ih =>
    have hn : (n : WithTop ℕ∞) ≤ ∞ := by simp
    have hcd_deriv : ContDiffOn ℝ n (deriv (S.invRadialPotential u₀)) U :=
      ((S.contDiffOn_warping.of_le hn).comp ih hmaps).congr
        fun y hy ↦ (S.hasDerivAt_invRadialPotential hu₀ hy).deriv
    change ContDiffOn ℝ ((n : ℕ∞ω) + 1) (S.invRadialPotential u₀) U
    exact (contDiffOn_succ_iff_deriv_of_isOpen hU).mpr ⟨hdiff, by simp, hcd_deriv⟩

end RadialPotential

/-! ### Admissible curve classes, loxodrome profiles, and potential integral formula -/

section AdmissibleProfiles

variable (S : GeodesicSurface)

/-- Parametric single-impact curve connecting `A` to `B` on `[a, b]`. -/
def IsSingleImpactCurve (γ : ℝ → ℝ × ℝ) (a b : ℝ) (A B : ℝ × ℝ) : Prop :=
  a ≤ b ∧ TauCeti.IsPiecewiseC1On γ a b ∧ γ a = A ∧ γ b = B ∧
    (∀ t ∈ Icc a b, (γ t).1 ∈ S.radialDomain) ∧
    (∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t → 0 ≤ deriv (Prod.snd ∘ γ) t)
theorem isSingleImpactCurve_def (γ : ℝ → ℝ × ℝ) (a b : ℝ) (A B : ℝ × ℝ) :
    S.IsSingleImpactCurve γ a b A B =
      (a ≤ b ∧ TauCeti.IsPiecewiseC1On γ a b ∧ γ a = A ∧ γ b = B ∧
        (∀ t ∈ Icc a b, (γ t).1 ∈ S.radialDomain) ∧
        (∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t → 0 ≤ deriv (Prod.snd ∘ γ) t)) := rfl
@[simp, grind =] theorem isSingleImpactCurve_iff {γ : ℝ → ℝ × ℝ} {a b : ℝ} {A B : ℝ × ℝ} :
    S.IsSingleImpactCurve γ a b A B ↔
      a ≤ b ∧ TauCeti.IsPiecewiseC1On γ a b ∧ γ a = A ∧ γ b = B ∧
        (∀ t ∈ Icc a b, (γ t).1 ∈ S.radialDomain) ∧
        (∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t → 0 ≤ deriv (Prod.snd ∘ γ) t) := Iff.rfl

/-- Unconstrained initial-value admissible class $\mathcal{C}_0$. -/
def AdmissibleInitial (u₀ v₀ v₁ : ℝ) : Set (ℝ → ℝ) :=
  {u | TauCeti.IsPiecewiseC1On u v₀ v₁ ∧ (∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) ∧ u v₀ = u₀}
theorem admissibleInitial_def (u₀ v₀ v₁ : ℝ) : S.AdmissibleInitial u₀ v₀ v₁ =
    {u | TauCeti.IsPiecewiseC1On u v₀ v₁ ∧ (∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) ∧
      u v₀ = u₀} := rfl
@[simp, grind =] theorem mem_admissibleInitial_iff {u : ℝ → ℝ} {u₀ v₀ v₁ : ℝ} :
    u ∈ S.AdmissibleInitial u₀ v₀ v₁ ↔
      TauCeti.IsPiecewiseC1On u v₀ v₁ ∧ (∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) ∧
        u v₀ = u₀ := Iff.rfl

/-- Radially bounded two-point admissible class $\mathcal{C}_{0,1}$. -/
def AdmissibleBounded (u₀ u₁ v₀ v₁ : ℝ) : Set (ℝ → ℝ) :=
  {u | TauCeti.IsPiecewiseC1On u v₀ v₁ ∧
    (∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain ∧ u₀ ≤ u v ∧ u v ≤ u₁) ∧ u v₀ = u₀ ∧ u v₁ = u₁}
theorem admissibleBounded_def (u₀ u₁ v₀ v₁ : ℝ) : S.AdmissibleBounded u₀ u₁ v₀ v₁ =
    {u | TauCeti.IsPiecewiseC1On u v₀ v₁ ∧
      (∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain ∧ u₀ ≤ u v ∧ u v ≤ u₁) ∧
      u v₀ = u₀ ∧ u v₁ = u₁} := rfl
@[simp, grind =] theorem mem_admissibleBounded_iff {u : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ} :
    u ∈ S.AdmissibleBounded u₀ u₁ v₀ v₁ ↔
      TauCeti.IsPiecewiseC1On u v₀ v₁ ∧
        (∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain ∧ u₀ ≤ u v ∧ u v ≤ u₁) ∧
        u v₀ = u₀ ∧ u v₁ = u₁ := Iff.rfl

/-- Inclusion $\mathcal{C}_{0,1} \subseteq \mathcal{C}_0$. -/
theorem admissibleBounded_subset_admissibleInitial (u₀ u₁ v₀ v₁ : ℝ) :
    S.AdmissibleBounded u₀ u₁ v₀ v₁ ⊆ S.AdmissibleInitial u₀ v₀ v₁ :=
  fun _ hu ↦ ⟨hu.1, fun v hv ↦ (hu.2.1 v hv).1, hu.2.2.1⟩

/-- Monotone two-point admissible class $\mathcal{C}_{0,1}^m$. -/
def AdmissibleMonotone (u₀ u₁ v₀ v₁ : ℝ) : Set (ℝ → ℝ) :=
  {u | TauCeti.IsPiecewiseC1On u v₀ v₁ ∧ (∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) ∧
    MonotoneOn u (Icc v₀ v₁) ∧ u v₀ = u₀ ∧ u v₁ = u₁}
theorem admissibleMonotone_def (u₀ u₁ v₀ v₁ : ℝ) : S.AdmissibleMonotone u₀ u₁ v₀ v₁ =
    {u | TauCeti.IsPiecewiseC1On u v₀ v₁ ∧ (∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) ∧
      MonotoneOn u (Icc v₀ v₁) ∧ u v₀ = u₀ ∧ u v₁ = u₁} := rfl
@[simp, grind =] theorem mem_admissibleMonotone_iff {u : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ} :
    u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁ ↔
      TauCeti.IsPiecewiseC1On u v₀ v₁ ∧ (∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) ∧
        MonotoneOn u (Icc v₀ v₁) ∧ u v₀ = u₀ ∧ u v₁ = u₁ := Iff.rfl

/-- Inclusion $\mathcal{C}_{0,1}^m \subseteq \mathcal{C}_{0,1}$ when `v₀ ≤ v₁`. -/
theorem admissibleMonotone_subset_admissibleBounded {u₀ u₁ v₀ v₁ : ℝ} (hv : v₀ ≤ v₁) :
    S.AdmissibleMonotone u₀ u₁ v₀ v₁ ⊆ S.AdmissibleBounded u₀ u₁ v₀ v₁ := by
  rintro u ⟨hu_pw, hdom, hmono, hu0, hu1⟩
  exact ⟨hu_pw, fun v hv_mem ↦ ⟨hdom v hv_mem, hu0 ▸ hmono ⟨le_rfl, hv⟩ hv_mem hv_mem.1,
    hu1 ▸ hmono hv_mem ⟨hv, le_rfl⟩ hv_mem.2⟩, hu0, hu1⟩

/-- Characterization of `S.AdmissibleMonotone` via `0 ≤ deriv u` off breakpoints (`v₀ ≤ v₁`). -/
theorem mem_admissibleMonotone_iff_deriv_nonneg {u : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ} (hv : v₀ ≤ v₁) :
    u ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁ ↔
      TauCeti.IsPiecewiseC1On u v₀ v₁ ∧ (∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) ∧
        (∀ v ∈ Ioo v₀ v₁, DifferentiableAt ℝ u v → 0 ≤ deriv u v) ∧ u v₀ = u₀ ∧ u v₁ = u₁ := by
  rw [mem_admissibleMonotone_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦
      ⟨h1, h2, (IsPiecewiseC1On.monotoneOn_iff_deriv_nonneg hv h1).mp h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦
      ⟨h1, h2, (IsPiecewiseC1On.monotoneOn_iff_deriv_nonneg hv h1).mpr h3, h4⟩⟩

/-- Graph embedding `v ↦ (u v, v)` of a piecewise-`C¹` profile as a single-impact curve. -/
theorem isSingleImpactCurve_graph {u : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ} (hv : v₀ ≤ v₁)
    (hu : TauCeti.IsPiecewiseC1On u v₀ v₁) (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain)
    (hu₀ : u v₀ = u₀) (hu₁ : u v₁ = u₁) :
    S.IsSingleImpactCurve (fun v ↦ (u v, v)) v₀ v₁ (u₀, v₀) (u₁, v₁) := by
  have hγ₁ : TauCeti.IsPiecewiseC1On (fun v ↦ (u v, (0 : ℝ))) v₀ v₁ :=
    (contDiff_id.prodMk contDiff_const).contDiffOn.comp_isPiecewiseC1On hu (mapsTo_univ _ _)
  have hγ₂ : TauCeti.IsPiecewiseC1On (fun v ↦ ((0 : ℝ), v)) v₀ v₁ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_const.prodMk contDiff_id).contDiffOn
  have hγ : TauCeti.IsPiecewiseC1On (fun v ↦ (u v, v)) v₀ v₁ := by
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using hγ₁.add hγ₂
  refine ⟨hv, hγ, Prod.ext hu₀ rfl, Prod.ext hu₁ rfl, hdom, fun _ _ _ ↦ ?_⟩
  change 0 ≤ deriv id _; rw [deriv_id]; exact zero_le_one

/-- Smooth loxodrome profile connecting `(u₀, v₀)` and `(u₁, v₁)`. -/
def loxodromeProfile (u₀ u₁ v₀ v₁ v : ℝ) : ℝ :=
  S.invRadialPotential u₀ ((S.radialDistance u₀ u₁ / (v₁ - v₀)) * (v - v₀))
theorem loxodromeProfile_def (u₀ u₁ v₀ v₁ v : ℝ) : S.loxodromeProfile u₀ u₁ v₀ v₁ v =
    S.invRadialPotential u₀ ((S.radialDistance u₀ u₁ / (v₁ - v₀)) * (v - v₀)) := rfl

/-- Left endpoint value `S.loxodromeProfile u₀ u₁ v₀ v₁ v₀ = u₀`. -/
@[simp] theorem loxodromeProfile_left {u₀ : ℝ} (hu₀ : u₀ ∈ S.radialDomain) (u₁ v₀ v₁ : ℝ) :
    S.loxodromeProfile u₀ u₁ v₀ v₁ v₀ = u₀ := by
  simp [loxodromeProfile_def, S.invRadialPotential_zero hu₀]
/-- Right endpoint value `S.loxodromeProfile u₀ u₁ v₀ v₁ v₁ = u₁` when `v₀ ≠ v₁`. -/
theorem loxodromeProfile_right {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hv : v₀ ≠ v₁) : S.loxodromeProfile u₀ u₁ v₀ v₁ v₁ = u₁ := by
  rw [loxodromeProfile_def, div_mul_cancel₀ _ (sub_ne_zero.mpr hv.symm),
    S.invRadialPotential_radialDistance hu₀ hu₁]

private lemma loxodrome_linear_mem_Icc {u₀ u₁ v₀ v₁ v : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu₀₁ : u₀ ≤ u₁) (hv₀₁ : v₀ < v₁) (hv : v ∈ Icc v₀ v₁) :
    (S.radialDistance u₀ u₁ / (v₁ - v₀)) * (v - v₀) ∈ Icc 0 (S.radialDistance u₀ u₁) := by
  have hdv : 0 < v₁ - v₀ := sub_pos.mpr hv₀₁
  have hk := div_nonneg (S.radialDistance_nonneg hu₀ hu₁ hu₀₁) hdv.le
  refine ⟨mul_nonneg hk (sub_nonneg.mpr hv.1), ?_⟩
  calc (S.radialDistance u₀ u₁ / (v₁ - v₀)) * (v - v₀)
      ≤ (S.radialDistance u₀ u₁ / (v₁ - v₀)) * (v₁ - v₀) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hv.2 v₀) hk
    _ = S.radialDistance u₀ u₁ := div_mul_cancel₀ _ hdv.ne'

/-- Potential evaluation $\Phi_{u_0}(u_{\mathrm{lox}}(v)) = \frac{L}{v_1 - v_0}(v - v_0)$ on
`[v₀, v₁]`. -/
theorem radialPotential_loxodromeProfile {u₀ u₁ v₀ v₁ v : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu₀₁ : u₀ ≤ u₁) (hv₀₁ : v₀ < v₁) (hv : v ∈ Icc v₀ v₁) :
    S.radialPotential u₀ (S.loxodromeProfile u₀ u₁ v₀ v₁ v) =
      (S.radialDistance u₀ u₁ / (v₁ - v₀)) * (v - v₀) :=
  S.radialPotential_invRadialPotential
    (S.Icc_radialDistance_subset_image_radialPotential hu₀ hu₁ hu₀₁
      (S.loxodrome_linear_mem_Icc hu₀ hu₁ hu₀₁ hv₀₁ hv))

/-- Smoothness (`C^∞`) of `S.loxodromeProfile u₀ u₁ v₀ v₁` on `[v₀, v₁]`. -/
theorem contDiffOn_loxodromeProfile {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu₀₁ : u₀ ≤ u₁) (hv₀₁ : v₀ < v₁) :
    ContDiffOn ℝ ∞ (S.loxodromeProfile u₀ u₁ v₀ v₁) (Icc v₀ v₁) :=
  (S.contDiffOn_invRadialPotential hu₀).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn fun _ hv ↦
      S.Icc_radialDistance_subset_image_radialPotential hu₀ hu₁ hu₀₁
        (S.loxodrome_linear_mem_Icc hu₀ hu₁ hu₀₁ hv₀₁ hv)

/-- Pointwise derivative `u' = k f(u)` of `S.loxodromeProfile` on `[v₀, v₁]`. -/
theorem hasDerivAt_loxodromeProfile {u₀ u₁ v₀ v₁ v : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu₀₁ : u₀ ≤ u₁) (hv₀₁ : v₀ < v₁) (hv : v ∈ Icc v₀ v₁) :
    HasDerivAt (S.loxodromeProfile u₀ u₁ v₀ v₁)
      ((S.radialDistance u₀ u₁ / (v₁ - v₀)) * S.warping (S.loxodromeProfile u₀ u₁ v₀ v₁ v)) v := by
  have hy := S.Icc_radialDistance_subset_image_radialPotential hu₀ hu₁ hu₀₁
    (S.loxodrome_linear_mem_Icc hu₀ hu₁ hu₀₁ hv₀₁ hv)
  have hlin := ((hasDerivAt_id' v).sub_const v₀).const_mul (S.radialDistance u₀ u₁ / (v₁ - v₀))
  rw [mul_one] at hlin; rw [mul_comm]
  exact (S.hasDerivAt_invRadialPotential hu₀ hy).comp v hlin

/-- Membership `S.loxodromeProfile u₀ u₁ v₀ v₁ ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁`. -/
theorem loxodromeProfile_mem_admissibleMonotone {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu₀₁ : u₀ ≤ u₁) (hv₀₁ : v₀ < v₁) :
    S.loxodromeProfile u₀ u₁ v₀ v₁ ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁ := by
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hcd := (S.contDiffOn_loxodromeProfile hu₀ hu₁ hu₀₁ hv₀₁).of_le h1
  have hpw : TauCeti.IsPiecewiseC1On (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hv₀₁.le])
  refine ⟨hpw, fun v hv ↦ S.Icc_subset_radialDomain hu₀ hu₁ hu₀₁
    (S.invRadialPotential_mem_Icc hu₀ hu₁ hu₀₁ (S.loxodrome_linear_mem_Icc hu₀ hu₁ hu₀₁ hv₀₁ hv)),
    fun x hx y hy hxy ↦ ?_, S.loxodromeProfile_left hu₀ u₁ v₀ v₁,
    S.loxodromeProfile_right hu₀ hu₁ hv₀₁.ne⟩
  have hk := div_nonneg (S.radialDistance_nonneg hu₀ hu₁ hu₀₁) (sub_pos.mpr hv₀₁).le
  have hsub := S.Icc_radialDistance_subset_image_radialPotential hu₀ hu₁ hu₀₁
  exact (S.strictMonoOn_invRadialPotential hu₀).monotoneOn
    (hsub (S.loxodrome_linear_mem_Icc hu₀ hu₁ hu₀₁ hv₀₁ hx))
    (hsub (S.loxodrome_linear_mem_Icc hu₀ hu₁ hu₀₁ hv₀₁ hy))
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy v₀) hk)

/-- Truncated loxodrome profile $\gamma_{\mathrm{trunc}}^{v_c}$ with junction point `v_c`. -/
def truncatedLoxodrome (u₀ u₁ v₀ _v₁ v_c v : ℝ) : ℝ :=
  if v ≤ v_c then S.invRadialPotential u₀ ((S.radialDistance u₀ u₁ / (v_c - v₀)) * (v - v₀))
  else u₁
theorem truncatedLoxodrome_def (u₀ u₁ v₀ v₁ v_c v : ℝ) :
    S.truncatedLoxodrome u₀ u₁ v₀ v₁ v_c v =
      if v ≤ v_c then S.invRadialPotential u₀ ((S.radialDistance u₀ u₁ / (v_c - v₀)) * (v - v₀))
      else u₁ := rfl

private lemma truncatedLoxodrome_eq_ite (u₀ u₁ v₀ v₁ v_c v : ℝ) :
    S.truncatedLoxodrome u₀ u₁ v₀ v₁ v_c v =
      if v ≤ v_c then S.loxodromeProfile u₀ u₁ v₀ v_c v else u₁ := rfl

/-- Conformal potential evaluation along `S.truncatedLoxodrome` on `[v₀, v₁]`. -/
theorem radialPotential_truncatedLoxodrome {u₀ u₁ v₀ v₁ v_c v : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu₁ : u₁ ∈ S.radialDomain) (hu₀₁ : u₀ ≤ u₁) (hvc : v_c ∈ Ioo v₀ v₁) (hv : v ∈ Icc v₀ v₁) :
    S.radialPotential u₀ (S.truncatedLoxodrome u₀ u₁ v₀ v₁ v_c v) =
      if v ≤ v_c then (S.radialDistance u₀ u₁ / (v_c - v₀)) * (v - v₀)
      else S.radialDistance u₀ u₁ := by
  rw [truncatedLoxodrome_eq_ite]; split_ifs with hle
  · exact S.radialPotential_loxodromeProfile hu₀ hu₁ hu₀₁ hvc.1 ⟨hv.1, hle⟩
  · rfl

/-- Membership `S.truncatedLoxodrome u₀ u₁ v₀ v₁ v_c ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁` for
`v_c ∈ (v₀, v₁)`. -/
theorem truncatedLoxodrome_mem_admissibleMonotone {u₀ u₁ v₀ v₁ v_c : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu₀₁ : u₀ ≤ u₁)
    (hvc : v_c ∈ Ioo v₀ v₁) :
    S.truncatedLoxodrome u₀ u₁ v₀ v₁ v_c ∈ S.AdmissibleMonotone u₀ u₁ v₀ v₁ := by
  obtain ⟨hlox_pw, hlox_dom, hlox_mono, hlox_v0, hlox_vc⟩ :=
    S.loxodromeProfile_mem_admissibleMonotone hu₀ hu₁ hu₀₁ hvc.1
  have hconst_pw : TauCeti.IsPiecewiseC1On (fun _ : ℝ ↦ u₁) v_c v₁ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
  refine ⟨hlox_pw.if_le hconst_pw hvc.1.le hvc.2.le hlox_vc, ?_, ?_, ?_, ?_⟩
  · intro v hv; rw [truncatedLoxodrome_eq_ite]; split_ifs with hle
    · exact hlox_dom v ⟨hv.1, hle⟩
    · exact hu₁
  · intro x hx y hy hxy; rw [truncatedLoxodrome_eq_ite, truncatedLoxodrome_eq_ite]
    split_ifs with hx_le hy_le hy_le'
    · exact hlox_mono ⟨hx.1, hx_le⟩ ⟨hy.1, hy_le⟩ hxy
    · exact (hlox_mono ⟨hx.1, hx_le⟩ ⟨hvc.1.le, le_rfl⟩ hx_le).trans_eq hlox_vc
    · exact absurd (hxy.trans hy_le') hx_le
    · exact le_rfl
  · simp [truncatedLoxodrome_eq_ite, hvc.1.le, hlox_v0]
  · simp [truncatedLoxodrome_eq_ite, not_le.mpr hvc.2]

/-- Piecewise-`C¹` regularity of `y = S.radialPotential u₀ ∘ u` on `[v₀, v₁]`. -/
theorem isPiecewiseC1On_radialPotential_comp {u : ℝ → ℝ} {u₀ v₀ v₁ : ℝ} (hv : v₀ ≤ v₁)
    (hu : TauCeti.IsPiecewiseC1On u v₀ v₁) (hu₀ : u₀ ∈ S.radialDomain)
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) :
    TauCeti.IsPiecewiseC1On (S.radialPotential u₀ ∘ u) v₀ v₁ := by
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  exact ((S.contDiffOn_radialPotential hu₀).of_le h1).comp_isPiecewiseC1On hu
    (by rw [uIcc_of_le hv]; exact hdom)

/-- Chain-rule derivative of `S.radialPotential u₀ ∘ u` at differentiability points of `u`. -/
theorem deriv_radialPotential_comp {u : ℝ → ℝ} {u₀ v : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (huv : u v ∈ S.radialDomain) (hd : DifferentiableAt ℝ u v) :
    deriv (S.radialPotential u₀ ∘ u) v = deriv u v / S.warping (u v) := by
  simpa only [div_eq_inv_mul] using
    ((S.hasDerivAt_radialPotential hu₀ huv).comp v hd.hasDerivAt).deriv

/-- **Potential-variable resistance formula.** Setting `y = S.radialPotential u₀ ∘ u` transforms
the resistance functional into `S.resistance u v₀ v₁ = ∫ v in v₀..v₁, 1 / (1 + (deriv y v) ^ 2)`. -/
theorem resistance_eq_potential_integral {u : ℝ → ℝ} {u₀ v₀ v₁ : ℝ} (hv : v₀ ≤ v₁)
    (hu : TauCeti.IsPiecewiseC1On u v₀ v₁) (hu₀ : u₀ ∈ S.radialDomain)
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) :
    S.resistance u v₀ v₁ =
      ∫ v in v₀..v₁, 1 / (1 + (deriv (S.radialPotential u₀ ∘ u) v) ^ 2) := by
  rw [resistance_def]; obtain ⟨p, hp⟩ := hu.exists_finset_differentiableAt
  rw [min_eq_left hv, max_eq_right hv] at hp
  refine intervalIntegral.integral_congr_ae_restrict ?_; rw [uIoc_of_le hv]
  refine ae_restrict_Ioc_of_off_finset p fun v hv_mem ↦ ?_; dsimp only
  have huv : u v ∈ S.radialDomain := hdom v (Ioo_subset_Icc_self hv_mem.1)
  have hf : S.warping (u v) ≠ 0 := S.warping_ne_zero huv
  rw [S.deriv_radialPotential_comp hu₀ huv (hp v hv_mem), graphLagrangian_apply]
  field_simp [hf]; ring

end AdmissibleProfiles

end GeodesicSurface

end Papers.arxiv_2605_27029
