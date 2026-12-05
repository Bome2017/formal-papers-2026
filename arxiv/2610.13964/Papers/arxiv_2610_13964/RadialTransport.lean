module

/- Source paper attribution (adapted work):
   Adapted from: Yunjiang Jiang, "A 0.41275 lower bound for the
   three-dimensional Blaschke--Lebesgue problem", arXiv:2610.13964v1,
   https://arxiv.org/abs/2610.13964v1. Copyright (c) 2026 Yunjiang Jiang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Convex.StarBody
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2610_13964.RadialBaseline
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary

import PaperLib.Geometry.Convex.ConstantWidth.Basic
import PaperLib.Geometry.Convex.RadialArea
import PaperLib.Geometry.Convex.Tomography.ConstantWidthVolume
import PaperLib.Geometry.Convex.Tomography.SphericalAverage
import PaperLib.Geometry.Convex.Tomography.SupportHessianCalculus
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Analytic Radial Transport Inequality and Contact/Antipodal Profiles (`arXiv:2610.13964`)

Formalization of the analytic radial flux bound, the tangent-majorant radial transport inequality,
and the closed-form contact lower profile and antipodal upper profile from Section 6 of
*A 0.41275 lower bound for the three-dimensional Blaschke--Lebesgue problem* by Yunjiang Jiang
(`Blaschke_Lebesgue_ANALYTIC_FINAL.tex`, lines 522--570 and
602--649).

## Main declarations

- **Interior ball and reduced-boundary outer normal**:
  `Papers.«arxiv-2610.13964».closedBall_one_sub_subset_of_hasConstantWidth`,
  `Papers.«arxiv-2610.13964».convex_isOuterNormal_of_mem_reducedBoundary`.
- **Radial flux and transport inequality**:
  `Papers.«arxiv-2610.13964».perimeter_le_integral_radialFlux`,
  `Papers.«arxiv-2610.13964».radial_transport_inequality`,
  `Papers.«arxiv-2610.13964».two_mul_cube_div_sq_add_eq_tangentGap`,
  `Papers.«arxiv-2610.13964».continuousOn_tangentGap`.
- **Closed-form contact and antipodal profiles**:
  `Papers.«arxiv-2610.13964».lProfile_at_zero`,
  `Papers.«arxiv-2610.13964».lProfile_le_iff_alpha_le`,
  `Papers.«arxiv-2610.13964».lProfile_le_of_deriv_nonneg`,
  `Papers.«arxiv-2610.13964».aProfile_monoOn`,
  `Papers.«arxiv-2610.13964».lProfile_antitoneOn`, `Papers.«arxiv-2610.13964».uProfile_monoOn`,
  `Papers.«arxiv-2610.13964».lProfile_le_radialFun`,
  `Papers.«arxiv-2610.13964».lProfile_le_radialFun_of_half_lt`,
  `Papers.«arxiv-2610.13964».radialFun_le_uProfile`.

## Source correspondence

- Section 6 (lines 522--570):
  - Concentric inner ball: `closedBall_one_sub_subset_of_hasConstantWidth`.
  - Outer normal at reduced boundary: `convex_isOuterNormal_of_mem_reducedBoundary`.
  - `\eqref{eq:radial-flux}`: `perimeter_le_integral_radialFlux`.
  - `\eqref{eq:abG}`: `two_mul_cube_div_sq_add_eq_tangentGap`, `continuousOn_tangentGap`
    (with `tangentA`, `tangentB`, `tangentGap` from `RadialBaseline`).
  - `\eqref{eq:transport-analytic}`: `radial_transport_inequality`.
- Section 6.2 (lines 602--649):
  - `\eqref{eq:positive-profile}`: `lProfile_le_radialFun`, `lProfile_le_radialFun_of_half_lt`,
    `lProfile_antitoneOn` (on `alphaMid`, `gammaMid`, `aProfile`, `lProfile` from
    `RadialBaseline`).
  - `\eqref{eq:negative-profile}`: `radialFun_le_uProfile`, `uProfile_monoOn`.
-/

@[expose] public section

namespace Papers.arxiv_2610_13964

open Filter MeasureTheory Set
open scoped ENNReal Interval RealInnerProductSpace Topology symmDiff

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma ne_zero_of_mem_unit_sphere (u : S2) : (u : E3) ≠ 0 := by
  intro h0
  have hn := norm_eq_of_mem_sphere u
  simp [h0] at hn

private lemma half_le_of_hasConstantWidth_one_subset
    {K : ConvexBody E3} (hw : K.HasConstantWidth 1) {R : ℝ}
    (hsub : (K : Set E3) ⊆ Metric.closedBall 0 R) : 1 / 2 ≤ R := by
  obtain ⟨z, hz⟩ := K.nonempty
  have hR0 : 0 ≤ R := (norm_nonneg z).trans (mem_closedBall_zero_iff.mp (hsub hz))
  have hdiam : Metric.diam (K : Set E3) ≤ 2 * R := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦ ?_
    calc dist a b ≤ dist a 0 + dist 0 b := dist_triangle a 0 b
      _ = dist a 0 + dist b 0 := by rw [dist_comm 0 b]
      _ ≤ R + R := add_le_add (Metric.mem_closedBall.mp (hsub ha))
          (Metric.mem_closedBall.mp (hsub hb))
      _ = 2 * R := (two_mul R).symm
  rw [hw.diam_coe] at hdiam
  linarith

/-! ### Interior Ball and Reduced-Boundary Outer Normals -/

/-- If a convex body `K ⊆ ℝ³` of constant width `1` lies in `closedBall 0 R` with `R < 1`, then
`K` contains `closedBall 0 (1 - R)` and has `0` in its interior. -/
theorem closedBall_one_sub_subset_of_hasConstantWidth
    {K : ConvexBody E3} (hw : K.HasConstantWidth 1) {R : ℝ}
    (hsub : (K : Set E3) ⊆ Metric.closedBall 0 R) (hR : R < 1) :
    Metric.closedBall (0 : E3) (1 - R) ⊆ (K : Set E3) ∧ (0 : E3) ∈ interior (K : Set E3) :=
  ⟨hw.closedBall_sub_subset hsub, hw.zero_mem_interior_of_subset_closedBall hsub hR⟩

/-- At every point `x` of the reduced boundary of a convex body `K ⊆ ℝ³` with nonempty interior,
the measure-theoretic outer normal `TauCeti.outerNormal volume ⊤ K x` is a supporting outer unit
normal in the sense of `ConvexBody.IsOuterNormal`. -/
theorem convex_isOuterNormal_of_mem_reducedBoundary
    {K : ConvexBody E3} (hInt : (interior (K : Set E3)).Nonempty) {x : E3}
    (hx : x ∈ TauCeti.reducedBoundary volume ⊤ (K : Set E3)) :
    K.IsOuterNormal x (TauCeti.outerNormal volume ⊤ (K : Set E3) x) := by
  set ν := TauCeti.outerNormal volume ⊤ (K : Set E3) x
  have hx_fr : x ∈ frontier (K : Set E3) := TauCeti.reducedBoundary_subset_frontier hx
  have hν_norm : ‖ν‖ = 1 := TauCeti.norm_outerNormal hx
  refine ConvexBody.isOuterNormal_iff.mpr ⟨hx_fr, hν_norm, fun y hy ↦ ?_⟩
  by_contra hnot
  have hlt : ⟪ν, x⟫ < ⟪ν, y⟫ := not_le.mp hnot
  have hd : 0 < ⟪y - x, ν⟫ := by
    rw [inner_sub_left]
    linarith [real_inner_comm ν y, real_inner_comm ν x]
  obtain ⟨p, hp⟩ := hInt
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  set e := ⟪p - x, ν⟫
  set θ : ℝ := min (1 / 2) (⟪y - x, ν⟫ / (2 * (|e - ⟪y - x, ν⟫| + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hd (by positivity))
  have hθ_lt_one : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hθ_mul : θ * |e - ⟪y - x, ν⟫| ≤ ⟪y - x, ν⟫ / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2)
      (⟪y - x, ν⟫ / (2 * (|e - ⟪y - x, ν⟫| + 1)))) (abs_nonneg (e - ⟪y - x, ν⟫))
    have hden : 0 < |e - ⟪y - x, ν⟫| + 1 := by positivity
    have h2 : ⟪y - x, ν⟫ / (2 * (|e - ⟪y - x, ν⟫| + 1)) * |e - ⟪y - x, ν⟫| ≤
        ⟪y - x, ν⟫ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact h1.trans h2
  set y₁ : E3 := (1 - θ) • y + θ • p
  have hy₁_inner : 0 < ⟪y₁ - x, ν⟫ := by
    have heq : y₁ - x = (1 - θ) • (y - x) + θ • (p - x) := by
      dsimp only [y₁]
      module
    rw [heq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hlow : -|e - ⟪y - x, ν⟫| ≤ e - ⟪y - x, ν⟫ := neg_abs_le _
    nlinarith
  have hy₁_ball : Metric.ball y₁ (θ * δ) ⊆ (K : Set E3) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    set q : E3 := p + θ⁻¹ • (z - y₁)
    have hq_mem : q ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, dist_eq_norm, show q - p = θ⁻¹ • (z - y₁) by simp [q],
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθ_pos.le)]
      calc θ⁻¹ * ‖z - y₁‖ < θ⁻¹ * (θ * δ) := mul_lt_mul_of_pos_left hz (inv_pos.mpr hθ_pos)
        _ = δ := by field_simp [hθ_pos.ne']
    have hz_eq : z = (1 - θ) • y + θ • q := by
      dsimp only [q, y₁]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hθ_pos.ne', one_smul]
      abel
    rw [hz_eq]
    exact K.convex hy (interior_subset (hδ_ball hq_mem)) (sub_nonneg.mpr hθ_lt_one.le)
      hθ_pos.le (sub_add_cancel 1 θ)
  have hx_mem : x ∈ (K : Set E3) := K.isClosed.closure_eq ▸ frontier_subset_closure hx_fr
  set w₀ : E3 := y₁ - x
  have hU_open : IsOpen (Metric.ball w₀ (θ * δ) ∩ {w | 0 < ⟪w, ν⟫}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))
  have hw₀_mem : w₀ ∈ Metric.ball w₀ (θ * δ) ∩ {w | 0 < ⟪w, ν⟫} :=
    ⟨Metric.mem_ball_self (mul_pos hθ_pos hδ_pos), hy₁_inner⟩
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU_open w₀ hw₀_mem
  set C : Set E3 := Metric.closedBall w₀ (ρ / 2)
  have hC_sub : C ⊆ Metric.ball w₀ (θ * δ) ∩ {w | 0 < ⟪w, ν⟫} :=
    (Metric.closedBall_subset_ball (half_lt_self hρ_pos)).trans hρ_sub
  have hC_pos : 0 < volume C := Metric.measure_closedBall_pos volume w₀ (half_pos hρ_pos)
  have hdim : 2 ≤ Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]; norm_num
  have hlim := TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter
    hdim hx (isCompact_closedBall w₀ (ρ / 2))
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      volume C ≤ volume ((((fun w ↦ x + t • w) ⁻¹' (K : Set E3)) ∆
        {w | ⟪w, ν⟫ < 0}) ∩ C) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    refine measure_mono fun w hwC ↦ ⟨?_, hwC⟩
    have hwU := hC_sub hwC
    have hxtw : x + t • w ∈ (K : Set E3) := by
      have hxw : x + w ∈ Metric.ball y₁ (θ * δ) := by
        rw [Metric.mem_ball, dist_eq_norm, show x + w - y₁ = w - w₀ by simp [w₀]; abel]
        exact Metric.mem_ball.mp hwU.1
      have hcomb : x + t • w = (1 - t) • x + t • (x + w) := by
        rw [smul_add, sub_smul, one_smul]; abel
      rw [hcomb]
      exact K.convex hx_mem (hy₁_ball hxw) (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
    exact Or.inl ⟨hxtw, fun (h : ⟪w, ν⟫ < 0) ↦ (not_lt.mpr hwU.2.le) h⟩
  exact hC_pos.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev)

/-! ### Radial Flux and Transport Inequality -/

private lemma hasFDerivAt_radialField {m : ℝ} (hm_pos : 0 < m) (x : E3) :
    HasFDerivAt (fun y : E3 ↦ (2 / (‖y‖ ^ 2 + m)) • y)
      ((2 / (‖x‖ ^ 2 + m)) • ContinuousLinearMap.id ℝ E3 +
        ((-4 / (‖x‖ ^ 2 + m) ^ 2) • innerSL ℝ x).smulRight x) x := by
  have hden : ‖x‖ ^ 2 + m ≠ 0 := by positivity
  have hsq : HasFDerivAt (fun y : E3 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv ?_
    ext v
    simp [two_smul]
  have hinv : HasFDerivAt (fun y : E3 ↦ (‖y‖ ^ 2 + m)⁻¹)
      ((-(‖x‖ ^ 2 + m) ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ x)) x := by
    refine ((hasDerivAt_inv hden).comp_hasFDerivAt x (hsq.add_const m)).congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hden]
  have hsc : HasFDerivAt (fun y : E3 ↦ 2 / (‖y‖ ^ 2 + m))
      ((-4 / (‖x‖ ^ 2 + m) ^ 2) • innerSL ℝ x) x := by
    refine ((hinv.const_mul (2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (div_eq_mul_inv 2 (‖y‖ ^ 2 + m)).symm)).congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hden]
    ring
  refine (hsc.smul (hasFDerivAt_id x)).congr_fderiv ?_
  ext v
  simp [add_comm]

private lemma trace_fderiv_radialField {m : ℝ} (hm_pos : 0 < m) (x : E3) :
    LinearMap.trace ℝ E3
        (fderiv ℝ (fun y : E3 ↦ (2 / (‖y‖ ^ 2 + m)) • y) x : E3 →ₗ[ℝ] E3) =
      2 * (‖x‖ ^ 2 + 3 * m) / (‖x‖ ^ 2 + m) ^ 2 := by
  rw [(hasFDerivAt_radialField hm_pos x).fderiv]
  change LinearMap.trace ℝ E3
      ((2 / (‖x‖ ^ 2 + m)) • LinearMap.id +
        (((-4 / (‖x‖ ^ 2 + m) ^ 2) • innerSL ℝ x : E3 →ₗ[ℝ] ℝ).smulRight x)) = _
  rw [map_add, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin,
    LinearMap.trace_smulRight]
  simp only [smul_eq_mul, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, Nat.cast_ofNat]
  have hden : ‖x‖ ^ 2 + m ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma radial_flux_interval_integral {m : ℝ} (hm_pos : 0 < m) (r : ℝ) :
    ∫ t in (0 : ℝ)..r, 2 * (t ^ 2 + 3 * m) * t ^ 2 / (t ^ 2 + m) ^ 2 =
      2 * r ^ 3 / (r ^ 2 + m) := by
  have hderiv : ∀ t ∈ Set.uIcc 0 r,
      HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3 / (s ^ 2 + m))
        (2 * (t ^ 2 + 3 * m) * t ^ 2 / (t ^ 2 + m) ^ 2) t := by
    intro t _
    have hden : t ^ 2 + m ≠ 0 := by positivity
    have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3) (2 * ((3 : ℕ) * t ^ (3 - 1))) t :=
      (hasDerivAt_pow 3 t).const_mul 2
    have hden' : HasDerivAt (fun s : ℝ ↦ s ^ 2 + m) ((2 : ℕ) * t ^ (2 - 1)) t := by
      simpa using (hasDerivAt_pow 2 t).add_const m
    convert hnum.div hden' hden using 1
    field_simp [hden]
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ 2 * (t ^ 2 + 3 * m) * t ^ 2 / (t ^ 2 + m) ^ 2) volume 0 r :=
    (((continuous_const.mul ((continuous_pow 2).add continuous_const)).mul
      (continuous_pow 2)).div (((continuous_pow 2).add continuous_const).pow 2)
      (fun t ↦ pow_ne_zero 2 (by positivity : 0 < t ^ 2 + m).ne')).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- **Analytic radial flux inequality (`\eqref{eq:radial-flux}`)**: if `K ⊆ ℝ³` is a convex body
of constant width `1` contained in `closedBall 0 R` with `R < 1`, and `0 < m ≤ 1 - R ^ 2`, then
the perimeter of `K` satisfies
`P(K) ≤ ∫_{S²} 2 ρ(u) ^ 3 / (ρ(u) ^ 2 + m) dσ(u)`. -/
theorem perimeter_le_integral_radialFlux
    {K : ConvexBody E3} (hw : K.HasConstantWidth 1) {R : ℝ}
    (hsub : (K : Set E3) ⊆ Metric.closedBall 0 R) (hR : R < 1)
    {m : ℝ} (hm_pos : 0 < m) (hm_le : m ≤ 1 - R ^ 2) :
    (TauCeti.perimeter volume ⊤ (K : Set E3)).toReal ≤
      ∫ u : S2, 2 * Convex.radialFun (K : Set E3) (u : _) ^ 3 /
          (Convex.radialFun (K : Set E3) (u : _) ^ 2 + m)
        ∂(volume : Measure E3).toSphere := by
  have hR_low : 1 / 2 ≤ R := half_le_of_hasConstantWidth_one_subset hw hsub
  have hR1_pos : 0 < R + 1 := by linarith
  have h0_int : (0 : E3) ∈ interior (K : Set E3) :=
    hw.zero_mem_interior_of_subset_closedBall hsub hR
  let η : E3 → ℝ := fun x ↦ Real.smoothTransition (2 - ‖x‖ ^ 2 / (R + 1) ^ 2)
  let ψ : E3 → E3 := fun x ↦ (2 / (‖x‖ ^ 2 + m)) • x
  let φ : E3 → E3 := fun x ↦ η x • ψ x
  have hnorm_sq_cd : ContDiff ℝ 1 (fun x : E3 ↦ ‖x‖ ^ 2) := by
    have heq : (fun x : E3 ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫ :=
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
    rw [heq]
    exact (contDiff_id.inner ℝ contDiff_id).of_le le_top
  have hη_cd : ContDiff ℝ 1 η :=
    (Real.smoothTransition.contDiff (n := 1)).comp
      (contDiff_const.sub (hnorm_sq_cd.div_const ((R + 1) ^ 2)))
  have hψ_cd : ContDiff ℝ 1 ψ :=
    (contDiff_const.div (hnorm_sq_cd.add contDiff_const) (fun x ↦ by positivity)).smul contDiff_id
  have hφ_cd : ContDiff ℝ 1 φ := hη_cd.smul hψ_cd
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (2 * (R + 1))) fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hnot
    have hgt : 2 * (R + 1) < ‖x‖ := not_le.mp hnot
    have hsq : 4 * (R + 1) ^ 2 < ‖x‖ ^ 2 := by nlinarith
    have hdiv : 4 < ‖x‖ ^ 2 / (R + 1) ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hR1_pos)).mpr hsq
    have hη0 : η x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    exact hx (by simp [φ, hη0])
  have hφ_tsupp : tsupport φ ⊆ ((⊤ : TopologicalSpace.Opens E3) : Set E3) := Set.subset_univ _
  have hφ_eq_ball : ∀ x ∈ Metric.ball (0 : E3) (R + 1), φ x = ψ x := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hsq : ‖x‖ ^ 2 ≤ (R + 1) ^ 2 := by nlinarith [norm_nonneg x]
    have hdiv : ‖x‖ ^ 2 / (R + 1) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hR1_pos)).mpr hsq
    have hη1 : η x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [φ, hη1]
  have hK_ball : (K : Set E3) ⊆ Metric.ball 0 (R + 1) :=
    hsub.trans (Metric.closedBall_subset_ball (by linarith))
  have hK_meas : MeasurableSet (K : Set E3) := K.isCompact.isClosed.measurableSet
  have hu : LocallyIntegrableOn ((K : Set E3).indicator (1 : E3 → ℝ))
      (⊤ : TopologicalSpace.Opens E3) volume :=
    ((integrableOn_const (C := (1 : ℝ))
      K.isCompact.measure_lt_top.ne).integrable_indicator
      hK_meas).locallyIntegrable.locallyIntegrableOn _
  have hfin : ∀ C, IsCompact C → C ⊆ ((⊤ : TopologicalSpace.Opens E3) : Set E3) →
      ∃ U : TopologicalSpace.Opens E3, C ⊆ (U : Set E3) ∧
        TauCeti.totalVariationOn volume U ((K : Set E3).indicator (1 : E3 → ℝ)) ≠ ∞ :=
    fun _ _ _ ↦ ⟨⊤, Set.subset_univ _, by
      rw [← TauCeti.perimeter_def]
      exact (K.convex.perimeter_lt_top K.isCompact.isBounded).ne⟩
  have hGG := TauCeti.integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
    hu hfin hφ_cd hφ_supp hφ_tsupp
  set lam := TauCeti.variationMeasure volume (⊤ : TopologicalSpace.Opens E3)
    ((K : Set E3).indicator 1)
  have hlam_univ : lam Set.univ = TauCeti.perimeter volume ⊤ (K : Set E3) := by
    rw [TauCeti.variationMeasure_univ hu hfin, TauCeti.perimeter_def]
  have hper_lt : TauCeti.perimeter volume ⊤ (K : Set E3) < ∞ :=
    K.convex.perimeter_lt_top K.isCompact.isBounded
  have hlam_fin : IsFiniteMeasure lam := ⟨by rw [hlam_univ]; exact hper_lt⟩
  have hnu_int : IntegrableOn (fun y : (⊤ : TopologicalSpace.Opens E3) ↦
      TauCeti.outerNormal volume ⊤ (K : Set E3) y) Set.univ lam :=
    TauCeti.integrableOn_outerNormal (hlam_univ ▸ hper_lt.ne)
  obtain ⟨C, hC⟩ := hφ_supp.exists_bound_of_continuous hφ_cd.continuous
  have hint_rhs : Integrable (fun y : (⊤ : TopologicalSpace.Opens E3) ↦
      ⟪φ (y : E3), TauCeti.outerNormal volume ⊤ (K : Set E3) y⟫) lam := by
    refine (integrable_const (max C 0)).mono'
      ((continuous_fst.inner (𝕜 := ℝ) continuous_snd).comp_aestronglyMeasurable
        ((hφ_cd.continuous.comp continuous_subtype_val).aestronglyMeasurable.prodMk
          (integrableOn_univ.mp hnu_int).aestronglyMeasurable)) ?_
    filter_upwards [TauCeti.ae_mem_reducedBoundary] with y hy
    calc ‖⟪φ (y : E3), TauCeti.outerNormal volume ⊤ (K : Set E3) y⟫‖
        ≤ ‖φ (y : E3)‖ * ‖TauCeti.outerNormal volume ⊤ (K : Set E3) y‖ :=
          norm_inner_le_norm _ _
      _ ≤ max C 0 * 1 := mul_le_mul ((hC y).trans (le_max_left _ _))
          (TauCeti.norm_outerNormal hy).le (norm_nonneg _) (le_max_right _ _)
      _ = max C 0 := mul_one _
  have hrhs_ge : (TauCeti.perimeter volume ⊤ (K : Set E3)).toReal ≤
      ∫ y : (⊤ : TopologicalSpace.Opens E3),
        ⟪φ (y : E3), TauCeti.outerNormal volume ⊤ (K : Set E3) y⟫ ∂lam := by
    have hper_eq : (TauCeti.perimeter volume ⊤ (K : Set E3)).toReal =
        ∫ _y : (⊤ : TopologicalSpace.Opens E3), (1 : ℝ) ∂lam := by
      rw [integral_const, smul_eq_mul, mul_one, Measure.real, hlam_univ]
    rw [hper_eq]
    refine integral_mono_ae (integrable_const 1) hint_rhs ?_
    filter_upwards [TauCeti.ae_mem_reducedBoundary] with y hy
    have hnorm : K.IsOuterNormal (y : E3) (TauCeti.outerNormal volume ⊤ (K : Set E3) y) :=
      convex_isOuterNormal_of_mem_reducedBoundary ⟨0, h0_int⟩ hy
    have hinner := hw.two_mul_inner_ge_of_isOuterNormal_of_subset_closedBall_zero hnorm hsub
    rw [hφ_eq_ball _ (hK_ball hnorm.mem)]
    simp only [ψ, real_inner_smul_left]
    have hden_pos : 0 < ‖(y : E3)‖ ^ 2 + m := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos, one_mul]
    linarith
  have hlhs_eq_div :
      ∫ x : E3, LinearMap.trace ℝ E3 (fderiv ℝ φ x : E3 →ₗ[ℝ] E3) *
          (K : Set E3).indicator 1 x =
        ∫ x : E3, (2 * (‖x‖ ^ 2 + 3 * m) / (‖x‖ ^ 2 + m) ^ 2) *
          (K : Set E3).indicator 1 x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hxK : x ∈ (K : Set E3)
    · have hx_nhds : φ =ᶠ[𝓝 x] ψ :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hK_ball hxK)) hφ_eq_ball
      have hfd : fderiv ℝ φ x = fderiv ℝ ψ x := hx_nhds.fderiv_eq
      dsimp only
      rw [hfd, trace_fderiv_radialField hm_pos x]
    · simp [hxK]
  have hf_int : Integrable (fun x : E3 ↦
      (2 * (‖x‖ ^ 2 + 3 * m) / (‖x‖ ^ 2 + m) ^ 2) * (K : Set E3).indicator 1 x) volume := by
    have hcont : Continuous (fun x : E3 ↦ 2 * (‖x‖ ^ 2 + 3 * m) / (‖x‖ ^ 2 + m) ^ 2) :=
      (continuous_const.mul ((continuous_norm.pow 2).add continuous_const)).div
        (((continuous_norm.pow 2).add continuous_const).pow 2)
        (fun x ↦ pow_ne_zero 2 (by positivity : 0 < ‖x‖ ^ 2 + m).ne')
    have heq : (fun x : E3 ↦ (2 * (‖x‖ ^ 2 + 3 * m) / (‖x‖ ^ 2 + m) ^ 2) *
          (K : Set E3).indicator 1 x) =
        (K : Set E3).indicator (fun x ↦ 2 * (‖x‖ ^ 2 + 3 * m) / (‖x‖ ^ 2 + m) ^ 2) :=
      funext fun x ↦ by by_cases hx : x ∈ (K : Set E3) <;> simp [hx]
    rw [heq]
    exact (hcont.continuousOn.integrableOn_compact K.isCompact).integrable_indicator hK_meas
  have hpolar := TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hf_int
  have hray (u : S2) :
      (∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E3 - 1) •
          ((2 * (‖r • (u : E3)‖ ^ 2 + 3 * m) / (‖r • (u : E3)‖ ^ 2 + m) ^ 2) *
            (K : Set E3).indicator 1 (r • (u : E3)))) =
        2 * Convex.radialFun (K : Set E3) (u : E3) ^ 3 /
          (Convex.radialFun (K : Set E3) (u : E3) ^ 2 + m) := by
    have h0K : (0 : E3) ∈ (K : Set E3) := interior_subset h0_int
    have hstar : StarConvex ℝ (0 : E3) (K : Set E3) := K.convex.starConvex h0K
    set ρu := Convex.radialFun (K : Set E3) (u : E3)
    have hfun : ∀ r ∈ Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E3 - 1) •
          ((2 * (‖r • (u : E3)‖ ^ 2 + 3 * m) / (‖r • (u : E3)‖ ^ 2 + m) ^ 2) *
            (K : Set E3).indicator 1 (r • (u : E3))) =
          (Set.Iic ρu).indicator
            (fun t : ℝ ↦ 2 * (t ^ 2 + 3 * m) * t ^ 2 / (t ^ 2 + m) ^ 2) r := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ‖r • (u : E3)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere u, mul_one]
      have hiff := Convex.smul_mem_iff_le_radialFun K.isCompact hstar h0K
        (ne_zero_of_mem_unit_sphere u) hr_pos.le
      rw [finrank_euclideanSpace_fin, show (3 - 1 : ℕ) = 2 by rfl, smul_eq_mul, hnorm]
      by_cases hm : r • (u : E3) ∈ (K : Set E3)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.mp hm : r ∈ Set.Iic ρu)]
        simp only [Pi.one_apply, mul_one]
        ring
      · rw [Set.indicator_of_notMem hm,
          Set.indicator_of_notMem (fun h ↦ hm (hiff.mpr h)), mul_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, setIntegral_indicator measurableSet_Iic,
      Set.Ioi_inter_Iic, ← intervalIntegral.integral_of_le (Convex.radialFun_nonneg _ _)]
    exact radial_flux_interval_integral hm_pos _
  calc (TauCeti.perimeter volume ⊤ (K : Set E3)).toReal
      ≤ ∫ y : (⊤ : TopologicalSpace.Opens E3),
          ⟪φ (y : E3), TauCeti.outerNormal volume ⊤ (K : Set E3) y⟫ ∂lam := hrhs_ge
    _ = ∫ x : E3, LinearMap.trace ℝ E3 (fderiv ℝ φ x : E3 →ₗ[ℝ] E3) *
          (K : Set E3).indicator 1 x := hGG.symm
    _ = ∫ x : E3, (2 * (‖x‖ ^ 2 + 3 * m) / (‖x‖ ^ 2 + m) ^ 2) *
          (K : Set E3).indicator 1 x := hlhs_eq_div
    _ = ∫ u : S2, 2 * Convex.radialFun (K : Set E3) (u : E3) ^ 3 /
          (Convex.radialFun (K : Set E3) (u : E3) ^ 2 + m)
          ∂(volume : Measure E3).toSphere := by
        rw [hpolar]
        exact integral_congr_ae (ae_of_all _ hray)

/-- **Analytic radial transport inequality (`\eqref{eq:transport-analytic}`)**: for a convex body
`K ⊆ ℝ³` of constant width `1` contained in `closedBall 0 R` (`R < 1`), `0 < m ≤ 1 - R ^ 2`, and
any `a, b : ℝ` and `G : ℝ → ℝ` continuous on `[0, ∞)` with `3 * a - 2 > 0` and
`2 v ^ 3 / (v ^ 2 + m) = a v ^ 3 + b - G v` for `v ≥ 0`,
`Vol(K) ≥ ((2 / 3 - 4 * b) * π + ∫_{S²} G(ρ(u)) dσ(u)) / (3 * a - 2)`. -/
theorem radial_transport_inequality
    {K : ConvexBody E3} (hw : K.HasConstantWidth 1) {R : ℝ}
    (hsub : (K : Set E3) ⊆ Metric.closedBall 0 R) (hR : R < 1)
    {m : ℝ} (hm_pos : 0 < m) (hm_le : m ≤ 1 - R ^ 2)
    {a b : ℝ} {G : ℝ → ℝ} (ha : 0 < 3 * a - 2) (hG_cont : ContinuousOn G (Set.Ici 0))
    (hG_eq : ∀ v, 0 ≤ v → 2 * v ^ 3 / (v ^ 2 + m) = a * v ^ 3 + b - G v) :
    ((2 / 3 - 4 * b) * Real.pi +
      ∫ u : S2, G (Convex.radialFun (K : Set E3) (u : E3))
        ∂(volume : Measure E3).toSphere) / (3 * a - 2) ≤
      volume.real (K : Set E3) := by
  let σ := (volume : Measure E3).toSphere
  let ρ : S2 → ℝ := fun u ↦ Convex.radialFun (K : Set E3) (u : E3)
  have h0_int : (0 : E3) ∈ interior (K : Set E3) :=
    hw.zero_mem_interior_of_subset_closedBall hsub hR
  have hstar : StarConvex ℝ (0 : E3) (K : Set E3) := K.convex.starConvex (interior_subset h0_int)
  have hρ_cont : Continuous ρ := by
    obtain ⟨C, hC⟩ := Convex.lipschitzWith_radialFun_on_sphere K.isCompact K.convex h0_int
    exact hC.continuous
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hint_aρ : Integrable (fun u ↦ a * ρ u ^ 3) σ :=
    (continuous_const.mul (hρ_cont.pow 3)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_b : Integrable (fun _ : S2 ↦ b) σ :=
    continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_G : Integrable (fun u ↦ G (ρ u)) σ :=
    (hG_cont.comp_continuous hρ_cont
      fun u ↦ Convex.radialFun_nonneg _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hflux := perimeter_le_integral_radialFlux hw hsub hR hm_pos hm_le
  have hadd : ∫ u, (a * ρ u ^ 3 + b) ∂σ = a * (∫ u, ρ u ^ 3 ∂σ) + 4 * Real.pi * b := by
    change ∫ u, ((fun w ↦ a * ρ w ^ 3) u + (fun _ ↦ b) u) ∂σ = _
    rw [integral_add hint_aρ hint_b, integral_const_mul, integral_const, smul_eq_mul,
      ConvexBody.toSphere_fin_three_real]
  have hrewrite :
      ∫ u : S2, 2 * ρ u ^ 3 / (ρ u ^ 2 + m) ∂σ =
        a * (∫ u, ρ u ^ 3 ∂σ) + 4 * Real.pi * b - ∫ u, G (ρ u) ∂σ := by
    have hpt : (fun u ↦ 2 * ρ u ^ 3 / (ρ u ^ 2 + m)) = fun u ↦ a * ρ u ^ 3 + b - G (ρ u) :=
      funext fun u ↦ hG_eq (ρ u) (Convex.radialFun_nonneg _ _)
    have hsub_int : ∫ u, (a * ρ u ^ 3 + b - G (ρ u)) ∂σ =
        (∫ u, (a * ρ u ^ 3 + b) ∂σ) - ∫ u, G (ρ u) ∂σ := by
      change ∫ u, ((fun w ↦ a * ρ w ^ 3 + b) u - (fun w ↦ G (ρ w)) u) ∂σ = _
      exact integral_sub (hint_aρ.add hint_b) hint_G
    rw [hpt, hsub_int, hadd]
  have hvol_sph : 3 * volume.real (K : Set E3) = ∫ u, ρ u ^ 3 ∂σ := by
    have hv := Convex.volume_real_starBody_eq_one_div_mul_integral_radialFun_pow (n := 3)
      K.isCompact hstar
    rw [hv]
    ring
  have hbl := ConvexBody.two_mul_volume_real_eq_of_hasConstantWidth hw
  rw [hrewrite, ← hvol_sph] at hflux
  rw [div_le_iff₀ ha]
  linarith

/-! ### Tangent-Majorant Profile `\eqref{eq:abG}` Helpers -/

/-- Algebraic rearrangement `2 v^3 / (v^2 + m) = a v^3 + b - G(v)`. -/
theorem two_mul_cube_div_sq_add_eq_tangentGap (m s v : ℝ) :
    2 * v ^ 3 / (v ^ 2 + m) =
      tangentA m s * v ^ 3 + tangentB m s - tangentGap m s v := by
  rw [tangentGap_def]; ring

/-- Continuity of `tangentGap m s` on `[0, ∞)` whenever `0 < m`. -/
theorem continuousOn_tangentGap {m : ℝ} (hm : 0 < m) (s : ℝ) :
    ContinuousOn (tangentGap m s) (Set.Ici 0) := by
  have heq : tangentGap m s = fun v ↦
      tangentA m s * v ^ 3 + tangentB m s - 2 * v ^ 3 / (v ^ 2 + m) :=
    funext (tangentGap_def m s)
  rw [heq]
  exact (((continuous_const.mul (continuous_pow 3)).add continuous_const).sub
    ((continuous_const.mul (continuous_pow 3)).div ((continuous_pow 2).add continuous_const)
      (fun v ↦ (by positivity : 0 < v ^ 2 + m).ne'))).continuousOn

/-! ### Closed-Form Contact Lower Profile and Antipodal Upper Profile -/

private lemma sqrt_add_sq_sub_antitone {m t₁ t₂ : ℝ} (hm : 0 ≤ m) (ht : t₁ ≤ t₂) :
    Real.sqrt (m + t₂ ^ 2) - t₂ ≤ Real.sqrt (m + t₁ ^ 2) - t₁ := by
  have h1 : t₁ ≤ Real.sqrt (m + t₁ ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg t₁])
  have hrhs_nonneg : 0 ≤ Real.sqrt (m + t₁ ^ 2) + (t₂ - t₁) := by
    linarith [Real.sqrt_nonneg (m + t₁ ^ 2)]
  have hsq : m + t₂ ^ 2 ≤ (Real.sqrt (m + t₁ ^ 2) + (t₂ - t₁)) ^ 2 := by
    have hs := Real.sq_sqrt (by positivity : 0 ≤ m + t₁ ^ 2); nlinarith
  linarith [Real.sqrt_le_iff.mpr ⟨hrhs_nonneg, hsq⟩]

private lemma alphaMid_sq_add_gammaMid_sq {R : ℝ} (hR : 1 / 2 ≤ R) :
    alphaMid R ^ 2 + gammaMid R ^ 2 = R ^ 2 := by
  have hR_pos : 0 < R := by linarith
  have hsub : 0 ≤ R ^ 2 - alphaMid R ^ 2 := by
    rw [alphaMid_def]
    have heq : R ^ 2 - ((1 - 2 * R ^ 2) / (2 * R)) ^ 2 = (4 * R ^ 2 - 1) / (4 * R ^ 2) := by
      field_simp [hR_pos.ne']; ring
    rw [heq]; exact div_nonneg (by nlinarith) (by positivity)
  rw [gammaMid_def, gammaSqMid_def, Real.sq_sqrt hsub]; ring

private lemma gammaMid_pos {R : ℝ} (hR : 1 / 2 < R) : 0 < gammaMid R := by
  have hR_pos : 0 < R := by linarith
  rw [gammaMid_def, gammaSqMid_def, alphaMid_def]
  refine Real.sqrt_pos.mpr ?_
  have heq : R ^ 2 - ((1 - 2 * R ^ 2) / (2 * R)) ^ 2 = (4 * R ^ 2 - 1) / (4 * R ^ 2) := by
    field_simp [hR_pos.ne']; ring
  rw [heq]; exact div_pos (by nlinarith) (by positivity)

/-- Evaluation `lProfile R 0 = R` for `R ≥ 1 / 2`. -/
theorem lProfile_at_zero {R : ℝ} (hR : 1 / 2 ≤ R) :
    lProfile R 0 = R := by
  have hR_pos : 0 < R := by linarith
  rw [lProfile_def, mMid_def, aProfile_def, Real.cos_zero, Real.sin_zero,
    mul_one, mul_zero, add_zero, alphaMid_def]
  have hrad : 1 - R ^ 2 + ((1 - 2 * R ^ 2) / (2 * R)) ^ 2 = (1 / (2 * R)) ^ 2 := by
    field_simp [hR_pos.ne']
    ring
  rw [hrad, Real.sqrt_sq (by positivity)]
  field_simp [hR_pos.ne']
  ring

/-- Equivalence `lProfile R θ ≤ R ↔ alphaMid R ≤ aProfile R θ` for `1 / 2 ≤ R < 1`. -/
theorem lProfile_le_iff_alpha_le {R θ : ℝ} (hR : 1 / 2 ≤ R) (hRm : R < 1) :
    lProfile R θ ≤ R ↔ alphaMid R ≤ aProfile R θ := by
  have hR_pos : 0 < R := by linarith
  have hm_pos : 0 < 1 - R ^ 2 := by nlinarith
  rw [lProfile_def, mMid_def]
  constructor
  · intro hL
    have hsqrt_pos : 0 < Real.sqrt (1 - R ^ 2 + aProfile R θ ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hRA_pos : 0 < R + aProfile R θ := by linarith
    have hsq : 1 - R ^ 2 + aProfile R θ ^ 2 ≤ (R + aProfile R θ) ^ 2 := by
      have hs := Real.sq_sqrt (by positivity : 0 ≤ 1 - R ^ 2 + aProfile R θ ^ 2)
      nlinarith
    rw [alphaMid_def, div_le_iff₀ (by positivity)]
    nlinarith
  · intro hA
    have hmono := sqrt_add_sq_sub_antitone hm_pos.le hA
    have h0 := lProfile_at_zero hR
    rw [lProfile_def, mMid_def, aProfile_def, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero, add_zero] at h0
    linarith

private lemma deriv_nonneg_on_Icc_of_endpoint {R θ₀ : ℝ} (hR : 1 / 2 < R)
    (hθ0 : 0 ≤ θ₀) (hθpi : θ₀ ≤ Real.pi)
    (hinc : 0 ≤ gammaMid R * Real.cos θ₀ - alphaMid R * Real.sin θ₀)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 θ₀) :
    0 ≤ gammaMid R * Real.cos θ - alphaMid R * Real.sin θ := by
  have hγ : 0 < gammaMid R := gammaMid_pos hR
  by_cases hsin0 : Real.sin θ₀ = 0
  · have hcos_ne : Real.cos θ₀ ≠ -1 := fun hcos ↦ by rw [hcos, hsin0] at hinc; linarith
    have hsq := Real.sin_sq_add_cos_sq θ₀
    rw [hsin0] at hsq
    have hcos1 : Real.cos θ₀ = 1 := by
      rcases mul_eq_zero.mp (show (Real.cos θ₀ - 1) * (Real.cos θ₀ + 1) = 0 by linarith)
        with h | h
      · linarith
      · exact absurd (by linarith) hcos_ne
    have hθ₀0 : θ₀ = 0 := Real.strictAntiOn_cos.injOn ⟨hθ0, hθpi⟩
      ⟨le_rfl, Real.pi_pos.le⟩ (by simpa using hcos1)
    have hθ_eq : θ = 0 := le_antisymm (hθ.2.trans hθ₀0.le) hθ.1
    rw [hθ_eq, Real.cos_zero, Real.sin_zero]
    linarith
  · have hsin_pos : 0 < Real.sin θ₀ :=
      lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi) (Ne.symm hsin0)
    have hsin_θ : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hθpi)
    have hsin_diff : 0 ≤ Real.sin (θ₀ - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2]) (by linarith [hθ.1])
    have hid : Real.sin θ₀ * (gammaMid R * Real.cos θ - alphaMid R * Real.sin θ) =
        Real.sin θ * (gammaMid R * Real.cos θ₀ - alphaMid R * Real.sin θ₀) +
          gammaMid R * Real.sin (θ₀ - θ) := by
      rw [Real.sin_sub]
      ring
    nlinarith

/-- If `1 / 2 < R < 1`, `0 ≤ θ ≤ π`, and `0 ≤ γ cos θ - α sin θ`, then
`lProfile R θ ≤ R`. -/
theorem lProfile_le_of_deriv_nonneg {R θ : ℝ} (hR_low : 1 / 2 < R) (hR_high : R < 1)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    (hinc : 0 ≤ gammaMid R * Real.cos θ - alphaMid R * Real.sin θ) :
    lProfile R θ ≤ R := by
  have hγ : 0 < gammaMid R := gammaMid_pos hR_low
  have hcos_gt : Real.cos θ ≠ -1 := by
    intro hcos
    have hsin : Real.sin θ = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hcos, hsin] at hinc
    linarith
  have h1p : 0 < 1 + Real.cos θ :=
    lt_of_le_of_ne (by linarith [Real.neg_one_le_cos θ]) (fun h ↦ hcos_gt (by linarith))
  have hid : (1 + Real.cos θ) * (aProfile R θ - alphaMid R) =
      Real.sin θ * ((gammaMid R * Real.cos θ - alphaMid R * Real.sin θ) + gammaMid R) := by
    rw [aProfile_def]
    have hsq := Real.sin_sq_add_cos_sq θ
    linear_combination alphaMid R * hsq
  have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
  have hA_ge : alphaMid R ≤ aProfile R θ := by
    have hrhs : 0 ≤ Real.sin θ *
        ((gammaMid R * Real.cos θ - alphaMid R * Real.sin θ) + gammaMid R) :=
      mul_nonneg hsin_nonneg (by linarith)
    nlinarith
  exact (lProfile_le_iff_alpha_le hR_low.le hR_high).mpr hA_ge

/-- Monotonicity of `aProfile R` on `[0, θ₀]` whenever `1 / 2 < R`, `0 ≤ θ₀ ≤ π`, and
`0 ≤ γ cos θ₀ - α sin θ₀`. -/
theorem aProfile_monoOn {R θ₀ : ℝ} (hR : 1 / 2 < R) (hθ0 : 0 ≤ θ₀) (hθpi : θ₀ ≤ Real.pi)
    (hinc : 0 ≤ gammaMid R * Real.cos θ₀ - alphaMid R * Real.sin θ₀) :
    MonotoneOn (aProfile R) (Set.Icc 0 θ₀) := by
  have hcont : Continuous (aProfile R) := by
    have heq : aProfile R = fun θ ↦ alphaMid R * Real.cos θ + gammaMid R * Real.sin θ :=
      funext (aProfile_def R)
    rw [heq]
    exact (continuous_const.mul Real.continuous_cos).add
      (continuous_const.mul Real.continuous_sin)
  have hderiv : ∀ θ, HasDerivAt (aProfile R)
      (gammaMid R * Real.cos θ - alphaMid R * Real.sin θ) θ := by
    intro θ
    refine (((Real.hasDerivAt_cos θ).const_mul (alphaMid R)).add
      ((Real.hasDerivAt_sin θ).const_mul (gammaMid R))).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (aProfile_def R t).symm) |>.congr_deriv ?_
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ₀) hcont.continuousOn
    (fun θ _ ↦ (hderiv θ).differentiableAt.differentiableWithinAt) ?_
  intro θ hθ
  rw [(hderiv θ).deriv]
  exact deriv_nonneg_on_Icc_of_endpoint hR hθ0 hθpi hinc (interior_subset hθ)

/-- Antitonicity of `lProfile R` on `[0, θ₀]` whenever `1 / 2 < R`, `R < 1`,
`0 ≤ θ₀ ≤ π`, and `0 ≤ γ cos θ₀ - α sin θ₀`. -/
theorem lProfile_antitoneOn {R θ₀ : ℝ} (hR_low : 1 / 2 < R) (hR_high : R < 1)
    (hθ0 : 0 ≤ θ₀) (hθpi : θ₀ ≤ Real.pi)
    (hinc : 0 ≤ gammaMid R * Real.cos θ₀ - alphaMid R * Real.sin θ₀) :
    AntitoneOn (lProfile R) (Set.Icc 0 θ₀) := by
  have hA := aProfile_monoOn hR_low hθ0 hθpi hinc
  have hm : 0 ≤ 1 - R ^ 2 := by nlinarith
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  rw [lProfile_def, lProfile_def, mMid_def]
  exact sqrt_add_sq_sub_antitone hm (hA hθ₁ hθ₂ hle)

/-- Monotonicity of `uProfile R` on `[0, π]` for `0 ≤ R ≤ 1`. -/
theorem uProfile_monoOn {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    MonotoneOn (uProfile R) (Set.Icc 0 Real.pi) := by
  have hm : 0 ≤ 1 - R ^ 2 := by nlinarith
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  have hcos : Real.cos θ₂ ≤ Real.cos θ₁ := Real.strictAntiOn_cos.antitoneOn hθ₁ hθ₂ hle
  have hRcos : R * Real.cos θ₂ ≤ R * Real.cos θ₁ := mul_le_mul_of_nonneg_left hcos hR0
  have hid (θ : ℝ) : 1 - R ^ 2 * Real.sin θ ^ 2 = (1 - R ^ 2) + (R * Real.cos θ) ^ 2 := by
    have hsq := Real.sin_sq_add_cos_sq θ
    linear_combination -R ^ 2 * hsq
  rw [uProfile_def, uProfile_def, hid θ₁, hid θ₂]
  exact sqrt_add_sq_sub_antitone hm hRcos

private lemma exists_unit_orthogonal (u : S2) :
    ∃ w : E3, ‖w‖ = 1 ∧ ⟪(u : E3), w⟫ = 0 := by
  have hu_ne : (u : E3) ≠ 0 := ne_zero_of_mem_unit_sphere u
  have hfin := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : E3))
  rw [finrank_euclideanSpace_fin, finrank_span_singleton hu_ne] at hfin
  have hpos : 0 < Module.finrank ℝ (ℝ ∙ (u : E3))ᗮ := by omega
  have : Nontrivial (ℝ ∙ (u : E3))ᗮ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨w₀, hw₀_orth⟩, hw₀_ne⟩ := exists_ne (0 : (ℝ ∙ (u : E3))ᗮ)
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr fun h ↦ hw₀_ne (Subtype.ext h)
  refine ⟨‖w₀‖⁻¹ • w₀, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw₀_pos.le), inv_mul_cancel₀ hw₀_pos.ne']
  · rw [real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw₀_orth, mul_zero]

private lemma exists_sphere_decomp {u v : S2} {θ : ℝ}
    (huv : ⟪(u : E3), (v : E3)⟫ = Real.cos θ) :
    ∃ w : E3, ‖w‖ = 1 ∧ ⟪(u : E3), w⟫ = 0 ∧
      (v : E3) = Real.cos θ • (u : E3) + Real.sin θ • w := by
  have hu : ‖(u : E3)‖ = 1 := norm_eq_of_mem_sphere u
  have hv : ‖(v : E3)‖ = 1 := norm_eq_of_mem_sphere v
  have huv' : ⟪(v : E3), (u : E3)⟫ = Real.cos θ := (real_inner_comm _ _).trans huv
  by_cases hsin : Real.sin θ = 0
  · obtain ⟨w, hw_norm, hw_orth⟩ := exists_unit_orthogonal u
    have hsq : ‖(v : E3) - Real.cos θ • (u : E3)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, hv, huv']
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [hsin] at hsc
      rw [mul_one, sq_abs]
      nlinarith
    have heq : (v : E3) = Real.cos θ • (u : E3) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    refine ⟨w, hw_norm, hw_orth, ?_⟩
    rw [heq, hsin, zero_smul, add_zero]
  · set w : E3 := (Real.sin θ)⁻¹ • ((v : E3) - Real.cos θ • (u : E3))
    have hw_orth : ⟪(u : E3), w⟫ = 0 := by
      simp only [w, real_inner_smul_right, inner_sub_right, huv, real_inner_self_eq_norm_sq, hu]
      ring
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, hv, huv', mul_one, sq_abs]
      have hsc := Real.sin_sq_add_cos_sq θ
      have hnum : (1 : ℝ) ^ 2 - 2 * (Real.cos θ * Real.cos θ) + Real.cos θ ^ 2 =
          Real.sin θ ^ 2 := by linarith
      rw [hnum]
      field_simp [hsin]
    refine ⟨w, by nlinarith [norm_nonneg w], hw_orth, ?_⟩
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ hsin, one_smul, add_sub_cancel]

private lemma norm_smul_sub_smul_sq {u w : E3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : ⟪u, w⟫ = 0) (a b : ℝ) :
    ‖a • u - b • w‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, hw,
    real_inner_smul_left, real_inner_smul_right, huw, mul_zero, mul_zero, mul_zero, sub_zero,
    mul_one, mul_one, sq_abs, sq_abs]

/-- **Contact lower profile (`\eqref{eq:positive-profile}`)**: if `K ⊆ ℝ³` has constant width `1`,
`K ⊆ closedBall 0 R` (`1 / 2 ≤ R < 1`), `R u ∈ K`, `0 ≤ θ ≤ π`, `⟪u, v⟫ = cos θ`,
`0 ≤ γ cos θ - α sin θ`, and `lProfile R θ ≤ R`, then `lProfile R θ ≤ ρ_K(v)`. -/
theorem lProfile_le_radialFun
    {K : ConvexBody E3} (hw : K.HasConstantWidth 1) {R : ℝ}
    (hsub : (K : Set E3) ⊆ Metric.closedBall 0 R)
    (hR_low : 1 / 2 ≤ R) (hR_high : R < 1)
    {u v : S2} (hu : R • (u : E3) ∈ (K : Set E3))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    (huv : ⟪(u : E3), (v : E3)⟫ = Real.cos θ)
    (hinc : 0 ≤ gammaMid R * Real.cos θ - alphaMid R * Real.sin θ)
    (hL : lProfile R θ ≤ R) :
    lProfile R θ ≤ Convex.radialFun (K : Set E3) (v : E3) := by
  rcases hR_low.eq_or_lt with rfl | hR_gt
  · have hα : alphaMid (1 / 2) = 1 / 2 := by rw [alphaMid_def]; norm_num
    have hγ : gammaMid (1 / 2) = 0 := by rw [gammaMid_def, gammaSqMid_def, hα]; norm_num
    rw [hα, hγ, zero_mul, zero_sub] at hinc
    have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
    have hsin0 : Real.sin θ = 0 := by linarith
    have hcos_ne : Real.cos θ ≠ -1 := fun hcos ↦ by
      rw [lProfile_def, mMid_def, aProfile_def, hα, hγ, hcos, hsin0] at hL
      norm_num at hL
    have hcos1 : Real.cos θ = 1 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [hsin0] at hsc
      rcases mul_eq_zero.mp (show (Real.cos θ - 1) * (Real.cos θ + 1) = 0 by linarith)
        with h | h
      · linarith
      · exact absurd (by linarith) hcos_ne
    have hvu : (v : E3) = (u : E3) := by
      have hsq : ‖(v : E3) - (u : E3)‖ ^ 2 = 0 := by
        have huv' : ⟪(v : E3), (u : E3)⟫ = Real.cos θ := (real_inner_comm _ _).trans huv
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere u, huv', hcos1]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hL_eq : lProfile (1 / 2) θ = 1 / 2 := by
      rw [lProfile_def, mMid_def, aProfile_def, hα, hγ, hcos1, hsin0]
      norm_num
    rw [hL_eq, hvu]
    exact le_csSup (Convex.bddAbove_radialSet K.isCompact (ne_zero_of_mem_unit_sphere u))
      ⟨by norm_num, hu⟩
  · have hR_pos : 0 < R := by linarith
    have hγ_pos : 0 < gammaMid R := gammaMid_pos hR_gt
    have hm_pos : 0 < 1 - R ^ 2 := by nlinarith
    have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
    set α := alphaMid R
    set γ := gammaMid R
    set A := aProfile R θ
    set L := lProfile R θ
    have hαγ : α ^ 2 + γ ^ 2 = R ^ 2 := alphaMid_sq_add_gammaMid_sq hR_gt.le
    have hL_eq_sqrt : L = Real.sqrt (1 - R ^ 2 + A ^ 2) - A := by
      simp only [L, lProfile_def, mMid_def, A]
    have hL_pos : 0 < L := by
      rw [hL_eq_sqrt]
      linarith [Real.lt_sqrt_of_sq_lt (by linarith : A ^ 2 < 1 - R ^ 2 + A ^ 2)]
    have hL_sq : L ^ 2 + 2 * L * A = 1 - R ^ 2 := by
      have hLA : L + A = Real.sqrt (1 - R ^ 2 + A ^ 2) := by
        rw [hL_eq_sqrt]
        ring
      have hsq : (L + A) ^ 2 = 1 - R ^ 2 + A ^ 2 := by
        rw [hLA, Real.sq_sqrt (by positivity)]
      linarith
    obtain ⟨w, hw_norm, hw_orth, hv_eq⟩ := exists_sphere_decomp huv
    set y₀ : E3 := (-α) • (u : E3) - γ • w
    set x : E3 := L • (v : E3)
    have hu_norm : ‖(u : E3)‖ = 1 := norm_eq_of_mem_sphere u
    have hy₀_sq : ‖y₀‖ ^ 2 = R ^ 2 := by
      dsimp only [y₀]
      rw [norm_smul_sub_smul_sq hu_norm hw_norm hw_orth (-α) γ]
      linarith
    have hy₀u_sq : ‖y₀ - R • (u : E3)‖ ^ 2 = 1 := by
      have heq : y₀ - R • (u : E3) = (-(α + R)) • (u : E3) - γ • w := by
        dsimp only [y₀]; rw [neg_smul, neg_smul, add_smul]; abel
      rw [heq, norm_smul_sub_smul_sq hu_norm hw_norm hw_orth (-(α + R)) γ]
      have hαR : 2 * R * α = 1 - 2 * R ^ 2 := by
        simp only [α, alphaMid_def]; field_simp [hR_pos.ne']
      linarith
    have hy₀x_sq : ‖y₀ - x‖ ^ 2 = 1 := by
      have heq : y₀ - x = (-(α + L * Real.cos θ)) • (u : E3) - (γ + L * Real.sin θ) • w := by
        dsimp only [y₀, x]
        rw [hv_eq, smul_add, smul_smul, smul_smul, neg_smul, neg_smul, add_smul, add_smul]
        abel
      rw [heq, norm_smul_sub_smul_sq hu_norm hw_norm hw_orth (-(α + L * Real.cos θ))
        (γ + L * Real.sin θ)]
      have hA_eq : A = α * Real.cos θ + γ * Real.sin θ := aProfile_def R θ
      have hsc := Real.sin_sq_add_cos_sq θ
      calc (-(α + L * Real.cos θ)) ^ 2 + (γ + L * Real.sin θ) ^ 2
          = (α ^ 2 + γ ^ 2) + 2 * L * (α * Real.cos θ + γ * Real.sin θ) +
              L ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = R ^ 2 + 2 * L * A + L ^ 2 := by rw [hαγ, hA_eq, hsc, mul_one]
        _ = 1 := by linarith
    set μ : ℝ := (L / R) * (Real.cos θ - (α / γ) * Real.sin θ)
    set lam : ℝ := 1 - (L / R) * Real.cos θ + (L * Real.sin θ / γ) * (1 + α / R)
    have hμ_nonneg : 0 ≤ μ := by
      have hinc' : 0 ≤ γ * Real.cos θ - α * Real.sin θ := by simpa [α, γ] using hinc
      have hcos_ge : 0 ≤ Real.cos θ - (α / γ) * Real.sin θ := by
        have hcos_eq : Real.cos θ - (α / γ) * Real.sin θ =
            (γ * Real.cos θ - α * Real.sin θ) / γ := by
          field_simp [hγ_pos.ne']
        rw [hcos_eq]
        exact div_nonneg hinc' hγ_pos.le
      exact mul_nonneg (div_nonneg hL_pos.le hR_pos.le) hcos_ge
    have hlam_add_μ : lam + μ = 1 + L * Real.sin θ / γ := by
      dsimp only [lam, μ]
      field_simp [hR_pos.ne', hγ_pos.ne']
      ring
    have hge1 : 1 ≤ lam + μ := by
      rw [hlam_add_μ]
      linarith [div_nonneg (mul_nonneg hL_pos.le hsin_nonneg) hγ_pos.le]
    have hlam_nonneg : 0 ≤ lam := by
      have h1 : (L / R) * Real.cos θ ≤ 1 := calc
        (L / R) * Real.cos θ ≤ (L / R) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (div_nonneg hL_pos.le hR_pos.le)
        _ = L / R := mul_one _
        _ ≤ 1 := (div_le_one hR_pos).mpr hL
      have h1α : 0 < 1 + α / R := by
        have heq : 1 + α / R = 1 / (2 * R ^ 2) := by
          simp only [α, alphaMid_def]; field_simp [hR_pos.ne']; ring
        rw [heq]; positivity
      have h2 : 0 ≤ (L * Real.sin θ / γ) * (1 + α / R) :=
        mul_nonneg (div_nonneg (mul_nonneg hL_pos.le hsin_nonneg) hγ_pos.le) h1α.le
      dsimp only [lam]
      linarith
    have hcomb : y₀ - x = lam • y₀ + μ • (y₀ - R • (u : E3)) := by
      have hc1 : α + L * Real.cos θ = α * (lam + μ) + μ * R := by
        rw [hlam_add_μ]; dsimp only [μ]; field_simp [hR_pos.ne', hγ_pos.ne']; ring
      have hc2 : γ + L * Real.sin θ = γ * (lam + μ) := by
        rw [hlam_add_μ]; field_simp [hγ_pos.ne']
      calc y₀ - x = (-(α + L * Real.cos θ)) • (u : E3) - (γ + L * Real.sin θ) • w := by
            dsimp only [y₀, x]
            rw [hv_eq, smul_add, smul_smul, smul_smul, neg_smul, neg_smul, add_smul, add_smul]
            abel
        _ = (-(α * (lam + μ) + μ * R)) • (u : E3) - (γ * (lam + μ)) • w := by rw [hc1, hc2]
        _ = lam • y₀ + μ • (y₀ - R • (u : E3)) := by dsimp only [y₀]; module
    have hx_mem : x ∈ (K : Set E3) := by
      refine (hw.mem_iff_forall_dist_le x).mpr fun y hy ↦ ?_
      set z : E3 := y - y₀
      have hz1 : ‖z‖ ^ 2 + 2 * ⟪z, y₀⟫ ≤ 0 := by
        have hy_norm : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hsub hy)
        have hsq : ‖z + y₀‖ ^ 2 ≤ ‖y₀‖ ^ 2 := by
          rw [show z + y₀ = y by simp [z], hy₀_sq]
          exact pow_le_pow_left₀ (norm_nonneg y) hy_norm 2
        rw [norm_add_sq_real] at hsq
        linarith
      have hz2 : ‖z‖ ^ 2 + 2 * ⟪z, y₀ - R • (u : E3)⟫ ≤ 0 := by
        have hdist : dist y (R • (u : E3)) ≤ 1 := calc
          dist y (R • (u : E3)) ≤ Metric.diam (K : Set E3) :=
            Metric.dist_le_diam_of_mem K.isBounded hy hu
          _ = 1 := hw.diam_coe
        rw [dist_eq_norm] at hdist
        have hsq : ‖z + (y₀ - R • (u : E3))‖ ^ 2 ≤ ‖y₀ - R • (u : E3)‖ ^ 2 := by
          rw [show z + (y₀ - R • (u : E3)) = y - R • (u : E3) by simp [z], hy₀u_sq]
          simpa using pow_le_pow_left₀ (norm_nonneg _) hdist 2
        rw [norm_add_sq_real] at hsq
        linarith
      have hcomb_ineq : (lam + μ) * ‖z‖ ^ 2 + 2 * ⟪z, y₀ - x⟫ ≤ 0 := by
        rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        nlinarith
      have hzx : ‖z‖ ^ 2 + 2 * ⟪z, y₀ - x⟫ ≤ 0 := by
        nlinarith [sq_nonneg ‖z‖]
      have hxy_sq : ‖x - y‖ ^ 2 ≤ 1 := by
        rw [norm_sub_rev, show y - x = z + (y₀ - x) by simp [z], norm_add_sq_real, hy₀x_sq]
        linarith
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (x - y)]
    exact le_csSup (Convex.bddAbove_radialSet K.isCompact (ne_zero_of_mem_unit_sphere v))
      ⟨hL_pos.le, hx_mem⟩

/-- Variant of `lProfile_le_radialFun` for `1 / 2 < R < 1` where `lProfile R θ ≤ R` is derived
automatically from `0 ≤ γ cos θ - α sin θ`. -/
theorem lProfile_le_radialFun_of_half_lt
    {K : ConvexBody E3} (hw : K.HasConstantWidth 1) {R : ℝ}
    (hsub : (K : Set E3) ⊆ Metric.closedBall 0 R) (hR_low : 1 / 2 < R) (hR_high : R < 1)
    {u v : S2} (hu : R • (u : E3) ∈ (K : Set E3))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    (huv : ⟪(u : E3), (v : E3)⟫ = Real.cos θ)
    (hinc : 0 ≤ gammaMid R * Real.cos θ - alphaMid R * Real.sin θ) :
    lProfile R θ ≤ Convex.radialFun (K : Set E3) (v : E3) :=
  lProfile_le_radialFun hw hsub hR_low.le hR_high hu hθ0 hθpi huv hinc
    (lProfile_le_of_deriv_nonneg hR_low hR_high hθ0 hθpi hinc)

/-- **Antipodal upper profile (`\eqref{eq:negative-profile}`)**: if `K ⊆ ℝ³` has constant width
`1`, `K ⊆ closedBall 0 R` (`R < 1`), `R u ∈ K`, and `⟪-u, v⟫ = cos θ`, then
`ρ_K(v) ≤ uProfile R θ`. -/
theorem radialFun_le_uProfile
    {K : ConvexBody E3} (hw : K.HasConstantWidth 1) {R : ℝ}
    (hsub : (K : Set E3) ⊆ Metric.closedBall 0 R) (hR_high : R < 1)
    {u v : S2} (hu : R • (u : E3) ∈ (K : Set E3)) {θ : ℝ}
    (huv : ⟪-(u : E3), (v : E3)⟫ = Real.cos θ) :
    Convex.radialFun (K : Set E3) (v : E3) ≤ uProfile R θ := by
  rw [uProfile_def]
  have h0K : (0 : E3) ∈ (K : Set E3) :=
    interior_subset (hw.zero_mem_interior_of_subset_closedBall hsub hR_high)
  set r := Convex.radialFun (K : Set E3) (v : E3)
  have hrv : r • (v : E3) ∈ (K : Set E3) :=
    Convex.radialFun_smul_mem K.isCompact h0K (ne_zero_of_mem_unit_sphere v)
  have hdist : dist (r • (v : E3)) (R • (u : E3)) ≤ 1 := by
    calc dist (r • (v : E3)) (R • (u : E3)) ≤ Metric.diam (K : Set E3) :=
          Metric.dist_le_diam_of_mem K.isBounded hrv hu
      _ = 1 := hw.diam_coe
  rw [dist_eq_norm] at hdist
  have hsq : ‖r • (v : E3) - R • (u : E3)‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have huv' : ⟪(v : E3), (u : E3)⟫ = -Real.cos θ := by
    rw [inner_neg_left, real_inner_comm] at huv
    linarith
  have hr_nonneg : 0 ≤ r := Convex.radialFun_nonneg _ _
  have hR_nonneg : 0 ≤ R := by linarith [half_le_of_hasConstantWidth_one_subset hw hsub]
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hr_nonneg,
    Real.norm_of_nonneg hR_nonneg, norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere u,
    real_inner_smul_left, real_inner_smul_right, huv'] at hsq
  have hsc := Real.sin_sq_add_cos_sq θ
  have hsq2 : (r + R * Real.cos θ) ^ 2 ≤ 1 - R ^ 2 * Real.sin θ ^ 2 := by
    linear_combination hsq + R ^ 2 * hsc
  linarith [Real.le_sqrt_of_sq_le hsq2]

end Papers.arxiv_2610_13964
