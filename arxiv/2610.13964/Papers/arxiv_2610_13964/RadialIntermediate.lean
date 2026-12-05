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

public import PaperLib.Geometry.Convex.ConstantWidth.Basic
public import PaperLib.Geometry.Sphere.Cap
public import Papers.arxiv_2610_13964.Constants
public import Papers.arxiv_2610_13964.RadialCapCalculus
public import Papers.arxiv_2610_13964.RadialTransport

import PaperLib.Geometry.Convex.RadialArea
import PaperLib.Geometry.Convex.Tomography.SupportHessianCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Small and Intermediate Circumradius Bounds (`arXiv:2610.13964`)

Formalization of Sections 6.1, 6.2, and 6.5 (lines 572--707 and 949--967) of
*A 0.41275 lower bound for the three-dimensional Blaschke--Lebesgue problem* by Yunjiang Jiang
(`Blaschke_Lebesgue_ANALYTIC_FINAL.tex`).

## Main declarations

- **Centering helper**:
  `Papers.«arxiv-2610.13964».translateBody`,
  `Papers.«arxiv-2610.13964».hasConstantWidth_translateBody`,
  `Papers.«arxiv-2610.13964».volume_real_translateBody`.
- **Contact separation & `\eqref{eq:sep-factor}`**:
  `Papers.«arxiv-2610.13964».etaMid`, `Papers.«arxiv-2610.13964».tSepMid`,
  `Papers.«arxiv-2610.13964».cSepSqMid`,
  `Papers.«arxiv-2610.13964».cSepMid`, `Papers.«arxiv-2610.13964».q1Sep`,
  `Papers.«arxiv-2610.13964».q2Sep`,
  `Papers.«arxiv-2610.13964».cMinus_sq_sub_cSepSqMid`,
  `Papers.«arxiv-2610.13964».cSepMid_lt_cMinus`,
  `Papers.«arxiv-2610.13964».cSepMid_lt_cos_thetaPlus`,
  `Papers.«arxiv-2610.13964».hyra_contact_inner_le_tSepMid`.
- **Zonal spherical-cap integral on `S²`**:
  `Papers.«arxiv-2610.13964».setIntegral_openSphericalCap_comp_arccos`.
- **Small and intermediate circumradius volume lower bounds**:
  `Papers.«arxiv-2610.13964».volume_gt_target_of_circumradius_le_ROne`,
  `Papers.«arxiv-2610.13964».volume_gt_target_of_ROne_le_circumradius_le_RZero`,
  `Papers.«arxiv-2610.13964».volume_gt_target_of_circumradius_le_RZero`.

## Source correspondence

- Section 6.1 (`\eqref{eq:small-analytic}`, lines 572--586):
  `volume_gt_target_of_circumradius_le_ROne`.
- Section 6.2 (`\eqref{eq:cminus}`, `\eqref{eq:sep-factor}`, lines 651--707):
  `etaMid`, `tSepMid`, `cSepSqMid`, `cSepMid`, `q1Sep`, `q2Sep`,
  `cMinus_sq_sub_cSepSqMid`, `cSepMid_lt_cMinus`, `cSepMid_lt_cos_thetaPlus`,
  `hyra_contact_inner_le_tSepMid`, `setIntegral_openSphericalCap_comp_arccos`.
- Section 6.5 (`\eqref{eq:intermediate-final}`, lines 949--967):
  `volume_gt_target_of_ROne_le_circumradius_le_RZero`,
  `volume_gt_target_of_circumradius_le_RZero`.
-/

@[expose] public section

namespace Papers.arxiv_2610_13964

open Filter MeasureTheory Set
open scoped ENNReal Interval RealInnerProductSpace Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### 1. Translation Centering for Convex Bodies of Constant Width -/

/-- Translate of a convex body `K` in `ℝ³` by a vector `v`. -/
def translateBody (v : E3) (K : ConvexBody E3) : ConvexBody E3 where
  carrier := (fun x : E3 ↦ v + x) '' (K : Set E3)
  convex' := K.convex.translate v
  isCompact' := K.isCompact.image (continuous_const.add continuous_id)
  nonempty' := K.nonempty.image _

/-- Definitional unfolding of `translateBody`. -/
theorem translateBody_def (v : E3) (K : ConvexBody E3) :
    (translateBody v K : Set E3) = (fun x : E3 ↦ v + x) '' (K : Set E3) := rfl

/-- Membership characterization for `translateBody`. -/
@[simp, grind =]
theorem mem_translateBody {v : E3} {K : ConvexBody E3} {x : E3} :
    x ∈ translateBody v K ↔ x - v ∈ K := by
  change x ∈ (fun y : E3 ↦ v + y) '' (K : Set E3) ↔ x - v ∈ (K : Set E3)
  rw [mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, add_sub_cancel_left],
    fun h ↦ ⟨x - v, h, by abel⟩⟩

/-- Translating a convex body preserves `HasConstantWidth`. -/
theorem hasConstantWidth_translateBody {v : E3} {K : ConvexBody E3} {w : ℝ}
    (hw : K.HasConstantWidth w) : (translateBody v K).HasConstantWidth w := by
  rw [ConvexBody.hasConstantWidth_iff]
  intro f hf
  have hsup : ∀ g : StrongDual ℝ E3, (translateBody v K).supportFun g = K.supportFun g + g v := by
    intro g
    refine le_antisymm ((ConvexBody.supportFun_le_iff).mpr fun x hx ↦ ?_) ?_
    · have hxg : g (x - v) ≤ K.supportFun g := K.apply_le_supportFun g (mem_translateBody.mp hx)
      have hge : g x = g (x - v) + g v := by
        rw [← map_add, sub_add_cancel]
      linarith
    · obtain ⟨x₀, hx₀⟩ := K.exists_mem_supportFace g
      obtain ⟨hx₀_mem, hx₀_eq⟩ := (K.mem_supportFace).mp hx₀
      have hmem : v + x₀ ∈ translateBody v K := mem_translateBody.mpr (by simpa using hx₀_mem)
      have hle := (translateBody v K).apply_le_supportFun g hmem
      rw [map_add] at hle
      linarith
  rw [ConvexBody.width_def, hsup f, hsup (-f), neg_apply]
  have hKw := (ConvexBody.hasConstantWidth_iff.mp hw) f hf
  rw [ConvexBody.width_def] at hKw
  linarith

/-- Translation preserves Lebesgue volume `volume.real`. -/
theorem volume_real_translateBody (v : E3) (K : ConvexBody E3) :
    volume.real (translateBody v K : Set E3) = volume.real (K : Set E3) := by
  have hpre : (translateBody v K : Set E3) = (fun x : E3 ↦ x + (-v)) ⁻¹' (K : Set E3) := by
    ext x
    simp [mem_translateBody, sub_eq_add_neg]
  rw [hpre, Measure.real_def,
    (measurePreserving_add_right volume (-v)).measure_preimage
      K.isCompact.isClosed.measurableSet.nullMeasurableSet,
    ← Measure.real_def]

/-! ### 2. Small-Circumradius Lower Bound (`\eqref{eq:small-analytic}`) -/

private lemma one_half_le_circumradius_of_hasConstantWidth {K : ConvexBody E3}
    (hw : K.HasConstantWidth 1) (c : E3) :
    1 / 2 ≤ Metric.circumradius (K : Set E3) c := by
  simpa using hw.half_le_circumradius c

/-- **Small-circumradius volume lower bound (`\eqref{eq:small-analytic}`)**: every convex body
`K ⊆ ℝ³` of constant width `1` with minimal circumradius `R ≤ ROne` (`0.604`) satisfies
`1651 / 4000 < volume.real K`. -/
theorem volume_gt_target_of_circumradius_le_ROne
    {K : ConvexBody E3} (hw : K.HasConstantWidth 1)
    (hR : Metric.circumradius (K : Set E3)
      (Metric.circumcenter K.nonempty K.isCompact.isBounded) ≤ ROne) :
    (1651 / 4000 : ℝ) < volume.real (K : Set E3) := by
  set c := Metric.circumcenter K.nonempty K.isCompact.isBounded
  set R := Metric.circumradius (K : Set E3) c
  let K' := translateBody (-c) K
  have hw' : K'.HasConstantWidth 1 := hasConstantWidth_translateBody hw
  have hsub' : (K' : Set E3) ⊆ Metric.closedBall 0 R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx' : x - (-c) ∈ (K : Set E3) := mem_translateBody.mp hx
    rw [show x = (x - (-c)) - c by abel]
    rw [← dist_eq_norm, dist_comm]
    exact Metric.dist_le_circumradius K.isBounded hx' c
  have hR_low : 1 / 2 ≤ R := one_half_le_circumradius_of_hasConstantWidth hw c
  have hR_lt : R < 1 := lt_of_le_of_lt hR (by rw [ROne_def]; norm_num)
  have hm_le : mOne ≤ 1 - R ^ 2 := by
    rw [mOne_def]
    nlinarith [show 0 ≤ R by linarith]
  have htr := radial_transport_inequality hw' hsub' hR_lt mOne_pos hm_le
    smallRadius_denom_pos (continuousOn_tangentGap mOne_pos sOne)
    (fun v _ ↦ two_mul_cube_div_sq_add_eq_tangentGap mOne sOne v)
  have hint_nonneg :
      0 ≤ ∫ u : S2, tangentGap mOne sOne (Convex.radialFun (K' : Set E3) (u : E3))
        ∂(volume : Measure E3).toSphere :=
    integral_nonneg fun u ↦
      tangentGap_nonneg mOne_pos (by rw [sOne_def]; norm_num) (Convex.radialFun_nonneg _ _)
  have hdiv_le :
      (2 / 3 - 4 * tangentB mOne sOne) * Real.pi / (3 * tangentA mOne sOne - 2) ≤
        ((2 / 3 - 4 * tangentB mOne sOne) * Real.pi +
          ∫ u : S2, tangentGap mOne sOne (Convex.radialFun (K' : Set E3) (u : E3))
            ∂(volume : Measure E3).toSphere) / (3 * tangentA mOne sOne - 2) :=
    div_le_div_of_nonneg_right (by linarith) smallRadius_denom_pos.le
  rw [← volume_real_translateBody (-c) K]
  exact lt_of_lt_of_le smallRadius_tangent_lower (hdiv_le.trans htr)

/-! ### 3. Balanced Contact Separation & `\eqref{eq:sep-factor}` (`Section 6.2`) -/

/-- Auxiliary contact-angle parameter `\eta = 1 / (2 R^2) - 1`. -/
noncomputable def etaMid (R : ℝ) : ℝ := 1 / (2 * R ^ 2) - 1

/-- Definitional unfolding of `etaMid`. -/
theorem etaMid_def (R : ℝ) : etaMid R = 1 / (2 * R ^ 2) - 1 := rfl

/-- Hyra contact inner-product threshold `T = 4 \eta^2 / (1 - \eta) - 1`. -/
noncomputable def tSepMid (R : ℝ) : ℝ := 4 * etaMid R ^ 2 / (1 - etaMid R) - 1

/-- Definitional unfolding of `tSepMid`. -/
theorem tSepMid_def (R : ℝ) : tSepMid R = 4 * etaMid R ^ 2 / (1 - etaMid R) - 1 := rfl

/-- Squared cap-disjointness cosine threshold `c_{\mathrm{sep}}^2 = 2 \eta^2 / (1 - \eta)`. -/
noncomputable def cSepSqMid (R : ℝ) : ℝ := 2 * etaMid R ^ 2 / (1 - etaMid R)

/-- Definitional unfolding of `cSepSqMid`. -/
theorem cSepSqMid_def (R : ℝ) : cSepSqMid R = 2 * etaMid R ^ 2 / (1 - etaMid R) := rfl

/-- Cap-disjointness cosine threshold `c_{\mathrm{sep}} = \sqrt{2 \eta^2 / (1 - \eta)}`. -/
noncomputable def cSepMid (R : ℝ) : ℝ := Real.sqrt (cSepSqMid R)

/-- Definitional unfolding of `cSepMid`. -/
theorem cSepMid_def (R : ℝ) : cSepMid R = Real.sqrt (cSepSqMid R) := rfl

/-- First quadratic factor `Q_1(R) = 38580000 R^2 + 6362082 R - 25326041` in
`\eqref{eq:sep-factor}`. -/
noncomputable def q1Sep (R : ℝ) : ℝ := 38580000 * R ^ 2 + 6362082 * R - 25326041

/-- Definitional unfolding of `q1Sep`. -/
theorem q1Sep_def (R : ℝ) : q1Sep R = 38580000 * R ^ 2 + 6362082 * R - 25326041 := rfl

/-- Second quadratic factor `Q_2(R) = 61420000 R^2 + 5057918 R - 25326041` in
`\eqref{eq:sep-factor}`. -/
noncomputable def q2Sep (R : ℝ) : ℝ := 61420000 * R ^ 2 + 5057918 * R - 25326041

/-- Definitional unfolding of `q2Sep`. -/
theorem q2Sep_def (R : ℝ) : q2Sep R = 61420000 * R ^ 2 + 5057918 * R - 25326041 := rfl

private lemma etaMid_bounds {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    etaMid R ≤ 8449 / 22801 ∧ 0 < etaMid R ∧ etaMid R < 1 := by
  obtain ⟨⟨h1, h2⟩, _, _, _, _, _, _⟩ := mid_param_bounds hR
  have hROne_le : ROne ≤ R := hR.1
  have h2R2_lo : 2 * ROne ^ 2 ≤ 2 * R ^ 2 := by
    nlinarith [show 0 ≤ ROne by rw [ROne_def]; norm_num]
  have hinv_le : 1 / (2 * R ^ 2) ≤ 1 / (2 * ROne ^ 2) :=
    one_div_le_one_div_of_le (by rw [ROne_def]; positivity) h2R2_lo
  have hup : etaMid R ≤ 8449 / 22801 := by
    rw [etaMid_def]
    have hval : 1 / (2 * ROne ^ 2) - 1 = (8449 / 22801 : ℝ) := by
      rw [ROne_def]; norm_num
    linarith
  have h2R2_hi : 2 * R ^ 2 < 1 := by nlinarith
  have hpos : 0 < etaMid R := by
    rw [etaMid_def, sub_pos]
    exact one_lt_one_div (by positivity) h2R2_hi
  exact ⟨hup, hpos, by linarith⟩

private lemma two_mul_cSepSqMid_sub_one (R : ℝ) :
    2 * cSepSqMid R - 1 = tSepMid R := by
  rw [cSepSqMid_def, tSepMid_def]; ring

private lemma cSepSqMid_le_exact {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    cSepSqMid R ≤ 71385601 / 163619976 := by
  obtain ⟨hup, hpos, hlt⟩ := etaMid_bounds hR
  rw [cSepSqMid_def]
  have hden : (1 - (8449 / 22801 : ℝ)) ≤ 1 - etaMid R := by linarith
  have h1 : 2 * etaMid R ^ 2 ≤ 2 * (8449 / 22801 : ℝ) ^ 2 := by nlinarith
  have hdiv : 2 * etaMid R ^ 2 / (1 - etaMid R) ≤
      2 * (8449 / 22801 : ℝ) ^ 2 / (1 - 8449 / 22801) :=
    div_le_div₀ (by positivity) h1 (by norm_num) hden
  linarith [show 2 * (8449 / 22801 : ℝ) ^ 2 / (1 - 8449 / 22801) = 71385601 / 163619976 by
    norm_num]

/-- Algebraic factorization `\eqref{eq:sep-factor}` for `cMinus R ^ 2 - cSepSqMid R`. -/
theorem cMinus_sq_sub_cSepSqMid {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    cMinus R ^ 2 - cSepSqMid R =
      -(q1Sep R * q2Sep R) /
        (10 ^ 8 * R ^ 2 * (2 * R - 1) * (2 * R + 1) * (5000 * R - 571) ^ 2) := by
  obtain ⟨⟨h1, h2⟩, _, _, _, _, _, _⟩ := mid_param_bounds hR
  have hR_ne : R ≠ 0 := by linarith
  have h2R1_ne : 2 * R - 1 ≠ 0 := by linarith
  have h2Rp_ne : 2 * R + 1 ≠ 0 := by linarith
  have h5000_ne : 5000 * R - 571 ≠ 0 := by linarith
  have h4R2_ne : 4 * R ^ 2 - 1 ≠ 0 := by nlinarith
  have hcSep_eq : cSepSqMid R = 2 * (1 - 2 * R ^ 2) ^ 2 / (2 * R ^ 2 * (4 * R ^ 2 - 1)) := by
    rw [cSepSqMid_def, etaMid_def]
    have hden_ne : 1 - (1 / (2 * R ^ 2) - 1) ≠ 0 := by
      have heq : 1 - (1 / (2 * R ^ 2) - 1) = (4 * R ^ 2 - 1) / (2 * R ^ 2) := by
        field_simp [hR_ne]; ring
      rw [heq]; exact div_ne_zero h4R2_ne (by positivity)
    field_simp [hR_ne, hden_ne]; ring
  have hcMinus_eq : cMinus R = 5000 * (1 - 2 * R ^ 2 + (571 / 2500 : ℝ) * R -
      (571 / 5000) ^ 2) / (2 * (5000 * R - 571) * R) := by
    rw [cMinus_def, mMid_def, sMid_def, cMid_def]
    have hs_ne : R - 571 / 5000 ≠ 0 := by linarith
    field_simp [hR_ne, hs_ne, h5000_ne]; ring
  rw [hcMinus_eq, hcSep_eq, q1Sep_def, q2Sep_def]
  have heq4 : (4 * R ^ 2 - 1 : ℝ) = (2 * R - 1) * (2 * R + 1) := by ring
  rw [heq4]
  field_simp [hR_ne, h2R1_ne, h2Rp_ne, h5000_ne]
  ring

/-- Separation bound `cSepMid R < cMinus R` across `[ROne, RZero]`. -/
theorem cSepMid_lt_cMinus {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    cSepMid R < cMinus R := by
  obtain ⟨⟨h1, h2⟩, ⟨hs1, _⟩, ⟨hm1, _⟩, _, _, _, _⟩ := mid_param_bounds hR
  have hq1_neg : q1Sep R < 0 := by
    have hR0_le : R ≤ RZero := hR.2
    have hle : q1Sep R ≤ q1Sep RZero := by
      rw [q1Sep_def, q1Sep_def]
      nlinarith [show 0 ≤ R by linarith]
    have hq1_0 : q1Sep RZero = -(11045025711557 / 1562500 : ℝ) := by
      rw [q1Sep_def, RZero_def]; norm_num
    linarith
  have hq2_pos : 0 < q2Sep R := by
    have hROne_le : ROne ≤ R := hR.1
    have hge : q2Sep ROne ≤ q2Sep R := by
      rw [q2Sep_def, q2Sep_def]
      nlinarith [show 0 ≤ ROne by rw [ROne_def]; norm_num]
    have hq2_1 : q2Sep ROne = (16992524 / 125 : ℝ) := by
      rw [q2Sep_def, ROne_def]; norm_num
    linarith
  have hden_pos :
      0 < 10 ^ 8 * R ^ 2 * (2 * R - 1) * (2 * R + 1) * (5000 * R - 571) ^ 2 := by
    have h2R1 : 0 < 2 * R - 1 := by linarith
    have h2Rp : 0 < 2 * R + 1 := by linarith
    have h5000 : 0 < 5000 * R - 571 := by linarith
    positivity
  have hnum_pos : 0 < -(q1Sep R * q2Sep R) := by nlinarith
  have hdiff_pos : 0 < cMinus R ^ 2 - cSepSqMid R := by
    rw [cMinus_sq_sub_cSepSqMid hR]
    exact div_pos hnum_pos hden_pos
  have hcMinus_pos : 0 < cMinus R := by
    rw [cMinus_def]
    exact div_pos (by nlinarith) (by positivity)
  rw [cSepMid_def, Real.sqrt_lt' hcMinus_pos]
  linarith

private lemma aProfile_eq_R_mul_sin {R : ℝ} (hR : R ∈ Icc ROne RZero) (t : ℝ) :
    aProfile R t = R * Real.sin (Real.arcsin (alphaMid R / R) + t) := by
  obtain ⟨⟨h1, _⟩, _, _, _, _, ⟨ha1, ha2⟩, ⟨hg1, _⟩⟩ := mid_param_bounds hR
  have hR_pos : 0 < R := by linarith
  have hle : alphaMid R / R ≤ 1 := (div_le_one hR_pos).mpr (by linarith)
  have hm1 : -1 ≤ alphaMid R / R := by
    linarith [div_nonneg (by linarith : 0 ≤ alphaMid R) hR_pos.le]
  have hsin0 : Real.sin (Real.arcsin (alphaMid R / R)) = alphaMid R / R := Real.sin_arcsin hm1 hle
  have hgsq : Real.sqrt (gammaSqMid R) ^ 2 = gammaSqMid R := Real.sq_sqrt (by linarith)
  have hcos0 : Real.cos (Real.arcsin (alphaMid R / R)) = gammaMid R / R := by
    rw [Real.cos_arcsin]
    have hrad : 1 - (alphaMid R / R) ^ 2 = (gammaMid R / R) ^ 2 := by
      rw [gammaMid_def, div_pow, div_pow, hgsq, gammaSqMid_def]
      field_simp [hR_pos.ne']
    rw [hrad, Real.sqrt_sq (div_nonneg (by rw [gammaMid_def]; exact Real.sqrt_nonneg _) hR_pos.le)]
  rw [aProfile_def, Real.sin_add, hsin0, hcos0]
  field_simp [hR_pos.ne']

/-- Bounds on `thetaPlus R`: `0 ≤ thetaPlus R`, `thetaPlus R < 4 / 5`, and
`arcsin (alphaMid R / R) + thetaPlus R < π / 2`. -/
private lemma thetaPlus_lt_four_fifths {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    0 ≤ thetaPlus R ∧ thetaPlus R < 4 / 5 ∧
      Real.arcsin (alphaMid R / R) + thetaPlus R < Real.pi / 2 := by
  obtain ⟨⟨h1, h2⟩, ⟨hs1, _⟩, ⟨hm1, hm2⟩, _, _, ⟨ha1, ha2⟩, ⟨hg1, _⟩⟩ := mid_param_bounds hR
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [pi_gt_piMinus]
  have hR_ne : R ≠ 0 := by linarith
  have hRc_pos : 0 < R - cMid := by rw [cMid_def]; linarith
  have hc_nn : 0 ≤ xMid R cMid := by
    rw [xMid_def, cMid_def]
    exact div_nonneg (mul_nonneg (by norm_num) (by nlinarith))
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
  have hx_le : xMid R cMid ≤ 194 / 1000 := by
    rw [xMid_def, cMid_def,
      div_le_iff₀ (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))]
    nlinarith
  have hAx_lt_R : alphaMid R + xMid R cMid < R := by
    have hval : alphaMid R + xMid R cMid = (mMid R - (R - cMid) ^ 2) / (2 * (R - cMid)) := by
      rw [alphaMid_def, xMid_def, mMid_def]
      field_simp [hR_ne, hRc_pos.ne']
      ring
    rw [hval, div_lt_iff₀ (by positivity), mMid_def, cMid_def]
    nlinarith
  have hθ_nn : 0 ≤ thetaPlus R := by
    rw [thetaPlus_def, sub_nonneg]
    exact Real.arcsin_le_arcsin (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hsum_lt : Real.arcsin (alphaMid R / R) + thetaPlus R < Real.pi / 2 := by
    rw [thetaPlus_def, add_sub_cancel]
    exact Real.arcsin_lt_pi_div_two.mpr ((div_lt_one (by linarith)).mpr hAx_lt_R)
  set φ₀ := Real.arcsin (alphaMid R / R)
  have hdiv_nn : 0 ≤ alphaMid R / R := div_nonneg (by linarith) (by linarith)
  have hdiv_le1 : alphaMid R / R ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hφ₀_nn : 0 ≤ φ₀ := Real.arcsin_nonneg.mpr hdiv_nn
  have hφ₀_lt : φ₀ < 2 / 5 := by
    have hsin4 : (2 / 5 : ℝ) - (2 / 5 : ℝ) ^ 3 / 6 ≤ Real.sin (2 / 5) :=
      Real.sin_ge_sub_cube (by norm_num)
    have hrat : alphaMid R / R < Real.sin (2 / 5) := by
      have hdiv : alphaMid R / R ≤ (224 / 1000) / (604 / 1000) :=
        div_le_div₀ (by positivity) ha2 (by positivity) h1
      linarith
    exact (Real.arcsin_lt_iff_lt_sin ⟨by linarith, hdiv_le1⟩
      ⟨by linarith, by linarith⟩).mpr hrat
  have hγ_gt : (56 / 100 : ℝ) < gammaMid R := by
    have hgeq : gammaSqMid R = 1 - 1 / (4 * R ^ 2) := by
      rw [gammaSqMid_def, alphaMid_def]; field_simp [hR_ne]; ring
    have h4R : 4 * (604 / 1000 : ℝ) ^ 2 ≤ 4 * R ^ 2 := by nlinarith
    have hinv : 1 / (4 * R ^ 2) ≤ 1 / (4 * (604 / 1000 : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) h4R
    have hsq : (56 / 100 : ℝ) ^ 2 < gammaSqMid R := by linarith
    rw [gammaMid_def]
    exact Real.lt_sqrt_of_sq_lt hsq
  have hγ_nn : 0 ≤ gammaMid R := by rw [gammaMid_def]; exact Real.sqrt_nonneg _
  have hcos8 : (68 / 100 : ℝ) ≤ Real.cos (4 / 5) := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := (4 / 5 : ℝ))
    linarith
  have hsin8 : (71 / 100 : ℝ) ≤ Real.sin (4 / 5) := by
    have hs := Real.sin_ge_sub_cube (x := (4 / 5 : ℝ)) (by norm_num)
    linarith
  have hA8_gt : (5336 / 10000 : ℝ) < aProfile R (4 / 5) := by
    rw [aProfile_def]
    have h1' : (208 / 1000 : ℝ) * (68 / 100) ≤ alphaMid R * Real.cos (4 / 5) :=
      mul_le_mul ha1 hcos8 (by norm_num) (by linarith)
    have h2' : (56 / 100 : ℝ) * (71 / 100) ≤ gammaMid R * Real.sin (4 / 5) :=
      mul_le_mul hγ_gt.le hsin8 (by norm_num) hγ_nn
    linarith
  have hAx_lt_A8 : alphaMid R + xMid R cMid < aProfile R (4 / 5) := by linarith
  have hsin_lt : Real.sin (φ₀ + thetaPlus R) < Real.sin (φ₀ + 4 / 5) := by
    have hlhs : R * Real.sin (φ₀ + thetaPlus R) = alphaMid R + xMid R cMid := by
      have hdiv_le1' : (alphaMid R + xMid R cMid) / R ≤ 1 :=
        (div_le_one (by linarith)).mpr hAx_lt_R.le
      have hdiv_m1' : -1 ≤ (alphaMid R + xMid R cMid) / R := by
        linarith [div_nonneg (by linarith : 0 ≤ alphaMid R + xMid R cMid) (by linarith : 0 ≤ R)]
      rw [thetaPlus_def, show φ₀ + (Real.arcsin ((alphaMid R + xMid R cMid) / R) - φ₀) =
        Real.arcsin ((alphaMid R + xMid R cMid) / R) by ring,
        Real.sin_arcsin hdiv_m1' hdiv_le1']
      field_simp [hR_ne]
    have hrhs : R * Real.sin (φ₀ + 4 / 5) = aProfile R (4 / 5) :=
      (aProfile_eq_R_mul_sin hR (4 / 5)).symm
    nlinarith
  have hsum_8_lt : φ₀ + 4 / 5 < Real.pi / 2 := by linarith
  have h_mem1 : φ₀ + thetaPlus R ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, hsum_lt.le⟩
  have h_mem2 : φ₀ + 4 / 5 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, hsum_8_lt.le⟩
  have h_sum_lt := (Real.strictMonoOn_sin.lt_iff_lt h_mem1 h_mem2).mp hsin_lt
  exact ⟨hθ_nn, by linarith, hsum_lt⟩

/-- Cap separation bound `cSepMid R < Real.cos (thetaPlus R)` on `[ROne, RZero]`. -/
theorem cSepMid_lt_cos_thetaPlus {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    cSepMid R < Real.cos (thetaPlus R) := by
  obtain ⟨hθ_nn, hθ_lt, _⟩ := thetaPlus_lt_four_fifths hR
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [pi_gt_piMinus]
  have hc_lt : cSepMid R < 2 / 3 := by
    rw [cSepMid_def, Real.sqrt_lt' (by norm_num)]
    linarith [cSepSqMid_le_exact hR]
  have hcos8 : (2 / 3 : ℝ) < Real.cos (4 / 5) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (4 / 5 : ℝ))
    linarith
  have hcos_lt : Real.cos (4 / 5) < Real.cos (thetaPlus R) :=
    Real.strictAntiOn_cos ⟨hθ_nn, by linarith⟩ ⟨by norm_num, by linarith⟩ hθ_lt
  linarith

/-- **Hyra pairwise contact inner-product bound**: for `4` balanced circumsphere contacts
`x : Fin 4 → E3` (`‖x i - c‖ = R`) of a body `K` of diameter `≤ 1` and `R ∈ [ROne, RZero]`, the
normalized directions `u i = R⁻¹ • (x i - c)` satisfy `⟪u i, u j⟫ ≤ tSepMid R` for `i ≠ j`. -/
theorem hyra_contact_inner_le_tSepMid {R : ℝ} (hR : R ∈ Icc ROne RZero)
    {x : Fin 4 → E3} {lam : Fin 4 → ℝ} {c : E3}
    (hx_norm : ∀ i, ‖x i - c‖ = R)
    (hlam_nonneg : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i, lam i = 1)
    (hbal : ∑ i, lam i • (x i - c) = 0)
    (hinner_ge : ∀ ⦃i j : Fin 4⦄, i ≠ j → 1 - 1 / (2 * R ^ 2) ≤
      ⟪R⁻¹ • (x i - c), R⁻¹ • (x j - c)⟫)
    (hlam_le : ∀ i, lam i ≤ 1 - 2 * R ^ 2)
    {i j : Fin 4} (hij : i ≠ j) :
    ⟪R⁻¹ • (x i - c), R⁻¹ • (x j - c)⟫ ≤ tSepMid R := by
  obtain ⟨⟨h1, h2⟩, _, _, _, _, _, _⟩ := mid_param_bounds hR
  obtain ⟨_, hη_pos, hη_lt⟩ := etaMid_bounds hR
  have hR_pos : 0 < R := by linarith
  let u : Fin 4 → E3 := fun k ↦ R⁻¹ • (x k - c)
  have hu_norm : ∀ k, ‖u k‖ = 1 := fun k ↦ by
    rw [show u k = R⁻¹ • (x k - c) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), hx_norm k, inv_mul_cancel₀ hR_pos.ne']
  have hbal_u : ∑ k : Fin 4, lam k • u k = 0 := by
    calc ∑ k : Fin 4, lam k • u k = ∑ k : Fin 4, R⁻¹ • (lam k • (x k - c)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [u, smul_smul, mul_comm]
      _ = R⁻¹ • ∑ k : Fin 4, lam k • (x k - c) := by rw [← Finset.smul_sum]
      _ = 0 := by rw [hbal, smul_zero]
  have hdot : ∑ k : Fin 4, lam k * ⟪u k, u i + u j⟫ = 0 := by
    calc ∑ k : Fin 4, lam k * ⟪u k, u i + u j⟫
        = ∑ k : Fin 4, ⟪lam k • u k, u i + u j⟫ := by
          refine Finset.sum_congr rfl fun k _ ↦ (real_inner_smul_left _ _ _).symm
      _ = ⟪∑ k : Fin 4, lam k • u k, u i + u j⟫ := by rw [← sum_inner]
      _ = 0 := by rw [hbal_u, inner_zero_left]
  let S : Finset (Fin 4) := {i, j}
  have hS_card : S.card = 2 := Finset.card_pair hij
  have hSc_card : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS_card]
  have hsum_split : (∑ k ∈ S, lam k * ⟪u k, u i + u j⟫) +
      (∑ k ∈ Finset.univ \ S, lam k * ⟪u k, u i + u j⟫) = 0 := by
    have heq := Finset.sum_sdiff (f := fun k : Fin 4 ↦ lam k * ⟪u k, u i + u j⟫)
      (Finset.subset_univ S)
    linarith
  have hS_term : ∑ k ∈ S, lam k * ⟪u k, u i + u j⟫ =
      (lam i + lam j) * (1 + ⟪u i, u j⟫) := by
    rw [Finset.sum_pair hij, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, hu_norm i, one_pow,
      real_inner_self_eq_norm_sq, hu_norm j, one_pow, real_inner_comm (u j) (u i)]
    ring
  have hSc_term : -2 * etaMid R * (1 - (lam i + lam j)) ≤
      ∑ k ∈ Finset.univ \ S, lam k * ⟪u k, u i + u j⟫ := by
    have hsum_Sc_lam : ∑ k ∈ Finset.univ \ S, lam k = 1 - (lam i + lam j) := by
      have heq := Finset.sum_sdiff (f := lam) (Finset.subset_univ S)
      rw [Finset.sum_pair hij] at heq
      linarith
    have hpt : ∀ k ∈ Finset.univ \ S,
        -2 * etaMid R * lam k ≤ lam k * ⟪u k, u i + u j⟫ := fun k hk ↦ by
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hki : k ≠ i := hk.2.1
      have hkj : k ≠ j := hk.2.2
      have h1' : -etaMid R ≤ ⟪u k, u i⟫ := by
        have := hinner_ge hki; rw [etaMid_def]; linarith
      have h2' : -etaMid R ≤ ⟪u k, u j⟫ := by
        have := hinner_ge hkj; rw [etaMid_def]; linarith
      rw [inner_add_right]
      nlinarith [hlam_nonneg k]
    calc -2 * etaMid R * (1 - (lam i + lam j))
        = ∑ k ∈ Finset.univ \ S, (-2 * etaMid R * lam k) := by
          rw [← Finset.mul_sum, hsum_Sc_lam]
      _ ≤ ∑ k ∈ Finset.univ \ S, lam k * ⟪u k, u i + u j⟫ := Finset.sum_le_sum hpt
  have hbound1 : (lam i + lam j) * (1 + ⟪u i, u j⟫) ≤
      2 * etaMid R * (1 - (lam i + lam j)) := by linarith
  have h1m2R2 : 1 - 2 * R ^ 2 = etaMid R / (1 + etaMid R) := by
    rw [etaMid_def]; field_simp; ring
  have hSc_lam_le : 1 - (lam i + lam j) ≤ 2 * (etaMid R / (1 + etaMid R)) := by
    have hsum_Sc_lam : ∑ k ∈ Finset.univ \ S, lam k = 1 - (lam i + lam j) := by
      have heq := Finset.sum_sdiff (f := lam) (Finset.subset_univ S)
      rw [Finset.sum_pair hij] at heq
      linarith
    have hle : ∑ k ∈ Finset.univ \ S, lam k ≤
        ∑ _k ∈ Finset.univ \ S, (etaMid R / (1 + etaMid R)) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [hlam_le k, h1m2R2]
    rw [Finset.sum_const, hSc_card, nsmul_eq_mul] at hle
    linarith
  have hA_ge : (1 - etaMid R) / (1 + etaMid R) ≤ lam i + lam j := by
    have : 1 - 2 * (etaMid R / (1 + etaMid R)) = (1 - etaMid R) / (1 + etaMid R) := by
      field_simp [(by positivity : 1 + etaMid R ≠ 0)]; ring
    linarith
  have hA_pos : 0 < lam i + lam j := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hA_ge
  have hratio : (1 - (lam i + lam j)) / (lam i + lam j) ≤ 2 * etaMid R / (1 - etaMid R) := by
    calc (1 - (lam i + lam j)) / (lam i + lam j)
        ≤ (2 * (etaMid R / (1 + etaMid R))) / ((1 - etaMid R) / (1 + etaMid R)) :=
          div_le_div₀ (by positivity) hSc_lam_le (div_pos (by linarith) (by positivity)) hA_ge
      _ = 2 * etaMid R / (1 - etaMid R) := by
          field_simp [(by positivity : 1 + etaMid R ≠ 0), (by linarith : 1 - etaMid R ≠ 0)]
  have h1u : 1 + ⟪u i, u j⟫ ≤ 2 * etaMid R * ((1 - (lam i + lam j)) / (lam i + lam j)) := by
    rw [mul_div_assoc', le_div_iff₀ hA_pos]; linarith
  have h1u' : 1 + ⟪u i, u j⟫ ≤ 2 * etaMid R * (2 * etaMid R / (1 - etaMid R)) :=
    h1u.trans (mul_le_mul_of_nonneg_left hratio (by linarith))
  rw [tSepMid_def]
  change ⟪u i, u j⟫ ≤ _
  linarith [show 2 * etaMid R * (2 * etaMid R / (1 - etaMid R)) =
    4 * etaMid R ^ 2 / (1 - etaMid R) by ring]

/-! ### 4. Zonal Spherical-Cap Integration on `S²` -/

private lemma toSphere_eq_smul_uniformSphereMeasure :
    (volume : Measure E3).toSphere =
      ENNReal.ofReal (4 * Real.pi) • TauCeti.Probability.uniformSphereMeasure E3 := by
  have h4pi : 0 < 4 * Real.pi := by positivity
  have huniv : (volume : Measure E3).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def,
      ConvexBody.toSphere_fin_three_real]
  rw [TauCeti.Probability.uniformSphereMeasure_def, huniv, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h4pi).ne' ENNReal.ofReal_ne_top, one_smul]

/-- **Zonal spherical-cap integral on `S²`**: for any unit vector `u₀ : S2`, any cutoff angle
`θ₀ ∈ [0, π]`, and any function `f : ℝ → ℝ` continuous on `[0, θ₀]`,
`∫ v in openSphericalCap u₀ (cos θ₀), f (arccos ⟪u₀, v⟫) dσ = 2π ∫ θ in 0..θ₀, f θ sin θ dθ`. -/
theorem setIntegral_openSphericalCap_comp_arccos
    (u₀ : S2) {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀) (hθpi : θ₀ ≤ Real.pi)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 θ₀)) :
    ∫ v in Metric.openSphericalCap (u₀ : E3) (Real.cos θ₀),
        f (Real.arccos ⟪(u₀ : E3), (v : E3)⟫)
      ∂(volume : Measure E3).toSphere =
      2 * Real.pi * ∫ θ in (0 : ℝ)..θ₀, f θ * Real.sin θ := by
  let g : ℝ → ℝ := (Ioc (Real.cos θ₀) 1).indicator (fun t ↦ f (Real.arccos t))
  have hmaps : MapsTo Real.arccos (Icc (Real.cos θ₀) 1) (Icc 0 θ₀) := fun t ht ↦ by
    refine ⟨Real.arccos_nonneg t, ?_⟩
    rw [← Real.arccos_cos hθ0 hθpi]
    exact Real.arccos_le_arccos ht.1
  have hg_cont : ContinuousOn (fun t ↦ f (Real.arccos t)) (Icc (Real.cos θ₀) 1) :=
    hf.comp Real.continuous_arccos.continuousOn hmaps
  have hg_int_Ioc : IntegrableOn (fun t ↦ f (Real.arccos t)) (Ioc (Real.cos θ₀) 1) volume :=
    (hg_cont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hg_int_unif : Integrable g (TauCeti.Probability.uniformMeasure (-1) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]
    exact (hg_int_Ioc.integrable_indicator measurableSet_Ioc).integrableOn.smul_measure
      (by simp)
  let T : S2 → ℝ := fun v ↦ ⟪(u₀ : E3), (v : E3)⟫
  have hT_meas : Measurable T := by fun_prop
  have hdim : 2 ≤ Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]; norm_num
  have hmapT : (TauCeti.Probability.uniformSphereMeasure E3).map T =
      TauCeti.Probability.uniformMeasure (-1) 1 := by
    rw [TauCeti.Probability.map_inner_uniformSphereMeasure hdim (u₀ : E3),
      norm_eq_of_mem_sphere u₀, finrank_euclideanSpace_fin]
    norm_num
    have hmap_aff := TauCeti.Probability.map_uniformMeasure_affine (a := (-1 : ℝ)) (b := 1)
      (by norm_num)
    simpa [show (1 : ℝ) - (-1) = 2 by norm_num] using hmap_aff
  have hind : ∀ v : S2,
      (Metric.openSphericalCap (u₀ : E3) (Real.cos θ₀)).indicator
        (fun w ↦ f (Real.arccos ⟪(u₀ : E3), (w : E3)⟫)) v = g (T v) := fun v ↦ by
    have hv_le1 : ⟪(u₀ : E3), (v : E3)⟫ ≤ 1 := by
      have h1 := real_inner_le_norm (u₀ : E3) (v : E3)
      rwa [norm_eq_of_mem_sphere u₀, norm_eq_of_mem_sphere v, mul_one] at h1
    by_cases hv : v ∈ Metric.openSphericalCap (u₀ : E3) (Real.cos θ₀)
    · have hgt : Real.cos θ₀ < ⟪(u₀ : E3), (v : E3)⟫ := by
        rw [real_inner_comm]; exact Metric.mem_openSphericalCap.mp hv
      rw [indicator_of_mem hv]
      exact (indicator_of_mem (⟨hgt, hv_le1⟩ : T v ∈ Ioc (Real.cos θ₀) 1)
        (fun t ↦ f (Real.arccos t))).symm
    · have hle : ⟪(u₀ : E3), (v : E3)⟫ ≤ Real.cos θ₀ := by
        rw [real_inner_comm]
        exact not_lt.mp fun hlt ↦ hv (Metric.mem_openSphericalCap.mpr hlt)
      rw [indicator_of_notMem hv]
      exact (indicator_of_notMem (fun (h : T v ∈ Ioc (Real.cos θ₀) 1) ↦ hle.not_gt h.1)
        (fun t ↦ f (Real.arccos t))).symm
  have hset_cap : MeasurableSet (Metric.openSphericalCap (u₀ : E3) (Real.cos θ₀)) :=
    (Metric.isOpen_openSphericalCap _ _).measurableSet
  have h1 : ∫ v in Metric.openSphericalCap (u₀ : E3) (Real.cos θ₀),
        f (Real.arccos ⟪(u₀ : E3), (v : E3)⟫) ∂(volume : Measure E3).toSphere =
      4 * Real.pi * ∫ v : S2, g (T v) ∂TauCeti.Probability.uniformSphereMeasure E3 := by
    rw [← integral_indicator hset_cap]
    simp_rw [hind]
    rw [toSphere_eq_smul_uniformSphereMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have h2 : ∫ v : S2, g (T v) ∂TauCeti.Probability.uniformSphereMeasure E3 =
      (1 / 2 : ℝ) * ∫ t in (Real.cos θ₀)..1, f (Real.arccos t) := by
    rw [← integral_map hT_meas.aemeasurable
        (hmapT ▸ hg_int_unif.aestronglyMeasurable),
      hmapT, TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1) g]
    have hnorm : (1 - (-1 : ℝ))⁻¹ = (1 / 2 : ℝ) := by norm_num
    rw [smul_eq_mul, hnorm, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioc (Real.neg_one_le_cos θ₀) le_rfl),
      ← intervalIntegral.integral_of_le (Real.cos_le_one θ₀)]
  have h3 : ∫ t in (Real.cos θ₀)..1, f (Real.arccos t) =
      ∫ θ in (0 : ℝ)..θ₀, f θ * Real.sin θ := by
    have himg : Real.cos '' uIcc θ₀ 0 = Icc (Real.cos θ₀) 1 := by
      rw [uIcc_comm, uIcc_of_le hθ0]
      ext t
      refine ⟨?_, ?_⟩
      · rintro ⟨θ, hθ, rfl⟩
        exact ⟨Real.strictAntiOn_cos.antitoneOn ⟨hθ.1, hθ.2.trans hθpi⟩ ⟨hθ0, hθpi⟩ hθ.2,
          Real.cos_le_one θ⟩
      · intro ht
        refine ⟨Real.arccos t, ?_, Real.cos_arccos (by linarith [Real.neg_one_le_cos θ₀, ht.1])
          ht.2⟩
        refine ⟨Real.arccos_nonneg t, ?_⟩
        rw [← Real.arccos_cos hθ0 hθpi]
        exact Real.arccos_le_arccos ht.1
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := θ₀) (b := 0)
      (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := fun t ↦ f (Real.arccos t))
      (fun θ _ ↦ Real.hasDerivAt_cos θ) Real.continuous_sin.neg.continuousOn
      (himg ▸ hg_cont)
    dsimp only [Function.comp_def] at hcomp
    rw [Real.cos_zero] at hcomp
    have heq : ∫ θ in θ₀..0, f (Real.arccos (Real.cos θ)) * -Real.sin θ =
        ∫ θ in (0 : ℝ)..θ₀, f θ * Real.sin θ := by
      rw [intervalIntegral.integral_symm 0 θ₀]
      have hcon : ∫ θ in (0 : ℝ)..θ₀, f (Real.arccos (Real.cos θ)) * -Real.sin θ =
          -(∫ θ in (0 : ℝ)..θ₀, f θ * Real.sin θ) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [uIcc_of_le hθ0] at hθ
        rw [Real.arccos_cos hθ.1 (hθ.2.trans hθpi)]
        ring
      rw [hcon, neg_neg]
    rw [← heq, hcomp]
  rw [h1, h2, h3]
  ring

/-! ### 5. Intermediate-Circumradius Lower Bound (`\eqref{eq:intermediate-final}`) -/

private lemma inner_eq_cos_arccos {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪u, v⟫ = Real.cos (Real.arccos ⟪u, v⟫) := by
  have h1 := abs_real_inner_le_norm u v
  rw [hu, hv, mul_one, abs_le] at h1
  exact (Real.cos_arccos h1.1 h1.2).symm

private lemma uProfile_at_arccos_cMinus_eq {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    uProfile R (Real.arccos (cMinus R)) = sMid R := by
  obtain ⟨⟨h1, _⟩, ⟨hs1, _⟩, ⟨hm1, _⟩, _, _, _, _⟩ := mid_param_bounds hR
  have hc0 : 0 ≤ cMinus R := by rw [cMinus_def]; exact div_nonneg (by nlinarith) (by positivity)
  have hc1 : cMinus R ≤ 1 := by
    rw [cMinus_def]; exact (div_le_one (by positivity)).mpr (by nlinarith)
  rw [uProfile_def, Real.cos_arccos (by linarith) hc1, Real.sin_arccos, Real.sq_sqrt (by nlinarith)]
  have hrad : 1 - R ^ 2 * (1 - cMinus R ^ 2) = (sMid R + R * cMinus R) ^ 2 := by
    rw [cMinus_def, mMid_def]; field_simp [(by linarith : sMid R ≠ 0), (by linarith : R ≠ 0)]; ring
  rw [hrad, Real.sqrt_sq (by positivity)]
  ring

private lemma strictly_antitone_lProfile_Icc {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    StrictAntiOn (lProfile R) (Icc 0 (thetaPlus R)) := by
  obtain ⟨⟨h1, h2⟩, _, ⟨hm1, _⟩, _, _, ⟨ha1, _⟩, ⟨hg1, _⟩⟩ := mid_param_bounds hR
  obtain ⟨hθ_nn, _, hsum_lt⟩ := thetaPlus_lt_four_fifths hR
  have hR_pos : 0 < R := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set φ₀ := Real.arcsin (alphaMid R / R)
  have hφ₀_nn : 0 ≤ φ₀ := Real.arcsin_nonneg.mpr (div_nonneg (by linarith) hR_pos.le)
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hmem1 : φ₀ + θ₁ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
  have hmem2 : φ₀ + θ₂ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
  have hA_lt : aProfile R θ₁ < aProfile R θ₂ := by
    rw [aProfile_eq_R_mul_sin hR θ₁, aProfile_eq_R_mul_sin hR θ₂]
    exact mul_lt_mul_of_pos_left (Real.strictMonoOn_sin hmem1 hmem2 (by linarith)) hR_pos
  have hm_pos : 0 < mMid R := by linarith
  have hA1_nn : 0 ≤ aProfile R θ₁ := by
    rw [aProfile_eq_R_mul_sin hR θ₁]
    exact mul_nonneg hR_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hθ₁.1]) (by linarith [hθ₁.2]))
  have hA2_nn : 0 ≤ aProfile R θ₂ := le_trans hA1_nn hA_lt.le
  have hpos1 : 0 < Real.sqrt (mMid R + aProfile R θ₁ ^ 2) + aProfile R θ₁ := by positivity
  have hpos2 : 0 < Real.sqrt (mMid R + aProfile R θ₂ ^ 2) + aProfile R θ₂ := by positivity
  have hl1 : lProfile R θ₁ = mMid R / (Real.sqrt (mMid R + aProfile R θ₁ ^ 2) + aProfile R θ₁) := by
    rw [lProfile_def, eq_div_iff hpos1.ne']
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ mMid R + aProfile R θ₁ ^ 2)]
  have hl2 : lProfile R θ₂ = mMid R / (Real.sqrt (mMid R + aProfile R θ₂ ^ 2) + aProfile R θ₂) := by
    rw [lProfile_def, eq_div_iff hpos2.ne']
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ mMid R + aProfile R θ₂ ^ 2)]
  rw [hl1, hl2]
  exact div_lt_div_of_pos_left hm_pos hpos1 (add_lt_add_of_le_of_lt
    (Real.sqrt_le_sqrt (by nlinarith)) hA_lt)

private lemma strictly_monotone_uProfile_Icc {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    StrictMonoOn (uProfile R) (Icc 0 Real.pi) := by
  obtain ⟨⟨h1, h2⟩, _, ⟨hm1, _⟩, _, _, _, _⟩ := mid_param_bounds hR
  have hR_pos : 0 < R := by linarith
  have hid : ∀ θ, 1 - R ^ 2 * Real.sin θ ^ 2 = (1 - R ^ 2) + (R * Real.cos θ) ^ 2 := fun θ ↦ by
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination -R ^ 2 * hsc
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hcos : Real.cos θ₂ < Real.cos θ₁ := Real.strictAntiOn_cos hθ₁ hθ₂ hlt
  have hRcos : R * Real.cos θ₂ < R * Real.cos θ₁ := mul_lt_mul_of_pos_left hcos hR_pos
  have hsq1 : Real.sqrt (1 - R ^ 2 * Real.sin θ₁ ^ 2) ^ 2 =
      (1 - R ^ 2) + (R * Real.cos θ₁) ^ 2 := by
    rw [hid θ₁, Real.sq_sqrt (by rw [← mMid_def]; positivity)]
  have hsq2 : Real.sqrt (1 - R ^ 2 * Real.sin θ₂ ^ 2) ^ 2 =
      (1 - R ^ 2) + (R * Real.cos θ₂) ^ 2 := by
    rw [hid θ₂, Real.sq_sqrt (by rw [← mMid_def]; positivity)]
  set S₁ := Real.sqrt (1 - R ^ 2 * Real.sin θ₁ ^ 2)
  set S₂ := Real.sqrt (1 - R ^ 2 * Real.sin θ₂ ^ 2)
  have hS1_gt : R * Real.cos θ₁ < S₁ :=
    Real.lt_sqrt_of_sq_lt (by rw [hid θ₁, ← mMid_def]; linarith)
  have hS2_gt : R * Real.cos θ₂ < S₂ :=
    Real.lt_sqrt_of_sq_lt (by rw [hid θ₂, ← mMid_def]; linarith)
  have hS1_pos : 0 < S₁ := Real.sqrt_pos.mpr (by rw [hid θ₁, ← mMid_def]; positivity)
  have hS2_pos : 0 < S₂ := Real.sqrt_pos.mpr (by rw [hid θ₂, ← mMid_def]; positivity)
  have hS12_pos : 0 < S₁ + S₂ := add_pos hS1_pos hS2_pos
  have hprod : (S₁ - S₂) * (S₁ + S₂) =
      (R * Real.cos θ₁ - R * Real.cos θ₂) * (R * Real.cos θ₁ + R * Real.cos θ₂) := by
    have hsq : S₁ ^ 2 - S₂ ^ 2 = (R * Real.cos θ₁) ^ 2 - (R * Real.cos θ₂) ^ 2 := by
      rw [show S₁ ^ 2 = (1 - R ^ 2) + (R * Real.cos θ₁) ^ 2 from hsq1,
        show S₂ ^ 2 = (1 - R ^ 2) + (R * Real.cos θ₂) ^ 2 from hsq2]
      ring
    linarith
  have hstrict_mul : (R * Real.cos θ₁ - R * Real.cos θ₂) * (R * Real.cos θ₁ + R * Real.cos θ₂) <
      (R * Real.cos θ₁ - R * Real.cos θ₂) * (S₁ + S₂) :=
    mul_lt_mul_of_pos_left (add_lt_add hS1_gt hS2_gt) (sub_pos.mpr hRcos)
  have hdiff : S₁ - S₂ < R * Real.cos θ₁ - R * Real.cos θ₂ := by nlinarith
  rw [uProfile_def, uProfile_def]
  change S₁ - R * Real.cos θ₁ < S₂ - R * Real.cos θ₂
  linarith

/-- **Intermediate-circumradius volume lower bound (`\eqref{eq:intermediate-final}`)**: every
convex body `K ⊆ ℝ³` of constant width `1` with minimal circumradius `ROne ≤ R ≤ RZero` satisfies
`1651 / 4000 < volume.real K`. -/
theorem volume_gt_target_of_ROne_le_circumradius_le_RZero
    {K : ConvexBody E3} (hw : K.HasConstantWidth 1)
    (hR_lo : ROne ≤ Metric.circumradius (K : Set E3)
      (Metric.circumcenter K.nonempty K.isCompact.isBounded))
    (hR_hi : Metric.circumradius (K : Set E3)
      (Metric.circumcenter K.nonempty K.isCompact.isBounded) ≤ RZero) :
    (1651 / 4000 : ℝ) < volume.real (K : Set E3) := by
  set c := Metric.circumcenter K.nonempty K.isCompact.isBounded
  set R := Metric.circumradius (K : Set E3) c
  have hR : R ∈ Icc ROne RZero := ⟨hR_lo, hR_hi⟩
  obtain ⟨⟨h1, h2⟩, ⟨hs1, _⟩, ⟨hm1, _⟩, ⟨hq1, _⟩, ⟨hH1, _⟩, ⟨ha1, _⟩, ⟨hg1, _⟩⟩ :=
    mid_param_bounds hR
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [pi_gt_piMinus]
  have hR_pos : 0 < R := by linarith
  have hR_lt : R < 1 := by linarith
  have hR_sq_gt : 1 ^ 2 / 3 < R ^ 2 := by nlinarith
  obtain ⟨x, lam, _haff, hx, hlam_pos, hlam_sum, hbal, hinner_ge, hlam_le⟩ :=
    hw.exists_balanced_circumcenterContactSet_fin_three zero_lt_one hR_sq_gt
  let K' := translateBody (-c) K
  have hw' : K'.HasConstantWidth 1 := hasConstantWidth_translateBody hw
  have hsub' : (K' : Set E3) ⊆ Metric.closedBall 0 R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hz' : z - (-c) ∈ (K : Set E3) := mem_translateBody.mp hz
    rw [show z = (z - (-c)) - c by abel, ← dist_eq_norm, dist_comm]
    exact Metric.dist_le_circumradius K.isBounded hz' c
  have hx_norm : ∀ i, ‖x i - c‖ = R := fun i ↦ by
    rw [← dist_eq_norm, dist_comm]
    exact (Metric.mem_circumcenterContactSet.mp (hx i)).2
  have hu_ge : ∀ ⦃i j : Fin 4⦄, i ≠ j →
      ⟪R⁻¹ • (x i - c), R⁻¹ • (x j - c)⟫ ≤ tSepMid R := fun i j hij ↦
    hyra_contact_inner_le_tSepMid hR hx_norm (fun k ↦ (hlam_pos k).le) hlam_sum hbal
      (by simpa [one_pow, one_div] using hinner_ge) (by simpa [one_pow, div_one] using hlam_le) hij
  let u : Fin 4 → S2 := fun i ↦ ⟨R⁻¹ • (x i - c), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
      hx_norm i, inv_mul_cancel₀ hR_pos.ne']⟩
  have hu_mem : ∀ i : Fin 4, R • (u i : E3) ∈ (K' : Set E3) := fun i ↦ by
    have heq : R • (u i : E3) = (-c) + x i := by
      simp only [u, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]; abel
    rw [heq]
    change (-c) + x i ∈ translateBody (-c) K
    rw [mem_translateBody]
    simpa using (Metric.mem_circumcenterContactSet.mp (hx i)).1
  obtain ⟨hθp_nn, hθp_lt, hsum_lt⟩ := thetaPlus_lt_four_fifths hR
  have hθp_le_pi : thetaPlus R ≤ Real.pi := by linarith
  have hcSep_lt_θp := cSepMid_lt_cos_thetaPlus hR
  have hcSep_lt_cM := cSepMid_lt_cMinus hR
  have hcMinus_mem : cMinus R ∈ Icc 0 1 := by
    rw [cMinus_def]
    exact ⟨div_nonneg (by nlinarith) (by positivity),
      (div_le_one (by positivity)).mpr (by nlinarith)⟩
  set θm := Real.arccos (cMinus R)
  have hθm_nn : 0 ≤ θm := Real.arccos_nonneg _
  have hθm_le_pi : θm ≤ Real.pi := Real.arccos_le_pi _
  have hcos_θp_pos : 0 < Real.cos (thetaPlus R) :=
    lt_of_le_of_lt (by rw [cSepMid_def]; exact Real.sqrt_nonneg _) hcSep_lt_θp
  have hcMinus_pos : 0 < cMinus R :=
    lt_of_le_of_lt (by rw [cSepMid_def]; exact Real.sqrt_nonneg _) hcSep_lt_cM
  have hb := etaMid_bounds hR
  have hcSep_sq_nn : 0 ≤ cSepSqMid R := by
    rw [cSepSqMid_def]; exact div_nonneg (by positivity) (by linarith [hb.2.2])
  let Cp : Fin 4 → Set S2 := fun i ↦ Metric.openSphericalCap (u i : E3) (Real.cos (thetaPlus R))
  let Cm : Fin 4 → Set S2 := fun i ↦ Metric.openSphericalCap (-(u i : E3)) (cMinus R)
  have hdisj_pp : ∀ ⦃i j : Fin 4⦄, i ≠ j → Disjoint (Cp i) (Cp j) := fun i j hij ↦ by
    have hlt_sep : ⟪(u i : E3), (u j : E3)⟫ < 2 * Real.cos (thetaPlus R) ^ 2 - 1 := by
      have h1' : ⟪(u i : E3), (u j : E3)⟫ ≤ tSepMid R := hu_ge hij
      have h2' : cSepMid R ^ 2 < Real.cos (thetaPlus R) ^ 2 :=
        sq_lt_sq' (by linarith [show 0 ≤ cSepMid R by rw [cSepMid_def]; exact Real.sqrt_nonneg _])
          hcSep_lt_θp
      rw [cSepMid_def, Real.sq_sqrt hcSep_sq_nn] at h2'
      linarith [two_mul_cSepSqMid_sub_one R]
    exact (Metric.disjoint_closedSphericalCap hcos_θp_pos hlt_sep).mono
      (Metric.openSphericalCap_subset_closedSphericalCap _ _)
      (Metric.openSphericalCap_subset_closedSphericalCap _ _)
  have hdisj_mm : ∀ ⦃i j : Fin 4⦄, i ≠ j → Disjoint (Cm i) (Cm j) := fun i j hij ↦ by
    have hlt_sep : ⟪(-(u i : E3)), (-(u j : E3))⟫ < 2 * cMinus R ^ 2 - 1 := by
      rw [inner_neg_left, inner_neg_right, neg_neg]
      have h1' : ⟪(u i : E3), (u j : E3)⟫ ≤ tSepMid R := hu_ge hij
      have h2' : cSepMid R ^ 2 < cMinus R ^ 2 :=
        sq_lt_sq' (by linarith [show 0 ≤ cSepMid R by rw [cSepMid_def]; exact Real.sqrt_nonneg _])
          hcSep_lt_cM
      rw [cSepMid_def, Real.sq_sqrt hcSep_sq_nn] at h2'
      linarith [two_mul_cSepSqMid_sub_one R]
    exact (Metric.disjoint_closedSphericalCap (a := -u i) (b := -u j) hcMinus_pos hlt_sep).mono
      (Metric.openSphericalCap_subset_closedSphericalCap _ _)
      (Metric.openSphericalCap_subset_closedSphericalCap _ _)
  have hdisj_pm : ∀ i j : Fin 4, Disjoint (Cp i) (Cm j) := fun i j ↦ by
    refine Set.disjoint_left.mpr fun v hvp hvm ↦ ?_
    have hgt_p : Real.cos (thetaPlus R) < ⟪(u i : E3), (v : E3)⟫ := by
      rw [real_inner_comm]; exact Metric.mem_openSphericalCap.mp hvp
    have hgt_m : cMinus R < ⟪-(u j : E3), (v : E3)⟫ := by
      rw [real_inner_comm]; exact Metric.mem_openSphericalCap.mp hvm
    set θ₁ := Real.arccos ⟪(u i : E3), (v : E3)⟫
    set θ₂ := Real.arccos ⟪-(u j : E3), (v : E3)⟫
    have hθ₁_nn : 0 ≤ θ₁ := Real.arccos_nonneg _
    have hθ₁_lt : θ₁ < thetaPlus R := by
      rw [← Real.arccos_cos hθp_nn hθp_le_pi]
      have hle1 : ⟪(u i : E3), (v : E3)⟫ ≤ 1 := by
        simpa [norm_eq_of_mem_sphere] using real_inner_le_norm (u i : E3) (v : E3)
      have hm1 : -1 ≤ Real.cos (thetaPlus R) := Real.neg_one_le_cos _
      exact (Real.strictAntiOn_arccos ⟨hm1, Real.cos_le_one _⟩
        ⟨hm1.trans hgt_p.le, hle1⟩) hgt_p
    have hθ₂_nn : 0 ≤ θ₂ := Real.arccos_nonneg _
    have hθ₂_lt : θ₂ < θm := by
      have hle1 : ⟪-(u j : E3), (v : E3)⟫ ≤ 1 := by
        simpa [norm_eq_of_mem_sphere] using real_inner_le_norm (-(u j : E3)) (v : E3)
      have hm1 : -1 ≤ cMinus R := by linarith [hcMinus_mem.1]
      exact (Real.strictAntiOn_arccos ⟨hm1, hcMinus_mem.2⟩
        ⟨hm1.trans hgt_m.le, hle1⟩) hgt_m
    have huv1 : ⟪(u i : E3), (v : E3)⟫ = Real.cos θ₁ :=
      inner_eq_cos_arccos (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)
    have huv2 : ⟪-(u j : E3), (v : E3)⟫ = Real.cos θ₂ :=
      inner_eq_cos_arccos (by rw [norm_neg]; exact norm_eq_of_mem_sphere _)
        (norm_eq_of_mem_sphere _)
    have hL_lt : sMid R < lProfile R θ₁ := by
      rw [← lProfile_thetaPlus hR]
      exact strictly_antitone_lProfile_Icc hR ⟨hθ₁_nn, hθ₁_lt.le⟩ ⟨hθp_nn, le_rfl⟩ hθ₁_lt
    have hinc : 0 ≤ gammaMid R * Real.cos θ₁ - alphaMid R * Real.sin θ₁ :=
      aProfile_deriv_nonneg hR ⟨hθ₁_nn, hθ₁_lt.le⟩
    have hL_le_rho : lProfile R θ₁ ≤ Convex.radialFun (K' : Set E3) (v : E3) :=
      lProfile_le_radialFun_of_half_lt hw' hsub' (by linarith) hR_lt (hu_mem i) hθ₁_nn
        (hθ₁_lt.le.trans hθp_le_pi) huv1 hinc
    have hrho_le_U : Convex.radialFun (K' : Set E3) (v : E3) ≤ uProfile R θ₂ :=
      radialFun_le_uProfile hw' hsub' hR_lt (hu_mem j) huv2
    have hU_lt : uProfile R θ₂ < sMid R := by
      rw [← uProfile_at_arccos_cMinus_eq hR]
      exact strictly_monotone_uProfile_Icc hR ⟨hθ₂_nn, hθ₂_lt.le.trans hθm_le_pi⟩
        ⟨hθm_nn, hθm_le_pi⟩ hθ₂_lt
    linarith
  let σ := (volume : Measure E3).toSphere
  let ρ : S2 → ℝ := fun v ↦ Convex.radialFun (K' : Set E3) (v : E3)
  let G : ℝ → ℝ := tangentGap (mMid R) (sMid R)
  have hm_pos : 0 < mMid R := by linarith
  have hs_pos : 0 < sMid R := by linarith
  have h0_int : (0 : E3) ∈ interior (K' : Set E3) :=
    hw'.zero_mem_interior_of_subset_closedBall hsub' hR_lt
  have hρ_cont : Continuous ρ := by
    obtain ⟨C, hC⟩ := Convex.lipschitzWith_radialFun_on_sphere K'.isCompact K'.convex h0_int
    exact hC.continuous
  have hG_cont : ContinuousOn G (Ici 0) := continuousOn_tangentGap hm_pos (sMid R)
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hGρ_int : Integrable (fun v : S2 ↦ G (ρ v)) σ :=
    (hG_cont.comp_continuous hρ_cont
      fun v ↦ Convex.radialFun_nonneg _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hGρ_nn : ∀ v : S2, 0 ≤ G (ρ v) := fun v ↦
    tangentGap_nonneg hm_pos hs_pos (Convex.radialFun_nonneg _ _)
  let caps : Fin 4 ⊕ Fin 4 → Set S2 := Sum.elim Cp Cm
  have hcaps_meas : ∀ e, MeasurableSet (caps e) := fun e ↦ by
    rcases e with i | i
    · exact (Metric.isOpen_openSphericalCap _ _).measurableSet
    · exact (Metric.isOpen_openSphericalCap _ _).measurableSet
  have hcaps_disj : Pairwise (fun e₁ e₂ ↦ Disjoint (caps e₁) (caps e₂)) := by
    intro a b hab
    rcases a with i | i <;> rcases b with j | j
    · exact hdisj_pp (fun h ↦ hab (congrArg Sum.inl h))
    · exact hdisj_pm i j
    · exact (hdisj_pm j i).symm
    · exact hdisj_mm (fun h ↦ hab (congrArg Sum.inr h))
  have hsum_caps : (∑ i : Fin 4, ∫ v in Cp i, G (ρ v) ∂σ) +
      (∑ i : Fin 4, ∫ v in Cm i, G (ρ v) ∂σ) ≤ ∫ v : S2, G (ρ v) ∂σ := by
    have hunion : (∑ e : Fin 4 ⊕ Fin 4, ∫ v in caps e, G (ρ v) ∂σ) =
        ∫ v in ⋃ e, caps e, G (ρ v) ∂σ := by
      rw [integral_iUnion_fintype hcaps_meas hcaps_disj (fun _ ↦ hGρ_int.integrableOn)]
    have hsub_int : ∫ v in ⋃ e, caps e, G (ρ v) ∂σ ≤ ∫ v : S2, G (ρ v) ∂σ :=
      setIntegral_le_integral hGρ_int (ae_of_all _ hGρ_nn)
    rw [Fintype.sum_sum_type] at hunion
    dsimp only [caps, Sum.elim_inl, Sum.elim_inr] at hunion
    linarith
  have hCp_ge : ∀ i : Fin 4,
      2 * Real.pi * ∫ θ in (0 : ℝ)..thetaPlus R, G (lProfile R θ) * Real.sin θ ≤
        ∫ v in Cp i, G (ρ v) ∂σ := fun i ↦ by
    have hcontL : Continuous (lProfile R) := by
      change Continuous (fun t ↦ Real.sqrt (mMid R + (alphaMid R * Real.cos t +
        gammaMid R * Real.sin t) ^ 2) - (alphaMid R * Real.cos t + gammaMid R * Real.sin t))
      fun_prop
    have hcontG : ContinuousOn (fun θ ↦ G (lProfile R θ)) (Icc 0 (thetaPlus R)) :=
      hG_cont.comp hcontL.continuousOn fun θ hθ ↦
        mem_Ici.mpr (le_trans hs_pos.le (lProfile_mem_Icc hR hθ).1)
    rw [← setIntegral_openSphericalCap_comp_arccos (u i) hθp_nn hθp_le_pi hcontG]
    refine setIntegral_mono_on ?_ hGρ_int.integrableOn
      (Metric.isOpen_openSphericalCap _ _).measurableSet fun v hv ↦ ?_
    · have hcont_comp : ContinuousOn
          (fun v : S2 ↦ G (lProfile R (Real.arccos ⟪(u i : E3), (v : E3)⟫)))
          (Metric.closedSphericalCap (u i : E3) (Real.cos (thetaPlus R))) := by
        refine hcontG.comp (Real.continuous_arccos.comp
          (continuous_const.inner continuous_subtype_val)).continuousOn fun v hv' ↦ ?_
        refine ⟨Real.arccos_nonneg _, ?_⟩
        rw [← Real.arccos_cos hθp_nn hθp_le_pi]
        exact Real.arccos_le_arccos
          (by rw [real_inner_comm]; exact Metric.mem_closedSphericalCap.mp hv')
      exact (hcont_comp.integrableOn_compact
        (Metric.isCompact_closedSphericalCap _ _)).mono_set
        (Metric.openSphericalCap_subset_closedSphericalCap _ _)
    · set θ := Real.arccos ⟪(u i : E3), (v : E3)⟫
      have hgt : Real.cos (thetaPlus R) < ⟪(u i : E3), (v : E3)⟫ := by
        rw [real_inner_comm]; exact Metric.mem_openSphericalCap.mp hv
      have hθ_mem : θ ∈ Icc 0 (thetaPlus R) := ⟨Real.arccos_nonneg _, by
        rw [← Real.arccos_cos hθp_nn hθp_le_pi]
        exact Real.arccos_le_arccos hgt.le⟩
      have huv : ⟪(u i : E3), (v : E3)⟫ = Real.cos θ :=
        inner_eq_cos_arccos (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)
      have hL_le := lProfile_le_radialFun_of_half_lt hw' hsub' (by linarith) hR_lt (hu_mem i)
        hθ_mem.1 (hθ_mem.2.trans hθp_le_pi) huv (aProfile_deriv_nonneg hR hθ_mem)
      exact tangentGap_monotoneOn hm_pos hs_pos.le (lProfile_mem_Icc hR hθ_mem).1
        ((lProfile_mem_Icc hR hθ_mem).1.trans hL_le) hL_le
  have hCm_ge : ∀ i : Fin 4, 2 * Real.pi * iMinus R ≤ ∫ v in Cm i, G (ρ v) ∂σ := fun i ↦ by
    have hcontU : Continuous (uProfile R) := by
      change Continuous (fun t ↦ Real.sqrt (1 - R ^ 2 * Real.sin t ^ 2) - R * Real.cos t)
      fun_prop
    have hu_nn : ∀ t, 0 ≤ uProfile R t := fun t ↦ by
      rw [uProfile_def]
      have h1' : R * Real.cos t ≤ Real.sqrt (1 - R ^ 2 * Real.sin t ^ 2) := by
        have hsq : (R * Real.cos t) ^ 2 ≤ 1 - R ^ 2 * Real.sin t ^ 2 := by
          have hsc := Real.sin_sq_add_cos_sq t
          nlinarith [sq_nonneg R]
        exact Real.le_sqrt_of_sq_le hsq
      linarith
    have hcontG : ContinuousOn (fun θ ↦ G (uProfile R θ)) (Icc 0 θm) :=
      hG_cont.comp hcontU.continuousOn fun θ _ ↦ mem_Ici.mpr (hu_nn θ)
    have hcos_θm : Real.cos θm = cMinus R :=
      Real.cos_arccos (by linarith [hcMinus_mem.1]) hcMinus_mem.2
    have hcap := setIntegral_openSphericalCap_comp_arccos (-u i) hθm_nn hθm_le_pi hcontG
    rw [hcos_θm] at hcap
    rw [iMinus_def, ← hcap]
    simp_rw [coe_neg_sphere]
    refine setIntegral_mono_on ?_ hGρ_int.integrableOn
      (Metric.isOpen_openSphericalCap _ _).measurableSet fun v hv ↦ ?_
    · have hcont_comp : ContinuousOn
          (fun v : S2 ↦ G (uProfile R (Real.arccos ⟪-(u i : E3), (v : E3)⟫)))
          (Metric.closedSphericalCap (-(u i : E3)) (cMinus R)) := by
        refine hcontG.comp (Real.continuous_arccos.comp
          (continuous_const.inner continuous_subtype_val)).continuousOn fun v hv' ↦ ?_
        refine ⟨Real.arccos_nonneg _, ?_⟩
        exact Real.arccos_le_arccos
          (by rw [real_inner_comm]; exact Metric.mem_closedSphericalCap.mp hv')
      exact (hcont_comp.integrableOn_compact
        (Metric.isCompact_closedSphericalCap _ _)).mono_set
        (Metric.openSphericalCap_subset_closedSphericalCap _ _)
    · set θ := Real.arccos ⟪-(u i : E3), (v : E3)⟫
      have hgt : cMinus R < ⟪-(u i : E3), (v : E3)⟫ := by
        rw [real_inner_comm]; exact Metric.mem_openSphericalCap.mp hv
      have hθ_mem : θ ∈ Icc 0 θm := ⟨Real.arccos_nonneg _,
        Real.arccos_le_arccos hgt.le⟩
      have huv : ⟪-(u i : E3), (v : E3)⟫ = Real.cos θ :=
        inner_eq_cos_arccos (by rw [norm_neg]; exact norm_eq_of_mem_sphere _)
          (norm_eq_of_mem_sphere _)
      have hU_le : uProfile R θ ≤ sMid R := by
        rw [← uProfile_at_arccos_cMinus_eq hR]
        exact uProfile_monoOn hR_pos.le hR_lt.le ⟨hθ_mem.1, hθ_mem.2.trans hθm_le_pi⟩
          ⟨hθm_nn, hθm_le_pi⟩ hθ_mem.2
      have hrho_le := radialFun_le_uProfile hw' hsub' hR_lt (hu_mem i) huv
      exact tangentGap_antitoneOn hm_pos ⟨Convex.radialFun_nonneg _ _, hrho_le.trans hU_le⟩
        ⟨hu_nn θ, hU_le⟩ hrho_le
  have hsum_int_ge :
      8 * Real.pi * iMinus R +
        8 * Real.pi * ∫ θ in (0 : ℝ)..thetaPlus R, G (lProfile R θ) * Real.sin θ ≤
      ∫ v : S2, G (ρ v) ∂σ := by
    have h1' : 8 * Real.pi * ∫ θ in (0 : ℝ)..thetaPlus R, G (lProfile R θ) * Real.sin θ ≤
        ∑ i : Fin 4, ∫ v in Cp i, G (ρ v) ∂σ := by
      calc 8 * Real.pi * ∫ θ in (0 : ℝ)..thetaPlus R, G (lProfile R θ) * Real.sin θ
          = ∑ _i : Fin 4,
              (2 * Real.pi * ∫ θ in (0 : ℝ)..thetaPlus R, G (lProfile R θ) * Real.sin θ) := by
            simp; ring
        _ ≤ ∑ i : Fin 4, ∫ v in Cp i, G (ρ v) ∂σ := Finset.sum_le_sum fun i _ ↦ hCp_ge i
    have h2' : 8 * Real.pi * iMinus R ≤ ∑ i : Fin 4, ∫ v in Cm i, G (ρ v) ∂σ := by
      calc 8 * Real.pi * iMinus R = ∑ _i : Fin 4, (2 * Real.pi * iMinus R) := by simp; ring
        _ ≤ ∑ i : Fin 4, ∫ v in Cm i, G (ρ v) ∂σ := Finset.sum_le_sum fun i _ ↦ hCm_ge i
    linarith
  have hdenom_pos : 0 < 3 * tangentA (mMid R) (sMid R) - 2 := by
    rw [three_mul_tangentA_sub_two_eq (by linarith)]
    exact div_pos (by linarith) (by positivity)
  have htr := radial_transport_inequality hw' hsub' hR_lt hm_pos (by rw [mMid_def])
    hdenom_pos hG_cont (fun v _ ↦ two_mul_cube_div_sq_add_eq_tangentGap (mMid R) (sMid R) v)
  have hcomb :
      Real.pi * cBaseline R + pPlus R ≤ volume.real (K' : Set E3) := by
    have hstep1 :
        ((2 / 3 - 4 * tangentB (mMid R) (sMid R)) * Real.pi + 8 * Real.pi * iMinus R) /
            (3 * tangentA (mMid R) (sMid R) - 2) +
          8 * Real.pi * (∫ θ in (0 : ℝ)..thetaPlus R, G (lProfile R θ) * Real.sin θ) /
            (3 * tangentA (mMid R) (sMid R) - 2) ≤
          ((2 / 3 - 4 * tangentB (mMid R) (sMid R)) * Real.pi + ∫ v : S2, G (ρ v) ∂σ) /
            (3 * tangentA (mMid R) (sMid R) - 2) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
      linarith
    have hC := baseline_plus_antipodal_eq hR
    have hP := positive_cap_integral_ge hR
    linarith [htr, hstep1, hC, hP]
  rw [← volume_real_translateBody (-c) K]
  exact lt_of_lt_of_le (intermediate_lower_endpoint hR) hcomb

/-- **Sub-endpoint circumradius volume lower bound**: every convex body `K ⊆ ℝ³` of constant
width `1` with minimal circumradius `R ≤ RZero` (`0.610388`) satisfies
`1651 / 4000 < volume.real K`. -/
theorem volume_gt_target_of_circumradius_le_RZero
    {K : ConvexBody E3} (hw : K.HasConstantWidth 1)
    (hR : Metric.circumradius (K : Set E3)
      (Metric.circumcenter K.nonempty K.isCompact.isBounded) ≤ RZero) :
    (1651 / 4000 : ℝ) < volume.real (K : Set E3) := by
  rcases le_or_gt
      (Metric.circumradius (K : Set E3)
        (Metric.circumcenter K.nonempty K.isCompact.isBounded))
      ROne with hsmall | hmid
  · exact volume_gt_target_of_circumradius_le_ROne hw hsmall
  · exact volume_gt_target_of_ROne_le_circumradius_le_RZero hw hmid.le hR

end Papers.arxiv_2610_13964
