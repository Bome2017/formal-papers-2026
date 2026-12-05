/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Akshat Pandey, Parmest Roy,
   Sauvik Sen, "Entropy bounds, Geroch process, and the sign of deformation parameter",
   arXiv:2607.04905 (v1), https://arxiv.org/abs/2607.04905v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_04905/README.md.
-/

public import Papers.arxiv_2607_04905.UncertaintyAndSchwarzschild

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# `(2+1)`-Dimensional BTZ Lorentzian Geometry, Geroch Process, and GUP-Deformed Entropy Bounds

Formalization of Sections III and IV (and Figure 1 scaling) of Bijan Bagchi, Akshat Pandey,
Parmest Roy, and Sauvik Sen, *Entropy bounds, Geroch process, and the sign of deformation
parameter* (`arXiv:2607.04905v1`, *Phys. Lett. B* 880 (2026) 140868;
`main.tex`).

## Main declarations

* **Section III — `(2+1)`-dimensional BTZ geometry and classical Bekenstein bound
  (`main.tex:282–427`, Eqs. (16)–(31))**:
  - `adsCosmologicalConstant`, `btzMetricFn`, `tendsto_btzMetricFn_div_ads` (`Eq. (17)`).
  - `btzExteriorOpens`, `btzBilin`, `btzMetricMatrix`, `btzBilin_eq_matrix`,
    `btzLorentzianMetric`, `isLorentzianMetric_btz`, `btzTimeOrientation` (`Eq. (16)`).
  - `btzHorizonRadius`, `btzMetricFn_zero_J_eq_horizon`, `btzMetricFn_zero_J_eq_zero_iff`,
    `btzMetricFn_zero_J_pos_iff`, `btzArea`, `btzHorizonCircumference_integral`, `btzEntropy`,
    `btzEntropy_eq_area_bound`, `btzRedshift`, `btzRedshift_eq_killing_norm` (`Eqs. (18)–(20)`).
  - `btzMetricFn_nearHorizon_decomp`, `tendsto_btzMetricFn_nearHorizon_ratio`,
    `tendsto_btzRedshift_nearHorizon_ratio`, `btzProperDistNearHorizon_integral`,
    `btzProperDistExact`, `btzProperDistExact_bounds`, `tendsto_btzProperDistExact_ratio`,
    `tendsto_btzRedshift_div_properDistExact`, `btz_nearHorizon_redshift_of_properDist`
    (`Eqs. (21)–(25)`).
  - `btzDeltaMMin`, `hasDerivAt_btzEntropy`, `btzDeltaSMin`, `btzDeltaSMin_eq_bekenstein`,
    `btz_bekenstein_bound_of_gsl` (`Eqs. (26)–(31)`).
* **Section IV — Influence of GUP in `(2+1)` dimensions & Figure 1 scaling (`main.tex:431–523`,
  Eqs. (32)–(37))**:
  - `btzEffectiveMass`, `hasDerivAt_btzEffectiveMass` (`Eq. (32)`).
  - `btzDeltaMMinGup`, `btzEntropyGup`, `hasDerivAt_btzEntropyGup` (`Eqs. (33)–(35)`).
  - `btzDeltaSMinGup`, `btzGupBound`, `btzDeltaSMinGup_eq_deriv_effectiveMass`,
    `btzDeltaSMinGup_eq_btzGupBound`, `btz_gup_bound_of_gsl`, `btzGupBound_zero_beta`,
    `tendsto_btzGupBound_zero_beta`, `btzGupBound_sign_dichotomy` (`Eqs. (36)–(37)`).
  - `horizonMinMass3D`, `le_btzHorizonRadius_iff`, `btzGupBound_horizonMinMass3D`,
    `btz_universal_bound_of_neg`, `isLeast_btzGupBound_of_pos`, `sInf_btzGupBound_of_pos`,
    `btzDimensionlessCurve`, `btzDimensionlessCurve_sub_id`, `tendsto_btzDimensionlessCurve_sub_id`
    (`main.tex:112, 505–523`, `Fig. 1`).
  - `exists_joint_schwarzschild_btz_gup_witness` (joint non-degenerate intended-domain witness).

## Source correspondence

* `main.tex` (`arXiv:2607.04905v1`):
  - `main.tex:290–298` (`\label{1}`, `Eqs. (16)–(17)`): `adsCosmologicalConstant`,
    `btzMetricFn`, `tendsto_btzMetricFn_div_ads`, `btzBilin`, `btzLorentzianMetric`,
    `isLorentzianMetric_btz`, `btzTimeOrientation`.
  - `main.tex:302–326` (`\label{3}`,
    `Eqs. (18)–(20)`): `btzHorizonRadius`, `btzMetricFn_zero_J_eq_horizon`, `btzArea`,
    `btzHorizonCircumference_integral`, `btzEntropy`, `btzEntropy_eq_area_bound`, `btzRedshift`.
  - `main.tex:329–373` (`\label{eq:btz_near_horizon_f}`, `Eqs. (21)–(25)`):
    `btzMetricFn_nearHorizon_decomp`, `tendsto_btzMetricFn_nearHorizon_ratio`,
    `tendsto_btzRedshift_nearHorizon_ratio`, `btzProperDistNearHorizon_integral`,
    `btzProperDistExact`, `tendsto_btzProperDistExact_ratio`,
    `tendsto_btzRedshift_div_properDistExact`, `btz_nearHorizon_redshift_of_properDist`.
  - `main.tex:375–427` (`\label{eq:btz_entropy_increase_general}`, `Eqs. (26)–(31)`):
    `btzDeltaMMin`,
    `hasDerivAt_btzEntropy`, `btzDeltaSMin`, `btzDeltaSMin_eq_bekenstein`,
    `btz_bekenstein_bound_of_gsl`.
  - `main.tex:433–495` (`Eqs. (32)–(37)`): `btzEffectiveMass`, `hasDerivAt_btzEffectiveMass`,
    `btzDeltaMMinGup`, `btzEntropyGup`, `hasDerivAt_btzEntropyGup`, `btzDeltaSMinGup`,
    `btzGupBound`, `btzDeltaSMinGup_eq_deriv_effectiveMass`, `btzDeltaSMinGup_eq_btzGupBound`,
    `btz_gup_bound_of_gsl`.
  - `main.tex:496–523`: `btzGupBound_zero_beta`,
    `tendsto_btzGupBound_zero_beta`, `btzGupBound_sign_dichotomy`, `horizonMinMass3D`,
    `btzGupBound_horizonMinMass3D`, `btz_universal_bound_of_neg`, `isLeast_btzGupBound_of_pos`,
    `btzDimensionlessCurve`, `btzDimensionlessCurve_sub_id`,
    `tendsto_btzDimensionlessCurve_sub_id`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2607_04905

/-! ### 1. `(2+1)`-Dimensional Rotating BTZ Lorentzian Spacetime (`§3`, Eqs. (16)–(20)) -/

/-- Negative cosmological constant `Λ = -1 / l ^ 2` of `(2+1)`-dimensional anti-de Sitter space
with curvature radius `l` (`main.tex:294`). -/
def adsCosmologicalConstant (l : ℝ) : ℝ := -1 / l ^ 2

/-- Unfolding identity for `adsCosmologicalConstant`. -/
theorem adsCosmologicalConstant_def (l : ℝ) : adsCosmologicalConstant l = -1 / l ^ 2 := by rfl

/-- Rotating BTZ metric lapse function `f(r) = -8 * G * M + r ^ 2 / l ^ 2 + (4 * G * J) ^ 2 / r ^ 2`
(`\label{2}`, `Eq. (17)`). -/
def btzMetricFn (l G M J r : ℝ) : ℝ :=
  -8 * G * M + r ^ 2 / l ^ 2 + (4 * G * J) ^ 2 / r ^ 2

/-- Unfolding identity for `btzMetricFn`. -/
theorem btzMetricFn_def (l G M J r : ℝ) :
    btzMetricFn l G M J r = -8 * G * M + r ^ 2 / l ^ 2 + (4 * G * J) ^ 2 / r ^ 2 := by rfl

/-- Asymptotic anti-de Sitter behavior `f(r) / (r ^ 2 / l ^ 2) → 1` as `r → ∞` (`\label{2}`,
`Eq. (17)`). -/
theorem tendsto_btzMetricFn_div_ads {l : ℝ} (hl : l ≠ 0) (G M J : ℝ) :
    Tendsto (fun r ↦ btzMetricFn l G M J r / (r ^ 2 / l ^ 2)) atTop (𝓝 1) := by
  have hpow2 : Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  have hpow4 : Tendsto (fun r : ℝ ↦ (r ^ 4)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  have hlin : Tendsto
      (fun r : ℝ ↦ 1 - 8 * G * M * l ^ 2 * (r ^ 2)⁻¹ + (4 * G * J) ^ 2 * l ^ 2 * (r ^ 4)⁻¹)
      atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hpow2.const_mul (8 * G * M * l ^ 2))
    have h2 := h1.add (hpow4.const_mul ((4 * G * J) ^ 2 * l ^ 2))
    simpa using h2
  refine hlin.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [btzMetricFn_def]
  field_simp [hl, hr.ne']
  ring

/-- Open exterior coordinate domain `{(t, r, φ) ∈ ℝ³ | 0 < r ∧ 0 < f(r)}` of the rotating BTZ
spacetime. -/
def btzExteriorOpens (l G M J : ℝ) : TopologicalSpace.Opens (Fin 3 → ℝ) where
  carrier := {x : Fin 3 → ℝ | 0 < x 1 ∧ 0 < btzMetricFn l G M J (x 1)}
  is_open' := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have h1 : {y : Fin 3 → ℝ | 0 < y 1} ∈ 𝓝 x :=
      (isOpen_Ioi.preimage (continuous_apply 1)).mem_nhds hx.1
    have hcont2 : ContinuousAt (fun y : Fin 3 → ℝ ↦ btzMetricFn l G M J (y 1)) x := by
      unfold btzMetricFn
      have cy1 : ContinuousAt (fun y : Fin 3 → ℝ ↦ y 1) x := (continuous_apply 1).continuousAt
      exact (continuousAt_const.add ((cy1.pow 2).div_const (l ^ 2))).add
        (continuousAt_const.div (cy1.pow 2) (pow_ne_zero 2 hx.1.ne'))
    have h2 : {y : Fin 3 → ℝ | 0 < btzMetricFn l G M J (y 1)} ∈ 𝓝 x :=
      hcont2.preimage_mem_nhds (Ioi_mem_nhds hx.2)
    exact Filter.inter_mem h1 h2

@[simp, grind =]
theorem mem_btzExteriorOpens_iff {l G M J : ℝ} {x : Fin 3 → ℝ} :
    x ∈ btzExteriorOpens l G M J ↔ 0 < x 1 ∧ 0 < btzMetricFn l G M J (x 1) := Iff.rfl

/-- Continuous bilinear form on `Fin 3 → ℝ` representing the rotating BTZ metric
`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² (dφ - (4 * G * J / r²) dt)²` at `x = (t, r, φ)`
(`\label{1}`, `Eq. (16)`). -/
def btzBilin (l G M J : ℝ) (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  let π0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let π1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let π2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  let η := π2 - (4 * G * J / (x 1) ^ 2) • π0
  (-btzMetricFn l G M J (x 1)) • π0.smulRight π0 +
    (btzMetricFn l G M J (x 1))⁻¹ • π1.smulRight π1 +
    ((x 1) ^ 2) • η.smulRight η

/-- Explicit coordinate formula for `btzBilin` matching `Eq. (16)`. -/
@[simp, grind =]
theorem btzBilin_apply (l G M J : ℝ) (x v w : Fin 3 → ℝ) :
    btzBilin l G M J x v w =
      -btzMetricFn l G M J (x 1) * (v 0 * w 0) +
        (btzMetricFn l G M J (x 1))⁻¹ * (v 1 * w 1) +
        (x 1) ^ 2 * ((v 2 - 4 * G * J / (x 1) ^ 2 * v 0) *
          (w 2 - 4 * G * J / (x 1) ^ 2 * w 0)) := by
  simp only [btzBilin, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- Coordinate matrix of the rotating BTZ metric in `(t, r, φ)` coordinates (`\label{1}`,
`Eq. (16)`). -/
def btzMetricMatrix (l G M J : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-btzMetricFn l G M J (x 1) + (4 * G * J) ^ 2 / (x 1) ^ 2, 0, -4 * G * J],
    ![0, (btzMetricFn l G M J (x 1))⁻¹, 0],
    ![-4 * G * J, 0, (x 1) ^ 2]]

private theorem vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

/-- When `r ≠ 0`, `btzBilin` agrees with the matrix bilinear pairing of `btzMetricMatrix`. -/
theorem btzBilin_eq_matrix (l G M J : ℝ) {x : Fin 3 → ℝ} (hr : x 1 ≠ 0) (v w : Fin 3 → ℝ) :
    btzBilin l G M J x v w = v ⬝ᵥ (btzMetricMatrix l G M J x *ᵥ w) := by
  rw [btzBilin_apply]
  simp only [btzMetricMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
  have hrot : (x 1) ^ 2 * ((v 2 - 4 * G * J / (x 1) ^ 2 * v 0) *
      (w 2 - 4 * G * J / (x 1) ^ 2 * w 0)) =
      (x 1) ^ 2 * (v 2 * w 2) - 4 * G * J * (v 0 * w 2 + v 2 * w 0) +
        (4 * G * J) ^ 2 / (x 1) ^ 2 * (v 0 * w 0) := by
    field_simp [hr]; ring
  rw [hrot]; ring

private theorem contDiffOn_btzBilin (l G M J : ℝ) :
    ContDiffOn ℝ ∞ (btzBilin l G M J) (btzExteriorOpens l G M J) := by
  intro x hx
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : btzMetricFn l G M J (x 1) ≠ 0 := hx.2.ne'
  let π0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let π1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let π2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have cx1 : ContDiffAt ℝ ∞ (fun y : Fin 3 → ℝ ↦ y 1) x := π1.contDiff.contDiffAt
  have cfn : ContDiffAt ℝ ∞ (fun y : Fin 3 → ℝ ↦ btzMetricFn l G M J (y 1)) x :=
    (contDiffAt_const.add ((cx1.pow 2).div_const (l ^ 2))).add
      (contDiffAt_const.div (cx1.pow 2) (pow_ne_zero 2 hr))
  have csmul : ContDiffAt ℝ ∞
      (fun y : Fin 3 → ℝ ↦
        (π2 - (4 * G * J / (y 1) ^ 2) • π0).smulRight
          (π2 - (4 * G * J / (y 1) ^ 2) • π0)) x := by
    have hexpand :
        (fun y : Fin 3 → ℝ ↦
          (π2 - (4 * G * J / (y 1) ^ 2) • π0).smulRight
            (π2 - (4 * G * J / (y 1) ^ 2) • π0)) =
        fun y : Fin 3 → ℝ ↦
          π2.smulRight π2 -
            (4 * G * J / (y 1) ^ 2) • (π2.smulRight π0 + π0.smulRight π2) +
            ((4 * G * J / (y 1) ^ 2) ^ 2) • (π0.smulRight π0) := by
      ext y v w
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul]
      ring
    rw [hexpand]
    have cq : ContDiffAt ℝ ∞ (fun y : Fin 3 → ℝ ↦ 4 * G * J / (y 1) ^ 2) x :=
      contDiffAt_const.div (cx1.pow 2) (pow_ne_zero 2 hr)
    have s1 := (contDiffAt_const (c := π2.smulRight π2)).sub
      (cq.smul (contDiffAt_const (c := π2.smulRight π0 + π0.smulRight π2)))
    exact s1.add ((cq.pow 2).smul (contDiffAt_const (c := π0.smulRight π0)))
  have t0 := cfn.neg.smul (contDiffAt_const (c := π0.smulRight π0))
  have t1 := (cfn.inv hf).smul (contDiffAt_const (c := π1.smulRight π1))
  have t2 := (cx1.pow 2).smul csmul
  have tall : ContDiffAt ℝ ∞ (btzBilin l G M J) x :=
    ((t0.add t1).add t2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact tall.contDiffWithinAt

/-- Smooth `(2+1)`-dimensional rotating BTZ Lorentzian metric on `btzExteriorOpens l G M J`. -/
def btzLorentzianMetric (l G M J : ℝ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 3 → ℝ)) (M := btzExteriorOpens l G M J) where
  toContMDiffSection :=
    openBilinSection (btzExteriorOpens l G M J) (btzBilin l G M J) (contDiffOn_btzBilin l G M J)
  symm x := ⟨fun v w ↦ by
    change openBilinSection (btzExteriorOpens l G M J) (btzBilin l G M J)
        (contDiffOn_btzBilin l G M J) x v w =
      openBilinSection (btzExteriorOpens l G M J) (btzBilin l G M J)
        (contDiffOn_btzBilin l G M J) x w v
    rw [openBilinSection_apply, openBilinSection_apply, btzBilin_apply, btzBilin_apply]; ring⟩
  nondegenerate x := by
    have hr : 0 < x.1 1 := x.2.1
    have hf : 0 < btzMetricFn l G M J (x.1 1) := x.2.2
    have hsep : ∀ u : Fin 3 → ℝ, (∀ w : Fin 3 → ℝ, btzBilin l G M J x.1 u w = 0) → u = 0 := by
      intro u hu
      have h1 := hu ![0, 1, 0]
      have h2 := hu ![0, 0, 1]
      have h0 := hu ![1, 0, 4 * G * J / (x.1 1) ^ 2]
      simp only [btzBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two,
        mul_zero, sub_zero, add_zero, zero_add, sub_self, mul_one] at h1 h2 h0
      have hu1 : u 1 = 0 := by nlinarith [inv_pos.mpr hf]
      have hu0 : u 0 = 0 := by nlinarith [hf]
      have hu2_shift : u 2 - 4 * G * J / (x.1 1) ^ 2 * u 0 = 0 := by
        nlinarith [sq_pos_of_pos hr]
      have hu2 : u 2 = 0 := by rw [hu0, mul_zero, sub_zero] at hu2_shift; exact hu2_shift
      ext i; fin_cases i <;> assumption
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · apply (openTangentEquiv x).injective
      rw [map_zero]
      refine hsep (openTangentEquiv x v) fun w ↦ ?_
      have h := hv ((openTangentEquiv x).symm w)
      change openBilinSection (btzExteriorOpens l G M J) (btzBilin l G M J)
        (contDiffOn_btzBilin l G M J) x v ((openTangentEquiv x).symm w) = 0 at h
      rwa [openBilinSection_apply, (openTangentEquiv x).apply_symm_apply] at h
    · apply (openTangentEquiv x).injective
      rw [map_zero]
      refine hsep (openTangentEquiv x v) fun w ↦ ?_
      have h := hv ((openTangentEquiv x).symm w)
      change openBilinSection (btzExteriorOpens l G M J) (btzBilin l G M J)
        (contDiffOn_btzBilin l G M J) x ((openTangentEquiv x).symm w) v = 0 at h
      rw [openBilinSection_apply, (openTangentEquiv x).apply_symm_apply] at h
      rw [btzBilin_apply] at h ⊢
      linarith

@[simp]
theorem btzLorentzianMetric_apply (l G M J : ℝ) (x : btzExteriorOpens l G M J)
    (v w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    btzLorentzianMetric l G M J x v w =
      btzBilin l G M J x.1 (openTangentEquiv x v) (openTangentEquiv x w) :=
  openBilinSection_apply (btzExteriorOpens l G M J) (btzBilin l G M J)
    (contDiffOn_btzBilin l G M J) x v w

/-- The rotating BTZ exterior metric has Lorentzian signature `(2, 1)` everywhere on
`btzExteriorOpens l G M J` (`\label{1}`, `Eq. (16)`). -/
theorem isLorentzianMetric_btz (l G M J : ℝ) :
    TauCeti.Manifold.IsLorentzianMetric 2 (btzLorentzianMetric l G M J) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]
  intro x
  have hr : 0 < x.1 1 := x.2.1
  have hf : 0 < btzMetricFn l G M J (x.1 1) := x.2.2
  set a0 := Real.sqrt (btzMetricFn l G M J (x.1 1))
  set a1 := (Real.sqrt (btzMetricFn l G M J (x.1 1)))⁻¹
  set a2 := x.1 1
  set Ω := 4 * G * J / (x.1 1) ^ 2
  have ha0 : a0 ≠ 0 := (Real.sqrt_pos.mpr hf).ne'
  have ha1 : a1 ≠ 0 := inv_ne_zero ha0
  have ha2 : a2 ≠ 0 := hr.ne'
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let Qstd : QuadraticForm ℝ ((ℝ × ℝ) × ℝ) := (Qsq.prod Qsq).prod (-Qsq)
  let Lcoord : (Fin 3 → ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
    { toFun := fun v ↦ ((a1 * v 1, a2 * (v 2 - Ω * v 0)), a0 * v 0)
      invFun := fun p ↦ ![p.2 / a0, p.1.1 / a1, p.1.2 / a2 + Ω * (p.2 / a0)]
      map_add' := fun u v ↦
        Prod.ext (Prod.ext (by simp; ring) (by simp; ring)) (by simp; ring)
      map_smul' := fun c v ↦
        Prod.ext (Prod.ext (by simp; ring) (by simp; ring)) (by simp; ring)
      left_inv := fun v ↦ by
        ext i; revert i
        rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
        refine ⟨by simp [mul_div_cancel_left₀, ha0], by simp [mul_div_cancel_left₀, ha1], ?_⟩
        change (a2 * (v 2 - Ω * v 0)) / a2 + Ω * ((a0 * v 0) / a0) = v 2
        rw [mul_div_cancel_left₀ _ ha2, mul_div_cancel_left₀ _ ha0]
        ring
      right_inv := fun p ↦ by
        rcases p with ⟨⟨p1, p2⟩, p0⟩
        ext
        · simp [div_eq_inv_mul, ha1]
        · simp only [Matrix.cons_val_zero, vec3_two]
          rw [add_sub_cancel_right, mul_div_cancel₀ _ ha2]
        · simp [mul_div_cancel₀, ha0] }
  let L : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
    (openTangentEquiv x).toLinearEquiv.trans Lcoord
  have heq : QuadraticMap.Equivalent
      (btzLorentzianMetric l G M J x).toBilinForm.toQuadraticMap Qstd := by
    refine ⟨{ toLinearEquiv := L, map_app' := fun v ↦ ?_ }⟩
    set v' : Fin 3 → ℝ := openTangentEquiv x v
    change (a1 * v' 1) * (a1 * v' 1) +
        (a2 * (v' 2 - Ω * v' 0)) * (a2 * (v' 2 - Ω * v' 0)) +
        -((a0 * v' 0) * (a0 * v' 0)) =
      btzLorentzianMetric l G M J x v v
    rw [btzLorentzianMetric_apply, btzBilin_apply]
    have hsq0 : a0 * a0 = btzMetricFn l G M J (x.1 1) := Real.mul_self_sqrt hf.le
    have hsq1 : a1 * a1 = (btzMetricFn l G M J (x.1 1))⁻¹ := by
      dsimp only [a1]; rw [← mul_inv, Real.mul_self_sqrt hf.le]
    dsimp only [a2, Ω, v']
    linear_combination
      (openTangentEquiv x v 1 * openTangentEquiv x v 1) * hsq1 -
        (openTangentEquiv x v 0 * openTangentEquiv x v 0) * hsq0
  have hpd : Qsq.PosDef := fun u hu ↦ mul_self_pos.mpr hu
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
    rw [hneg1, Module.finrank_self] at hsum; omega
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst, heq.sigPos_eq,
      QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, sigPos_neg, hpos1, hneg1]
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd, heq.sigNeg_eq,
      QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, sigNeg_neg, hpos1, hneg1]

private theorem contDiffOn_btzCorotatingVec (l G M J : ℝ) :
    ContDiffOn ℝ ∞ (fun x : Fin 3 → ℝ ↦ (![1, 0, 4 * G * J / (x 1) ^ 2] : Fin 3 → ℝ))
      (btzExteriorOpens l G M J) := by
  intro x hx
  refine (contDiffAt_pi.mpr ?_).contDiffWithinAt
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  refine ⟨contDiffAt_const, contDiffAt_const, ?_⟩
  change ContDiffAt ℝ ∞ (fun y : Fin 3 → ℝ ↦ 4 * G * J / (y 1) ^ 2) x
  exact contDiffAt_const.div
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff.contDiffAt
      (x := x)).pow 2)
    (pow_ne_zero 2 hx.1.ne')

/-- Canonical future corotating time orientation `∂_t + (4 * G * J / r²) ∂_φ` on the exterior BTZ
spacetime `btzExteriorOpens l G M J` (reducing to `∂_t = (1, 0, 0)` when `J = 0`). -/
def btzTimeOrientation (l G M J : ℝ) :
    TauCeti.Manifold.TimeOrientation (btzLorentzianMetric l G M J) where
  timeField :=
    openVecSection (btzExteriorOpens l G M J)
      (fun x ↦ ![1, 0, 4 * G * J / (x 1) ^ 2])
      (contDiffOn_btzCorotatingVec l G M J)
  timelike x := by
    rw [btzLorentzianMetric_apply, openTangentEquiv_openVecSection]
    simp only [btzBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two,
      mul_one, mul_zero, sub_self, add_zero]
    linarith [x.2.2]

/-- Horizon radius `r_BTZ = r_H = l * √(8 * G * M)` of the non-rotating (`J = 0`) BTZ black hole
(`main.tex:302, 324`). -/
def btzHorizonRadius (l G M : ℝ) : ℝ := l * Real.sqrt (8 * G * M)

/-- Unfolding identity for `btzHorizonRadius`. -/
theorem btzHorizonRadius_def (l G M : ℝ) :
    btzHorizonRadius l G M = l * Real.sqrt (8 * G * M) := by rfl

/-- Horizon factored representation `f(r) = (r ^ 2 - r_H ^ 2) / l ^ 2` for `J = 0`
(`\label{eq:btz_f_horizon}`, `Eq. (20)`). -/
theorem btzMetricFn_zero_J_eq_horizon {l G M : ℝ} (hl : l ≠ 0) (hG : 0 ≤ G) (hM : 0 ≤ M) (r : ℝ) :
    btzMetricFn l G M 0 r = (r ^ 2 - (btzHorizonRadius l G M) ^ 2) / l ^ 2 := by
  rw [btzMetricFn_def, btzHorizonRadius_def]
  have hsq : (l * Real.sqrt (8 * G * M)) ^ 2 = l ^ 2 * (8 * G * M) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hsq]
  field_simp [hl]; ring

/-- For `l > 0`, `G ≥ 0`, `M ≥ 0`, and `r ≥ 0`, the non-rotating BTZ lapse `f(r)` vanishes if and
only if `r = btzHorizonRadius l G M` (`main.tex:302`). -/
theorem btzMetricFn_zero_J_eq_zero_iff {l G M r : ℝ}
    (hl : 0 < l) (hG : 0 ≤ G) (hM : 0 ≤ M) (hr : 0 ≤ r) :
    btzMetricFn l G M 0 r = 0 ↔ r = btzHorizonRadius l G M := by
  rw [btzMetricFn_zero_J_eq_horizon hl.ne' hG hM, div_eq_zero_iff]
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl.ne'
  have hrH : 0 ≤ btzHorizonRadius l G M := by rw [btzHorizonRadius_def]; positivity
  simp only [hl2, or_false, sub_eq_zero]
  exact ⟨fun h ↦ by nlinarith [sq_eq_sq₀ hr hrH |>.mp h], fun h ↦ by rw [h]⟩

/-- For `l > 0`, `G ≥ 0`, `M ≥ 0`, and `r ≥ 0`, `0 < f(r)` holds if and only if `r > r_H`. -/
theorem btzMetricFn_zero_J_pos_iff {l G M r : ℝ}
    (hl : 0 < l) (hG : 0 ≤ G) (hM : 0 ≤ M) (hr : 0 ≤ r) :
    0 < btzMetricFn l G M 0 r ↔ btzHorizonRadius l G M < r := by
  rw [btzMetricFn_zero_J_eq_horizon hl.ne' hG hM, div_pos_iff_of_pos_right (pow_pos hl 2),
    sub_pos]
  have hrH : 0 ≤ btzHorizonRadius l G M := by rw [btzHorizonRadius_def]; positivity
  exact sq_lt_sq₀ hrH hr

/-- Horizon circumference ("area") `A_BTZ = 2 * π * l * √(8 * G * M)` of the non-rotating BTZ
black hole (`\label{3}`, `Eq. (18)`). -/
def btzArea (l G M : ℝ) : ℝ := 2 * Real.pi * l * Real.sqrt (8 * G * M)

/-- Unfolding identity for `btzArea`. -/
theorem btzArea_def (l G M : ℝ) : btzArea l G M = 2 * Real.pi * l * Real.sqrt (8 * G * M) := by rfl

/-- `btzArea` equals `2 * π * r_BTZ` (`\label{3}`, `Eq. (18)`). -/
theorem btzArea_eq_two_pi_radius (l G M : ℝ) :
    btzArea l G M = 2 * Real.pi * btzHorizonRadius l G M := by
  rw [btzArea_def, btzHorizonRadius_def]; ring

/-- Arc-length integral of the angular Killing vector `∂_φ = (0, 0, 1)` along the BTZ horizon circle
`φ ∈ [0, 2π]` equals `btzArea l G M` (`\label{3}`, `Eq. (18)`). -/
theorem btzHorizonCircumference_integral {l : ℝ} (hl : 0 ≤ l) (G M t : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt (btzBilin l G M 0 ![t, btzHorizonRadius l G M, φ] ![0, 0, 1] ![0, 0, 1])) =
      btzArea l G M := by
  have hrH : 0 ≤ btzHorizonRadius l G M := by rw [btzHorizonRadius_def]; positivity
  have hconst : ∀ φ : ℝ,
      Real.sqrt (btzBilin l G M 0 ![t, btzHorizonRadius l G M, φ] ![0, 0, 1] ![0, 0, 1]) =
        btzHorizonRadius l G M := fun φ ↦ by
    simp only [btzBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two,
      mul_zero, sub_zero, add_zero, zero_add, mul_one]
    exact Real.sqrt_sq hrH
  simp only [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    btzArea_eq_two_pi_radius]

/-- Bekenstein--Hawking entropy `S_BTZ = (π * l / 2) * √(8 * M / G)` of the non-rotating BTZ black
hole (`\label{3}`, `Eqs. (18), (28)`). -/
def btzEntropy (l G M : ℝ) : ℝ := (Real.pi * l / 2) * Real.sqrt (8 * M / G)

/-- Unfolding identity for `btzEntropy`. -/
theorem btzEntropy_def (l G M : ℝ) :
    btzEntropy l G M = (Real.pi * l / 2) * Real.sqrt (8 * M / G) := by rfl

/-- `btzEntropy` equals the Bekenstein--Hawking area formula `A_BTZ / (4 * G)` (`\label{3}`,
`Eq. (18)`). -/
theorem btzEntropy_eq_area_bound {G : ℝ} (hG : 0 < G) (l M : ℝ) :
    holographicAreaBound G (btzArea l G M) = btzEntropy l G M := by
  rw [holographicAreaBound_def, btzArea_def, btzEntropy_def]
  have hsq : Real.sqrt (8 * G * M) = G * Real.sqrt (8 * M / G) := by
    calc Real.sqrt (8 * G * M)
        = Real.sqrt (G ^ 2 * (8 * M / G)) := by
            congr 1; field_simp [hG.ne']
      _ = G * Real.sqrt (8 * M / G) := by
            rw [Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq hG.le]
  rw [hsq]; field_simp [hG.ne']; ring

/-- Redshift factor `Λ(r) = √(f(r))` of the non-rotating BTZ metric (`\label{eq:redshift_factor}`,
`Eq. (19)`). -/
def btzRedshift (l G M r : ℝ) : ℝ := Real.sqrt (btzMetricFn l G M 0 r)

/-- Unfolding identity for `btzRedshift`. -/
theorem btzRedshift_def (l G M r : ℝ) :
    btzRedshift l G M r = Real.sqrt (btzMetricFn l G M 0 r) := by
  rfl

/-- `btzRedshift` equals the Lorentzian norm `√(-g(∂_t, ∂_t))` of the static Killing vector
`∂_t = (1, 0, 0)`. -/
theorem btzRedshift_eq_killing_norm (l G M t r φ : ℝ) :
    Real.sqrt (-btzBilin l G M 0 ![t, r, φ] ![1, 0, 0] ![1, 0, 0]) = btzRedshift l G M r := by
  simp [btzBilin_apply, btzRedshift_def, vec3_two]

/-! ### 2. Near-Horizon BTZ Proper Distance & Bekenstein Bound (`§3`, Eqs. (21)–(31)) -/

/-- Exact near-horizon quadratic identity
`f(r_H + ε) = 2 * r_H * ε / l ^ 2 + ε ^ 2 / l ^ 2` (`\label{eq:btz_near_horizon_f}`, `Eq. (22)`). -/
theorem btzMetricFn_nearHorizon_decomp {l G M : ℝ} (hl : l ≠ 0) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (ε : ℝ) :
    btzMetricFn l G M 0 (btzHorizonRadius l G M + ε) =
      2 * btzHorizonRadius l G M * ε / l ^ 2 + ε ^ 2 / l ^ 2 := by
  rw [btzMetricFn_zero_J_eq_horizon hl hG hM]
  ring

/-- Leading-order near-horizon asymptotic `f(r_H + ε) / (2 * r_H * ε / l ^ 2) → 1` as `ε → 0⁺`
(`\label{eq:btz_near_horizon_f}`, `Eq. (22)`). -/
theorem tendsto_btzMetricFn_nearHorizon_ratio {l G M : ℝ} (hl : 0 < l) (hG : 0 < G) (hM : 0 < M) :
    Tendsto
      (fun ε ↦ btzMetricFn l G M 0 (btzHorizonRadius l G M + ε) /
        (2 * btzHorizonRadius l G M * ε / l ^ 2))
      (𝓝[>] 0) (𝓝 1) := by
  set r_H := btzHorizonRadius l G M
  have hrH : 0 < r_H := by dsimp [r_H]; rw [btzHorizonRadius_def]; positivity
  have hlin : Tendsto (fun ε : ℝ ↦ 1 + ε / (2 * r_H)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ 1 + ε / (2 * r_H)) 0 :=
      continuousAt_const.add (continuousAt_id.div_const (2 * r_H))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine hlin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [btzMetricFn_nearHorizon_decomp hl.ne' hG.le hM.le ε]
  field_simp [hl.ne', hrH.ne', hε.ne']
  ring

/-- Near-horizon redshift asymptotic `Λ(r_H + ε) / √(2 * r_H * ε / l ^ 2) → 1` as `ε → 0⁺`
(`\label{eq:btz_near_horizon_redshift}`, `Eq. (23)`). -/
theorem tendsto_btzRedshift_nearHorizon_ratio {l G M : ℝ} (hl : 0 < l) (hG : 0 < G) (hM : 0 < M) :
    Tendsto
      (fun ε ↦ btzRedshift l G M (btzHorizonRadius l G M + ε) /
        Real.sqrt (2 * btzHorizonRadius l G M * ε / l ^ 2))
      (𝓝[>] 0) (𝓝 1) := by
  have h1 := (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp
    (tendsto_btzMetricFn_nearHorizon_ratio hl hG hM)
  rw [Real.sqrt_one] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hrH : 0 < btzHorizonRadius l G M := by rw [btzHorizonRadius_def]; positivity
  have hpos : 0 ≤ btzMetricFn l G M 0 (btzHorizonRadius l G M + ε) := by
    rw [btzMetricFn_nearHorizon_decomp hl.ne' hG.le hM.le ε]; positivity
  rw [Function.comp_apply, Real.sqrt_div hpos, btzRedshift_def]

/-- Exact evaluation of the leading near-horizon proper-distance integral
`∫_0^ε dε' / √(2 * r_H * ε' / l ^ 2) = √(2 * l ^ 2 * ε / r_H)` (`\label{eq:btz_proper_distance}`,
`Eq. (24)`). -/
theorem btzProperDistNearHorizon_integral {l r_H ε : ℝ} (hl : 0 < l) (hrH : 0 < r_H) (hε : 0 ≤ ε) :
    (∫ u in (0 : ℝ)..ε, 1 / Real.sqrt (2 * r_H * u / l ^ 2)) =
      Real.sqrt (2 * l ^ 2 * ε / r_H) := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp
  have hrpow_val : (∫ u in (0 : ℝ)..ε, u ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt ε := by
    rw [integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num), sub_zero,
      show (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    ring
  have hcongr : (∫ u in (0 : ℝ)..ε, 1 / Real.sqrt (2 * r_H * u / l ^ 2)) =
      ∫ u in (0 : ℝ)..ε, (l / Real.sqrt (2 * r_H)) * u ^ (-(1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_of_le hε_pos.le, intervalIntegral.integral_of_le hε_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hu_pos : 0 < u := hu.1
    have h1 : 2 * r_H * u / l ^ 2 = (2 * r_H / l ^ 2) * u := by ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq hl.le,
      Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow]
    field_simp [hl.ne', (Real.sqrt_pos.mpr (mul_pos two_pos hrH)).ne',
      (Real.sqrt_pos.mpr hu_pos).ne']
  rw [hcongr, intervalIntegral.integral_const_mul, hrpow_val]
  have hsq : (l / Real.sqrt (2 * r_H)) * (2 * Real.sqrt ε) =
      Real.sqrt ((2 * l / Real.sqrt (2 * r_H)) ^ 2 * ε) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  rw [hsq]
  congr 1
  have h2r : (Real.sqrt (2 * r_H)) ^ 2 = 2 * r_H := Real.sq_sqrt (by positivity)
  calc (2 * l / Real.sqrt (2 * r_H)) ^ 2 * ε
      = 4 * l ^ 2 * ε / (Real.sqrt (2 * r_H)) ^ 2 := by ring
    _ = 4 * l ^ 2 * ε / (2 * r_H) := by rw [h2r]
    _ = 2 * l ^ 2 * ε / r_H := by field_simp [hrH.ne']; ring

/-- Exact improper radial proper-distance integral `∫_{r_H}^{r_H + ε} dr / √(f(r))` of the
non-rotating BTZ spacetime (`\label{eq:btz_proper_distance}`, `Eq. (24)`). -/
def btzProperDistExact (l G M ε : ℝ) : ℝ :=
  ∫ r in btzHorizonRadius l G M..(btzHorizonRadius l G M + ε),
    1 / Real.sqrt (btzMetricFn l G M 0 r)

/-- Exact two-sided sandwich bounds on `btzProperDistExact`:
`√(4 * l ^ 2 * ε / (2 * r_H + ε)) ≤ btzProperDistExact l G M ε ≤ √(2 * l ^ 2 * ε / r_H)`. -/
theorem btzProperDistExact_bounds {l G M ε : ℝ} (hl : 0 < l) (hG : 0 < G) (hM : 0 < M)
    (hε : 0 ≤ ε) :
    Real.sqrt (4 * l ^ 2 * ε / (2 * btzHorizonRadius l G M + ε)) ≤ btzProperDistExact l G M ε ∧
      btzProperDistExact l G M ε ≤ Real.sqrt (2 * l ^ 2 * ε / btzHorizonRadius l G M) := by
  set r_H := btzHorizonRadius l G M
  have hrH : 0 < r_H := by dsimp [r_H]; rw [btzHorizonRadius_def]; positivity
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp [btzProperDistExact]
  have hshift : btzProperDistExact l G M ε =
      ∫ u in (0 : ℝ)..ε, 1 / Real.sqrt (btzMetricFn l G M 0 (r_H + u)) := by
    rw [btzProperDistExact]
    simpa [add_comm] using
      (intervalIntegral.integral_comp_add_right
        (fun r ↦ 1 / Real.sqrt (btzMetricFn l G M 0 r)) r_H (a := 0) (b := ε)).symm
  rw [hshift]
  have hrpow_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 ε :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hrpow_val : (∫ u in (0 : ℝ)..ε, u ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt ε := by
    rw [integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num), sub_zero,
      show (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    ring
  have hcongr_u : ∀ u > (0 : ℝ),
      1 / Real.sqrt (btzMetricFn l G M 0 (r_H + u)) =
        (l / Real.sqrt (2 * r_H + u)) * u ^ (-(1 / 2 : ℝ)) := by
    intro u hu_pos
    have h2u : 0 < 2 * r_H + u := by linarith
    have hf_eq : btzMetricFn l G M 0 (r_H + u) = ((2 * r_H + u) / l ^ 2) * u := by
      rw [btzMetricFn_nearHorizon_decomp hl.ne' hG.le hM.le u]; ring
    rw [hf_eq, Real.sqrt_mul (by positivity), Real.sqrt_div h2u.le, Real.sqrt_sq hl.le,
      Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow]
    field_simp [hl.ne', (Real.sqrt_pos.mpr h2u).ne', (Real.sqrt_pos.mpr hu_pos).ne']
  have hcont : ContinuousOn (fun u : ℝ ↦ l / Real.sqrt (2 * r_H + u)) (Set.uIcc 0 ε) := by
    rw [Set.uIcc_of_le hε_pos.le]
    intro u hu
    have hinner_cont : ContinuousAt (fun v : ℝ ↦ 2 * r_H + v) u :=
      (continuous_const.add continuous_id).continuousAt
    exact (continuousAt_const.div
      (Real.continuous_sqrt.continuousAt.comp hinner_cont)
      (Real.sqrt_pos.mpr (by linarith [hu.1])).ne').continuousWithinAt
  have hint_prod : IntervalIntegrable
      (fun u : ℝ ↦ (l / Real.sqrt (2 * r_H + u)) * u ^ (-(1 / 2 : ℝ))) volume 0 ε :=
    hrpow_int.continuousOn_mul hcont
  have hint_eq : (∫ u in (0 : ℝ)..ε, 1 / Real.sqrt (btzMetricFn l G M 0 (r_H + u))) =
      ∫ u in (0 : ℝ)..ε, (l / Real.sqrt (2 * r_H + u)) * u ^ (-(1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_of_le hε_pos.le, intervalIntegral.integral_of_le hε_pos.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ hcongr_u u hu.1
  rw [hint_eq]
  have hlo : (∫ u in (0 : ℝ)..ε, (l / Real.sqrt (2 * r_H + ε)) * u ^ (-(1 / 2 : ℝ))) ≤
      ∫ u in (0 : ℝ)..ε, (l / Real.sqrt (2 * r_H + u)) * u ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_mono_on hε_pos.le (hrpow_int.const_mul _) hint_prod
      fun u hu ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu.1 _)
    exact div_le_div_of_nonneg_left hl.le (Real.sqrt_pos.mpr (by linarith [hu.1]))
      (Real.sqrt_le_sqrt (by linarith [hu.2]))
  have hhi : (∫ u in (0 : ℝ)..ε, (l / Real.sqrt (2 * r_H + u)) * u ^ (-(1 / 2 : ℝ))) ≤
      ∫ u in (0 : ℝ)..ε, (l / Real.sqrt (2 * r_H)) * u ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_mono_on hε_pos.le hint_prod (hrpow_int.const_mul _)
      fun u hu ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu.1 _)
    exact div_le_div_of_nonneg_left hl.le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by linarith [hu.1]))
  rw [intervalIntegral.integral_const_mul, hrpow_val] at hlo hhi
  constructor
  · refine le_trans ?_ hlo
    apply le_of_eq
    have h2e : 0 < 2 * r_H + ε := by linarith
    calc Real.sqrt (4 * l ^ 2 * ε / (2 * r_H + ε))
        = Real.sqrt ((2 * l) ^ 2 * ε) / Real.sqrt (2 * r_H + ε) := by
            rw [Real.sqrt_div (by positivity)]; ring_nf
      _ = (l / Real.sqrt (2 * r_H + ε)) * (2 * Real.sqrt ε) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  · refine hhi.trans ?_
    apply le_of_eq
    calc (l / Real.sqrt (2 * r_H)) * (2 * Real.sqrt ε)
        = Real.sqrt ((2 * l) ^ 2 * ε) / Real.sqrt (2 * r_H) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
      _ = Real.sqrt (4 * l ^ 2 * ε / (2 * r_H)) := by
            rw [← Real.sqrt_div (by positivity)]; ring_nf
      _ = Real.sqrt (2 * l ^ 2 * ε / r_H) := by
            congr 1; field_simp [hrH.ne']; ring

/-- Near-horizon asymptotic equivalence
`btzProperDistExact l G M ε / √(2 * l ^ 2 * ε / r_H) → 1` as `ε → 0⁺`
(`\label{eq:btz_proper_distance}`, `Eq. (24)`). -/
theorem tendsto_btzProperDistExact_ratio {l G M : ℝ} (hl : 0 < l) (hG : 0 < G) (hM : 0 < M) :
    Tendsto
      (fun ε ↦ btzProperDistExact l G M ε /
        Real.sqrt (2 * l ^ 2 * ε / btzHorizonRadius l G M))
      (𝓝[>] 0) (𝓝 1) := by
  set r_H := btzHorizonRadius l G M
  have hrH : 0 < r_H := by dsimp [r_H]; rw [btzHorizonRadius_def]; positivity
  have hbot : Tendsto (fun ε : ℝ ↦ Real.sqrt (2 * r_H / (2 * r_H + ε))) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (2 * r_H / (2 * r_H + ε))) 0 :=
      Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by positivity))
    simpa [div_self (mul_pos two_pos hrH).ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbot tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hden : 0 < Real.sqrt (2 * l ^ 2 * ε / r_H) := Real.sqrt_pos.mpr (by positivity)
    rw [le_div_iff₀ hden]
    have hmul_eq : Real.sqrt (2 * r_H / (2 * r_H + ε)) * Real.sqrt (2 * l ^ 2 * ε / r_H) =
        Real.sqrt (4 * l ^ 2 * ε / (2 * r_H + ε)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      have h2e : 2 * r_H + ε ≠ 0 := (by linarith : 0 < 2 * r_H + ε).ne'
      field_simp [hrH.ne', h2e]; ring
    rw [hmul_eq]
    exact (btzProperDistExact_bounds hl hG hM hε.le).1
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hden : 0 < Real.sqrt (2 * l ^ 2 * ε / r_H) := Real.sqrt_pos.mpr (by positivity)
    exact (div_le_one hden).mpr (btzProperDistExact_bounds hl hG hM hε.le).2

/-- Exact near-horizon asymptotic justifying `Eq. (25)`:
`btzRedshift l G M (r_H + ε) / ((√(8 * G * M) / l) * btzProperDistExact l G M ε) → 1`
as `ε → 0⁺`. -/
theorem tendsto_btzRedshift_div_properDistExact {l G M : ℝ} (hl : 0 < l) (hG : 0 < G)
    (hM : 0 < M) :
    Tendsto
      (fun ε ↦ btzRedshift l G M (btzHorizonRadius l G M + ε) /
        ((Real.sqrt (8 * G * M) / l) * btzProperDistExact l G M ε))
      (𝓝[>] 0) (𝓝 1) := by
  have h1 := tendsto_btzRedshift_nearHorizon_ratio hl hG hM
  have h2 := (tendsto_btzProperDistExact_ratio hl hG hM).inv₀ one_ne_zero
  have hprod : Tendsto
      (fun ε : ℝ ↦
        (btzRedshift l G M (btzHorizonRadius l G M + ε) /
          Real.sqrt (2 * btzHorizonRadius l G M * ε / l ^ 2)) *
          (btzProperDistExact l G M ε /
            Real.sqrt (2 * l ^ 2 * ε / btzHorizonRadius l G M))⁻¹)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using h1.mul h2
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  set r_H := btzHorizonRadius l G M
  have hrH : 0 < r_H := by dsimp [r_H]; rw [btzHorizonRadius_def]; positivity
  have hp_pos : 0 < btzProperDistExact l G M ε :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (btzProperDistExact_bounds hl hG hM hε.le).1
  have hprod_sqrt :
      Real.sqrt (2 * r_H * ε / l ^ 2) =
        (Real.sqrt (8 * G * M) / l) * Real.sqrt (2 * l ^ 2 * ε / r_H) := by
    have hrH_eq : Real.sqrt (8 * G * M) / l = r_H / l ^ 2 := by
      dsimp [r_H]; rw [btzHorizonRadius_def]; field_simp [hl.ne']
    rw [hrH_eq]
    calc Real.sqrt (2 * r_H * ε / l ^ 2)
        = Real.sqrt ((r_H / l ^ 2) ^ 2 * (2 * l ^ 2 * ε / r_H)) := by
            congr 1; field_simp [hl.ne', hrH.ne']
      _ = (r_H / l ^ 2) * Real.sqrt (2 * l ^ 2 * ε / r_H) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs_ne : Real.sqrt (2 * l ^ 2 * ε / r_H) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hk_ne : Real.sqrt (8 * G * M) / l ≠ 0 := by positivity
  rw [hprod_sqrt]
  field_simp [hs_ne, hk_ne, hp_pos.ne']

/-- Algebraic elimination of `ε` between `Eq. (23)` and `Eq. (24)` producing `Eq. (25)`: for `R
= √(2 * l ^ 2 * ε / r_H)` with `r_H = l * √(8 * G * M)`,
`√(2 * r_H * ε / l ^ 2) = (r_H / l ^ 2) * R = (√(8 * G * M) / l) * R`. -/
theorem btz_nearHorizon_redshift_of_properDist {l G M ε R : ℝ}
    (hl : 0 < l) (hG : 0 < G) (hM : 0 < M)
    (hR : R = Real.sqrt (2 * l ^ 2 * ε / btzHorizonRadius l G M)) :
    Real.sqrt (2 * btzHorizonRadius l G M * ε / l ^ 2) =
        (btzHorizonRadius l G M / l ^ 2) * R ∧
      (btzHorizonRadius l G M / l ^ 2) * R = (Real.sqrt (8 * G * M) / l) * R := by
  set r_H := btzHorizonRadius l G M
  have hrH : 0 < r_H := by dsimp [r_H]; rw [btzHorizonRadius_def]; positivity
  constructor
  · rw [hR]
    calc Real.sqrt (2 * r_H * ε / l ^ 2)
        = Real.sqrt ((r_H / l ^ 2) ^ 2 * (2 * l ^ 2 * ε / r_H)) := by
            congr 1; field_simp [hl.ne', hrH.ne']
      _ = (r_H / l ^ 2) * Real.sqrt (2 * l ^ 2 * ε / r_H) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  · dsimp [r_H]; rw [btzHorizonRadius_def]; field_simp [hl.ne']

/-- Minimum delivered energy `δM_min = E * R * √(8 * G * M) / l` for the semiclassical BTZ Geroch
process (`Eq. (26)`). -/
def btzDeltaMMin (l G M E R : ℝ) : ℝ := E * R * Real.sqrt (8 * G * M) / l

/-- Unfolding identity for `btzDeltaMMin`. -/
theorem btzDeltaMMin_def (l G M E R : ℝ) :
    btzDeltaMMin l G M E R = E * R * Real.sqrt (8 * G * M) / l := by rfl

/-- Exact mass derivative `dS_BTZ / dM = (2 * π * l / G) * √(G / (8 * M))`
(`\label{eq:btz_entropy_derivative}`, `Eq. (29)`). -/
theorem hasDerivAt_btzEntropy {G M : ℝ} (l : ℝ) (hG : 0 < G) (hM : 0 < M) :
    HasDerivAt (btzEntropy l G) ((2 * Real.pi * l / G) * Real.sqrt (G / (8 * M))) M := by
  unfold btzEntropy
  have hinner : HasDerivAt (fun M' : ℝ ↦ 8 * M' / G) (8 / G) M := by
    have h1 := ((hasDerivAt_id M).const_mul (8 : ℝ)).div_const G
    exact h1.congr_deriv (by ring)
  have hpos : 0 < 8 * M / G := by positivity
  have hsqrt := (hinner.sqrt hpos.ne').const_mul (Real.pi * l / 2)
  refine hsqrt.congr_deriv ?_
  have h8M : 0 < 8 * M := by positivity
  have hinv_sqrt : 1 / Real.sqrt (8 * M / G) = Real.sqrt (G / (8 * M)) := by
    rw [Real.sqrt_div hG.le, Real.sqrt_div h8M.le]
    field_simp [(Real.sqrt_pos.mpr hG).ne', (Real.sqrt_pos.mpr h8M).ne']
  calc Real.pi * l / 2 * (8 / G / (2 * Real.sqrt (8 * M / G)))
      = (2 * Real.pi * l / G) * (1 / Real.sqrt (8 * M / G)) := by
          field_simp [hG.ne', (Real.sqrt_pos.mpr hpos).ne']; ring
    _ = (2 * Real.pi * l / G) * Real.sqrt (G / (8 * M)) := by rw [hinv_sqrt]

/-- Minimum BTZ entropy increase `ΔS_BTZ_min = (dS_BTZ / dM) * δM_min`
(`\label{eq:btz_entropy_increase_general}`, `Eq. (27)`). -/
def btzDeltaSMin (l G M E R : ℝ) : ℝ := deriv (btzEntropy l G) M * btzDeltaMMin l G M E R

/-- Exact AdS-scale and gravitational-constant cancellation:
`ΔS_BTZ_min = 2 * π * E * R = bekensteinBound E R` (`\label{eq:btz_entropy_increase_final}`,
`Eq. (30)`). -/
theorem btzDeltaSMin_eq_bekenstein {l G M : ℝ} (hl : 0 < l) (hG : 0 < G) (hM : 0 < M)
    (E R : ℝ) :
    btzDeltaSMin l G M E R = bekensteinBound E R := by
  rw [btzDeltaSMin, (hasDerivAt_btzEntropy l hG hM).deriv, btzDeltaMMin_def, bekensteinBound_def]
  have hprod : Real.sqrt (G / (8 * M)) * Real.sqrt (8 * G * M) = G := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : G / (8 * M) * (8 * G * M) = G ^ 2 := by field_simp [hM.ne']
    rw [h1, Real.sqrt_sq hG.le]
  calc 2 * Real.pi * l / G * Real.sqrt (G / (8 * M)) * (E * R * Real.sqrt (8 * G * M) / l)
      = (2 * Real.pi * l / (G * l)) * E * R *
          (Real.sqrt (G / (8 * M)) * Real.sqrt (8 * G * M)) := by ring
    _ = (2 * Real.pi * l / (G * l)) * E * R * G := by rw [hprod]
    _ = 2 * Real.pi * E * R := by field_simp [hl.ne', hG.ne']

/-- Generalized Second Law derivation of the universal `(2+1)`-dimensional Bekenstein bound
`S_matter ≤ 2 * π * E * R` (`\label{eq:btz_bekenstein_bound}`, `Eq. (31)`). -/
theorem btz_bekenstein_bound_of_gsl {S_matter l G M E R : ℝ}
    (hl : 0 < l) (hG : 0 < G) (hM : 0 < M)
    (hgsl : S_matter ≤ btzDeltaSMin l G M E R) :
    S_matter ≤ bekensteinBound E R := by
  rwa [btzDeltaSMin_eq_bekenstein hl hG hM E R] at hgsl

/-! ### 3. Influence of GUP on the `(2+1)`-Dimensional BTZ Bound (`§4`, Eqs. (32)–(37) & Fig. 1) -/

/-- GUP-deformed effective BTZ mass parameter `M_eff = M + (β / 2) * (M_Pl3 / M) ^ (3 / 2)`
(`Eq. (32)`). -/
def btzEffectiveMass (M M_Pl3 β : ℝ) : ℝ := M + (β / 2) * (M_Pl3 / M) ^ (3 / 2 : ℝ)

/-- Unfolding identity for `btzEffectiveMass`. -/
theorem btzEffectiveMass_def (M M_Pl3 β : ℝ) :
    btzEffectiveMass M M_Pl3 β = M + (β / 2) * (M_Pl3 / M) ^ (3 / 2 : ℝ) := by rfl

/-- Exact mass derivative `dM_eff / dM = 1 - 3 * β * M_Pl3 ^ (3 / 2) / (4 * M ^ (5 / 2))` for
`M > 0` and `M_Pl3 ≥ 0` (`Eq. (37)`). -/
theorem hasDerivAt_btzEffectiveMass {M M_Pl3 : ℝ} (hM : 0 < M) (hMPl : 0 ≤ M_Pl3) (β : ℝ) :
    HasDerivAt (fun M' ↦ btzEffectiveMass M' M_Pl3 β)
      (1 - 3 * β * M_Pl3 ^ (3 / 2 : ℝ) / (4 * M ^ (5 / 2 : ℝ))) M := by
  have hev : (fun M' : ℝ ↦ btzEffectiveMass M' M_Pl3 β) =ᶠ[𝓝 M]
      fun M' : ℝ ↦ M' + (β / 2 * M_Pl3 ^ (3 / 2 : ℝ)) * M' ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hM] with M' (hM' : 0 < M')
    rw [btzEffectiveMass_def, div_eq_mul_inv M_Pl3 M', Real.mul_rpow hMPl (inv_nonneg.mpr hM'.le),
      Real.inv_rpow hM'.le, ← Real.rpow_neg hM'.le]
    ring
  have hrpow : HasDerivAt (fun M' : ℝ ↦ M' ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * M ^ (-(5 / 2 : ℝ))) M := by
    convert Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hM.ne') using 1
    norm_num
  have hcomb : HasDerivAt
      (fun M' : ℝ ↦ M' + (β / 2 * M_Pl3 ^ (3 / 2 : ℝ)) * M' ^ (-(3 / 2 : ℝ)))
      (1 + (β / 2 * M_Pl3 ^ (3 / 2 : ℝ)) * (-(3 / 2 : ℝ) * M ^ (-(5 / 2 : ℝ)))) M :=
    (hasDerivAt_id M).add (hrpow.const_mul _)
  refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Real.rpow_neg hM.le]
  ring

/-- GUP-corrected minimum delivered energy `δM_min = E * R * √(8 * G * M_eff) / l` (`Eq. (33)`). -/
def btzDeltaMMinGup (l G M M_Pl3 β E R : ℝ) : ℝ :=
  E * R * Real.sqrt (8 * G * btzEffectiveMass M M_Pl3 β) / l

/-- Unfolding identity for `btzDeltaMMinGup`. -/
theorem btzDeltaMMinGup_def (l G M M_Pl3 β E R : ℝ) :
    btzDeltaMMinGup l G M M_Pl3 β E R =
      E * R * Real.sqrt (8 * G * btzEffectiveMass M M_Pl3 β) / l := by rfl

/-- GUP-corrected BTZ entropy `S_BTZ = (π * l / 2) * √(8 * M_eff / G)` (`Eq. (34)`). -/
def btzEntropyGup (l G M M_Pl3 β : ℝ) : ℝ :=
  (Real.pi * l / 2) * Real.sqrt (8 * btzEffectiveMass M M_Pl3 β / G)

/-- Unfolding identity for `btzEntropyGup`. -/
theorem btzEntropyGup_def (l G M M_Pl3 β : ℝ) :
    btzEntropyGup l G M M_Pl3 β =
      (Real.pi * l / 2) * Real.sqrt (8 * btzEffectiveMass M M_Pl3 β / G) := by rfl

/-- Exact chain-rule derivative
`dS_BTZ / dM = (π * l / 4) * √(8 / (G * M_eff)) * (dM_eff / dM)` (`Eq. (35)`). -/
theorem hasDerivAt_btzEntropyGup (l : ℝ) {G M M_Pl3 β : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hMPl : 0 ≤ M_Pl3)
    (heff : 0 < btzEffectiveMass M M_Pl3 β) :
    HasDerivAt (fun M' ↦ btzEntropyGup l G M' M_Pl3 β)
      ((Real.pi * l / 4) * Real.sqrt (8 / (G * btzEffectiveMass M M_Pl3 β)) *
        deriv (fun M' ↦ btzEffectiveMass M' M_Pl3 β) M) M := by
  have hd_eff := hasDerivAt_btzEffectiveMass hM hMPl β
  unfold btzEntropyGup
  have hinner : HasDerivAt (fun M' ↦ 8 * btzEffectiveMass M' M_Pl3 β / G)
      ((8 / G) * deriv (fun M' ↦ btzEffectiveMass M' M_Pl3 β) M) M := by
    rw [hd_eff.deriv]
    exact ((hd_eff.const_mul (8 : ℝ)).div_const G).congr_deriv (by ring)
  have hpos : 0 < 8 * btzEffectiveMass M M_Pl3 β / G := by positivity
  have hsqrt := (hinner.sqrt hpos.ne').const_mul (Real.pi * l / 2)
  refine hsqrt.congr_deriv ?_
  set Me := btzEffectiveMass M M_Pl3 β
  have hrad : (8 / G) / Real.sqrt (8 * Me / G) = Real.sqrt (8 / (G * Me)) := by
    have hsq : Real.sqrt (8 / (G * Me)) * Real.sqrt (8 * Me / G) = 8 / G := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1 : (8 / (G * Me)) * (8 * Me / G) = (8 / G) ^ 2 := by
        field_simp [hG.ne', heff.ne']
      rw [h1, Real.sqrt_sq (by positivity)]
    exact (div_eq_iff (Real.sqrt_pos.mpr hpos).ne').mpr hsq.symm
  calc Real.pi * l / 2 *
        (8 / G * deriv (fun M' ↦ btzEffectiveMass M' M_Pl3 β) M / (2 * Real.sqrt (8 * Me / G)))
      = (Real.pi * l / 4) * ((8 / G) / Real.sqrt (8 * Me / G)) *
          deriv (fun M' ↦ btzEffectiveMass M' M_Pl3 β) M := by
          field_simp [(Real.sqrt_pos.mpr hpos).ne']; ring
    _ = (Real.pi * l / 4) * Real.sqrt (8 / (G * Me)) *
          deriv (fun M' ↦ btzEffectiveMass M' M_Pl3 β) M := by rw [hrad]

/-- Minimum GUP-corrected BTZ entropy increase `ΔS_BTZ_min = (dS_BTZ / dM) * δM_min`
(`Eq. (36)`). -/
def btzDeltaSMinGup (l G M M_Pl3 β E R : ℝ) : ℝ :=
  deriv (fun M' ↦ btzEntropyGup l G M' M_Pl3 β) M * btzDeltaMMinGup l G M M_Pl3 β E R

/-- GUP-corrected `(2+1)`-dimensional Bekenstein entropy upper bound
`2 * π * E * R * (1 - 3 * β * M_Pl3 ^ (3 / 2) / (4 * M ^ (5 / 2)))` (`Eq. (37)`). -/
def btzGupBound (E R M M_Pl3 β : ℝ) : ℝ :=
  2 * Real.pi * E * R * (1 - 3 * β * M_Pl3 ^ (3 / 2 : ℝ) / (4 * M ^ (5 / 2 : ℝ)))

/-- Unfolding identity for `btzGupBound`. -/
theorem btzGupBound_def (E R M M_Pl3 β : ℝ) :
    btzGupBound E R M M_Pl3 β =
      2 * Real.pi * E * R * (1 - 3 * β * M_Pl3 ^ (3 / 2 : ℝ) / (4 * M ^ (5 / 2 : ℝ))) := by rfl

/-- Exact cancellation in `Eq. (36)`: `ΔS_BTZ_min = 2 * π * E * R * (dM_eff / dM)`. -/
theorem btzDeltaSMinGup_eq_deriv_effectiveMass {l G M M_Pl3 β : ℝ}
    (hl : 0 < l) (hG : 0 < G) (hM : 0 < M) (hMPl : 0 ≤ M_Pl3)
    (heff : 0 < btzEffectiveMass M M_Pl3 β) (E R : ℝ) :
    btzDeltaSMinGup l G M M_Pl3 β E R =
      2 * Real.pi * E * R * deriv (fun M' ↦ btzEffectiveMass M' M_Pl3 β) M := by
  rw [btzDeltaSMinGup, (hasDerivAt_btzEntropyGup l hG hM hMPl heff).deriv, btzDeltaMMinGup_def]
  set Me := btzEffectiveMass M M_Pl3 β
  have hprod : Real.sqrt (8 / (G * Me)) * Real.sqrt (8 * G * Me) = 8 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : 8 / (G * Me) * (8 * G * Me) = (8 : ℝ) ^ 2 := by
      field_simp [hG.ne', heff.ne']
    rw [h1, Real.sqrt_sq (by norm_num)]
  calc Real.pi * l / 4 * Real.sqrt (8 / (G * Me)) *
        deriv (fun M' ↦ btzEffectiveMass M' M_Pl3 β) M *
        (E * R * Real.sqrt (8 * G * Me) / l)
      = (Real.pi * l / (4 * l)) * E * R *
          (Real.sqrt (8 / (G * Me)) * Real.sqrt (8 * G * Me)) *
          deriv (fun M' ↦ btzEffectiveMass M' M_Pl3 β) M := by ring
    _ = (Real.pi * l / (4 * l)) * E * R * 8 *
          deriv (fun M' ↦ btzEffectiveMass M' M_Pl3 β) M := by rw [hprod]
    _ = 2 * Real.pi * E * R * deriv (fun M' ↦ btzEffectiveMass M' M_Pl3 β) M := by
          field_simp [hl.ne']; ring

/-- Exact closed-form evaluation `ΔS_BTZ_min = btzGupBound E R M M_Pl3 β` (`Eq. (37)`). -/
theorem btzDeltaSMinGup_eq_btzGupBound {l G M M_Pl3 β : ℝ}
    (hl : 0 < l) (hG : 0 < G) (hM : 0 < M) (hMPl : 0 ≤ M_Pl3)
    (heff : 0 < btzEffectiveMass M M_Pl3 β) (E R : ℝ) :
    btzDeltaSMinGup l G M M_Pl3 β E R = btzGupBound E R M M_Pl3 β := by
  rw [btzDeltaSMinGup_eq_deriv_effectiveMass hl hG hM hMPl heff E R,
    (hasDerivAt_btzEffectiveMass hM hMPl β).deriv, btzGupBound_def]

/-- Generalized Second Law derivation of the GUP-corrected `(2+1)`-dimensional entropy bound
(`Eq. (37)`). -/
theorem btz_gup_bound_of_gsl {S_matter l G M M_Pl3 β E R : ℝ}
    (hl : 0 < l) (hG : 0 < G) (hM : 0 < M) (hMPl : 0 ≤ M_Pl3)
    (heff : 0 < btzEffectiveMass M M_Pl3 β)
    (hgsl : S_matter ≤ btzDeltaSMinGup l G M M_Pl3 β E R) :
    S_matter ≤ btzGupBound E R M M_Pl3 β := by
  rwa [btzDeltaSMinGup_eq_btzGupBound hl hG hM hMPl heff E R] at hgsl

/-- Setting `β = 0` in `btzGupBound` recovers `bekensteinBound E R` (`main.tex:496–497`). -/
@[simp, grind =]
theorem btzGupBound_zero_beta (E R M M_Pl3 : ℝ) :
    btzGupBound E R M M_Pl3 0 = bekensteinBound E R := by
  rw [btzGupBound_def, bekensteinBound_def]; simp

/-- Semiclassical limit `btzGupBound E R M M_Pl3 β → bekensteinBound E R` as `β → 0`
(`main.tex:496–497`). -/
theorem tendsto_btzGupBound_zero_beta (E R M M_Pl3 : ℝ) :
    Tendsto (fun β ↦ btzGupBound E R M M_Pl3 β) (𝓝 0) (𝓝 (bekensteinBound E R)) := by
  have hc : Continuous (fun β : ℝ ↦ btzGupBound E R M M_Pl3 β) := by
    unfold btzGupBound; fun_prop
  rw [← btzGupBound_zero_beta E R M M_Pl3]
  exact (hc.continuousAt (x := 0)).tendsto

/-- Sign dichotomy for `btzGupBound` at fixed BTZ mass `M > 0` (`main.tex:497–499`): positive
deformation `β > 0` strictly tightens the bound, whereas negative deformation `β < 0` strictly
relaxes it. -/
theorem btzGupBound_sign_dichotomy {E R M M_Pl3 β : ℝ}
    (hE : 0 < E) (hR : 0 < R) (hM : 0 < M) (hMPl : 0 < M_Pl3) :
    (0 < β → btzGupBound E R M M_Pl3 β < bekensteinBound E R) ∧
      (β < 0 → bekensteinBound E R < btzGupBound E R M M_Pl3 β) := by
  have hER : 0 < 2 * Real.pi * E * R := by positivity
  have hnum : 0 < M_Pl3 ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hMPl _
  have hden : 0 < 4 * M ^ (5 / 2 : ℝ) := mul_pos (by norm_num) (Real.rpow_pos_of_pos hM _)
  constructor
  · intro hβ
    rw [btzGupBound_def, bekensteinBound_def]
    have hq : 0 < 3 * β * M_Pl3 ^ (3 / 2 : ℝ) / (4 * M ^ (5 / 2 : ℝ)) :=
      div_pos (by positivity) hden
    nlinarith
  · intro hβ
    rw [btzGupBound_def, bekensteinBound_def]
    have hq : 3 * β * M_Pl3 ^ (3 / 2 : ℝ) / (4 * M ^ (5 / 2 : ℝ)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hnum) hden
    nlinarith

/-! ### 4. `(2+1)` Horizon Elimination, `R⁻⁴` Scaling & Non-Vacuity (`main.tex:112, 505–523`) -/

/-- Minimal `(2+1)`-dimensional BTZ mass `M_{R,3} = R ^ 2 / (8 * G * l ^ 2)` determined by the
horizon condition `R ≤ r_H = l * √(8 * G * M)`. -/
def horizonMinMass3D (l G R : ℝ) : ℝ := R ^ 2 / (8 * G * l ^ 2)

/-- Unfolding identity for `horizonMinMass3D`. -/
theorem horizonMinMass3D_def (l G R : ℝ) :
    horizonMinMass3D l G R = R ^ 2 / (8 * G * l ^ 2) := by rfl

/-- Equivalence `R ≤ btzHorizonRadius l G M ↔ horizonMinMass3D l G R ≤ M` for `l > 0`, `G > 0`,
`M ≥ 0`, and `R ≥ 0`. -/
theorem le_btzHorizonRadius_iff {l G M R : ℝ}
    (hl : 0 < l) (hG : 0 < G) (hM : 0 ≤ M) (hR : 0 ≤ R) :
    R ≤ btzHorizonRadius l G M ↔ horizonMinMass3D l G R ≤ M := by
  rw [btzHorizonRadius_def, horizonMinMass3D_def, div_le_iff₀ (by positivity)]
  constructor
  · intro h
    have hsq := pow_le_pow_left₀ hR h 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  · intro h
    have hsq : R ^ 2 ≤ (l * Real.sqrt (8 * G * M)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    exact le_of_sq_le_sq hsq (by positivity)

/-- Evaluating `btzGupBound` at `M = horizonMinMass3D l G R` produces the `R⁻⁵` relative
correction `2 * π * E * R * (1 - c / R ^ 5)` (`main.tex:517–519`). -/
theorem btzGupBound_horizonMinMass3D {l G R E M_Pl3 β : ℝ}
    (hl : 0 < l) (hG : 0 < G) (hR : 0 < R) :
    btzGupBound E R (horizonMinMass3D l G R) M_Pl3 β =
      2 * Real.pi * E * R *
        (1 - (3 * β * (8 * G * l ^ 2) ^ (5 / 2 : ℝ) * M_Pl3 ^ (3 / 2 : ℝ) / 4) / R ^ 5) := by
  rw [btzGupBound_def, horizonMinMass3D_def]
  have hden_pos : 0 < 8 * G * l ^ 2 := by positivity
  have hrpow : (R ^ 2 / (8 * G * l ^ 2)) ^ (5 / 2 : ℝ) =
      R ^ 5 / (8 * G * l ^ 2) ^ (5 / 2 : ℝ) := by
    rw [Real.div_rpow (sq_nonneg R) hden_pos.le]
    have hR5 : (R ^ 2) ^ (5 / 2 : ℝ) = R ^ 5 := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
      norm_num
    rw [hR5]
  rw [hrpow]
  have hpow_ne : (8 * G * l ^ 2) ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hden_pos _).ne'
  field_simp [hpow_ne, (pow_pos hR 5).ne']

/-- Elimination of `M ≥ horizonMinMass3D l G R` in `(2+1)` dimensions for `β < 0`: monotonicity of
`M ^ (5 / 2)` yields `S_matter ≤ btzGupBound E R (horizonMinMass3D l G R) M_Pl3 β`. -/
theorem btz_universal_bound_of_neg {S_matter l G M R E M_Pl3 β : ℝ}
    (hl : 0 < l) (hG : 0 < G) (hR : 0 < R) (hE : 0 ≤ E) (hMPl : 0 ≤ M_Pl3) (hβ : β < 0)
    (hMR : horizonMinMass3D l G R ≤ M)
    (hbound : S_matter ≤ btzGupBound E R M M_Pl3 β) :
    S_matter ≤ btzGupBound E R (horizonMinMass3D l G R) M_Pl3 β := by
  set M0 := horizonMinMass3D l G R
  have hM0 : 0 < M0 := by dsimp [M0]; rw [horizonMinMass3D_def]; positivity
  have hrpow_le : M0 ^ (5 / 2 : ℝ) ≤ M ^ (5 / 2 : ℝ) :=
    Real.rpow_le_rpow hM0.le hMR (by norm_num)
  have hnum_nonneg : 0 ≤ (-3 * β) * M_Pl3 ^ (3 / 2 : ℝ) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hMPl _)
  have hdiv_le : (-3 * β * M_Pl3 ^ (3 / 2 : ℝ)) / (4 * M ^ (5 / 2 : ℝ)) ≤
      (-3 * β * M_Pl3 ^ (3 / 2 : ℝ)) / (4 * M0 ^ (5 / 2 : ℝ)) := by
    refine div_le_div_of_nonneg_left (by linarith [hnum_nonneg])
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hM0 _)) ?_
    linarith
  have h1 : btzGupBound E R M M_Pl3 β ≤ btzGupBound E R M0 M_Pl3 β := by
    rw [btzGupBound_def, btzGupBound_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have eq1 : 1 - 3 * β * M_Pl3 ^ (3 / 2 : ℝ) / (4 * M ^ (5 / 2 : ℝ)) =
        1 + (-3 * β * M_Pl3 ^ (3 / 2 : ℝ)) / (4 * M ^ (5 / 2 : ℝ)) := by ring
    have eq2 : 1 - 3 * β * M_Pl3 ^ (3 / 2 : ℝ) / (4 * M0 ^ (5 / 2 : ℝ)) =
        1 + (-3 * β * M_Pl3 ^ (3 / 2 : ℝ)) / (4 * M0 ^ (5 / 2 : ℝ)) := by ring
    rw [eq1, eq2]
    linarith
  exact hbound.trans h1

/-- Infimum optimization over `M ≥ horizonMinMass3D l G R` in `(2+1)` dimensions for `β > 0`: the
least value of `btzGupBound E R M M_Pl3 β` on `[M_{R,3}, ∞)` is attained at `M_{R,3}`
(`main.tex:112`). -/
theorem isLeast_btzGupBound_of_pos {l G R E M_Pl3 β : ℝ}
    (hl : 0 < l) (hG : 0 < G) (hR : 0 < R) (hE : 0 ≤ E) (hMPl : 0 ≤ M_Pl3) (hβ : 0 < β) :
    IsLeast ((fun M ↦ btzGupBound E R M M_Pl3 β) '' Set.Ici (horizonMinMass3D l G R))
      (btzGupBound E R (horizonMinMass3D l G R) M_Pl3 β) := by
  set M0 := horizonMinMass3D l G R
  have hM0 : 0 < M0 := by dsimp [M0]; rw [horizonMinMass3D_def]; positivity
  refine ⟨⟨M0, Set.mem_Ici.mpr le_rfl, rfl⟩, ?_⟩
  rintro _ ⟨M, hMR, rfl⟩
  dsimp only
  rw [btzGupBound_def, btzGupBound_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hrpow_le : M0 ^ (5 / 2 : ℝ) ≤ M ^ (5 / 2 : ℝ) :=
    Real.rpow_le_rpow hM0.le hMR (by norm_num)
  have hnum_nonneg : 0 ≤ 3 * β * M_Pl3 ^ (3 / 2 : ℝ) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hMPl _)
  have hdiv_le : 3 * β * M_Pl3 ^ (3 / 2 : ℝ) / (4 * M ^ (5 / 2 : ℝ)) ≤
      3 * β * M_Pl3 ^ (3 / 2 : ℝ) / (4 * M0 ^ (5 / 2 : ℝ)) :=
    div_le_div_of_nonneg_left hnum_nonneg
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hM0 _)) (by linarith)
  linarith

/-- `sInf` evaluation of the `(2+1)`-dimensional infimum over `M ≥ horizonMinMass3D l G R` for
`β > 0`. -/
theorem sInf_btzGupBound_of_pos {l G R E M_Pl3 β : ℝ}
    (hl : 0 < l) (hG : 0 < G) (hR : 0 < R) (hE : 0 ≤ E) (hMPl : 0 ≤ M_Pl3) (hβ : 0 < β) :
    sInf ((fun M ↦ btzGupBound E R M M_Pl3 β) '' Set.Ici (horizonMinMass3D l G R)) =
      btzGupBound E R (horizonMinMass3D l G R) M_Pl3 β :=
  (isLeast_btzGupBound_of_pos hl hG hR hE hMPl hβ).csInf_eq

/-- Dimensionless visualization curve `y(x) = x * (1 - sgn * ε_{2+1} / x ^ 5)` from Figure 1
(`\label{fig:gup21}`, `main.tex:514–521`), where `x = R / l_P` and `y = S / (2 * π * E * l_P)`. -/
def btzDimensionlessCurve (ε_21 sgn x : ℝ) : ℝ := x * (1 - sgn * ε_21 / x ^ 5)

/-- Unfolding identity for `btzDimensionlessCurve`. -/
theorem btzDimensionlessCurve_def (ε_21 sgn x : ℝ) :
    btzDimensionlessCurve ε_21 sgn x = x * (1 - sgn * ε_21 / x ^ 5) := by rfl

/-- Exact `x⁻⁴` (`(R / l_P)⁻⁴`) decay law of the deviation `y(x) - x` from the classical
Bekenstein line `y = x` (`main.tex:505, 518–521`). -/
theorem btzDimensionlessCurve_sub_id {ε_21 sgn x : ℝ} (hx : x ≠ 0) :
    btzDimensionlessCurve ε_21 sgn x - x = -sgn * ε_21 / x ^ 4 := by
  rw [btzDimensionlessCurve_def]
  field_simp [hx]; ring

/-- Rapid decay `btzDimensionlessCurve ε_21 sgn x - x → 0` as `x = R / l_P → ∞` away from the
Planck regime (`main.tex:505, 520–521`). -/
theorem tendsto_btzDimensionlessCurve_sub_id (ε_21 sgn : ℝ) :
    Tendsto (fun x ↦ btzDimensionlessCurve ε_21 sgn x - x) atTop (𝓝 0) := by
  have hpow4 : Tendsto (fun x : ℝ ↦ (-sgn * ε_21) * (x ^ 4)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))).const_mul
      (-sgn * ε_21)
  refine hpow4.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [btzDimensionlessCurve_sub_id hx.ne', div_eq_mul_inv]

/-- Concrete intended-domain non-vacuity theorem showing that all standing geometric, horizon-size,
effective-mass positivity, and positive-entropy-bound assumptions hold simultaneously on genuine
`(3+1)`-dimensional Schwarzschild and `(2+1)`-dimensional BTZ exterior spacetimes for both signs of
the GUP deformation parameter. -/
theorem exists_joint_schwarzschild_btz_gup_witness :
    ∃ (l G M M_Pl4 M_Pl3 R E β_pos β_neg : ℝ)
      (x4 : Fin 4 → ℝ) (x3 : Fin 3 → ℝ),
      0 < l ∧ 0 < G ∧ 0 < M ∧ 0 < M_Pl4 ∧ 0 < M_Pl3 ∧ 0 < R ∧ 0 < E ∧
      0 < β_pos ∧ β_neg < 0 ∧
      x4 ∈ schwarzschildExteriorOpens (schwarzschildRadius M M_Pl4) ∧
      x3 ∈ btzExteriorOpens l G M 0 ∧
      R ≤ schwarzschildRadius M M_Pl4 ∧
      R ≤ btzHorizonRadius l G M ∧
      0 < admMassLinear M M_Pl4 β_pos ∧
      0 < admMassLinear M M_Pl4 β_neg ∧
      0 < 1 + 2 * β_neg / (R ^ 2 * M_Pl4) ∧
      0 < gupLinearizedBound4D E R M_Pl4 β_pos ∧
      0 < btzEffectiveMass M M_Pl3 β_pos ∧
      0 < btzEffectiveMass M M_Pl3 β_neg ∧
      0 < btzGupBound E R M M_Pl3 β_pos ∧
      btzGupBound E R M M_Pl3 β_pos < bekensteinBound E R ∧
      bekensteinBound E R < btzGupBound E R M M_Pl3 β_neg := by
  refine ⟨2, 1 / 2, 1, 2, 1, 1 / 2, 3, 1 / 32, -(1 / 32),
    ![0, 2, Real.pi / 2, 0], ![0, 5, 0],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_schwarzschildExteriorOpens_iff, schwarzschildRadius_def]
    refine ⟨by norm_num, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  · rw [mem_btzExteriorOpens_iff, btzMetricFn_def]
    norm_num
  · rw [schwarzschildRadius_def]; norm_num
  · rw [btzHorizonRadius_def]
    have h4 : Real.sqrt (8 * (1 / 2 : ℝ) * 1) = 2 := by
      rw [show (8 : ℝ) * (1 / 2) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; norm_num
  · rw [admMassLinear_def]; norm_num
  · rw [admMassLinear_def]; norm_num
  · norm_num
  · rw [gupLinearizedBound4D_def]
    have : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  · rw [btzEffectiveMass_def]; norm_num
  · rw [btzEffectiveMass_def]; norm_num
  · rw [btzGupBound_def]
    have : (0 : ℝ) < Real.pi := Real.pi_pos
    have h1 : (1 : ℝ) ^ (3 / 2 : ℝ) = 1 := Real.one_rpow _
    have h2 : (1 : ℝ) ^ (5 / 2 : ℝ) = 1 := Real.one_rpow _
    rw [h1, h2]
    nlinarith
  · exact ⟨(btzGupBound_sign_dichotomy (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
      (by norm_num),
      (btzGupBound_sign_dichotomy (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      (by norm_num)⟩

end Papers.arxiv_2607_04905

end
