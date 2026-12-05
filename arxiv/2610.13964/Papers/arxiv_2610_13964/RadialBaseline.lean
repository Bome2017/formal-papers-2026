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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_13964.Constants

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tangent-Majorant Baseline and Antipodal Cap Calculus (`arXiv:2610.13964`)

Formalization of the tangent-majorant calculus, small-radius bound, closed-form contact and
antipodal profiles, and baseline-plus-antipodal monotonicity and endpoint evaluation from
Sections 6, 6.1, 6.2, and 6.3 of
*A 0.41275 lower bound for the three-dimensional Blaschke--Lebesgue problem* by Yunjiang Jiang
(`Blaschke_Lebesgue_ANALYTIC_FINAL.tex`).

## Main declarations

- **Tangent majorant & small-radius bound (`Section 6`, `Section 6.1`)**:
  `Papers.«arxiv-2610.13964».tangentA`, `Papers.«arxiv-2610.13964».tangentB`,
  `Papers.«arxiv-2610.13964».tangentGap`,
  `Papers.«arxiv-2610.13964».tangentPoly`, `Papers.«arxiv-2610.13964».tangentPoly_nonneg`,
  `Papers.«arxiv-2610.13964».tangentGap_eq_factor`, `Papers.«arxiv-2610.13964».tangentGap_nonneg`,
  `Papers.«arxiv-2610.13964».tangentGap_hasDerivAt`,
  `Papers.«arxiv-2610.13964».tangentGap_antitoneOn`,
  `Papers.«arxiv-2610.13964».tangentGap_monotoneOn`, `Papers.«arxiv-2610.13964».mOne_pos`,
  `Papers.«arxiv-2610.13964».smallRadius_denom_pos`,
  `Papers.«arxiv-2610.13964».smallRadius_tangent_lower`.
- **Mid-range parameters and profiles (`Section 6.2`)**:
  `Papers.«arxiv-2610.13964».mMid`, `Papers.«arxiv-2610.13964».sMid`,
  `Papers.«arxiv-2610.13964».qMid`,
  `Papers.«arxiv-2610.13964».HMid`, `Papers.«arxiv-2610.13964».alphaMid`,
  `Papers.«arxiv-2610.13964».gammaSqMid`,
  `Papers.«arxiv-2610.13964».gammaMid`, `Papers.«arxiv-2610.13964».cMinus`,
  `Papers.«arxiv-2610.13964».uProfile`,
  `Papers.«arxiv-2610.13964».aProfile`, `Papers.«arxiv-2610.13964».lProfile`,
  `Papers.«arxiv-2610.13964».qMid_eq_linear`,
  `Papers.«arxiv-2610.13964».alphaMid_sq_add_gammaSqMid`,
  `Papers.«arxiv-2610.13964».three_mul_tangentA_sub_two_eq`,
  `Papers.«arxiv-2610.13964».mid_param_bounds`.
- **Baseline + antipodal cap (`Section 6.3`)**:
  `Papers.«arxiv-2610.13964».antiderivF`, `Papers.«arxiv-2610.13964».iMinus`,
  `Papers.«arxiv-2610.13964».iMinus_eq_antideriv`, `Papers.«arxiv-2610.13964».iMinus_eq_integral_v`,
  `Papers.«arxiv-2610.13964».cBaseline`, `Papers.«arxiv-2610.13964».baseline_plus_antipodal_eq`,
  `Papers.«arxiv-2610.13964».cBaseline_strictAntiOn`,
  `Papers.«arxiv-2610.13964».cBaseline_at_RZero`.

## Source correspondence

- `\eqref{eq:abG}`, `\eqref{eq:G-factor}`, `\eqref{eq:Pv}`:
  `tangentA`, `tangentB`, `tangentGap`, `tangentPoly`, `tangentGap_eq_factor`,
  `tangentGap_nonneg`, `tangentGap_antitoneOn`, `tangentGap_monotoneOn`.
- `\eqref{eq:small-analytic}`: `smallRadius_tangent_lower`.
- `\eqref{eq:radial-parameters}`, `\eqref{eq:positive-profile}`, `\eqref{eq:negative-profile}`,
  `\eqref{eq:cminus}`: `mMid`, `sMid`, `qMid`, `HMid`, `alphaMid`, `gammaSqMid`, `gammaMid`,
  `cMinus`, `uProfile`, `aProfile`, `lProfile`.
- `\eqref{eq:qH}`, `\eqref{eq:Iminus}`, `\eqref{eq:antiderivative}`, `\eqref{eq:Cdef}`,
  `lem:Cmonotone`, `\eqref{eq:Cendpoint}`: `antiderivF`, `iMinus`, `iMinus_eq_antideriv`,
  `iMinus_eq_integral_v`, `cBaseline`, `baseline_plus_antipodal_eq`,
  `cBaseline_strictAntiOn`, `cBaseline_at_RZero`.
-/

@[expose] public section

namespace Papers.arxiv_2610_13964

open MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Tangent Majorant and Small-Radius Bound -/

/-- Tangent-majorant slope parameter `a = 2(s^2 + 3m) / (3(s^2 + m)^2)`. -/
noncomputable def tangentA (m s : ℝ) : ℝ := 2 * (s ^ 2 + 3 * m) / (3 * (s ^ 2 + m) ^ 2)

/-- Definitional unfolding of `tangentA`. -/
theorem tangentA_def (m s : ℝ) :
    tangentA m s = 2 * (s ^ 2 + 3 * m) / (3 * (s ^ 2 + m) ^ 2) := rfl

/-- Tangent-majorant intercept parameter `b = 4s^5 / (3(s^2 + m)^2)`. -/
noncomputable def tangentB (m s : ℝ) : ℝ := 4 * s ^ 5 / (3 * (s ^ 2 + m) ^ 2)

/-- Definitional unfolding of `tangentB`. -/
theorem tangentB_def (m s : ℝ) : tangentB m s = 4 * s ^ 5 / (3 * (s ^ 2 + m) ^ 2) := rfl

/-- Tangent-majorant deficit function `G(v) = a v^3 + b - 2 v^3 / (v^2 + m)`. -/
noncomputable def tangentGap (m s v : ℝ) : ℝ :=
  tangentA m s * v ^ 3 + tangentB m s - 2 * v ^ 3 / (v ^ 2 + m)

/-- Definitional unfolding of `tangentGap`. -/
theorem tangentGap_def (m s v : ℝ) :
    tangentGap m s v = tangentA m s * v ^ 3 + tangentB m s - 2 * v ^ 3 / (v ^ 2 + m) := rfl

/-- Auxiliary nonnegative polynomial `P(v)` appearing in the factorization of `G(v)`. -/
noncomputable def tangentPoly (m s v : ℝ) : ℝ :=
  2 * m * s ^ 3 + 4 * m * s ^ 2 * v + 6 * m * s * v ^ 2 + 3 * m * v ^ 3 +
    2 * s ^ 3 * v ^ 2 + s ^ 2 * v ^ 3

/-- Definitional unfolding of `tangentPoly`. -/
theorem tangentPoly_def (m s v : ℝ) :
    tangentPoly m s v =
      2 * m * s ^ 3 + 4 * m * s ^ 2 * v + 6 * m * s * v ^ 2 + 3 * m * v ^ 3 +
        2 * s ^ 3 * v ^ 2 + s ^ 2 * v ^ 3 := rfl

/-- Nonnegativity of `tangentPoly m s v` for nonnegative arguments. -/
theorem tangentPoly_nonneg {m s v : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) (hv : 0 ≤ v) :
    0 ≤ tangentPoly m s v := by
  rw [tangentPoly_def]
  positivity

/-- Algebraic factorization `\eqref{eq:G-factor}` of `(m + v^2) * tangentGap m s v`. -/
theorem tangentGap_eq_factor {m s v : ℝ} (hsm : s ^ 2 + m ≠ 0) (hvm : v ^ 2 + m ≠ 0) :
    (m + v ^ 2) * tangentGap m s v =
      2 * (s - v) ^ 2 * tangentPoly m s v / (3 * (s ^ 2 + m) ^ 2) := by
  rw [tangentGap_def, tangentA_def, tangentB_def, tangentPoly_def]
  field_simp
  ring

/-- Nonnegativity of `tangentGap m s v` for `0 < m`, `0 < s`, and `0 ≤ v`. -/
theorem tangentGap_nonneg {m s v : ℝ} (hm : 0 < m) (hs : 0 < s) (hv : 0 ≤ v) :
    0 ≤ tangentGap m s v := by
  have hfac := tangentGap_eq_factor (m := m) (s := s) (v := v) (by positivity) (by positivity)
  have hP := tangentPoly_nonneg hm.le hs.le hv
  have hmul : 0 ≤ (m + v ^ 2) * tangentGap m s v := hfac ▸ by positivity
  exact nonneg_of_mul_nonneg_right hmul (by positivity)

/-- Exact derivative of `v ↦ tangentGap m s v` when `0 < m`. -/
theorem tangentGap_hasDerivAt {m s v : ℝ} (hm : 0 < m) :
    HasDerivAt (tangentGap m s)
      (2 * v ^ 2 * (v ^ 2 - s ^ 2) *
        (s ^ 2 * v ^ 2 + 3 * m * s ^ 2 + 3 * m * v ^ 2 + 5 * m ^ 2) /
        ((s ^ 2 + m) ^ 2 * (v ^ 2 + m) ^ 2)) v := by
  have hvm : v ^ 2 + m ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ tangentA m s * t ^ 3 + tangentB m s)
      (tangentA m s * (3 * v ^ 2)) v := by
    simpa using ((hasDerivAt_pow 3 v).const_mul (tangentA m s)).add_const (tangentB m s)
  have hq : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3 / (t ^ 2 + m))
      ((2 * (3 * v ^ 2) * (v ^ 2 + m) - 2 * v ^ 3 * (2 * v)) / (v ^ 2 + m) ^ 2) v :=
    ((hasDerivAt_pow 3 v).const_mul 2).fun_div
      (by simpa using (hasDerivAt_pow 2 v).add_const m) hvm
  have hfun : (fun t : ℝ ↦ tangentA m s * t ^ 3 + tangentB m s - 2 * t ^ 3 / (t ^ 2 + m)) =
      tangentGap m s := funext fun t ↦ (tangentGap_def m s t).symm
  refine (hfun ▸ (h1.fun_sub hq)).congr_deriv ?_
  rw [tangentA_def]
  have hsm : s ^ 2 + m ≠ 0 := by positivity
  field_simp
  ring

/-- `tangentGap m s` is antitone on `[0, s]` for `0 < m`. -/
theorem tangentGap_antitoneOn {m s : ℝ} (hm : 0 < m) :
    AntitoneOn (tangentGap m s) (Icc 0 s) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s)
    (fun v _ ↦ (tangentGap_hasDerivAt (s := s) hm).continuousAt.continuousWithinAt)
    (fun v _ ↦ (tangentGap_hasDerivAt (s := s) hm).hasDerivWithinAt) ?_
  intro v hv
  rw [interior_Icc] at hv
  have hv2 : v ^ 2 - s ^ 2 ≤ 0 := by nlinarith [hv.1, hv.2]
  have hpoly : 0 ≤ s ^ 2 * v ^ 2 + 3 * m * s ^ 2 + 3 * m * v ^ 2 + 5 * m ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hv2) hpoly)
    (by positivity)

/-- `tangentGap m s` is monotone on `[s, ∞)` for `0 < m` and `0 ≤ s`. -/
theorem tangentGap_monotoneOn {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) :
    MonotoneOn (tangentGap m s) (Ici s) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s)
    (fun v _ ↦ (tangentGap_hasDerivAt (s := s) hm).continuousAt.continuousWithinAt)
    (fun v _ ↦ (tangentGap_hasDerivAt (s := s) hm).hasDerivWithinAt) ?_
  intro v hv
  rw [interior_Ici] at hv
  have hsv : s < v := hv
  have hv2 : 0 ≤ v ^ 2 - s ^ 2 := by nlinarith
  have hpoly : 0 ≤ s ^ 2 * v ^ 2 + 3 * m * s ^ 2 + 3 * m * v ^ 2 + 5 * m ^ 2 := by positivity
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hv2) hpoly) (by positivity)

/-- Positivity of the small-radius flux constant `m_1 = 1 - R_1^2`. -/
theorem mOne_pos : 0 < mOne := by
  rw [mOne_def, ROne_def]; norm_num

/-- Positivity of the small-radius tangent denominator `3 * a(m_1, s_1) - 2`. -/
theorem smallRadius_denom_pos : 0 < 3 * tangentA mOne sOne - 2 := by
  rw [tangentA_def, sOne_def, mOne_def, ROne_def]; norm_num

/-- Small-radius lower bound `\eqref{eq:small-analytic}`:
`(2 / 3 - 4 * tangentB mOne sOne) * π / (3 * tangentA mOne sOne - 2) > 1651 / 4000`. -/
theorem smallRadius_tangent_lower :
    (1651 / 4000 : ℝ) <
      (2 / 3 - 4 * tangentB mOne sOne) * Real.pi / (3 * tangentA mOne sOne - 2) := by
  have hexact := smallRadius_tangent_exact
  rw [← tangentA_def, ← tangentB_def] at hexact
  have hEq : (2 / 3 - 4 * tangentB mOne sOne) * Real.pi / (3 * tangentA mOne sOne - 2) =
      14514568959 / 110387193625 * Real.pi := by
    rw [mul_div_right_comm, hexact, mul_comm]
  rw [hEq]
  exact smallRadiusBound_gt_target

/-! ### 2. Mid-Range Parameters and Closed-Form Profiles -/

/-- Radial flux parameter `m(R) = 1 - R^2` on the intermediate circumradius interval. -/
noncomputable def mMid (R : ℝ) : ℝ := 1 - R ^ 2

/-- Definitional unfolding of `mMid`. -/
theorem mMid_def (R : ℝ) : mMid R = 1 - R ^ 2 := rfl

/-- Contact-cutoff radius `s(R) = R - c` on the intermediate circumradius interval. -/
noncomputable def sMid (R : ℝ) : ℝ := R - cMid

/-- Definitional unfolding of `sMid`. -/
theorem sMid_def (R : ℝ) : sMid R = R - cMid := rfl

/-- Quadratic flux parameter `q(R) = s(R)^2 + m(R)`. -/
noncomputable def qMid (R : ℝ) : ℝ := sMid R ^ 2 + mMid R

/-- Definitional unfolding of `qMid`. -/
theorem qMid_def (R : ℝ) : qMid R = sMid R ^ 2 + mMid R := rfl

/-- Denominator parameter `H(R) = s(R)^2 + 3 m(R) - q(R)^2`. -/
noncomputable def HMid (R : ℝ) : ℝ := sMid R ^ 2 + 3 * mMid R - qMid R ^ 2

/-- Definitional unfolding of `HMid`. -/
theorem HMid_def (R : ℝ) : HMid R = sMid R ^ 2 + 3 * mMid R - qMid R ^ 2 := rfl

/-- Positive-profile offset `\alpha(R) = (1 - 2 R^2) / (2 R)`. -/
noncomputable def alphaMid (R : ℝ) : ℝ := (1 - 2 * R ^ 2) / (2 * R)

/-- Definitional unfolding of `alphaMid`. -/
theorem alphaMid_def (R : ℝ) : alphaMid R = (1 - 2 * R ^ 2) / (2 * R) := rfl

/-- Squared normal-offset parameter `\gamma(R)^2 = R^2 - \alpha(R)^2`. -/
noncomputable def gammaSqMid (R : ℝ) : ℝ := R ^ 2 - alphaMid R ^ 2

/-- Definitional unfolding of `gammaSqMid`. -/
theorem gammaSqMid_def (R : ℝ) : gammaSqMid R = R ^ 2 - alphaMid R ^ 2 := rfl

/-- Normal-offset parameter `\gamma(R) = \sqrt{R^2 - \alpha(R)^2}`. -/
noncomputable def gammaMid (R : ℝ) : ℝ := Real.sqrt (gammaSqMid R)

/-- Definitional unfolding of `gammaMid`. -/
theorem gammaMid_def (R : ℝ) : gammaMid R = Real.sqrt (gammaSqMid R) := rfl

/-- Cosine `\cos \theta_- = (m - s^2) / (2 s R)` of the antipodal cap cutoff angle. -/
noncomputable def cMinus (R : ℝ) : ℝ := (mMid R - sMid R ^ 2) / (2 * sMid R * R)

/-- Definitional unfolding of `cMinus`. -/
theorem cMinus_def (R : ℝ) : cMinus R = (mMid R - sMid R ^ 2) / (2 * sMid R * R) := rfl

/-- Antipodal radial upper profile `U(\theta) = \sqrt{1 - R^2 \sin^2 \theta} - R \cos \theta`. -/
noncomputable def uProfile (R θ : ℝ) : ℝ :=
  Real.sqrt (1 - R ^ 2 * Real.sin θ ^ 2) - R * Real.cos θ

/-- Definitional unfolding of `uProfile`. -/
theorem uProfile_def (R θ : ℝ) :
    uProfile R θ = Real.sqrt (1 - R ^ 2 * Real.sin θ ^ 2) - R * Real.cos θ := rfl

/-- Positive-profile linear projection `A(\theta) = \alpha \cos \theta + \gamma \sin \theta`. -/
noncomputable def aProfile (R θ : ℝ) : ℝ := alphaMid R * Real.cos θ + gammaMid R * Real.sin θ

/-- Definitional unfolding of `aProfile`. -/
theorem aProfile_def (R θ : ℝ) :
    aProfile R θ = alphaMid R * Real.cos θ + gammaMid R * Real.sin θ := rfl

/-- Positive-profile radial lower envelope `L(\theta) = \sqrt{m + A(\theta)^2} - A(\theta)`. -/
noncomputable def lProfile (R θ : ℝ) : ℝ :=
  Real.sqrt (mMid R + aProfile R θ ^ 2) - aProfile R θ

/-- Definitional unfolding of `lProfile`. -/
theorem lProfile_def (R θ : ℝ) :
    lProfile R θ = Real.sqrt (mMid R + aProfile R θ ^ 2) - aProfile R θ := rfl

private lemma R_bounds {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    (604 / 1000 : ℝ) ≤ R ∧ R ≤ (611 / 1000 : ℝ) ∧ R ≤ (152597 / 250000 : ℝ) := by
  have h1 : (604 / 1000 : ℝ) ≤ R := by
    have := hR.1; rw [ROne_def] at this; linarith
  have h3 : R ≤ (152597 / 250000 : ℝ) := by
    have := hR.2; rw [RZero_def] at this; exact this
  exact ⟨h1, by linarith, h3⟩

/-- Linear expansion `qMid R = 1 - 2 * cMid * R + cMid ^ 2`. -/
theorem qMid_eq_linear (R : ℝ) : qMid R = 1 - 2 * cMid * R + cMid ^ 2 := by
  rw [qMid_def, sMid_def, mMid_def]; ring

/-- Pythagorean identity `alphaMid R ^ 2 + gammaSqMid R = R ^ 2`. -/
theorem alphaMid_sq_add_gammaSqMid (R : ℝ) : alphaMid R ^ 2 + gammaSqMid R = R ^ 2 := by
  rw [gammaSqMid_def]; ring

/-- Tangent denominator identity `3 * tangentA (mMid R) (sMid R) - 2 = 2 * HMid R / qMid R ^ 2`. -/
theorem three_mul_tangentA_sub_two_eq {R : ℝ} (hq : qMid R ≠ 0) :
    3 * tangentA (mMid R) (sMid R) - 2 = 2 * HMid R / qMid R ^ 2 := by
  rw [tangentA_def, HMid_def, ← qMid_def]; field_simp

/-- Uniform enclosures for the mid-range parameters on `[ROne, RZero]`. -/
theorem mid_param_bounds {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    ((604 / 1000 : ℝ) ≤ R ∧ R ≤ (611 / 1000 : ℝ)) ∧
      ((4898 / 10000 : ℝ) ≤ sMid R ∧ sMid R ≤ (4962 / 10000 : ℝ)) ∧
      ((626 / 1000 : ℝ) ≤ mMid R ∧ mMid R ≤ (6352 / 10000 : ℝ)) ∧
      ((8736 / 10000 : ℝ) ≤ qMid R ∧ qMid R ≤ (8751 / 10000 : ℝ)) ∧
      ((135 / 100 : ℝ) ≤ HMid R ∧ HMid R ≤ (139 / 100 : ℝ)) ∧
      ((208 / 1000 : ℝ) ≤ alphaMid R ∧ alphaMid R ≤ (224 / 1000 : ℝ)) ∧
      ((31 / 100 : ℝ) ≤ gammaSqMid R ∧ gammaSqMid R ≤ (34 / 100 : ℝ)) := by
  obtain ⟨h1, h2, h3⟩ := R_bounds hR
  have hs1 : (4898 / 10000 : ℝ) ≤ sMid R := by rw [sMid_def, cMid_def]; linarith
  have hs2 : sMid R ≤ (4962 / 10000 : ℝ) := by rw [sMid_def, cMid_def]; linarith
  have hm1 : (626 / 1000 : ℝ) ≤ mMid R := by rw [mMid_def]; nlinarith
  have hm2 : mMid R ≤ (6352 / 10000 : ℝ) := by rw [mMid_def]; nlinarith
  have hq1 : (8736 / 10000 : ℝ) ≤ qMid R := by rw [qMid_eq_linear, cMid_def]; linarith
  have hq2 : qMid R ≤ (8751 / 10000 : ℝ) := by rw [qMid_eq_linear, cMid_def]; linarith
  have hs1_sq : (4898 / 10000 : ℝ) ^ 2 ≤ sMid R ^ 2 := by nlinarith
  have hs2_sq : sMid R ^ 2 ≤ (4962 / 10000 : ℝ) ^ 2 := by nlinarith
  have hq1_sq : (8736 / 10000 : ℝ) ^ 2 ≤ qMid R ^ 2 := by nlinarith
  have hq2_sq : qMid R ^ 2 ≤ (8751 / 10000 : ℝ) ^ 2 := by nlinarith
  have hH1 : (135 / 100 : ℝ) ≤ HMid R := by rw [HMid_def]; linarith
  have hH2 : HMid R ≤ (139 / 100 : ℝ) := by rw [HMid_def]; linarith
  have ha1 : (208 / 1000 : ℝ) ≤ alphaMid R := by
    rw [alphaMid_def, le_div_iff₀ (by positivity)]; nlinarith
  have ha2 : alphaMid R ≤ (224 / 1000 : ℝ) := by
    rw [alphaMid_def, div_le_iff₀ (by positivity)]; nlinarith
  have hg_eq : gammaSqMid R = 1 - 1 / (4 * R ^ 2) := by
    rw [gammaSqMid_def, alphaMid_def]; field_simp; ring
  have h4R_lo : (4 * (604 / 1000) ^ 2 : ℝ) ≤ 4 * R ^ 2 := by nlinarith
  have h4R_hi : 4 * R ^ 2 ≤ 4 * (611 / 1000) ^ 2 := by nlinarith
  have hinv_hi : 1 / (4 * R ^ 2) ≤ 1 / (4 * (604 / 1000) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) h4R_lo
  have hinv_lo : 1 / (4 * (611 / 1000) ^ 2) ≤ 1 / (4 * R ^ 2) :=
    one_div_le_one_div_of_le (by positivity) h4R_hi
  have hg1 : (31 / 100 : ℝ) ≤ gammaSqMid R := by rw [hg_eq]; linarith
  have hg2 : gammaSqMid R ≤ (34 / 100 : ℝ) := by rw [hg_eq]; linarith
  exact ⟨⟨h1, h2⟩, ⟨hs1, hs2⟩, ⟨hm1, hm2⟩, ⟨hq1, hq2⟩, ⟨hH1, hH2⟩, ⟨ha1, ha2⟩, ⟨hg1, hg2⟩⟩

private lemma cMinus_mem_Icc {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    0 ≤ cMinus R ∧ cMinus R ≤ 1 := by
  obtain ⟨⟨h1, _⟩, ⟨hs1, hs2⟩, ⟨hm1, _⟩, _, _, _, _⟩ := mid_param_bounds hR
  rw [cMinus_def]
  exact ⟨div_nonneg (by nlinarith) (by positivity),
    (div_le_one (by positivity)).mpr (by nlinarith)⟩

private lemma uProfile_ge_one_sub {R θ : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    1 - R ≤ uProfile R θ := by
  have hsin2 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hrad_pos : 0 < 1 - R ^ 2 * Real.sin θ ^ 2 := by nlinarith [sq_nonneg R]
  have hS_sq : Real.sqrt (1 - R ^ 2 * Real.sin θ ^ 2) ^ 2 = 1 - R ^ 2 * Real.sin θ ^ 2 :=
    Real.sq_sqrt hrad_pos.le
  have hS_le : Real.sqrt (1 - R ^ 2 * Real.sin θ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith [sq_nonneg (R * Real.sin θ)]⟩
  have hS_gt_cos : R * |Real.cos θ| < Real.sqrt (1 - R ^ 2 * Real.sin θ ^ 2) := by
    have hid := Real.sin_sq_add_cos_sq θ
    have hsq : (R * |Real.cos θ|) ^ 2 < 1 - R ^ 2 * Real.sin θ ^ 2 := by
      rw [mul_pow, sq_abs]; nlinarith
    rw [← Real.sqrt_sq (mul_nonneg hR0 (abs_nonneg _))]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  have hden_pos : 0 < Real.sqrt (1 - R ^ 2 * Real.sin θ ^ 2) + R * Real.cos θ := by
    linarith [neg_abs_le (Real.cos θ), mul_le_mul_of_nonneg_left (neg_abs_le (Real.cos θ)) hR0]
  have hid := Real.sin_sq_add_cos_sq θ
  have hprod : uProfile R θ * (Real.sqrt (1 - R ^ 2 * Real.sin θ ^ 2) + R * Real.cos θ) =
      (1 - R) * (1 + R) := by
    rw [uProfile_def]; nlinarith [hS_sq]
  have hden_le : Real.sqrt (1 - R ^ 2 * Real.sin θ ^ 2) + R * Real.cos θ ≤ 1 + R := by
    nlinarith [Real.cos_le_one θ]
  nlinarith

private lemma uProfile_at_arccos_cMinus {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    uProfile R (Real.arccos (cMinus R)) = sMid R := by
  obtain ⟨⟨h1, _⟩, ⟨hs1, _⟩, _, _, _, _, _⟩ := mid_param_bounds hR
  obtain ⟨hc0, hc1⟩ := cMinus_mem_Icc hR
  rw [uProfile_def, Real.cos_arccos (by linarith) hc1, Real.sin_arccos, Real.sq_sqrt (by nlinarith)]
  have hrad : 1 - R ^ 2 * (1 - cMinus R ^ 2) = (sMid R + R * cMinus R) ^ 2 := by
    rw [cMinus_def, mMid_def]; field_simp; ring
  rw [hrad, Real.sqrt_sq (by positivity)]
  ring

/-! ### 3. Baseline Plus Antipodal Cap (`Section 6.3`) -/

/-- Exact antiderivative `\mathcal{F}_R(v)` for the antipodal radial-cap integral. -/
noncomputable def antiderivF (R v : ℝ) : ℝ :=
  (1 / (2 * R)) *
    (tangentA (mMid R) (sMid R) * mMid R * v ^ 2 / 2 +
      tangentA (mMid R) (sMid R) * v ^ 4 / 4 -
      tangentB (mMid R) (sMid R) * mMid R / v +
      tangentB (mMid R) (sMid R) * v - v ^ 2)

/-- Definitional unfolding of `antiderivF`. -/
theorem antiderivF_def (R v : ℝ) :
    antiderivF R v =
      (1 / (2 * R)) *
        (tangentA (mMid R) (sMid R) * mMid R * v ^ 2 / 2 +
          tangentA (mMid R) (sMid R) * v ^ 4 / 4 -
          tangentB (mMid R) (sMid R) * mMid R / v +
          tangentB (mMid R) (sMid R) * v - v ^ 2) := rfl

/-- Antipodal spherical-cap integral
`I_-(R) = \int_0^{\theta_-} G(U(\theta))\sin\theta\,d\theta`. -/
noncomputable def iMinus (R : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.arccos (cMinus R),
    tangentGap (mMid R) (sMid R) (uProfile R θ) * Real.sin θ

/-- Definitional unfolding of `iMinus`. -/
theorem iMinus_def (R : ℝ) :
    iMinus R =
      ∫ θ in (0 : ℝ)..Real.arccos (cMinus R),
        tangentGap (mMid R) (sMid R) (uProfile R θ) * Real.sin θ := rfl

private lemma antiderivF_hasDerivAt {R v : ℝ} (hR : R ∈ Icc ROne RZero) (hv : v ≠ 0) :
    HasDerivAt (antiderivF R)
      (tangentGap (mMid R) (sMid R) v * (mMid R + v ^ 2) / (2 * R * v ^ 2)) v := by
  obtain ⟨⟨h1, _⟩, _, ⟨hm1, _⟩, _, _, _, _⟩ := mid_param_bounds hR
  have hvm : v ^ 2 + mMid R ≠ 0 := by positivity
  set a := tangentA (mMid R) (sMid R)
  set b := tangentB (mMid R) (sMid R)
  set m := mMid R
  have hd1 := ((hasDerivAt_pow 2 v).const_mul (a * m)).div_const 2
  have hd2 := ((hasDerivAt_pow 4 v).const_mul a).div_const 4
  have hd3 : HasDerivAt (fun t : ℝ ↦ b * m / t) ((0 * v - b * m * 1) / v ^ 2) v :=
    (hasDerivAt_const v (b * m)).fun_div (hasDerivAt_id' v) hv
  have hd4 : HasDerivAt (fun t : ℝ ↦ b * t) b v := by
    simpa using (hasDerivAt_id' v).const_mul b
  have hd5 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
  have hfull := ((((hd1.fun_add hd2).fun_sub hd3).fun_add hd4).fun_sub hd5).const_mul (1 / (2 * R))
  have hfun : (fun t : ℝ ↦
      (1 / (2 * R)) * (a * m * t ^ 2 / 2 + a * t ^ 4 / 4 - b * m / t + b * t - t ^ 2)) =
      antiderivF R := funext fun t ↦ (antiderivF_def R t).symm
  refine (hfun ▸ hfull).congr_deriv ?_
  rw [tangentGap_def]
  field_simp
  ring

private lemma uProfile_hasDerivAt {R θ : ℝ} (hR : R ∈ Icc ROne RZero) :
    HasDerivAt (uProfile R)
      (R * Real.sin θ * uProfile R θ / Real.sqrt (1 - R ^ 2 * Real.sin θ ^ 2)) θ := by
  obtain ⟨⟨_, h2⟩, _, _, _, _, _, _⟩ := mid_param_bounds hR
  have hsin2 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hrad : 0 < 1 - R ^ 2 * Real.sin θ ^ 2 := by nlinarith
  have hsin2_d : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ :=
    ((hasDerivAt_pow 2 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)).congr_deriv (by ring)
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 - R ^ 2 * Real.sin t ^ 2)
      (-(R ^ 2 * (2 * Real.sin θ * Real.cos θ))) θ :=
    (hsin2_d.const_mul (R ^ 2)).const_sub 1
  have hsub := (hinner.sqrt hrad.ne').fun_sub ((Real.hasDerivAt_cos θ).const_mul R)
  have hfun : (fun t : ℝ ↦ Real.sqrt (1 - R ^ 2 * Real.sin t ^ 2) - R * Real.cos t) =
      uProfile R := funext fun t ↦ (uProfile_def R t).symm
  refine (hfun ▸ hsub).congr_deriv ?_
  rw [uProfile_def]
  have hS_ne : Real.sqrt (1 - R ^ 2 * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  field_simp
  ring

/-- Evaluation of `iMinus R` as `antiderivF R (sMid R) - antiderivF R (1 - R)` by FTC. -/
theorem iMinus_eq_antideriv {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    iMinus R = antiderivF R (sMid R) - antiderivF R (1 - R) := by
  obtain ⟨⟨h1, h2⟩, _, ⟨hm1, _⟩, _, _, _, _⟩ := mid_param_bounds hR
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.arccos (cMinus R)),
      HasDerivAt (fun t ↦ antiderivF R (uProfile R t))
        (tangentGap (mMid R) (sMid R) (uProfile R θ) * Real.sin θ) θ := by
    intro θ _
    have hu_pos : 0 < uProfile R θ := by
      have hu : 1 - R ≤ uProfile R θ := uProfile_ge_one_sub (by linarith) (by linarith)
      linarith
    have hrad : 0 < 1 - R ^ 2 * Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_le_one θ]
    have hS_sq : Real.sqrt (1 - R ^ 2 * Real.sin θ ^ 2) ^ 2 = 1 - R ^ 2 * Real.sin θ ^ 2 :=
      Real.sq_sqrt hrad.le
    have hid := Real.sin_sq_add_cos_sq θ
    have hm_u : mMid R + uProfile R θ ^ 2 =
        2 * Real.sqrt (1 - R ^ 2 * Real.sin θ ^ 2) * uProfile R θ := by
      rw [uProfile_def, mMid_def]; nlinarith
    have hcomp := (antiderivF_hasDerivAt hR hu_pos.ne').comp θ (uProfile_hasDerivAt hR)
    refine hcomp.congr_deriv ?_
    have hS_ne : Real.sqrt (1 - R ^ 2 * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
    have hu_ne : uProfile R θ ≠ 0 := hu_pos.ne'
    rw [hm_u]
    field_simp
  have hint : IntervalIntegrable
      (fun θ ↦ tangentGap (mMid R) (sMid R) (uProfile R θ) * Real.sin θ)
      volume 0 (Real.arccos (cMinus R)) := by
    refine Continuous.intervalIntegrable ?_ _ _
    have hden : ∀ t, uProfile R t ^ 2 + mMid R ≠ 0 := fun t ↦ by positivity
    have hu_cont : Continuous (uProfile R) := by
      change Continuous (fun t ↦ Real.sqrt (1 - R ^ 2 * Real.sin t ^ 2) - R * Real.cos t)
      fun_prop
    have hgap_cont : Continuous (fun t ↦ tangentGap (mMid R) (sMid R) (uProfile R t)) := by
      simp_rw [tangentGap_def]
      exact (((continuous_const.mul (hu_cont.pow 3)).add continuous_const).sub
        ((continuous_const.mul (hu_cont.pow 3)).div ((hu_cont.pow 2).add continuous_const)
          hden))
    exact hgap_cont.mul Real.continuous_sin
  rw [iMinus_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hu0 : uProfile R 0 = 1 - R := by
    rw [uProfile_def, Real.sin_zero, Real.cos_zero]; norm_num
  rw [hu0, uProfile_at_arccos_cMinus hR]

/-- Variable-`v` integral form `\eqref{eq:Iminus}` for `iMinus R`. -/
theorem iMinus_eq_integral_v {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    iMinus R =
      ∫ v in (1 - R)..(sMid R),
        tangentGap (mMid R) (sMid R) v * (mMid R + v ^ 2) / (2 * R * v ^ 2) := by
  obtain ⟨⟨h1, h2⟩, ⟨hs1, _⟩, ⟨hm1, _⟩, _, _, _, _⟩ := mid_param_bounds hR
  have h1R_le : 1 - R ≤ sMid R := by linarith
  have hderiv : ∀ v ∈ uIcc (1 - R) (sMid R),
      HasDerivAt (antiderivF R)
        (tangentGap (mMid R) (sMid R) v * (mMid R + v ^ 2) / (2 * R * v ^ 2)) v := by
    intro v hv
    rw [uIcc_of_le h1R_le] at hv
    exact antiderivF_hasDerivAt hR (by linarith [hv.1])
  have hint : IntervalIntegrable
      (fun v ↦ tangentGap (mMid R) (sMid R) v * (mMid R + v ^ 2) / (2 * R * v ^ 2))
      volume (1 - R) (sMid R) := by
    refine ContinuousOn.intervalIntegrable_of_Icc h1R_le ?_
    intro v hv
    have hv_ne : v ≠ 0 := by linarith [hv.1]
    have hvm : v ^ 2 + mMid R ≠ 0 := by positivity
    have hd_ne : 2 * R * v ^ 2 ≠ 0 := by positivity
    simp_rw [tangentGap_def]
    fun_prop (disch := first | exact hvm | exact hd_ne)
  rw [iMinus_eq_antideriv hR, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

/-- Baseline plus four antipodal caps coefficient `C(R)` in `\eqref{eq:Cdef}`. -/
noncomputable def cBaseline (R : ℝ) : ℝ :=
  (qMid R ^ 2 - 8 * sMid R ^ 5) / (3 * HMid R) +
    (4 / (3 * R * HMid R)) *
      ∫ v in (1 - R)..(sMid R), (sMid R - v) ^ 2 * tangentPoly (mMid R) (sMid R) v / v ^ 2

/-- Definitional unfolding of `cBaseline`. -/
theorem cBaseline_def (R : ℝ) :
    cBaseline R =
      (qMid R ^ 2 - 8 * sMid R ^ 5) / (3 * HMid R) +
        (4 / (3 * R * HMid R)) *
          ∫ v in (1 - R)..(sMid R),
            (sMid R - v) ^ 2 * tangentPoly (mMid R) (sMid R) v / v ^ 2 := rfl

private noncomputable def antiderivPoly (R v : ℝ) : ℝ :=
  -2 * mMid R * sMid R ^ 5 / v + 2 * sMid R ^ 5 * v +
    (-5 * mMid R * sMid R ^ 2 - 3 * sMid R ^ 4) * v ^ 2 / 2 +
    (3 * mMid R + sMid R ^ 2) * v ^ 4 / 4

private noncomputable def antiderivPolyR (R v : ℝ) : ℝ :=
  (4 * R * sMid R ^ 5 - 10 * mMid R * sMid R ^ 4) / v + 10 * sMid R ^ 4 * v +
    (10 * R * sMid R ^ 2 - 10 * mMid R * sMid R - 12 * sMid R ^ 3) * v ^ 2 / 2 +
    (-6 * R + 2 * sMid R) * v ^ 4 / 4

private lemma poly_factor_identity (m s v : ℝ) :
    (s - v) ^ 2 * tangentPoly m s v =
      2 * m * s ^ 5 + 2 * s ^ 5 * v ^ 2 +
        (-5 * m * s ^ 2 - 3 * s ^ 4) * v ^ 3 + (3 * m + s ^ 2) * v ^ 5 := by
  rw [tangentPoly_def]; ring

private lemma antiderivPoly_hasDerivAt {R v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (antiderivPoly R)
      ((sMid R - v) ^ 2 * tangentPoly (mMid R) (sMid R) v / v ^ 2) v := by
  set m := mMid R
  set s := sMid R
  have hd1 :
      HasDerivAt (fun t : ℝ ↦ -2 * m * s ^ 5 / t) ((0 * v - (-2 * m * s ^ 5) * 1) / v ^ 2) v :=
    (hasDerivAt_const v (-2 * m * s ^ 5)).fun_div (hasDerivAt_id' v) hv
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * s ^ 5 * t) (2 * s ^ 5) v := by
    simpa using (hasDerivAt_id' v).const_mul (2 * s ^ 5)
  have hd3 := ((hasDerivAt_pow 2 v).const_mul (-5 * m * s ^ 2 - 3 * s ^ 4)).div_const 2
  have hd4 := ((hasDerivAt_pow 4 v).const_mul (3 * m + s ^ 2)).div_const 4
  have hfun : (fun t : ℝ ↦ -2 * m * s ^ 5 / t + 2 * s ^ 5 * t +
      (-5 * m * s ^ 2 - 3 * s ^ 4) * t ^ 2 / 2 + (3 * m + s ^ 2) * t ^ 4 / 4) =
      antiderivPoly R := rfl
  refine (hfun ▸ (((hd1.fun_add hd2).fun_add hd3).fun_add hd4)).congr_deriv ?_
  rw [poly_factor_identity]; field_simp; ring

private noncomputable def jMinusClosed (R : ℝ) : ℝ :=
  antiderivPoly R (sMid R) - antiderivPoly R (1 - R)

private lemma integral_poly_eq_jMinusClosed {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    ∫ v in (1 - R)..(sMid R), (sMid R - v) ^ 2 * tangentPoly (mMid R) (sMid R) v / v ^ 2 =
      jMinusClosed R := by
  obtain ⟨⟨_, h2⟩, ⟨hs1, _⟩, _, _, _, _, _⟩ := mid_param_bounds hR
  have h1R_le : 1 - R ≤ sMid R := by linarith
  have hderiv : ∀ v ∈ uIcc (1 - R) (sMid R),
      HasDerivAt (antiderivPoly R)
        ((sMid R - v) ^ 2 * tangentPoly (mMid R) (sMid R) v / v ^ 2) v := fun v hv ↦
    antiderivPoly_hasDerivAt (by rw [uIcc_of_le h1R_le] at hv; linarith [hv.1])
  have hint : IntervalIntegrable
      (fun v ↦ (sMid R - v) ^ 2 * tangentPoly (mMid R) (sMid R) v / v ^ 2)
      volume (1 - R) (sMid R) := by
    refine ContinuousOn.intervalIntegrable_of_Icc h1R_le ?_
    intro v hv
    simp_rw [tangentPoly_def]
    fun_prop (disch := exact pow_ne_zero 2 (by linarith [hv.1]))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Identity relating the baseline plus four antipodal caps to `Real.pi * cBaseline R`. -/
theorem baseline_plus_antipodal_eq {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    ((2 / 3 - 4 * tangentB (mMid R) (sMid R)) * Real.pi + 8 * Real.pi * iMinus R) /
        (3 * tangentA (mMid R) (sMid R) - 2) =
      Real.pi * cBaseline R := by
  obtain ⟨⟨h1, h2⟩, ⟨hs1, _⟩, ⟨hm1, _⟩, ⟨hq1, _⟩, ⟨hH1, _⟩, _, _⟩ := mid_param_bounds hR
  have hq_ne : qMid R ≠ 0 := by linarith
  have hH_ne : HMid R ≠ 0 := by linarith
  have h1R_le : 1 - R ≤ sMid R := by linarith
  have hI : iMinus R =
      (1 / (3 * R * qMid R ^ 2)) *
        ∫ v in (1 - R)..(sMid R),
          (sMid R - v) ^ 2 * tangentPoly (mMid R) (sMid R) v / v ^ 2 := by
    rw [iMinus_eq_integral_v hR, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le h1R_le] at hv
    have hv_ne : v ≠ 0 := by linarith [hv.1]
    have hfac := tangentGap_eq_factor (m := mMid R) (s := sMid R) (v := v)
      (by positivity) (by positivity)
    rw [← qMid_def] at hfac
    have hgap : tangentGap (mMid R) (sMid R) v =
        2 * (sMid R - v) ^ 2 * tangentPoly (mMid R) (sMid R) v /
          (3 * qMid R ^ 2 * (mMid R + v ^ 2)) := by
      have hmv : mMid R + v ^ 2 ≠ 0 := by positivity
      calc tangentGap (mMid R) (sMid R) v
          = ((mMid R + v ^ 2) * tangentGap (mMid R) (sMid R) v) / (mMid R + v ^ 2) := by
              field_simp
        _ = (2 * (sMid R - v) ^ 2 * tangentPoly (mMid R) (sMid R) v / (3 * qMid R ^ 2)) /
              (mMid R + v ^ 2) := by rw [hfac]
        _ = _ := by field_simp
    rw [hgap]; field_simp
  rw [three_mul_tangentA_sub_two_eq hq_ne, hI, cBaseline_def, tangentB_def, ← qMid_def]
  field_simp; ring

private lemma hasDerivAt_mMid (R : ℝ) : HasDerivAt mMid (-2 * R) R := by
  have h := (hasDerivAt_pow 2 R).const_sub 1
  exact (h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ (mMid_def r).symm)).congr_deriv (by ring)

private lemma hasDerivAt_sMid (R : ℝ) : HasDerivAt sMid 1 R :=
  ((hasDerivAt_id' R).sub_const cMid).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ (sMid_def r).symm)

private lemma hasDerivAt_qMid (R : ℝ) : HasDerivAt qMid (-2 * cMid) R := by
  have h : HasDerivAt (fun r : ℝ ↦ 1 - 2 * cMid * r + cMid ^ 2) (-2 * cMid) R := by
    have h1 := ((hasDerivAt_id' R).const_mul (2 * cMid)).const_sub 1
    exact (h1.add_const (cMid ^ 2)).congr_deriv (by ring)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ qMid_eq_linear r)

private lemma hasDerivAt_HMid (R : ℝ) :
    HasDerivAt HMid (-4 * R - 2 * cMid + 4 * cMid * qMid R) R := by
  have hs2 := (hasDerivAt_pow 2 (sMid R)).comp R (hasDerivAt_sMid R)
  have hq2 := (hasDerivAt_pow 2 (qMid R)).comp R (hasDerivAt_qMid R)
  have hfull := (hs2.fun_add ((hasDerivAt_mMid R).const_mul 3)).fun_sub hq2
  have hfun : (fun r : ℝ ↦ sMid r ^ 2 + 3 * mMid r - qMid r ^ 2) = HMid :=
    funext fun r ↦ (HMid_def r).symm
  refine (hfun ▸ hfull).congr_deriv ?_
  rw [sMid_def]; ring

private lemma hasDerivAt_antiderivPoly_comp {u : ℝ → ℝ} {u' R : ℝ}
    (hu : HasDerivAt u u' R) (hu0 : u R ≠ 0) :
    HasDerivAt (fun r ↦ antiderivPoly r (u r))
      (antiderivPolyR R (u R) +
        ((sMid R - u R) ^ 2 * tangentPoly (mMid R) (sMid R) (u R) / u R ^ 2) * u') R := by
  have hm := hasDerivAt_mMid R
  have hs := hasDerivAt_sMid R
  have hs2 := (hasDerivAt_pow 2 (sMid R)).comp R hs
  have hs4 := (hasDerivAt_pow 4 (sMid R)).comp R hs
  have hs5 := (hasDerivAt_pow 5 (sMid R)).comp R hs
  have hu2 := (hasDerivAt_pow 2 (u R)).comp R hu
  have hu4 := (hasDerivAt_pow 4 (u R)).comp R hu
  have h1 := ((hm.const_mul (-2)).fun_mul hs5).fun_div hu hu0
  have h2 := (hs5.const_mul 2).fun_mul hu
  have h3 := ((((hm.const_mul (-5)).fun_mul hs2).fun_sub (hs4.const_mul 3)).fun_mul hu2).div_const 2
  have h4 := (((hm.const_mul 3).fun_add hs2).fun_mul hu4).div_const 4
  refine (((h1.fun_add h2).fun_add h3).fun_add h4).congr_deriv ?_
  dsimp only [Function.comp_def]
  rw [poly_factor_identity, antiderivPolyR]
  field_simp; ring

private noncomputable def polyR (R v : ℝ) : ℝ :=
  -4 * R * sMid R ^ 3 + 6 * mMid R * sMid R ^ 2 - 8 * R * sMid R ^ 2 * v +
    8 * mMid R * sMid R * v - 12 * R * sMid R * v ^ 2 + 6 * mMid R * v ^ 2 -
    6 * R * v ^ 3 + 6 * sMid R ^ 2 * v ^ 2 + 2 * sMid R * v ^ 3

private lemma antiderivPolyR_hasDerivAt {R v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (antiderivPolyR R)
      ((2 * (sMid R - v) * tangentPoly (mMid R) (sMid R) v +
        (sMid R - v) ^ 2 * polyR R v) / v ^ 2) v := by
  set m := mMid R
  set s := sMid R
  have h1 : HasDerivAt (fun t : ℝ ↦ (4 * R * s ^ 5 - 10 * m * s ^ 4) / t)
      ((0 * v - (4 * R * s ^ 5 - 10 * m * s ^ 4) * 1) / v ^ 2) v :=
    (hasDerivAt_const v (4 * R * s ^ 5 - 10 * m * s ^ 4)).fun_div (hasDerivAt_id' v) hv
  have h2 : HasDerivAt (fun t : ℝ ↦ 10 * s ^ 4 * t) (10 * s ^ 4) v := by
    simpa using (hasDerivAt_id' v).const_mul (10 * s ^ 4)
  have h3 := ((hasDerivAt_pow 2 v).const_mul (10 * R * s ^ 2 - 10 * m * s - 12 * s ^ 3)).div_const 2
  have h4 := ((hasDerivAt_pow 4 v).const_mul (-6 * R + 2 * s)).div_const 4
  refine (((h1.fun_add h2).fun_add h3).fun_add h4).congr_deriv ?_
  rw [tangentPoly_def, polyR]; field_simp; ring

private lemma integral_sub_pow_eq (a b : ℝ) (k : ℕ) :
    ∫ v in a..b, (b - v) ^ k = (b - a) ^ (k + 1) / ((k : ℝ) + 1) := by
  have hderiv : ∀ v ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ -((b - t) ^ (k + 1)) / ((k : ℝ) + 1)) ((b - v) ^ k) v := by
    intro v _
    have h1 : HasDerivAt (fun t : ℝ ↦ b - t) (-1) v :=
      ((hasDerivAt_id' v).const_sub b).congr_deriv (by norm_num)
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hp := (hasDerivAt_pow (k + 1) (b - v)).comp v h1
    refine (((hp.neg).div_const ((k : ℝ) + 1)).congr_deriv ?_)
    push_cast; field_simp
  have hint : IntervalIntegrable (fun v ↦ (b - v) ^ k) volume a b :=
    (by fun_prop : Continuous fun v ↦ (b - v) ^ k).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [sub_self, zero_pow (Nat.succ_ne_zero k), neg_zero, zero_div, zero_sub]
  ring

private lemma jMinusClosed_bounds {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    0 ≤ jMinusClosed R ∧ jMinusClosed R ≤ 3 / 1000 ∧
      antiderivPolyR R (sMid R) - antiderivPolyR R (1 - R) +
        (sMid R - (1 - R)) ^ 2 * tangentPoly (mMid R) (sMid R) (1 - R) / (1 - R) ^ 2 ≤
        15 / 100 := by
  obtain ⟨⟨h1, h2⟩, ⟨hs1, hs2⟩, ⟨hm1, hm2⟩, _, _, _, _⟩ := mid_param_bounds hR
  have h1R_lo : (389 / 1000 : ℝ) ≤ 1 - R := by linarith
  have h1R_le : 1 - R ≤ sMid R := by linarith
  have hL_le : sMid R - (1 - R) ≤ 108 / 1000 := by linarith
  have hP_le : ∀ v ∈ Icc (1 - R) (sMid R), tangentPoly (mMid R) (sMid R) v / v ^ 2 ≤ 6 := by
    intro v hv
    have hv_lo : (389 / 1000 : ℝ) ≤ v := le_trans h1R_lo hv.1
    have hv_hi : v ≤ (4962 / 10000 : ℝ) := le_trans hv.2 hs2
    have hs3 : sMid R ^ 3 ≤ (4962 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hs2 3
    have hs2' : sMid R ^ 2 ≤ (4962 / 10000 : ℝ) ^ 2 := by nlinarith
    have hv2 : v ^ 2 ≤ (4962 / 10000 : ℝ) ^ 2 := by nlinarith
    have hv3 : v ^ 3 ≤ (4962 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hv_hi 3
    rw [tangentPoly_def, div_le_iff₀ (by positivity)]
    have t1 : 2 * mMid R * sMid R ^ 3 ≤ 2 * (6352 / 10000) * (4962 / 10000) ^ 3 := by gcongr
    have t2 : 4 * mMid R * sMid R ^ 2 * v ≤
        4 * (6352 / 10000) * (4962 / 10000) ^ 2 * (4962 / 10000) := by gcongr
    have t3 : 6 * mMid R * sMid R * v ^ 2 ≤
        6 * (6352 / 10000) * (4962 / 10000) * (4962 / 10000) ^ 2 := by gcongr
    have t4 : 3 * mMid R * v ^ 3 ≤ 3 * (6352 / 10000) * (4962 / 10000) ^ 3 := by gcongr
    have t5 : 2 * sMid R ^ 3 * v ^ 2 ≤ 2 * (4962 / 10000) ^ 3 * (4962 / 10000) ^ 2 := by gcongr
    have t6 : sMid R ^ 2 * v ^ 3 ≤ (4962 / 10000) ^ 2 * (4962 / 10000) ^ 3 := by gcongr
    nlinarith
  have hPR_le : ∀ v ∈ Icc (1 - R) (sMid R), polyR R v / v ^ 2 ≤ 19 := by
    intro v hv
    have hv_lo : (389 / 1000 : ℝ) ≤ v := le_trans h1R_lo hv.1
    have hv_hi : v ≤ (4962 / 10000 : ℝ) := le_trans hv.2 hs2
    have hs3_lo : (4898 / 10000 : ℝ) ^ 3 ≤ sMid R ^ 3 := pow_le_pow_left₀ (by norm_num) hs1 3
    have hs2_lo : (4898 / 10000 : ℝ) ^ 2 ≤ sMid R ^ 2 := by nlinarith
    have hs2_hi : sMid R ^ 2 ≤ (4962 / 10000 : ℝ) ^ 2 := by nlinarith
    have hv2_lo : (389 / 1000 : ℝ) ^ 2 ≤ v ^ 2 := by nlinarith
    have hv2_hi : v ^ 2 ≤ (4962 / 10000 : ℝ) ^ 2 := by nlinarith
    have hv3_lo : (389 / 1000 : ℝ) ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ (by norm_num) hv_lo 3
    have hv3_hi : v ^ 3 ≤ (4962 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hv_hi 3
    rw [polyR, div_le_iff₀ (by positivity)]
    have n1 : 4 * (604 / 1000) * (4898 / 10000) ^ 3 ≤ 4 * R * sMid R ^ 3 := by gcongr
    have n2 : 8 * (604 / 1000) * (4898 / 10000) ^ 2 * (389 / 1000) ≤ 8 * R * sMid R ^ 2 * v := by
      gcongr
    have n3 : 12 * (604 / 1000) * (4898 / 10000) * (389 / 1000) ^ 2 ≤ 12 * R * sMid R * v ^ 2 := by
      gcongr
    have n4 : 6 * (604 / 1000) * (389 / 1000) ^ 3 ≤ 6 * R * v ^ 3 := by gcongr
    have p1 : 6 * mMid R * sMid R ^ 2 ≤ 6 * (6352 / 10000) * (4962 / 10000) ^ 2 := by gcongr
    have p2 : 8 * mMid R * sMid R * v ≤ 8 * (6352 / 10000) * (4962 / 10000) * (4962 / 10000) := by
      gcongr
    have p3 : 6 * mMid R * v ^ 2 ≤ 6 * (6352 / 10000) * (4962 / 10000) ^ 2 := by gcongr
    have p4 : 6 * sMid R ^ 2 * v ^ 2 ≤ 6 * (4962 / 10000) ^ 2 * (4962 / 10000) ^ 2 := by gcongr
    have p5 : 2 * sMid R * v ^ 3 ≤ 2 * (4962 / 10000) * (4962 / 10000) ^ 3 := by gcongr
    nlinarith
  have hj_nonneg : 0 ≤ jMinusClosed R := by
    rw [← integral_poly_eq_jMinusClosed hR]
    refine intervalIntegral.integral_nonneg h1R_le fun v hv ↦ ?_
    have hv0 : 0 ≤ v := by linarith [hv.1]
    have hP := tangentPoly_nonneg (m := mMid R) (s := sMid R) (by linarith) (by linarith) hv0
    exact div_nonneg (mul_nonneg (sq_nonneg _) hP) (sq_nonneg _)
  have hj_le : jMinusClosed R ≤ 3 / 1000 := by
    rw [← integral_poly_eq_jMinusClosed hR]
    have hint1 : IntervalIntegrable
        (fun v ↦ (sMid R - v) ^ 2 * tangentPoly (mMid R) (sMid R) v / v ^ 2)
        volume (1 - R) (sMid R) := by
      refine ContinuousOn.intervalIntegrable_of_Icc h1R_le ?_
      intro v hv; simp_rw [tangentPoly_def]
      fun_prop (disch := exact pow_ne_zero 2 (by linarith [hv.1]))
    have hint2 : IntervalIntegrable (fun v ↦ 6 * (sMid R - v) ^ 2) volume (1 - R) (sMid R) :=
      (by fun_prop : Continuous fun v ↦ 6 * (sMid R - v) ^ 2).intervalIntegrable _ _
    have hbound := intervalIntegral.integral_mono_on h1R_le hint1 hint2 fun v hv ↦ by
      rw [show (sMid R - v) ^ 2 * tangentPoly (mMid R) (sMid R) v / v ^ 2 =
          (tangentPoly (mMid R) (sMid R) v / v ^ 2) * (sMid R - v) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (hP_le v hv) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul, integral_sub_pow_eq (1 - R) (sMid R) 2] at hbound
    have hL0 : 0 ≤ sMid R - (1 - R) := sub_nonneg.mpr h1R_le
    have hL3 := pow_le_pow_left₀ hL0 hL_le 3
    norm_num at hbound; linarith
  have hbd_term : (sMid R - (1 - R)) ^ 2 * tangentPoly (mMid R) (sMid R) (1 - R) / (1 - R) ^ 2 ≤
      6 * (sMid R - (1 - R)) ^ 2 := by
    rw [show (sMid R - (1 - R)) ^ 2 * tangentPoly (mMid R) (sMid R) (1 - R) / (1 - R) ^ 2 =
        (tangentPoly (mMid R) (sMid R) (1 - R) / (1 - R) ^ 2) * (sMid R - (1 - R)) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (hP_le (1 - R) ⟨le_rfl, h1R_le⟩) (sq_nonneg _)
  have hint_term : antiderivPolyR R (sMid R) - antiderivPolyR R (1 - R) ≤
      6 * (sMid R - (1 - R)) ^ 2 + (19 / 3) * (sMid R - (1 - R)) ^ 3 := by
    have hd_ant : ∀ v ∈ uIcc (1 - R) (sMid R),
        HasDerivAt (antiderivPolyR R)
          ((2 * (sMid R - v) * tangentPoly (mMid R) (sMid R) v +
            (sMid R - v) ^ 2 * polyR R v) / v ^ 2) v := fun v hv ↦
      antiderivPolyR_hasDerivAt (by rw [uIcc_of_le h1R_le] at hv; linarith [hv.1])
    have hint1 : IntervalIntegrable
        (fun v ↦ (2 * (sMid R - v) * tangentPoly (mMid R) (sMid R) v +
          (sMid R - v) ^ 2 * polyR R v) / v ^ 2) volume (1 - R) (sMid R) := by
      refine ContinuousOn.intervalIntegrable_of_Icc h1R_le ?_
      intro v hv; simp_rw [tangentPoly_def, polyR]
      fun_prop (disch := exact pow_ne_zero 2 (by linarith [hv.1]))
    have hi1 : IntervalIntegrable (fun v ↦ 12 * (sMid R - v)) volume (1 - R) (sMid R) :=
      (by fun_prop : Continuous fun v ↦ 12 * (sMid R - v)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun v ↦ 19 * (sMid R - v) ^ 2) volume (1 - R) (sMid R) :=
      (by fun_prop : Continuous fun v ↦ 19 * (sMid R - v) ^ 2).intervalIntegrable _ _
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ant hint1]
    have hbound := intervalIntegral.integral_mono_on h1R_le hint1 (hi1.add hi2) fun v hv ↦ by
      have hsv : 0 ≤ sMid R - v := sub_nonneg.mpr hv.2
      calc (2 * (sMid R - v) * tangentPoly (mMid R) (sMid R) v +
            (sMid R - v) ^ 2 * polyR R v) / v ^ 2
          = 2 * (sMid R - v) * (tangentPoly (mMid R) (sMid R) v / v ^ 2) +
              (sMid R - v) ^ 2 * (polyR R v / v ^ 2) := by ring
        _ ≤ 2 * (sMid R - v) * 6 + (sMid R - v) ^ 2 * 19 :=
            add_le_add (mul_le_mul_of_nonneg_left (hP_le v hv) (by linarith))
              (mul_le_mul_of_nonneg_left (hPR_le v hv) (sq_nonneg _))
        _ = 12 * (sMid R - v) + 19 * (sMid R - v) ^ 2 := by ring
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      show (fun v ↦ sMid R - v) = (fun v ↦ (sMid R - v) ^ 1) from by ext; simp,
      integral_sub_pow_eq (1 - R) (sMid R) 1, integral_sub_pow_eq (1 - R) (sMid R) 2] at hbound
    norm_num at hbound; linarith
  have hL0 : 0 ≤ sMid R - (1 - R) := sub_nonneg.mpr h1R_le
  have hL2 : (sMid R - (1 - R)) ^ 2 ≤ (108 / 1000) ^ 2 := by nlinarith
  have hL3 : (sMid R - (1 - R)) ^ 3 ≤ (108 / 1000) ^ 3 := pow_le_pow_left₀ hL0 hL_le 3
  exact ⟨hj_nonneg, hj_le, by linarith⟩

private noncomputable def cBaselineClosed (R : ℝ) : ℝ :=
  (qMid R ^ 2 - 8 * sMid R ^ 5) / (3 * HMid R) + (4 / (3 * R * HMid R)) * jMinusClosed R

private lemma cBaseline_deriv_neg_arith {R H q s H' J j' : ℝ}
    (h1 : (604 / 1000 : ℝ) ≤ R) (h2 : R ≤ 611 / 1000)
    (hs1 : (4898 / 10000 : ℝ) ≤ s) (hs2 : s ≤ 4962 / 10000)
    (hq1 : (8736 / 10000 : ℝ) ≤ q) (hq2 : q ≤ 8751 / 10000)
    (hH1 : (135 / 100 : ℝ) ≤ H) (hH2 : H ≤ 139 / 100)
    (hH' : H' = -4 * R - 2 * cMid + 4 * cMid * q)
    (hj_nn : 0 ≤ J) (hj_le : J ≤ 3 / 1000) (hj'_le : j' ≤ 15 / 100) :
    ((-4 * cMid * q - 40 * s ^ 4) * H - (q ^ 2 - 8 * s ^ 5) * H') / (3 * H ^ 2) +
      ((-4 * (H + R * H') / (3 * (R * H) ^ 2)) * J + 4 / (3 * R * H) * j') < 0 := by
  have hHp_lo : -H' ≤ 228 / 100 := by rw [hH', cMid_def]; linarith
  have hHp_nn : 0 ≤ -H' := by rw [hH', cMid_def]; linarith
  have hn_nn : 0 ≤ q ^ 2 - 8 * s ^ 5 := by nlinarith [pow_le_pow_left₀ (by linarith) hs2 5]
  have hn_le : q ^ 2 - 8 * s ^ 5 ≤ 55 / 100 := by nlinarith [pow_le_pow_left₀ (by linarith) hs1 5]
  have hnp_le : -4 * cMid * q - 40 * s ^ 4 ≤ -270 / 100 := by
    rw [cMid_def]; nlinarith [pow_le_pow_left₀ (by linarith) hs1 4]
  have hnum1 : (-4 * cMid * q - 40 * s ^ 4) * H - (q ^ 2 - 8 * s ^ 5) * H' ≤ -239 / 100 := by
    have h1' : (-4 * cMid * q - 40 * s ^ 4) * H ≤ (-270 / 100) * (135 / 100) := by nlinarith
    have h2' : -(q ^ 2 - 8 * s ^ 5) * H' ≤ (55 / 100) * (228 / 100) := by nlinarith
    linarith
  have hd1_le : ((-4 * cMid * q - 40 * s ^ 4) * H - (q ^ 2 - 8 * s ^ 5) * H') / (3 * H ^ 2) ≤
      -41 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show 3 * H ^ 2 ≤ 3 * (139 / 100) ^ 2 by nlinarith]
  have haF_nn : 0 ≤ 4 / (3 * R * H) := by positivity
  have haF_le : 4 / (3 * R * H) ≤ 164 / 100 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have haF'_le : -4 * (H + R * H') / (3 * (R * H) ^ 2) ≤ (6 / 100) * (4 / (3 * R * H)) := by
    have hRH' : -R * H' ≤ (611 / 1000) * (228 / 100) := by nlinarith
    have hRH_lo : (604 / 1000) * (135 / 100) ≤ R * H := by nlinarith
    have hnum_le : -4 * (H + R * H') ≤ (24 / 100) * (R * H) := by linarith
    rw [show (6 / 100) * (4 / (3 * R * H)) = (24 / 100) / (3 * R * H) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hnum_le (by positivity : 0 ≤ 3 * R * H)]
  have hj'_bound : 4 / (3 * R * H) * j' ≤ (164 / 100) * (15 / 100) := by
    rcases le_total 0 j' with hj0 | hj0
    · exact mul_le_mul haF_le hj'_le hj0 (by norm_num)
    · exact (mul_nonpos_of_nonneg_of_nonpos haF_nn hj0).trans (by norm_num)
  have haFj_bound : (-4 * (H + R * H') / (3 * (R * H) ^ 2)) * J ≤
      ((6 / 100) * (4 / (3 * R * H))) * J := mul_le_mul_of_nonneg_right haF'_le hj_nn
  have haFj_le2 : ((6 / 100) * (4 / (3 * R * H))) * J ≤ (6 / 100) * (164 / 100) * (3 / 1000) :=
    mul_le_mul (mul_le_mul_of_nonneg_left haF_le (by norm_num)) hj_le hj_nn (by norm_num)
  linarith

private lemma cBaselineClosed_deriv_neg {R : ℝ} (hR_oo : R ∈ Ioo ROne RZero) :
    ∃ d, HasDerivAt cBaselineClosed d R ∧ d < 0 := by
  have hR : R ∈ Icc ROne RZero := Ioo_subset_Icc_self hR_oo
  obtain ⟨⟨h1, h2⟩, ⟨hs1, hs2⟩, _, ⟨hq1, hq2⟩, ⟨hH1, hH2⟩, _, _⟩ := mid_param_bounds hR
  have hH_ne : 3 * HMid R ≠ 0 := by linarith
  have hRH_ne : 3 * R * HMid R ≠ 0 := by positivity
  have hs_ne : sMid R ≠ 0 := by linarith
  have h1R_ne : 1 - R ≠ 0 := by linarith
  set H' := -4 * R - 2 * cMid + 4 * cMid * qMid R
  have hH := hasDerivAt_HMid R
  have hq := hasDerivAt_qMid R
  have hs := hasDerivAt_sMid R
  have hq2' := (hasDerivAt_pow 2 (qMid R)).comp R hq
  have hs5 := (hasDerivAt_pow 5 (sMid R)).comp R hs
  have hn : HasDerivAt (fun r ↦ qMid r ^ 2 - 8 * sMid r ^ 5)
      (-4 * cMid * qMid R - 40 * sMid R ^ 4) R :=
    (hq2'.fun_sub (hs5.const_mul 8)).congr_deriv (by ring)
  have hterm1 : HasDerivAt (fun r ↦ (qMid r ^ 2 - 8 * sMid r ^ 5) / (3 * HMid r))
      (((-4 * cMid * qMid R - 40 * sMid R ^ 4) * HMid R -
        (qMid R ^ 2 - 8 * sMid R ^ 5) * H') / (3 * HMid R ^ 2)) R :=
    (hn.fun_div (hH.const_mul 3) hH_ne).congr_deriv (by field_simp; ring)
  have haF : HasDerivAt (fun r ↦ 4 / (3 * r * HMid r))
      (-4 * (HMid R + R * H') / (3 * (R * HMid R) ^ 2)) R := by
    have hden := (((hasDerivAt_id' R).const_mul 3).fun_mul hH).congr_deriv (by
      dsimp only [H'])
    exact ((hasDerivAt_const R 4).fun_div hden hRH_ne).congr_deriv (by
      field_simp; dsimp only [H']; ring)
  have hj_comp1 := hasDerivAt_antiderivPoly_comp hs hs_ne
  have hj_comp2 := hasDerivAt_antiderivPoly_comp
    (u := fun r : ℝ ↦ 1 - r) (u' := -1)
    (((hasDerivAt_id' R).const_sub 1).congr_deriv (by norm_num)) h1R_ne
  set j' := antiderivPolyR R (sMid R) - antiderivPolyR R (1 - R) +
    (sMid R - (1 - R)) ^ 2 * tangentPoly (mMid R) (sMid R) (1 - R) / (1 - R) ^ 2
  have hj : HasDerivAt jMinusClosed j' R := (hj_comp1.fun_sub hj_comp2).congr_deriv (by
    dsimp only [j']
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_div, mul_one,
      add_zero, mul_neg]
    ring)
  obtain ⟨hj_nn, hj_le, hj'_le⟩ := jMinusClosed_bounds hR
  exact ⟨_, hterm1.fun_add (haF.fun_mul hj),
    cBaseline_deriv_neg_arith h1 h2 hs1 hs2 hq1 hq2 hH1 hH2 rfl hj_nn hj_le hj'_le⟩

/-- Strict monotonicity `lem:Cmonotone`: `cBaseline` is strictly decreasing on `[ROne, RZero]`. -/
theorem cBaseline_strictAntiOn : StrictAntiOn cBaseline (Icc ROne RZero) := by
  have heq : ∀ R ∈ Icc ROne RZero, cBaseline R = cBaselineClosed R := fun R hR ↦ by
    rw [cBaseline_def, integral_poly_eq_jMinusClosed hR]; rfl
  have hcont : ContinuousOn cBaselineClosed (Icc ROne RZero) := by
    change ContinuousOn (fun R ↦ (qMid R ^ 2 - 8 * sMid R ^ 5) / (3 * HMid R) +
      (4 / (3 * R * HMid R)) * jMinusClosed R) (Icc ROne RZero)
    intro R hR
    obtain ⟨⟨h1, h2⟩, ⟨hs1, _⟩, _, _, ⟨hH1, _⟩, _, _⟩ := mid_param_bounds hR
    have hH_ne : 3 * HMid R ≠ 0 := by linarith
    have hRH_ne : 3 * R * HMid R ≠ 0 := by positivity
    have hs_ne : sMid R ≠ 0 := by linarith
    have h1R_ne : 1 - R ≠ 0 := by linarith
    simp_rw [jMinusClosed, antiderivPoly, HMid_def, qMid_def, sMid_def, mMid_def]
    fun_prop (disch := first | exact hH_ne | exact hRH_ne | exact hs_ne | exact h1R_ne)
  have hanti : StrictAntiOn cBaselineClosed (Icc ROne RZero) :=
    strictAntiOn_of_deriv_neg (convex_Icc ROne RZero) hcont fun R hR ↦ by
      rw [interior_Icc] at hR
      obtain ⟨d, hd, hd_neg⟩ := cBaselineClosed_deriv_neg hR
      rwa [hd.deriv]
  intro R1 h1 R2 h2 h12
  rw [heq R1 h1, heq R2 h2]
  exact hanti h1 h2 h12

/-- Exact rational endpoint evaluation `\eqref{eq:Cendpoint}`: `cBaseline RZero = cRZeroRat`. -/
theorem cBaseline_at_RZero : cBaseline RZero = cRZeroRat := by
  have hmem : RZero ∈ Icc ROne RZero := ⟨ROne_lt_RZero.le, le_rfl⟩
  rw [cBaseline_def, integral_poly_eq_jMinusClosed hmem]
  rw [jMinusClosed, antiderivPoly, antiderivPoly, HMid_def, qMid_def, sMid_def, mMid_def,
    RZero_def, cMid_def, cRZeroRat_def]
  norm_num

end Papers.arxiv_2610_13964
