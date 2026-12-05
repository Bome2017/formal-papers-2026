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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Constants and Analytic Bounds for the 3D Blaschke--Lebesgue Lower Bound

Exact rational parameters, transcendental enclosures, and elementary monotonicity and endpoint
bounds used across the three circumradius regimes of the `0.41275` lower bound for the
three-dimensional Blaschke--Lebesgue problem.

## Main declarations

- **Elementary transcendental bounds (`lem:constants`)**: `pi_gt_piMinus`, `piMinus_lt_pi`,
  `pi_lt_piPlus`, `lt_piPlus`, `sqrt_three_gt`, `sqrt_three_lt`, `sqrt_two_thirds_lt`,
  `arcsin_one_third_gt`, `arcsin_one_third_lt`.
- **Near-Jung constants and function**: `piMinus`, `piPlus`, `IStar`, `bZero`, `kZero`,
  `phiZero`, `betaZero`, `JZero`, `jZero`, `EZero`, `nearJungBound`,
  `nearJungBound_eq_rpow`, `nearJungBound_eq_sqrt_cube`, `nearJungBound_antitoneOn`.
- **Regime parameters and endpoint inequalities**: `ROne`, `RZero`, `mOne`, `sOne`, `cMid`,
  `DZero`, `cRZeroRat`, `pPlusRZeroRat`, `JZero_gt`, `JZero_lt`, `jZero_lt`, `jZero_pos`,
  `betaZero_gt_pi_div_two`, `bZero_mul_phiZero_sub_kZero`, `bZero_phiZero_sub_kZero_pos`,
  `DZero_lt`, `DZero_pos`, `half_le_ROne`, `ROne_lt_RZero`, `sixZeroNine_le_RZero`,
  `RZero_lt_sqrt_three_eighths`, `sharpDeficit_at_RZero`, `nearJungBound_DZero_gt`,
  `nearJungBound_DZero_gt_target`, `smallRadius_tangent_exact`, `smallRadiusBound_gt`,
  `smallRadiusBound_gt_target`, `pPlusRZeroRat_gt`, `intermediateRadiusBound_gt`,
  `intermediateRadiusBound_gt_target`.

## Source correspondence

Formalizes the constant definitions, Lemma `lem:constants`, monotonicity of `B(D)` in
`\eqref{eq:B}`, and the exact rational/analytic endpoint bounds from Sections 1, 2, 6.1, 6.4,
and 6.5 (`\eqref{eq:small-analytic}`, `\eqref{eq:Cendpoint}`, `\eqref{eq:intermediate-final}`,
`\eqref{eq:near-jung-final}`) of
`Blaschke_Lebesgue_ANALYTIC_FINAL.tex`.

-/

@[expose] public section

namespace Papers.arxiv_2610_13964

/-! ### Exact Paper Definitions -/

/-- Rational lower bound `\pi_- = 103993 / 33102` for `\pi`. -/
noncomputable def piMinus : ℝ := 103993 / 33102

/-- Definitional unfolding of `piMinus`. -/
theorem piMinus_def : piMinus = 103993 / 33102 := rfl

/-- Rational upper bound `\pi_+ = 104348 / 33215` for `\pi`. -/
noncomputable def piPlus : ℝ := 104348 / 33215

/-- Definitional unfolding of `piPlus`. -/
theorem piPlus_def : piPlus = 104348 / 33215 := rfl

/-- Rational lower bound `I_* = 151889 / 2500000` for the regular face integral. -/
noncomputable def IStar : ℝ := 151889 / 2500000

/-- Definitional unfolding of `IStar`. -/
theorem IStar_def : IStar = 151889 / 2500000 := rfl

/-- Altitude parameter `b_0 = \sqrt{3} / 2` of a regular unit-edge face. -/
noncomputable def bZero : ℝ := Real.sqrt 3 / 2

/-- Definitional unfolding of `bZero`. -/
theorem bZero_def : bZero = Real.sqrt 3 / 2 := rfl

/-- Inradius parameter `k_0 = \sqrt{3} / 6` of a regular unit-edge face. -/
noncomputable def kZero : ℝ := Real.sqrt 3 / 6

/-- Definitional unfolding of `kZero`. -/
theorem kZero_def : kZero = Real.sqrt 3 / 6 := rfl

/-- Regular-face flank angle `\phi_0 = \arcsin(1 / 3)`. -/
noncomputable def phiZero : ℝ := Real.arcsin (1 / 3)

/-- Definitional unfolding of `phiZero`. -/
theorem phiZero_def : phiZero = Real.arcsin (1 / 3) := rfl

/-- Regular tetrahedron exterior dihedral angle `\beta_0 = \pi / 2 + \phi_0`. -/
noncomputable def betaZero : ℝ := Real.pi / 2 + phiZero

/-- Definitional unfolding of `betaZero`. -/
theorem betaZero_def : betaZero = Real.pi / 2 + phiZero := rfl

/-- Regular-edge spindle integral `J_0 = 11 / 12 - \pi \sqrt{3} / 6`. -/
noncomputable def JZero : ℝ := 11 / 12 - Real.pi * Real.sqrt 3 / 6

/-- Definitional unfolding of `JZero`. -/
theorem JZero_def : JZero = 11 / 12 - Real.pi * Real.sqrt 3 / 6 := rfl

/-- Regular-edge spindle sensitivity `j_0 = \pi / (12 \sqrt{3}) - 1 / 8`. -/
noncomputable def jZero : ℝ := Real.pi / (12 * Real.sqrt 3) - 1 / 8

/-- Definitional unfolding of `jZero`. -/
theorem jZero_def : jZero = Real.pi / (12 * Real.sqrt 3) - 1 / 8 := rfl

/-- Regular flank volume constant `E_0 = J_0 (b_0 \phi_0 - k_0)`. -/
noncomputable def EZero : ℝ := JZero * (bZero * phiZero - kZero)

/-- Definitional unfolding of `EZero`. -/
theorem EZero_def : EZero = JZero * (bZero * phiZero - kZero) := rfl

/-- Near-Jung geometric volume lower-bound function `B(D)` in `\eqref{eq:B}`. -/
noncomputable def nearJungBound (D : ℝ) : ℝ :=
  Real.sqrt ((1 - D) * (2 + D)) / 12
    + 4 * IStar * ((1 - D / 6) * Real.sqrt (1 - D / 6))
    + 3 * betaZero * JZero + 12 * EZero
    - (betaZero * jZero / 2 + 69 / 100000) * D - (81 / 1000) * D ^ 2

/-- Definitional unfolding of `nearJungBound`. -/
theorem nearJungBound_def (D : ℝ) :
    nearJungBound D =
      Real.sqrt ((1 - D) * (2 + D)) / 12
        + 4 * IStar * ((1 - D / 6) * Real.sqrt (1 - D / 6))
        + 3 * betaZero * JZero + 12 * EZero
        - (betaZero * jZero / 2 + 69 / 100000) * D - (81 / 1000) * D ^ 2 := rfl

private lemma rpow_three_div_two_eq_mul_sqrt (x : ℝ) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.rpow_def_of_neg hx, Real.sqrt_eq_zero_of_nonpos hx.le, mul_zero]
    have hcos : Real.cos (3 / 2 * Real.pi) = 0 := by
      have : (3 / 2 : ℝ) * Real.pi = Real.pi + Real.pi / 2 := by ring
      rw [this, Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
    rw [hcos, mul_zero]
  · simp
  · have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma sqrt_cube_eq_mul_sqrt (x : ℝ) :
    Real.sqrt (x ^ 3) = x * Real.sqrt x := by
  rcases le_total x 0 with hx | hx
  · have hx3 : x ^ 3 ≤ 0 := by
      have hsq : 0 ≤ x ^ 2 := sq_nonneg x
      have hcube : x ^ 3 = x ^ 2 * x := by ring
      rw [hcube]
      exact mul_nonpos_of_nonneg_of_nonpos hsq hx
    rw [Real.sqrt_eq_zero_of_nonpos hx, Real.sqrt_eq_zero_of_nonpos hx3, mul_zero]
  · have hsq : x ^ 3 = x ^ 2 * x := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx]

/-- Equivalence of `nearJungBound` with the `(1 - D / 6) ^ (3 / 2 : ℝ)` formulation. -/
theorem nearJungBound_eq_rpow (D : ℝ) :
    nearJungBound D =
      Real.sqrt ((1 - D) * (2 + D)) / 12 + 4 * IStar * (1 - D / 6) ^ (3 / 2 : ℝ) +
        3 * betaZero * JZero + 12 * EZero - (betaZero * jZero / 2 + 69 / 100000) * D -
        (81 / 1000) * D ^ 2 := by
  rw [nearJungBound_def, rpow_three_div_two_eq_mul_sqrt]

/-- Equivalence of `nearJungBound` with the `Real.sqrt ((1 - D / 6) ^ 3)` formulation. -/
theorem nearJungBound_eq_sqrt_cube (D : ℝ) :
    nearJungBound D =
      Real.sqrt ((1 - D) * (2 + D)) / 12 + 4 * IStar * Real.sqrt ((1 - D / 6) ^ 3) +
        3 * betaZero * JZero + 12 * EZero - (betaZero * jZero / 2 + 69 / 100000) * D -
        (81 / 1000) * D ^ 2 := by
  rw [nearJungBound_def, sqrt_cube_eq_mul_sqrt]

/-- Small/intermediate circumradius cutoff `R_1 = 151 / 250`. -/
noncomputable def ROne : ℝ := 151 / 250

/-- Definitional unfolding of `ROne`. -/
theorem ROne_def : ROne = 151 / 250 := rfl

/-- Intermediate/near-Jung circumradius cutoff `R_0 = 152597 / 250000`. -/
noncomputable def RZero : ℝ := 152597 / 250000

/-- Definitional unfolding of `RZero`. -/
theorem RZero_def : RZero = 152597 / 250000 := rfl

/-- Radial flux parameter `m_1 = 1 - R_1^2` for the small-circumradius regime. -/
noncomputable def mOne : ℝ := 1 - ROne ^ 2

/-- Definitional unfolding of `mOne`. -/
theorem mOne_def : mOne = 1 - ROne ^ 2 := rfl

/-- Tangent-majorant expansion point `s_1 = 231 / 500` for the small-circumradius regime. -/
noncomputable def sOne : ℝ := 231 / 500

/-- Definitional unfolding of `sOne`. -/
theorem sOne_def : sOne = 231 / 500 := rfl

/-- Profile-cutoff offset `c = 571 / 5000` for the intermediate-circumradius regime. -/
noncomputable def cMid : ℝ := 571 / 5000

/-- Definitional unfolding of `cMid`. -/
theorem cMid_def : cMid = 571 / 5000 := rfl

/-- Sharp edge-deficit upper bound `D_0 = 303311182 / 7660844409` at `R = R_0`. -/
noncomputable def DZero : ℝ := 303311182 / 7660844409

/-- Definitional unfolding of `DZero`. -/
theorem DZero_def : DZero = 303311182 / 7660844409 := rfl

/-- Exact rational baseline-plus-antipodal coefficient `C(R_0)` in `\eqref{eq:Cendpoint}`. -/
noncomputable def cRZeroRat : ℝ :=
  41151754881289593456446793959 / 313967429174950384053750000000

/-- Definitional unfolding of `cRZeroRat`. -/
theorem cRZeroRat_def :
    cRZeroRat =
      41151754881289593456446793959 / 313967429174950384053750000000 := rfl

/-- Exact rational lower bound for the positive contact-cap integral `P_+(R_0)`. -/
noncomputable def pPlusRZeroRat : ℝ :=
  403060471590314053884071 / 410156250000000000000000000

/-- Definitional unfolding of `pPlusRZeroRat`. -/
theorem pPlusRZeroRat_def :
    pPlusRZeroRat =
      403060471590314053884071 / 410156250000000000000000000 := rfl

/-! ### Elementary Transcendental Bounds (`lem:constants`) -/

/-- Lower rational bound `103993 / 33102 < \pi`. -/
theorem pi_gt_piMinus : (103993 / 33102 : ℝ) < Real.pi :=
  lt_trans (by norm_num) Real.pi_gt_d20

/-- Named constant form `piMinus < Real.pi`. -/
theorem piMinus_lt_pi : piMinus < Real.pi := by
  rw [piMinus_def]
  exact pi_gt_piMinus

/-- Upper rational bound `\pi < 104348 / 33215`. -/
theorem pi_lt_piPlus : Real.pi < (104348 / 33215 : ℝ) :=
  lt_trans Real.pi_lt_d20 (by norm_num)

/-- Named constant form `Real.pi < piPlus`. -/
theorem lt_piPlus : Real.pi < piPlus := by
  rw [piPlus_def]
  exact pi_lt_piPlus

/-- Lower rational bound `1732050807 / 10 ^ 9 < \sqrt{3}`. -/
theorem sqrt_three_gt : (1732050807 / 10 ^ 9 : ℝ) < Real.sqrt 3 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Upper rational bound `\sqrt{3} < 1732050808 / 10 ^ 9`. -/
theorem sqrt_three_lt : Real.sqrt 3 < (1732050808 / 10 ^ 9 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Upper rational bound `\sqrt{2 / 3} < 816496581 / 10 ^ 9`. -/
theorem sqrt_two_thirds_lt : Real.sqrt (2 / 3) < (816496581 / 10 ^ 9 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma nonneg_on_Ici_of_hasDerivAt {f f' : ℝ → ℝ}
    (h0 : f 0 = 0) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf t).hasDerivWithinAt)
      (fun t ht ↦ hf' t (interior_subset ht))
  simpa [h0] using hmono (Set.mem_Ici.mpr le_rfl) hx hx

private lemma cos_le_deg4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hdiff := nonneg_on_Ici_of_hasDerivAt
    (f := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6)) (by norm_num)
    (fun t ↦ (((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).fun_add
      ((hasDerivAt_pow 4 t).div_const 24)).fun_sub (Real.hasDerivAt_cos t)).congr_deriv
      (by ring))
    (fun t ht ↦ sub_nonneg.mpr (Real.sin_ge_sub_cube ht)) hx
  linarith

private lemma sin_le_deg5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hdiff := nonneg_on_Ici_of_hasDerivAt
    (f := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (by norm_num)
    (fun t ↦ (((((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
      ((hasDerivAt_pow 5 t).div_const 120)).fun_sub (Real.hasDerivAt_sin t)).congr_deriv
      (by ring)))
    (fun t ht ↦ sub_nonneg.mpr (cos_le_deg4 ht)) hx
  linarith

private lemma cos_ge_deg6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hdiff := nonneg_on_Ici_of_hasDerivAt
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) (by norm_num)
    (fun t ↦ ((Real.hasDerivAt_cos t).fun_sub
      (((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).fun_add
        ((hasDerivAt_pow 4 t).div_const 24)).fun_sub
        ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (sin_le_deg5 ht)) hx
  linarith

private lemma sin_ge_deg7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have hdiff := nonneg_on_Ici_of_hasDerivAt
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (by norm_num)
    (fun t ↦ ((Real.hasDerivAt_sin t).fun_sub
      ((((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
        ((hasDerivAt_pow 5 t).div_const 120)).fun_sub
        ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (cos_ge_deg6 ht)) hx
  linarith

private lemma cos_le_deg8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have hdiff := nonneg_on_Ici_of_hasDerivAt
    (f := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (by norm_num)
    (fun t ↦ (((((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).fun_add
      ((hasDerivAt_pow 4 t).div_const 24)).fun_sub
      ((hasDerivAt_pow 6 t).div_const 720)).fun_add
      ((hasDerivAt_pow 8 t).div_const 40320)).fun_sub (Real.hasDerivAt_cos t)).congr_deriv
      (by ring))
    (fun t ht ↦ sub_nonneg.mpr (sin_ge_deg7 ht)) hx
  linarith

private lemma sin_le_deg9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have hdiff := nonneg_on_Ici_of_hasDerivAt
    (f := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (f' := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (by norm_num)
    (fun t ↦ ((((((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
      ((hasDerivAt_pow 5 t).div_const 120)).fun_sub
      ((hasDerivAt_pow 7 t).div_const 5040)).fun_add
      ((hasDerivAt_pow 9 t).div_const 362880)).fun_sub (Real.hasDerivAt_sin t)).congr_deriv
      (by ring))
    (fun t ht ↦ sub_nonneg.mpr (cos_le_deg8 ht)) hx
  linarith

/-- Lower rational bound `339836909 / 10 ^ 9 < \arcsin(1 / 3)`. -/
theorem arcsin_one_third_gt : (339836909 / 10 ^ 9 : ℝ) < Real.arcsin (1 / 3) := by
  have hpi := Real.pi_gt_three
  rw [Real.lt_arcsin_iff_sin_lt ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩]
  have hsin : Real.sin (339836909 / 10 ^ 9) ≤
      (339836909 / 10 ^ 9 : ℝ) - (339836909 / 10 ^ 9 : ℝ) ^ 3 / 6 +
        (339836909 / 10 ^ 9 : ℝ) ^ 5 / 120 - (339836909 / 10 ^ 9 : ℝ) ^ 7 / 5040 +
        (339836909 / 10 ^ 9 : ℝ) ^ 9 / 362880 := sin_le_deg9 (by norm_num)
  linarith [show (339836909 / 10 ^ 9 : ℝ) - (339836909 / 10 ^ 9 : ℝ) ^ 3 / 6 +
    (339836909 / 10 ^ 9 : ℝ) ^ 5 / 120 - (339836909 / 10 ^ 9 : ℝ) ^ 7 / 5040 +
    (339836909 / 10 ^ 9 : ℝ) ^ 9 / 362880 < 1 / 3 by norm_num]

/-- Upper rational bound `\arcsin(1 / 3) < 339836910 / 10 ^ 9`. -/
theorem arcsin_one_third_lt : Real.arcsin (1 / 3) < (339836910 / 10 ^ 9 : ℝ) := by
  have hpi := Real.pi_gt_three
  rw [Real.arcsin_lt_iff_lt_sin ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩]
  have hsin : (339836910 / 10 ^ 9 : ℝ) - (339836910 / 10 ^ 9 : ℝ) ^ 3 / 6 +
      (339836910 / 10 ^ 9 : ℝ) ^ 5 / 120 - (339836910 / 10 ^ 9 : ℝ) ^ 7 / 5040 ≤
      Real.sin (339836910 / 10 ^ 9) := sin_ge_deg7 (by norm_num)
  linarith [show (1 / 3 : ℝ) < (339836910 / 10 ^ 9 : ℝ) -
    (339836910 / 10 ^ 9 : ℝ) ^ 3 / 6 + (339836910 / 10 ^ 9 : ℝ) ^ 5 / 120 -
    (339836910 / 10 ^ 9 : ℝ) ^ 7 / 5040 by norm_num]

/-! ### Bounds on Geometric Constants and Monotonicity of `nearJungBound` -/

private lemma JZero_gt_rat_expr :
    11 / 12 - piPlus * (1732050808 / 10 ^ 9 : ℝ) / 6 < JZero := by
  rw [JZero_def, piPlus_def]
  have hmul : Real.pi * Real.sqrt 3 < (104348 / 33215 : ℝ) * (1732050808 / 10 ^ 9) :=
    mul_lt_mul' pi_lt_piPlus.le sqrt_three_lt (by positivity) (by positivity)
  linarith

/-- Lower rational bound `97 / 10000 < J_0`. -/
theorem JZero_gt : (97 / 10000 : ℝ) < JZero := by
  have h := JZero_gt_rat_expr
  rw [piPlus_def] at h
  linarith [show (97 / 10000 : ℝ) <
    11 / 12 - (104348 / 33215 : ℝ) * (1732050808 / 10 ^ 9) / 6 by norm_num]

/-- Upper rational bound `J_0 < 98 / 10000`. -/
theorem JZero_lt : JZero < (98 / 10000 : ℝ) := by
  rw [JZero_def]
  have hmul : (103993 / 33102 : ℝ) * (1732050807 / 10 ^ 9) < Real.pi * Real.sqrt 3 :=
    mul_lt_mul' pi_gt_piMinus.le sqrt_three_gt (by positivity) (by positivity)
  linarith [show 11 / 12 - (103993 / 33102 : ℝ) * (1732050807 / 10 ^ 9) / 6 <
    (98 / 10000 : ℝ) by norm_num]

private lemma jZero_lt_rat_expr :
    jZero < piPlus / (12 * (1732050807 / 10 ^ 9 : ℝ)) - 1 / 8 := by
  rw [jZero_def, piPlus_def]
  have hden : (12 * (1732050807 / 10 ^ 9 : ℝ)) < 12 * Real.sqrt 3 := by
    nlinarith [sqrt_three_gt]
  have hdiv : Real.pi / (12 * Real.sqrt 3) <
      (104348 / 33215 : ℝ) / (12 * (1732050807 / 10 ^ 9)) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) hden |>.trans'
      (div_lt_div_of_pos_right pi_lt_piPlus (by positivity))
  linarith

/-- Upper rational bound `j_0 < 262 / 10000`. -/
theorem jZero_lt : jZero < (262 / 10000 : ℝ) := by
  have h := jZero_lt_rat_expr
  rw [piPlus_def] at h
  linarith [show (104348 / 33215 : ℝ) / (12 * (1732050807 / 10 ^ 9)) - 1 / 8 <
    (262 / 10000 : ℝ) by norm_num]

/-- Positivity `0 < j_0` of the spindle sensitivity constant. -/
theorem jZero_pos : 0 < jZero := by
  rw [jZero_def]
  have hden : 12 * Real.sqrt 3 < 12 * (1732050808 / 10 ^ 9 : ℝ) := by
    nlinarith [sqrt_three_lt]
  have hdiv : (103993 / 33102 : ℝ) / (12 * (1732050808 / 10 ^ 9)) <
      Real.pi / (12 * Real.sqrt 3) := by
    calc (103993 / 33102 : ℝ) / (12 * (1732050808 / 10 ^ 9))
        < Real.pi / (12 * (1732050808 / 10 ^ 9)) :=
          div_lt_div_of_pos_right pi_gt_piMinus (by positivity)
      _ < Real.pi / (12 * Real.sqrt 3) :=
          div_lt_div_of_pos_left Real.pi_pos (by positivity) hden
  linarith [show (1 / 8 : ℝ) <
    (103993 / 33102 : ℝ) / (12 * (1732050808 / 10 ^ 9)) by norm_num]

/-- Strict inequality `\pi / 2 < \beta_0`. -/
theorem betaZero_gt_pi_div_two : Real.pi / 2 < betaZero := by
  rw [betaZero_def, phiZero_def]
  linarith [arcsin_one_third_gt]

/-- Factorization `b_0 \phi_0 - k_0 = \sqrt{3} (\phi_0 / 2 - 1 / 6)`. -/
theorem bZero_mul_phiZero_sub_kZero :
    bZero * phiZero - kZero = Real.sqrt 3 * (phiZero / 2 - 1 / 6) := by
  rw [bZero_def, kZero_def]
  ring

/-- Positivity `0 < b_0 \phi_0 - k_0` of the regular flank factor. -/
theorem bZero_phiZero_sub_kZero_pos : 0 < bZero * phiZero - kZero := by
  rw [bZero_mul_phiZero_sub_kZero, phiZero_def]
  have hsqrt : 0 < Real.sqrt 3 := by positivity
  have hphi : 0 < Real.arcsin (1 / 3) / 2 - 1 / 6 := by
    linarith [arcsin_one_third_gt]
  exact mul_pos hsqrt hphi

/-- Monotonicity: `nearJungBound` is antitone on `[0, 6 / 100]`. -/
theorem nearJungBound_antitoneOn : AntitoneOn nearJungBound (Set.Icc 0 (6 / 100)) := by
  have hcont : Continuous nearJungBound := by
    have hfun : nearJungBound = fun D : ℝ ↦
        Real.sqrt ((1 - D) * (2 + D)) / 12
          + 4 * IStar * ((1 - D / 6) * Real.sqrt (1 - D / 6))
          + 3 * betaZero * JZero + 12 * EZero
          - (betaZero * jZero / 2 + 69 / 100000) * D - (81 / 1000) * D ^ 2 :=
      funext nearJungBound_def
    rw [hfun]
    fun_prop
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (6 / 100),
      HasDerivAt nearJungBound
        ((-1 - 2 * x) / (2 * Real.sqrt ((1 - x) * (2 + x))) / 12 +
          4 * IStar * ((-1 / 6) * Real.sqrt (1 - x / 6) +
            (1 - x / 6) * (1 / (2 * Real.sqrt (1 - x / 6)) * (-1 / 6))) +
          (-(betaZero * jZero / 2 + 69 / 100000) - (81 / 1000) * (2 * x))) x := by
    intro x hx
    have h1 : (1 - x) * (2 + x) ≠ 0 := by nlinarith [hx.1, hx.2]
    have h2 : 1 - x / 6 ≠ 0 := by linarith [hx.1, hx.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * (2 + t)) (-1 - 2 * x) x :=
      (((hasDerivAt_id' x).const_sub 1).fun_mul ((hasDerivAt_id' x).const_add 2)).congr_deriv
        (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - t / 6) (-1 / 6) x :=
      (((hasDerivAt_id' x).div_const 6).const_sub 1).congr_deriv (by ring)
    have hds1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((1 - t) * (2 + t)) / 12)
        ((-1 - 2 * x) / (2 * Real.sqrt ((1 - x) * (2 + x))) / 12) x :=
      ((Real.hasDerivAt_sqrt h1).comp x hd1).div_const 12 |>.congr_deriv (by
        rw [div_mul_eq_mul_div, one_mul])
    have hds2 : HasDerivAt
        (fun t : ℝ ↦ 4 * IStar * ((1 - t / 6) * Real.sqrt (1 - t / 6)))
        (4 * IStar * ((-1 / 6) * Real.sqrt (1 - x / 6) +
          (1 - x / 6) * (1 / (2 * Real.sqrt (1 - x / 6)) * (-1 / 6)))) x :=
      (hd2.fun_mul ((Real.hasDerivAt_sqrt h2).comp x hd2)).const_mul (4 * IStar)
    have hd34 : HasDerivAt
        (fun t : ℝ ↦ 3 * betaZero * JZero + 12 * EZero -
          (betaZero * jZero / 2 + 69 / 100000) * t - (81 / 1000) * t ^ 2)
        (-(betaZero * jZero / 2 + 69 / 100000) - (81 / 1000) * (2 * x)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (betaZero * jZero / 2 + 69 / 100000) * t)
          (betaZero * jZero / 2 + 69 / 100000) x := by
        simpa using (hasDerivAt_id' x).const_mul (betaZero * jZero / 2 + 69 / 100000)
      have hquad : HasDerivAt (fun t : ℝ ↦ (81 / 1000) * t ^ 2)
          ((81 / 1000) * (2 * x)) x :=
        ((hasDerivAt_pow 2 x).const_mul (81 / 1000)).congr_deriv (by ring)
      simpa using ((hasDerivAt_const x (3 * betaZero * JZero + 12 * EZero)).fun_sub hlin).fun_sub
        hquad
    exact ((hds1.fun_add hds2).fun_add hd34).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by rw [nearJungBound_def]; ring)
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (6 / 100)) hcont.continuousOn ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x hx).deriv]
    have ht1 : (-1 - 2 * x) / (2 * Real.sqrt ((1 - x) * (2 + x))) / 12 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) (by positivity)
    have h2_nonneg : 0 ≤ 1 - x / 6 := by linarith [hx.2]
    have hI_nonneg : 0 ≤ 4 * IStar := by rw [IStar_def]; norm_num
    have ht2 : 4 * IStar * ((-1 / 6) * Real.sqrt (1 - x / 6) +
        (1 - x / 6) * (1 / (2 * Real.sqrt (1 - x / 6)) * (-1 / 6))) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hI_nonneg
      have ha : (-1 / 6) * Real.sqrt (1 - x / 6) ≤ 0 := by
        nlinarith [Real.sqrt_nonneg (1 - x / 6)]
      have hb : (1 - x / 6) * (1 / (2 * Real.sqrt (1 - x / 6)) * (-1 / 6)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h2_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num))
      linarith
    have hbeta_pos : 0 < betaZero := lt_trans Real.pi_div_two_pos betaZero_gt_pi_div_two
    have hj_pos : 0 < jZero := jZero_pos
    have hrest : -(betaZero * jZero / 2 + 69 / 100000) - (81 / 1000) * (2 * x) ≤ 0 := by
      have hprod : 0 < betaZero * jZero := mul_pos hbeta_pos hj_pos
      linarith [hx.1]
    linarith

/-! ### Regime Parameters and Endpoint Inequalities -/

/-- Endpoint deficit bound `D_0 < 6 / 100`. -/
theorem DZero_lt : DZero < (6 / 100 : ℝ) := by
  rw [DZero_def]
  norm_num

/-- Positivity `0 < D_0` of the endpoint deficit bound. -/
theorem DZero_pos : 0 < DZero := by
  rw [DZero_def]
  norm_num

/-- Sharp deficit formula evaluated at `R_0`: `16 d / (1 - 8 d) = D_0` for `d = 3 / 8 - R_0^2`. -/
theorem sharpDeficit_at_RZero :
    16 * (3 / 8 - RZero ^ 2) / (1 - 8 * (3 / 8 - RZero ^ 2)) = DZero := by
  rw [RZero_def, DZero_def]
  norm_num

private lemma sqrt_one_sub_DZero_mul_two_add_DZero_gt :
    (1399585669 / 10 ^ 9 : ℝ) < Real.sqrt ((1 - DZero) * (2 + DZero)) := by
  apply Real.lt_sqrt_of_sq_lt
  rw [DZero_def]
  norm_num

private lemma one_sub_DZero_div_six_mul_sqrt_gt :
    (990118247 / 10 ^ 9 : ℝ) < (1 - DZero / 6) * Real.sqrt (1 - DZero / 6) := by
  rw [← sqrt_cube_eq_mul_sqrt]
  apply Real.lt_sqrt_of_sq_lt
  rw [DZero_def]
  norm_num

/-- Near-Jung endpoint bound `0.412753180790651 < nearJungBound D_0`. -/
theorem nearJungBound_DZero_gt :
    (412753180790651 / 10 ^ 15 : ℝ) < nearJungBound DZero := by
  have hsqrt1 := sqrt_one_sub_DZero_mul_two_add_DZero_gt
  have hsqrt2 := one_sub_DZero_div_six_mul_sqrt_gt
  have hJ : 11 / 12 - piPlus * (1732050808 / 10 ^ 9 : ℝ) / 6 < JZero := JZero_gt_rat_expr
  have hJ_pos : 0 < 11 / 12 - piPlus * (1732050808 / 10 ^ 9 : ℝ) / 6 := by
    rw [piPlus_def]; norm_num
  have hbeta_lo : piMinus / 2 + 339836909 / 10 ^ 9 < betaZero := by
    rw [betaZero_def, phiZero_def, piMinus_def]
    linarith [pi_gt_piMinus, arcsin_one_third_gt]
  have hbeta_lo_pos : 0 < piMinus / 2 + (339836909 / 10 ^ 9 : ℝ) := by
    rw [piMinus_def]; norm_num
  have hbeta_hi : betaZero < piPlus / 2 + 339836910 / 10 ^ 9 := by
    rw [betaZero_def, phiZero_def, piPlus_def]
    linarith [pi_lt_piPlus, arcsin_one_third_lt]
  have hj_hi : jZero < piPlus / (12 * (1732050807 / 10 ^ 9 : ℝ)) - 1 / 8 := jZero_lt_rat_expr
  have hbetaJ_lo : (piMinus / 2 + 339836909 / 10 ^ 9) *
      (11 / 12 - piPlus * (1732050808 / 10 ^ 9) / 6) < betaZero * JZero :=
    mul_lt_mul' hbeta_lo.le hJ hJ_pos.le (lt_trans Real.pi_div_two_pos betaZero_gt_pi_div_two)
  have hphi_sub_lo : (339836909 / 10 ^ 9 : ℝ) / 2 - 1 / 6 < phiZero / 2 - 1 / 6 := by
    rw [phiZero_def]; linarith [arcsin_one_third_gt]
  have hphi_sub_pos : 0 < (339836909 / 10 ^ 9 : ℝ) / 2 - 1 / 6 := by norm_num
  have hflank_lo : (1732050807 / 10 ^ 9 : ℝ) * ((339836909 / 10 ^ 9 : ℝ) / 2 - 1 / 6) <
      bZero * phiZero - kZero := by
    rw [bZero_mul_phiZero_sub_kZero]
    exact mul_lt_mul' sqrt_three_gt.le hphi_sub_lo hphi_sub_pos.le (by positivity)
  have hflank_pos : 0 < (1732050807 / 10 ^ 9 : ℝ) * ((339836909 / 10 ^ 9 : ℝ) / 2 - 1 / 6) := by
    norm_num
  have hE_lo : (11 / 12 - piPlus * (1732050808 / 10 ^ 9) / 6) *
      ((1732050807 / 10 ^ 9 : ℝ) * ((339836909 / 10 ^ 9 : ℝ) / 2 - 1 / 6)) < EZero := by
    rw [EZero_def]
    exact mul_lt_mul' hJ.le hflank_lo hflank_pos.le (lt_trans (by norm_num) JZero_gt)
  have hbetaj_hi : betaZero * jZero <
      (piPlus / 2 + 339836910 / 10 ^ 9) *
        (piPlus / (12 * (1732050807 / 10 ^ 9)) - 1 / 8) :=
    mul_lt_mul' hbeta_hi.le hj_hi jZero_pos.le (by rw [piPlus_def]; norm_num)
  rw [nearJungBound_def]
  have hD_pos : 0 < DZero := DZero_pos
  have hlin_hi : (betaZero * jZero / 2 + 69 / 100000) * DZero <
      ((piPlus / 2 + 339836910 / 10 ^ 9) *
        (piPlus / (12 * (1732050807 / 10 ^ 9)) - 1 / 8) / 2 + 69 / 100000) * DZero :=
    mul_lt_mul_of_pos_right (by linarith) hD_pos
  have hI_pos : (0 : ℝ) < IStar := by rw [IStar_def]; norm_num
  have hcomb :
      (1399585669 / 10 ^ 9 : ℝ) / 12
        + 4 * IStar * (990118247 / 10 ^ 9)
        + 3 * ((piMinus / 2 + 339836909 / 10 ^ 9) *
            (11 / 12 - piPlus * (1732050808 / 10 ^ 9) / 6))
        + 12 * ((11 / 12 - piPlus * (1732050808 / 10 ^ 9) / 6) *
            ((1732050807 / 10 ^ 9) * ((339836909 / 10 ^ 9) / 2 - 1 / 6)))
        - ((piPlus / 2 + 339836910 / 10 ^ 9) *
            (piPlus / (12 * (1732050807 / 10 ^ 9)) - 1 / 8) / 2 + 69 / 100000) * DZero
        - (81 / 1000) * DZero ^ 2 <
      Real.sqrt ((1 - DZero) * (2 + DZero)) / 12
        + 4 * IStar * ((1 - DZero / 6) * Real.sqrt (1 - DZero / 6))
        + 3 * betaZero * JZero + 12 * EZero
        - (betaZero * jZero / 2 + 69 / 100000) * DZero - (81 / 1000) * DZero ^ 2 := by
    nlinarith
  refine lt_trans ?_ hcomb
  rw [IStar_def, piMinus_def, piPlus_def, DZero_def]
  norm_num

/-- Target lower bound `1651 / 4000 < nearJungBound D_0`. -/
theorem nearJungBound_DZero_gt_target : (1651 / 4000 : ℝ) < nearJungBound DZero :=
  lt_trans (by norm_num) nearJungBound_DZero_gt

/-- Exact rational simplification of the small-radius tangent-majorant bound. -/
theorem smallRadius_tangent_exact :
    (2 / 3 - 4 * (4 * sOne ^ 5 / (3 * (sOne ^ 2 + mOne) ^ 2))) /
        (3 * (2 * (sOne ^ 2 + 3 * mOne) / (3 * (sOne ^ 2 + mOne) ^ 2)) - 2) =
      14514568959 / 110387193625 := by
  rw [sOne_def, mOne_def, ROne_def]
  norm_num

/-- Small-radius lower bound `0.4130810985 < (14514568959 / 110387193625) * \pi`. -/
theorem smallRadiusBound_gt :
    (4130810985 / 10 ^ 10 : ℝ) < 14514568959 / 110387193625 * Real.pi := by
  nlinarith [pi_gt_piMinus]

/-- Target lower bound `1651 / 4000 < (14514568959 / 110387193625) * \pi`. -/
theorem smallRadiusBound_gt_target :
    (1651 / 4000 : ℝ) < 14514568959 / 110387193625 * Real.pi :=
  lt_trans (by norm_num) smallRadiusBound_gt

/-- Lower bound `1 / 2 ≤ R_1` on the small-radius cutoff. -/
theorem half_le_ROne : (1 / 2 : ℝ) ≤ ROne := by
  rw [ROne_def]
  norm_num

/-- Ordering `R_1 < R_0` between the circumradius regime cutoffs. -/
theorem ROne_lt_RZero : ROne < RZero := by
  rw [ROne_def, RZero_def]
  norm_num

/-- Near-Jung validity threshold `0.609 ≤ R_0` for `thm:geometric`. -/
theorem sixZeroNine_le_RZero : (609 / 1000 : ℝ) ≤ RZero := by
  rw [RZero_def]
  norm_num

/-- Jung upper bound `R_0 < \sqrt{3 / 8}`. -/
theorem RZero_lt_sqrt_three_eighths : RZero < Real.sqrt (3 / 8) := by
  rw [RZero_def]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Positive contact-cap endpoint bound `0.0009826998164 < P_+(R_0)`
(`\eqref{eq:Pplus-endpoint}`). -/
theorem pPlusRZeroRat_gt : (9826998164 / 10 ^ 13 : ℝ) < pPlusRZeroRat := by
  rw [pPlusRZeroRat_def]
  norm_num

/-- Intermediate-radius endpoint lower bound `0.4127516885 < \pi_- C(R_0) + P_+(R_0)`. -/
theorem intermediateRadiusBound_gt :
    (4127516885 / 10 ^ 10 : ℝ) < piMinus * cRZeroRat + pPlusRZeroRat := by
  rw [piMinus_def, cRZeroRat_def, pPlusRZeroRat_def]
  norm_num

/-- Target lower bound `1651 / 4000 < \pi_- C(R_0) + P_+(R_0)`. -/
theorem intermediateRadiusBound_gt_target :
    (1651 / 4000 : ℝ) < piMinus * cRZeroRat + pPlusRZeroRat :=
  lt_trans (by norm_num) intermediateRadiusBound_gt

end Papers.arxiv_2610_13964
