module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter T. J. Bradshaw, Marcus Gouveia, Jonte
   R. Hance, "How to unitarily map between any two pure states with a single closed-form
   exponential", arXiv:2604.16285 (v1), https://arxiv.org/abs/2604.16285. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16285.Defs
public import Papers.arxiv_2604_16285.ExponentialFormula
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Sign

import Papers.arxiv_2604_16285.Annihilating
import Papers.arxiv_2604_16285.Generators
import Papers.arxiv_2604_16285.SpectralProjectors
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Pure-State Mapping via Singly-Generated Unitary Exponentials

Formalizes the pure-state mapping results of Section 5 of Bradshaw, Gouveia, and Hance
(`arXiv:2604.16285v1`, `main.tex`, lines 189–227,
equations (22)–(24) and (26)–(29)) on an arbitrary complex inner product space without
`[CompleteSpace H]`, including full branch/sign analysis and counterexamples (`Notes 4` and `5`).

## Main results

- Case i (`H(a, b) ≠ 0`): `caseOne_exp_apply_left`, `caseOne_principalAngle`,
  `caseOne_exp_apply_eq_of_cot_of_sin_pos`, `caseOne_exp_apply_eq_of_cot_of_sin_neg`,
  `caseOne_principalAngle_spec`, `caseOne_principalAngle_add_pi_spec`, `caseOne_cot_eq_iff`,
  `caseOne_eq_23_branch_counterexample`.
- Case ii (`H(a, b) = 0, t(a; b) ≠ 0`): `caseTwo_exp_apply_left`,
  `caseTwo_exp_apply_proportional`, `caseTwo_principalAngle`, `caseTwo_exp_apply_eq_sqrt_iff`,
  `caseTwo_exp_apply_eq_of_tan_of_same_sign`, `caseTwo_exp_apply_eq_of_tan_of_opp_sign`,
  `caseTwo_exp_apply_eq_of_metricG_eq_zero`, `caseTwo_exp_apply_principalAngle`,
  `caseTwo_tan_branch_counterexample`.
-/

public section

namespace Papers.arxiv_2604_16285

open InnerProductSpace
open scoped ComplexConjugate

section SharedHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma smul_eq_smul_iff_of_ne_zero {b : H} (hb : b ≠ 0) (z₁ z₂ : ℂ) :
    z₁ • b = z₂ • b ↔ z₁ = z₂ :=
  ⟨fun h ↦ sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hb),
   fun h ↦ h ▸ rfl⟩

omit [InnerProductSpace ℂ H] in
private lemma sqrt_norm_sq_div (a b : H) : Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) = ‖a‖ / ‖b‖ := by
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg a), Real.sqrt_sq (norm_nonneg b)]

private lemma exp_neg_two_I_mul (θ : ℝ) :
    Complex.exp (-2 * Complex.I * (θ : ℂ)) =
      (Real.cos (2 * θ) : ℂ) - Complex.I * (Real.sin (2 * θ) : ℂ) := by
  rw [show -2 * Complex.I * (θ : ℂ) = ((-(2 * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp [sub_eq_add_neg, mul_comm]

end SharedHelpers

section CaseOneAction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Direct action of `t(a; b)` on `a`: `t(a; b) a = ‖a‖² • b - ⟪b, a⟫_ℂ • a`. -/
theorem unitaryGenerator_apply_left (a b : H) :
    unitaryGenerator a b a = ((‖a‖ ^ 2 : ℝ) : ℂ) • b - ⟪b, a⟫_ℂ • a := by
  simp

/-- Action of `t(a; b)²` on `a`: `t(a; b)² a = (-2iω ‖a‖²) • b - (H² - 2iω ⟪b, a⟫_ℂ) • a`. -/
theorem unitaryGenerator_sq_apply_left (a b : H) :
    unitaryGenerator a b (unitaryGenerator a b a) =
      (-2 * Complex.I * (symplecticForm a b : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ)) • b -
        ((bigInnerSq a b : ℂ) - 2 * Complex.I * (symplecticForm a b : ℂ) * ⟪b, a⟫_ℂ) • a := by
  have hq := quadFactorPoly_aeval_apply_mem_span (a := a) (b := b)
    (Submodule.subset_span (by simp : a ∈ ({a, b} : Set H)))
  rw [aeval_quadFactorPoly_apply] at hq
  calc
    unitaryGenerator a b (unitaryGenerator a b a)
        = (unitaryGenerator a b (unitaryGenerator a b a) +
            (2 * Complex.I * (symplecticForm a b : ℂ)) • unitaryGenerator a b a +
            (bigInnerSq a b : ℂ) • a) -
            (2 * Complex.I * (symplecticForm a b : ℂ)) • unitaryGenerator a b a -
            (bigInnerSq a b : ℂ) • a := by module
    _ = -((2 * Complex.I * (symplecticForm a b : ℂ)) • unitaryGenerator a b a) -
          (bigInnerSq a b : ℂ) • a := by rw [hq, zero_sub]
    _ = _ := by rw [unitaryGenerator_apply_left]; module

/-- Explicit action of `exp ((θ / G) • t(a; b))` on `a` for any `θ : ℝ` when `H(a, b) ≠ 0`. -/
theorem caseOne_exp_apply_left {a b : H} (hH : bigInner a b ≠ 0) (θ : ℝ) :
    NormedSpace.exp ((θ / bigMetric a b) • unitaryGenerator a b) a =
      Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) / (bigMetric a b : ℂ))) •
        ((((‖a‖ ^ 2 / bigMetric a b * Real.sin θ : ℝ) : ℂ) • b) +
          (((Real.cos θ - metricG a b / bigMetric a b * Real.sin θ : ℝ) : ℂ) • a)) := by
  have hGne : (bigMetric a b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (bigMetric_pos_of_bigInner_ne_zero hH).ne'
  let E : ℂ := Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
    (bigMetric a b : ℂ)))
  let c₁ : ℂ := E * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))
  let c₂ : ℂ := E * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))
  have hexp_sub : Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
      (bigMetric a b : ℂ)) - Complex.I * (θ : ℂ)) = c₁ := by
    rw [sub_eq_add_neg, Complex.exp_add,
      show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [E, c₁, sub_eq_add_neg, mul_comm]
  have hexp_add : Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
      (bigMetric a b : ℂ)) + Complex.I * (θ : ℂ)) = c₂ := by
    rw [Complex.exp_add, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.exp_mul_I]
    simp [E, c₂, mul_comm]
  have hact := congrArg (fun T : H →L[ℂ] H ↦ T a) (exp_smul_unitaryGenerator_eq_proj hH θ)
  rw [add_apply, add_apply, smul_apply, smul_apply, projZero_apply_left hH, zero_add,
    projOne_apply_left hH, projTwo_apply_left hH, hexp_sub, hexp_add] at hact
  have hcb : c₁ * ((2 * (bigMetric a b : ℂ))⁻¹ * (Complex.I * ((‖a‖ ^ 2 : ℝ) : ℂ))) +
      c₂ * ((2 * (bigMetric a b : ℂ))⁻¹ * (-Complex.I * ((‖a‖ ^ 2 : ℝ) : ℂ))) =
      E * ((‖a‖ ^ 2 / bigMetric a b * Real.sin θ : ℝ) : ℂ) := by
    dsimp [c₁, c₂]; rw [Complex.ofReal_mul, Complex.ofReal_div]; field_simp [hGne]
    linear_combination (-2 * E * (Real.sin θ : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ)) * Complex.I_sq
  have hca : c₁ * ((2 * (bigMetric a b : ℂ))⁻¹ * ((bigMetric a b : ℂ) -
        Complex.I * (metricG a b : ℂ))) +
      c₂ * ((2 * (bigMetric a b : ℂ))⁻¹ * ((bigMetric a b : ℂ) +
        Complex.I * (metricG a b : ℂ))) =
      E * ((Real.cos θ - metricG a b / bigMetric a b * Real.sin θ : ℝ) : ℂ) := by
    dsimp [c₁, c₂]; rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [hGne]
    linear_combination (2 * E * (metricG a b : ℂ) * (Real.sin θ : ℂ)) * Complex.I_sq
  have hsplit : NormedSpace.exp ((θ / bigMetric a b) • unitaryGenerator a b) a =
      (c₁ * ((2 * (bigMetric a b : ℂ))⁻¹ * (Complex.I * ((‖a‖ ^ 2 : ℝ) : ℂ))) +
        c₂ * ((2 * (bigMetric a b : ℂ))⁻¹ * (-Complex.I * ((‖a‖ ^ 2 : ℝ) : ℂ)))) • b +
      (c₁ * ((2 * (bigMetric a b : ℂ))⁻¹ * ((bigMetric a b : ℂ) - Complex.I * (metricG a b : ℂ))) +
        c₂ * ((2 * (bigMetric a b : ℂ))⁻¹ *
          ((bigMetric a b : ℂ) + Complex.I * (metricG a b : ℂ)))) • a := by
    rw [hact]; module
  rw [hsplit, hcb, hca, ← smul_smul, ← smul_smul, ← smul_add]

end CaseOneAction

section CaseOneStateMapping

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Principal angle `θ' = π / 2 - arctan (g / G) ∈ (0, π)` solving `cot θ' = g / G` in Case i. -/
noncomputable def caseOne_principalAngle (a b : H) : ℝ :=
  Real.pi / 2 - Real.arctan (metricG a b / bigMetric a b)

theorem caseOne_principalAngle_def (a b : H) :
    caseOne_principalAngle a b = Real.pi / 2 - Real.arctan (metricG a b / bigMetric a b) := by
  rw [caseOne_principalAngle]

/-- Identity `G(a, b)² + g(a, b)² = ‖a‖² ‖b‖²`. -/
theorem caseOne_sq_bigMetric_add_sq_metricG (a b : H) :
    bigMetric a b ^ 2 + metricG a b ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [bigMetric_sq, bigMetricSq_eq_norm_sq_sub_metricG_sq]; ring

private lemma caseOne_sin_sq_and_cos_sub_of_cot {a b : H} (hH : bigInner a b ≠ 0) {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hcot : Real.cot θ = metricG a b / bigMetric a b) :
    Real.sin θ ^ 2 = (bigMetric a b / (‖a‖ * ‖b‖)) ^ 2 ∧
      Real.cos θ - metricG a b / bigMetric a b * Real.sin θ = 0 := by
  have hGpos := bigMetric_pos_of_bigInner_ne_zero hH
  have hna0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr (bigInner_ne_zero_left_ne_zero hH)
  have hnb0 : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr (bigInner_ne_zero_right_ne_zero hH)
  have hcos : Real.cos θ = metricG a b / bigMetric a b * Real.sin θ := by
    rw [← hcot, Real.cot_eq_cos_div_sin, div_mul_cancel₀ _ hsin]
  have hpyth : Real.sin θ ^ 2 * (1 + (metricG a b / bigMetric a b) ^ 2) = 1 := by
    have h1 := Real.sin_sq_add_cos_sq θ; rw [hcos] at h1; linarith
  have hden : 1 + (metricG a b / bigMetric a b) ^ 2 = (‖a‖ * ‖b‖) ^ 2 / bigMetric a b ^ 2 := by
    have hGg := caseOne_sq_bigMetric_add_sq_metricG a b; field_simp [hGpos.ne']; linarith
  rw [hden] at hpyth
  refine ⟨?_, sub_eq_zero.mpr hcos⟩
  field_simp [hGpos.ne', hna0, hnb0] at hpyth ⊢; linarith

private lemma caseOne_exp_apply_of_sin_sign {a b : H} (hH : bigInner a b ≠ 0) {θ sgn : ℝ}
    (hsub : Real.cos θ - metricG a b / bigMetric a b * Real.sin θ = 0)
    (hsin : Real.sin θ = sgn * (bigMetric a b / (‖a‖ * ‖b‖))) :
    NormedSpace.exp ((θ / bigMetric a b) • unitaryGenerator a b) a =
      ((sgn * Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) •
        Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
          (bigMetric a b : ℂ))) • b := by
  have hGpos := bigMetric_pos_of_bigInner_ne_zero hH
  have hnb0 := (norm_pos_iff.mpr (bigInner_ne_zero_right_ne_zero hH)).ne'
  have hcoeff : ‖a‖ ^ 2 / bigMetric a b * Real.sin θ = sgn * Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) := by
    rw [hsin, sqrt_norm_sq_div a b]; field_simp [hGpos.ne', hnb0]
  rw [caseOne_exp_apply_left hH θ, hsub, hcoeff]
  simp only [Complex.ofReal_zero, zero_smul, add_zero, smul_smul, mul_comm]

/-- Case i state mapping (eq. (23)) on the positive-sine branch `0 < sin θ` of `cot θ = g / G`. -/
theorem caseOne_exp_apply_eq_of_cot_of_sin_pos {a b : H} (hH : bigInner a b ≠ 0) {θ : ℝ}
    (hsin : 0 < Real.sin θ) (hcot : Real.cot θ = metricG a b / bigMetric a b) :
    NormedSpace.exp ((θ / bigMetric a b) • unitaryGenerator a b) a =
      ((Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) •
        Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
          (bigMetric a b : ℂ))) • b := by
  obtain ⟨hsin2, hsub⟩ := caseOne_sin_sq_and_cos_sub_of_cot hH hsin.ne' hcot
  have hGpos := bigMetric_pos_of_bigInner_ne_zero hH
  have hsin_val : Real.sin θ = 1 * (bigMetric a b / (‖a‖ * ‖b‖)) := by
    rw [one_mul]; exact (sq_eq_sq₀ hsin.le (by positivity)).mp hsin2
  simpa only [one_mul] using caseOne_exp_apply_of_sin_sign hH hsub hsin_val

/-- Case i negative-sine branch (`Note 4`, eqs. (23)–(24)): when `sin θ < 0` and
`cot θ = g / G`, eq. (23) carries a minus sign `-√(‖a‖² / ‖b‖²)` and does not equal
`+√(‖a‖² / ‖b‖²)`. -/
theorem caseOne_exp_apply_eq_of_cot_of_sin_neg {a b : H} (hH : bigInner a b ≠ 0) {θ : ℝ}
    (hsin : Real.sin θ < 0) (hcot : Real.cot θ = metricG a b / bigMetric a b) :
    NormedSpace.exp ((θ / bigMetric a b) • unitaryGenerator a b) a =
        (-(Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) •
          Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
            (bigMetric a b : ℂ))) • b ∧
      NormedSpace.exp ((θ / bigMetric a b) • unitaryGenerator a b) a ≠
        ((Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) •
          Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
            (bigMetric a b : ℂ))) • b := by
  obtain ⟨hsin2, hsub⟩ := caseOne_sin_sq_and_cos_sub_of_cot hH hsin.ne hcot
  have hGpos := bigMetric_pos_of_bigInner_ne_zero hH
  have ha := bigInner_ne_zero_left_ne_zero hH
  have hb := bigInner_ne_zero_right_ne_zero hH
  have hsin_val : Real.sin θ = (-1) * (bigMetric a b / (‖a‖ * ‖b‖)) := by
    have hsq : (-Real.sin θ) ^ 2 = (bigMetric a b / (‖a‖ * ‖b‖)) ^ 2 := by rw [neg_sq]; exact hsin2
    linarith [(sq_eq_sq₀ (neg_pos.mpr hsin).le (by positivity)).mp hsq]
  have hlhs : NormedSpace.exp ((θ / bigMetric a b) • unitaryGenerator a b) a =
      (-(Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) •
        Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
          (bigMetric a b : ℂ))) • b := by
    have h1 := caseOne_exp_apply_of_sin_sign hH hsub hsin_val
    rwa [neg_one_mul, Complex.ofReal_neg] at h1
  refine ⟨hlhs, ?_⟩
  rw [hlhs, smul_smul, smul_smul]
  intro heq
  have hr : -(Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2)) = Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) := by
    have hc := mul_right_cancel₀ (Complex.exp_ne_zero _)
      ((smul_eq_smul_iff_of_ne_zero hb _ _).mp heq)
    rw [← Complex.ofReal_neg] at hc
    exact_mod_cast hc
  have hpos : 0 < Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) := by
    rw [sqrt_norm_sq_div a b]; exact div_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  linarith

/-- The principal angle `θ' = π / 2 - arctan (g / G)` satisfies `cot θ' = g / G` and
`0 < sin θ'`. -/
theorem caseOne_principalAngle_spec {a b : H} (_hH : bigInner a b ≠ 0) :
    Real.cot (caseOne_principalAngle a b) = metricG a b / bigMetric a b ∧
      0 < Real.sin (caseOne_principalAngle a b) := by
  rw [caseOne_principalAngle_def]
  have hsin := Real.sin_pi_div_two_sub (Real.arctan (metricG a b / bigMetric a b))
  have hcos := Real.cos_pi_div_two_sub (Real.arctan (metricG a b / bigMetric a b))
  refine ⟨?_, by rw [hsin]; exact Real.cos_arctan_pos _⟩
  rw [Real.cot_eq_cos_div_sin, hcos, hsin, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < Real.sqrt (1 + (metricG a b / bigMetric a b) ^ 2) := by positivity
  field_simp [hpos.ne']

/-- The `π`-shifted fundamental solution `θ' + π` satisfies `cot (θ' + π) = g / G` and
`sin (θ' + π) < 0`. -/
theorem caseOne_principalAngle_add_pi_spec {a b : H} (hH : bigInner a b ≠ 0) :
    Real.cot (caseOne_principalAngle a b + Real.pi) = metricG a b / bigMetric a b ∧
      Real.sin (caseOne_principalAngle a b + Real.pi) < 0 := by
  obtain ⟨hcot, hsin⟩ := caseOne_principalAngle_spec hH
  exact ⟨by rw [Real.cot_eq_cos_div_sin, Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq,
    ← Real.cot_eq_cos_div_sin, hcot], by rw [Real.sin_add_pi]; exact neg_lt_zero.mpr hsin⟩

/-- Characterization of all genuine solutions `θ` to `cot θ = g / G` (`sin θ ≠ 0`) as
`θ' + k * π` for `k : ℤ`. -/
theorem caseOne_cot_eq_iff {a b : H} (hH : bigInner a b ≠ 0) (θ : ℝ) :
    (Real.sin θ ≠ 0 ∧ Real.cot θ = metricG a b / bigMetric a b) ↔
      ∃ k : ℤ, θ = caseOne_principalAngle a b + k * Real.pi := by
  obtain ⟨hcot', hsin'⟩ := caseOne_principalAngle_spec hH
  constructor
  · rintro ⟨hsin, hcot⟩
    have hsub : Real.sin (θ - caseOne_principalAngle a b) = 0 := by
      have hdiv : Real.cos θ / Real.sin θ =
          Real.cos (caseOne_principalAngle a b) / Real.sin (caseOne_principalAngle a b) := by
        rw [← Real.cot_eq_cos_div_sin, ← Real.cot_eq_cos_div_sin, hcot, hcot']
      rw [Real.sin_sub]; field_simp [hsin, hsin'.ne'] at hdiv; linarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsub
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    have hpow : (-1 : ℝ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
    refine ⟨by rw [Real.sin_add_int_mul_pi]; exact mul_ne_zero hpow hsin'.ne', ?_⟩
    rw [Real.cot_eq_cos_div_sin, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi,
      mul_div_mul_left _ _ hpow, ← Real.cot_eq_cos_div_sin, hcot']

/-- Explicit Case i eq. (23) evaluation at `θ' = caseOne_principalAngle a b`. -/
theorem caseOne_exp_apply_principalAngle {a b : H} (hH : bigInner a b ≠ 0) :
    NormedSpace.exp ((caseOne_principalAngle a b / bigMetric a b) • unitaryGenerator a b) a =
      ((Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) •
        Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) *
          (caseOne_principalAngle a b : ℂ) / (bigMetric a b : ℂ))) • b :=
  caseOne_exp_apply_eq_of_cot_of_sin_pos hH (caseOne_principalAngle_spec hH).2
    (caseOne_principalAngle_spec hH).1

/-- Explicit Case i evaluation at `caseOne_principalAngle a b + π`, yielding `-√(‖a‖² / ‖b‖²)`. -/
theorem caseOne_exp_apply_principalAngle_add_pi {a b : H} (hH : bigInner a b ≠ 0) :
    NormedSpace.exp (((caseOne_principalAngle a b + Real.pi) / bigMetric a b) •
        unitaryGenerator a b) a =
      (-(Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) •
        Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) *
          ((caseOne_principalAngle a b + Real.pi : ℝ) : ℂ) / (bigMetric a b : ℂ))) • b :=
  (caseOne_exp_apply_eq_of_cot_of_sin_neg hH (caseOne_principalAngle_add_pi_spec hH).2
    (caseOne_principalAngle_add_pi_spec hH).1).1

/-- Note 4 counterexample (`main.tex:195–200`, eqs. (23)–(24)): on `ℂ²` with `a = e₀`, `b = e₁`,
the second fundamental root `θ'' = 3π / 2` satisfies `cot θ'' = g / G = 0`, yet
`exp ((θ'' / G) • t) a = -b` instead of `+b`. -/
theorem caseOne_eq_23_branch_counterexample :
    let a : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let b : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let θ'' : ℝ := 3 * Real.pi / 2
    bigInner a b ≠ 0 ∧ Real.sin θ'' ≠ 0 ∧ Real.cot θ'' = metricG a b / bigMetric a b ∧
      NormedSpace.exp ((θ'' / bigMetric a b) • unitaryGenerator a b) a = -b ∧
      ((Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) •
        Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ'' : ℂ) /
          (bigMetric a b : ℂ))) • b = b ∧
      NormedSpace.exp ((θ'' / bigMetric a b) • unitaryGenerator a b) a ≠
        ((Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) •
          Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ'' : ℂ) /
            (bigMetric a b : ℂ))) • b := by
  let a : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let b : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let θ'' : ℝ := 3 * Real.pi / 2
  have ho := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2))
  have ha1 : ‖a‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).norm_eq_one 0
  have hb1 : ‖b‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).norm_eq_one 1
  have hab : ⟪a, b⟫_ℂ = 0 := by simpa [a, b] using ho 0 1
  have hba : ⟪b, a⟫_ℂ = 0 := by simpa [a, b] using ho 1 0
  have hg0 : metricG a b = 0 := by rw [metricG_def, hab]; simp
  have hω0 : symplecticForm a b = 0 := by rw [symplecticForm_def, hba]; simp
  have hHsq : bigInnerSq a b = 1 := by rw [bigInnerSq_def, ha1, hb1, hab]; norm_num
  have hH : bigInner a b ≠ 0 := by rw [bigInner_def, hHsq, Real.sqrt_one]; exact one_ne_zero
  have hG1 : bigMetric a b = 1 := by rw [bigMetric_def, bigMetricSq_def, hHsq, hω0]; norm_num
  have hsin_val : Real.sin θ'' = -1 := by
    rw [show θ'' = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hcos_val : Real.cos θ'' = 0 := by
    rw [show θ'' = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hcot : Real.cot θ'' = metricG a b / bigMetric a b := by
    rw [Real.cot_eq_cos_div_sin, hcos_val, zero_div, hg0, zero_div]
  have hneg := caseOne_exp_apply_eq_of_cot_of_sin_neg hH (by rw [hsin_val]; norm_num) hcot
  exact ⟨hH, by rw [hsin_val]; norm_num, hcot,
    by rw [hneg.1, ha1, hb1, hω0, hG1]; simp [b],
    by rw [ha1, hb1, hω0, hG1]; simp, hneg.2⟩

end CaseOneStateMapping

section CaseTwoGeneral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- General Case ii state mapping (`H(a, b) = 0, t(a; b) ≠ 0`), corresponding to eq. (27). -/
theorem caseTwo_exp_apply_left {a b : H} (hH : bigInner a b = 0)
    (ht : unitaryGenerator a b ≠ 0) (θ : ℝ) :
    NormedSpace.exp ((θ / symplecticForm a b) • unitaryGenerator a b) a =
      (⟪b, a⟫_ℂ / ((‖b‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-2 * Complex.I * (θ : ℂ))) • b := by
  have hb := right_ne_zero_of_unitaryGenerator_ne_zero ht
  have ha_eq := eq_smul_of_bigInnerSq_eq_zero hb
    (by rw [bigInnerSq_symm]; exact bigInnerSq_eq_zero_of_bigInner_eq_zero hH)
  have hact := congrArg (fun T : H →L[ℂ] H ↦ T a)
    (exp_edge_smul_unitaryGenerator_eq_proj hH ht θ)
  rw [add_apply, smul_apply, edgeProjZero_apply_left hH ht, edgeProjOne_apply_left hH ht,
    zero_add] at hact
  rw [hact]; nth_rw 1 [ha_eq]; rw [smul_smul, mul_comm]

/-- In Case ii (`H(a, b) = 0, t(a; b) ≠ 0`), `exp ((θ / ω) • t(a; b)) a` is a nonzero complex
multiple of `b` for every `θ : ℝ` (eqs. (26)–(27)). -/
theorem caseTwo_exp_apply_proportional {a b : H} (hH : bigInner a b = 0)
    (ht : unitaryGenerator a b ≠ 0) (θ : ℝ) :
    ∃ c : ℂ, c ≠ 0 ∧
      NormedSpace.exp ((θ / symplecticForm a b) • unitaryGenerator a b) a = c • b := by
  have hb := right_ne_zero_of_unitaryGenerator_ne_zero ht
  have hω := symplecticForm_ne_zero_of_bigInner_eq_zero hH ht
  have hba_ne : ⟪b, a⟫_ℂ ≠ 0 := fun h0 ↦ hω (by rw [symplecticForm_def, h0, Complex.zero_im])
  have hnb2 : ((‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb))
  exact ⟨⟪b, a⟫_ℂ / ((‖b‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-2 * Complex.I * (θ : ℂ)),
    mul_ne_zero (div_ne_zero hba_ne hnb2) (Complex.exp_ne_zero _),
    caseTwo_exp_apply_left hH ht θ⟩

end CaseTwoGeneral

section CaseTwoPhaseFree

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unconditional phase-free angle `θ' = arg ⟪b, a⟫_ℂ / 2` in Case ii (`H = 0, t(a; b) ≠ 0`). -/
noncomputable def caseTwo_principalAngle (a b : H) : ℝ :=
  Complex.arg ⟪b, a⟫_ℂ / 2

theorem caseTwo_principalAngle_def (a b : H) :
    caseTwo_principalAngle a b = Complex.arg ⟪b, a⟫_ℂ / 2 := by
  rw [caseTwo_principalAngle]

private lemma caseTwo_metricG_sq_add_symplecticForm_sq {a b : H} (hH : bigInner a b = 0) :
    metricG a b ^ 2 + symplecticForm a b ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by
  have h := bigMetricSq_eq_norm_sq_sub_metricG_sq a b
  rw [bigMetricSq_def, bigInnerSq_eq_zero_of_bigInner_eq_zero hH, zero_add] at h
  linarith

private lemma caseTwo_norm_inner_eq {a b : H} (hH : bigInner a b = 0) :
    ‖⟪b, a⟫_ℂ‖ = ‖a‖ * ‖b‖ := by
  have hsq : ‖⟪b, a⟫_ℂ‖ ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by
    have h0 := bigInnerSq_eq_zero_of_bigInner_eq_zero hH
    rw [bigInnerSq_def, norm_inner_symm] at h0; linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Exact trigonometric characterization of eq. (29) in Case ii (`H(a, b) = 0, t(a; b) ≠ 0`). -/
theorem caseTwo_exp_apply_eq_sqrt_iff {a b : H} (hH : bigInner a b = 0)
    (ht : unitaryGenerator a b ≠ 0) (θ' : ℝ) :
    NormedSpace.exp ((θ' / symplecticForm a b) • unitaryGenerator a b) a =
        ((Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) • b ↔
      Real.cos (2 * θ') = metricG a b / (‖a‖ * ‖b‖) ∧
        Real.sin (2 * θ') = symplecticForm a b / (‖a‖ * ‖b‖) := by
  have ha := left_ne_zero_of_unitaryGenerator_ne_zero ht
  have hb := right_ne_zero_of_unitaryGenerator_ne_zero ht
  have hnbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hnanb : ‖a‖ * ‖b‖ ≠ 0 := (mul_pos (norm_pos_iff.mpr ha) hnbpos).ne'
  have hnb2 : ((‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hnbpos.ne')
  have hsqrt : Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) = ‖a‖ * ‖b‖ / ‖b‖ ^ 2 := by
    rw [sqrt_norm_sq_div a b]; field_simp [hnbpos.ne']
  rw [caseTwo_exp_apply_left hH ht θ', hsqrt, smul_eq_smul_iff_of_ne_zero hb]
  have hdiv :
      ⟪b, a⟫_ℂ / ((‖b‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-2 * Complex.I * (θ' : ℂ)) =
        ((‖a‖ * ‖b‖ / ‖b‖ ^ 2 : ℝ) : ℂ) ↔
      ⟪b, a⟫_ℂ * Complex.exp (-2 * Complex.I * (θ' : ℂ)) = ((‖a‖ * ‖b‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, div_mul_eq_mul_div, div_eq_div_iff hnb2 hnb2]; exact mul_left_inj' hnb2
  rw [hdiv, exp_neg_two_I_mul, inner_eq_metricG_add_I_mul_symplecticForm]
  have hprod :
      ((metricG a b : ℂ) + Complex.I * (symplecticForm a b : ℂ)) *
          ((Real.cos (2 * θ') : ℂ) - Complex.I * (Real.sin (2 * θ') : ℂ)) =
        (((metricG a b * Real.cos (2 * θ') + symplecticForm a b * Real.sin (2 * θ') : ℝ) : ℂ) +
          Complex.I * ((symplecticForm a b * Real.cos (2 * θ') -
            metricG a b * Real.sin (2 * θ') : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    linear_combination (-(symplecticForm a b : ℂ) * (Real.sin (2 * θ') : ℂ)) * Complex.I_sq
  rw [hprod, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, zero_mul, add_zero, one_mul, zero_add]
  have hsum := caseTwo_metricG_sq_add_symplecticForm_sq hH
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hc, hs⟩ ↦ by rw [hc, hs]; exact ⟨by field_simp [hnanb]; nlinarith,
    by ring⟩⟩
  have hc : Real.cos (2 * θ') * (‖a‖ * ‖b‖) ^ 2 = metricG a b * (‖a‖ * ‖b‖) := by
    rw [← hsum]; linear_combination metricG a b * h1 + symplecticForm a b * h2
  have hs : Real.sin (2 * θ') * (‖a‖ * ‖b‖) ^ 2 = symplecticForm a b * (‖a‖ * ‖b‖) := by
    rw [← hsum]; linear_combination symplecticForm a b * h1 - metricG a b * h2
  exact ⟨by field_simp [hnanb] at hc ⊢; linarith, by field_simp [hnanb] at hs ⊢; linarith⟩

private lemma caseTwo_cos_sin_of_tan {a b : H} (hH : bigInner a b = 0)
    (ht : unitaryGenerator a b ≠ 0) (hg : metricG a b ≠ 0) {θ' : ℝ}
    (htan : Real.tan (2 * θ') = symplecticForm a b / metricG a b) :
    Real.cos (2 * θ') ^ 2 = (metricG a b / (‖a‖ * ‖b‖)) ^ 2 ∧
      Real.sin (2 * θ') = symplecticForm a b / metricG a b * Real.cos (2 * θ') := by
  have ha0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr (left_ne_zero_of_unitaryGenerator_ne_zero ht)
  have hb0 : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr (right_ne_zero_of_unitaryGenerator_ne_zero ht)
  have hsum := caseTwo_metricG_sq_add_symplecticForm_sq hH
  have hcos_ne : Real.cos (2 * θ') ≠ 0 := fun hcos0 ↦ by
    rw [Real.tan_eq_sin_div_cos, hcos0, div_zero] at htan
    exact symplecticForm_ne_zero_of_bigInner_eq_zero hH ht
      ((div_eq_zero_iff.mp htan.symm).resolve_right hg)
  have hsin : Real.sin (2 * θ') = symplecticForm a b / metricG a b * Real.cos (2 * θ') := by
    rw [← htan, Real.tan_mul_cos hcos_ne]
  have hpyth : Real.cos (2 * θ') ^ 2 * (1 + (symplecticForm a b / metricG a b) ^ 2) = 1 := by
    have h1 := Real.cos_sq_add_sin_sq (2 * θ'); rw [hsin] at h1; linarith
  have hden : 1 + (symplecticForm a b / metricG a b) ^ 2 = (‖a‖ * ‖b‖) ^ 2 / metricG a b ^ 2 := by
    field_simp [hg]; nlinarith
  rw [hden] at hpyth
  refine ⟨?_, hsin⟩
  field_simp [hg, ha0, hb0] at hpyth ⊢; exact hpyth

/-- Case ii phase-free state mapping (eq. (29)) when `g ≠ 0`, `tan (2θ') = ω / g`, and
`0 < g * cos (2θ')` (`Note 5` branch condition, eq. (28)). -/
theorem caseTwo_exp_apply_eq_of_tan_of_same_sign {a b : H} (hH : bigInner a b = 0)
    (ht : unitaryGenerator a b ≠ 0) (hg : metricG a b ≠ 0) {θ' : ℝ}
    (htan : Real.tan (2 * θ') = symplecticForm a b / metricG a b)
    (hsign : 0 < metricG a b * Real.cos (2 * θ')) :
    NormedSpace.exp ((θ' / symplecticForm a b) • unitaryGenerator a b) a =
      ((Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) • b := by
  obtain ⟨hcos2, hsin⟩ := caseTwo_cos_sin_of_tan hH ht hg htan
  have hnanb_pos : 0 < ‖a‖ * ‖b‖ :=
    mul_pos (norm_pos_iff.mpr (left_ne_zero_of_unitaryGenerator_ne_zero ht))
      (norm_pos_iff.mpr (right_ne_zero_of_unitaryGenerator_ne_zero ht))
  have hprod : metricG a b * Real.cos (2 * θ') = metricG a b ^ 2 / (‖a‖ * ‖b‖) :=
    (sq_eq_sq₀ hsign.le (by positivity)).mp (by rw [mul_pow, hcos2]; ring)
  have hcos : Real.cos (2 * θ') = metricG a b / (‖a‖ * ‖b‖) := by
    field_simp [hg, hnanb_pos.ne'] at hprod ⊢; exact hprod
  exact (caseTwo_exp_apply_eq_sqrt_iff hH ht θ').mpr
    ⟨hcos, by rw [hsin, hcos]; field_simp [hg, hnanb_pos.ne']⟩

/-- Case ii opposite-sign branch (`Note 5`, eqs. (28)–(29)): when `g ≠ 0`, `tan (2θ') = ω / g`,
and `g * cos (2θ') < 0`, eq. (29) carries `-√(‖a‖² / ‖b‖²)` and does not equal
`+√(‖a‖² / ‖b‖²)`. -/
theorem caseTwo_exp_apply_eq_of_tan_of_opp_sign {a b : H} (hH : bigInner a b = 0)
    (ht : unitaryGenerator a b ≠ 0) (hg : metricG a b ≠ 0) {θ' : ℝ}
    (htan : Real.tan (2 * θ') = symplecticForm a b / metricG a b)
    (hsign : metricG a b * Real.cos (2 * θ') < 0) :
    NormedSpace.exp ((θ' / symplecticForm a b) • unitaryGenerator a b) a =
        (-(Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) • b ∧
      NormedSpace.exp ((θ' / symplecticForm a b) • unitaryGenerator a b) a ≠
        ((Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) • b := by
  have ha := left_ne_zero_of_unitaryGenerator_ne_zero ht
  have hb := right_ne_zero_of_unitaryGenerator_ne_zero ht
  have hshift := caseTwo_exp_apply_eq_of_tan_of_same_sign hH ht hg
    (by rw [show 2 * (θ' + Real.pi / 2) = 2 * θ' + Real.pi by ring, Real.tan_add_pi, htan])
    (by rw [show 2 * (θ' + Real.pi / 2) =
      2 * θ' + Real.pi by ring, Real.cos_add_pi, mul_neg]; linarith)
  have hadd : NormedSpace.exp (((θ' + Real.pi / 2) / symplecticForm a b) •
      unitaryGenerator a b) a =
      -(NormedSpace.exp ((θ' / symplecticForm a b) • unitaryGenerator a b) a) := by
    rw [caseTwo_exp_apply_left hH ht, caseTwo_exp_apply_left hH ht,
      show -2 * Complex.I * ((θ' + Real.pi / 2 : ℝ) : ℂ) =
        -2 * Complex.I * (θ' : ℂ) - (Real.pi : ℂ) * Complex.I by push_cast; ring,
      sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
      mul_neg_one, mul_neg, neg_smul]
  have hlhs : NormedSpace.exp ((θ' / symplecticForm a b) • unitaryGenerator a b) a =
      (-(Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) • b := by
    have hneg := congrArg (-·) hadd
    rw [neg_neg, hshift, ← neg_smul] at hneg
    exact hneg.symm
  refine ⟨hlhs, ?_⟩
  rw [hlhs]
  intro heq
  have hc := (smul_eq_smul_iff_of_ne_zero hb _ _).mp heq
  rw [← Complex.ofReal_neg] at hc
  have hr : -Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) = Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) := by exact_mod_cast hc
  have hpos : 0 < Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) := by rw [sqrt_norm_sq_div a b]; positivity
  linarith

/-- Case ii phase-free state mapping (eq. (29)) when `g = 0` and `θ' = sign(ω) * π / 4`
(eq. (28)). -/
theorem caseTwo_exp_apply_eq_of_metricG_eq_zero {a b : H} (hH : bigInner a b = 0)
    (ht : unitaryGenerator a b ≠ 0) (hg : metricG a b = 0) {θ' : ℝ}
    (hθ : θ' = Real.sign (symplecticForm a b) * (Real.pi / 4)) :
    NormedSpace.exp ((θ' / symplecticForm a b) • unitaryGenerator a b) a =
      ((Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) • b := by
  have hω := symplecticForm_ne_zero_of_bigInner_eq_zero hH ht
  have hnanb_pos : 0 < ‖a‖ * ‖b‖ :=
    mul_pos (norm_pos_iff.mpr (left_ne_zero_of_unitaryGenerator_ne_zero ht))
      (norm_pos_iff.mpr (right_ne_zero_of_unitaryGenerator_ne_zero ht))
  have hω2 : symplecticForm a b ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by
    have hsum := caseTwo_metricG_sq_add_symplecticForm_sq hH
    rwa [hg, zero_pow two_ne_zero, zero_add] at hsum
  refine (caseTwo_exp_apply_eq_sqrt_iff hH ht θ').mpr ?_
  rcases lt_trichotomy (symplecticForm a b) 0 with hneg | hzero | hpos
  · have hω_eq : symplecticForm a b = -(‖a‖ * ‖b‖) := by
      have hsq : (-symplecticForm a b) ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by rw [neg_sq]; exact hω2
      linarith [(sq_eq_sq₀ (neg_nonneg.mpr hneg.le) hnanb_pos.le).mp hsq]
    rw [show 2 * θ' = -(Real.pi / 2) by rw [hθ, Real.sign_of_neg hneg]; ring,
      Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two, hg, zero_div,
      hω_eq, neg_div, div_self hnanb_pos.ne']
    exact ⟨rfl, rfl⟩
  · exact absurd hzero hω
  · have hω_eq : symplecticForm a b = ‖a‖ * ‖b‖ := (sq_eq_sq₀ hpos.le hnanb_pos.le).mp hω2
    rw [show 2 * θ' = Real.pi / 2 by rw [hθ, Real.sign_of_pos hpos]; ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two, hg, zero_div, hω_eq, div_self hnanb_pos.ne']
    exact ⟨rfl, rfl⟩

/-- The argument angle `caseTwo_principalAngle a b = arg ⟪b, a⟫_ℂ / 2` unconditionally solves
eq. (29) for all `a, b` with `H(a, b) = 0` and `t(a; b) ≠ 0`. -/
theorem caseTwo_exp_apply_principalAngle {a b : H} (hH : bigInner a b = 0)
    (ht : unitaryGenerator a b ≠ 0) :
    NormedSpace.exp ((caseTwo_principalAngle a b / symplecticForm a b) •
        unitaryGenerator a b) a =
      ((Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) • b := by
  have hω := symplecticForm_ne_zero_of_bigInner_eq_zero hH ht
  have hba_ne : ⟪b, a⟫_ℂ ≠ 0 := fun h0 ↦ hω (by rw [symplecticForm_def, h0, Complex.zero_im])
  have hre : (⟪b, a⟫_ℂ).re = metricG a b := by
    rw [inner_eq_metricG_add_I_mul_symplecticForm]; simp
  refine (caseTwo_exp_apply_eq_sqrt_iff hH ht (caseTwo_principalAngle a b)).mpr ?_
  rw [caseTwo_principalAngle_def, mul_div_cancel₀ _ two_ne_zero, Complex.cos_arg hba_ne,
    Complex.sin_arg, hre, ← symplecticForm_def, caseTwo_norm_inner_eq hH]
  exact ⟨rfl, rfl⟩

/-- Piecewise form of `caseTwo_principalAngle` when `g > 0`. -/
theorem caseTwo_principalAngle_eq_of_pos {a b : H} (hg : 0 < metricG a b) :
    caseTwo_principalAngle a b = Real.arctan (symplecticForm a b / metricG a b) / 2 := by
  have hre : 0 < (⟪b, a⟫_ℂ).re := by
    rw [inner_eq_metricG_add_I_mul_symplecticForm]; simpa using hg
  have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have htan : Real.tan (Complex.arg ⟪b, a⟫_ℂ) = symplecticForm a b / metricG a b := by
    rw [Complex.tan_arg, symplecticForm_def, inner_eq_metricG_add_I_mul_symplecticForm]; simp
  rw [caseTwo_principalAngle_def, ← htan, Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2]

/-- Piecewise form of `caseTwo_principalAngle` when `g = 0` and `ω ≠ 0`. -/
theorem caseTwo_principalAngle_eq_of_zero {a b : H} (hg : metricG a b = 0)
    (hω : symplecticForm a b ≠ 0) :
    caseTwo_principalAngle a b = Real.sign (symplecticForm a b) * (Real.pi / 4) := by
  have hre : (⟪b, a⟫_ℂ).re = 0 := by
    rw [inner_eq_metricG_add_I_mul_symplecticForm, hg]; simp
  rw [caseTwo_principalAngle_def]
  rcases lt_trichotomy (symplecticForm a b) 0 with hneg | hzero | hpos
  · rw [Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre, by simpa [symplecticForm_def] using hneg⟩,
      Real.sign_of_neg hneg]; ring
  · exact absurd hzero hω
  · rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨hre, by simpa [symplecticForm_def] using hpos⟩,
      Real.sign_of_pos hpos]; ring

/-- Piecewise form of `caseTwo_principalAngle` when `g < 0` and `ω ≠ 0`. -/
theorem caseTwo_principalAngle_eq_of_neg {a b : H} (hg : metricG a b < 0)
    (hω : symplecticForm a b ≠ 0) :
    caseTwo_principalAngle a b =
      (Real.arctan (symplecticForm a b / metricG a b) +
        Real.sign (symplecticForm a b) * Real.pi) / 2 := by
  have hneg_re : 0 < (-⟪b, a⟫_ℂ).re := by
    rw [Complex.neg_re, inner_eq_metricG_add_I_mul_symplecticForm]; simpa using neg_pos.mpr hg
  have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hneg_re)
  have harg_neg : Complex.arg (-⟪b, a⟫_ℂ) = Real.arctan (symplecticForm a b / metricG a b) := by
    have htan : Real.tan (Complex.arg (-⟪b, a⟫_ℂ)) = symplecticForm a b / metricG a b := by
      rw [Complex.tan_arg, Complex.neg_im, Complex.neg_re, neg_div_neg_eq, symplecticForm_def,
        inner_eq_metricG_add_I_mul_symplecticForm]; simp
    rw [← htan, Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2]
  rw [caseTwo_principalAngle_def]
  rcases lt_trichotomy (symplecticForm a b) 0 with hneg | hzero | hpos
  · have him : 0 < (-⟪b, a⟫_ℂ).im := by
      rw [Complex.neg_im, ← symplecticForm_def]; exact neg_pos.mpr hneg
    have harg : Complex.arg ⟪b, a⟫_ℂ = Complex.arg (-⟪b, a⟫_ℂ) - Real.pi := by
      have h := Complex.arg_neg_eq_arg_sub_pi_of_im_pos him
      rwa [neg_neg] at h
    rw [harg, harg_neg, Real.sign_of_neg hneg]; ring
  · exact absurd hzero hω
  · have him : (-⟪b, a⟫_ℂ).im < 0 := by
      rw [Complex.neg_im, ← symplecticForm_def]; exact neg_lt_zero.mpr hpos
    have harg : Complex.arg ⟪b, a⟫_ℂ = Complex.arg (-⟪b, a⟫_ℂ) + Real.pi := by
      have h := Complex.arg_neg_eq_arg_add_pi_of_im_neg him
      rwa [neg_neg] at h
    rw [harg, harg_neg, Real.sign_of_pos hpos]; ring

/-- Note 5 counterexample (`main.tex:217–226`, eqs. (28)–(29)): on `ℂ` with `a = 1` and
`b = -1 - i` (`g = -1 < 0`, `ω = 1`), the naive principal root
`θ_naive = arctan (ω / g) / 2 = -π / 8` satisfies `tan (2θ_naive) = ω / g = -1`, yet produces
`-√(‖a‖² / ‖b‖²) • b`, whereas `θ_repair = 3π / 8` gives `+√(‖a‖² / ‖b‖²) • b`. -/
theorem caseTwo_tan_branch_counterexample :
    let a : ℂ := 1
    let b : ℂ := -1 - Complex.I
    let θ_naive : ℝ := Real.arctan (symplecticForm a b / metricG a b) / 2
    let θ_repair : ℝ := 3 * Real.pi / 8
    bigInner a b = 0 ∧ unitaryGenerator a b ≠ 0 ∧
      metricG a b = -1 ∧ symplecticForm a b = 1 ∧
      θ_naive = -(Real.pi / 8) ∧ Real.tan (2 * θ_naive) = symplecticForm a b / metricG a b ∧
      NormedSpace.exp ((θ_naive / symplecticForm a b) • unitaryGenerator a b) a =
        (-(Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) • b ∧
      NormedSpace.exp ((θ_naive / symplecticForm a b) • unitaryGenerator a b) a ≠
        ((Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) • b ∧
      NormedSpace.exp ((θ_repair / symplecticForm a b) • unitaryGenerator a b) a =
        ((Real.sqrt (‖a‖ ^ 2 / ‖b‖ ^ 2) : ℝ) : ℂ) • b := by
  let a : ℂ := 1
  let b : ℂ := -1 - Complex.I
  let θ_naive : ℝ := Real.arctan (symplecticForm a b / metricG a b) / 2
  let θ_repair : ℝ := 3 * Real.pi / 8
  have hg : metricG a b = -1 := by rw [metricG_def]; simp [a, b]
  have hω : symplecticForm a b = 1 := by rw [symplecticForm_def, RCLike.inner_apply]; simp [a, b]
  have hH : bigInner a b = 0 := by
    rw [bigInner_def]; simpa [a] using congrArg Real.sqrt (bigInnerSq_smul_right (1 : ℂ) b)
  have ht : unitaryGenerator a b ≠ 0 := fun h0 ↦ by
    have h0a := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T a) h0
    rw [unitaryGenerator_apply_left_of_bigInner_eq_zero hH, hω] at h0a; simp [a] at h0a
  have hθn : θ_naive = -(Real.pi / 8) := by
    dsimp [θ_naive]; rw [hω, hg, div_neg, div_one, Real.arctan_neg, Real.arctan_one]; ring
  have htan_n : Real.tan (2 * θ_naive) = symplecticForm a b / metricG a b := by
    rw [hω, hg, div_neg, div_one,
      show 2 * θ_naive = Real.arctan (-1) by
        dsimp [θ_naive]; rw [hω, hg, div_neg, div_one]; ring, Real.tan_arctan]
  have hcos_n : Real.cos (2 * θ_naive) = Real.sqrt 2 / 2 := by
    rw [hθn, show 2 * -(Real.pi / 8) = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
  have hopp := caseTwo_exp_apply_eq_of_tan_of_opp_sign hH ht (by rw [hg]; norm_num) htan_n
    (by rw [hg, hcos_n]; nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
  have hrep : θ_repair = caseTwo_principalAngle a b := by
    rw [caseTwo_principalAngle_eq_of_neg (by rw [hg]; norm_num) (by rw [hω]; exact one_ne_zero),
      hω, hg, div_neg, div_one, Real.arctan_neg, Real.arctan_one, Real.sign_one]
    dsimp [θ_repair]; ring
  have hrep_eq := caseTwo_exp_apply_principalAngle hH ht
  rw [← hrep] at hrep_eq
  exact ⟨hH, ht, hg, hω, hθn, htan_n, hopp.1, hopp.2, hrep_eq⟩

end CaseTwoPhaseFree

end Papers.arxiv_2604_16285
