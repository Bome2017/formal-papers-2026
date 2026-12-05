module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Maria Gottschling, Michele Caprio,
   "Hoeffding-Type Concentration Bounds for Exchangeable Random Variables", arXiv:2603.10190
   (v3), https://arxiv.org/abs/2603.10190. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.Basic

/-!
# Analytic Bounds for Exchangeable Hoeffding Inequalities

This module formalizes, under standard Lean axioms, the real-analytic convex exponential moment,
Chernoff Markov, and optimal tilt rate-function ($G(t, \tilde\mu) \ge 2$) lemmas supporting the
proof of the exchangeable Hoeffding concentration bounds (`\label{thm:hoeff}` and
`\label{lem:exchhoeff}` in `arxiv_draft-2.tex`) of Nina Maria Gottschling and Michele Caprio,
*Hoeffding-Type Concentration Bounds for Exchangeable Random Variables* (`arXiv:2603.10190v3`).

## Main declarations

- `Papers.arxiv_2603_10190.hoeffdingOptTilt`, `Papers.arxiv_2603_10190.hoeffdingOptTilt_def`,
  `Papers.arxiv_2603_10190.hoeffdingG`, `Papers.arxiv_2603_10190.hoeffdingG_def`,
  `Papers.arxiv_2603_10190.hoeffdingH`, `Papers.arxiv_2603_10190.hoeffdingH_def`,
  `Papers.arxiv_2603_10190.hoeffdingLowerEnvelope`,
  `Papers.arxiv_2603_10190.hoeffdingLowerEnvelope_def`: optimal exponential tilt, binary rate
  function `G(t, μ̃)`, auxiliary function `H(x)`, and lower envelope `g(μ̃)`.
- `Papers.arxiv_2603_10190.exp_mul_le_linear_convex`,
  `Papers.arxiv_2603_10190.integral_exp_mul_le_of_mem_Icc`,
  `Papers.arxiv_2603_10190.integral_exp_mul_le_unitInterval`,
  `Papers.arxiv_2603_10190.integral_exp_mul_le_of_mean_le_unitInterval`: convex chord bound for
  `exp (h * ·)` and expectation bounds on `[a, b]` and `unitInterval`.
- `Papers.arxiv_2603_10190.indicator_pos_le_exp_mul`,
  `Papers.arxiv_2603_10190.indicator_pos_lt_exp_mul`,
  `Papers.arxiv_2603_10190.measureReal_pos_lt_integral_exp_mul`,
  `Papers.arxiv_2603_10190.measureReal_nonneg_le_integral_exp_mul`,
  `Papers.arxiv_2603_10190.exp_mul_sum_sub_eq`: indicator/exponential Markov inequalities and the
  finite-sum factorization identity.
- `Papers.arxiv_2603_10190.hoeffdingOptTilt_pos`,
  `Papers.arxiv_2603_10190.hoeffding_tilt_eval_at_opt`: positivity of the optimal tilt and exact
  evaluation at the optimal tilt.
- `Papers.arxiv_2603_10190.hasDerivAt_hoeffdingG`,
  `Papers.arxiv_2603_10190.sq_mul_deriv_hoeffdingG_eq`,
  `Papers.arxiv_2603_10190.hasSum_hoeffdingH`,
  `Papers.arxiv_2603_10190.strictMonoOn_hoeffdingH`,
  `Papers.arxiv_2603_10190.deriv_hoeffdingG_pos_iff`,
  `Papers.arxiv_2603_10190.deriv_hoeffdingG_neg_iff`,
  `Papers.arxiv_2603_10190.hoeffdingG_at_one_sub_two_mul`,
  `Papers.arxiv_2603_10190.tendsto_hoeffdingG_nhdsWithin_zero`,
  `Papers.arxiv_2603_10190.hoeffdingLowerEnvelope_le_hoeffdingG`,
  `Papers.arxiv_2603_10190.two_le_hoeffdingLowerEnvelope`,
  `Papers.arxiv_2603_10190.two_le_hoeffdingG`,
  `Papers.arxiv_2603_10190.exists_pos_hoeffding_simpleBound`: derivative identity for `G(·, μ̃)`,
  power series and strict monotonicity of `H`, derivative sign characterization and boundary limit
  of `G(·, μ̃)`, minimization `g(μ̃) ≤ G(t, μ̃)`, global bound `2 ≤ g(μ̃) ≤ G(t, μ̃)`, and
  existence of a positive tilt achieving the quadratic Hoeffding exponential bound.

## Source correspondence

Supports the classical Hoeffding and exchangeable Hoeffding bounds in `arxiv_draft-2.tex`:
- Hoeffding's inequality (`\label{thm:hoeff}`, Section 2.1, lines 429–445) and its conditional
  application inside Lemma~\ref{lem:exchhoeff} (Section 3, lines 533–666): convex exponential
  moment bounds (`integral_exp_mul_le_unitInterval`, `integral_exp_mul_le_of_mean_le_unitInterval`),
  Chernoff exponential Markov inequalities (`measureReal_nonneg_le_integral_exp_mul`,
  `exp_mul_sum_sub_eq`), and optimal tilt rate-function bounds (`two_le_hoeffdingG`,
  `exists_pos_hoeffding_simpleBound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_10190

open MeasureTheory
open scoped Topology

/-! ### Auxiliary functions for the Hoeffding tilt optimization -/

/-- Optimal exponential tilt `h₀(t, μ̃) = log (((1 - μ̃) * (t + μ̃)) / ((1 - μ̃ - t) * μ̃))`
minimizing `exp (-μ̃ * h - t * h) * (1 - μ̃ + μ̃ * exp h)` over `h > 0` when `0 < μ̃ < 1` and
`0 < t < 1 - μ̃`. -/
def hoeffdingOptTilt (t tildeMu : ℝ) : ℝ :=
  Real.log (((1 - tildeMu) * (t + tildeMu)) / ((1 - tildeMu - t) * tildeMu))

/-- Definitional unfolding of `hoeffdingOptTilt`. -/
theorem hoeffdingOptTilt_def (t tildeMu : ℝ) :
    hoeffdingOptTilt t tildeMu =
      Real.log (((1 - tildeMu) * (t + tildeMu)) / ((1 - tildeMu - t) * tildeMu)) := by
  rfl

/-- Rate function `G(t, μ̃)` appearing in the exponent `-t ^ 2 * G(t, μ̃)` after substituting the
optimal exponential tilt `hoeffdingOptTilt t μ̃`. -/
def hoeffdingG (t tildeMu : ℝ) : ℝ :=
  ((t + tildeMu) / t ^ 2) * Real.log ((tildeMu + t) / tildeMu) +
    ((1 - tildeMu - t) / t ^ 2) * Real.log ((1 - tildeMu - t) / (1 - tildeMu))

/-- Definitional unfolding of `hoeffdingG`. -/
theorem hoeffdingG_def (t tildeMu : ℝ) :
    hoeffdingG t tildeMu =
      ((t + tildeMu) / t ^ 2) * Real.log ((tildeMu + t) / tildeMu) +
        ((1 - tildeMu - t) / t ^ 2) * Real.log ((1 - tildeMu - t) / (1 - tildeMu)) := by
  rfl

/-- Auxiliary function `H(x) = (1 - 2 * x⁻¹) * log (1 - x)` appearing in the derivative
identity for `t ↦ hoeffdingG t μ̃`. -/
def hoeffdingH (x : ℝ) : ℝ := (1 - 2 * x⁻¹) * Real.log (1 - x)

/-- Definitional unfolding of `hoeffdingH`. -/
theorem hoeffdingH_def (x : ℝ) :
    hoeffdingH x = (1 - 2 * x⁻¹) * Real.log (1 - x) := by
  rfl

/-- Piecewise lower envelope `g(μ̃)` bounding `hoeffdingG t μ̃` from below on `0 < t < 1 - μ̃`
for `0 < μ̃ < 1`. -/
def hoeffdingLowerEnvelope (tildeMu : ℝ) : ℝ :=
  if tildeMu < 1 / 2 then (1 / (1 - 2 * tildeMu)) * Real.log ((1 - tildeMu) / tildeMu)
  else 1 / (2 * tildeMu * (1 - tildeMu))

/-- Definitional unfolding of `hoeffdingLowerEnvelope`. -/
theorem hoeffdingLowerEnvelope_def (tildeMu : ℝ) :
    hoeffdingLowerEnvelope tildeMu =
      if tildeMu < 1 / 2 then (1 / (1 - 2 * tildeMu)) * Real.log ((1 - tildeMu) / tildeMu)
      else 1 / (2 * tildeMu * (1 - tildeMu)) := by
  rfl

/-! ### Convex linear bound and expectation inequalities -/

/-- For `a < b` and `x ∈ [a, b]`, convexity of `Real.exp` bounds `exp (h * x)` by the linear
interpolation between `exp (h * a)` and `exp (h * b)`. -/
theorem exp_mul_le_linear_convex {a b h x : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    Real.exp (h * x) ≤
      ((b - x) / (b - a)) * Real.exp (h * a) + ((x - a) / (b - a)) * Real.exp (h * b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hw1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hxb) hba.le
  have hw2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hax) hba.le
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    field_simp
    ring
  have hconv := convexOn_exp.2 (Set.mem_univ (h * a)) (Set.mem_univ (h * b)) hw1 hw2 hsum
  simp only [smul_eq_mul] at hconv
  have hlin : (b - x) / (b - a) * (h * a) + (x - a) / (b - a) * (h * b) = h * x := by
    field_simp
    ring
  rwa [hlin] at hconv

/-- Expectation of `exp (h * X)` for an a.e. `[a, b]`-valued random variable on a probability space
is bounded by the linear interpolation of `exp (h * a)` and `exp (h * b)` at `∫ X ∂P`. -/
theorem integral_exp_mul_le_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b h : ℝ} (hab : a < b) {X : Ω → ℝ}
    (hX_meas : AEMeasurable X P) (hX_mem : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) :
    ∫ ω, Real.exp (h * X ω) ∂P ≤
      ((b - ∫ ω, X ω ∂P) / (b - a)) * Real.exp (h * a) +
        ((∫ ω, X ω ∂P - a) / (b - a)) * Real.exp (h * b) := by
  have hX_int : Integrable X P := Integrable.of_mem_Icc a b hX_meas hX_mem
  have hexp_int : Integrable (fun ω ↦ Real.exp (h * X ω)) P :=
    ProbabilityTheory.integrable_exp_mul_of_mem_Icc hX_meas hX_mem
  have hpt : ∀ᵐ ω ∂P, Real.exp (h * X ω) ≤
      ((b - X ω) / (b - a)) * Real.exp (h * a) + ((X ω - a) / (b - a)) * Real.exp (h * b) :=
    hX_mem.mono fun _ hω ↦ exp_mul_le_linear_convex hab hω.1 hω.2
  have h1_int : Integrable (fun ω ↦ ((b - X ω) / (b - a)) * Real.exp (h * a)) P :=
    (((integrable_const b).sub hX_int).div_const (b - a)).mul_const _
  have h2_int : Integrable (fun ω ↦ ((X ω - a) / (b - a)) * Real.exp (h * b)) P :=
    ((hX_int.sub (integrable_const a)).div_const (b - a)).mul_const _
  have hmono : ∫ ω, Real.exp (h * X ω) ∂P ≤
      ∫ ω, (((b - X ω) / (b - a)) * Real.exp (h * a) +
        ((X ω - a) / (b - a)) * Real.exp (h * b)) ∂P :=
    integral_mono_ae hexp_int (h1_int.fun_add h2_int) hpt
  refine hmono.trans_eq ?_
  rw [integral_add h1_int h2_int, integral_mul_const, integral_mul_const,
    integral_div, integral_div, integral_sub (integrable_const b) hX_int,
    integral_sub hX_int (integrable_const a), integral_const, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]

/-- Specialization of the convex exponential expectation bound to a probability measure on
`unitInterval`. -/
theorem integral_exp_mul_le_unitInterval {q : Measure unitInterval} [IsProbabilityMeasure q]
    (h : ℝ) :
    ∫ x : unitInterval, Real.exp (h * (x : ℝ)) ∂q ≤
      1 - (∫ x : unitInterval, (x : ℝ) ∂q) +
        (∫ x : unitInterval, (x : ℝ) ∂q) * Real.exp h := by
  have hle := integral_exp_mul_le_of_mem_Icc (zero_lt_one' ℝ) (P := q) (h := h)
    measurable_subtype_coe.aemeasurable (Filter.Eventually.of_forall fun x ↦ x.2)
  simpa only [sub_zero, div_one, mul_zero, Real.exp_zero, mul_one] using hle

/-- Monotonicity in the mean for the `unitInterval` exponential moment bound under a nonnegative
tilt `0 ≤ h`. -/
theorem integral_exp_mul_le_of_mean_le_unitInterval {q : Measure unitInterval}
    [IsProbabilityMeasure q] {h tildeMu : ℝ} (hh : 0 ≤ h)
    (hmean : ∫ x : unitInterval, (x : ℝ) ∂q ≤ tildeMu) :
    ∫ x : unitInterval, Real.exp (h * (x : ℝ)) ∂q ≤ 1 - tildeMu + tildeMu * Real.exp h := by
  have hbase := integral_exp_mul_le_unitInterval (q := q) h
  have hexp_ge : 0 ≤ Real.exp h - 1 := sub_nonneg.mpr (Real.one_le_exp hh)
  have hmul : (Real.exp h - 1) * (∫ x : unitInterval, (x : ℝ) ∂q) ≤
      (Real.exp h - 1) * tildeMu := mul_le_mul_of_nonneg_left hmean hexp_ge
  linarith

/-! ### Indicator and exponential Markov inequalities -/

/-- For `h > 0`, the indicator of `{ω' | 0 < X ω'}` is pointwise at most `exp (h * X ω)`. -/
theorem indicator_pos_le_exp_mul {Ω : Type*} (X : Ω → ℝ) {h : ℝ} (hh : 0 < h) (ω : Ω) :
    Set.indicator {ω' | 0 < X ω'} (fun _ ↦ (1 : ℝ)) ω ≤ Real.exp (h * X ω) := by
  rw [Set.indicator_apply]
  split_ifs with hω
  · exact Real.one_le_exp (mul_pos hh hω).le
  · exact (Real.exp_pos _).le

/-- For `h > 0`, the indicator of `{ω' | 0 < X ω'}` is pointwise strictly less than
`exp (h * X ω)`. -/
theorem indicator_pos_lt_exp_mul {Ω : Type*} (X : Ω → ℝ) {h : ℝ} (hh : 0 < h) (ω : Ω) :
    Set.indicator {ω' | 0 < X ω'} (fun _ ↦ (1 : ℝ)) ω < Real.exp (h * X ω) := by
  rw [Set.indicator_apply]
  split_ifs with hω
  · exact Real.one_lt_exp_iff.mpr (mul_pos hh hω)
  · exact Real.exp_pos _

/-- Strict exponential Markov inequality for `{ω | 0 < X ω}` under `0 < h` on a probability
space. -/
theorem measureReal_pos_lt_integral_exp_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {h : ℝ} (hh : 0 < h)
    (hint : Integrable (fun ω ↦ Real.exp (h * X ω)) P) :
    P.real {ω | 0 < X ω} < ∫ ω, Real.exp (h * X ω) ∂P := by
  have hmeas : MeasurableSet {ω | 0 < X ω} := measurableSet_lt measurable_const hX
  let f : Ω → ℝ := Set.indicator {ω' | 0 < X ω'} (fun _ ↦ (1 : ℝ))
  have hf_int : Integrable f P := (integrable_const (1 : ℝ)).indicator hmeas
  have hf_eq : ∫ ω, f ω ∂P = P.real {ω | 0 < X ω} := integral_indicator_one hmeas
  have hle : ∫ ω, f ω ∂P ≤ ∫ ω, Real.exp (h * X ω) ∂P :=
    integral_mono hf_int hint fun ω ↦ indicator_pos_lt_exp_mul X hh ω |>.le
  rw [← hf_eq]
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hae : f =ᵐ[P] fun ω ↦ Real.exp (h * X ω) :=
    (integral_eq_iff_of_ae_le hf_int hint
      (Filter.Eventually.of_forall fun ω ↦ (indicator_pos_lt_exp_mul X hh ω).le)).mp heq
  obtain ⟨ω, hω⟩ := hae.exists
  exact (indicator_pos_lt_exp_mul X hh ω).ne hω

/-- Exponential Markov inequality for `{ω | 0 ≤ X ω}` under `0 ≤ h` and `AEMeasurable X P` on a
probability space. -/
theorem measureReal_nonneg_le_integral_exp_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {h : ℝ} (hh : 0 ≤ h)
    (hint : Integrable (fun ω ↦ Real.exp (h * X ω)) P) :
    P.real {ω | 0 ≤ X ω} ≤ ∫ ω, Real.exp (h * X ω) ∂P := by
  have hs : NullMeasurableSet {ω | 0 ≤ X ω} P :=
    hX.nullMeasurableSet_preimage measurableSet_Ici
  let f : Ω → ℝ := Set.indicator {ω' | 0 ≤ X ω'} (fun _ ↦ (1 : ℝ))
  have hf_int : Integrable f P := (integrable_const (1 : ℝ)).indicator₀ hs
  have hf_eq : ∫ ω, f ω ∂P = P.real {ω | 0 ≤ X ω} := by
    rw [integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_one]
  have hle : ∀ ω, f ω ≤ Real.exp (h * X ω) := by
    intro ω
    dsimp only [f]
    rw [Set.indicator_apply]
    split_ifs with hω
    · exact Real.one_le_exp (mul_nonneg hh hω)
    · exact (Real.exp_pos _).le
  rw [← hf_eq]
  exact integral_mono hf_int hint hle

/-- Algebraic factorization of `exp (h * (∑ m, f m - M * mu - M * t))` into the deterministic
prefactor `exp (-M * h * t - M * h * mu)` and the product `∏ m, exp (h * f m)`. -/
theorem exp_mul_sum_sub_eq {M : ℕ} (f : Fin M → ℝ) (h mu t : ℝ) :
    Real.exp (h * (∑ m : Fin M, f m - (M : ℝ) * mu - (M : ℝ) * t)) =
      Real.exp (-(M : ℝ) * h * t - (M : ℝ) * h * mu) * ∏ m : Fin M, Real.exp (h * f m) := by
  rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
  congr 1
  ring

/-! ### Optimal exponential tilt and evaluation of `hoeffdingG` -/

/-- For `0 < μ̃ < 1` and `0 < t < 1 - μ̃`, the optimal exponential tilt `hoeffdingOptTilt t μ̃`
is strictly positive. -/
theorem hoeffdingOptTilt_pos {t tildeMu : ℝ} (hμ0 : 0 < tildeMu) (hμ1 : tildeMu < 1)
    (ht0 : 0 < t) (ht1 : t < 1 - tildeMu) : 0 < hoeffdingOptTilt t tildeMu := by
  rw [hoeffdingOptTilt_def]
  have h1μ : 0 < 1 - tildeMu := sub_pos.mpr hμ1
  have h1μt : 0 < 1 - tildeMu - t := sub_pos.mpr ht1
  have hfac1 : 1 < (1 - tildeMu) / (1 - tildeMu - t) :=
    (one_lt_div h1μt).mpr (by linarith)
  have hfac2 : 1 < (t + tildeMu) / tildeMu :=
    (one_lt_div hμ0).mpr (by linarith)
  have hprod : 1 < ((1 - tildeMu) * (t + tildeMu)) / ((1 - tildeMu - t) * tildeMu) := by
    have hmul : 1 < ((1 - tildeMu) / (1 - tildeMu - t)) * ((t + tildeMu) / tildeMu) :=
      hfac1.trans (lt_mul_of_one_lt_right (div_pos h1μ h1μt) hfac2)
    simpa [div_mul_div_comm] using hmul
  exact Real.log_pos hprod

/-- Exact evaluation of `exp (-μ̃ * h - t * h) * (1 - μ̃ + μ̃ * exp h)` at the optimal tilt
`h = hoeffdingOptTilt t μ̃`, yielding `exp (-t ^ 2 * hoeffdingG t μ̃)`. -/
theorem hoeffding_tilt_eval_at_opt {t tildeMu : ℝ} (hμ0 : 0 < tildeMu) (hμ1 : tildeMu < 1)
    (ht0 : 0 < t) (ht1 : t < 1 - tildeMu) :
    Real.exp (-tildeMu * hoeffdingOptTilt t tildeMu - t * hoeffdingOptTilt t tildeMu) *
        (1 - tildeMu + tildeMu * Real.exp (hoeffdingOptTilt t tildeMu)) =
      Real.exp (-t ^ 2 * hoeffdingG t tildeMu) := by
  have h1μ : 0 < 1 - tildeMu := sub_pos.mpr hμ1
  have htμ : 0 < t + tildeMu := by linarith
  have h1μt : 0 < 1 - tildeMu - t := sub_pos.mpr ht1
  have hnum : 0 < (1 - tildeMu) * (t + tildeMu) := mul_pos h1μ htμ
  have hden : 0 < (1 - tildeMu - t) * tildeMu := mul_pos h1μt hμ0
  have harg : 0 < ((1 - tildeMu) * (t + tildeMu)) / ((1 - tildeMu - t) * tildeMu) :=
    div_pos hnum hden
  have hexp_opt : Real.exp (hoeffdingOptTilt t tildeMu) =
      ((1 - tildeMu) * (t + tildeMu)) / ((1 - tildeMu - t) * tildeMu) := by
    rw [hoeffdingOptTilt_def, Real.exp_log harg]
  have hfac : 1 - tildeMu + tildeMu * Real.exp (hoeffdingOptTilt t tildeMu) =
      (1 - tildeMu) / (1 - tildeMu - t) := by
    rw [hexp_opt]
    field_simp [hμ0.ne', h1μt.ne']
    ring
  rw [hfac, ← Real.exp_log (div_pos h1μ h1μt), ← Real.exp_add]
  congr 1
  rw [hoeffdingOptTilt_def, hoeffdingG_def,
    show tildeMu + t = t + tildeMu from add_comm _ _,
    Real.log_div hnum.ne' hden.ne', Real.log_mul h1μ.ne' htμ.ne',
    Real.log_mul h1μt.ne' hμ0.ne', Real.log_div h1μ.ne' h1μt.ne',
    Real.log_div htμ.ne' hμ0.ne', Real.log_div h1μt.ne' h1μ.ne']
  field_simp [ht0.ne']
  ring

/-! ### Derivative of `hoeffdingG` and the monotonicity proof chain -/

/-- Exact derivative of `s ↦ hoeffdingG s μ̃` at `t` for `0 < μ̃ < 1` and `0 < t < 1 - μ̃`. -/
theorem hasDerivAt_hoeffdingG {t tildeMu : ℝ} (hμ0 : 0 < tildeMu) (hμ1 : tildeMu < 1)
    (ht0 : 0 < t) (ht1 : t < 1 - tildeMu) :
    HasDerivAt (fun s ↦ hoeffdingG s tildeMu)
      ((hoeffdingH (t / (1 - tildeMu)) - hoeffdingH (t / (tildeMu + t))) / t ^ 2) t := by
  have h1μ : 0 < 1 - tildeMu := sub_pos.mpr hμ1
  have htμ : 0 < tildeMu + t := by linarith
  have h1μt : 0 < 1 - tildeMu - t := sub_pos.mpr ht1
  have hA : HasDerivAt (fun s ↦ (s + tildeMu) / s ^ 2)
      ((1 * t ^ 2 - (t + tildeMu) * (2 * t)) / (t ^ 2) ^ 2) t :=
    (by simpa using (hasDerivAt_id' t).fun_add (hasDerivAt_const t tildeMu) :
      HasDerivAt (fun s ↦ s + tildeMu) 1 t).fun_div
      (by simpa using hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0.ne')
  have hL1 : HasDerivAt (fun s ↦ Real.log ((tildeMu + s) / tildeMu)) (tildeMu + t)⁻¹ t := by
    have hl1 : HasDerivAt (fun s ↦ (tildeMu + s) / tildeMu) (1 / tildeMu) t := by
      convert ((hasDerivAt_const t tildeMu).fun_add (hasDerivAt_id' t)).div_const tildeMu using 1
      ring
    convert hl1.log (div_pos htμ hμ0).ne' using 1
    field_simp [hμ0.ne', htμ.ne']
  have hB : HasDerivAt (fun s ↦ (1 - tildeMu - s) / s ^ 2)
      ((-1 * t ^ 2 - (1 - tildeMu - t) * (2 * t)) / (t ^ 2) ^ 2) t :=
    (by simpa using (hasDerivAt_const t (1 - tildeMu)).fun_sub (hasDerivAt_id' t) :
      HasDerivAt (fun s ↦ 1 - tildeMu - s) (-1) t).fun_div
      (by simpa using hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0.ne')
  have hL2 : HasDerivAt (fun s ↦ Real.log ((1 - tildeMu - s) / (1 - tildeMu)))
      (-(1 - tildeMu - t)⁻¹) t := by
    have hl2 : HasDerivAt (fun s ↦ (1 - tildeMu - s) / (1 - tildeMu)) (-(1 - tildeMu)⁻¹) t := by
      convert ((hasDerivAt_const t (1 - tildeMu)).fun_sub (hasDerivAt_id' t)).div_const
        (1 - tildeMu) using 1
      ring
    convert hl2.log (div_pos h1μt h1μ).ne' using 1
    field_simp [h1μ.ne', h1μt.ne']
  have hG : (fun s ↦ hoeffdingG s tildeMu) = fun s ↦
      ((s + tildeMu) / s ^ 2) * Real.log ((tildeMu + s) / tildeMu) +
        ((1 - tildeMu - s) / s ^ 2) * Real.log ((1 - tildeMu - s) / (1 - tildeMu)) := by
    ext s
    exact hoeffdingG_def s tildeMu
  rw [hG]
  convert (hA.fun_mul hL1).fun_add (hB.fun_mul hL2) using 1
  rw [hoeffdingH_def, hoeffdingH_def]
  have harg1 : 1 - t / (1 - tildeMu) = (1 - tildeMu - t) / (1 - tildeMu) := by
    field_simp [h1μ.ne']
  have harg2 : 1 - t / (tildeMu + t) = ((tildeMu + t) / tildeMu)⁻¹ := by
    field_simp [hμ0.ne', htμ.ne']
    ring
  rw [harg1, harg2, Real.log_inv]
  set L1 : ℝ := Real.log ((tildeMu + t) / tildeMu)
  set L2 : ℝ := Real.log ((1 - tildeMu - t) / (1 - tildeMu))
  field_simp [ht0.ne', h1μ.ne', htμ.ne', h1μt.ne']
  ring

/-- Derivative identity: `t ^ 2 * deriv (fun s ↦ hoeffdingG s μ̃) t =
hoeffdingH (t / (1 - μ̃)) - hoeffdingH (t / (μ̃ + t))`. -/
theorem sq_mul_deriv_hoeffdingG_eq {t tildeMu : ℝ} (hμ0 : 0 < tildeMu) (hμ1 : tildeMu < 1)
    (ht0 : 0 < t) (ht1 : t < 1 - tildeMu) :
    t ^ 2 * deriv (fun s ↦ hoeffdingG s tildeMu) t =
      hoeffdingH (t / (1 - tildeMu)) - hoeffdingH (t / (tildeMu + t)) := by
  rw [(hasDerivAt_hoeffdingG hμ0 hμ1 ht0 ht1).deriv]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 ht0.ne')

/-- Power-series expansion of `hoeffdingH x - 2` for `0 < x < 1`, obtained by combining
`hoeffdingH x = (2 * x⁻¹ - 1) * (-log (1 - x))` with the Taylor series of `-log (1 - x)`. -/
theorem hasSum_hoeffdingH {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ (2 / ((n + 3 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) * x ^ (n + 2))
      (hoeffdingH x - 2) := by
  have habs : |x| < 1 := by
    rw [abs_of_pos hx0]
    exact hx1
  have hlog : HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - x)) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hmul : HasSum (fun n : ℕ ↦ (2 * x⁻¹) * (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
      ((2 * x⁻¹) * (-Real.log (1 - x))) :=
    hlog.mul_left (2 * x⁻¹)
  have hshift2 : HasSum
      (fun n : ℕ ↦ (2 * x⁻¹) * (x ^ (n + 2 + 1) / ((n + 2 + 1 : ℕ) : ℝ)))
      ((2 * x⁻¹) * (-Real.log (1 - x)) -
        ∑ i ∈ Finset.range 2, (2 * x⁻¹) * (x ^ (i + 1) / ((i + 1 : ℕ) : ℝ))) :=
    (hasSum_nat_add_iff' 2).mpr hmul
  have hshift1 : HasSum
      (fun n : ℕ ↦ x ^ (n + 1 + 1) / ((n + 1 + 1 : ℕ) : ℝ))
      (-Real.log (1 - x) - ∑ i ∈ Finset.range 1, x ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) :=
    (hasSum_nat_add_iff' 1).mpr hlog
  convert hshift2.sub hshift1 using 1
  · ext n
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn3 : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow : x ^ (n + 2 + 1) = x * x ^ (n + 2) := by rw [pow_succ']
    rw [show n + 1 + 1 = n + 2 by omega, hpow]
    field_simp [hx0.ne', hn2, hn3]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one, hoeffdingH_def]
    simp only [Nat.cast_one, Nat.cast_add, zero_add, pow_one, div_one]
    field_simp [hx0.ne']
    ring

/-- The auxiliary function `hoeffdingH` is strictly increasing on `(0, 1)`, as every coefficient in
its power-series expansion `hasSum_hoeffdingH` is strictly positive. -/
theorem strictMonoOn_hoeffdingH : StrictMonoOn hoeffdingH (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hsumx := hasSum_hoeffdingH hx.1 hx.2
  have hsumy := hasSum_hoeffdingH hy.1 hy.2
  have hcoeff : ∀ n : ℕ, 0 < 2 / ((n + 3 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
    intro n
    have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hn3 : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
    rw [sub_pos, div_lt_div_iff₀ hn2 hn3]
    push_cast
    linarith
  have hle : ∀ n : ℕ,
      (2 / ((n + 3 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) * x ^ (n + 2) ≤
        (2 / ((n + 3 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) * y ^ (n + 2) := fun n ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy.le _) (hcoeff n).le
  have hlt0 :
      (2 / ((0 + 3 : ℕ) : ℝ) - 1 / ((0 + 2 : ℕ) : ℝ)) * x ^ (0 + 2) <
        (2 / ((0 + 3 : ℕ) : ℝ) - 1 / ((0 + 2 : ℕ) : ℝ)) * y ^ (0 + 2) :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1.le (by norm_num)) (hcoeff 0)
  have htsum :
      (∑' n : ℕ, (2 / ((n + 3 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) * x ^ (n + 2)) <
        ∑' n : ℕ, (2 / ((n + 3 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) * y ^ (n + 2) :=
    Summable.tsum_lt_tsum hle hlt0 hsumx.summable hsumy.summable
  rw [hsumx.tsum_eq, hsumy.tsum_eq] at htsum
  linarith

/-- For `0 < μ̃ < 1` and `0 < t < 1 - μ̃`, the derivative of `s ↦ hoeffdingG s μ̃` at `t` is
strictly positive if and only if `1 - 2 * μ̃ < t`. -/
theorem deriv_hoeffdingG_pos_iff {t tildeMu : ℝ} (hμ0 : 0 < tildeMu) (hμ1 : tildeMu < 1)
    (ht0 : 0 < t) (ht1 : t < 1 - tildeMu) :
    0 < deriv (fun s ↦ hoeffdingG s tildeMu) t ↔ 1 - 2 * tildeMu < t := by
  have h1μ : 0 < 1 - tildeMu := sub_pos.mpr hμ1
  have htμ : 0 < tildeMu + t := by linarith
  have ha : t / (1 - tildeMu) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos ht0 h1μ, (div_lt_one h1μ).mpr ht1⟩
  have hb : t / (tildeMu + t) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos ht0 htμ, (div_lt_one htμ).mpr (by linarith)⟩
  have hsq : 0 < t ^ 2 := sq_pos_of_pos ht0
  calc
    0 < deriv (fun s ↦ hoeffdingG s tildeMu) t
        ↔ 0 < t ^ 2 * deriv (fun s ↦ hoeffdingG s tildeMu) t := (mul_pos_iff_of_pos_left hsq).symm
    _ ↔ hoeffdingH (t / (tildeMu + t)) < hoeffdingH (t / (1 - tildeMu)) := by
      rw [sq_mul_deriv_hoeffdingG_eq hμ0 hμ1 ht0 ht1, sub_pos]
    _ ↔ t / (tildeMu + t) < t / (1 - tildeMu) := strictMonoOn_hoeffdingH.lt_iff_lt hb ha
    _ ↔ 1 - tildeMu < tildeMu + t := by
      rw [div_lt_div_iff₀ htμ h1μ]
      exact mul_lt_mul_iff_right₀ ht0
    _ ↔ 1 - 2 * tildeMu < t := by constructor <;> intro h <;> linarith

/-- For `0 < μ̃ < 1` and `0 < t < 1 - μ̃`, the derivative of `s ↦ hoeffdingG s μ̃` at `t` is
strictly negative if and only if `t < 1 - 2 * μ̃`. -/
theorem deriv_hoeffdingG_neg_iff {t tildeMu : ℝ} (hμ0 : 0 < tildeMu) (hμ1 : tildeMu < 1)
    (ht0 : 0 < t) (ht1 : t < 1 - tildeMu) :
    deriv (fun s ↦ hoeffdingG s tildeMu) t < 0 ↔ t < 1 - 2 * tildeMu := by
  have h1μ : 0 < 1 - tildeMu := sub_pos.mpr hμ1
  have htμ : 0 < tildeMu + t := by linarith
  have ha : t / (1 - tildeMu) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos ht0 h1μ, (div_lt_one h1μ).mpr ht1⟩
  have hb : t / (tildeMu + t) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos ht0 htμ, (div_lt_one htμ).mpr (by linarith)⟩
  have hsq : 0 < t ^ 2 := sq_pos_of_pos ht0
  calc
    deriv (fun s ↦ hoeffdingG s tildeMu) t < 0
        ↔ t ^ 2 * deriv (fun s ↦ hoeffdingG s tildeMu) t < 0 := by
      simpa using (mul_lt_mul_iff_right₀ hsq
        (b := deriv (fun s ↦ hoeffdingG s tildeMu) t) (c := 0)).symm
    _ ↔ hoeffdingH (t / (1 - tildeMu)) < hoeffdingH (t / (tildeMu + t)) := by
      rw [sq_mul_deriv_hoeffdingG_eq hμ0 hμ1 ht0 ht1, sub_neg]
    _ ↔ t / (1 - tildeMu) < t / (tildeMu + t) := strictMonoOn_hoeffdingH.lt_iff_lt ha hb
    _ ↔ tildeMu + t < 1 - tildeMu := by
      rw [div_lt_div_iff₀ h1μ htμ]
      exact mul_lt_mul_iff_right₀ ht0
    _ ↔ t < 1 - 2 * tildeMu := by constructor <;> intro h <;> linarith

/-- Evaluation of `hoeffdingG` at the interior stationary point `t = 1 - 2 * μ̃` for
`0 < μ̃ < 1 / 2`, matching `hoeffdingLowerEnvelope μ̃`. -/
theorem hoeffdingG_at_one_sub_two_mul {tildeMu : ℝ} (hμ0 : 0 < tildeMu)
    (hμ_half : tildeMu < 1 / 2) :
    hoeffdingG (1 - 2 * tildeMu) tildeMu = hoeffdingLowerEnvelope tildeMu := by
  have ht0 : 0 < 1 - 2 * tildeMu := by linarith
  have h1μ : 0 < 1 - tildeMu := by linarith
  rw [hoeffdingG_def, hoeffdingLowerEnvelope_def, ite_eq_left_iff.mpr (fun h ↦ (h hμ_half).elim)]
  have hlog : Real.log ((1 - tildeMu - (1 - 2 * tildeMu)) / (1 - tildeMu)) =
      -Real.log ((1 - tildeMu) / tildeMu) := by
    have heq : (1 - tildeMu - (1 - 2 * tildeMu)) / (1 - tildeMu) =
        ((1 - tildeMu) / tildeMu)⁻¹ := by
      field_simp [hμ0.ne', h1μ.ne']
      ring
    rw [heq, Real.log_inv]
  rw [hlog, show tildeMu + (1 - 2 * tildeMu) = 1 - tildeMu by ring,
    show (1 - 2 * tildeMu) + tildeMu = 1 - tildeMu by ring,
    show 1 - tildeMu - (1 - 2 * tildeMu) = tildeMu by ring]
  set L : ℝ := Real.log ((1 - tildeMu) / tildeMu)
  calc
    (1 - tildeMu) / (1 - 2 * tildeMu) ^ 2 * L + tildeMu / (1 - 2 * tildeMu) ^ 2 * (-L)
        = ((1 - 2 * tildeMu) / (1 - 2 * tildeMu) ^ 2) * L := by ring
    _ = (1 / (1 - 2 * tildeMu)) * L := by
      congr 1
      rw [sq, ← div_div, div_self ht0.ne']

/-- Right-hand boundary limit of `t ↦ hoeffdingG t μ̃` as `t → 0⁺` for `0 < μ̃ < 1`, equal to
`1 / (2 * μ̃ * (1 - μ̃))`. -/
theorem tendsto_hoeffdingG_nhdsWithin_zero {tildeMu : ℝ} (hμ0 : 0 < tildeMu) (hμ1 : tildeMu < 1) :
    Filter.Tendsto (fun t ↦ hoeffdingG t tildeMu) (𝓝[>] 0)
      (𝓝 (1 / (2 * tildeMu * (1 - tildeMu)))) := by
  have h1μ : 0 < 1 - tildeMu := sub_pos.mpr hμ1
  let F : ℝ → ℝ := fun s ↦
    (s + tildeMu) * Real.log ((tildeMu + s) / tildeMu) +
      (1 - tildeMu - s) * Real.log ((1 - tildeMu - s) / (1 - tildeMu))
  let F' : ℝ → ℝ := fun s ↦
    Real.log ((tildeMu + s) / tildeMu) - Real.log ((1 - tildeMu - s) / (1 - tildeMu))
  let F'' : ℝ → ℝ := fun s ↦ (tildeMu + s)⁻¹ + (1 - tildeMu - s)⁻¹
  have hlog1 : ∀ s ∈ Set.Ico (0 : ℝ) (1 - tildeMu),
      HasDerivAt (fun u ↦ Real.log ((tildeMu + u) / tildeMu)) (tildeMu + s)⁻¹ s := by
    intro s hs
    have hμs : 0 < tildeMu + s := by linarith [hs.1]
    have hl : HasDerivAt (fun u ↦ (tildeMu + u) / tildeMu) (1 / tildeMu) s := by
      convert ((hasDerivAt_const s tildeMu).fun_add (hasDerivAt_id' s)).div_const tildeMu using 1
      ring
    convert hl.log (div_pos hμs hμ0).ne' using 1
    field_simp [hμ0.ne', hμs.ne']
  have hlog2 : ∀ s ∈ Set.Ico (0 : ℝ) (1 - tildeMu),
      HasDerivAt (fun u ↦ Real.log ((1 - tildeMu - u) / (1 - tildeMu)))
        (-(1 - tildeMu - s)⁻¹) s := by
    intro s hs
    have h1μs : 0 < 1 - tildeMu - s := sub_pos.mpr hs.2
    have hl : HasDerivAt (fun u ↦ (1 - tildeMu - u) / (1 - tildeMu)) (-(1 - tildeMu)⁻¹) s := by
      convert ((hasDerivAt_const s (1 - tildeMu)).fun_sub (hasDerivAt_id' s)).div_const
        (1 - tildeMu) using 1
      ring
    convert hl.log (div_pos h1μs h1μ).ne' using 1
    field_simp [h1μ.ne', h1μs.ne']
  have hF_deriv : ∀ s ∈ Set.Ico (0 : ℝ) (1 - tildeMu), HasDerivAt F (F' s) s := by
    intro s hs
    have hμs : 0 < tildeMu + s := by linarith [hs.1]
    have h1μs : 0 < 1 - tildeMu - s := sub_pos.mpr hs.2
    have hl1 : HasDerivAt (fun u ↦ u + tildeMu) 1 s := by
      simpa using (hasDerivAt_id' s).fun_add (hasDerivAt_const s tildeMu)
    have hl2 : HasDerivAt (fun u ↦ 1 - tildeMu - u) (-1) s := by
      simpa using (hasDerivAt_const s (1 - tildeMu)).fun_sub (hasDerivAt_id' s)
    convert (hl1.fun_mul (hlog1 s hs)).fun_add (hl2.fun_mul (hlog2 s hs)) using 1
    dsimp only [F']
    field_simp [hμs.ne', h1μs.ne']
    ring
  have hF'_deriv : ∀ s ∈ Set.Ico (0 : ℝ) (1 - tildeMu), HasDerivAt F' (F'' s) s := fun s hs ↦ by
    simpa only [sub_neg_eq_add] using (hlog1 s hs).fun_sub (hlog2 s hs)
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [zero_add, add_zero, sub_zero, div_self hμ0.ne', div_self h1μ.ne']
    simp
  have hF'0 : F' 0 = 0 := by
    dsimp only [F']
    rw [add_zero, sub_zero, div_self hμ0.ne', div_self h1μ.ne']
    simp
  have hlim2 : Filter.Tendsto (fun s ↦ F'' s / (2 : ℝ)) (𝓝[>] 0)
      (𝓝 (1 / (2 * tildeMu * (1 - tildeMu)))) := by
    have hcont : ContinuousAt (fun s ↦ F'' s / (2 : ℝ)) 0 :=
      (((continuousAt_const.add continuousAt_id).inv₀ (by simpa using hμ0.ne')).add
        ((continuousAt_const.sub continuousAt_id).inv₀ (by simpa using h1μ.ne'))).div_const 2
    have hval : F'' 0 / (2 : ℝ) = 1 / (2 * tildeMu * (1 - tildeMu)) := by
      dsimp only [F'']
      rw [add_zero, sub_zero]
      field_simp [hμ0.ne', h1μ.ne']
      ring
    rw [← hval]
    exact hcont.continuousWithinAt.tendsto
  have hlim1 : Filter.Tendsto (fun s ↦ F' s / (2 * s)) (𝓝[>] 0)
      (𝓝 (1 / (2 * tildeMu * (1 - tildeMu)))) :=
    HasDerivAt.lhopital_zero_right_on_Ico h1μ
      (fun s hs ↦ hF'_deriv s ⟨hs.1.le, hs.2⟩)
      (fun s _ ↦ by simpa using (hasDerivAt_id' s).const_mul (2 : ℝ))
      (fun s hs ↦ (hF'_deriv s hs).continuousAt.continuousWithinAt)
      (continuousOn_const.mul continuousOn_id) (fun _ _ ↦ by norm_num) hF'0 (by ring) hlim2
  have hlim0 : Filter.Tendsto (fun s ↦ F s / s ^ 2) (𝓝[>] 0)
      (𝓝 (1 / (2 * tildeMu * (1 - tildeMu)))) :=
    HasDerivAt.lhopital_zero_right_on_Ico h1μ
      (fun s hs ↦ hF_deriv s ⟨hs.1.le, hs.2⟩)
      (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
      (fun s hs ↦ (hF_deriv s hs).continuousAt.continuousWithinAt)
      (continuousOn_id.pow 2) (fun s hs ↦ mul_ne_zero (by norm_num) hs.1.ne') hF0 (by ring) hlim1
  refine hlim0.congr fun s ↦ ?_
  dsimp only [F]
  rw [hoeffdingG_def]
  ring

/-- Lower-envelope minimization bound `hoeffdingLowerEnvelope μ̃ ≤ hoeffdingG t μ̃` for all
`0 < μ̃ < 1` and `0 < t < 1 - μ̃`. -/
theorem hoeffdingLowerEnvelope_le_hoeffdingG {t tildeMu : ℝ} (hμ0 : 0 < tildeMu)
    (hμ1 : tildeMu < 1) (ht0 : 0 < t) (ht1 : t < 1 - tildeMu) :
    hoeffdingLowerEnvelope tildeMu ≤ hoeffdingG t tildeMu := by
  by_cases hμ_half : tildeMu < 1 / 2
  · rw [← hoeffdingG_at_one_sub_two_mul hμ0 hμ_half]
    set t₀ : ℝ := 1 - 2 * tildeMu
    have ht₀0 : 0 < t₀ := by dsimp only [t₀]; linarith
    have ht₀1 : t₀ < 1 - tildeMu := by dsimp only [t₀]; linarith
    rcases le_total t t₀ with hle | hge
    · exact (antitoneOn_of_deriv_nonpos (convex_Icc t t₀)
        (fun s hs ↦ (hasDerivAt_hoeffdingG hμ0 hμ1 (lt_of_lt_of_le ht0 hs.1)
          (lt_of_le_of_lt hs.2 ht₀1)).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hasDerivAt_hoeffdingG hμ0 hμ1 (lt_of_lt_of_le ht0 (interior_subset hs).1)
          (lt_of_le_of_lt (interior_subset hs).2 ht₀1)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (deriv_hoeffdingG_neg_iff hμ0 hμ1 (ht0.trans hs.1)
            (hs.2.trans ht₀1)).mpr hs.2 |>.le)
        (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
    · exact (monotoneOn_of_deriv_nonneg (convex_Icc t₀ t)
        (fun s hs ↦ (hasDerivAt_hoeffdingG hμ0 hμ1 (lt_of_lt_of_le ht₀0 hs.1)
          (lt_of_le_of_lt hs.2 ht1)).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hasDerivAt_hoeffdingG hμ0 hμ1 (lt_of_lt_of_le ht₀0 (interior_subset hs).1)
          (lt_of_le_of_lt (interior_subset hs).2 ht1)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (deriv_hoeffdingG_pos_iff hμ0 hμ1 (ht₀0.trans hs.1)
            (hs.2.trans ht1)).mpr hs.1 |>.le)
        (Set.left_mem_Icc.mpr hge) (Set.right_mem_Icc.mpr hge) hge
  · rw [hoeffdingLowerEnvelope_def, ite_eq_right_iff.mpr (fun h ↦ (hμ_half h).elim)]
    have hmono : MonotoneOn (fun s ↦ hoeffdingG s tildeMu) (Set.Ioo 0 (1 - tildeMu)) :=
      monotoneOn_of_deriv_nonneg (convex_Ioo 0 (1 - tildeMu))
        (fun s hs ↦ (hasDerivAt_hoeffdingG hμ0 hμ1 hs.1 hs.2).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hasDerivAt_hoeffdingG hμ0 hμ1 (interior_subset hs).1
          (interior_subset hs).2).differentiableAt.differentiableWithinAt)
        fun s hs ↦ (deriv_hoeffdingG_pos_iff hμ0 hμ1 (interior_subset hs).1
          (interior_subset hs).2).mpr (by linarith [(interior_subset hs).1]) |>.le
    refine le_of_tendsto (tendsto_hoeffdingG_nhdsWithin_zero hμ0 hμ1) ?_
    exact Filter.eventually_of_mem (Ioo_mem_nhdsGT ht0) fun s hs ↦
      hmono ⟨hs.1, hs.2.trans ht1⟩ ⟨ht0, ht1⟩ hs.2.le

/-- Global lower bound `2 ≤ hoeffdingLowerEnvelope μ̃` for all `0 < μ̃ < 1`. -/
theorem two_le_hoeffdingLowerEnvelope {tildeMu : ℝ} (hμ0 : 0 < tildeMu) (hμ1 : tildeMu < 1) :
    2 ≤ hoeffdingLowerEnvelope tildeMu := by
  rw [hoeffdingLowerEnvelope_def]
  split_ifs with hhalf
  · have ht0 : 0 < 1 - 2 * tildeMu := by linarith
    let φ : ℝ → ℝ := fun u ↦ Real.log ((1 - u) / u) - 2 * (1 - 2 * u)
    have hφ_deriv : ∀ u ∈ Set.Icc tildeMu (1 / 2 : ℝ),
        HasDerivAt φ (-(1 - 2 * u) ^ 2 / (u * (1 - u))) u := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hμ0 hu.1
      have h1u : 0 < 1 - u := by linarith [hu.2]
      have hq : HasDerivAt (fun v ↦ (1 - v) / v) (-1 / u ^ 2) u := by
        convert (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_div
          (hasDerivAt_id' u) hu0.ne') using 1
        ring
      have hlog : HasDerivAt (fun v ↦ Real.log ((1 - v) / v)) (-(1 / (u * (1 - u)))) u := by
        convert hq.log (div_pos h1u hu0).ne' using 1
        field_simp [hu0.ne', h1u.ne']
      have hlin : HasDerivAt (fun v ↦ 2 * (1 - 2 * v)) (-4) u := by
        convert (((hasDerivAt_const u (1 : ℝ)).fun_sub
          ((hasDerivAt_id' u).const_mul (2 : ℝ))).const_mul (2 : ℝ)) using 1
        ring
      convert hlog.fun_sub hlin using 1
      field_simp [hu0.ne', h1u.ne']
      ring
    have hanti : AntitoneOn φ (Set.Icc tildeMu (1 / 2 : ℝ)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc tildeMu (1 / 2 : ℝ))
        (fun u hu ↦ (hφ_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hφ_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          have hmem := interior_subset hu
          rw [(hφ_deriv u hmem).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (mul_pos (lt_of_lt_of_le hμ0 hmem.1) (by linarith [hmem.2])).le
    have hφ_half : φ (1 / 2) = 0 := by dsimp only [φ]; norm_num
    have hφ_nonneg : 0 ≤ φ tildeMu := by
      rw [← hφ_half]
      exact hanti (Set.left_mem_Icc.mpr hhalf.le) (Set.right_mem_Icc.mpr hhalf.le) hhalf.le
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ ht0).mpr (by dsimp only [φ] at hφ_nonneg; linarith)
  · have hden : 0 < 2 * tildeMu * (1 - tildeMu) := by nlinarith [sub_pos.mpr hμ1]
    exact (le_div_iff₀ hden).mpr (by nlinarith [sq_nonneg (2 * tildeMu - 1)])

/-- Lower bound `2 ≤ hoeffdingG t μ̃` for all `0 < μ̃ < 1` and `0 < t < 1 - μ̃`, obtained directly
from `2 ≤ hoeffdingLowerEnvelope μ̃ ≤ hoeffdingG t μ̃`. -/
theorem two_le_hoeffdingG {t tildeMu : ℝ} (hμ0 : 0 < tildeMu) (hμ1 : tildeMu < 1)
    (ht0 : 0 < t) (ht1 : t < 1 - tildeMu) : 2 ≤ hoeffdingG t tildeMu :=
  (two_le_hoeffdingLowerEnvelope hμ0 hμ1).trans
    (hoeffdingLowerEnvelope_le_hoeffdingG hμ0 hμ1 ht0 ht1)

/-- Existence of a positive tilt witnessing the quadratic Hoeffding exponential bound: for
`0 < μ̃ < 1` and `0 < t < 1 - μ̃`, there exists `h > 0` (namely `hoeffdingOptTilt t μ̃`)
satisfying `exp (-μ̃ * h - t * h) * (1 - μ̃ + μ̃ * exp h) ≤ exp (-2 * t ^ 2)`. -/
theorem exists_pos_hoeffding_simpleBound {tildeMu t : ℝ} (hμ0 : 0 < tildeMu) (hμ1 : tildeMu < 1)
    (ht0 : 0 < t) (ht1 : t < 1 - tildeMu) :
    ∃ h > 0, Real.exp (-tildeMu * h - t * h) * (1 - tildeMu + tildeMu * Real.exp h) ≤
      Real.exp (-2 * t ^ 2) := by
  refine ⟨hoeffdingOptTilt t tildeMu, hoeffdingOptTilt_pos hμ0 hμ1 ht0 ht1, ?_⟩
  rw [hoeffding_tilt_eval_at_opt hμ0 hμ1 ht0 ht1]
  exact Real.exp_le_exp.mpr
    (by nlinarith [two_le_hoeffdingG hμ0 hμ1 ht0 ht1, sq_nonneg t])

end Papers.arxiv_2603_10190
