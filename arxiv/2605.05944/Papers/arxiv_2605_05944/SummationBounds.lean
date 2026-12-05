module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zimeng Wang, Alp Yurtsever, "Universal
   Adaptive Proximal Gradient Methods via Gradient Mapping Accumulation", arXiv:2605.05944 (v1),
   https://arxiv.org/abs/2605.05944v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.IntervalJensen.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Positivity

/-!
# Auxiliary Inequalities, Lagged Summation Bounds, and Probabilistic Estimates

This module formalizes the scalar inequality solvers, lagged AdaGrad summation bounds, Abel
summation inequality, squared Markov bound, concave Jensen inequalities for `√·`, `log`, and
`√(log ·)`, expectation Cauchy–Schwarz inequality, and explicit asymptotic comparison estimates
used throughout Wang and Yurtsever (`arXiv:2605.05944v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_05944.lemma_quadratic`, `Papers.arxiv_2605_05944.lemma_log`,
  `Papers.arxiv_2605_05944.lemma_sqrt_log`, `Papers.arxiv_2605_05944.lemma_summation_sqrt`,
  `Papers.arxiv_2605_05944.lemma_summation_log`: elementary inequality solvers and lagged
  cumulative summation bounds.
* `Papers.arxiv_2605_05944.sum_mul_sub_le_of_monotone`,
  `Papers.arxiv_2605_05944.prob_sq_le_div_sq_of_nonneg`,
  `Papers.arxiv_2605_05944.integral_sqrt_le_sqrt_integral`,
  `Papers.arxiv_2605_05944.integral_log_le_log_integral`,
  `Papers.arxiv_2605_05944.integral_sqrt_log_le_sqrt_log_integral`,
  `Papers.arxiv_2605_05944.integral_mul_le_sqrt_mul_sqrt`: Abel summation, squared Markov,
  Jensen, and expectation Cauchy–Schwarz inequalities.
* `Papers.arxiv_2605_05944.one_add_le_exp_mul_one_add_mul_log`,
  `Papers.arxiv_2605_05944.affine_mul_log_le_const_mul`,
  `Papers.arxiv_2605_05944.mul_sqrt_log_one_add_mul_log_le`,
  `Papers.arxiv_2605_05944.one_add_mul_log_sq_le`,
  `Papers.arxiv_2605_05944.sqrt_log_affine_le_const_mul`: explicit closed-form rate comparison
  helpers.

## Source correspondence

Read against `main.tex` (`arXiv:2605.05944v1`):

* `\label{lem:quadratic}` (`main.tex:255-257`): `lemma_quadratic`.
* `\label{lem:log}` (`main.tex:259-275`): `lemma_log`.
* `\label{lem:sqrt-log}` (`main.tex:277-290`): `lemma_sqrt_log`.
* `\label{lem:summation}`, `\label{eq:log-bound}` (`main.tex:293-338`):
  `lemma_summation_sqrt`, `lemma_summation_log`.
* `\label{eq:markov}` (`main.tex:675-682`): `prob_sq_le_div_sq_of_nonneg`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_05944

/-! ### Scalar Inequality Solvers and Lagged AdaGrad Summation Bounds -/

section AuxiliaryLemmas

private lemma sqrt_add_le_add_sqrt_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  have hnn : 0 ≤ Real.sqrt u + Real.sqrt v := by positivity
  have hsq : (Real.sqrt (u + v)) ^ 2 ≤ (Real.sqrt u + Real.sqrt v) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]
  exact le_of_sq_le_sq hsq hnn

/-- Quadratic inequality bound: if `x^2 ≤ a * x + b`, then `x^2 ≤ a^2 + 2 * b`. -/
theorem lemma_quadratic {a b x : ℝ} (h : x ^ 2 ≤ a * x + b) : x ^ 2 ≤ a ^ 2 + 2 * b := by
  nlinarith [sq_nonneg (x - a)]

/-- Logarithmic fixed-point inequality bound: for `a, x > 0` and `b ∈ ℝ`, if
`x ≤ a * log x + b`, then `x ≤ 2 * a * log (2 * a) - 2 * a + 2 * b`. -/
theorem lemma_log {a b x : ℝ} (ha : 0 < a) (hx : 0 < x) (h : x ≤ a * Real.log x + b) :
    x ≤ 2 * a * Real.log (2 * a) - 2 * a + 2 * b := by
  have h2a : 0 < 2 * a := by positivity
  have hlog : Real.log (x / (2 * a)) ≤ x / (2 * a) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx h2a)
  rw [Real.log_div hx.ne' h2a.ne'] at hlog
  have hmul : a * Real.log x ≤ x / 2 + a * Real.log (2 * a) - a := by
    have h1 := mul_le_mul_of_nonneg_left hlog ha.le
    have h2 : a * (x / (2 * a) - 1) = x / 2 - a := by field_simp [ha.ne']
    linarith
  linarith

/-- Square-root-logarithmic fixed-point inequality bound: for `a, x > 0` and `b ∈ ℝ`, if
`x ≤ a * √(log x) + b`, then `x ≤ 2 * a * √(log (a^2 + 1)) + 2 * b + 1`. -/
theorem lemma_sqrt_log {a b x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (h : x ≤ a * Real.sqrt (Real.log x) + b) :
    x ≤ 2 * a * Real.sqrt (Real.log (a ^ 2 + 1)) + 2 * b + 1 := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hlog : Real.log (x / a ^ 2) ≤ x / a ^ 2 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx ha2)
  rw [Real.log_div hx.ne' ha2.ne'] at hlog
  have hlog_le : Real.log x ≤ x / a ^ 2 + Real.log (a ^ 2 + 1) := by
    have hmono : Real.log (a ^ 2) ≤ Real.log (a ^ 2 + 1) :=
      Real.log_le_log ha2 (by linarith)
    linarith
  have hsqrt_le : Real.sqrt (Real.log x) ≤
      Real.sqrt (x / a ^ 2) + Real.sqrt (Real.log (a ^ 2 + 1)) := by
    calc Real.sqrt (Real.log x)
        ≤ Real.sqrt (x / a ^ 2 + Real.log (a ^ 2 + 1)) := Real.sqrt_le_sqrt hlog_le
      _ ≤ Real.sqrt (x / a ^ 2) + Real.sqrt (Real.log (a ^ 2 + 1)) :=
          sqrt_add_le_add_sqrt_of_nonneg (by positivity) (Real.log_nonneg (by nlinarith))
  have hterm : a * Real.sqrt (x / a ^ 2) = Real.sqrt x := by
    rw [Real.sqrt_div hx.le, Real.sqrt_sq ha.le]
    field_simp [ha.ne']
  have hquad_in : (Real.sqrt x) ^ 2 ≤
      1 * Real.sqrt x + (a * Real.sqrt (Real.log (a ^ 2 + 1)) + b) := by
    rw [Real.sq_sqrt hx.le, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le ha.le
    rw [mul_add, hterm] at hmul
    linarith
  have hquad := lemma_quadratic hquad_in
  rw [Real.sq_sqrt hx.le] at hquad
  linarith

/-- Lower and upper telescoping bounds for lagged square-root AdaGrad sums
`∑_{k=0}^{t-1} a_k / √(A_k)` where `A_k = A₀ + ∑_{i < k} a_i`, `A₀ > 0`, `a_k ≥ 0`, and
`a_k ≤ C * A_k`. -/
theorem lemma_summation_sqrt {a : ℕ → ℝ} {A₀ C : ℝ} (hA₀ : 0 < A₀)
    (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, a k ≤ C * (A₀ + ∑ i ∈ range k, a i)) (t : ℕ) :
    2 * (Real.sqrt (A₀ + ∑ i ∈ range t, a i) - Real.sqrt A₀) ≤
      ∑ k ∈ range t, a k / Real.sqrt (A₀ + ∑ i ∈ range k, a i) ∧
    ∑ k ∈ range t, a k / Real.sqrt (A₀ + ∑ i ∈ range k, a i) ≤
      (1 + Real.sqrt (1 + C)) * (Real.sqrt (A₀ + ∑ i ∈ range t, a i) - Real.sqrt A₀) := by
  let A : ℕ → ℝ := fun k ↦ A₀ + ∑ i ∈ range k, a i
  have hA_pos : ∀ k, 0 < A k := fun k ↦ add_pos_of_pos_of_nonneg hA₀ (sum_nonneg fun i _ ↦ ha i)
  have hA_succ : ∀ k, A (k + 1) = A k + a k := fun k ↦ by
    simp only [A, sum_range_succ]; ring
  have hA_le : ∀ k, A k ≤ A (k + 1) := fun k ↦ by rw [hA_succ]; linarith [ha k]
  have hterm : ∀ k,
      2 * (Real.sqrt (A (k + 1)) - Real.sqrt (A k)) ≤ a k / Real.sqrt (A k) ∧
      a k / Real.sqrt (A k) ≤
        (1 + Real.sqrt (1 + C)) * (Real.sqrt (A (k + 1)) - Real.sqrt (A k)) := by
    intro k
    have hAk : 0 < A k := hA_pos k
    have hAk1 : 0 < A (k + 1) := hA_pos (k + 1)
    have hsAk : 0 < Real.sqrt (A k) := Real.sqrt_pos.2 hAk
    have hdiff_nn : 0 ≤ Real.sqrt (A (k + 1)) - Real.sqrt (A k) :=
      sub_nonneg.2 (Real.sqrt_le_sqrt (hA_le k))
    have hid : a k / Real.sqrt (A k) =
        (1 + Real.sqrt (A (k + 1)) / Real.sqrt (A k)) *
          (Real.sqrt (A (k + 1)) - Real.sqrt (A k)) := by
      have ha_eq : a k = (Real.sqrt (A (k + 1)) + Real.sqrt (A k)) *
          (Real.sqrt (A (k + 1)) - Real.sqrt (A k)) := by
        have h1 : (Real.sqrt (A (k + 1)) + Real.sqrt (A k)) *
            (Real.sqrt (A (k + 1)) - Real.sqrt (A k)) = A (k + 1) - A k := by
          nlinarith [Real.sq_sqrt hAk1.le, Real.sq_sqrt hAk.le]
        rw [h1, hA_succ]; ring
      rw [ha_eq]
      field_simp [hsAk.ne']
      ring
    rw [hid]
    constructor
    · have hge : 1 ≤ Real.sqrt (A (k + 1)) / Real.sqrt (A k) :=
        (one_le_div hsAk).2 (Real.sqrt_le_sqrt (hA_le k))
      nlinarith
    · have hle : Real.sqrt (A (k + 1)) / Real.sqrt (A k) ≤ Real.sqrt (1 + C) := by
        rw [← Real.sqrt_div hAk1.le]
        apply Real.sqrt_le_sqrt
        rw [div_le_iff₀ hAk, hA_succ]
        linarith [hstep k]
      nlinarith
  have htel : ∑ k ∈ range t, (Real.sqrt (A (k + 1)) - Real.sqrt (A k)) =
      Real.sqrt (A t) - Real.sqrt (A 0) :=
    sum_range_sub (fun k ↦ Real.sqrt (A k)) t
  have hA0 : A 0 = A₀ := by simp [A]
  constructor
  · calc 2 * (Real.sqrt (A t) - Real.sqrt A₀)
        = ∑ k ∈ range t, 2 * (Real.sqrt (A (k + 1)) - Real.sqrt (A k)) := by
          rw [← mul_sum, htel, hA0]
      _ ≤ ∑ k ∈ range t, a k / Real.sqrt (A k) := sum_le_sum fun k _ ↦ (hterm k).1
  · calc ∑ k ∈ range t, a k / Real.sqrt (A k)
        ≤ ∑ k ∈ range t, (1 + Real.sqrt (1 + C)) * (Real.sqrt (A (k + 1)) - Real.sqrt (A k)) :=
          sum_le_sum fun k _ ↦ (hterm k).2
      _ = (1 + Real.sqrt (1 + C)) * (Real.sqrt (A t) - Real.sqrt A₀) := by
          rw [← mul_sum, htel, hA0]

/-- Logarithmic upper bound for lagged AdaGrad sums:
`∑_{k=0}^{t-1} a_k / A_k ≤ (1 + C) * log (A_t / A₀)`. -/
theorem lemma_summation_log {a : ℕ → ℝ} {A₀ C : ℝ} (hA₀ : 0 < A₀)
    (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, a k ≤ C * (A₀ + ∑ i ∈ range k, a i)) (t : ℕ) :
    ∑ k ∈ range t, a k / (A₀ + ∑ i ∈ range k, a i) ≤
      (1 + C) * Real.log ((A₀ + ∑ i ∈ range t, a i) / A₀) := by
  have hC : 0 ≤ C := by
    have h0 := hstep 0
    simp only [range_zero, sum_empty, add_zero] at h0
    exact nonneg_of_mul_nonneg_left ((ha 0).trans h0) hA₀
  let A : ℕ → ℝ := fun k ↦ A₀ + ∑ i ∈ range k, a i
  have hA_pos : ∀ k, 0 < A k := fun k ↦ add_pos_of_pos_of_nonneg hA₀ (sum_nonneg fun i _ ↦ ha i)
  have hA_succ : ∀ k, A (k + 1) = A k + a k := fun k ↦ by
    simp only [A, sum_range_succ]; ring
  have hterm : ∀ k, a k / A k ≤ (1 + C) * (Real.log (A (k + 1)) - Real.log (A k)) := by
    intro k
    have hAk : 0 < A k := hA_pos k
    have hAk1 : 0 < A (k + 1) := hA_pos (k + 1)
    have h1 : a k / A k ≤ (1 + C) * (a k / A (k + 1)) := by
      have hAk1_le : A (k + 1) ≤ (1 + C) * A k := by rw [hA_succ]; linarith [hstep k]
      rw [mul_div_assoc', div_le_div_iff₀ hAk hAk1]
      nlinarith [ha k]
    have h2 : a k / A (k + 1) ≤ Real.log (A (k + 1)) - Real.log (A k) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hAk hAk1)
      rw [Real.log_div hAk.ne' hAk1.ne'] at hlog
      have hsub : 1 - A k / A (k + 1) = a k / A (k + 1) := by
        rw [sub_div' hAk1.ne', hA_succ]
        congr 1; ring
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have htel : ∑ k ∈ range t, (Real.log (A (k + 1)) - Real.log (A k)) =
      Real.log (A t) - Real.log (A 0) :=
    sum_range_sub (fun k ↦ Real.log (A k)) t
  have hA0 : A 0 = A₀ := by simp [A]
  calc ∑ k ∈ range t, a k / A k
      ≤ ∑ k ∈ range t, (1 + C) * (Real.log (A (k + 1)) - Real.log (A k)) :=
        sum_le_sum fun k _ ↦ hterm k
    _ = (1 + C) * (Real.log (A t) - Real.log A₀) := by rw [← mul_sum, htel, hA0]
    _ = (1 + C) * Real.log (A t / A₀) := by rw [Real.log_div (hA_pos t).ne' hA₀.ne']

end AuxiliaryLemmas

/-! ### Abel Summation, Markov, Jensen, Cauchy–Schwarz, and Rate Helpers -/

section AnalyticAndProbabilisticHelpers

/-- Abel summation upper bound: for a nondecreasing nonnegative sequence `w` and a bounded
sequence `d` with `d k ≤ M` for `k < t`, `0 ≤ d t`, and `0 ≤ M`,
`∑ k ∈ range t, w k * (d k - d (k + 1)) ≤ w t * M`. -/
theorem sum_mul_sub_le_of_monotone {w d : ℕ → ℝ} {M : ℝ} {t : ℕ}
    (hw_nn : ∀ k ≤ t, 0 ≤ w k) (hw_mono : ∀ k < t, w k ≤ w (k + 1))
    (hd_le : ∀ k < t, d k ≤ M) (hd_last : 0 ≤ d t) (hM : 0 ≤ M) :
    ∑ k ∈ range t, w k * (d k - d (k + 1)) ≤ w t * M := by
  cases t with
  | zero => simp [mul_nonneg (hw_nn 0 le_rfl) hM]
  | succ n =>
    rw [sum_range_succ]
    have haux : ∀ m ≤ n,
        ∑ k ∈ range m, w k * (d k - d (k + 1)) + w m * d m ≤ w m * M := by
      intro m hm
      induction m with
      | zero =>
        simp only [range_zero, sum_empty, zero_add]
        exact mul_le_mul_of_nonneg_left (hd_le 0 (by omega)) (hw_nn 0 (by omega))
      | succ j ihj =>
        rw [sum_range_succ]
        have hstep := ihj (by omega)
        have hdiff : 0 ≤ w (j + 1) - w j := sub_nonneg.2 (hw_mono j (by omega))
        have hdj1 : d (j + 1) ≤ M := hd_le (j + 1) (by omega)
        nlinarith
    have hmain := haux n le_rfl
    have hlast : 0 ≤ w n * d (n + 1) := mul_nonneg (hw_nn n (by omega)) hd_last
    have hwn_le : w n * M ≤ w (n + 1) * M :=
      mul_le_mul_of_nonneg_right (hw_mono n (by omega)) hM
    linarith

/-- Squared Markov inequality: for a nonnegative integrable random variable `X` on a probability
space and `ε > 0`, `1 - ε ≤ μ.real {ω | (X ω)^2 ≤ (∫ ω', X ω' ∂μ)^2 / ε^2}`. -/
theorem prob_sq_le_div_sq_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_nn : 0 ≤ᵐ[μ] X) (hX_int : Integrable X μ)
    {ε : ℝ} (hε : 0 < ε) :
    1 - ε ≤ μ.real {ω | (X ω) ^ 2 ≤ (∫ ω', X ω' ∂μ) ^ 2 / ε ^ 2} := by
  set E := ∫ ω', X ω' ∂μ
  have hE_nn : 0 ≤ E := integral_nonneg_of_ae hX_nn
  by_cases hE0 : E = 0
  · have hX0 : X =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hX_nn hX_int).1 hE0
    have hae : ∀ᵐ ω ∂μ, (X ω) ^ 2 ≤ E ^ 2 / ε ^ 2 := by
      filter_upwards [hX0] with ω hω
      simp [hω, hE0]
    have hcompl : μ {ω | (X ω) ^ 2 ≤ E ^ 2 / ε ^ 2}ᶜ = 0 := by
      rw [ae_iff] at hae; exact hae
    have hmeas_eq : μ {ω | (X ω) ^ 2 ≤ E ^ 2 / ε ^ 2} = 1 := by
      have h1 : (1 : ℝ≥0∞) ≤
          μ {ω | (X ω) ^ 2 ≤ E ^ 2 / ε ^ 2} + μ {ω | (X ω) ^ 2 ≤ E ^ 2 / ε ^ 2}ᶜ := by
        calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
          _ ≤ μ {ω | (X ω) ^ 2 ≤ E ^ 2 / ε ^ 2} + μ {ω | (X ω) ^ 2 ≤ E ^ 2 / ε ^ 2}ᶜ := by
              rw [← union_compl_self {ω | (X ω) ^ 2 ≤ E ^ 2 / ε ^ 2}]
              exact measure_union_le _ _
      rw [hcompl, add_zero] at h1
      exact le_antisymm prob_le_one h1
    have hreal : μ.real {ω | (X ω) ^ 2 ≤ E ^ 2 / ε ^ 2} = 1 := by
      simp [Measure.real, hmeas_eq]
    linarith
  · have hE_pos : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE0)
    set a := E / ε
    have ha_pos : 0 < a := div_pos hE_pos hε
    have hmarkov : a * μ.real {ω | a ≤ X ω} ≤ E :=
      mul_meas_ge_le_integral_of_nonneg hX_nn hX_int a
    have hprob_ge : μ.real {ω | a ≤ X ω} ≤ ε := by
      have h1 : E / ε * μ.real {ω | a ≤ X ω} ≤ E := hmarkov
      have h2 : μ.real {ω | a ≤ X ω} ≤ E / (E / ε) := (le_div_iff₀' ha_pos).2 h1
      have h3 : E / (E / ε) = ε := by field_simp [hE_pos.ne', hε.ne']
      rwa [h3] at h2
    have hsub : {ω | 0 ≤ X ω} ∩ {ω | a ≤ X ω}ᶜ ⊆ {ω | (X ω) ^ 2 ≤ E ^ 2 / ε ^ 2} := by
      intro ω ⟨h0, hlt⟩
      simp only [mem_compl_iff, mem_ofPred_eq, not_le] at h0 hlt ⊢
      have hsq : (X ω) ^ 2 ≤ a ^ 2 := by nlinarith
      simpa [a, div_pow] using hsq
    have hX_nn_compl : μ {ω | 0 ≤ X ω}ᶜ = 0 := by
      have hae0 : ∀ᵐ ω ∂μ, 0 ≤ X ω := hX_nn
      rwa [ae_iff] at hae0
    have hle1 : μ.real {ω | a ≤ X ω}ᶜ ≤ μ.real {ω | (X ω) ^ 2 ≤ E ^ 2 / ε ^ 2} := by
      have h1 : μ {ω | a ≤ X ω}ᶜ ≤ μ {ω | (X ω) ^ 2 ≤ E ^ 2 / ε ^ 2} := by
        calc μ {ω | a ≤ X ω}ᶜ
            ≤ μ ({ω | 0 ≤ X ω} ∩ {ω | a ≤ X ω}ᶜ) + μ {ω | 0 ≤ X ω}ᶜ := by
              have hcov : {ω | a ≤ X ω}ᶜ ⊆
                  ({ω | 0 ≤ X ω} ∩ {ω | a ≤ X ω}ᶜ) ∪ {ω | 0 ≤ X ω}ᶜ := by
                intro ω hω
                by_cases h0 : 0 ≤ X ω
                · exact Or.inl ⟨h0, hω⟩
                · exact Or.inr h0
              exact (measure_mono hcov).trans (measure_union_le _ _)
          _ = μ ({ω | 0 ≤ X ω} ∩ {ω | a ≤ X ω}ᶜ) := by rw [hX_nn_compl, add_zero]
          _ ≤ μ {ω | (X ω) ^ 2 ≤ E ^ 2 / ε ^ 2} := measure_mono hsub
      exact ENNReal.toReal_mono (measure_ne_top μ _) h1
    have hcompl_add : 1 - μ.real {ω | a ≤ X ω} ≤ μ.real {ω | a ≤ X ω}ᶜ := by
      have hcov : (1 : ℝ≥0∞) ≤ μ {ω | a ≤ X ω} + μ {ω | a ≤ X ω}ᶜ := by
        calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
          _ ≤ μ {ω | a ≤ X ω} + μ {ω | a ≤ X ω}ᶜ := by
              rw [← union_compl_self {ω | a ≤ X ω}]
              exact measure_union_le _ _
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hcov
      rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at htr
      simp only [Measure.real]
      linarith
    linarith

/-- Jensen's inequality for `Real.sqrt` on a probability space. -/
theorem integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_nn : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hX_int : Integrable X μ) (hsqrt_int : Integrable (fun ω ↦ Real.sqrt (X ω)) μ) :
    ∫ ω, Real.sqrt (X ω) ∂μ ≤ Real.sqrt (∫ ω, X ω ∂μ) := by
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) Real.sqrt := by
    have h1 : ConcaveOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) :=
      Real.concaveOn_rpow (by norm_num) (by norm_num)
    refine ⟨h1.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simpa only [Real.sqrt_eq_rpow] using h1.2 hx hy ha hb hab
  exact PaperLib.ConcaveOn.le_map_integral_real hconc hX_nn hX_int hsqrt_int

/-- Jensen's inequality for `Real.log` on `[1, ∞)` on a probability space. -/
theorem integral_log_le_log_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_ge : ∀ᵐ ω ∂μ, 1 ≤ X ω)
    (hX_int : Integrable X μ) (hlog_int : Integrable (fun ω ↦ Real.log (X ω)) μ) :
    ∫ ω, Real.log (X ω) ∂μ ≤ Real.log (∫ ω, X ω ∂μ) := by
  have hmem : ∀ᵐ ω ∂μ, X ω ∈ Ioi (0 : ℝ) := by
    filter_upwards [hX_ge] with ω hω
    exact lt_of_lt_of_le zero_lt_one hω
  exact PaperLib.ConcaveOn.le_map_integral_real
    strictConcaveOn_log_Ioi.concaveOn hmem hX_int hlog_int

/-- Combined Jensen inequality for `u ↦ √(log u)` on `[1, ∞)`:
`∫ ω, √(log (X ω)) ∂μ ≤ √(log (∫ ω, X ω ∂μ))`. -/
theorem integral_sqrt_log_le_sqrt_log_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_ge : ∀ᵐ ω ∂μ, 1 ≤ X ω)
    (hX_int : Integrable X μ) (hlog_int : Integrable (fun ω ↦ Real.log (X ω)) μ)
    (hsqrt_log_int : Integrable (fun ω ↦ Real.sqrt (Real.log (X ω))) μ) :
    ∫ ω, Real.sqrt (Real.log (X ω)) ∂μ ≤ Real.sqrt (Real.log (∫ ω, X ω ∂μ)) := by
  have hlog_nn : ∀ᵐ ω ∂μ, 0 ≤ Real.log (X ω) := by
    filter_upwards [hX_ge] with ω hω
    exact Real.log_nonneg hω
  calc ∫ ω, Real.sqrt (Real.log (X ω)) ∂μ
      ≤ Real.sqrt (∫ ω, Real.log (X ω) ∂μ) :=
        integral_sqrt_le_sqrt_integral hlog_nn hlog_int hsqrt_log_int
    _ ≤ Real.sqrt (Real.log (∫ ω, X ω ∂μ)) :=
        Real.sqrt_le_sqrt (integral_log_le_log_integral hX_ge hX_int hlog_int)

/-- Cauchy–Schwarz inequality for expectations of nonnegative `L²` random variables:
`∫ ω, X ω * Y ω ∂μ ≤ √((∫ ω, (X ω)^2 ∂μ) * (∫ ω, (Y ω)^2 ∂μ))`. -/
theorem integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX_nn : 0 ≤ᵐ[μ] X) (hY_nn : 0 ≤ᵐ[μ] Y)
    (hX_L2 : MemLp X 2 μ) (hY_L2 : MemLp Y 2 μ) :
    ∫ ω, X ω * Y ω ∂μ ≤
      Real.sqrt ((∫ ω, (X ω) ^ 2 ∂μ) * (∫ ω, (Y ω) ^ 2 ∂μ)) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq hX_nn hY_nn
    (by simpa [h2] using hX_L2) (by simpa [h2] using hY_L2)
  have h1 : (∫ ω, X ω ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) = Real.sqrt (∫ ω, (X ω) ^ 2 ∂μ) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by norm_cast)
  have h2' : (∫ ω, Y ω ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) = Real.sqrt (∫ ω, (Y ω) ^ 2 ∂μ) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by norm_cast)
  rw [h1, h2', ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs
  exact hcs

/-- Elementary inequality `1 + R ≤ e * (1 + (1 + R) * log (1 + R))` for all `R ≥ 0`. -/
theorem one_add_le_exp_mul_one_add_mul_log {R : ℝ} (hR : 0 ≤ R) :
    1 + R ≤ Real.exp 1 * (1 + (1 + R) * Real.log (1 + R)) := by
  have hlog_nn : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have hexp_ge : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  by_cases h : 1 + R ≤ Real.exp 1
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + R) hlog_nn]
  · push Not at h
    have hlog_ge : 1 ≤ Real.log (1 + R) := by
      have := Real.log_le_log (Real.exp_pos 1) h.le
      rwa [Real.log_exp] at this
    nlinarith [mul_le_mul_of_nonneg_left hlog_ge (by linarith : 0 ≤ 1 + R)]

/-- Explicit constant comparison
`(A₀ + B₀ * R) * log (A₀ + B₀ * R) ≤ C * (1 + (1 + R) * log (1 + R))` for all `R ≥ 0`, with
`C` depending only on `(A₀, B₀)`. -/
theorem affine_mul_log_le_const_mul {A₀ B₀ R : ℝ} (hA₀ : 0 < A₀) (hB₀ : 0 ≤ B₀) (hR : 0 ≤ R) :
    (A₀ + B₀ * R) * Real.log (A₀ + B₀ * R) ≤
      (max (max A₀ B₀) 1 * (1 + Real.exp 1 * Real.log (max (max A₀ B₀) 1))) *
        (1 + (1 + R) * Real.log (1 + R)) := by
  set K := max (max A₀ B₀) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKA : A₀ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKB : B₀ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlogR : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have hsum_pos : 0 < A₀ + B₀ * R := by positivity
  have hsum_le : A₀ + B₀ * R ≤ K * (1 + R) := by nlinarith
  have hlog_le : Real.log (A₀ + B₀ * R) ≤ Real.log K + Real.log (1 + R) := by
    calc Real.log (A₀ + B₀ * R)
        ≤ Real.log (K * (1 + R)) := Real.log_le_log hsum_pos hsum_le
      _ = Real.log K + Real.log (1 + R) := Real.log_mul hK_pos.ne' (by linarith)
  have h1 : (A₀ + B₀ * R) * Real.log (A₀ + B₀ * R) ≤
      K * (1 + R) * (Real.log K + Real.log (1 + R)) := by
    by_cases hneg : Real.log (A₀ + B₀ * R) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos hsum_pos.le hneg).trans (by positivity)
    · push Not at hneg
      exact mul_le_mul hsum_le hlog_le hneg.le (by positivity)
  have h2 := one_add_le_exp_mul_one_add_mul_log hR
  nlinarith [mul_nonneg hK_pos.le hlogK]

/-- Explicit constant comparison for `R * √(log (C * (1 + (1 + R) * log (1 + R))))` against
`1 + (1 + R) * log (1 + R)` for all `R ≥ 0` and `C ≥ 1`. -/
theorem mul_sqrt_log_one_add_mul_log_le {C R : ℝ} (hC : 1 ≤ C) (hR : 0 ≤ R) :
    R * Real.sqrt (Real.log (C * (1 + (1 + R) * Real.log (1 + R)))) ≤
      (Real.exp 1 * (Real.sqrt (Real.log (2 * C)) + 1) + 1) *
        (1 + (1 + R) * Real.log (1 + R)) := by
  have hlogR : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have hinner_le : 1 + (1 + R) * Real.log (1 + R) ≤ 2 * (1 + R) ^ 2 := by
    have hlog_le : Real.log (1 + R) ≤ R := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + R)
      linarith
    nlinarith
  have hlog_bound : Real.log (C * (1 + (1 + R) * Real.log (1 + R))) ≤
      Real.log (2 * C) + 2 * Real.log (1 + R) := by
    have hpos1 : 0 < C * (1 + (1 + R) * Real.log (1 + R)) := by
      exact mul_pos (by linarith) (by nlinarith)
    calc Real.log (C * (1 + (1 + R) * Real.log (1 + R)))
        ≤ Real.log (C * (2 * (1 + R) ^ 2)) :=
          Real.log_le_log hpos1 (mul_le_mul_of_nonneg_left hinner_le (by linarith))
      _ = Real.log ((2 * C) * (1 + R) ^ 2) := by ring_nf
      _ = Real.log (2 * C) + Real.log ((1 + R) ^ 2) :=
          Real.log_mul (by positivity) (by positivity)
      _ = Real.log (2 * C) + 2 * Real.log (1 + R) := by rw [Real.log_pow]; ring
  have hlog2C : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have hsqrt_bound : Real.sqrt (Real.log (C * (1 + (1 + R) * Real.log (1 + R)))) ≤
      Real.sqrt (Real.log (2 * C)) + (1 + Real.log (1 + R)) := by
    have h1 := Real.sqrt_le_sqrt hlog_bound
    have h2 := sqrt_add_le_add_sqrt_of_nonneg hlog2C (by linarith : 0 ≤ 2 * Real.log (1 + R))
    have h3 : Real.sqrt (2 * Real.log (1 + R)) ≤ 1 + Real.log (1 + R) := by
      have hsq : (Real.sqrt (2 * Real.log (1 + R))) ^ 2 ≤ (1 + Real.log (1 + R)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]
        nlinarith [sq_nonneg (Real.log (1 + R))]
      exact le_of_sq_le_sq hsq (by linarith)
    linarith
  have hR_le : R ≤ Real.exp 1 * (1 + (1 + R) * Real.log (1 + R)) := by
    linarith [one_add_le_exp_mul_one_add_mul_log hR]
  have hRlog_le : R * Real.log (1 + R) ≤ 1 + (1 + R) * Real.log (1 + R) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsqrt_bound hR
  nlinarith [Real.sqrt_nonneg (Real.log (2 * C)), Real.one_le_exp zero_le_one]

/-- Squared rate comparison `(1 + (1 + R) * log (1 + R))^2 ≤ 6 * (1 + R^2) * (1 + (log (1 + R))^2)`
for all `R ∈ ℝ`. -/
theorem one_add_mul_log_sq_le (R : ℝ) :
    (1 + (1 + R) * Real.log (1 + R)) ^ 2 ≤
      6 * (1 + R ^ 2) * (1 + (Real.log (1 + R)) ^ 2) := by
  set u := Real.log (1 + R)
  have h1 : (1 + (1 + R) * u) ^ 2 ≤ 2 + 2 * ((1 + R) ^ 2 * u ^ 2) := by
    nlinarith [sq_nonneg (1 - (1 + R) * u)]
  have h2 : (1 + R) ^ 2 ≤ 2 * (1 + R ^ 2) := by nlinarith [sq_nonneg (1 - R)]
  have h3 : (1 + R) ^ 2 * u ^ 2 ≤ 2 * (1 + R ^ 2) * u ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (sq_nonneg u)
  nlinarith [sq_nonneg R, sq_nonneg u]

/-- Explicit constant comparison for `√(log (K * U + 1))` when `2 ≤ U` and `0 ≤ K`:
`√(log (K * U + 1)) ≤ (√(log (max K 1 + 1) / log 2) + 1) * √(log U)`. -/
theorem sqrt_log_affine_le_const_mul {K U : ℝ} (hK : 0 ≤ K) (hU : 2 ≤ U) :
    Real.sqrt (Real.log (K * U + 1)) ≤
      (Real.sqrt (Real.log (max K 1 + 1) / Real.log 2) + 1) * Real.sqrt (Real.log U) := by
  set M := max K 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hKM : K ≤ M := le_max_left _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogU_ge : Real.log 2 ≤ Real.log U := Real.log_le_log (by norm_num) hU
  have hlogU_pos : 0 < Real.log U := lt_of_lt_of_le hlog2_pos hlogU_ge
  have hprod : K * U + 1 ≤ (M + 1) * U := by nlinarith
  have hlog_le : Real.log (K * U + 1) ≤ Real.log (M + 1) + Real.log U := by
    calc Real.log (K * U + 1)
        ≤ Real.log ((M + 1) * U) := Real.log_le_log (by positivity) hprod
      _ = Real.log (M + 1) + Real.log U := Real.log_mul (by positivity) (by positivity)
  have hlogM1_nn : 0 ≤ Real.log (M + 1) := Real.log_nonneg (by linarith)
  have hratio : Real.log (M + 1) ≤ (Real.log (M + 1) / Real.log 2) * Real.log U := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    exact mul_le_mul_of_nonneg_left hlogU_ge hlogM1_nn
  have hsqrt1 : Real.sqrt (Real.log (K * U + 1)) ≤
      Real.sqrt (Real.log (M + 1)) + Real.sqrt (Real.log U) :=
    (Real.sqrt_le_sqrt hlog_le).trans (sqrt_add_le_add_sqrt_of_nonneg hlogM1_nn hlogU_pos.le)
  have hsqrt2 : Real.sqrt (Real.log (M + 1)) ≤
      Real.sqrt (Real.log (M + 1) / Real.log 2) * Real.sqrt (Real.log U) := by
    calc Real.sqrt (Real.log (M + 1))
        ≤ Real.sqrt ((Real.log (M + 1) / Real.log 2) * Real.log U) := Real.sqrt_le_sqrt hratio
      _ = Real.sqrt (Real.log (M + 1) / Real.log 2) * Real.sqrt (Real.log U) :=
          Real.sqrt_mul (div_nonneg hlogM1_nn hlog2_pos.le) _
  linarith

end AnalyticAndProbabilisticHelpers

end Papers.arxiv_2605_05944
