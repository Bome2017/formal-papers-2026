

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Robert W. Heath Jr., Aritra
   Mitra, "High-Probability Convergence of SGD via Batched Updates", arXiv:2609.12765,
   https://arxiv.org/abs/2609.12765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.NormSubgaussianVector.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2609_12765.Descent

/-!
# Small-Step-Size Counterexample for Non-Convex `Batched SGD`

Concrete one-dimensional quadratic counterexample showing that the literal step-size hypothesis
`α ≤ 1 / (2 * L)` in the non-convex `Batched SGD` convergence statement of Feng Zhu, Robert W.
Heath Jr., and Aritra Mitra, *High-Probability Convergence of SGD via Batched Updates*
(`arXiv:2609.12765v4`, `main_v4.tex`) fails under all standing
and local assumptions of the paper—even with `0 < α ≤ 1 / (2 * L)` and noiseless exact gradients—
whereas its proof explicitly selects `α = 1 / (2 * L)`.

## Main declarations

* **Concrete problem model**: `Optimization.rademacherStreamMeasure`,
  `Optimization.rademacherStreamMeasure_def`,
  `Optimization.instIsProbabilityMeasureRademacherStreamMeasure`,
  `Optimization.rademacherCoord`, `Optimization.rademacherCoord_def`,
  `Optimization.rademacherCoord_apply`, `Optimization.nonconvexQuadObj`,
  `Optimization.nonconvexQuadObj_def`, `Optimization.nonconvexQuadObj_apply`,
  `Optimization.exactGradOracle`, `Optimization.exactGradOracle_def`,
  `Optimization.exactGradOracle_apply`, `Optimization.smallStepsizeInit`,
  `Optimization.smallStepsizeInit_def`, `Optimization.smallStepsizeInit_apply`.
* **Counterexample and negation**:
  `Optimization.batchedSgd_nonconvex_small_stepsize_counterexample`,
  `Optimization.not_batchedSgd_nonconvex_le_stepsize`.

## Source correspondence

From `main_v4.tex` (`arXiv:2609.12765v4`):

* `\label{thm:nc}`, `\label{eqn:nonconvex_sgd}`, `\label{eqn:nc_int}`:
  `Optimization.batchedSgd_nonconvex_small_stepsize_counterexample`,
  `Optimization.not_batchedSgd_nonconvex_le_stepsize`.

## Formalization notes

* Theorem 2 (`arXiv:2609.12765v4`, lines 552–568): the statement asserts the bound
  under the inequality `α ≤ 1 / (2 * L)` for `K = √T`, whereas line 563 of the proof explicitly
  selects `α = 1 / (2 * L)` to replace `4 * r^{(0)} / (α * K)` by `8 * L * r^{(0)} / K`. For
  every fixed `c : ℝ`, taking `d = 1`, `f x = ‖x‖ ^ 2 / 2`, `g x _ = x`, `L = σ = 1`,
  `T = 100`, `K = H = 10`, `δ = 1 / 2`, `α = 1 / 1000`, `x₀ = 10 * (|c| + 1)` on an i.i.d.
  Rademacher process satisfies all standing and local assumptions while failing the stated bound
  with probability `1`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2609_12765.Optimization

/-! ### Concrete one-dimensional quadratic problem model -/

section CounterexampleModel

/-- Countable product of independent Rademacher laws on `ℕ → ℝ`. -/
def rademacherStreamMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)

/-- Defining formula for `Optimization.rademacherStreamMeasure`. -/
theorem rademacherStreamMeasure_def :
    rademacherStreamMeasure =
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) := rfl

/-- `Optimization.rademacherStreamMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRademacherStreamMeasure :
    IsProbabilityMeasure rademacherStreamMeasure := by
  rw [rademacherStreamMeasure_def]
  infer_instance

/-- Coordinate projection `ω ↦ ω t` on `ℕ → ℝ`. -/
def rademacherCoord (t : ℕ) (ω : ℕ → ℝ) : ℝ := ω t

/-- Defining formula for `Optimization.rademacherCoord`. -/
theorem rademacherCoord_def (t : ℕ) : rademacherCoord t = fun ω ↦ ω t := rfl

/-- Evaluation of `Optimization.rademacherCoord` at `t` and `ω`. -/
@[simp, grind =]
theorem rademacherCoord_apply (t : ℕ) (ω : ℕ → ℝ) : rademacherCoord t ω = ω t := rfl

/-- Smooth quadratic objective `x ↦ ‖x‖ ^ 2 / 2` on `EuclideanSpace ℝ (Fin 1)`. -/
def nonconvexQuadObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ := ‖x‖ ^ 2 / 2

/-- Defining formula for `Optimization.nonconvexQuadObj`. -/
theorem nonconvexQuadObj_def :
    nonconvexQuadObj = fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2 := rfl

/-- Evaluation of `Optimization.nonconvexQuadObj` at `x`. -/
@[simp, grind =]
theorem nonconvexQuadObj_apply (x : EuclideanSpace ℝ (Fin 1)) :
    nonconvexQuadObj x = ‖x‖ ^ 2 / 2 := rfl

/-- Exact-gradient deterministic oracle `g x _ = x` on `EuclideanSpace ℝ (Fin 1)`. -/
def exactGradOracle (x : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) : EuclideanSpace ℝ (Fin 1) := x

/-- Defining formula for `Optimization.exactGradOracle`. -/
theorem exactGradOracle_def :
    exactGradOracle = fun (x : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) ↦ x := rfl

/-- Evaluation of `Optimization.exactGradOracle` at `(x, ξ)`. -/
@[simp, grind =]
theorem exactGradOracle_apply (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) :
    exactGradOracle x ξ = x := rfl

/-- Initial iterate `WithLp.toLp 2 (fun _ : Fin 1 ↦ 10 * (|c| + 1))` parameterized by `c : ℝ`. -/
def smallStepsizeInit (c : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ 10 * (|c| + 1))

/-- Defining formula for `Optimization.smallStepsizeInit`. -/
theorem smallStepsizeInit_def (c : ℝ) :
    smallStepsizeInit c = WithLp.toLp 2 (fun _ : Fin 1 ↦ 10 * (|c| + 1)) := rfl

/-- Coordinate evaluation of `Optimization.smallStepsizeInit`. -/
@[simp, grind =]
theorem smallStepsizeInit_apply (c : ℝ) (i : Fin 1) :
    smallStepsizeInit c i = 10 * (|c| + 1) := rfl

end CounterexampleModel

/-! ### Verification of standing assumptions and trajectory formulas -/

section Helpers

private lemma measurable_rademacherCoord (t : ℕ) : Measurable (rademacherCoord t) := by
  rw [rademacherCoord_def]
  exact measurable_pi_apply t

private lemma iIndepFun_rademacherCoord :
    iIndepFun rademacherCoord rademacherStreamMeasure := by
  rw [rademacherStreamMeasure_def]
  have hfun : rademacherCoord = fun t (ω : ℕ → ℝ) ↦ (id : ℝ → ℝ) (ω t) := by
    ext t ω
    simp
  rw [hfun]
  exact iIndepFun_infinitePi (fun _ ↦ measurable_id)

private lemma identDistrib_rademacherCoord (t : ℕ) :
    IdentDistrib (rademacherCoord t) (rademacherCoord 0)
      rademacherStreamMeasure rademacherStreamMeasure := by
  refine ⟨(measurable_rademacherCoord t).aemeasurable,
    (measurable_rademacherCoord 0).aemeasurable, ?_⟩
  rw [rademacherStreamMeasure_def, rademacherCoord_def, rademacherCoord_def,
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

private lemma batchedRefinedGrad_exactGradOracle (x : EuclideanSpace ℝ (Fin 1))
    (k : ℕ) (ω : ℕ → ℝ) :
    batchedRefinedGrad exactGradOracle rademacherCoord 10 x k ω = x := by
  rw [batchedRefinedGrad_def]
  simp only [exactGradOracle_apply, sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ 10, smul_smul]
  norm_num

private lemma batchedSgdIter_exactGradOracle (x₀ : EuclideanSpace ℝ (Fin 1))
    (k : ℕ) (ω : ℕ → ℝ) :
    batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10 x₀ k ω =
      (999 / 1000 : ℝ) ^ k • x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [batchedSgdIter_succ, ih, batchedRefinedGrad_exactGradOracle]
    have hcoeff : ((999 / 1000 : ℝ) ^ k - (1 / 1000 : ℝ) * (999 / 1000 : ℝ) ^ k) =
        (999 / 1000 : ℝ) ^ (k + 1) := by
      rw [pow_succ]
      ring
    rw [smul_smul, ← sub_smul, hcoeff]

private lemma norm_sq_smallStepsizeInit (c : ℝ) :
    ‖smallStepsizeInit c‖ ^ 2 = 100 * (|c| + 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_one, smallStepsizeInit_apply, Real.norm_eq_abs, sq_abs]
  ring

private lemma log_four_hundred_lt_nine : Real.log 400 < 9 := by
  have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (400 : ℝ) < Real.exp 9 := by
    calc (400 : ℝ) < 2 ^ 9 := by norm_num
      _ ≤ (Real.exp 1) ^ 9 := by gcongr
      _ = Real.exp 9 := by
        rw [← Real.exp_nat_mul]
        norm_num
  calc Real.log 400 < Real.log (Real.exp 9) := Real.log_lt_log (by norm_num) hpow
    _ = 9 := Real.log_exp 9

private lemma avg_grad_sq_gt_rhs (c : ℝ) (ω : ℕ → ℝ) :
    8 * 1 * (nonconvexQuadObj (smallStepsizeInit c) - nonconvexQuadObj 0) / Real.sqrt 100 +
      8 * c ^ 2 * 1 ^ 2 / Real.sqrt 100 * Real.log (2 * (1 : ℝ) * 100 / (1 / 2)) <
      (10 : ℝ)⁻¹ * ∑ k : Fin 10,
        ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
          (smallStepsizeInit c) k ω)‖ ^ 2 := by
  have hsqrt : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hobj0 : nonconvexQuadObj 0 = 0 := by simp
  have hobjc : nonconvexQuadObj (smallStepsizeInit c) = 50 * (|c| + 1) ^ 2 := by
    rw [nonconvexQuadObj_apply, norm_sq_smallStepsizeInit]
    ring
  have hc_le : c ^ 2 ≤ (|c| + 1) ^ 2 := by
    nlinarith [abs_nonneg c, sq_abs c]
  have hpos_m : 0 < (|c| + 1) ^ 2 := by positivity
  have hrhs :
      8 * 1 * (nonconvexQuadObj (smallStepsizeInit c) - nonconvexQuadObj 0) / Real.sqrt 100 +
        8 * c ^ 2 * 1 ^ 2 / Real.sqrt 100 * Real.log (2 * (1 : ℝ) * 100 / (1 / 2)) ≤
        (236 / 5 : ℝ) * (|c| + 1) ^ 2 := by
    rw [hsqrt, hobj0, hobjc, show (2 * (1 : ℝ) * 100 / (1 / 2) : ℝ) = 400 by norm_num]
    have hlog := log_four_hundred_lt_nine
    have hc2_nn : 0 ≤ 8 * c ^ 2 * 1 ^ 2 / 10 := by positivity
    have hmul1 : 8 * c ^ 2 * 1 ^ 2 / 10 * Real.log 400 ≤ 8 * c ^ 2 * 1 ^ 2 / 10 * 9 :=
      mul_le_mul_of_nonneg_left hlog.le hc2_nn
    linarith
  have hterm : ∀ k : Fin 10,
      81 * (|c| + 1) ^ 2 ≤
        ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
          (smallStepsizeInit c) k ω)‖ ^ 2 := by
    intro k
    rw [id_eq, batchedSgdIter_exactGradOracle, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, norm_sq_smallStepsizeInit]
    have hk_le : (k : ℕ) ≤ 9 := Nat.le_of_lt_succ k.isLt
    have hpow_le : (999 / 1000 : ℝ) ^ 9 ≤ (999 / 1000 : ℝ) ^ (k : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le
    have hpow9 : (9 / 10 : ℝ) ≤ (999 / 1000 : ℝ) ^ 9 := by norm_num
    have hsq_le : (81 / 100 : ℝ) ≤ ((999 / 1000 : ℝ) ^ (k : ℕ)) ^ 2 := by
      have h9 : (9 / 10 : ℝ) ≤ (999 / 1000 : ℝ) ^ (k : ℕ) := hpow9.trans hpow_le
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hsq_le (by positivity : 0 ≤ 100 * (|c| + 1) ^ 2)
    linarith
  have hsum : ∑ k : Fin 10, (81 * (|c| + 1) ^ 2) ≤
      ∑ k : Fin 10,
        ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
          (smallStepsizeInit c) k ω)‖ ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ hterm k
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hlhs : 81 * (|c| + 1) ^ 2 ≤
      (10 : ℝ)⁻¹ * ∑ k : Fin 10,
        ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
          (smallStepsizeInit c) k ω)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ (10 : ℝ)⁻¹)
    linarith
  linarith

end Helpers

/-! ### Main counterexample and negation -/

section MainTheorems

/-- Concrete counterexample for every `c : ℝ`: on the 1-dimensional quadratic `f x = ‖x‖ ^ 2 / 2`
with exact gradient oracle `g x _ = x`, i.i.d. Rademacher process `rademacherCoord`, `L = σ = 1`,
`T = 100`, `K = H = 10`, `δ = 1 / 2`, `α = 1 / 1000`, and `x₀ = 10 * (|c| + 1)`, all smoothness,
minimality, i.i.d., unbiasedness, norm-sub-Gaussian, and step-size hypotheses hold, yet the
non-convex `Batched SGD` bound fails with probability `1` (the good event has probability
`0 < 1 - δ`). -/
theorem batchedSgd_nonconvex_small_stepsize_counterexample (c : ℝ) :
    TauCeti.HasLipschitzGrad 1 nonconvexQuadObj id ∧
      IsMinOn nonconvexQuadObj Set.univ 0 ∧
      Measurable (Function.uncurry exactGradOracle) ∧
      (∀ t, Measurable (rademacherCoord t)) ∧
      iIndepFun rademacherCoord rademacherStreamMeasure ∧
      (∀ t, IdentDistrib (rademacherCoord t) (rademacherCoord 0)
        rademacherStreamMeasure rademacherStreamMeasure) ∧
      (∀ x, ∫ ω, exactGradOracle x (rademacherCoord 0 ω) ∂rademacherStreamMeasure = id x) ∧
      (∀ x, HasNormSubgaussian
        (fun ω ↦ exactGradOracle x (rademacherCoord 0 ω) - id x) 1 rademacherStreamMeasure) ∧
      ((1 : ℕ) ≤ 1 ∧ (1 : ℕ) ≤ 10 ∧ (1 : ℕ) ≤ 10 ∧ (100 : ℕ) = 10 * 10 ∧
        (10 : ℝ) = Real.sqrt (100 : ℕ) ∧ (0 : ℝ) < 1 ∧
        (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
        (0 : ℝ) < 1 / 1000 ∧ (1 / 1000 : ℝ) ≤ 1 / (2 * 1)) ∧
      rademacherStreamMeasure.real {ω |
        (10 : ℝ)⁻¹ * ∑ k : Fin 10,
          ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
            (smallStepsizeInit c) k ω)‖ ^ 2 ≤
          8 * 1 * (nonconvexQuadObj (smallStepsizeInit c) - nonconvexQuadObj 0) / Real.sqrt 100 +
            8 * c ^ 2 * 1 ^ 2 / Real.sqrt 100 * Real.log (2 * (1 : ℝ) * 100 / (1 / 2))} = 0 ∧
      rademacherStreamMeasure.real {ω |
        (10 : ℝ)⁻¹ * ∑ k : Fin 10,
          ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
            (smallStepsizeInit c) k ω)‖ ^ 2 ≤
          8 * 1 * (nonconvexQuadObj (smallStepsizeInit c) - nonconvexQuadObj 0) / Real.sqrt 100 +
            8 * c ^ 2 * 1 ^ 2 / Real.sqrt 100 * Real.log (2 * (1 : ℝ) * 100 / (1 / 2))} <
        1 - 1 / 2 := by
  have hsmooth : TauCeti.HasLipschitzGrad 1 nonconvexQuadObj id := by
    rw [nonconvexQuadObj_def]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hmin : IsMinOn nonconvexQuadObj Set.univ 0 := by
    intro x _
    dsimp only [mem_ofPred_eq]
    rw [nonconvexQuadObj_apply, nonconvexQuadObj_apply, norm_zero, zero_pow two_ne_zero, zero_div]
    positivity
  have hg_meas : Measurable (Function.uncurry exactGradOracle) := by
    have heq : Function.uncurry exactGradOracle =
        (Prod.fst : EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1)) := by
      ext ⟨x, ξ⟩ i
      rfl
    rw [heq]
    exact measurable_fst
  have hunbiased :
      ∀ x, ∫ ω, exactGradOracle x (rademacherCoord 0 ω) ∂rademacherStreamMeasure = id x := by
    intro x
    simp
  have hnsg : ∀ x, HasNormSubgaussian
      (fun ω ↦ exactGradOracle x (rademacherCoord 0 ω) - id x) 1 rademacherStreamMeasure := by
    intro x
    have hzero : (fun ω : ℕ → ℝ ↦ exactGradOracle x (rademacherCoord 0 ω) - id x) = 0 := by
      ext ω
      simp
    rw [hzero]
    exact HasNormSubgaussian.zero one_pos
  have hempty : {ω : ℕ → ℝ |
      (10 : ℝ)⁻¹ * ∑ k : Fin 10,
        ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
          (smallStepsizeInit c) k ω)‖ ^ 2 ≤
        8 * 1 * (nonconvexQuadObj (smallStepsizeInit c) - nonconvexQuadObj 0) / Real.sqrt 100 +
          8 * c ^ 2 * 1 ^ 2 / Real.sqrt 100 * Real.log (2 * (1 : ℝ) * 100 / (1 / 2))} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact avg_grad_sq_gt_rhs c ω
  have hprob : rademacherStreamMeasure.real {ω |
      (10 : ℝ)⁻¹ * ∑ k : Fin 10,
        ‖id (batchedSgdIter exactGradOracle rademacherCoord (1 / 1000) 10
          (smallStepsizeInit c) k ω)‖ ^ 2 ≤
        8 * 1 * (nonconvexQuadObj (smallStepsizeInit c) - nonconvexQuadObj 0) / Real.sqrt 100 +
          8 * c ^ 2 * 1 ^ 2 / Real.sqrt 100 * Real.log (2 * (1 : ℝ) * 100 / (1 / 2))} = 0 := by
    rw [hempty, measureReal_empty]
  refine ⟨hsmooth, hmin, hg_meas, measurable_rademacherCoord, iIndepFun_rademacherCoord,
    identDistrib_rademacherCoord, hunbiased, hnsg, ?_, hprob, ?_⟩
  · refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    rw [show (100 : ℕ) = 10 ^ 2 by norm_num, Nat.cast_pow, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [hprob]
    norm_num

/-- Explicit refutation of the literal non-convex `Batched SGD` bound under `0 < α ≤ 1 / (2 * L)`:
there exists no universal constant `c : ℝ` for which the bound holds across all smooth objectives,
i.i.d. stochastic processes, unbiased norm-sub-Gaussian gradient oracles, and valid parameters with
`0 < α ≤ 1 / (2 * L)`. -/
theorem not_batchedSgd_nonconvex_le_stepsize :
    ¬ (∃ c : ℝ, ∀ (d T K H : ℕ) (Ω Ξ : Type) [MeasurableSpace Ω] [MeasurableSpace Ξ]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (g : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
      (ξ : ℕ → Ω → Ξ) (L σ δ α : ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin d)),
      1 ≤ d → 1 ≤ K → 1 ≤ H → T = K * H → (K : ℝ) = Real.sqrt T → 0 < L →
      TauCeti.HasLipschitzGrad L f gradF → IsMinOn f Set.univ xStar →
      Measurable (Function.uncurry g) → (∀ t, Measurable (ξ t)) →
      iIndepFun ξ P → (∀ t, IdentDistrib (ξ t) (ξ 0) P P) →
      (∀ x, ∫ ω, g x (ξ 0 ω) ∂P = gradF x) →
      (∀ x, ProbabilityTheory.HasNormSubgaussian (fun ω ↦ g x (ξ 0 ω) - gradF x) σ P) →
      0 < δ → δ < 1 → 0 < α → α ≤ 1 / (2 * L) →
      1 - δ ≤ P.real {ω | (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradF (batchedSgdIter g ξ α H x₀ k ω)‖ ^ 2 ≤
        8 * L * (f x₀ - f xStar) / Real.sqrt T +
        8 * c ^ 2 * σ ^ 2 / Real.sqrt T * Real.log (2 * (d : ℝ) * T / δ)}) := by
  rintro ⟨c, hc⟩
  rcases batchedSgd_nonconvex_small_stepsize_counterexample c with
    ⟨hsmooth, hmin, hg_meas, hξ_meas, hξ_indep, hξ_id, hunbiased, hnsg,
      ⟨hd, hK, hH, hT, hsqrt, hL, hδ0, hδ1, hα0, hαL⟩, _, hlt⟩
  have hge := hc 1 100 10 10 (ℕ → ℝ) ℝ rademacherStreamMeasure nonconvexQuadObj id
    exactGradOracle rademacherCoord 1 1 (1 / 2) (1 / 1000) (smallStepsizeInit c) 0
    hd hK hH hT hsqrt hL hsmooth hmin hg_meas hξ_meas hξ_indep hξ_id hunbiased hnsg
    hδ0 hδ1 hα0 hαL
  simp only [Nat.cast_one, Nat.cast_ofNat] at hge
  linarith

end MainTheorems

end Papers.arxiv_2609_12765.Optimization

end

end
