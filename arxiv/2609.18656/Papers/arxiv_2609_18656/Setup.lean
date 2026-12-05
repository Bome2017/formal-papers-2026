module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Zechao Li, Lijun Zhang,
"Revisiting Distributed Sign-Based Variance Reduction", arXiv:2609.18656 (v1),
https://arxiv.org/abs/2609.18656v1. Original paper copyright (c) 2026 Wei Jiang, Zechao Li, Lijun
Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2609_18656/README.md.
-/

public import PaperLib.Analysis.Convex.LpStrongConvex
public import PaperLib.Optimization.Compression.StochasticQuantization
public import PaperLib.Optimization.Compression.Unbiased
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Problem Formulation, Assumptions, and Sign-Alignment Geometry

This module formalizes the geometric definitions, sign-alignment inequalities, distributed
stochastic and finite-sum optimization objectives, mean-squared smoothness and relative-variance
compressor assumptions (using canonical `TauCeti.HasLipschitzGrad`, `Convex.lpNorm 1`,
`Optimization.unitCubeMeasure`, and `Optimization.IsUnbiasedCompressor`), the scaled stochastic
sign compressor, independent uniform output-index expectation, and non-degenerate noisy
intended-domain witnesses from Sections 1–3 and Appendix B of
*Revisiting Distributed Sign-Based Variance Reduction* (Wei Jiang, Zechao Li, Lijun Zhang,
`arXiv:2609.18656v1`).

## Main declarations

* `Papers.arxiv_2609_18656.signOne`, `Papers.arxiv_2609_18656.signVec`, `measurable_signVec`,
  `stronglyMeasurable_signVec`: coordinatewise sign operator
  $\mathrm{Sign}(v)_k = \mathrm{signOne}(v_k) \in \{-1, 1\}$ on `EuclideanSpace ℝ (Fin d)`.
* `l1Norm_sub_inner_signVec_eq`, `l1Norm_sub_inner_signVec_le_two_mul_l1Norm`,
  `l1Norm_sub_inner_signVec_le_two_mul_sqrt_norm`, `neg_inner_signVec_le_l1Norm`,
  `neg_inner_signVec_le_sqrt_norm`, `neg_two_mul_inner_eq`, `two_mul_inner_eq`:
  sign-alignment inequalities (Eq. (19) `\label{eq:alignment}`, Eq. (B.9)
  `\label{eq:unified-alignment}`) and Euclidean tracking alignment identity (Eq. (22)
  `\label{eq:l2-alignment}`).
* `distObj`, `distGrad`, `hasFDerivAt_distObj`, `hasLipschitzGrad_distObj`: distributed average
  objective (Eq. (1)) and smoothness preservation.
* `StochasticOracleProblem` (Assumption 1, Eqs. (3)–(5)),
  `StochasticOracleProblem.initGap`, `StochasticOracleProblem.hasLipschitzGrad_local`,
  `StochasticOracleProblem.hasLipschitzGrad_distObj`,
  `oracle_second_moment_le_of_variance_and_grad_bound` (Remark after Assumption 1).
* `scaledSignVec`, `scaledSignCoordProb`, `scaledSignProb`, `scaledSign_unbiased`,
  `scaledSign_variance_eq_of_ne_zero`, `scaledSign_variance_le`, and genuine
  `Optimization.IsUnbiasedCompressor` instantiation on `Optimization.unitCubeMeasure (Fin d)`:
  `scaledSignOp`, `isUnbiasedCompressor_scaledSignOp`, `stronglyMeasurable_uncurry_scaledSignOp`
  (Assumption 2, Eq. (6), and Eq. (8)).
* `fsWorkerObj`, `fsWorkerGrad`, `fsGlobalObj`, `fsGlobalGrad`, `FiniteSumProblem`
  (Assumption 3, Eq. (2) `\label{eq:fs-problem}`, Eq. (9)
  `\label{eq:fs-smooth}`).
* `uniformFinMeasure`, `uniformOutputExpectation`, `uniformOutputExpectation_eq_avg`:
  expectation $\mathbb{E}[\Phi(x_\tau)]$ at an independent uniform index
  $\tau \sim \mathrm{Unif}(\{1, \ldots, K\})$.
* `noisyStochasticOracleProblem`, `noisyStochasticOracleProblem_L_pos`,
  `noisyStochasticOracleProblem_H_pos`, `heterogeneousFiniteSumProblem`,
  `heterogeneousFiniteSumProblem_L_pos`, `heterogeneousFiniteSumProblem_heterogeneous`: genuine
  non-degenerate noisy and heterogeneous intended-domain witnesses.

## Source correspondence

* `notation.tex`: `signVec` (with canonical `Convex.lpNorm 1`
  and `‖WithLp.ofLp v‖`).
* `main_intro.tex`, Eq. (1), Eq. (2): `distObj`, `distGrad`, `fsWorkerObj`, `fsWorkerGrad`,
  `fsGlobalObj`,
  `fsGlobalGrad`.
* `main_setup.tex`, Assumptions 1–3 (`\label{ass:oracle}`,
  `\label{ass:compressor}` Eq. (6)), Eq. (8),
  Eq. (9): `StochasticOracleProblem`,
  `oracle_second_moment_le_of_variance_and_grad_bound`, `scaledSignOp`,
  `isUnbiasedCompressor_scaledSignOp`, `FiniteSumProblem`.
* `main_algorithm.tex`, Eq. (19), Eq. (22), and `appendix_general.tex`, Eq. (B.9):
  sign-alignment and $\ell_2$-alignment lemmas.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_18656

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Coordinatewise Sign Operator and Alignment Geometry -/

/-- Binary sign function taking values in $\{-1, 1\}$ ($+1$ for $r \ge 0$ and $-1$ for $r < 0$). -/
def signOne (r : ℝ) : ℝ :=
  if r < 0 then -1 else 1

/-- Defining formula for `signOne`. -/
theorem signOne_def (r : ℝ) : signOne r = if r < 0 then -1 else 1 := by
  rfl

/-- Every value of `signOne` has absolute value $1$. -/
@[simp, grind =]
theorem abs_signOne (r : ℝ) : |signOne r| = 1 := by
  rw [signOne_def]; split_ifs <;> norm_num

/-- Every value of `signOne` squares to $1$. -/
@[simp, grind =]
theorem signOne_sq (r : ℝ) : (signOne r) ^ 2 = 1 := by
  rw [signOne_def]; split_ifs <;> norm_num

/-- Standard $\ell_1$-to-$\ell_2$ norm comparison on `EuclideanSpace ℝ (Fin d)`:
$\|x\|_1 \le \sqrt{d}\,\|x\|_2$. -/
theorem lpNorm_one_le_sqrt_mul_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm 1 x ≤ Real.sqrt (d : ℝ) * ‖x‖ := by
  have h := Convex.lpNorm_le_card_rpow_mul (q₁ := (1 : ℝ)) (q₂ := (2 : ℝ))
    (by norm_num) (by norm_num) x
  have h1 : ENNReal.ofReal (1 : ℝ) = 1 := by simp
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by simp
  rw [h1, h2, Convex.lpNorm_two_eq] at h
  have hexp : (1 / (1 : ℝ) - 1 / (2 : ℝ)) = 1 / 2 := by norm_num
  rw [hexp, ← Real.sqrt_eq_rpow] at h
  exact h

/-- Continuity of the $\ell_1$ norm `Convex.lpNorm 1` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_lpNorm_one {d : ℕ} :
    Continuous (Convex.lpNorm 1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have heq : (Convex.lpNorm 1 : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun x ↦ ‖WithLp.toLp 1 x.ofLp‖ := funext (Convex.lpNorm_def 1)
  rw [heq]
  exact continuous_norm.comp
    ((PiLp.continuous_toLp 1 (fun _ : Fin d ↦ ℝ)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)))

/-- Coordinatewise sign vector $\mathrm{Sign}(v) \in \{-1, 1\}^d$ on `EuclideanSpace ℝ (Fin d)`,
using `signOne` ($+1$ for $v_k \ge 0$ and $-1$ for $v_k < 0$). -/
def signVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k ↦ signOne (v k))

/-- Defining formula for `signVec`. -/
theorem signVec_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    signVec v = (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k ↦ signOne (v k)) := by
  rfl

/-- Coordinate evaluation of `signVec v`. -/
@[simp, grind =]
theorem signVec_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    signVec v k = signOne (v k) := by
  simp [signVec]

/-- Every sign vector in $\mathbb{R}^d$ has squared Euclidean norm $d$:
$\|\mathrm{Sign}(v)\|_2^2 = d$. -/
@[simp, grind =]
theorem norm_signVec_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖signVec v‖ ^ 2 = (d : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

/-- Every sign vector in $\mathbb{R}^d$ has Euclidean norm $\sqrt{d}$:
$\|\mathrm{Sign}(v)\|_2 = \sqrt{d}$. -/
theorem norm_signVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖signVec v‖ = Real.sqrt (d : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg (signVec v)), norm_signVec_sq]

/-- `signOne : ℝ → ℝ` is Borel measurable. -/
theorem measurable_signOne : Measurable signOne := by
  have h : signOne = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else 1 := funext signOne_def
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

/-- The coordinatewise sign map `signVec` is Borel measurable on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_signVec {d : ℕ} : Measurable (signVec (d := d)) := by
  have heq : signVec (d := d) =
      (WithLp.equiv 2 (Fin d → ℝ)).symm ∘ fun v k ↦ signOne (v k) := by
    ext v k; simp [signVec]
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp ?_
  refine measurable_pi_iff.mpr fun k ↦ ?_
  exact measurable_signOne.comp ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable)

/-- The coordinatewise sign map `signVec` is strongly measurable. -/
theorem stronglyMeasurable_signVec {d : ℕ} : StronglyMeasurable (signVec (d := d)) :=
  measurable_signVec.stronglyMeasurable

/-- Exact coordinatewise sign-mismatch identity:
$|a| - a\,\mathrm{signOne}(b) = 2|a|\mathbf{1}\{\mathrm{signOne}(a) \ne \mathrm{signOne}(b)\}$. -/
theorem abs_sub_mul_signOne (a b : ℝ) :
    |a| - a * signOne b =
      2 * (if signOne a ≠ signOne b then |a| else 0) := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp [signOne_def, ha, hb, abs_of_neg ha]
  · simp [signOne_def, ha, hb, abs_of_neg ha]
    norm_num
    ring
  · have ha' : 0 ≤ a := not_lt.1 ha
    simp [signOne_def, ha, hb, abs_of_nonneg ha']
    norm_num
    ring
  · have ha' : 0 ≤ a := not_lt.1 ha
    simp [signOne_def, ha, hb, abs_of_nonneg ha']

/-- When `signOne a ≠ signOne b`, `a` and `b` lie on opposite sides of `0`, so
`|a| ≤ |a - b|`. -/
theorem abs_le_abs_sub_of_signOne_ne {a b : ℝ} (h : signOne a ≠ signOne b) :
    |a| ≤ |a - b| := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · exact absurd (by simp [signOne_def, ha, hb]) h
  · have hb' : 0 ≤ b := not_lt.1 hb
    rw [abs_of_neg ha, abs_of_neg (by linarith)]
    linarith
  · have ha' : 0 ≤ a := not_lt.1 ha
    rw [abs_of_nonneg ha', abs_of_nonneg (by linarith)]
    linarith
  · exact absurd (by simp [signOne_def, ha, hb]) h

/-- Coordinatewise sign-alignment inequality $|a| - a\,\mathrm{signOne}(b) \le 2|b - a|$. -/
theorem abs_sub_mul_signOne_le (a b : ℝ) :
    |a| - a * signOne b ≤ 2 * |b - a| := by
  rw [abs_sub_mul_signOne, abs_sub_comm b a]
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (abs_le_abs_sub_of_signOne_ne h) (by norm_num)
  · rw [mul_zero]
    exact mul_nonneg (by norm_num) (abs_nonneg (a - b))

/-- Exact vector sign-mismatch identity (Eq. (B.9), `\label{eq:unified-alignment}` equality):
$\|g\|_1 - \langle g, \mathrm{Sign}(z)\rangle =
2 \sum_{k=1}^d |g_k| \mathbf{1}\{\mathrm{Sign}(g_k) \ne \mathrm{Sign}(z_k)\}$. -/
theorem l1Norm_sub_inner_signVec_eq {d : ℕ} (g z : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm 1 g - ⟪g, signVec z⟫ =
      2 * ∑ k : Fin d, (if signOne (g k) ≠ signOne (z k) then |g k| else 0) := by
  rw [Convex.lpNorm_one_eq, PiLp.inner_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa [mul_comm] using abs_sub_mul_signOne (g k) (z k)

/-- Unified $\ell_1$ sign-alignment inequality (Eq. (B.9), `\label{eq:unified-alignment}` first
inequality): $\|g\|_1 - \langle g, \mathrm{Sign}(z)\rangle \le 2\|z - g\|_1$. -/
theorem l1Norm_sub_inner_signVec_le_two_mul_l1Norm {d : ℕ} (g z : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm 1 g - ⟪g, signVec z⟫ ≤ 2 * Convex.lpNorm 1 (z - g) := by
  rw [Convex.lpNorm_one_eq, PiLp.inner_apply, ← Finset.sum_sub_distrib,
    Convex.lpNorm_one_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcoord : |g k| - ⟪g k, (signVec z) k⟫ = |g k| - g k * signOne (z k) := by
    simp [mul_comm]
  rw [hcoord]
  simpa using abs_sub_mul_signOne_le (g k) (z k)

/-- Unified $\ell_1$-to-$\ell_2$ sign-alignment inequality (Eq. (B.9),
`\label{eq:unified-alignment}` second inequality):
$\|g\|_1 - \langle g, \mathrm{Sign}(z)\rangle \le 2\sqrt{d}\,\|z - g\|_2$. -/
theorem l1Norm_sub_inner_signVec_le_two_mul_sqrt_norm {d : ℕ} (g z : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm 1 g - ⟪g, signVec z⟫ ≤ 2 * Real.sqrt (d : ℝ) * ‖z - g‖ := by
  have h1 := l1Norm_sub_inner_signVec_le_two_mul_l1Norm g z
  have h2 := lpNorm_one_le_sqrt_mul_norm (z - g)
  linarith

/-- Sign-descent alignment bound in $\ell_1$ tracking error (Eq. (19)):
$-\langle g, \mathrm{Sign}(z)\rangle \le -\|g\|_1 + 2\|z - g\|_1$. -/
theorem neg_inner_signVec_le_l1Norm {d : ℕ} (g z : EuclideanSpace ℝ (Fin d)) :
    -⟪g, signVec z⟫ ≤ -Convex.lpNorm 1 g + 2 * Convex.lpNorm 1 (z - g) := by
  linarith [l1Norm_sub_inner_signVec_le_two_mul_l1Norm g z]

/-- Sign-descent alignment bound in $\ell_2$ tracking error (Eq. (19)):
$-\langle g, \mathrm{Sign}(z)\rangle \le -\|g\|_1 + 2\sqrt{d}\,\|z - g\|_2$. -/
theorem neg_inner_signVec_le_sqrt_norm {d : ℕ} (g z : EuclideanSpace ℝ (Fin d)) :
    -⟪g, signVec z⟫ ≤ -Convex.lpNorm 1 g + 2 * Real.sqrt (d : ℝ) * ‖z - g‖ := by
  linarith [l1Norm_sub_inner_signVec_le_two_mul_sqrt_norm g z]

/-- Euclidean tracking alignment identity (Eq. (22)):
$-2\langle g, z\rangle = -\|g\|_2^2 - \|z\|_2^2 + \|z - g\|_2^2$. -/
theorem neg_two_mul_inner_eq {d : ℕ} (g z : EuclideanSpace ℝ (Fin d)) :
    -2 * ⟪g, z⟫ = -‖g‖ ^ 2 - ‖z‖ ^ 2 + ‖z - g‖ ^ 2 := by
  have h := norm_sub_sq_real z g
  rw [real_inner_comm g z] at h
  linarith

/-- Positive form of the Euclidean tracking alignment identity (Eq. (22)): $2\langle g, z\rangle
= \|g\|_2^2 + \|z\|_2^2 - \|z - g\|_2^2$. -/
theorem two_mul_inner_eq {d : ℕ} (g z : EuclideanSpace ℝ (Fin d)) :
    2 * ⟪g, z⟫ = ‖g‖ ^ 2 + ‖z‖ ^ 2 - ‖z - g‖ ^ 2 := by
  linarith [neg_two_mul_inner_eq g z]

/-! ### Distributed Objective and Smoothness Averaging -/

/-- Distributed average objective $f(x) = \frac{1}{n}\sum_{j=1}^n f_j(x)$
(Eq. (1)). -/
def distObj {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, f j x

/-- Defining formula for `distObj`. -/
theorem distObj_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    distObj f = fun x ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, f j x := by
  rfl

/-- Pointwise evaluation of `distObj`. -/
@[simp, grind =]
theorem distObj_apply {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    distObj f x = (n : ℝ)⁻¹ * ∑ j : Fin n, f j x := by
  rfl

/-- Distributed average gradient $\nabla f(x) = \frac{1}{n}\sum_{j=1}^n \nabla f_j(x)$. -/
def distGrad {n d : ℕ}
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ j : Fin n, gradF j x

/-- Defining formula for `distGrad`. -/
theorem distGrad_def {n d : ℕ}
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    distGrad gradF = fun x ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, gradF j x := by
  rfl

/-- Pointwise evaluation of `distGrad`. -/
@[simp, grind =]
theorem distGrad_apply {n d : ℕ}
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    distGrad gradF x = (n : ℝ)⁻¹ • ∑ j : Fin n, gradF j x := by
  rfl

/-- Fréchet derivative of `distObj f` as the inner product with `distGrad gradF x`. -/
theorem hasFDerivAt_distObj {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ j : Fin n, HasFDerivAt (f j) (innerSL ℝ (gradF j x)) x) :
    HasFDerivAt (distObj f) (innerSL ℝ (distGrad gradF x)) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ j : Fin n, f j y)
      (∑ j : Fin n, innerSL ℝ (gradF j x)) x :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hf j
  have hsmul := hsum.const_smul (n : ℝ)⁻¹
  refine hsmul.congr_fderiv ?_
  rw [distGrad_apply, map_smul, map_sum]

/-- Averaging `L`-smooth worker objectives preserves `TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGrad_distObj {n d : ℕ} [NeZero n] {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ j : Fin n, TauCeti.HasLipschitzGrad L (f j) (gradF j)) :
    TauCeti.HasLipschitzGrad L (distObj f) (distGrad gradF) := by
  have j0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  refine ⟨(hf j0).nonneg, fun x ↦ hasFDerivAt_distObj fun j ↦ (hf j).hasFDerivAt x, fun x y ↦ ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [distGrad_apply, distGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hn.le)]
  have hsum : ‖∑ j : Fin n, (gradF j x - gradF j y)‖ ≤ (n : ℝ) * (L * ‖x - y‖) := by
    calc
      ‖∑ j : Fin n, (gradF j x - gradF j y)‖
        ≤ ∑ j : Fin n, ‖gradF j x - gradF j y‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, (L * ‖x - y‖) := Finset.sum_le_sum fun j _ ↦ (hf j).lipschitz x y
      _ = (n : ℝ) * (L * ‖x - y‖) := by simp
  calc
    (n : ℝ)⁻¹ * ‖∑ j : Fin n, (gradF j x - gradF j y)‖
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (L * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn.le)
    _ = L * ‖x - y‖ := inv_mul_cancel_left₀ hn.ne' _

/-! ### Probability-Space Second-Moment and Jensen Helpers -/

/-- On a probability space, every $L^2$ Euclidean random vector `h` satisfies
$\mathbb{E}\|h\|_2^2 = \mathbb{E}\|h - \mathbb{E}h\|_2^2 + \|\mathbb{E}h\|_2^2$. -/
theorem integral_norm_sq_eq_add_norm_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {h : Ω → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)}
    (hh : MemLp h 2 μ₀) (hm : ∫ ξ, h ξ ∂μ₀ = m) :
    ∫ ξ, ‖h ξ‖ ^ 2 ∂μ₀ = ∫ ξ, ‖h ξ - m‖ ^ 2 ∂μ₀ + ‖m‖ ^ 2 := by
  have hint : Integrable h μ₀ := hh.integrable one_le_two
  have hsq : Integrable (fun ξ ↦ ‖h ξ‖ ^ 2) μ₀ := hh.integrable_norm_pow' (p := 2)
  have hinner_int : Integrable (fun ξ ↦ ⟪m, h ξ⟫) μ₀ := (innerSL ℝ m).integrable_comp hint
  have hinner_eq : ∫ ξ, ⟪m, h ξ⟫ ∂μ₀ = ‖m‖ ^ 2 := by
    have hcomm := (innerSL ℝ m).integral_comp_comm hint
    simpa [hm, real_inner_self_eq_norm_sq] using hcomm
  have hpt : (fun ξ ↦ ‖h ξ - m‖ ^ 2) =
      fun ξ ↦ (‖h ξ‖ ^ 2 - 2 * ⟪m, h ξ⟫) + ‖m‖ ^ 2 := by
    ext ξ
    have hns := norm_sub_sq_real (h ξ) m
    rw [real_inner_comm m (h ξ)] at hns
    linarith
  have hint1 : Integrable (fun ξ ↦ ‖h ξ‖ ^ 2 - 2 * ⟪m, h ξ⟫) μ₀ :=
    hsq.sub (hinner_int.const_mul 2)
  have hint_sub : ∫ ξ, ‖h ξ - m‖ ^ 2 ∂μ₀ = (∫ ξ, ‖h ξ‖ ^ 2 ∂μ₀) - ‖m‖ ^ 2 := by
    rw [hpt, integral_add hint1 (integrable_const _), integral_sub hsq (hinner_int.const_mul 2),
      integral_const_mul, hinner_eq, integral_const]
    simp
    ring
  linarith

/-- On a probability space, $\|\mathbb{E}h\|_2^2 \le \mathbb{E}\|h\|_2^2$ for $h \in L^2$. -/
theorem norm_integral_sq_le_integral_norm_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {h : Ω → EuclideanSpace ℝ (Fin d)} (hh : MemLp h 2 μ₀) :
    ‖∫ ξ, h ξ ∂μ₀‖ ^ 2 ≤ ∫ ξ, ‖h ξ‖ ^ 2 ∂μ₀ := by
  have hdecomp := integral_norm_sq_eq_add_norm_sq hh rfl
  have hnonneg : 0 ≤ ∫ ξ, ‖h ξ - ∫ ω, h ω ∂μ₀‖ ^ 2 ∂μ₀ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-! ### Assumption 1: Distributed Stochastic Oracle Problem -/

/-- Assumption 1: distributed stochastic optimization problem with jointly
measurable unbiased first-order oracle (Eq. (3)), bounded second moment (Eq. (4)), and
mean-squared smoothness (Eq. (5)). -/
structure StochasticOracleProblem (n d : ℕ) (Ξ : Type*) [MeasurableSpace Ξ] where
  /-- Local sample distribution $\mathcal{D}_j$ on each worker $j \in \{1, \ldots, n\}$. -/
  μ : Fin n → Measure Ξ
  /-- Each worker sample distribution $\mu_j$ is a probability measure. -/
  prob : ∀ j : Fin n, IsProbabilityMeasure (μ j)
  /-- Local objective functions $f_j : \mathbb{R}^d \to \mathbb{R}$. -/
  f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Exact local gradients $\nabla f_j : \mathbb{R}^d \to \mathbb{R}^d$. -/
  gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Stochastic gradient oracle $g_j(x; \xi)$ for worker $j$. -/
  g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)
  /-- Uniform lower bound $f_* > -\infty$ of the global objective $f = \frac{1}{n}\sum_j f_j$. -/
  fStar : ℝ
  /-- Second-moment upper bound parameter $H \ge 0$. -/
  H : ℝ
  /-- Mean-squared smoothness parameter $L \ge 0$. -/
  L : ℝ
  /-- Nonnegativity of $H$. -/
  H_nonneg : 0 ≤ H
  /-- Nonnegativity of $L$. -/
  L_nonneg : 0 ≤ L
  /-- The global objective is bounded below by $f_*$: $f(x) \ge f_*$ for all $x$. -/
  lower_bound : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ distObj f x
  /-- Each local objective $f_j$ has Fréchet derivative given by inner product with `gradF j x`. -/
  hasFDerivAt_local :
    ∀ (j : Fin n) (x : EuclideanSpace ℝ (Fin d)), HasFDerivAt (f j) (innerSL ℝ (gradF j x)) x
  /-- Joint strong measurability of $(x, \xi) \mapsto g_j(x; \xi)$ on $\mathbb{R}^d \times \Xi$. -/
  measurable_g : ∀ j : Fin n, StronglyMeasurable (Function.uncurry (g j))
  /-- For every worker $j$ and point $x$, $g_j(x; \cdot) \in L^2(\mu_j)$. -/
  memLp_g : ∀ (j : Fin n) (x : EuclideanSpace ℝ (Fin d)), MemLp (g j x) 2 (μ j)
  /-- Oracle unbiasedness (Eq. (3)): $\mathbb{E}_\xi[g_j(x; \xi)] = \nabla f_j(x)$. -/
  unbiased : ∀ (j : Fin n) (x : EuclideanSpace ℝ (Fin d)), ∫ ξ, g j x ξ ∂(μ j) = gradF j x
  /-- Second-moment bound (Eq. (4)):
  $\mathbb{E}_\xi\|g_j(x; \xi)\|_2^2 \le H^2$. -/
  second_moment :
    ∀ (j : Fin n) (x : EuclideanSpace ℝ (Fin d)), ∫ ξ, ‖g j x ξ‖ ^ 2 ∂(μ j) ≤ H ^ 2
  /-- Mean-squared smoothness (Eq. (5)):
  $\mathbb{E}_\xi\|g_j(x; \xi) - g_j(y; \xi)\|_2^2 \le L^2\|x - y\|_2^2$. -/
  ms_smooth :
    ∀ (j : Fin n) (x y : EuclideanSpace ℝ (Fin d)),
      ∫ ξ, ‖g j x ξ - g j y ξ‖ ^ 2 ∂(μ j) ≤ L ^ 2 * ‖x - y‖ ^ 2

namespace StochasticOracleProblem

variable {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- Initial objective gap $\Delta_f = f(x_1) - f_*$ (`main_setup.tex`, line 5). -/
def initGap (P : StochasticOracleProblem n d Ξ) (x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  distObj P.f x₁ - P.fStar

/-- Defining formula for `StochasticOracleProblem.initGap`. -/
theorem initGap_def (P : StochasticOracleProblem n d Ξ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    P.initGap x₁ = distObj P.f x₁ - P.fStar := by
  rfl

/-- The initial objective gap $\Delta_f = f(x_1) - f_*$ is nonnegative. -/
theorem initGap_nonneg (P : StochasticOracleProblem n d Ξ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ P.initGap x₁ :=
  sub_nonneg.2 (P.lower_bound x₁)

/-- By unbiasedness, Jensen's inequality, and mean-squared smoothness (Eq. (5)), each local
gradient $\nabla f_j$ is $L$-Lipschitz. -/
theorem norm_grad_sub_le (P : StochasticOracleProblem n d Ξ) (j : Fin n)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖P.gradF j x - P.gradF j y‖ ≤ P.L * ‖x - y‖ := by
  have : IsProbabilityMeasure (P.μ j) := P.prob j
  have hdiff_lp : MemLp (fun ξ ↦ P.g j x ξ - P.g j y ξ) 2 (P.μ j) :=
    (P.memLp_g j x).sub (P.memLp_g j y)
  have hint_x : Integrable (P.g j x) (P.μ j) := (P.memLp_g j x).integrable one_le_two
  have hint_y : Integrable (P.g j y) (P.μ j) := (P.memLp_g j y).integrable one_le_two
  have hsub_eq : ∫ ξ, (P.g j x ξ - P.g j y ξ) ∂(P.μ j) = P.gradF j x - P.gradF j y := by
    rw [integral_sub hint_x hint_y, P.unbiased j x, P.unbiased j y]
  have hsq : ‖P.gradF j x - P.gradF j y‖ ^ 2 ≤ (P.L * ‖x - y‖) ^ 2 := by
    calc
      ‖P.gradF j x - P.gradF j y‖ ^ 2
        = ‖∫ ξ, (P.g j x ξ - P.g j y ξ) ∂(P.μ j)‖ ^ 2 := by rw [hsub_eq]
      _ ≤ ∫ ξ, ‖P.g j x ξ - P.g j y ξ‖ ^ 2 ∂(P.μ j) :=
        norm_integral_sq_le_integral_norm_sq hdiff_lp
      _ ≤ P.L ^ 2 * ‖x - y‖ ^ 2 := P.ms_smooth j x y
      _ = (P.L * ‖x - y‖) ^ 2 := by ring
  have hrhs_nonneg : 0 ≤ P.L * ‖x - y‖ := mul_nonneg P.L_nonneg (norm_nonneg _)
  nlinarith [norm_nonneg (P.gradF j x - P.gradF j y)]

/-- Each local objective $f_j$ in a `StochasticOracleProblem` is $L$-smooth
(`TauCeti.HasLipschitzGrad`). -/
theorem hasLipschitzGrad_local (P : StochasticOracleProblem n d Ξ) (j : Fin n) :
    TauCeti.HasLipschitzGrad P.L (P.f j) (P.gradF j) :=
  ⟨P.L_nonneg, P.hasFDerivAt_local j, P.norm_grad_sub_le j⟩

/-- The global objective $f = \frac{1}{n}\sum_{j=1}^n f_j$ in a `StochasticOracleProblem` is
$L$-smooth (`TauCeti.HasLipschitzGrad`). -/
theorem hasLipschitzGrad_distObj (P : StochasticOracleProblem n d Ξ) [NeZero n] :
    TauCeti.HasLipschitzGrad P.L (distObj P.f) (distGrad P.gradF) :=
  Papers.arxiv_2609_18656.hasLipschitzGrad_distObj P.hasLipschitzGrad_local

end StochasticOracleProblem

/-- Remark after Assumption 1 (`main_setup.tex`, lines 18–20): bounded oracle variance
$\mathbb{E}_\xi\|g(x; \xi) - \nabla f_j(x)\|_2^2 \le \sigma^2$ and $\|\nabla f_j(x)\|_2 \le G_2$
imply the second-moment bound (Eq. (4)) with
$H^2 = \sigma^2 + G_2^2$. -/
theorem oracle_second_moment_le_of_variance_and_grad_bound {d : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀]
    {g : Ξ → EuclideanSpace ℝ (Fin d)} {grad_x : EuclideanSpace ℝ (Fin d)} {σ G₂ : ℝ}
    (hg : MemLp g 2 μ₀) (hunb : ∫ ξ, g ξ ∂μ₀ = grad_x)
    (hvar : ∫ ξ, ‖g ξ - grad_x‖ ^ 2 ∂μ₀ ≤ σ ^ 2) (hgrad : ‖grad_x‖ ≤ G₂) (hG₂ : 0 ≤ G₂) :
    ∫ ξ, ‖g ξ‖ ^ 2 ∂μ₀ ≤ σ ^ 2 + G₂ ^ 2 := by
  rw [integral_norm_sq_eq_add_norm_sq hg hunb]
  have hgrad_sq : ‖grad_x‖ ^ 2 ≤ G₂ ^ 2 := by nlinarith [norm_nonneg grad_x]
  linarith

/-! ### Assumption 2: Scaled Stochastic Sign Compressor (Eq. (8)) -/

private lemma pi_norm_pos_of_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < ‖WithLp.ofLp v‖ :=
  norm_pos_iff.mpr fun h ↦ hv ((WithLp.ofLp_injective 2) (by simpa using h))

/-- Scaled stochastic sign vector $Q(v; s) = \|v\|_\infty s$ for $v \ne 0$ and $0$ for $v = 0$,
indexed by $s : \mathrm{Fin}\,d \to \mathrm{Bool}$ (Eq. (8)). -/
def scaledSignVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (s : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  if v = 0 then 0
  else ‖WithLp.ofLp v‖ • (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k ↦ if s k then (1 : ℝ) else -1)

/-- Defining formula for `scaledSignVec`. -/
theorem scaledSignVec_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (s : Fin d → Bool) :
    scaledSignVec v s =
      if v = 0 then 0
      else ‖WithLp.ofLp v‖ •
        (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k ↦ if s k then (1 : ℝ) else -1) := by
  rfl

/-- At `v = 0`, `scaledSignVec 0 s = 0`. -/
@[simp, grind =]
theorem scaledSignVec_zero {d : ℕ} (s : Fin d → Bool) :
    scaledSignVec (0 : EuclideanSpace ℝ (Fin d)) s = 0 := by
  simp [scaledSignVec_def]

/-- Marginal coordinate probability $\Pr(S_k = \pm 1 \mid v) = (1 \pm v_k / \|v\|_\infty)/2$
(`main_setup.tex`, line 40). -/
def scaledSignCoordProb {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) (b : Bool) : ℝ :=
  if v = 0 then 1 / 2
  else if b then (1 + v k / ‖WithLp.ofLp v‖) / 2 else (1 - v k / ‖WithLp.ofLp v‖) / 2

/-- Joint product probability $p_v(s) = \prod_{k=1}^d \Pr(S_k = s_k \mid v)$ on `Fin d → Bool`. -/
def scaledSignProb {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (s : Fin d → Bool) : ℝ :=
  ∏ k : Fin d, scaledSignCoordProb v k (s k)

/-- Unbiasedness of the discrete scaled stochastic sign compressor (Eq. (8)): $\sum_{s \in \{-1,
1\}^d} p_v(s) Q(v; s) = v$. -/
theorem scaledSign_unbiased {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (∑ s : Fin d → Bool, scaledSignProb v s • scaledSignVec v s) = v := by
  by_cases hv : v = 0
  · subst hv; simp
  · ext k
    have hpos : 0 < ‖WithLp.ofLp v‖ := pi_norm_pos_of_ne_zero hv
    have hsum_one : ∀ i : Fin d, (∑ b : Bool, scaledSignCoordProb v i b) = 1 := fun i ↦ by
      rw [Fintype.sum_bool]
      simp [scaledSignCoordProb, hv]; ring
    have hmarg :
        (∑ s : Fin d → Bool, scaledSignProb v s * (if s k then (1 : ℝ) else -1)) =
          ∑ b : Bool, scaledSignCoordProb v k b * (if b then (1 : ℝ) else -1) := by
      let F : Fin d → Bool → ℝ := fun i b ↦
        scaledSignCoordProb v i b * if i = k then (if b then (1 : ℝ) else -1) else 1
      have hprod : ∀ s : Fin d → Bool,
          (∏ i : Fin d, F i (s i)) = scaledSignProb v s * (if s k then (1 : ℝ) else -1) := by
        intro s; dsimp [F]; rw [Finset.prod_mul_distrib, ← scaledSignProb]; simp
      calc
        (∑ s : Fin d → Bool, scaledSignProb v s * (if s k then (1 : ℝ) else -1))
          = ∑ s : Fin d → Bool, ∏ i : Fin d, F i (s i) :=
            Finset.sum_congr rfl fun s _ ↦ (hprod s).symm
        _ = ∏ i : Fin d, ∑ b : Bool, F i b := (Fintype.prod_sum F).symm
        _ = ∏ i : Fin d, (if i = k then
              ∑ b : Bool, scaledSignCoordProb v k b * (if b then (1 : ℝ) else -1) else 1) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            by_cases hik : i = k
            · subst hik; simp [F]
            · simp only [F, hik, ↓reduceIte, mul_one]
              exact hsum_one i
        _ = ∑ b : Bool, scaledSignCoordProb v k b * (if b then (1 : ℝ) else -1) := by simp
    have hcoord :
        (∑ s : Fin d → Bool, scaledSignProb v s • scaledSignVec v s) k =
          ‖WithLp.ofLp v‖ *
            ∑ s : Fin d → Bool, scaledSignProb v s * (if s k then (1 : ℝ) else -1) := by
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      cases hk : s k <;> simp [scaledSignVec_def, hv, hk] <;> ring
    rw [hcoord, hmarg, Fintype.sum_bool]
    have hlin :
        scaledSignCoordProb v k true * (1 : ℝ) + scaledSignCoordProb v k false * (-1 : ℝ) =
          v k / ‖WithLp.ofLp v‖ := by
      simp [scaledSignCoordProb, hv]; ring
    simpa [mul_div_cancel₀ _ hpos.ne'] using congrArg (‖WithLp.ofLp v‖ * ·) hlin

/-- Exact variance identity for the discrete scaled stochastic sign compressor (Eq. (8)): for $v
\ne 0$,
$\sum_s p_v(s) \|Q(v; s) - v\|_2^2 = d \|v\|_\infty^2 - \|v\|_2^2$. -/
theorem scaledSign_variance_eq_of_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    (∑ s : Fin d → Bool, scaledSignProb v s * ‖scaledSignVec v s - v‖ ^ 2) =
      (d : ℝ) * ‖WithLp.ofLp v‖ ^ 2 - ‖v‖ ^ 2 := by
  have hsum_one : (∑ s : Fin d → Bool, scaledSignProb v s) = 1 := by
    have hcoord : ∀ i : Fin d, (∑ b : Bool, scaledSignCoordProb v i b) = 1 := fun i ↦ by
      rw [Fintype.sum_bool]; simp [scaledSignCoordProb, hv]; ring
    simp only [scaledSignProb, ← Fintype.prod_sum, hcoord, Finset.prod_const_one]
  have hnorm_sq : ∀ s : Fin d → Bool,
      ‖scaledSignVec v s‖ ^ 2 = (d : ℝ) * ‖WithLp.ofLp v‖ ^ 2 := by
    intro s
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ k : Fin d, ‖scaledSignVec v s k‖ ^ 2) =
        ∑ _k : Fin d, ‖WithLp.ofLp v‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [scaledSignVec_def, hv, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
        WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, mul_pow]
      cases s k <;> simp
    rw [hsum]; simp
  have hinner : (∑ s : Fin d → Bool, scaledSignProb v s * ⟪scaledSignVec v s, v⟫) = ‖v‖ ^ 2 := by
    have h1 : (∑ s : Fin d → Bool, scaledSignProb v s * ⟪scaledSignVec v s, v⟫) =
        ⟪∑ s : Fin d → Bool, scaledSignProb v s • scaledSignVec v s, v⟫ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun s _ ↦ by rw [real_inner_smul_left]
    rw [h1, scaledSign_unbiased, real_inner_self_eq_norm_sq]
  have h1 :
      (∑ s : Fin d → Bool, scaledSignProb v s * ‖scaledSignVec v s - v‖ ^ 2) =
        (∑ s : Fin d → Bool, scaledSignProb v s * ((d : ℝ) * ‖WithLp.ofLp v‖ ^ 2 + ‖v‖ ^ 2)) -
          2 * ∑ s : Fin d → Bool, scaledSignProb v s * ⟪scaledSignVec v s, v⟫ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [norm_sub_sq_real, hnorm_sq s]; ring
  rw [h1, ← Finset.sum_mul, hsum_one, one_mul, hinner]; ring

/-- Relative-variance bound for the discrete scaled stochastic sign compressor (Eq. (8)):
$\sum_s p_v(s) \|Q(v; s) - v\|_2^2 \le (d - 1) \|v\|_2^2$. -/
theorem scaledSign_variance_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (∑ s : Fin d → Bool, scaledSignProb v s * ‖scaledSignVec v s - v‖ ^ 2) ≤
      ((d : ℝ) - 1) * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [scaledSign_variance_eq_of_ne_zero hv]
    have hpi : ‖WithLp.ofLp v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h : ‖WithLp.ofLp v‖ ≤ ‖v‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i ↦ PiLp.norm_apply_le v i
      nlinarith [norm_nonneg (WithLp.ofLp v), norm_nonneg v]
    have hd1 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith

/-- Measure-theoretic scaled stochastic sign compressor $Q(u, v)$ on $[0, 1]^d \times \mathbb{R}^d$
under `Optimization.unitCubeMeasure (Fin d)` (Eq. (8)): coordinate $k$
outputs $+\|v\|_\infty$ if $u_k \le (1 + v_k / \|v\|_\infty)/2$ and $-\|v\|_\infty$ otherwise
(and $0$ when $v = 0$). -/
def scaledSignOp {d : ℕ} (u : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if v = 0 then 0
  else ‖WithLp.ofLp v‖ •
    (WithLp.equiv 2 (Fin d → ℝ)).symm
      (fun k ↦ if u k ≤ (1 + v k / ‖WithLp.ofLp v‖) / 2 then (1 : ℝ) else -1)

/-- Defining formula for `scaledSignOp`. -/
theorem scaledSignOp_def {d : ℕ} (u : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    scaledSignOp u v =
      if v = 0 then 0
      else ‖WithLp.ofLp v‖ •
        (WithLp.equiv 2 (Fin d → ℝ)).symm
          (fun k ↦ if u k ≤ (1 + v k / ‖WithLp.ofLp v‖) / 2 then (1 : ℝ) else -1) := by
  rfl

private lemma integral_unitInterval_threshold {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ u : ℝ, (if u ≤ p then (1 : ℝ) else -1) ∂Optimization.unitIntervalMeasure =
      2 * p - 1 := by
  have hfn : (fun u : ℝ ↦ if u ≤ p then (1 : ℝ) else -1) =
      fun u : ℝ ↦ (Set.Iic p).indicator (fun _ ↦ (2 : ℝ)) u - 1 := by
    ext u
    by_cases hu : u ≤ p <;> simp [Set.indicator, hu]
    norm_num
  rw [hfn, integral_sub ((integrable_const (2 : ℝ)).indicator measurableSet_Iic)
    (integrable_const (1 : ℝ)), integral_indicator_const _ measurableSet_Iic, integral_const,
    probReal_univ, one_smul, smul_eq_mul]
  have hmeas : Optimization.unitIntervalMeasure.real (Set.Iic p) = p := by
    rw [Measure.real, Optimization.unitIntervalMeasure_def,
      Measure.restrict_apply measurableSet_Iic]
    have hinter : Set.Iic p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) p := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨hx1, hx2, _⟩; exact ⟨hx2, hx1⟩
      · rintro ⟨hx1, hx2⟩; exact ⟨hx2, hx1, hx2.trans hp1⟩
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hp0]
  rw [hmeas]
  ring

/-- Joint strong measurability of `scaledSignOp` on `(Fin d → ℝ) × EuclideanSpace ℝ (Fin d)`. -/
theorem stronglyMeasurable_uncurry_scaledSignOp {d : ℕ} :
    StronglyMeasurable (Function.uncurry (scaledSignOp (d := d))) := by
  refine Measurable.stronglyMeasurable ?_
  have hzero : MeasurableSet {p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) | p.2 = 0} :=
    measurable_snd (MeasurableSet.singleton (0 : EuclideanSpace ℝ (Fin d)))
  have hpiNorm : Measurable (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      ‖WithLp.ofLp p.2‖) :=
    (continuous_norm.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).measurable.comp
      measurable_snd
  have hvec : Measurable (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun k ↦ if p.1 k ≤ (1 + p.2 k / ‖WithLp.ofLp p.2‖) / 2 then (1 : ℝ) else -1)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp ?_
    refine measurable_pi_iff.mpr fun k ↦ ?_
    have hcoord : Measurable (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.2 k) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.comp measurable_snd
    have hrhs : Measurable (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        (1 + p.2 k / ‖WithLp.ofLp p.2‖) / 2) :=
      ((measurable_const.add (hcoord.div hpiNorm)).div measurable_const)
    have hlhs : Measurable (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.1 k) :=
      (measurable_pi_apply k).comp measurable_fst
    exact Measurable.ite (measurableSet_le hlhs hrhs) measurable_const measurable_const
  exact Measurable.ite hzero measurable_const (hpiNorm.smul hvec)

/-- The scaled stochastic sign operator `scaledSignOp` on `Optimization.unitCubeMeasure (Fin d)`
is a genuine canonical `Optimization.IsUnbiasedCompressor` with relative variance parameter
$\omega = d - 1$ (`main_setup.tex`, Assumption 2 `\label{ass:compressor}`, Eq. (6), and Eq. (8)
`\label{eq:scaled-sign}`). -/
theorem isUnbiasedCompressor_scaledSignOp {d : ℕ} :
    Optimization.IsUnbiasedCompressor (scaledSignOp (d := d))
      (Optimization.unitCubeMeasure (Fin d)) ((d : ℝ) - 1) := by
  have hnorm_eq : ∀ (v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0) (u : Fin d → ℝ),
      ‖scaledSignOp u v‖ ^ 2 = (d : ℝ) * ‖WithLp.ofLp v‖ ^ 2 := by
    intro v hv u
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ k : Fin d, ‖scaledSignOp u v k‖ ^ 2) =
        ∑ _k : Fin d, ‖WithLp.ofLp v‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [scaledSignOp_def, hv, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
        WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, mul_pow]
      split_ifs <;> simp
    rw [hsum]; simp
  have hmem : ∀ v : EuclideanSpace ℝ (Fin d),
      MemLp (fun u : Fin d → ℝ ↦ scaledSignOp u v) 2 (Optimization.unitCubeMeasure (Fin d)) := by
    intro v
    have hsm : StronglyMeasurable (fun u : Fin d → ℝ ↦ scaledSignOp u v) :=
      stronglyMeasurable_uncurry_scaledSignOp.comp_measurable
        (measurable_id.prodMk measurable_const)
    by_cases hv : v = 0
    · subst hv
      simp [scaledSignOp_def]
    · refine MemLp.of_bound hsm.aestronglyMeasurable (Real.sqrt (d : ℝ) * ‖WithLp.ofLp v‖)
        (ae_of_all _ fun u ↦ ?_)
      have hsq : ‖scaledSignOp u v‖ ^ 2 = (Real.sqrt (d : ℝ) * ‖WithLp.ofLp v‖) ^ 2 := by
        rw [hnorm_eq v hv u, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      nlinarith [norm_nonneg (scaledSignOp u v),
        mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (norm_nonneg (WithLp.ofLp v))]
  have hunb : ∀ v : EuclideanSpace ℝ (Fin d),
      ∫ u, scaledSignOp u v ∂(Optimization.unitCubeMeasure (Fin d)) = v := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp [scaledSignOp_def]
    · ext k
      have hpos : 0 < ‖WithLp.ofLp v‖ := pi_norm_pos_of_ne_zero hv
      have habs : |v k| ≤ ‖WithLp.ofLp v‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp v) k
      have hp0 : 0 ≤ (1 + v k / ‖WithLp.ofLp v‖) / 2 := by
        have h1 : -1 ≤ v k / ‖WithLp.ofLp v‖ := by
          rw [le_div_iff₀ hpos]; linarith [(abs_le.1 habs).1]
        linarith
      have hp1 : (1 + v k / ‖WithLp.ofLp v‖) / 2 ≤ 1 := by
        have h1 : v k / ‖WithLp.ofLp v‖ ≤ 1 := by
          rw [div_le_iff₀ hpos]; linarith [(abs_le.1 habs).2]
        linarith
      have hproj : (∫ u, scaledSignOp u v ∂(Optimization.unitCubeMeasure (Fin d))) k =
          ∫ u, (scaledSignOp u v) k ∂(Optimization.unitCubeMeasure (Fin d)) := by
        have hcomm := (EuclideanSpace.proj k).integral_comp_comm ((hmem v).integrable one_le_two)
        exact hcomm.symm
      rw [hproj]
      have hpt : (fun u : Fin d → ℝ ↦ (scaledSignOp u v) k) =
          fun u : Fin d → ℝ ↦ ‖WithLp.ofLp v‖ *
            (if u k ≤ (1 + v k / ‖WithLp.ofLp v‖) / 2 then (1 : ℝ) else -1) := by
        ext u; simp [scaledSignOp_def, hv]
      rw [hpt, integral_const_mul]
      have heval :
          ∫ u : Fin d → ℝ, (if u k ≤ (1 + v k / ‖WithLp.ofLp v‖) / 2 then (1 : ℝ) else -1)
            ∂(Optimization.unitCubeMeasure (Fin d)) =
          ∫ r : ℝ, (if r ≤ (1 + v k / ‖WithLp.ofLp v‖) / 2 then (1 : ℝ) else -1)
            ∂Optimization.unitIntervalMeasure := by
        have hmp : MeasurePreserving (Function.eval k)
            (Optimization.unitCubeMeasure (Fin d)) Optimization.unitIntervalMeasure := by
          rw [Optimization.unitCubeMeasure_def]
          exact measurePreserving_eval (fun _ : Fin d ↦ Optimization.unitIntervalMeasure) k
        have hmeas_f : AEStronglyMeasurable
            (fun r : ℝ ↦ if r ≤ (1 + v k / ‖WithLp.ofLp v‖) / 2 then (1 : ℝ) else -1)
            (Measure.map (Function.eval k) (Optimization.unitCubeMeasure (Fin d))) :=
          (Measurable.ite (measurableSet_le measurable_id measurable_const)
            measurable_const measurable_const).aestronglyMeasurable
        rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable hmeas_f]
      rw [heval, integral_unitInterval_threshold hp0 hp1]
      field_simp [hpos.ne']
      ring
  refine ⟨hmem, hunb, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp [scaledSignOp_def]
  · have hdecomp := integral_norm_sq_eq_add_norm_sq (hmem v) (hunb v)
    have hsq_eq : ∫ u, ‖scaledSignOp u v‖ ^ 2 ∂(Optimization.unitCubeMeasure (Fin d)) =
        (d : ℝ) * ‖WithLp.ofLp v‖ ^ 2 := by
      simp_rw [hnorm_eq v hv]
      rw [integral_const, probReal_univ, one_smul]
    have hpi : ‖WithLp.ofLp v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h : ‖WithLp.ofLp v‖ ≤ ‖v‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i ↦ PiLp.norm_apply_le v i
      nlinarith [norm_nonneg (WithLp.ofLp v), norm_nonneg v]
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith

/-! ### Assumption 3: Distributed Finite-Sum Problem -/

/-- Local worker objective $f_j(x) = \frac{1}{m}\sum_{i=1}^m f_{j,i}(x)$
(Eq. (2)). -/
def fsWorkerObj {n m d : ℕ}
    (fComp : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  distObj (fComp j) x

/-- Pointwise evaluation of `fsWorkerObj`. -/
@[simp, grind =]
theorem fsWorkerObj_apply {n m d : ℕ}
    (fComp : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    fsWorkerObj fComp j x = (m : ℝ)⁻¹ * ∑ i : Fin m, fComp j i x := by
  rfl

/-- Local worker gradient $\nabla f_j(x) = \frac{1}{m}\sum_{i=1}^m \nabla f_{j,i}(x)$. -/
def fsWorkerGrad {n m d : ℕ}
    (gradComp : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (j : Fin n) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  distGrad (gradComp j) x

/-- Pointwise evaluation of `fsWorkerGrad`. -/
@[simp, grind =]
theorem fsWorkerGrad_apply {n m d : ℕ}
    (gradComp : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (j : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    fsWorkerGrad gradComp j x = (m : ℝ)⁻¹ • ∑ i : Fin m, gradComp j i x := by
  rfl

/-- Global finite-sum objective $f(x) = \frac{1}{n}\sum_{j=1}^n f_j(x)$
(Eq. (2)). -/
def fsGlobalObj {n m d : ℕ}
    (fComp : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  distObj (fsWorkerObj fComp) x

/-- Pointwise evaluation of `fsGlobalObj`. -/
@[simp, grind =]
theorem fsGlobalObj_apply {n m d : ℕ}
    (fComp : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fsGlobalObj fComp x = (n : ℝ)⁻¹ * ∑ j : Fin n, fsWorkerObj fComp j x := by
  rfl

/-- Global finite-sum gradient $\nabla f(x) = \frac{1}{n}\sum_{j=1}^n \nabla f_j(x)$. -/
def fsGlobalGrad {n m d : ℕ}
    (gradComp : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  distGrad (fsWorkerGrad gradComp) x

/-- Pointwise evaluation of `fsGlobalGrad`. -/
@[simp, grind =]
theorem fsGlobalGrad_apply {n m d : ℕ}
    (gradComp : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    fsGlobalGrad gradComp x = (n : ℝ)⁻¹ • ∑ j : Fin n, fsWorkerGrad gradComp j x := by
  rfl

/-- Assumption 3: distributed finite-sum optimization problem
(Eq. (2)) with lower-bounded global objective and componentwise
$L$-smoothness (Eq. (9)). -/
structure FiniteSumProblem (n m d : ℕ) where
  /-- Component objectives $f_{j,i} : \mathbb{R}^d \to \mathbb{R}$. -/
  fComp : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Component gradients $\nabla f_{j,i} : \mathbb{R}^d \to \mathbb{R}^d$. -/
  gradComp : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Uniform lower bound $f_* > -\infty$ of the global objective $f$. -/
  fStar : ℝ
  /-- Component smoothness constant $L \ge 0$. -/
  L : ℝ
  /-- Nonnegativity of $L$. -/
  L_nonneg : 0 ≤ L
  /-- Lower bound $f(x) \ge f_*$ for all $x$. -/
  lower_bound : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ fsGlobalObj fComp x
  /-- Componentwise $L$-smoothness (Eq. (9)). -/
  smooth_comp :
    ∀ (j : Fin n) (i : Fin m), TauCeti.HasLipschitzGrad L (fComp j i) (gradComp j i)

namespace FiniteSumProblem

variable {n m d : ℕ}

/-- Initial objective gap $\Delta_f = f(x_1) - f_*$ for a `FiniteSumProblem`. -/
def initGap (P : FiniteSumProblem n m d) (x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fsGlobalObj P.fComp x₁ - P.fStar

/-- Defining formula for `FiniteSumProblem.initGap`. -/
theorem initGap_def (P : FiniteSumProblem n m d) (x₁ : EuclideanSpace ℝ (Fin d)) :
    P.initGap x₁ = fsGlobalObj P.fComp x₁ - P.fStar := by
  rfl

/-- The initial objective gap $\Delta_f = f(x_1) - f_*$ is nonnegative. -/
theorem initGap_nonneg (P : FiniteSumProblem n m d) (x₁ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ P.initGap x₁ :=
  sub_nonneg.2 (P.lower_bound x₁)

/-- Each local worker objective $f_j$ in a `FiniteSumProblem` is $L$-smooth. -/
theorem hasLipschitzGrad_worker (P : FiniteSumProblem n m d) [NeZero m] (j : Fin n) :
    TauCeti.HasLipschitzGrad P.L (fsWorkerObj P.fComp j) (fsWorkerGrad P.gradComp j) :=
  hasLipschitzGrad_distObj (P.smooth_comp j)

/-- The global objective $f$ in a `FiniteSumProblem` is $L$-smooth. -/
theorem hasLipschitzGrad_global (P : FiniteSumProblem n m d) [NeZero n] [NeZero m] :
    TauCeti.HasLipschitzGrad P.L (fsGlobalObj P.fComp) (fsGlobalGrad P.gradComp) :=
  hasLipschitzGrad_distObj P.hasLipschitzGrad_worker

end FiniteSumProblem

/-! ### Independent Uniform Output Index $\tau \sim \mathrm{Unif}(\{1, \ldots, K\})$ -/

/-- Uniform probability measure on `Fin K` (probability measure when `K ≥ 1`). -/
def uniformFinMeasure (K : ℕ) : Measure (Fin K) :=
  (K : ℝ≥0∞)⁻¹ • Measure.count

/-- `uniformFinMeasure K` is a probability measure on `Fin K`. -/
instance instIsProbabilityMeasureUniformFinMeasure (K : ℕ) [NeZero K] :
    IsProbabilityMeasure (uniformFinMeasure K) := by
  constructor
  rw [uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne K)) (ENNReal.natCast_ne_top K)

/-- Singleton real mass of `uniformFinMeasure K` equals `(K : ℝ)⁻¹`. -/
@[simp, grind =]
theorem uniformFinMeasure_singleton_toReal {K : ℕ} (t : Fin K) :
    (uniformFinMeasure K {t}).toReal = (K : ℝ)⁻¹ := by
  rw [uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Expectation of any vector/real functional on `Fin K` under `uniformFinMeasure K`. -/
theorem integral_uniformFinMeasure {K : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (h : Fin K → E) :
    ∫ t, h t ∂(uniformFinMeasure K) = (K : ℝ)⁻¹ • ∑ t : Fin K, h t := by
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Measure.real, uniformFinMeasure_singleton_toReal]

/-- Expectation $\mathbb{E}[\Phi(x_\tau)]$ at an independent uniform index
$\tau \sim \mathrm{Unif}(\{1, \ldots, K\})$, defined directly as the product integral on
`uniformFinMeasure K ×ˢ μ`. -/
def uniformOutputExpectation (K : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Fin K → Ω → ℝ) : ℝ :=
  ∫ p : Fin K × Ω, F p.1 p.2 ∂((uniformFinMeasure K).prod μ)

/-- Defining formula for `uniformOutputExpectation`. -/
theorem uniformOutputExpectation_def (K : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Fin K → Ω → ℝ) :
    uniformOutputExpectation K μ F =
      ∫ p : Fin K × Ω, F p.1 p.2 ∂((uniformFinMeasure K).prod μ) := by
  rfl

/-- Fubini evaluation of `uniformOutputExpectation`: when each `F t` is integrable under `μ`,
$\mathbb{E}[\Phi(x_\tau)] = \frac{1}{K}\sum_{t \in \mathrm{Fin}\,K} \mathbb{E}[F_t]$. -/
theorem uniformOutputExpectation_eq_avg {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {F : Fin K → Ω → ℝ}
    (hF : ∀ t : Fin K, Integrable (F t) μ) :
    uniformOutputExpectation K μ F = (K : ℝ)⁻¹ * ∑ t : Fin K, ∫ ω, F t ω ∂μ := by
  have heq : (fun p : Fin K × Ω ↦ F p.1 p.2) =
      fun p : Fin K × Ω ↦ ∑ t : Fin K, (if p.1 = t then (1 : ℝ) else 0) * F t p.2 := by
    ext ⟨t, ω⟩; simp
  have hterm : ∀ t : Fin K,
      Integrable (fun p : Fin K × Ω ↦ (if p.1 = t then (1 : ℝ) else 0) * F t p.2)
        ((uniformFinMeasure K).prod μ) := fun t ↦
    (Integrable.of_finite (μ := uniformFinMeasure K)
      (f := fun s : Fin K ↦ if s = t then (1 : ℝ) else 0)).mul_prod (hF t)
  have hint : Integrable (fun p : Fin K × Ω ↦ F p.1 p.2) ((uniformFinMeasure K).prod μ) := by
    rw [heq]; exact integrable_finsetSum Finset.univ fun t _ ↦ hterm t
  rw [uniformOutputExpectation_def, integral_prod _ hint, integral_uniformFinMeasure, smul_eq_mul]

/-- Range-indexed form of `uniformOutputExpectation_eq_avg`:
$\mathbb{E}[\Phi(x_\tau)] = \frac{1}{K}\sum_{t=0}^{K-1} \mathbb{E}[F_t]$. -/
theorem uniformOutputExpectation_eq_range_avg {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {F : ℕ → Ω → ℝ}
    (hF : ∀ t < K, Integrable (F t) μ) :
    uniformOutputExpectation K μ (fun t : Fin K ↦ F t.1) =
      (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, ∫ ω, F t ω ∂μ := by
  rw [uniformOutputExpectation_eq_avg (fun t : Fin K ↦ hF t.1 t.2),
    Fin.sum_univ_eq_sum_range (fun t ↦ ∫ ω, F t ω ∂μ)]

/-! ### Genuine Non-Degenerate Noisy and Heterogeneous Witnesses -/

/-- First standard basis vector $e_0 = (1, 0)$ in `EuclideanSpace ℝ (Fin 2)`. -/
def basis0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

/-- Second standard basis vector $e_1 = (0, 1)$ in `EuclideanSpace ℝ (Fin 2)`. -/
def basis1 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 1 1

/-- Norm of `basis0` is `1`. -/
@[simp, grind =]
theorem norm_basis0 : ‖basis0‖ = 1 := by
  simp [basis0]

/-- Norm of `basis1` is `1`. -/
@[simp, grind =]
theorem norm_basis1 : ‖basis1‖ = 1 := by
  simp [basis1]

/-- Orthogonality of `basis0` and `basis1`. -/
@[simp, grind =]
theorem inner_basis0_basis1 : ⟪basis0, basis1⟫ = 0 := by
  simp [basis0, basis1, EuclideanSpace.inner_single_left]

/-- Non-stationary initial point $x_1 = (\pi/2, 0)$ in `EuclideanSpace ℝ (Fin 2)`. -/
def initPoint : EuclideanSpace ℝ (Fin 2) :=
  (Real.pi / 2) • basis0

/-- Inner product `⟪basis0, initPoint⟫ = π / 2`. -/
@[simp, grind =]
theorem inner_basis0_initPoint : ⟪basis0, initPoint⟫ = Real.pi / 2 := by
  rw [initPoint, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_basis0]
  ring

/-- Genuine noisy 2-worker, 2-dimensional witness of `StochasticOracleProblem 2 2 Bool` with
Rademacher gradient noise under `Optimization.fairCoinMeasure`:
$f_j(x) = 1 - \cos(\langle e_0, x\rangle)$,
$g_j(x; b) = \sin(\langle e_0, x\rangle) e_0 + (\pm 1) e_1$,
achieving strictly positive oracle variance $\sigma^2 = 1 > 0$, second moment $H = \sqrt{2} > 0$,
and mean-squared smoothness $L = 1 > 0$. -/
def noisyStochasticOracleProblem : StochasticOracleProblem 2 2 Bool where
  μ := fun _ ↦ Optimization.fairCoinMeasure
  prob := fun _ ↦ inferInstance
  f := fun _ x ↦ 1 - Real.cos ⟪basis0, x⟫
  gradF := fun _ x ↦ Real.sin ⟪basis0, x⟫ • basis0
  g := fun _ x b ↦ Real.sin ⟪basis0, x⟫ • basis0 + (if b then (1 : ℝ) else -1) • basis1
  fStar := 0
  H := Real.sqrt 2
  L := 1
  H_nonneg := Real.sqrt_nonneg 2
  L_nonneg := zero_le_one
  lower_bound := fun x ↦ by
    dsimp [distObj]
    rw [Fin.sum_univ_two]
    linarith [Real.cos_le_one ⟪basis0, x⟫]
  hasFDerivAt_local := fun _ x ↦ by
    have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪basis0, y⟫)
        (innerSL ℝ basis0) x := (innerSL ℝ basis0).hasFDerivAt
    have h1d : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t)
        (0 - -Real.sin ⟪basis0, x⟫) ⟪basis0, x⟫ :=
      (hasDerivAt_const ⟪basis0, x⟫ (1 : ℝ)).sub (Real.hasDerivAt_cos ⟪basis0, x⟫)
    refine (h1d.comp_hasFDerivAt x hinner).congr_fderiv ?_
    ext v; simp
  measurable_g := fun _ ↦ by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦
        Real.sin ⟪basis0, p.1⟫ • basis0 + (if p.2 then (1 : ℝ) else -1) • basis1) := by
      refine Continuous.add ?_ ?_
      · exact (Real.continuous_sin.comp
          ((innerSL ℝ basis0).continuous.comp continuous_fst)).smul continuous_const
      · have hbool : Continuous (fun b : Bool ↦ if b then (1 : ℝ) else -1) :=
          continuous_of_discreteTopology
        exact (hbool.comp continuous_snd).smul continuous_const
    exact hcont.stronglyMeasurable
  memLp_g := fun _ _ ↦ MemLp.of_discrete
  unbiased := fun _ x ↦ by
    rw [Optimization.integral_fairCoinMeasure]
    simp only [↓reduceIte, Bool.false_eq_true]
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  second_moment := fun _ x ↦ by
    have hnorm : ∀ b : Bool,
        ‖Real.sin ⟪basis0, x⟫ • basis0 + (if b then (1 : ℝ) else -1) • basis1‖ ^ 2 =
          Real.sin ⟪basis0, x⟫ ^ 2 + 1 := by
      intro b
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_basis0, norm_basis1, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, inner_basis0_basis1, mul_zero, mul_zero,
        mul_zero, add_zero, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
      cases b <;> norm_num
    simp_rw [hnorm]
    rw [integral_const, probReal_univ, one_smul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [Real.sin_sq_le_one ⟪basis0, x⟫]
  ms_smooth := fun _ x y ↦ by
    have hsub : ∀ b : Bool,
        ‖(Real.sin ⟪basis0, x⟫ • basis0 + (if b then (1 : ℝ) else -1) • basis1) -
          (Real.sin ⟪basis0, y⟫ • basis0 + (if b then (1 : ℝ) else -1) • basis1)‖ ^ 2 =
          |Real.sin ⟪basis0, x⟫ - Real.sin ⟪basis0, y⟫| ^ 2 := by
      intro b
      rw [add_sub_add_right_eq_sub, ← sub_smul, norm_smul, norm_basis0, mul_one, Real.norm_eq_abs]
    simp_rw [hsub]
    rw [integral_const, probReal_univ, one_smul, one_pow, one_mul]
    have hsin : |Real.sin ⟪basis0, x⟫ - Real.sin ⟪basis0, y⟫| ≤ |⟪basis0, x⟫ - ⟪basis0, y⟫| :=
      Real.abs_sin_sub_sin_le _ _
    have hcoord : |⟪basis0, x⟫ - ⟪basis0, y⟫| ≤ ‖x - y‖ := by
      rw [← inner_sub_right]
      simpa [norm_basis0] using abs_real_inner_le_norm basis0 (x - y)
    exact pow_le_pow_left₀ (abs_nonneg _) (hsin.trans hcoord) 2

/-- Genuine nonzero oracle variance $\sigma^2 = 1 > 0$ for `noisyStochasticOracleProblem`. -/
theorem noisyStochasticOracleProblem_variance_eq_one (j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ b, ‖noisyStochasticOracleProblem.g j x b - noisyStochasticOracleProblem.gradF j x‖ ^ 2
      ∂(noisyStochasticOracleProblem.μ j) = 1 := by
  have : IsProbabilityMeasure (noisyStochasticOracleProblem.μ j) :=
    noisyStochasticOracleProblem.prob j
  have hpt : ∀ b : Bool,
      ‖noisyStochasticOracleProblem.g j x b - noisyStochasticOracleProblem.gradF j x‖ ^ 2 = 1 := by
    intro b
    dsimp [noisyStochasticOracleProblem]
    rw [add_sub_cancel_left, norm_smul, norm_basis1, mul_one, Real.norm_eq_abs]
    cases b <;> norm_num
  simp_rw [hpt]
  rw [integral_const, probReal_univ, one_smul]

/-- Strictly positive initial gap $\Delta_f = 1 > 0$ at `initPoint` for
`noisyStochasticOracleProblem`. -/
@[simp, grind =]
theorem noisyStochasticOracleProblem_initGap :
    noisyStochasticOracleProblem.initGap initPoint = 1 := by
  dsimp [StochasticOracleProblem.initGap, noisyStochasticOracleProblem, distObj]
  simp

/-- Strict positivity of the smoothness parameter $L = 1$ in `noisyStochasticOracleProblem`. -/
theorem noisyStochasticOracleProblem_L_pos : 0 < noisyStochasticOracleProblem.L := by
  dsimp [noisyStochasticOracleProblem]
  exact zero_lt_one

/-- Strict positivity of the second-moment bound $H = \sqrt{2}$ in
`noisyStochasticOracleProblem`. -/
theorem noisyStochasticOracleProblem_H_pos : 0 < noisyStochasticOracleProblem.H := by
  dsimp [noisyStochasticOracleProblem]
  exact Real.sqrt_pos.2 (by norm_num)

/-- Genuine heterogeneous 2-worker, 2-component, 2-dimensional witness of `FiniteSumProblem 2 2 2`
with shifted quadratics $f_{j,i}(x) = \frac{1}{2}\|x - (-1)^i e_1\|_2^2$, component smoothness
$L = 1 > 0$, heterogeneous gradients $\nabla f_{j,0}(x) \ne \nabla f_{j,1}(x)$, and global
objective $f(x) = \frac{1}{2}\|x\|_2^2 + \frac{1}{2} \ge \frac{1}{2}$. -/
def heterogeneousFiniteSumProblem : FiniteSumProblem 2 2 2 where
  fComp := fun _ i x ↦ ‖x - (if i = 0 then basis1 else -basis1)‖ ^ 2 / 2
  gradComp := fun _ i x ↦ x - (if i = 0 then basis1 else -basis1)
  fStar := 1 / 2
  L := 1
  L_nonneg := zero_le_one
  lower_bound := fun x ↦ by
    have havg :
        (‖x - basis1‖ ^ 2 / 2 + ‖x - -basis1‖ ^ 2 / 2) / 2 = ‖x‖ ^ 2 / 2 + 1 / 2 := by
      have h1 := norm_sub_sq_real x basis1
      have h2 := norm_add_sq_real x basis1
      rw [sub_neg_eq_add, norm_basis1] at *
      linarith
    have hne : (1 : Fin 2) ≠ 0 := by decide
    dsimp [fsGlobalObj, fsWorkerObj, distObj]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [↓reduceIte, hne]
    have hnonneg : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    linarith
  smooth_comp := fun _ i ↦ by
    set c : EuclideanSpace ℝ (Fin 2) := if i = 0 then basis1 else -basis1
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - c)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
        (hasFDerivAt_id x).sub_const c
      have hsq := hsub.norm_sq
      have hmul := hsq.const_mul (1 / 2 : ℝ)
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - c‖ ^ 2 / 2) =
          fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2 := by
        ext y; ring
      rw [hfun]
      refine hmul.congr_fderiv ?_
      ext v; simp
    · simp

/-- Strictly positive initial gap $\Delta_f = 1/2 > 0$ at `basis0` for
`heterogeneousFiniteSumProblem`. -/
@[simp, grind =]
theorem heterogeneousFiniteSumProblem_initGap :
    heterogeneousFiniteSumProblem.initGap basis0 = 1 / 2 := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  dsimp [FiniteSumProblem.initGap, heterogeneousFiniteSumProblem, fsGlobalObj, fsWorkerObj, distObj]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [↓reduceIte, hne]
  have h1 := norm_sub_sq_real basis0 basis1
  have h2 := norm_add_sq_real basis0 basis1
  rw [sub_neg_eq_add, norm_basis0, norm_basis1, inner_basis0_basis1] at *
  linarith

/-- Strict positivity of the smoothness parameter $L = 1$ in `heterogeneousFiniteSumProblem`. -/
theorem heterogeneousFiniteSumProblem_L_pos : 0 < heterogeneousFiniteSumProblem.L := by
  dsimp [heterogeneousFiniteSumProblem]
  exact zero_lt_one

/-- Component gradient heterogeneity at `basis0` in `heterogeneousFiniteSumProblem`:
$\nabla f_{0,0}(e_0) \ne \nabla f_{0,1}(e_0)$. -/
theorem heterogeneousFiniteSumProblem_heterogeneous :
    heterogeneousFiniteSumProblem.gradComp 0 0 basis0 ≠
      heterogeneousFiniteSumProblem.gradComp 0 1 basis0 := by
  intro h
  have h1 : (heterogeneousFiniteSumProblem.gradComp 0 0 basis0) 1 =
      (heterogeneousFiniteSumProblem.gradComp 0 1 basis0) 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  dsimp [heterogeneousFiniteSumProblem, basis0, basis1] at h1
  simp at h1
  norm_num at h1

end Papers.arxiv_2609_18656

end
