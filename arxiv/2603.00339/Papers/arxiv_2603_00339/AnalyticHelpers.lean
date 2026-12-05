module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamel Benameur, Chokri Elhechmi, Gmar
   Benhenda, "Laplace problem with an exponential nonlinear boundary condition",
   arXiv:2603.00339, https://arxiv.org/abs/2603.00339. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2603.00339/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Analytic Helpers for the Exponential Robin Laplace Problem

This module formalizes the real- and complex-analytic auxiliary results from
*Laplace problem with an exponential nonlinear boundary condition* by Jamel Benameur,
Chokri Elhechmi, and Gmar Benhenda (`arXiv:2603.00339`), under standard Lean axioms.

## Main Definitions and Results

- `expRobinFactor` and `expRobinNonlin`: the exponential Robin factor $f_\alpha(r)$ and
  nonlinearity $f_\alpha(r) r = e^{\alpha r} - e^{-(1 - \alpha) r}$, together with
  continuity, strict monotonicity, positivity, Taylor expansion, and upper bounds
  (Remark 1.1 properties (P1)–(P3) and Appendix A).
- `taylorCoeff` and `abs_expRobinFactor_sub_le`: Taylor coefficients $b_m(\alpha)$ of
  $f_\alpha$ and the power-series Lipschitz-type difference bounds.
- `qCoeff`, `entireR`, `entireRReal`, `aCoeff`: the entire function $R(z)$ (Appendix B)
  and convergence of the factorial-power series used in the a priori, contraction, and
  uniqueness estimates.
-/

public section

namespace Papers.arxiv_2603_00339

open Filter Topology

/-! ### Exponential Robin Nonlinearity and Factor -/

/-- The exponential Robin factor
`f_α(r) = (exp(α r) - exp(-(1 - α) r)) / r` for `r ≠ 0` and `f_α(0) = 1`. -/
noncomputable def expRobinFactor (α r : ℝ) : ℝ :=
  if r = 0 then 1 else (Real.exp (α * r) - Real.exp (-(1 - α) * r)) / r

/-- Unapplied definitional equation for `expRobinFactor`. -/
theorem expRobinFactor_def :
    expRobinFactor = fun α r ↦
      if r = 0 then 1 else (Real.exp (α * r) - Real.exp (-(1 - α) * r)) / r := by rfl

/-- Evaluation formula for `expRobinFactor`. -/
@[simp]
theorem expRobinFactor_apply (α r : ℝ) :
    expRobinFactor α r =
      if r = 0 then 1 else (Real.exp (α * r) - Real.exp (-(1 - α) * r)) / r := by rfl

/-- Value of `expRobinFactor` at `0`. -/
theorem expRobinFactor_zero (α : ℝ) : expRobinFactor α 0 = 1 := by
  simp

/-- Formula for `expRobinFactor` at a nonzero point. -/
theorem expRobinFactor_of_ne_zero {α r : ℝ} (hr : r ≠ 0) :
    expRobinFactor α r = (Real.exp (α * r) - Real.exp (-(1 - α) * r)) / r := by
  simp [hr]

/-- The exponential Robin nonlinearity `r ↦ exp(α r) - exp(-(1 - α) r)`. -/
noncomputable def expRobinNonlin (α r : ℝ) : ℝ :=
  Real.exp (α * r) - Real.exp (-(1 - α) * r)

/-- Unapplied definitional equation for `expRobinNonlin`. -/
theorem expRobinNonlin_def :
    expRobinNonlin = fun α r ↦ Real.exp (α * r) - Real.exp (-(1 - α) * r) := by rfl

/-- Evaluation formula for `expRobinNonlin`. -/
@[simp]
theorem expRobinNonlin_apply (α r : ℝ) :
    expRobinNonlin α r = Real.exp (α * r) - Real.exp (-(1 - α) * r) := by rfl

/-- Multiplication of `expRobinFactor` by its argument recovers `expRobinNonlin`. -/
theorem expRobinFactor_mul_self (α r : ℝ) :
    expRobinFactor α r * r = expRobinNonlin α r := by
  by_cases hr : r = 0
  · subst hr
    simp
  · simp [hr, div_mul_cancel₀ _ hr]

/-- For `α ∈ (0, 1)`, the exponential Robin nonlinearity `expRobinNonlin α` is strictly
increasing on `ℝ`. -/
theorem strictMono_expRobinNonlin {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMono (expRobinNonlin α) := by
  intro x y hxy
  simp only [expRobinNonlin_apply]
  have h1 : Real.exp (α * x) < Real.exp (α * y) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hα0)
  have h2 : Real.exp (-(1 - α) * y) < Real.exp (-(1 - α) * x) := by
    apply Real.exp_lt_exp.mpr
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    nlinarith
  linarith

/-- Monotonicity inequality `(f_α(x) x - f_α(y) y) (x - y) ≥ 0` for `α ∈ (0, 1)`. -/
theorem expRobinNonlin_sub_mul_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x y : ℝ) :
    0 ≤ (expRobinNonlin α x - expRobinNonlin α y) * (x - y) := by
  have hmono := (strictMono_expRobinNonlin hα0 hα1).monotone
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hxy)) (sub_nonpos.mpr hxy)
  · exact mul_nonneg (sub_nonneg.mpr (hmono hyx)) (sub_nonneg.mpr hyx)

/-- Continuity of `expRobinFactor α` on `ℝ`. -/
theorem continuous_expRobinFactor (α : ℝ) : Continuous (expRobinFactor α) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r = 0
  · subst hr
    have hderiv : HasDerivAt (expRobinNonlin α) 1 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (α * t)) α 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul α).exp
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 - α) * t)) (-(1 - α)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-(1 - α))).exp
      have hval : α - -(1 - α) = 1 := by ring
      rw [← hval]
      have hfn : expRobinNonlin α = fun t : ℝ ↦ Real.exp (α * t) - Real.exp (-(1 - α) * t) := by
        ext t; exact expRobinNonlin_apply α t
      rw [hfn]
      exact h1.sub h2
    have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
    have hEq :
        slope (expRobinNonlin α) 0 =ᶠ[𝓝[≠] (0 : ℝ)] expRobinFactor α := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp [slope_def_field, ht]
    have hlim : Tendsto (expRobinFactor α) (𝓝[≠] (0 : ℝ)) (𝓝 (expRobinFactor α 0)) := by
      simpa [expRobinFactor_zero] using hslope.congr' hEq
    exact continuousAt_iff_punctured_nhds.mpr hlim
  · have hcont :
        ContinuousAt (fun t : ℝ ↦ (Real.exp (α * t) - Real.exp (-(1 - α) * t)) / t) r := by
      refine ContinuousAt.div ?_ continuousAt_id hr
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
    refine hcont.congr ?_
    filter_upwards [eventually_ne_nhds hr] with t ht
    simp [ht]

/-- Positivity of `expRobinFactor α` on `ℝ` for `α ∈ (0, 1)`. -/
theorem expRobinFactor_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℝ) :
    0 < expRobinFactor α r := by
  have hstrict := strictMono_expRobinNonlin hα0 hα1
  have h0 : expRobinNonlin α 0 = 0 := by simp
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [expRobinFactor_of_ne_zero hr.ne]
    have hneg : expRobinNonlin α r < 0 := h0 ▸ hstrict hr
    exact div_pos_of_neg_of_neg (by simpa [expRobinNonlin_apply] using hneg) hr
  · simp
  · rw [expRobinFactor_of_ne_zero hr.ne']
    have hpos : 0 < expRobinNonlin α r := h0 ▸ hstrict hr
    exact div_pos (by simpa [expRobinNonlin_apply] using hpos) hr

/-! ### The Parameter `δ = max(α, 1 - α)` and Taylor Coefficients -/

/-- The auxiliary parameter `δ(α) = max(α, 1 - α)`. -/
def deltaParam (α : ℝ) : ℝ :=
  max α (1 - α)

/-- Unapplied definitional equation for `deltaParam`. -/
theorem deltaParam_def : deltaParam = fun α ↦ max α (1 - α) := by rfl

/-- Evaluation formula for `deltaParam`. -/
@[simp]
theorem deltaParam_apply (α : ℝ) : deltaParam α = max α (1 - α) := by rfl

/-- Lower bound `1 / 2 ≤ deltaParam α`. -/
theorem half_le_deltaParam (α : ℝ) : (1 : ℝ) / 2 ≤ deltaParam α := by
  simp only [deltaParam_apply]
  linarith [le_max_left α (1 - α), le_max_right α (1 - α)]

/-- Positivity `0 < deltaParam α`. -/
theorem deltaParam_pos (α : ℝ) : 0 < deltaParam α := by
  linarith [half_le_deltaParam α]

/-- Strict upper bound `deltaParam α < 1` for `α ∈ (0, 1)`. -/
theorem deltaParam_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : deltaParam α < 1 := by
  simp only [deltaParam_apply, max_lt_iff]
  exact ⟨hα1, by linarith⟩

/-- Taylor coefficient `b_m(α) = (α^m - (-1)^m (1 - α)^m) / m!`. -/
noncomputable def taylorCoeff (α : ℝ) (m : ℕ) : ℝ :=
  (α ^ m - (-1 : ℝ) ^ m * (1 - α) ^ m) / (m.factorial : ℝ)

/-- Unapplied definitional equation for `taylorCoeff`. -/
theorem taylorCoeff_def :
    taylorCoeff = fun α m ↦ (α ^ m - (-1 : ℝ) ^ m * (1 - α) ^ m) / (m.factorial : ℝ) := by rfl

/-- Evaluation formula for `taylorCoeff`. -/
@[simp]
theorem taylorCoeff_apply (α : ℝ) (m : ℕ) :
    taylorCoeff α m = (α ^ m - (-1 : ℝ) ^ m * (1 - α) ^ m) / (m.factorial : ℝ) := by rfl

/-- Zeroth Taylor coefficient vanishes: `b_0(α) = 0`. -/
theorem taylorCoeff_zero (α : ℝ) : taylorCoeff α 0 = 0 := by
  simp

/-- First Taylor coefficient equals one: `b_1(α) = 1`. -/
theorem taylorCoeff_one (α : ℝ) : taylorCoeff α 1 = 1 := by
  simp only [taylorCoeff_apply, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  ring

private theorem abs_taylorCoeff_le_max (α : ℝ) (m : ℕ) :
    |taylorCoeff α m| ≤ 2 * (max |α| |1 - α|) ^ m / (m.factorial : ℝ) := by
  set A := max |α| |1 - α|
  have hA0 : 0 ≤ A := le_trans (abs_nonneg α) (le_max_left _ _)
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [taylorCoeff_apply, abs_div, abs_of_pos hfac]
  gcongr
  calc
    |α ^ m - (-1 : ℝ) ^ m * (1 - α) ^ m|
        ≤ |α ^ m| + |(-1 : ℝ) ^ m * (1 - α) ^ m| := abs_sub _ _
    _ = |α| ^ m + |1 - α| ^ m := by simp [abs_mul, abs_pow]
    _ ≤ A ^ m + A ^ m :=
      add_le_add (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) m)
        (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) m)
    _ = 2 * A ^ m := by ring

/-- Upper bound `|b_m(α)| ≤ 2 δ(α)^m / m!` for `α ∈ (0, 1)`. -/
theorem abs_taylorCoeff_le_delta {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    |taylorCoeff α m| ≤ 2 * deltaParam α ^ m / (m.factorial : ℝ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hmax : max |α| |1 - α| = deltaParam α := by
    simp [deltaParam_apply, abs_of_pos hα0, abs_of_pos h1α]
  simpa [hmax] using abs_taylorCoeff_le_max α m

/-- Upper bound `|b_m(α)| ≤ 2 / m!` for `α ∈ (0, 1)`. -/
theorem abs_taylorCoeff_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    |taylorCoeff α m| ≤ 2 / (m.factorial : ℝ) := by
  have hδ0 : 0 ≤ deltaParam α := (deltaParam_pos α).le
  have hδ1 : deltaParam α ≤ 1 := (deltaParam_lt_one hα0 hα1).le
  have hpow : deltaParam α ^ m ≤ 1 := pow_le_one₀ hδ0 hδ1
  calc
    |taylorCoeff α m| ≤ 2 * deltaParam α ^ m / (m.factorial : ℝ) :=
      abs_taylorCoeff_le_delta hα0 hα1 m
    _ ≤ 2 * 1 / (m.factorial : ℝ) := by gcongr
    _ = 2 / (m.factorial : ℝ) := by ring

/-- Bound `|b_2(α)| ≤ 1` for `α ∈ (0, 1)`. -/
theorem abs_taylorCoeff_two_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    |taylorCoeff α 2| ≤ 1 := by
  calc
    |taylorCoeff α 2| ≤ 2 / ((2 : ℕ).factorial : ℝ) := abs_taylorCoeff_le hα0 hα1 2
    _ = 1 := by norm_num [Nat.factorial]

/-- Bound `2 |b_3(α)| ≤ 1` for `α ∈ (0, 1)`. -/
theorem two_mul_abs_taylorCoeff_three_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    2 * |taylorCoeff α 3| ≤ 1 := by
  have h := abs_taylorCoeff_le hα0 hα1 3
  have hval : (2 : ℝ) / ((3 : ℕ).factorial : ℝ) = 1 / 3 := by norm_num [Nat.factorial]
  linarith

private theorem hasSum_real_exp (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- Power series expansion of `expRobinFactor α r`. -/
theorem hasSum_expRobinFactor (α r : ℝ) :
    HasSum (fun m : ℕ ↦ taylorCoeff α (m + 1) * r ^ m) (expRobinFactor α r) := by
  by_cases hr : r = 0
  · subst hr
    rw [expRobinFactor_zero]
    have hsingle : HasSum (fun m : ℕ ↦ if m = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
    refine hsingle.congr_fun ?_
    intro m
    cases m with
    | zero => simp
    | succ k => simp
  · have h1 := hasSum_real_exp (α * r)
    have h2 := hasSum_real_exp (-(1 - α) * r)
    have hsub :
        HasSum (fun m : ℕ ↦ taylorCoeff α m * r ^ m) (expRobinNonlin α r) := by
      refine (h1.sub h2).congr_fun ?_
      intro m
      simp only [taylorCoeff_apply]
      have hpow : (-(1 - α) * r) ^ m = (-1 : ℝ) ^ m * (1 - α) ^ m * r ^ m := by
        rw [show -(1 - α) * r = (-1 : ℝ) * (1 - α) * r by ring, mul_pow, mul_pow]
      rw [mul_pow, hpow]
      ring
    have hshift :
        HasSum (fun m : ℕ ↦ taylorCoeff α (m + 1) * r ^ (m + 1)) (expRobinNonlin α r) := by
      have h0 : ∑ i ∈ Finset.range 1, taylorCoeff α i * r ^ i = 0 := by simp
      have h := (hasSum_nat_add_iff' 1).mpr hsub
      simpa [h0] using h
    have hdiv := hshift.div_const r
    rw [expRobinFactor_of_ne_zero hr]
    refine hdiv.congr_fun ?_
    intro m
    rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr]

/-- Taylor expansion of `expRobinFactor α r` with constant term separated. -/
theorem expRobinFactor_eq_one_add_tsum (α r : ℝ) :
    expRobinFactor α r = 1 + ∑' m : ℕ, taylorCoeff α (m + 2) * r ^ (m + 1) := by
  have h := hasSum_expRobinFactor α r
  have hsum := h.summable
  rw [← h.tsum_eq, hsum.tsum_eq_zero_add]
  rw [Nat.zero_add, pow_zero, mul_one, taylorCoeff_one]

/-! ### Properties (P2), (P3), and Difference Bounds -/

/-- Summability of the series bounding `expRobinFactor α r * r ^ 2`. -/
theorem summable_expRobinFactor_sq_bound (α r : ℝ) :
    Summable (fun k : ℕ ↦
      (deltaParam α ^ (k + 1) / ((k + 1).factorial : ℝ)) * |r| ^ (k + 2)) := by
  have hexp : Summable (fun k : ℕ ↦ (deltaParam α * |r|) ^ k / (k.factorial : ℝ)) :=
    (hasSum_real_exp (deltaParam α * |r|)).summable
  have hshift :
      Summable (fun k : ℕ ↦ (deltaParam α * |r|) ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr hexp
  refine (hshift.mul_right |r|).congr ?_
  intro k
  rw [mul_pow, pow_succ]
  ring

/-- Nonnegativity and power-series upper bound for `expRobinFactor α r * r ^ 2`. -/
theorem expRobinFactor_mul_sq_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℝ) :
    0 ≤ expRobinFactor α r * r ^ 2 ∧
      expRobinFactor α r * r ^ 2 ≤
        2 * ∑' k : ℕ, (deltaParam α ^ (k + 1) / ((k + 1).factorial : ℝ)) * |r| ^ (k + 2) := by
  refine ⟨mul_nonneg (expRobinFactor_pos hα0 hα1 r).le (sq_nonneg r), ?_⟩
  have hmul :
      HasSum (fun k : ℕ ↦ taylorCoeff α (k + 1) * r ^ (k + 2))
        (expRobinFactor α r * r ^ 2) := by
    refine ((hasSum_expRobinFactor α r).mul_right (r ^ 2)).congr_fun ?_
    intro k
    rw [mul_assoc, ← pow_add]
  have hbound_sum := (summable_expRobinFactor_sq_bound α r).mul_left 2
  rw [← hmul.tsum_eq, ← tsum_mul_left]
  refine hmul.summable.tsum_le_tsum (fun k ↦ ?_) hbound_sum
  calc
    taylorCoeff α (k + 1) * r ^ (k + 2)
        ≤ |taylorCoeff α (k + 1) * r ^ (k + 2)| := le_abs_self _
    _ = |taylorCoeff α (k + 1)| * |r| ^ (k + 2) := by rw [abs_mul, abs_pow]
    _ ≤ (2 * deltaParam α ^ (k + 1) / ((k + 1).factorial : ℝ)) * |r| ^ (k + 2) := by
      gcongr
      exact abs_taylorCoeff_le_delta hα0 hα1 (k + 1)
    _ = 2 * ((deltaParam α ^ (k + 1) / ((k + 1).factorial : ℝ)) * |r| ^ (k + 2)) := by ring

/-- Exponential upper bound for `expRobinFactor α r`. -/
theorem expRobinFactor_le_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℝ) :
    expRobinFactor α r ≤
      2 * deltaParam α * (1 + deltaParam α * |r| * Real.exp (deltaParam α * |r|)) := by
  set δ := deltaParam α
  have hδ0 : 0 ≤ δ := (deltaParam_pos α).le
  have hmain := hasSum_expRobinFactor α r
  have hexp := hasSum_real_exp (δ * |r|)
  have hterm_sum :
      Summable (fun m : ℕ ↦ (δ * |r|) ^ m / ((m + 1).factorial : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hexp.summable
    have hle : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ m))
    exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos m)) hle
  have hstep1 :
      expRobinFactor α r ≤
        2 * δ * ∑' m : ℕ, (δ * |r|) ^ m / ((m + 1).factorial : ℝ) := by
    rw [← hmain.tsum_eq, ← tsum_mul_left]
    refine hmain.summable.tsum_le_tsum (fun m ↦ ?_) (hterm_sum.mul_left (2 * δ))
    calc
      taylorCoeff α (m + 1) * r ^ m
          ≤ |taylorCoeff α (m + 1) * r ^ m| := le_abs_self _
      _ = |taylorCoeff α (m + 1)| * |r| ^ m := by rw [abs_mul, abs_pow]
      _ ≤ (2 * δ ^ (m + 1) / ((m + 1).factorial : ℝ)) * |r| ^ m := by
        gcongr
        exact abs_taylorCoeff_le_delta hα0 hα1 (m + 1)
      _ = 2 * δ * ((δ * |r|) ^ m / ((m + 1).factorial : ℝ)) := by
        rw [pow_succ, mul_pow]
        ring
  have hstep2 :
      ∑' m : ℕ, (δ * |r|) ^ m / ((m + 1).factorial : ℝ) ≤
        1 + δ * |r| * Real.exp (δ * |r|) := by
    rw [hterm_sum.tsum_eq_zero_add]
    simp only [pow_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one]
    have htail_sum :
        Summable (fun m : ℕ ↦ (δ * |r|) ^ m / ((m + 2).factorial : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hexp.summable
      have hle : (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right m 2))
      exact div_le_div_of_nonneg_left (by positivity)
        (Nat.cast_pos.mpr (Nat.factorial_pos m)) hle
    have hfactor :
        (∑' m : ℕ, (δ * |r|) ^ (m + 1) / ((m + 1 + 1).factorial : ℝ)) =
          δ * |r| * ∑' m : ℕ, (δ * |r|) ^ m / ((m + 2).factorial : ℝ) := by
      rw [← tsum_mul_left]
      congr 1
      ext m
      rw [pow_succ']
      ring
    rw [hfactor, ← hexp.tsum_eq]
    have htail_le :
        (∑' m : ℕ, (δ * |r|) ^ m / ((m + 2).factorial : ℝ)) ≤
          ∑' m : ℕ, (δ * |r|) ^ m / (m.factorial : ℝ) := by
      refine htail_sum.tsum_le_tsum (fun m ↦ ?_) hexp.summable
      have hle : (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right m 2))
      exact div_le_div_of_nonneg_left (by positivity)
        (Nat.cast_pos.mpr (Nat.factorial_pos m)) hle
    nlinarith [mul_nonneg hδ0 (abs_nonneg r)]
  calc
    expRobinFactor α r ≤ 2 * δ * ∑' m : ℕ, (δ * |r|) ^ m / ((m + 1).factorial : ℝ) := hstep1
    _ ≤ 2 * δ * (1 + δ * |r| * Real.exp (δ * |r|)) := by gcongr

/-- Elementary power-difference inequality
`|x^m - y^m| ≤ m |x - y| (|x|^{m-1} + |y|^{m-1})`. -/
theorem abs_pow_sub_pow_le (x y : ℝ) (m : ℕ) :
    |x ^ m - y ^ m| ≤ (m : ℝ) * |x - y| * (|x| ^ (m - 1) + |y| ^ (m - 1)) := by
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hgeom :
        x ^ (k + 1) - y ^ (k + 1) =
          (x - y) * ∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i) := by
      have h := geom_sum₂_mul x y (k + 1)
      rw [mul_comm] at h
      simpa [Nat.add_sub_assoc] using h.symm
    rw [hgeom, abs_mul]
    have hsum :
        |∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i)| ≤
          ((k + 1 : ℕ) : ℝ) * (|x| ^ k + |y| ^ k) := by
      calc
        |∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i)|
            ≤ ∑ i ∈ Finset.range (k + 1), |x ^ i * y ^ (k - i)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (k + 1), (|x| ^ k + |y| ^ k) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [abs_mul, abs_pow, abs_pow]
          rcases le_total |x| |y| with hxy | hyx
          · calc
              |x| ^ i * |y| ^ (k - i)
                  ≤ |y| ^ i * |y| ^ (k - i) := by gcongr
              _ = |y| ^ k := by rw [← pow_add, Nat.add_sub_of_le hik]
              _ ≤ |x| ^ k + |y| ^ k := le_add_of_nonneg_left (pow_nonneg (abs_nonneg x) k)
          · calc
              |x| ^ i * |y| ^ (k - i)
                  ≤ |x| ^ i * |x| ^ (k - i) := by gcongr
              _ = |x| ^ k := by rw [← pow_add, Nat.add_sub_of_le hik]
              _ ≤ |x| ^ k + |y| ^ k := le_add_of_nonneg_right (pow_nonneg (abs_nonneg y) k)
        _ = ((k + 1 : ℕ) : ℝ) * (|x| ^ k + |y| ^ k) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      |x - y| * |∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i)|
          ≤ |x - y| * (((k + 1 : ℕ) : ℝ) * (|x| ^ k + |y| ^ k)) := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * |x - y| * (|x| ^ k + |y| ^ k) := by ring

/-- Summability of the full Taylor-difference majorant series for `expRobinFactor`. -/
theorem summable_expRobinFactor_sub_tsum (α x y : ℝ) :
    Summable (fun m : ℕ ↦
      |taylorCoeff α (m + 2)| * ((m + 1 : ℕ) : ℝ) * (|x| ^ m + |y| ^ m) * |x - y|) := by
  set A := max |α| |1 - α|
  have hA0 : 0 ≤ A := le_trans (abs_nonneg α) (le_max_left _ _)
  have hx : Summable (fun m : ℕ ↦ (A * |x|) ^ m / (m.factorial : ℝ)) :=
    (hasSum_real_exp (A * |x|)).summable
  have hy : Summable (fun m : ℕ ↦ (A * |y|) ^ m / (m.factorial : ℝ)) :=
    (hasSum_real_exp (A * |y|)).summable
  have hdom :
      Summable (fun m : ℕ ↦
        (2 * A ^ 2 * |x - y|) *
          ((A * |x|) ^ m / (m.factorial : ℝ) + (A * |y|) ^ m / (m.factorial : ℝ))) :=
    (hx.add hy).mul_left (2 * A ^ 2 * |x - y|)
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hdom
  have hfac_le : ((m + 1 : ℕ) : ℝ) / ((m + 2).factorial : ℝ) ≤ 1 / (m.factorial : ℝ) := by
    have hmpos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h2pos : (0 : ℝ) < ((m + 2).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (m + 2))
    rw [div_le_div_iff₀ h2pos hmpos]
    have hfact : ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) = ((m + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rfl
    rw [hfact, one_mul]
    exact Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ (m + 1)))
  have hcoeff := abs_taylorCoeff_le_max α (m + 2)
  calc
    |taylorCoeff α (m + 2)| * ((m + 1 : ℕ) : ℝ) * (|x| ^ m + |y| ^ m) * |x - y|
        ≤ (2 * A ^ (m + 2) / ((m + 2).factorial : ℝ)) * ((m + 1 : ℕ) : ℝ) *
            (|x| ^ m + |y| ^ m) * |x - y| := by gcongr
    _ = (2 * A ^ 2 * |x - y|) *
          (((m + 1 : ℕ) : ℝ) / ((m + 2).factorial : ℝ)) * (A ^ m * (|x| ^ m + |y| ^ m)) := by
      rw [pow_add]
      ring
    _ ≤ (2 * A ^ 2 * |x - y|) * (1 / (m.factorial : ℝ)) *
          (A ^ m * (|x| ^ m + |y| ^ m)) := by gcongr
    _ = (2 * A ^ 2 * |x - y|) *
          ((A * |x|) ^ m / (m.factorial : ℝ) + (A * |y|) ^ m / (m.factorial : ℝ)) := by
      rw [mul_pow, mul_pow]
      ring

/-- Summability of the tail series in the difference bound for `expRobinFactor`. -/
theorem summable_expRobinFactor_sub_tail (α x y : ℝ) :
    Summable (fun m : ℕ ↦
      |taylorCoeff α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
        (|x| ^ (m + 2) + |y| ^ (m + 2)) * |x - y|) := by
  have h := (summable_nat_add_iff 2).mpr (summable_expRobinFactor_sub_tsum α x y)
  refine h.congr fun m ↦ ?_
  ring_nf

private theorem hasSum_expRobinFactor_sub (α x y : ℝ) :
    HasSum (fun m : ℕ ↦ taylorCoeff α (m + 2) * (x ^ (m + 1) - y ^ (m + 1)))
      (expRobinFactor α x - expRobinFactor α y) := by
  have hx := hasSum_expRobinFactor α x
  have hy := hasSum_expRobinFactor α y
  have hx' :
      HasSum (fun m : ℕ ↦ taylorCoeff α (m + 2) * x ^ (m + 1)) (expRobinFactor α x - 1) := by
    have h0 : ∑ i ∈ Finset.range 1, taylorCoeff α (i + 1) * x ^ i = 1 := by
      rw [Finset.sum_range_one, Nat.zero_add, pow_zero, mul_one, taylorCoeff_one]
    have h := (hasSum_nat_add_iff' 1).mpr hx
    simpa [h0, Nat.add_assoc] using h
  have hy' :
      HasSum (fun m : ℕ ↦ taylorCoeff α (m + 2) * y ^ (m + 1)) (expRobinFactor α y - 1) := by
    have h0 : ∑ i ∈ Finset.range 1, taylorCoeff α (i + 1) * y ^ i = 1 := by
      rw [Finset.sum_range_one, Nat.zero_add, pow_zero, mul_one, taylorCoeff_one]
    have h := (hasSum_nat_add_iff' 1).mpr hy
    simpa [h0, Nat.add_assoc] using h
  have hsub := hx'.sub hy'
  have heq : (expRobinFactor α x - 1) - (expRobinFactor α y - 1) =
      expRobinFactor α x - expRobinFactor α y := by ring
  rw [heq] at hsub
  refine hsub.congr_fun fun m ↦ ?_
  ring

/-- One-sum Taylor difference bound for `expRobinFactor`. -/
theorem abs_expRobinFactor_sub_le_tsum (α x y : ℝ) :
    |expRobinFactor α x - expRobinFactor α y| ≤
      ∑' m : ℕ, |taylorCoeff α (m + 2)| * ((m + 1 : ℕ) : ℝ) *
        (|x| ^ m + |y| ^ m) * |x - y| := by
  have hsub := hasSum_expRobinFactor_sub α x y
  have hdom := summable_expRobinFactor_sub_tsum α x y
  have habs_le : ∀ m : ℕ,
      |taylorCoeff α (m + 2) * (x ^ (m + 1) - y ^ (m + 1))| ≤
        |taylorCoeff α (m + 2)| * ((m + 1 : ℕ) : ℝ) * (|x| ^ m + |y| ^ m) * |x - y| := by
    intro m
    rw [abs_mul]
    have hp := abs_pow_sub_pow_le x y (m + 1)
    simp only [Nat.add_sub_cancel] at hp
    calc
      |taylorCoeff α (m + 2)| * |x ^ (m + 1) - y ^ (m + 1)|
          ≤ |taylorCoeff α (m + 2)| *
              (((m + 1 : ℕ) : ℝ) * |x - y| * (|x| ^ m + |y| ^ m)) := by gcongr
      _ = |taylorCoeff α (m + 2)| * ((m + 1 : ℕ) : ℝ) * (|x| ^ m + |y| ^ m) * |x - y| := by
        ring
  have habs_sum :
      Summable (fun m : ℕ ↦ |taylorCoeff α (m + 2) * (x ^ (m + 1) - y ^ (m + 1))|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) habs_le hdom
  have hnorm_sum :
      Summable (fun m : ℕ ↦ ‖taylorCoeff α (m + 2) * (x ^ (m + 1) - y ^ (m + 1))‖) :=
    habs_sum.congr fun m ↦ (Real.norm_eq_abs _).symm
  rw [← hsub.tsum_eq]
  calc
    |∑' m : ℕ, taylorCoeff α (m + 2) * (x ^ (m + 1) - y ^ (m + 1))|
        = ‖∑' m : ℕ, taylorCoeff α (m + 2) * (x ^ (m + 1) - y ^ (m + 1))‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∑' m : ℕ, ‖taylorCoeff α (m + 2) * (x ^ (m + 1) - y ^ (m + 1))‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' m : ℕ, |taylorCoeff α (m + 2) * (x ^ (m + 1) - y ^ (m + 1))| :=
          tsum_congr fun m ↦ Real.norm_eq_abs _
    _ ≤ ∑' m : ℕ, |taylorCoeff α (m + 2)| * ((m + 1 : ℕ) : ℝ) *
          (|x| ^ m + |y| ^ m) * |x - y| := habs_sum.tsum_le_tsum habs_le hdom

/-- Sharp Taylor difference bound separating the `b_2` and `b_3` terms. -/
theorem abs_expRobinFactor_sub_le (α x y : ℝ) :
    |expRobinFactor α x - expRobinFactor α y| ≤
      |taylorCoeff α 2| * |x - y| +
      |taylorCoeff α 3| * (|x| + |y|) * |x - y| +
      ∑' m : ℕ, |taylorCoeff α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
        (|x| ^ (m + 2) + |y| ^ (m + 2)) * |x - y| := by
  have hsub := hasSum_expRobinFactor_sub α x y
  have hsum := hsub.summable
  have hsplit :
      expRobinFactor α x - expRobinFactor α y =
        taylorCoeff α 2 * (x - y) + taylorCoeff α 3 * (x ^ 2 - y ^ 2) +
          ∑' m : ℕ, taylorCoeff α (m + 4) * (x ^ (m + 3) - y ^ (m + 3)) := by
    rw [← hsub.tsum_eq, hsum.tsum_eq_zero_add]
    have hsum1 : Summable (fun m : ℕ ↦ taylorCoeff α (m + 3) * (x ^ (m + 2) - y ^ (m + 2))) := by
      simpa [Nat.add_assoc] using (summable_nat_add_iff 1).mpr hsum
    have htail1 :
        (∑' m : ℕ, taylorCoeff α (m + 1 + 2) * (x ^ (m + 1 + 1) - y ^ (m + 1 + 1))) =
          ∑' m : ℕ, taylorCoeff α (m + 3) * (x ^ (m + 2) - y ^ (m + 2)) :=
      tsum_congr fun m ↦ by congr 1
    rw [htail1, hsum1.tsum_eq_zero_add]
    have htail2 :
        (∑' m : ℕ, taylorCoeff α (m + 1 + 3) * (x ^ (m + 1 + 2) - y ^ (m + 1 + 2))) =
          ∑' m : ℕ, taylorCoeff α (m + 4) * (x ^ (m + 3) - y ^ (m + 3)) :=
      tsum_congr fun m ↦ by congr 1
    rw [htail2]
    simp only [Nat.zero_add, pow_one]
    ring
  have hdom := summable_expRobinFactor_sub_tail α x y
  have habs_le : ∀ m : ℕ,
      |taylorCoeff α (m + 4) * (x ^ (m + 3) - y ^ (m + 3))| ≤
        |taylorCoeff α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
          (|x| ^ (m + 2) + |y| ^ (m + 2)) * |x - y| := by
    intro m
    rw [abs_mul]
    have hp := abs_pow_sub_pow_le x y (m + 3)
    have hsub3 : m + 3 - 1 = m + 2 := by omega
    rw [hsub3] at hp
    calc
      |taylorCoeff α (m + 4)| * |x ^ (m + 3) - y ^ (m + 3)|
          ≤ |taylorCoeff α (m + 4)| *
              (((m + 3 : ℕ) : ℝ) * |x - y| * (|x| ^ (m + 2) + |y| ^ (m + 2))) := by gcongr
      _ = |taylorCoeff α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
            (|x| ^ (m + 2) + |y| ^ (m + 2)) * |x - y| := by ring
  have habs_sum :
      Summable (fun m : ℕ ↦ |taylorCoeff α (m + 4) * (x ^ (m + 3) - y ^ (m + 3))|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) habs_le hdom
  have hnorm_sum :
      Summable (fun m : ℕ ↦ ‖taylorCoeff α (m + 4) * (x ^ (m + 3) - y ^ (m + 3))‖) :=
    habs_sum.congr fun m ↦ (Real.norm_eq_abs _).symm
  have hterm2 :
      |taylorCoeff α 3 * (x ^ 2 - y ^ 2)| ≤ |taylorCoeff α 3| * (|x| + |y|) * |x - y| := by
    have hsq : x ^ 2 - y ^ 2 = (x + y) * (x - y) := by ring
    rw [hsq, abs_mul, abs_mul, ← mul_assoc]
    gcongr
    exact abs_add_le x y
  have htail_bound :
      |∑' m : ℕ, taylorCoeff α (m + 4) * (x ^ (m + 3) - y ^ (m + 3))| ≤
        ∑' m : ℕ, |taylorCoeff α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
          (|x| ^ (m + 2) + |y| ^ (m + 2)) * |x - y| := by
    calc
      |∑' m : ℕ, taylorCoeff α (m + 4) * (x ^ (m + 3) - y ^ (m + 3))|
          = ‖∑' m : ℕ, taylorCoeff α (m + 4) * (x ^ (m + 3) - y ^ (m + 3))‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖taylorCoeff α (m + 4) * (x ^ (m + 3) - y ^ (m + 3))‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
      _ = ∑' m : ℕ, |taylorCoeff α (m + 4) * (x ^ (m + 3) - y ^ (m + 3))| :=
            tsum_congr fun m ↦ Real.norm_eq_abs _
      _ ≤ _ := habs_sum.tsum_le_tsum habs_le hdom
  rw [hsplit]
  calc
    |taylorCoeff α 2 * (x - y) + taylorCoeff α 3 * (x ^ 2 - y ^ 2) +
        ∑' m : ℕ, taylorCoeff α (m + 4) * (x ^ (m + 3) - y ^ (m + 3))|
        ≤ |taylorCoeff α 2 * (x - y) + taylorCoeff α 3 * (x ^ 2 - y ^ 2)| +
            |∑' m : ℕ, taylorCoeff α (m + 4) * (x ^ (m + 3) - y ^ (m + 3))| := abs_add_le _ _
    _ ≤ (|taylorCoeff α 2 * (x - y)| + |taylorCoeff α 3 * (x ^ 2 - y ^ 2)|) +
            |∑' m : ℕ, taylorCoeff α (m + 4) * (x ^ (m + 3) - y ^ (m + 3))| := by
          gcongr
          exact abs_add_le _ _
    _ ≤ |taylorCoeff α 2| * |x - y| + |taylorCoeff α 3| * (|x| + |y|) * |x - y| +
            ∑' m : ℕ, |taylorCoeff α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
              (|x| ^ (m + 2) + |y| ^ (m + 2)) * |x - y| := by
          rw [abs_mul]
          linarith [hterm2, htail_bound]

/-! ### Factorial-Power Series Convergence and the Entire Function `R` -/

private theorem summable_master_factorial_pow (R : ℝ) (hR : 0 < R) :
    Summable (fun n : ℕ ↦ ((n + 5 : ℝ) ^ (((n + 5 : ℝ) / 2))) / (n.factorial : ℝ) * R ^ n) := by
  set f : ℕ → ℝ := fun n ↦ ((n + 5 : ℝ) ^ (((n + 5 : ℝ) / 2))) / (n.factorial : ℝ) * R ^ n
  have hf_pos : ∀ n : ℕ, 0 < f n := fun n ↦ by
    dsimp [f]
    positivity
  refine summable_of_ratio_norm_eventually_le (r := (1 : ℝ) / 2) (by norm_num) ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (7 * (2 * R * Real.exp (1 / 2)) ^ 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (hf_pos (n + 1)).le, Real.norm_of_nonneg (hf_pos n).le]
  have h5 : (0 : ℝ) < (n : ℝ) + 5 := by positivity
  have h6 : (0 : ℝ) < (n : ℝ) + 6 := by positivity
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hexp_ratio :
      (((n : ℝ) + 6) / ((n : ℝ) + 5)) ^ (((n : ℝ) + 5) / 2) ≤ Real.exp (1 / 2) := by
    have hbase : ((n : ℝ) + 6) / ((n : ℝ) + 5) ≤ Real.exp (1 / ((n : ℝ) + 5)) := by
      have heq : ((n : ℝ) + 6) / ((n : ℝ) + 5) = 1 / ((n : ℝ) + 5) + 1 := by
        field_simp
        ring
      rw [heq]
      exact Real.add_one_le_exp (1 / ((n : ℝ) + 5))
    calc
      (((n : ℝ) + 6) / ((n : ℝ) + 5)) ^ (((n : ℝ) + 5) / 2)
          ≤ (Real.exp (1 / ((n : ℝ) + 5))) ^ (((n : ℝ) + 5) / 2) :=
            Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ = Real.exp ((1 / ((n : ℝ) + 5)) * (((n : ℝ) + 5) / 2)) := by
        rw [← Real.exp_mul]
      _ = Real.exp (1 / 2) := by
        congr 1
        field_simp
  have hsplit_rpow :
      ((n : ℝ) + 6) ^ (((n : ℝ) + 6) / 2) =
        ((n : ℝ) + 6) ^ (((n : ℝ) + 5) / 2) * ((n : ℝ) + 6) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add h6]
    congr 1
    ring
  have hratio_eq :
      f (n + 1) =
        f n * (R / ((n : ℝ) + 1) * (((n : ℝ) + 6) / ((n : ℝ) + 5)) ^ (((n : ℝ) + 5) / 2) *
          ((n : ℝ) + 6) ^ ((1 : ℝ) / 2)) := by
    dsimp [f]
    have hn1 : ((n + 1 : ℕ) : ℝ) + 5 = (n : ℝ) + 6 := by push_cast; ring
    rw [hn1, hsplit_rpow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ,
      Real.div_rpow h6.le h5.le]
    have h5p : ((n : ℝ) + 5) ^ (((n : ℝ) + 5) / 2) ≠ 0 := (Real.rpow_pos_of_pos h5 _).ne'
    field_simp
  have hsqrt_le :
      2 * R * Real.exp (1 / 2) * ((n : ℝ) + 6) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) + 1 := by
    have hsq :
        (2 * R * Real.exp (1 / 2) * ((n : ℝ) + 6) ^ ((1 : ℝ) / 2)) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
      have hrp : (((n : ℝ) + 6) ^ ((1 : ℝ) / 2)) ^ 2 = (n : ℝ) + 6 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h6.le]
        norm_num
      rw [mul_pow, hrp]
      have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h7 : (n : ℝ) + 6 ≤ 7 * ((n : ℝ) + 1) := by linarith
      have hC : 7 * (2 * R * Real.exp (1 / 2)) ^ 2 ≤ (n : ℝ) + 1 := by linarith
      calc
        (2 * R * Real.exp (1 / 2)) ^ 2 * ((n : ℝ) + 6)
            ≤ (2 * R * Real.exp (1 / 2)) ^ 2 * (7 * ((n : ℝ) + 1)) := by gcongr
        _ = (7 * (2 * R * Real.exp (1 / 2)) ^ 2) * ((n : ℝ) + 1) := by ring
        _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) := by gcongr
        _ = ((n : ℝ) + 1) ^ 2 := by ring
    nlinarith [sq_nonneg ((n : ℝ) + 1 - 2 * R * Real.exp (1 / 2) * ((n : ℝ) + 6) ^ ((1 : ℝ) / 2)),
      Real.rpow_nonneg h6.le ((1 : ℝ) / 2), Real.exp_pos (1 / 2)]
  have hfactor_le :
      R / ((n : ℝ) + 1) * (((n : ℝ) + 6) / ((n : ℝ) + 5)) ^ (((n : ℝ) + 5) / 2) *
        ((n : ℝ) + 6) ^ ((1 : ℝ) / 2) ≤ 1 / 2 := by
    calc
      R / ((n : ℝ) + 1) * (((n : ℝ) + 6) / ((n : ℝ) + 5)) ^ (((n : ℝ) + 5) / 2) *
          ((n : ℝ) + 6) ^ ((1 : ℝ) / 2)
          ≤ R / ((n : ℝ) + 1) * Real.exp (1 / 2) * ((n : ℝ) + 6) ^ ((1 : ℝ) / 2) := by
            gcongr
      _ = (2 * R * Real.exp (1 / 2) * ((n : ℝ) + 6) ^ ((1 : ℝ) / 2)) / (2 * ((n : ℝ) + 1)) := by
            field_simp
      _ ≤ ((n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) := by gcongr
      _ = 1 / 2 := by field_simp
  rw [hratio_eq]
  nlinarith [hf_pos n]

/-- Coefficient `q_m = (4 / (m + 1)!) (m + 2)^{(m + 2) / 2}` of the entire function `R`. -/
noncomputable def qCoeff (m : ℕ) : ℝ :=
  4 / ((m + 1).factorial : ℝ) * ((m + 2 : ℝ) ^ (((m + 2 : ℝ) / 2)))

/-- Unapplied definitional equation for `qCoeff`. -/
theorem qCoeff_def :
    qCoeff = fun m : ℕ ↦ 4 / ((m + 1).factorial : ℝ) * ((m + 2 : ℝ) ^ (((m + 2 : ℝ) / 2))) := by
  rfl

/-- Evaluation formula for `qCoeff`. -/
@[simp]
theorem qCoeff_apply (m : ℕ) :
    qCoeff m = 4 / ((m + 1).factorial : ℝ) * ((m + 2 : ℝ) ^ (((m + 2 : ℝ) / 2))) := by rfl

/-- Positivity of `qCoeff m`. -/
theorem qCoeff_pos (m : ℕ) : 0 < qCoeff m := by
  rw [qCoeff_apply]
  have h1 : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))
  have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  exact mul_pos (div_pos (by norm_num) h1) (Real.rpow_pos_of_pos h2 _)

/-- The complex entire function `R(z) = ∑_{k=0}^∞ q_{k+3} z^k`. -/
noncomputable def entireR (z : ℂ) : ℂ :=
  ∑' k : ℕ, (qCoeff (k + 3) : ℂ) * z ^ k

/-- Unapplied definitional equation for `entireR`. -/
theorem entireR_def :
    entireR = fun z ↦ ∑' k : ℕ, (qCoeff (k + 3) : ℂ) * z ^ k := by rfl

/-- Evaluation formula for `entireR`. -/
@[simp]
theorem entireR_apply (z : ℂ) :
    entireR z = ∑' k : ℕ, (qCoeff (k + 3) : ℂ) * z ^ k := by rfl

/-- The real restriction `x ↦ ∑_{k=0}^∞ q_{k+3} x^k` of `R`. -/
noncomputable def entireRReal (x : ℝ) : ℝ :=
  ∑' k : ℕ, qCoeff (k + 3) * x ^ k

/-- Unapplied definitional equation for `entireRReal`. -/
theorem entireRReal_def :
    entireRReal = fun x ↦ ∑' k : ℕ, qCoeff (k + 3) * x ^ k := by rfl

/-- Evaluation formula for `entireRReal`. -/
@[simp]
theorem entireRReal_apply (x : ℝ) :
    entireRReal x = ∑' k : ℕ, qCoeff (k + 3) * x ^ k := by rfl

/-- Absolute summability of the real power series defining `entireRReal`. -/
theorem summable_qCoeff_mul_pow (x : ℝ) :
    Summable (fun k : ℕ ↦ qCoeff (k + 3) * x ^ k) := by
  set R := max |x| 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdom :
      Summable (fun k : ℕ ↦
        4 * (((k + 5 : ℝ) ^ (((k + 5 : ℝ) / 2))) / (k.factorial : ℝ) * R ^ k)) :=
    (summable_master_factorial_pow R hR).mul_left 4
  refine Summable.of_norm_bounded hdom fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (qCoeff_pos (k + 3)), abs_pow, qCoeff_apply]
  have hk3 : ((k + 3 : ℕ) : ℝ) + 2 = (k : ℝ) + 5 := by push_cast; ring
  rw [hk3]
  have hfac : (k.factorial : ℝ) ≤ ((k + 3 + 1).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hdiv :
      4 / ((k + 3 + 1).factorial : ℝ) ≤ 4 / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac
  have hpow : |x| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg x) (le_max_left _ _) k
  have hrp : 0 ≤ ((k : ℝ) + 5) ^ (((k : ℝ) + 5) / 2) := Real.rpow_nonneg (by positivity) _
  calc
    4 / ((k + 3 + 1).factorial : ℝ) * ((k : ℝ) + 5) ^ (((k : ℝ) + 5) / 2) * |x| ^ k
        ≤ 4 / (k.factorial : ℝ) * ((k : ℝ) + 5) ^ (((k : ℝ) + 5) / 2) * R ^ k := by gcongr
    _ = 4 * (((k : ℝ) + 5) ^ (((k : ℝ) + 5) / 2) / (k.factorial : ℝ) * R ^ k) := by ring

/-- Summability of the complex power series defining `entireR`. -/
theorem summable_qCoeff_complex (z : ℂ) :
    Summable (fun k : ℕ ↦ (qCoeff (k + 3) : ℂ) * z ^ k) := by
  refine Summable.of_norm ?_
  have h := summable_qCoeff_mul_pow ‖z‖
  refine h.congr fun k ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (qCoeff_pos (k + 3)).le]

/-- The power series `entireR` defines an entire (holomorphic on all of `ℂ`) function. -/
theorem differentiable_entireR : Differentiable ℂ entireR := by
  let c : ℕ → ℂ := fun k ↦ (qCoeff (k + 3) : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad_ge : ∀ r : NNReal, (r : ENNReal) ≤ p.radius := by
    intro r
    have hsum : Summable (fun k : ℕ ↦ ‖p k‖ * (r : ℝ) ^ k) := by
      refine (summable_qCoeff_mul_pow (r : ℝ)).congr fun k ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      dsimp only [c]
      rw [Complex.norm_real, Real.norm_of_nonneg (qCoeff_pos (k + 3)).le]
    exact p.le_radius_of_summable_norm hsum
  have hrad : p.radius = ⊤ := by
    by_contra hne
    set r : NNReal := p.radius.toNNReal
    have hr : (r : ENNReal) = p.radius := ENNReal.coe_toNNReal hne
    have hle : ((r + 1 : NNReal) : ENNReal) ≤ (r : ENNReal) := hr ▸ hrad_ge (r + 1)
    have hle' : r + 1 ≤ r := ENNReal.coe_le_coe.mp hle
    exact not_lt_of_ge hle' (lt_add_of_pos_right r zero_lt_one)
  have hfps : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    simpa [hrad] using p.hasFPowerSeriesOnBall (by simp [hrad])
  have hdiff : DifferentiableOn ℂ p.sum Set.univ := by
    simpa [Metric.eball_top] using hfps.differentiableOn
  have heq : p.sum = entireR := by
    ext z
    simp only [FormalMultilinearSeries.sum, entireR_apply, p,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, c]
  rw [← heq]
  exact differentiableOn_univ.mp hdiff

/-- Compatibility of `entireR` and `entireRReal` on real inputs. -/
theorem entireR_ofReal (x : ℝ) : entireR (x : ℂ) = (entireRReal x : ℂ) := by
  simp only [entireR_apply, entireRReal_apply]
  rw [Complex.ofReal_tsum]
  congr 1
  ext k
  push_cast
  rfl

/-- Positivity of `entireRReal x` for `x ≥ 0`. -/
theorem entireRReal_pos {x : ℝ} (hx : 0 ≤ x) : 0 < entireRReal x := by
  rw [entireRReal_apply]
  have hsum := summable_qCoeff_mul_pow x
  have h0 : 0 < qCoeff 3 * x ^ 0 := by
    simpa using qCoeff_pos 3
  have hle : qCoeff 3 * x ^ 0 ≤ ∑' k : ℕ, qCoeff (k + 3) * x ^ k :=
    hsum.le_tsum 0 fun k _ ↦ mul_nonneg (qCoeff_pos (k + 3)).le (pow_nonneg hx k)
  linarith

/-- Monotonicity of `entireRReal` on `[0, ∞)`. -/
theorem entireRReal_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    entireRReal x ≤ entireRReal y := by
  rw [entireRReal_apply, entireRReal_apply]
  refine (summable_qCoeff_mul_pow x).tsum_le_tsum (fun k ↦ ?_) (summable_qCoeff_mul_pow y)
  have hpos := (qCoeff_pos (k + 3)).le
  gcongr

/-- Coefficient `a_n = (n + 3)^{(n + 1) / 2} / n!` from the a priori continuity estimate. -/
noncomputable def aCoeff (n : ℕ) : ℝ :=
  ((n + 3 : ℝ) ^ (((n + 1 : ℝ) / 2))) / (n.factorial : ℝ)

/-- Unapplied definitional equation for `aCoeff`. -/
theorem aCoeff_def :
    aCoeff = fun n : ℕ ↦ ((n + 3 : ℝ) ^ (((n + 1 : ℝ) / 2))) / (n.factorial : ℝ) := by rfl

/-- Evaluation formula for `aCoeff`. -/
@[simp]
theorem aCoeff_apply (n : ℕ) :
    aCoeff n = ((n + 3 : ℝ) ^ (((n + 1 : ℝ) / 2))) / (n.factorial : ℝ) := by rfl

/-- Convergence of the power series with coefficients `aCoeff`. -/
theorem summable_aCoeff_mul_pow (x : ℝ) :
    Summable (fun n : ℕ ↦ aCoeff n * x ^ n) := by
  set R := max |x| 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine Summable.of_norm_bounded (summable_master_factorial_pow R hR) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, aCoeff_apply]
  have ha_nonneg : 0 ≤ ((n + 3 : ℝ) ^ (((n + 1 : ℝ) / 2))) / (n.factorial : ℝ) := by positivity
  rw [abs_of_nonneg ha_nonneg]
  have hbase : (n + 3 : ℝ) ^ (((n + 1 : ℝ) / 2)) ≤ (n + 5 : ℝ) ^ (((n + 5 : ℝ) / 2)) := by
    calc
      (n + 3 : ℝ) ^ (((n + 1 : ℝ) / 2))
          ≤ (n + 5 : ℝ) ^ (((n + 1 : ℝ) / 2)) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ ≤ (n + 5 : ℝ) ^ (((n + 5 : ℝ) / 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hpow : |x| ^ n ≤ R ^ n := pow_le_pow_left₀ (abs_nonneg x) (le_max_left _ _) n
  gcongr

/-- Convergence of the first uniqueness-estimate series. -/
theorem summable_sec5_X_series (C M : ℝ) :
    Summable (fun m : ℕ ↦
      (2 / ((m + 2).factorial : ℝ)) * (C * M) ^ (m + 1) * ((m + 2 : ℝ) ^ ((m : ℝ) / 2))) := by
  set R := max |C * M| 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdom :
      Summable (fun m : ℕ ↦
        (2 * R) * (((m + 5 : ℝ) ^ (((m + 5 : ℝ) / 2))) / (m.factorial : ℝ) * R ^ m)) :=
    (summable_master_factorial_pow R hR).mul_left (2 * R)
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
  have h1 : 0 ≤ 2 / ((m + 2).factorial : ℝ) := by positivity
  have h2 : 0 ≤ (m + 2 : ℝ) ^ ((m : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  rw [abs_of_nonneg h1, abs_of_nonneg h2]
  have hfac : (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right m 2))
  have hdiv : 2 / ((m + 2).factorial : ℝ) ≤ 2 / (m.factorial : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos m)) hfac
  have hpow : |C * M| ^ (m + 1) ≤ R ^ (m + 1) :=
    pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) (m + 1)
  have hrp : (m + 2 : ℝ) ^ ((m : ℝ) / 2) ≤ (m + 5 : ℝ) ^ (((m + 5 : ℝ) / 2)) := by
    calc
      (m + 2 : ℝ) ^ ((m : ℝ) / 2)
          ≤ (m + 5 : ℝ) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ ≤ (m + 5 : ℝ) ^ (((m + 5 : ℝ) / 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc
    2 / ((m + 2).factorial : ℝ) * |C * M| ^ (m + 1) * (m + 2 : ℝ) ^ ((m : ℝ) / 2)
        ≤ 2 / (m.factorial : ℝ) * R ^ (m + 1) * (m + 5 : ℝ) ^ (((m + 5 : ℝ) / 2)) := by gcongr
    _ = (2 * R) * (((m + 5 : ℝ) ^ (((m + 5 : ℝ) / 2))) / (m.factorial : ℝ) * R ^ m) := by
      rw [pow_succ]
      ring

/-- Convergence of the second uniqueness-estimate series. -/
theorem summable_sec5_Y_series (C M : ℝ) :
    Summable (fun m : ℕ ↦
      2 * ((m + 1 : ℕ) : ℝ) * (2 / ((m + 2).factorial : ℝ)) * (C * M) ^ (m + 1) *
        ((m + 2 : ℝ) ^ ((m : ℝ) / 2))) := by
  set R := max |C * M| 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdom :
      Summable (fun m : ℕ ↦
        (4 * R) * (((m + 5 : ℝ) ^ (((m + 5 : ℝ) / 2))) / (m.factorial : ℝ) * R ^ m)) :=
    (summable_master_factorial_pow R hR).mul_left (4 * R)
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow]
  have h0 : 0 ≤ (2 : ℝ) := by norm_num
  have hm1 : 0 ≤ ((m + 1 : ℕ) : ℝ) := by positivity
  have h1 : 0 ≤ 2 / ((m + 2).factorial : ℝ) := by positivity
  have h2 : 0 ≤ (m + 2 : ℝ) ^ ((m : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  rw [abs_of_nonneg h0, abs_of_nonneg hm1, abs_of_nonneg h1, abs_of_nonneg h2]
  have hfac_le : ((m + 1 : ℕ) : ℝ) / ((m + 2).factorial : ℝ) ≤ 1 / (m.factorial : ℝ) := by
    have hmpos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h2pos : (0 : ℝ) < ((m + 2).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (m + 2))
    rw [div_le_div_iff₀ h2pos hmpos]
    have hfact : ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) = ((m + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rfl
    rw [hfact, one_mul]
    exact Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ (m + 1)))
  have hpow : |C * M| ^ (m + 1) ≤ R ^ (m + 1) :=
    pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) (m + 1)
  have hrp : (m + 2 : ℝ) ^ ((m : ℝ) / 2) ≤ (m + 5 : ℝ) ^ (((m + 5 : ℝ) / 2)) := by
    calc
      (m + 2 : ℝ) ^ ((m : ℝ) / 2)
          ≤ (m + 5 : ℝ) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ ≤ (m + 5 : ℝ) ^ (((m + 5 : ℝ) / 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc
    2 * ((m + 1 : ℕ) : ℝ) * (2 / ((m + 2).factorial : ℝ)) * |C * M| ^ (m + 1) *
        (m + 2 : ℝ) ^ ((m : ℝ) / 2)
        = 4 * (((m + 1 : ℕ) : ℝ) / ((m + 2).factorial : ℝ)) * |C * M| ^ (m + 1) *
            (m + 2 : ℝ) ^ ((m : ℝ) / 2) := by ring
    _ ≤ 4 * (1 / (m.factorial : ℝ)) * R ^ (m + 1) * (m + 5 : ℝ) ^ (((m + 5 : ℝ) / 2)) := by
          gcongr
    _ = (4 * R) * (((m + 5 : ℝ) ^ (((m + 5 : ℝ) / 2))) / (m.factorial : ℝ) * R ^ m) := by
      rw [pow_succ]
      ring

end Papers.arxiv_2603_00339

end
