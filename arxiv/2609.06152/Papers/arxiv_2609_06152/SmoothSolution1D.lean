module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, "The Levin Method for the
   Summation of One-dimensional and Multidimensional Infinite Series", arXiv:2609.06152,
   https://arxiv.org/abs/2609.06152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Interval.Set.Defs
public import Papers.arxiv_2609_06152.SeriesFunctionalEq
public import Papers.arxiv_2609_06152.SmoothSeriesCalculus

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Compact

/-!
# Smooth Non-Oscillatory Solution: Existence, Uniqueness, and Series Representation

This module formalizes the existence, uniqueness, boundary vanishing, and conditionally
convergent series representation of the distinguished smooth non-oscillatory solution to the
constant-ratio Levin functional equation, in both one-dimensional and parameterized forms,
under standard Lean axioms.

## Main declarations

* `levinT_eq_levinMapT`: identification of `levinT` and `levinMapT`.
* `invShiftPullback`, `functionalEq_iff_differenceEq_at`, `differenceEq_iff_functionalEq_at`,
  `functionalEq_iff_differenceEq`: the change of variable `x = 1 / (1 - t)` conjugating the
  functional equation on `[0, 1)` to the unit-shift difference equation on `[1, ∞)`.
* `norm_invShiftPullback_le`, `isBigO_invShiftPullback`,
  `norm_derivWithin_invShiftPullback_le`, `isBigO_deriv_invShiftPullback`: the `O(x⁻¹)` and
  `O(x⁻²)` asymptotic decay bounds for `h(x) = g(1 - 1 / x)` and `h'(x)`.
* `norm_geom_sum_le_of_norm_eq_one`, `tendsto_sum_pow_mul_of_summable_diff`,
  `exists_differenceEq_solution_of_smooth`: bounded geometric partial sums on the unit circle,
  summation-by-parts convergence, and construction of the difference-equation solution.
* `eq_zero_of_homogeneous_functionalEq`, `unique_continuous_solution_1D`,
  `unique_continuous_solution_param`, `zero_face_of_smooth_solution_param`: uniqueness among
  continuous solutions on `[0, 1]` and preservation of vanishing parameter faces.
* `existsUnique_smooth_solution_param`, `existsUnique_smooth_solution_param_exp`: parameterized
  smooth existence, uniqueness, series representation, and zero-face preservation on
  `[0, 1] × K`.
* `thm_smooth_solution_unit_circle`, `thm_smooth_solution`,
  `existsUnique_smooth_solution_Icc`, `thm_smooth_solution_nonvacuous`: one-dimensional smooth
  existence, uniqueness, boundary vanishing, series formula, `ExistsUnique` subtype packaging,
  and joint hypothesis non-vacuity witness.

## Source correspondence

Subsection 3.1 (`\label{ThmSmoothSolution}`, `\label{ConstFuncEq}`,
`\label{SmoothSolutionSeries}`, `\label{DifferenceEq}`, lines 404--518) and the parameterized
step invoked in Subsections 4.2 and 4.4 (lines 996--1010 and 1330--1336) of David Levin,
`arXiv:2609.06152`.
-/

public section

namespace Papers.arxiv_2609_06152

open Set Filter Function
open Complex (exp I)
open scoped ContDiff Topology

/-! ### Identification of `levinT` and `levinMapT` -/

/-- Equality between the Möbius contraction maps `levinT` and `levinMapT`. -/
theorem levinT_eq_levinMapT : levinT = levinMapT := by
  funext t
  rw [levinT_def, levinMapT_def]

private theorem levinT_iterate_mem_Ico (n : ℕ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    levinT^[n] t ∈ Ico (0 : ℝ) 1 := by
  induction n with
  | zero => simpa using ht
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact levinT_mapsTo_Ico ih

private theorem levinT_iterate_mem_Icc (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    levinT^[n] t ∈ Icc (0 : ℝ) 1 := by
  rw [levinT_eq_levinMapT]
  exact levinMapT_iterate_mem_Icc n ht

private theorem levinT_iterate_one (n : ℕ) : levinT^[n] 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, levinT_one]

/-! ### Change of Variable `x = 1 / (1 - t)` and Decay Estimates -/

/-- Pullback `v(x) = f(1 - 1 / x)` transporting functions on `[0, 1)` to `[1, ∞)` under
`x = 1 / (1 - t)`. -/
noncomputable def invShiftPullback (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  f (1 - 1 / x)

/-- Unapplied definitional equation for `invShiftPullback`. -/
theorem invShiftPullback_def (f : ℝ → ℂ) :
    invShiftPullback f = fun x : ℝ ↦ f (1 - 1 / x) := by
  rfl

/-- Pointwise evaluation of `invShiftPullback`. -/
@[simp, grind =]
theorem invShiftPullback_apply (f : ℝ → ℂ) (x : ℝ) :
    invShiftPullback f x = f (1 - x⁻¹) := by
  rw [invShiftPullback_def]
  dsimp only
  rw [one_div]

/-- For `t ∈ [0, 1)`, the transformed variable `x = levinA t = 1 / (1 - t)` satisfies `x ≥ 1`. -/
theorem one_le_levinA {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 1 ≤ levinA t := by
  have hpos : 0 < 1 - t := sub_pos.2 ht.2
  rw [levinA_apply, ← one_div, one_le_div hpos]
  linarith [ht.1]

/-- Shift identity `1 - 1 / (levinA t + n) = levinT^[n] t` for `t < 1` and `n : ℕ`. -/
theorem one_sub_inv_levinA_add_nat {t : ℝ} (ht : t < 1) (n : ℕ) :
    1 - 1 / (levinA t + n) = levinT^[n] t := by
  have hpos : 0 < 1 - t := sub_pos.2 ht
  have hden : 0 < 1 + (n : ℝ) * (1 - t) := by positivity
  rw [levinA_apply, levinT_iterate t ht.le n]
  field_simp [hpos.ne', hden.ne']

/-- Inversion identity `1 - 1 / levinA t = t` for `t < 1`. -/
theorem one_sub_inv_levinA {t : ℝ} (ht : t < 1) : 1 - 1 / levinA t = t := by
  have h := one_sub_inv_levinA_add_nat ht 0
  rwa [Nat.cast_zero, add_zero, Function.iterate_zero_apply] at h

/-- Unit-shift identity `1 - 1 / (levinA t + 1) = levinT t` for `t < 1`. -/
theorem one_sub_inv_levinA_add_one {t : ℝ} (ht : t < 1) :
    1 - 1 / (levinA t + 1) = levinT t := by
  simpa using one_sub_inv_levinA_add_nat ht 1

/-- For `x ≥ 1`, the inverse coordinate `t = 1 - 1 / x` belongs to `[0, 1)`. -/
theorem one_sub_inv_mem_Ico {x : ℝ} (hx : 1 ≤ x) : 1 - 1 / x ∈ Ico (0 : ℝ) 1 := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hdiv_pos : 0 < 1 / x := one_div_pos.2 hx0
  have hdiv_le : 1 / x ≤ 1 := div_le_one_of_le₀ hx hx0.le
  exact ⟨by linarith, by linarith⟩

/-- Right-inverse identity `levinA (1 - 1 / x) = x` for `x ≠ 0`. -/
theorem levinA_one_sub_inv {x : ℝ} (hx : x ≠ 0) : levinA (1 - 1 / x) = x := by
  rw [levinA_apply, ← one_div]
  field_simp [hx]
  ring

/-- Iteration identity `1 - 1 / (x + n) = levinT^[n] (1 - 1 / x)` for `x ≥ 1`. -/
theorem one_sub_inv_add_nat_eq_levinT_iterate {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 - 1 / (x + n) = levinT^[n] (1 - 1 / x) := by
  have hx0 : x ≠ 0 := (lt_of_lt_of_le zero_lt_one hx).ne'
  have ht : 1 - 1 / x < 1 := (one_sub_inv_mem_Ico hx).2
  simpa [levinA_one_sub_inv hx0] using one_sub_inv_levinA_add_nat ht n

/-- Unit-shift identity `1 - 1 / (x + 1) = levinT (1 - 1 / x)` for `x ≥ 1`. -/
theorem one_sub_inv_add_one_eq_levinT {x : ℝ} (hx : 1 ≤ x) :
    1 - 1 / (x + 1) = levinT (1 - 1 / x) := by
  simpa using one_sub_inv_add_nat_eq_levinT_iterate hx 1

/-- Pointwise equivalence at `t ∈ [0, 1)` between the functional equation and the unit-shift
difference equation at `x = levinA t ≥ 1`. -/
theorem functionalEq_iff_differenceEq_at {z : ℂ} {u g : ℝ → ℂ} {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    z * u (levinT t) - u t = g t ↔
      z * invShiftPullback u (levinA t + 1) - invShiftPullback u (levinA t) =
        invShiftPullback g (levinA t) := by
  have h0 : 1 - (levinA t)⁻¹ = t := by
    rw [← one_div]
    exact one_sub_inv_levinA ht.2
  have h1 : 1 - (levinA t + 1)⁻¹ = levinT t := by
    rw [← one_div]
    exact one_sub_inv_levinA_add_one ht.2
  simp only [invShiftPullback_apply, h0, h1]

/-- Pointwise equivalence at `x ≥ 1` between the unit-shift difference equation and the
functional equation at `t = 1 - 1 / x ∈ [0, 1)`. -/
theorem differenceEq_iff_functionalEq_at {z : ℂ} {u g : ℝ → ℂ} {x : ℝ} (hx : 1 ≤ x) :
    z * invShiftPullback u (x + 1) - invShiftPullback u x = invShiftPullback g x ↔
      z * u (levinT (1 - 1 / x)) - u (1 - 1 / x) = g (1 - 1 / x) := by
  have h1 : 1 - (x + 1)⁻¹ = levinT (1 - 1 / x) := by
    rw [← one_div (x + 1)]
    exact one_sub_inv_add_one_eq_levinT hx
  simp only [invShiftPullback_apply, h1, one_div]

/-- Global equivalence between the functional equation on `[0, 1)` and the unit-shift
difference equation on `[1, ∞)`. -/
theorem functionalEq_iff_differenceEq {z : ℂ} {u g : ℝ → ℂ} :
    (∀ t ∈ Ico (0 : ℝ) 1, z * u (levinT t) - u t = g t) ↔
      (∀ x : ℝ, 1 ≤ x →
        z * invShiftPullback u (x + 1) - invShiftPullback u x = invShiftPullback g x) := by
  constructor
  · intro hu x hx
    exact (differenceEq_iff_functionalEq_at hx).2 (hu (1 - 1 / x) (one_sub_inv_mem_Ico hx))
  · intro hv t ht
    exact (functionalEq_iff_differenceEq_at ht).2 (hv (levinA t) (one_le_levinA ht))

/-- Uniform `O(x⁻¹)` bound on `[1, ∞)` for `h(x) = g(1 - 1 / x)` when `g ∈ C^∞([0, 1])`
satisfies `g 1 = 0`. -/
theorem norm_invShiftPullback_le {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1)) (hg1 : g 1 = 0) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x → ‖invShiftPullback g x‖ ≤ C * x⁻¹ := by
  let g' : ℝ × Unit → ℂ := fun p ↦ g p.1
  have hg' : ContDiffOn ℝ ∞ g' (Icc (0 : ℝ) 1 ×ˢ (univ : Set Unit)) :=
    hg.comp contDiffOn_fst fun p hp ↦ hp.1
  have hvan : VanishesOrderInFst 0 g' (univ : Set Unit) := by
    rw [vanishesOrderInFst_iff]
    intro j hj _ _
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    simpa [g'] using hg1
  obtain ⟨C, hC0, hC⟩ :=
    norm_le_mul_one_sub_pow_of_vanishesOrderInFst isCompact_univ uniqueDiffOn_univ hg' hvan
  refine ⟨C, hC0, fun x hx ↦ ?_⟩
  have ht : 1 - 1 / x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (one_sub_inv_mem_Ico hx)
  have hb := hC (1 - 1 / x) ht () (mem_univ _)
  simpa [g', invShiftPullback_apply, one_div, sub_sub_cancel] using hb

/-- Asymptotic `O(x⁻¹)` decay as `x → ∞` for `h(x) = g(1 - 1 / x)`. -/
theorem isBigO_invShiftPullback {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1)) (hg1 : g 1 = 0) :
    invShiftPullback g =O[atTop] fun x : ℝ ↦ x⁻¹ := by
  obtain ⟨C, _, hC⟩ := norm_invShiftPullback_le hg hg1
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hxinv : 0 ≤ x⁻¹ := inv_nonneg.2 ( zero_le_one.trans hx )
  simpa [Real.norm_of_nonneg hxinv] using hC x hx

private theorem hasDerivWithinAt_invShiftPullback {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1)) {x : ℝ} (hx : 1 ≤ x) :
    HasDerivWithinAt (invShiftPullback g)
      ((x ^ 2)⁻¹ • derivWithin g (Icc (0 : ℝ) 1) (1 - x⁻¹)) (Ici (1 : ℝ)) x := by
  have hx0 : x ≠ 0 := (lt_of_lt_of_le zero_lt_one hx).ne'
  have hφ : HasDerivAt (fun y : ℝ ↦ 1 - y⁻¹) ((x ^ 2)⁻¹) x := by
    simpa using (hasDerivAt_inv hx0).const_sub (1 : ℝ)
  have hmaps : MapsTo (fun y : ℝ ↦ 1 - y⁻¹) (Ici (1 : ℝ)) (Icc (0 : ℝ) 1) := by
    intro y hy
    simpa [one_div] using Ico_subset_Icc_self (one_sub_inv_mem_Ico hy)
  have hg_d : HasDerivWithinAt g (derivWithin g (Icc (0 : ℝ) 1) (1 - x⁻¹))
      (Icc (0 : ℝ) 1) (1 - x⁻¹) :=
    ((hg.differentiableOn (by simp)) (1 - x⁻¹) (hmaps hx)).hasDerivWithinAt
  simpa [Function.comp_def, invShiftPullback_def, one_div] using
    hg_d.scomp x hφ.hasDerivWithinAt hmaps

/-- Uniform `O(x⁻²)` derivative bound on `[1, ∞)` for `h(x) = g(1 - 1 / x)` when
`g ∈ C^∞([0, 1])`. -/
theorem norm_derivWithin_invShiftPullback_le {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1)) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      ‖derivWithin (invShiftPullback g) (Ici (1 : ℝ)) x‖ ≤ C * (x ^ 2)⁻¹ := by
  have hg'_cont : ContinuousOn (derivWithin g (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    (((hg.fderivWithin uniqueDiffOn_Icc_zero_one (m := ∞) (by simp)).clm_apply
      contDiffOn_const).congr fun _ _ ↦ rfl).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  refine ⟨max B 0, le_max_right B 0, fun x hx ↦ ?_⟩
  have hd := (hasDerivWithinAt_invShiftPullback hg hx).derivWithin (uniqueDiffOn_Ici 1 x hx)
  have ht : 1 - x⁻¹ ∈ Icc (0 : ℝ) 1 := by
    simpa [one_div] using Ico_subset_Icc_self (one_sub_inv_mem_Ico hx)
  have hsq : 0 ≤ (x ^ 2)⁻¹ := by positivity
  rw [hd, norm_smul, Real.norm_of_nonneg hsq, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB _ ht).trans (le_max_left B 0)) hsq

/-- Asymptotic `O(x⁻²)` derivative decay as `x → ∞` for `h'(x)` where `h(x) = g(1 - 1 / x)`. -/
theorem isBigO_deriv_invShiftPullback {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1)) :
    deriv (invShiftPullback g) =O[atTop] fun x : ℝ ↦ (x ^ 2)⁻¹ := by
  obtain ⟨C, _, hC⟩ := norm_derivWithin_invShiftPullback_le hg
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hd_within := hasDerivWithinAt_invShiftPullback hg hx.le
  have hd_at : HasDerivAt (invShiftPullback g)
      ((x ^ 2)⁻¹ • derivWithin g (Icc (0 : ℝ) 1) (1 - x⁻¹)) x :=
    hd_within.hasDerivAt (Ici_mem_nhds hx)
  have heq : deriv (invShiftPullback g) x =
      derivWithin (invShiftPullback g) (Ici (1 : ℝ)) x := by
    rw [hd_at.deriv, hd_within.derivWithin (uniqueDiffOn_Ici 1 x hx.le)]
  have hsq : 0 ≤ (x ^ 2)⁻¹ := by positivity
  rw [heq, Real.norm_of_nonneg hsq]
  exact hC x hx.le

/-! ### Summation by Parts and Difference-Equation Convergence -/

/-- Uniform bound `‖∑_{n < N} z^n‖ ≤ 2 / ‖z - 1‖` for `z : ℂ` on the unit circle away from `1`. -/
theorem norm_geom_sum_le_of_norm_eq_one {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, z ^ n‖ ≤ 2 / ‖z - 1‖ := by
  have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.2 hz_ne
  have hsub_pos : 0 < ‖z - 1‖ := norm_pos_iff.2 hsub_ne
  have hmul : (∑ n ∈ Finset.range N, z ^ n) = (z ^ N - 1) / (z - 1) := by
    rw [eq_div_iff hsub_ne]
    exact geom_sum_mul z N
  rw [hmul, norm_div]
  refine div_le_div_of_nonneg_right ?_ hsub_pos.le
  calc ‖z ^ N - 1‖
      ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num

private theorem sum_pow_mul_by_parts (z : ℂ) (a : ℕ → ℂ) (M : ℕ) :
    (∑ k ∈ Finset.range (M + 1), z ^ k * a k) =
      (∑ j ∈ Finset.range (M + 1), z ^ j) * a M -
        ∑ k ∈ Finset.range M, (∑ j ∈ Finset.range (k + 1), z ^ j) * (a (k + 1) - a k) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ (fun k ↦ z ^ k * a k) (M + 1), ih,
      Finset.sum_range_succ (fun k ↦ (∑ j ∈ Finset.range (k + 1), z ^ j) * (a (k + 1) - a k)) M,
      Finset.sum_range_succ (fun j ↦ z ^ j) (M + 1)]
    ring

/-- Summation-by-parts (Dirichlet-type) convergence: if `‖z‖ = 1`, `z ≠ 1`, `a n → 0`, and
`∑ ‖a (n + 1) - a n‖ < ∞`, then the partial sums `∑_{n < N} z^n a_n` converge in `ℂ`. -/
theorem tendsto_sum_pow_mul_of_summable_diff {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1)
    {a : ℕ → ℂ} (ha0 : Tendsto a atTop (𝓝 0))
    (hdiff : Summable fun n : ℕ ↦ ‖a (n + 1) - a n‖) :
    ∃ L : ℂ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, z ^ n * a n) atTop (𝓝 L) := by
  let S : ℕ → ℂ := fun m ↦ ∑ j ∈ Finset.range m, z ^ j
  let b : ℕ → ℂ := fun k ↦ S (k + 1) * (a (k + 1) - a k)
  have hS_le : ∀ m : ℕ, ‖S m‖ ≤ 2 / ‖z - 1‖ := norm_geom_sum_le_of_norm_eq_one hz_norm hz_ne
  have hb_sum : Summable b := by
    refine Summable.of_norm_bounded (hdiff.mul_left (2 / ‖z - 1‖)) fun k ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hS_le (k + 1)) (norm_nonneg _)
  have hterm1 : Tendsto (fun M : ℕ ↦ S (M + 1) * a M) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun M : ℕ ↦ (2 / ‖z - 1‖) * ‖a M‖)
      (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hS_le (M + 1)) (norm_nonneg _)
    · simpa only [norm_zero, mul_zero] using ha0.norm.const_mul (2 / ‖z - 1‖)
  have hsucc : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (M + 1), z ^ k * a k)
      atTop (𝓝 (-(∑' k : ℕ, b k))) := by
    have hsub := hterm1.sub hb_sum.hasSum.tendsto_sum_nat
    rw [zero_sub] at hsub
    exact hsub.congr fun M ↦ (sum_pow_mul_by_parts z a M).symm
  exact ⟨-(∑' k : ℕ, b k), (tendsto_add_atTop_iff_nat 1).1 hsucc⟩

private theorem summable_norm_diff_invShiftPullback {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1)) {x : ℝ} (hx : 1 ≤ x) :
    Summable fun n : ℕ ↦ ‖invShiftPullback g (x + (n + 1 : ℕ)) - invShiftPullback g (x + n)‖ := by
  obtain ⟨C, hC0, hC⟩ := norm_derivWithin_invShiftPullback_le hg
  have hmaj : Summable fun n : ℕ ↦ C / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have hp : Summable fun n : ℕ ↦ C * (1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left C
    exact ((summable_nat_add_iff 1).2 hp).congr fun n ↦ by ring
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
  let a : ℝ := x + n
  let b : ℝ := x + (n + 1 : ℕ)
  have ha1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have han1 : (n + 1 : ℕ) ≤ a := by
    dsimp [a]; push_cast; linarith
  have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
  have hsub_Ici : Icc a b ⊆ Ici (1 : ℝ) := fun y hy ↦ ha1.trans hy.1
  have hf_d : ∀ y ∈ Icc a b,
      HasDerivWithinAt (invShiftPullback g)
        ((y ^ 2)⁻¹ • derivWithin g (Icc (0 : ℝ) 1) (1 - y⁻¹)) (Icc a b) y :=
    fun y hy ↦ (hasDerivWithinAt_invShiftPullback hg (hsub_Ici hy)).mono hsub_Ici
  have hf_b : ∀ y ∈ Icc a b,
      ‖(y ^ 2)⁻¹ • derivWithin g (Icc (0 : ℝ) 1) (1 - y⁻¹)‖ ≤
        C / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    intro y hy
    have hy1 : 1 ≤ y := hsub_Ici hy
    have hyn : ((n + 1 : ℕ) : ℝ) ≤ y := han1.trans hy.1
    have hd_eq := (hasDerivWithinAt_invShiftPullback hg hy1).derivWithin (uniqueDiffOn_Ici 1 y hy1)
    rw [← hd_eq]
    refine (hC y hy1).trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hyn 2)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf_d hf_b (convex_Icc a b)
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
  rw [hba, norm_one, mul_one] at hmvt
  exact hmvt

/-- Construction of the difference-equation solution `v(x) = -∑_{n=0}^∞ z^n h(x + n)` on
`[1, ∞)` via summation by parts for `g ∈ C^∞([0, 1])` with `g 1 = 0`. -/
theorem exists_differenceEq_solution_of_smooth {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1)
    {g : ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1)) (hg1 : g 1 = 0) :
    ∃ v : ℝ → ℂ,
      (∀ x : ℝ, 1 ≤ x →
        Tendsto (fun N : ℕ ↦ -(∑ n ∈ Finset.range N, z ^ n * invShiftPullback g (x + n)))
          atTop (𝓝 (v x))) ∧
      (∀ x : ℝ, 1 ≤ x → z * v (x + 1) - v x = invShiftPullback g x) := by
  classical
  have hconv : ∀ x : ℝ, 1 ≤ x →
      ∃ L : ℂ, Tendsto
        (fun N : ℕ ↦ -(∑ n ∈ Finset.range N, z ^ n * invShiftPullback g (x + n)))
        atTop (𝓝 L) := by
    intro x hx
    obtain ⟨C, _, hC⟩ := norm_invShiftPullback_le hg hg1
    have ha0 : Tendsto (fun n : ℕ ↦ invShiftPullback g (x + n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ hC (x + n) (by linarith [Nat.cast_nonneg (α := ℝ) n])) ?_
      have hdiv : Tendsto (fun n : ℕ ↦ C * (x + n)⁻¹) atTop (𝓝 (C * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop))
      simpa using hdiv
    obtain ⟨L, hL⟩ := tendsto_sum_pow_mul_of_summable_diff hz_norm hz_ne ha0
      (summable_norm_diff_invShiftPullback hg hx)
    exact ⟨-L, hL.neg⟩
  let v : ℝ → ℂ := fun x ↦ if hx : 1 ≤ x then (hconv x hx).choose else 0
  have hv_lim : ∀ x : ℝ, 1 ≤ x →
      Tendsto (fun N : ℕ ↦ -(∑ n ∈ Finset.range N, z ^ n * invShiftPullback g (x + n)))
        atTop (𝓝 (v x)) := by
    intro x hx
    have hvx : v x = (hconv x hx).choose := by simp [v, hx]
    rw [hvx]
    exact (hconv x hx).choose_spec
  refine ⟨v, hv_lim, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x + 1 := by linarith
  have h0 := (tendsto_add_atTop_iff_nat 1).2 (hv_lim x hx)
  have h1 := (hv_lim (x + 1) hx1).const_mul z
  have hstep : ∀ N : ℕ,
      z * -(∑ n ∈ Finset.range N, z ^ n * invShiftPullback g (x + 1 + n)) -
        -(∑ n ∈ Finset.range (N + 1), z ^ n * invShiftPullback g (x + n)) =
        invShiftPullback g x := by
    intro N
    rw [Finset.sum_range_succ' (fun n ↦ z ^ n * invShiftPullback g (x + n)) N]
    simp only [pow_zero, one_mul, Nat.cast_zero, add_zero]
    have hsum_eq :
        (∑ k ∈ Finset.range N, z ^ (k + 1) * invShiftPullback g (x + ((k + 1 : ℕ) : ℝ))) =
          z * ∑ k ∈ Finset.range N, z ^ k * invShiftPullback g (x + 1 + k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', mul_assoc, show x + ((k + 1 : ℕ) : ℝ) = x + 1 + (k : ℝ) by push_cast; ring]
    rw [hsum_eq]
    ring
  exact tendsto_nhds_unique (h1.sub h0)
    (tendsto_const_nhds.congr fun N ↦ (hstep N).symm)

/-! ### Continuous Uniqueness and Zero-Face Preservation -/

/-- Any function `w : ℝ → ℂ` continuous within `[0, 1]` at `1` and solving the homogeneous
functional equation `z * w(T(t)) = w(t)` on `[0, 1)` with `‖z‖ = 1` and `z ≠ 1` vanishes
identically on `[0, 1]`. -/
theorem eq_zero_of_homogeneous_functionalEq {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1)
    {w : ℝ → ℂ} (hw_cont : ContinuousWithinAt w (Icc (0 : ℝ) 1) 1)
    (hw_eq : ∀ t ∈ Ico (0 : ℝ) 1, z * w (levinT t) = w t) :
    ∀ t ∈ Icc (0 : ℝ) 1, w t = 0 := by
  have hiter : ∀ (t : ℝ), t ∈ Ico (0 : ℝ) 1 → ∀ n : ℕ, w t = z ^ n * w (levinT^[n] t) := by
    intro t ht n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, ← hw_eq (levinT^[n] t) (levinT_iterate_mem_Ico n ht),
        Function.iterate_succ_apply', pow_succ, mul_assoc]
  have hnode_lim : Tendsto levinNode atTop (𝓝[Icc (0 : ℝ) 1] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_levinNode
      (Filter.Eventually.of_forall fun n ↦ Ico_subset_Icc_self (levinNode_mem_Ico n))
  have hw_node : Tendsto (fun n : ℕ ↦ w (levinNode n)) atTop (𝓝 (w 1)) :=
    hw_cont.tendsto.comp hnode_lim
  have hw_node_succ : Tendsto (fun n : ℕ ↦ z * w (levinNode (n + 1))) atTop (𝓝 (z * w 1)) :=
    ((tendsto_add_atTop_iff_nat 1).2 hw_node).const_mul z
  have hz_w1 : z * w 1 = w 1 :=
    tendsto_nhds_unique hw_node_succ <| hw_node.congr fun n ↦ by
      rw [levinNode_succ, hw_eq (levinNode n) (levinNode_mem_Ico n)]
  have hw1 : w 1 = 0 :=
    (mul_eq_zero.1 (show (z - 1) * w 1 = 0 by linear_combination hz_w1)).resolve_left
      (sub_ne_zero.2 hz_ne)
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact hw1
  · have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, hlt⟩
    have hT_lim : Tendsto (fun n : ℕ ↦ levinT^[n] t) atTop (𝓝[Icc (0 : ℝ) 1] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_levinT_iterate t ht.2)
        (Filter.Eventually.of_forall fun n ↦ levinT_iterate_mem_Icc n ht)
    have hnorm_eq : ∀ n : ℕ, ‖w t‖ = ‖w (levinT^[n] t)‖ := fun n ↦ by
      rw [hiter t ht_Ico n, norm_mul, norm_pow, hz_norm, one_pow, one_mul]
    have hnorm_zero : ‖w t‖ = 0 := by
      have hlim : Tendsto (fun n : ℕ ↦ ‖w (levinT^[n] t)‖) atTop (𝓝 ‖w 1‖) :=
        (hw_cont.tendsto.comp hT_lim).norm
      rw [hw1, norm_zero] at hlim
      exact tendsto_nhds_unique (tendsto_const_nhds.congr hnorm_eq) hlim
    exact norm_eq_zero.1 hnorm_zero

/-- Uniqueness of continuous one-dimensional solutions on `[0, 1]` to
`z * u(levinT t) - u t = g t`. -/
theorem unique_continuous_solution_1D {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1)
    {g u₁ u₂ : ℝ → ℂ}
    (hu₁_cont : ContinuousOn u₁ (Icc (0 : ℝ) 1))
    (hu₂_cont : ContinuousOn u₂ (Icc (0 : ℝ) 1))
    (hu₁_eq : ∀ t ∈ Ico (0 : ℝ) 1, z * u₁ (levinT t) - u₁ t = g t)
    (hu₂_eq : ∀ t ∈ Ico (0 : ℝ) 1, z * u₂ (levinT t) - u₂ t = g t) :
    EqOn u₁ u₂ (Icc (0 : ℝ) 1) := by
  intro t ht
  have hw0 := eq_zero_of_homogeneous_functionalEq hz_norm hz_ne
    ((hu₁_cont.sub hu₂_cont) 1 (right_mem_Icc.2 zero_le_one))
    (fun s hs ↦ by
      dsimp only [Pi.sub_apply]
      linear_combination hu₁_eq s hs - hu₂_eq s hs)
    t ht
  exact sub_eq_zero.1 hw0

/-- Parameterized uniqueness among solutions continuous in the first variable on `[0, 1]` for
each parameter `y ∈ K`. -/
theorem unique_continuous_solution_param {E : Type*} {K : Set E}
    {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1)
    {g u₁ u₂ : ℝ × E → ℂ}
    (hu₁_cont : ∀ y ∈ K, ContinuousOn (fun t : ℝ ↦ u₁ (t, y)) (Icc (0 : ℝ) 1))
    (hu₂_cont : ∀ y ∈ K, ContinuousOn (fun t : ℝ ↦ u₂ (t, y)) (Icc (0 : ℝ) 1))
    (hu₁_eq : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y ∈ K, z * u₁ (levinT t, y) - u₁ (t, y) = g (t, y))
    (hu₂_eq : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y ∈ K, z * u₂ (levinT t, y) - u₂ (t, y) = g (t, y)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, u₁ (t, y) = u₂ (t, y) := by
  intro t ht y hy
  exact unique_continuous_solution_1D hz_norm hz_ne (hu₁_cont y hy) (hu₂_cont y hy)
    (fun s hs ↦ hu₁_eq s hs y hy) (fun s hs ↦ hu₂_eq s hs y hy) ht

/-- Zero-face preservation: if `u` is continuous in `t ∈ [0, 1]` at `y₀ ∈ K`, solves
`z * u(levinT t, y₀) - u(t, y₀) = g(t, y₀)` on `[0, 1)`, and `g(t, y₀) = 0` on `[0, 1]`,
then `u(t, y₀) = 0` for all `t ∈ [0, 1]`. -/
theorem zero_face_of_smooth_solution_param {E : Type*} [TopologicalSpace E] {K : Set E}
    {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1)
    {g u : ℝ × E → ℂ}
    (hu_cont : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ K))
    (hu_eq : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y ∈ K, z * u (levinT t, y) - u (t, y) = g (t, y))
    {y₀ : E} (hy₀ : y₀ ∈ K) (hg0 : ∀ t ∈ Icc (0 : ℝ) 1, g (t, y₀) = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, u (t, y₀) = 0 := by
  have hslice : ContinuousOn (fun t : ℝ ↦ u (t, y₀)) (Icc (0 : ℝ) 1) :=
    hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hy₀⟩
  exact eq_zero_of_homogeneous_functionalEq hz_norm hz_ne
    (hslice 1 (right_mem_Icc.2 zero_le_one))
    (fun t ht ↦ sub_eq_zero.1 <| by
      rw [hu_eq t ht y₀ hy₀, hg0 t (Ico_subset_Icc_self ht)])

/-! ### Parameterized Smooth Existence and Uniqueness -/

private noncomputable def unitMulIso {w : ℂ} (hw : ‖w‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun x := w * x
  invFun x := w⁻¹ * x
  map_add' x y := mul_add w x y
  map_smul' r x := by
    simp only [RingHom.id_apply]
    exact mul_smul_comm r w x
  left_inv x := by
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
  right_inv x := by
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
  norm_map' x := by
    change ‖w * x‖ = ‖x‖
    rw [norm_mul, hw, one_mul]

private theorem peeled_solution_stage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_uniq : UniqueDiffOn ℝ K)
    {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1)
    {g : ℝ × E → ℂ} (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1 ×ˢ K))
    (hg1 : ∀ y ∈ K, g (1, y) = 0) (k : ℕ) :
    ∃ u : ℝ × E → ℂ,
      ContDiffOn ℝ k u (Icc (0 : ℝ) 1 ×ˢ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, z * u (levinT t, y) - u (t, y) = g (t, y)) ∧
      (∀ y ∈ K, u (1, y) = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
        Tendsto (fun M : ℕ ↦ -(∑ n ∈ Finset.range M, z ^ n * g (levinT^[n] t, y)))
          atTop (𝓝 (u (t, y)))) := by
  let S : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ K
  have hS_conv : Convex ℝ S := convex_Icc (0 : ℝ) 1 |>.prod hK_conv
  have hS_uniq : UniqueDiffOn ℝ S := uniqueDiffOn_Icc_zero_one.prod hK_uniq
  obtain ⟨P, hP_cont, hP1, hP_tele, hR_van⟩ :=
    exists_peelPoly_of_vanishesZero hK_uniq hz_ne (k + 1) hg hg1
  let R : ℝ × E → ℂ := fun p ↦ g p - (z * P (levinMapT p.1, p.2) - P p)
  have hT_cont : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ (levinMapT p.1, p.2)) S := by
    have h1 : ContDiffOn ℝ ∞ levinMapT (Icc (0 : ℝ) 1) := by
      simpa only [Function.iterate_one] using contDiffOn_levinMapT_iterate 1
    exact (h1.comp contDiffOn_fst fun (p : ℝ × E) (hp : p ∈ S) ↦ hp.1).prodMk contDiffOn_snd
  have hT_maps : MapsTo (fun p : ℝ × E ↦ (levinMapT p.1, p.2)) S S :=
    fun p hp ↦ ⟨by simpa only [Function.iterate_one] using levinMapT_iterate_mem_Icc 1 hp.1, hp.2⟩
  have hR_cont : ContDiffOn ℝ ∞ R S :=
    hg.sub ((contDiffOn_const.mul (hP_cont.comp hT_cont hT_maps)).sub hP_cont)
  have hR1 : ∀ y ∈ K, R (1, y) = 0 := by
    intro y hy
    have h0 := (vanishesOrderInFst_iff (k + 1) R K).1 hR_van 0 (Nat.zero_le _) y hy
    simpa using h0
  let u : ℝ × E → ℂ := fun p ↦ P p - ∑' n : ℕ, z ^ n * R (levinMapT^[n] p.1, p.2)
  have hC_ex : ∀ j : ℕ, ∃ C ≥ 0, j ≤ k → ∀ n ≥ 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ j (fun p : ℝ × E ↦ R (levinMapT^[n] p.1, p.2)) S (t, y)‖ ≤
        C / (n : ℝ) ^ (k + 2 - j) := by
    intro j
    by_cases hjk : j ≤ k
    · obtain ⟨C, hC0, hC⟩ := norm_iteratedFDerivWithin_comp_levinMapT_le hK_comp hK_conv hK_uniq
        (Nat.le_succ_of_le hjk) hR_cont hR_van
      exact ⟨C, hC0, fun _ ↦ hC⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hjk⟩
  choose C hC_nonneg hC_bound using hC_ex
  have hf_sum : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      Summable fun n : ℕ ↦ z ^ n * R (levinMapT^[n] t, y) := by
    intro t ht y hy
    rw [← summable_nat_add_iff 1]
    have hmaj : Summable fun m : ℕ ↦ C 0 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hp : Summable fun n : ℕ ↦ C 0 * (1 / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left (C 0)
      exact ((summable_nat_add_iff 1).2 hp).congr fun m ↦ by ring
    refine Summable.of_norm_bounded hmaj fun m ↦ ?_
    have hb := hC_bound 0 (Nat.zero_le k) (m + 1) (Nat.le_add_left 1 m) t ht y hy
    rw [norm_iteratedFDerivWithin_zero, Nat.sub_zero] at hb
    rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul]
    refine hb.trans ?_
    have hpow : (((m + 1 : ℕ) : ℝ) ^ 2) ≤ ((m + 1 : ℕ) : ℝ) ^ (k + 2) :=
      pow_le_pow_right₀ (by exact_mod_cast Nat.le_add_left 1 m) (by omega)
    exact div_le_div_of_nonneg_left (hC_nonneg 0) (by positivity) hpow
  let fTail : ℕ → ℝ × E → ℂ := fun m p ↦ z ^ (m + 1) * R (levinMapT^[m + 1] p.1, p.2)
  have hfTail_cont : ∀ m : ℕ, ContDiffOn ℝ k (fTail m) S := by
    intro m
    have hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ (levinMapT^[m + 1] p.1, p.2)) S :=
      ((contDiffOn_levinMapT_iterate (m + 1)).comp contDiffOn_fst
        fun (p : ℝ × E) (hp : p ∈ S) ↦ hp.1).prodMk contDiffOn_snd
    have hΦ_maps : MapsTo (fun p : ℝ × E ↦ (levinMapT^[m + 1] p.1, p.2)) S S :=
      fun p hp ↦ ⟨levinMapT_iterate_mem_Icc (m + 1) hp.1, hp.2⟩
    exact (contDiffOn_const.mul (hR_cont.comp hΦ hΦ_maps)).of_le (mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  let uBound : ℕ → ℕ → ℝ := fun j m ↦ C j / ((m + 1 : ℕ) : ℝ) ^ 2
  have huBound_sum : ∀ j ≤ k, Summable (uBound j) := by
    intro j _
    have hp : Summable fun n : ℕ ↦ C j * (1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left (C j)
    exact ((summable_nat_add_iff 1).2 hp).congr fun m ↦ by dsimp [uBound]; ring
  have hfTail_bound : ∀ j ≤ k, ∀ m : ℕ, ∀ p ∈ S,
      ‖iteratedFDerivWithin ℝ j (fTail m) S p‖ ≤ uBound j m := by
    intro j hj m p hp
    have hzm : ‖z ^ (m + 1)‖ = 1 := by rw [norm_pow, hz_norm, one_pow]
    let iso := unitMulIso hzm
    have heq : fTail m = iso ∘ fun q : ℝ × E ↦ R (levinMapT^[m + 1] q.1, q.2) := rfl
    rw [heq, LinearIsometryEquiv.norm_iteratedFDerivWithin_comp_left iso _ hS_uniq hp j]
    refine (hC_bound j hj (m + 1) (Nat.le_add_left 1 m) p.1 hp.1 p.2 hp.2).trans ?_
    have hpow : (((m + 1 : ℕ) : ℝ) ^ 2) ≤ ((m + 1 : ℕ) : ℝ) ^ (k + 2 - j) :=
      pow_le_pow_right₀ (by exact_mod_cast Nat.le_add_left 1 m) (by omega)
    exact div_le_div_of_nonneg_left (hC_nonneg j) (by positivity) hpow
  have hTail_cont : ContDiffOn ℝ k (fun p : ℝ × E ↦ ∑' m : ℕ, fTail m p) S :=
    contDiffOn_tsum_of_convex hS_conv hS_uniq hfTail_cont huBound_sum hfTail_bound
  have hu_cont : ContDiffOn ℝ k u S := by
    have hbase : ContDiffOn ℝ k (fun p : ℝ × E ↦ P p - (R p + ∑' m : ℕ, fTail m p)) S :=
      (hP_cont.of_le (mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).sub
        ((hR_cont.of_le (mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).add hTail_cont)
    refine hbase.congr fun p hp ↦ ?_
    dsimp only [u, fTail]
    rw [(hf_sum p.1 hp.1 p.2 hp.2).tsum_eq_zero_add]
    simp
  have hu_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, z * u (levinT t, y) - u (t, y) = g (t, y) := by
    intro t ht y hy
    have hsum_t := hf_sum t ht y hy
    have hshift :
        z * (∑' n : ℕ, z ^ n * R (levinMapT^[n] (levinT t), y)) =
          ∑' n : ℕ, z ^ (n + 1) * R (levinMapT^[n + 1] t, y) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [← levinT_eq_levinMapT, ← Function.iterate_succ_apply levinT n t, pow_succ']
      ring
    have hsplit :
        (∑' n : ℕ, z ^ n * R (levinMapT^[n] t, y)) =
          R (t, y) + z * ∑' n : ℕ, z ^ n * R (levinMapT^[n] (levinT t), y) := by
      rw [hshift, hsum_t.tsum_eq_zero_add]
      simp
    dsimp only [u]
    rw [mul_sub, hsplit]
    have hR_def : R (t, y) = g (t, y) - (z * P (levinT t, y) - P (t, y)) := by
      simp [R, levinT_eq_levinMapT]
    linear_combination hR_def
  have hu_one : ∀ y ∈ K, u (1, y) = 0 := by
    intro y hy
    have hT1 : ∀ n : ℕ, levinMapT^[n] 1 = 1 := by
      rw [← levinT_eq_levinMapT]; exact levinT_iterate_one
    simp [u, hP1 y hy, hT1, hR1 y hy]
  have hu_series : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      Tendsto (fun M : ℕ ↦ -(∑ n ∈ Finset.range M, z ^ n * g (levinT^[n] t, y)))
        atTop (𝓝 (u (t, y))) := by
    intro t ht y hy
    have hg_decomp : ∀ M : ℕ,
        -(∑ n ∈ Finset.range M, z ^ n * g (levinT^[n] t, y)) =
          P (t, y) - z ^ M * P (levinMapT^[M] t, y) -
            ∑ n ∈ Finset.range M, z ^ n * R (levinMapT^[n] t, y) := by
      intro M
      have hterm : ∀ n : ℕ,
          z ^ n * g (levinT^[n] t, y) =
            z ^ n * (z * P (levinMapT^[n + 1] t, y) - P (levinMapT^[n] t, y)) +
              z ^ n * R (levinMapT^[n] t, y) := by
        intro n
        rw [levinT_eq_levinMapT]
        dsimp only [R]
        rw [Function.iterate_succ_apply' levinMapT n t]
        ring
      rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_add_distrib, hP_tele t ht y hy M]
      ring
    have hT_lim : Tendsto (fun M : ℕ ↦ (levinMapT^[M] t, y)) atTop (𝓝[S] (1, y)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun M ↦ ⟨levinMapT_iterate_mem_Icc M ht, hy⟩)
      have h1 : Tendsto (fun M : ℕ ↦ levinMapT^[M] t) atTop (𝓝 1) := by
        rw [← levinT_eq_levinMapT]
        exact tendsto_levinT_iterate t ht.2
      exact h1.prodMk_nhds tendsto_const_nhds
    have hP_lim : Tendsto (fun M : ℕ ↦ P (levinMapT^[M] t, y)) atTop (𝓝 0) := by
      have hc := (hP_cont.continuousOn (1, y) ⟨right_mem_Icc.2 zero_le_one, hy⟩).tendsto.comp hT_lim
      rwa [hP1 y hy] at hc
    have hzP_lim : Tendsto (fun M : ℕ ↦ z ^ M * P (levinMapT^[M] t, y)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun M : ℕ ↦ ‖z ^ M * P (levinMapT^[M] t, y)‖) =
          fun M : ℕ ↦ ‖P (levinMapT^[M] t, y)‖ := by
        funext M
        rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul]
      rw [hnorm]
      exact tendsto_zero_iff_norm_tendsto_zero.1 hP_lim
    have hR_lim := (hf_sum t ht y hy).hasSum.tendsto_sum_nat
    have hcomb := (tendsto_const_nhds (x := P (t, y))).sub hzP_lim |>.sub hR_lim
    rw [sub_zero] at hcomb
    exact hcomb.congr fun M ↦ (hg_decomp M).symm
  exact ⟨u, hu_cont, hu_eq, hu_one, hu_series⟩

/-- Parameterized smooth solution theorem on `[0, 1] × K`: for a convex compact `UniqueDiffOn`
parameter set `K ⊆ E`, unit-modulus `z ≠ 1`, and `g ∈ C^∞([0, 1] × K, ℂ)` with `g(1, y) = 0`
for `y ∈ K`, there exists a smooth solution `u ∈ C^∞([0, 1] × K, ℂ)` satisfying the functional
equation on `[0, 1) × K`, vanishing at `t = 1`, represented by the conditionally convergent
series `-∑_{n=0}^∞ z^n g(T^n(t), y)`, unique among continuous solutions on `[0, 1] × K`, and
preserving vanishing parameter faces. -/
theorem existsUnique_smooth_solution_param
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_uniq : UniqueDiffOn ℝ K)
    {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1)
    {g : ℝ × E → ℂ} (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1 ×ˢ K))
    (hg1 : ∀ y ∈ K, g (1, y) = 0) :
    ∃ u : ℝ × E → ℂ,
      ContDiffOn ℝ ∞ u (Icc (0 : ℝ) 1 ×ˢ K) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ y ∈ K, z * u (levinT t, y) - u (t, y) = g (t, y)) ∧
      (∀ y ∈ K, u (1, y) = 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ y ∈ K,
        Tendsto (fun N : ℕ ↦ -(∑ n ∈ Finset.range N, z ^ n * g (levinT^[n] t, y)))
          atTop (𝓝 (u (t, y)))) ∧
      (∀ u' : ℝ × E → ℂ, ContinuousOn u' (Icc (0 : ℝ) 1 ×ˢ K) →
        (∀ t ∈ Ico (0 : ℝ) 1, ∀ y ∈ K, z * u' (levinT t, y) - u' (t, y) = g (t, y)) →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, u' (t, y) = u (t, y)) ∧
      (∀ y₀ ∈ K, (∀ t ∈ Icc (0 : ℝ) 1, g (t, y₀) = 0) →
        ∀ t ∈ Icc (0 : ℝ) 1, u (t, y₀) = 0) := by
  obtain ⟨u, hu0_cont, hu_eq_Icc, hu_one, hu_series_Icc⟩ :=
    peeled_solution_stage hK_conv hK_comp hK_uniq hz_norm hz_ne hg hg1 0
  have hu_cont_on : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ K) := hu0_cont.continuousOn
  have hu_eq : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y ∈ K, z * u (levinT t, y) - u (t, y) = g (t, y) :=
    fun t ht y hy ↦ hu_eq_Icc t (Ico_subset_Icc_self ht) y hy
  have hu_smooth : ContDiffOn ℝ ∞ u (Icc (0 : ℝ) 1 ×ˢ K) := by
    refine contDiffOn_infty.2 fun k ↦ ?_
    obtain ⟨uk, huk_cont, huk_eq_Icc, _, _⟩ :=
      peeled_solution_stage hK_conv hK_comp hK_uniq hz_norm hz_ne hg hg1 k
    refine huk_cont.congr fun p hp ↦ ?_
    exact unique_continuous_solution_param hz_norm hz_ne
      (fun y hy ↦ hu_cont_on.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hy⟩)
      (fun y hy ↦ huk_cont.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht ↦ ⟨ht, hy⟩)
      hu_eq (fun t ht y hy ↦ huk_eq_Icc t (Ico_subset_Icc_self ht) y hy) p.1 hp.1 p.2 hp.2
  refine ⟨u, hu_smooth, hu_eq, hu_one,
    fun t ht y hy ↦ hu_series_Icc t (Ico_subset_Icc_self ht) y hy,
    fun u' hu'_cont hu'_eq t ht y hy ↦
      unique_continuous_solution_param hz_norm hz_ne
        (fun y' hy' ↦ hu'_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs ↦ ⟨hs, hy'⟩)
        (fun y' hy' ↦ hu_cont_on.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs ↦ ⟨hs, hy'⟩)
        hu'_eq hu_eq t ht y hy,
    fun y₀ hy₀ hg0 ↦ zero_face_of_smooth_solution_param hz_norm hz_ne hu_cont_on hu_eq hy₀ hg0⟩

/-- Exponential-phase specialization `z = exp(i θ)` of `existsUnique_smooth_solution_param`. -/
theorem existsUnique_smooth_solution_param_exp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_uniq : UniqueDiffOn ℝ K)
    {θ : ℝ} (hz_ne : exp (I * (θ : ℂ)) ≠ 1)
    {g : ℝ × E → ℂ} (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1 ×ˢ K))
    (hg1 : ∀ y ∈ K, g (1, y) = 0) :
    ∃ u : ℝ × E → ℂ,
      ContDiffOn ℝ ∞ u (Icc (0 : ℝ) 1 ×ˢ K) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ y ∈ K,
        exp (I * (θ : ℂ)) * u (levinT t, y) - u (t, y) = g (t, y)) ∧
      (∀ y ∈ K, u (1, y) = 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ y ∈ K,
        Tendsto (fun N : ℕ ↦
            -(∑ n ∈ Finset.range N, exp (I * (θ : ℂ)) ^ n * g (levinT^[n] t, y)))
          atTop (𝓝 (u (t, y)))) ∧
      (∀ u' : ℝ × E → ℂ, ContinuousOn u' (Icc (0 : ℝ) 1 ×ˢ K) →
        (∀ t ∈ Ico (0 : ℝ) 1, ∀ y ∈ K,
          exp (I * (θ : ℂ)) * u' (levinT t, y) - u' (t, y) = g (t, y)) →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, u' (t, y) = u (t, y)) ∧
      (∀ y₀ ∈ K, (∀ t ∈ Icc (0 : ℝ) 1, g (t, y₀) = 0) →
        ∀ t ∈ Icc (0 : ℝ) 1, u (t, y₀) = 0) :=
  existsUnique_smooth_solution_param hK_conv hK_comp hK_uniq
    (Complex.norm_exp_I_mul_ofReal θ) hz_ne hg hg1

/-! ### One-Dimensional Smooth Solution Theorem -/

/-- Unit-circle one-dimensional smooth solution theorem: for `‖z‖ = 1`, `z ≠ 1`, and
`g ∈ C^∞([0, 1])` with `g 1 = 0`, the functional equation `z * u(levinT t) - u t = g t` on
`[0, 1)` admits a smooth solution `u ∈ C^∞([0, 1])` unique on `[0, 1]` (even among continuous
functions), with `u 1 = 0` and `u t = -lim_{N → ∞} ∑_{n < N} z^n g(T^n(t))` on `[0, 1)`. -/
theorem thm_smooth_solution_unit_circle
    {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1)
    {g : ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1)) (hg1 : g 1 = 0) :
    ∃ u : ℝ → ℂ,
      ContDiffOn ℝ ∞ u (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, z * u (levinT t) - u t = g t) ∧
      u 1 = 0 ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        Tendsto (fun N : ℕ ↦ -(∑ n ∈ Finset.range N, z ^ n * g (levinT^[n] t)))
          atTop (𝓝 (u t))) ∧
      (∀ u' : ℝ → ℂ, ContinuousOn u' (Icc (0 : ℝ) 1) →
        (∀ t ∈ Ico (0 : ℝ) 1, z * u' (levinT t) - u' t = g t) →
        EqOn u' u (Icc (0 : ℝ) 1)) := by
  let gParam : ℝ × (Fin 0 → ℝ) → ℂ := fun p ↦ g p.1
  have hgParam : ContDiffOn ℝ ∞ gParam (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Fin 0 → ℝ))) :=
    hg.comp contDiffOn_fst fun p hp ↦ hp.1
  obtain ⟨uParam, hu_smooth, hu_eq, hu_one, hu_series, hu_uniq, _⟩ :=
    existsUnique_smooth_solution_param convex_univ isCompact_univ uniqueDiffOn_univ
      hz_norm hz_ne hgParam fun _ _ ↦ hg1
  let u : ℝ → ℂ := fun t ↦ uParam (t, 0)
  have hu_cont_1D : ContDiffOn ℝ ∞ u (Icc (0 : ℝ) 1) :=
    hu_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) fun t ht ↦ ⟨ht, mem_univ _⟩
  refine ⟨u, hu_cont_1D,
    fun t ht ↦ hu_eq t ht 0 (mem_univ _),
    hu_one 0 (mem_univ _),
    fun t ht ↦ hu_series t ht 0 (mem_univ _),
    fun u' hu'_cont hu'_eq t ht ↦
      hu_uniq (fun p ↦ u' p.1) (hu'_cont.comp continuousOn_fst fun p hp ↦ hp.1)
        (fun s hs _ _ ↦ hu'_eq s hs) t ht 0 (mem_univ _)⟩

/-- Distinguished smooth non-oscillatory solution theorem in one dimension: for `z = exp(i θ)`
with `z ≠ 1` and `g ∈ C^∞([0, 1])` with `g 1 = 0`, the functional equation
`z * u(1 / (2 - t)) - u(t) = g(t)` (`0 ≤ t < 1`) has a unique smooth solution `u ∈ C^∞([0, 1])`
up to equality on `[0, 1]` (even among continuous solutions), satisfying `u 1 = 0` and
`u(t) = -lim_{N → ∞} ∑_{n < N} z^n g(T^n(t))` for `0 ≤ t < 1`. -/
theorem thm_smooth_solution
    (θ : ℝ) (hz : exp (I * (θ : ℂ)) ≠ 1)
    {g : ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1)) (hg1 : g 1 = 0) :
    ∃ u : ℝ → ℂ,
      ContDiffOn ℝ ∞ u (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, exp (I * (θ : ℂ)) * u (levinT t) - u t = g t) ∧
      u 1 = 0 ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        Tendsto
          (fun N : ℕ ↦ -(∑ n ∈ Finset.range N, exp (I * (θ : ℂ)) ^ n * g (levinT^[n] t)))
          atTop (𝓝 (u t))) ∧
      (∀ u' : ℝ → ℂ, ContDiffOn ℝ ∞ u' (Icc (0 : ℝ) 1) →
        (∀ t ∈ Ico (0 : ℝ) 1, exp (I * (θ : ℂ)) * u' (levinT t) - u' t = g t) →
        EqOn u' u (Icc (0 : ℝ) 1)) := by
  obtain ⟨u, hu_smooth, hu_eq, hu_one, hu_series, hu_uniq⟩ :=
    thm_smooth_solution_unit_circle (Complex.norm_exp_I_mul_ofReal θ) hz hg hg1
  exact ⟨u, hu_smooth, hu_eq, hu_one, hu_series,
    fun u' hu' ↦ hu_uniq u' hu'.continuousOn⟩

/-- `ExistsUnique` subtype formulation on `Icc (0 : ℝ) 1` of the one-dimensional smooth
solution theorem, paired with `u 1 = 0` and the series representation on `[0, 1)`. -/
theorem existsUnique_smooth_solution_Icc
    (θ : ℝ) (hz : exp (I * (θ : ℂ)) ≠ 1)
    {g : ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1)) (hg1 : g 1 = 0) :
    ∃! u : Icc (0 : ℝ) 1 → ℂ,
      (∃ U : ℝ → ℂ, ContDiffOn ℝ ∞ U (Icc (0 : ℝ) 1) ∧ ∀ x : Icc (0 : ℝ) 1, u x = U x.1) ∧
      (∀ (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1),
        exp (I * (θ : ℂ)) * u ⟨levinT t, levinT_mapsTo_Icc (Ico_subset_Icc_self ht)⟩ -
          u ⟨t, Ico_subset_Icc_self ht⟩ = g t) ∧
      u ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 ∧
      (∀ (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1),
        Tendsto
          (fun N : ℕ ↦ -(∑ n ∈ Finset.range N, exp (I * (θ : ℂ)) ^ n * g (levinT^[n] t)))
          atTop (𝓝 (u ⟨t, Ico_subset_Icc_self ht⟩))) := by
  obtain ⟨U₀, hU₀_smooth, hU₀_eq, hU₀_one, hU₀_series, hU₀_uniq⟩ :=
    thm_smooth_solution θ hz hg hg1
  refine ⟨fun x ↦ U₀ x.1, ⟨⟨U₀, hU₀_smooth, fun _ ↦ rfl⟩, hU₀_eq, hU₀_one, hU₀_series⟩, ?_⟩
  rintro u' ⟨⟨U', hU'_smooth, hu'_ext⟩, hu'_eq, _, _⟩
  funext x
  rw [hu'_ext x]
  refine hU₀_uniq U' hU'_smooth (fun t ht ↦ ?_) x.2
  have h1 := hu'_ext ⟨levinT t, levinT_mapsTo_Icc (Ico_subset_Icc_self ht)⟩
  have h2 := hu'_ext ⟨t, Ico_subset_Icc_self ht⟩
  simpa only [h1, h2] using hu'_eq t ht

/-! ### Joint Hypothesis Non-Vacuity Witness -/

/-- Joint non-vacuity witness for `thm_smooth_solution` at `θ = 1` and `g(t) = (1 - t)^2`. -/
theorem thm_smooth_solution_nonvacuous :
    exp (I * ((1 : ℝ) : ℂ)) ≠ 1 ∧
      ContDiffOn ℝ ∞ (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ 2) (Icc (0 : ℝ) 1) ∧
      (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ 2) 1 = 0 ∧
      ∃ u : ℝ → ℂ,
        ContDiffOn ℝ ∞ u (Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Ico (0 : ℝ) 1,
          exp (I * ((1 : ℝ) : ℂ)) * u (levinT t) - u t = ((1 - t : ℝ) : ℂ) ^ 2) ∧
        u 1 = 0 := by
  have hz : exp (I * ((1 : ℝ) : ℂ)) ≠ 1 := by
    intro h1
    have him : 0 ≤ (I * ((1 : ℝ) : ℂ)).im := by simp
    obtain ⟨n, hn⟩ := (Complex.exp_eq_one_iff_of_im_nonneg him).1 h1
    have him_eq := congrArg Complex.im hn
    simp only [Complex.ofReal_one, mul_one, Complex.I_im, Complex.mul_im,
      Complex.I_re, mul_zero, add_zero] at him_eq
    have him_eq' : (1 : ℝ) = (n : ℝ) * (2 * Real.pi) := by simpa using him_eq
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num at him_eq'
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      nlinarith
  have hg : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ 2) (Icc (0 : ℝ) 1) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.sub contDiffOn_id)).pow 2
  have hg1 : (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ 2) 1 = 0 := by simp
  obtain ⟨u, hu_smooth, hu_eq, hu_one, _, _⟩ := thm_smooth_solution 1 hz hg hg1
  exact ⟨hz, hg, hg1, u, hu_smooth, hu_eq, hu_one⟩

end Papers.arxiv_2609_06152
