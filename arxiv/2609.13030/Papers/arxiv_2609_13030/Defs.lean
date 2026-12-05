module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, P. -C. Hang, "Equal-Phase
   Monotonicity for Weighted Jacobi-Radau Functions and Jacobi Lebesgue Constants",
   arXiv:2609.13030, https://arxiv.org/abs/2609.13030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_13030/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature

import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle

/-!
# Jacobi Reproducing Kernels, Lebesgue Constants, and Weighted Jacobi–Radau Functions

Formalizes Section 1 and the polynomial differential identities of Section 2 of K. Castillo and
P.-C. Hang, *Equal-Phase Monotonicity for Weighted Jacobi--Radau Functions and Jacobi Lebesgue
Constants* (`arXiv:2609.13030`).

## Main declarations

* Reproducing kernels and Lebesgue constants: `Papers.arxiv_2609_13030.jacobiKernel`,
  `Papers.arxiv_2609_13030.jacobiKernel_def`, `Papers.arxiv_2609_13030.jacobiKernel_comm`,
  `Papers.arxiv_2609_13030.continuous_jacobiKernel`,
  `Papers.arxiv_2609_13030.continuousOn_jacobiKernel_Icc`,
  `Papers.arxiv_2609_13030.jacobiLebesgueFn`,
  `Papers.arxiv_2609_13030.jacobiLebesgueFn_def`,
  `Papers.arxiv_2609_13030.intervalIntegrable_abs_jacobiKernel_mul_jacobiWeight`,
  `Papers.arxiv_2609_13030.continuous_jacobiLebesgueFn`,
  `Papers.arxiv_2609_13030.continuousOn_jacobiLebesgueFn_Icc`,
  `Papers.arxiv_2609_13030.jacobiLebesgueFn_nonneg`,
  `Papers.arxiv_2609_13030.jacobiLebesgueConst`,
  `Papers.arxiv_2609_13030.jacobiLebesgueConst_def`,
  `Papers.arxiv_2609_13030.jacobiLebesgueFn_le_jacobiLebesgueConst`,
  `Papers.arxiv_2609_13030.integral_jacobiKernel_mul_jacobiWeight_eq_one`,
  `Papers.arxiv_2609_13030.one_le_jacobiLebesgueFn`,
  `Papers.arxiv_2609_13030.jacobiLebesgueFn_pos`,
  `Papers.arxiv_2609_13030.jacobiNormSq_zero_left`,
  `Papers.arxiv_2609_13030.jacobiKernel_one_left`.
* Weighted Jacobi–Radau functions and differential equations:
  `Papers.arxiv_2609_13030.jacobiRadau`, `Papers.arxiv_2609_13030.jacobiRadau_def`,
  `Papers.arxiv_2609_13030.radauFreq`, `Papers.arxiv_2609_13030.radauFreq_def`,
  `Papers.arxiv_2609_13030.radauDamping`, `Papers.arxiv_2609_13030.radauDamping_def`,
  `Papers.arxiv_2609_13030.radauAngular`, `Papers.arxiv_2609_13030.radauAngular_def`,
  `Papers.arxiv_2609_13030.radauRho`, `Papers.arxiv_2609_13030.radauRho_def`,
  `Papers.arxiv_2609_13030.radauRightConst`, `Papers.arxiv_2609_13030.radauRightConst_def`,
  `Papers.arxiv_2609_13030.radauFreq_pos`, `Papers.arxiv_2609_13030.radauFreq_sq`,
  `Papers.arxiv_2609_13030.radauRho_pos`, `Papers.arxiv_2609_13030.radauRightConst_ne_zero`,
  `Papers.arxiv_2609_13030.radauDamping_pos`, `Papers.arxiv_2609_13030.hasDerivAt_jacobiRadau`,
  `Papers.arxiv_2609_13030.continuous_jacobiRadau`,
  `Papers.arxiv_2609_13030.continuousOn_jacobiRadau_Icc`,
  `Papers.arxiv_2609_13030.integrable_deriv_jacobiRadau`,
  `Papers.arxiv_2609_13030.jacobiKernel_one_left_mul_rpow_eq_deriv`,
  `Papers.arxiv_2609_13030.jacobiRadau_one`, `Papers.arxiv_2609_13030.jacobiRadau_neg_one`,
  `Papers.arxiv_2609_13030.deriv_jacobiRadau_one`,
  `Papers.arxiv_2609_13030.jacobiRadau_zero_eq_neg_one`,
  `Papers.arxiv_2609_13030.jacobiRadau_zero_eq_legendre_avg`,
  `Papers.arxiv_2609_13030.contDiffOn_jacobiRadau`,
  `Papers.arxiv_2609_13030.jacobiRadau_second_deriv`,
  `Papers.arxiv_2609_13030.jacobiRadau_ode`.

## Source correspondence

* `JacobiLebesgue.tex` (Sections 1–2):
  - `\eqref{eq:jacobi-weight}`, `\eqref{eq:jacobi-kernel}`, `\eqref{eq:lebesgue-definitions}`:
    `jacobiKernel`, `jacobiLebesgueFn`, `jacobiLebesgueConst`.
  - `\eqref{eq:endpoint-kernel}`: `jacobiNormSq_zero_left`, `jacobiKernel_one_left`.
  - `\eqref{eq:Q-definition}`, `\eqref{eq:omega-definition}`: `jacobiRadau`, `radauFreq`.
  - `\eqref{eq:weighted-differentiation}`, `\eqref{eq:Q-derivative}`, `\eqref{eq:kernel-primitive}`:
    `hasDerivAt_one_add_rpow_mul_jacobiPoly`, `hasDerivAt_jacobiRadau`,
    `continuousOn_jacobiRadau_Icc`, `integrable_deriv_jacobiRadau`,
    `jacobiKernel_one_left_mul_rpow_eq_deriv`.
  - `\eqref{eq:Q-endpoints}`, `\eqref{eq:legendre-contiguous}`: `jacobiRadau_one`,
    `jacobiRadau_neg_one`, `deriv_jacobiRadau_one`, `jacobiRadau_zero_eq_neg_one`,
    `jacobiRadau_zero_eq_legendre_avg`.
  - `\eqref{eq:radau-substitution}`, `\eqref{eq:U-jacobi-equation}`, `\eqref{eq:Q-equation}`:
    `contDiffOn_jacobiRadau`, `jacobiRadau_second_deriv`, `jacobiRadau_ode`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13030

open Filter Finset MeasureTheory Polynomial Real Set
open scoped ContDiff Nat Topology

section KernelsAndLebesgue

/-- The `n`-th reproducing kernel `K_n^{(α, β)}(x, t)` for the classical Jacobi polynomials. -/
@[expose] def jacobiKernel (α β : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (Polynomial.jacobiPoly ℝ α β j).eval x * (Polynomial.jacobiPoly ℝ α β j).eval t /
      Polynomial.jacobiNormSq α β j

/-- Definitional expansion of `jacobiKernel`. -/
theorem jacobiKernel_def (α β : ℝ) (n : ℕ) (x t : ℝ) :
    jacobiKernel α β n x t =
      ∑ j ∈ Finset.range (n + 1),
        (Polynomial.jacobiPoly ℝ α β j).eval x * (Polynomial.jacobiPoly ℝ α β j).eval t /
          Polynomial.jacobiNormSq α β j :=
  rfl

/-- Symmetry of the Jacobi reproducing kernel: `jacobiKernel α β n x t = jacobiKernel α β n t x`.
-/
theorem jacobiKernel_comm (α β : ℝ) (n : ℕ) (x t : ℝ) :
    jacobiKernel α β n x t = jacobiKernel α β n t x := by
  simp only [jacobiKernel_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Joint continuity of `jacobiKernel α β n` on `ℝ × ℝ`. -/
theorem continuous_jacobiKernel (α β : ℝ) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ jacobiKernel α β n p.1 p.2) := by
  simp only [jacobiKernel_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact (((Polynomial.jacobiPoly ℝ α β j).continuous.comp continuous_fst).mul
    ((Polynomial.jacobiPoly ℝ α β j).continuous.comp continuous_snd)).div_const _

/-- Joint continuity of `jacobiKernel α β n` on `[-1, 1] × [-1, 1]`. -/
theorem continuousOn_jacobiKernel_Icc (α β : ℝ) (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ jacobiKernel α β n p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
  (continuous_jacobiKernel α β n).continuousOn

/-- The `n`-th Jacobi Lebesgue function `λ_n^{(α, β)}(x) = ∫_{-1}^1 |K_n^{(α, β)}(x, t)| w(t) dt`.
-/
@[expose] def jacobiLebesgueFn (α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, |jacobiKernel α β n x t| * Polynomial.jacobiWeight α β t

/-- Definitional expansion of `jacobiLebesgueFn`. -/
theorem jacobiLebesgueFn_def (α β : ℝ) (n : ℕ) (x : ℝ) :
    jacobiLebesgueFn α β n x =
      ∫ t in (-1 : ℝ)..1, |jacobiKernel α β n x t| * Polynomial.jacobiWeight α β t :=
  rfl

/-- The `n`-th Jacobi Lebesgue constant `Λ_n^{(α, β)} = sup_{-1 ≤ x ≤ 1} λ_n^{(α, β)}(x)`. -/
@[expose] def jacobiLebesgueConst (α β : ℝ) (n : ℕ) : ℝ :=
  sSup ((fun x ↦ jacobiLebesgueFn α β n x) '' Set.Icc (-1 : ℝ) 1)

/-- Definitional expansion of `jacobiLebesgueConst`. -/
theorem jacobiLebesgueConst_def (α β : ℝ) (n : ℕ) :
    jacobiLebesgueConst α β n =
      sSup ((fun x ↦ jacobiLebesgueFn α β n x) '' Set.Icc (-1 : ℝ) 1) :=
  rfl

/-- Interval integrability on `[-1, 1]` of `|jacobiKernel α β n x t| * jacobiWeight α β t` for
`-1 < α` and `-1 < β`. -/
theorem intervalIntegrable_abs_jacobiKernel_mul_jacobiWeight {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (n : ℕ) (x : ℝ) :
    IntervalIntegrable (fun t ↦ |jacobiKernel α β n x t| * Polynomial.jacobiWeight α β t)
      volume (-1) 1 := by
  have hcont : Continuous (fun t ↦ |jacobiKernel α β n x t|) :=
    ((continuous_jacobiKernel α β n).comp (continuous_const.prodMk continuous_id)).abs
  have hint := Polynomial.intervalIntegrable_jacobiWeight_mul hα hβ hcont.continuousOn
  refine hint.congr (fun t _ ↦ ?_)
  rw [Polynomial.jacobiWeight_def]
  ring

/-- Continuity of the Lebesgue function `jacobiLebesgueFn α β n` on `ℝ` for `-1 < α` and
`-1 < β`. -/
theorem continuous_jacobiLebesgueFn {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    Continuous (jacobiLebesgueFn α β n) := by
  rw [show jacobiLebesgueFn α β n =
      fun x ↦ ∫ t in (-1 : ℝ)..1, |jacobiKernel α β n x t| * Polynomial.jacobiWeight α β t
    from rfl, continuous_iff_continuousAt]
  intro x₀
  have hcomp : IsCompact (Set.Icc (x₀ - 1) (x₀ + 1) ×ˢ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    (continuous_jacobiKernel α β n).continuousOn
  have hbound_int : IntervalIntegrable (fun t ↦ C * Polynomial.jacobiWeight α β t)
      volume (-1) 1 := by
    have hint := (Polynomial.intervalIntegrable_jacobiWeight_mul hα hβ
      (f := fun _ ↦ (1 : ℝ)) continuousOn_const).const_mul C
    refine hint.congr (fun t _ ↦ ?_)
    rw [Polynomial.jacobiWeight_def, mul_one]
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun x t ↦ |jacobiKernel α β n x t| * Polynomial.jacobiWeight α β t)
    (bound := fun t ↦ C * Polynomial.jacobiWeight α β t) ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun x ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (intervalIntegrable_abs_jacobiKernel_mul_jacobiWeight hα hβ n x).1.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (by linarith : x₀ - 1 < x₀) (by linarith : x₀ < x₀ + 1)]
      with x hx
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    have hw : 0 ≤ Polynomial.jacobiWeight α β t := Polynomial.jacobiWeight_nonneg α β htIcc
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right
      (by simpa [Real.norm_eq_abs] using hC (x, t) ⟨Set.Ioo_subset_Icc_self hx, htIcc⟩) hw
  · refine Eventually.of_forall fun t _ ↦ ?_
    exact ((((continuous_jacobiKernel α β n).comp
      (continuous_id.prodMk continuous_const)).abs).mul_const _).continuousAt

/-- Continuity of `jacobiLebesgueFn α β n` on `[-1, 1]` for `-1 < α` and `-1 < β`. -/
theorem continuousOn_jacobiLebesgueFn_Icc {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ContinuousOn (jacobiLebesgueFn α β n) (Set.Icc (-1 : ℝ) 1) :=
  (continuous_jacobiLebesgueFn hα hβ n).continuousOn

/-- Nonnegativity of `jacobiLebesgueFn α β n x` for every `x : ℝ`. -/
theorem jacobiLebesgueFn_nonneg (α β : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ jacobiLebesgueFn α β n x := by
  rw [jacobiLebesgueFn_def]
  refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
  exact mul_nonneg (abs_nonneg _) (Polynomial.jacobiWeight_nonneg α β ht)

/-- Pointwise bound `jacobiLebesgueFn α β n x ≤ jacobiLebesgueConst α β n` for `x ∈ [-1, 1]`,
`-1 < α`, and `-1 < β`. -/
theorem jacobiLebesgueFn_le_jacobiLebesgueConst {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    jacobiLebesgueFn α β n x ≤ jacobiLebesgueConst α β n := by
  rw [jacobiLebesgueConst_def]
  have hbdd : BddAbove ((fun y ↦ jacobiLebesgueFn α β n y) '' Set.Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn
      (continuousOn_jacobiLebesgueFn_Icc hα hβ n)).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Reproducing identity for constant `1`: `∫_{-1}^1 K_n^{(α, β)}(x, t) w_{α, β}(t) dt = 1` for
`-1 < α`, `-1 < β`, `n : ℕ`, and `x : ℝ`. -/
theorem integral_jacobiKernel_mul_jacobiWeight_eq_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (x : ℝ) :
    ∫ t in (-1 : ℝ)..1, jacobiKernel α β n x t * Polynomial.jacobiWeight α β t = 1 := by
  have hfun : (fun t ↦ jacobiKernel α β n x t * Polynomial.jacobiWeight α β t) =
      fun t ↦ ∑ j ∈ Finset.range (n + 1),
        ((Polynomial.jacobiPoly ℝ α β j).eval x / Polynomial.jacobiNormSq α β j) *
          ((1 - t) ^ α * (1 + t) ^ β * (Polynomial.jacobiPoly ℝ α β j).eval t *
            (Polynomial.jacobiPoly ℝ α β 0).eval t) := by
    ext t
    simp only [jacobiKernel_def, Finset.sum_mul, Polynomial.jacobiWeight_def,
      Polynomial.jacobiPoly_zero, Polynomial.eval_one, mul_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    rw [Finset.sum_eq_single 0]
    · have h0 : ∫ t in (-1 : ℝ)..1, (1 - t) ^ α * (1 + t) ^ β *
          (Polynomial.jacobiPoly ℝ α β 0).eval t * (Polynomial.jacobiPoly ℝ α β 0).eval t =
          Polynomial.jacobiNormSq α β 0 := by
        rw [Polynomial.jacobiNormSq_def]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [Polynomial.jacobiWeight_def, sq]
        ring
      rw [h0, Polynomial.jacobiPoly_zero, Polynomial.eval_one,
        div_mul_cancel₀ _ (Polynomial.jacobiNormSq_ne_zero hα hβ 0)]
    · intro j _ hj0
      rw [Polynomial.integral_jacobiPoly_mul_eq_zero hα hβ hj0, mul_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
  · intro j _
    exact (Polynomial.intervalIntegrable_one_sub_rpow_mul_one_add_rpow_mul_jacobi
      hα hβ j 0).const_mul _

/-- Lower bound `1 ≤ jacobiLebesgueFn α β n x` for `-1 < α`, `-1 < β`, `n : ℕ`, and `x : ℝ`. -/
theorem one_le_jacobiLebesgueFn {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (x : ℝ) :
    1 ≤ jacobiLebesgueFn α β n x := by
  rw [← integral_jacobiKernel_mul_jacobiWeight_eq_one hα hβ n x, jacobiLebesgueFn_def]
  have hint1 : IntervalIntegrable
      (fun t ↦ jacobiKernel α β n x t * Polynomial.jacobiWeight α β t) volume (-1) 1 := by
    have hcont : Continuous (fun t ↦ jacobiKernel α β n x t) :=
      (continuous_jacobiKernel α β n).comp (continuous_const.prodMk continuous_id)
    refine (Polynomial.intervalIntegrable_jacobiWeight_mul hα hβ hcont.continuousOn).congr
      (fun t _ ↦ ?_)
    rw [Polynomial.jacobiWeight_def]
    ring
  refine intervalIntegral.integral_mono_on (by norm_num) hint1
    (intervalIntegrable_abs_jacobiKernel_mul_jacobiWeight hα hβ n x) fun t ht ↦ ?_
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (Polynomial.jacobiWeight_nonneg α β ht)

/-- Strict positivity of the Lebesgue function `0 < jacobiLebesgueFn α β n x` for `-1 < α`,
`-1 < β`, `n : ℕ`, and `x : ℝ`. -/
theorem jacobiLebesgueFn_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (x : ℝ) :
    0 < jacobiLebesgueFn α β n x :=
  lt_of_lt_of_le zero_lt_one (one_le_jacobiLebesgueFn hα hβ n x)

/-- Closed-form squared `L²` norm for `α = 0` and `-1 < β`:
`Polynomial.jacobiNormSq 0 β j = 2 ^ (β + 1) / (2 * j + β + 1)`. -/
theorem jacobiNormSq_zero_left {β : ℝ} (hβ : -1 < β) (j : ℕ) :
    Polynomial.jacobiNormSq 0 β j = 2 ^ (β + 1) / (2 * (j : ℝ) + β + 1) := by
  rw [Polynomial.jacobiNormSq_eq (by norm_num) hβ j (Or.inr (by linarith))]
  have hΓ1 : Real.Gamma ((j : ℝ) + 0 + 1) = (j ! : ℝ) := by
    rw [add_zero, Real.Gamma_nat_eq_factorial]
  have hΓ2 : Real.Gamma ((j : ℝ) + 0 + β + 1) = Real.Gamma ((j : ℝ) + β + 1) := by
    congr 1; ring
  have hΓne : Real.Gamma ((j : ℝ) + β + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
  have hjne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  rw [hΓ1, hΓ2, zero_add, add_zero]
  field_simp [hΓne, hjne]

/-- Endpoint Christoffel–Darboux identity at `x = 1` for `α = 0` and `-1 < β`:
`jacobiKernel 0 β n 1 x = (n + β + 1) / 2 ^ (β + 1) * (Polynomial.jacobiPoly ℝ 1 β n).eval x`.
-/
theorem jacobiKernel_one_left {β : ℝ} (hβ : -1 < β) (n : ℕ) (x : ℝ) :
    jacobiKernel 0 β n 1 x =
      ((n : ℝ) + β + 1) / 2 ^ (β + 1) * (Polynomial.jacobiPoly ℝ 1 β n).eval x := by
  have hsum : ∑ j ∈ Finset.range (n + 1),
      (2 * (j : ℝ) + β + 1) * (Polynomial.jacobiPoly ℝ 0 β j).eval x =
      ((n : ℝ) + β + 1) * (Polynomial.jacobiPoly ℝ 1 β n).eval x := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hshift := congrArg (Polynomial.eval x)
        (Polynomial.jacobiPoly_param_shift_alpha_cleared ℝ 1 β k)
      simp only [eval_sub, eval_mul, eval_C] at hshift
      rw [sub_self] at hshift
      push_cast
      linear_combination hshift
  rw [jacobiKernel_def]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (Polynomial.jacobiPoly ℝ 0 β j).eval 1 * (Polynomial.jacobiPoly ℝ 0 β j).eval x /
        Polynomial.jacobiNormSq 0 β j =
      (2 ^ (β + 1))⁻¹ * ((2 * (j : ℝ) + β + 1) * (Polynomial.jacobiPoly ℝ 0 β j).eval x) := by
    intro j _
    rw [Polynomial.eval_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self,
      Nat.cast_one, one_mul, jacobiNormSq_zero_left hβ j, div_div_eq_mul_div, div_eq_inv_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum]
  ring

end KernelsAndLebesgue

section WeightedJacobiRadau

/-- The weighted Jacobi–Radau function
`Q_m^{(β)}(x) = 2^{-β-1} (1 + x)^{β+1} P_{m-1}^{(0, β+1)}(x)` for `m ≥ 1`. -/
@[expose] def jacobiRadau (β : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  2 ^ (-β - 1) * (1 + x) ^ (β + 1) * (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).eval x

/-- Definitional expansion of `jacobiRadau`. -/
theorem jacobiRadau_def (β : ℝ) (m : ℕ) (x : ℝ) :
    jacobiRadau β m x =
      2 ^ (-β - 1) * (1 + x) ^ (β + 1) * (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).eval x :=
  rfl

/-- The Jacobi–Radau angular frequency `ω_m = √(m (m + β))`. -/
@[expose] def radauFreq (β : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt ((m : ℝ) * ((m : ℝ) + β))

/-- Definitional expansion of `radauFreq`. -/
theorem radauFreq_def (β : ℝ) (m : ℕ) :
    radauFreq β m = Real.sqrt ((m : ℝ) * ((m : ℝ) + β)) :=
  rfl

/-- The angular damping coefficient `H_β(θ) = (β + 1 - β cos θ) / sin θ`. -/
@[expose] def radauDamping (β θ : ℝ) : ℝ :=
  (β + 1 - β * Real.cos θ) / Real.sin θ

/-- Definitional expansion of `radauDamping`. -/
theorem radauDamping_def (β θ : ℝ) :
    radauDamping β θ = (β + 1 - β * Real.cos θ) / Real.sin θ :=
  rfl

/-- The angular Jacobi–Radau function `Y_m(θ) = Q_m^{(β)}(cos θ)`. -/
@[expose] def radauAngular (β : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  jacobiRadau β m (Real.cos θ)

/-- Definitional expansion of `radauAngular`. -/
theorem radauAngular_def (β : ℝ) (m : ℕ) (θ : ℝ) :
    radauAngular β m θ = jacobiRadau β m (Real.cos θ) :=
  rfl

/-- The right-endpoint exponent `ρ = 2 (β + 1)`. -/
@[expose] def radauRho (β : ℝ) : ℝ :=
  2 * (β + 1)

/-- Definitional expansion of `radauRho`. -/
theorem radauRho_def (β : ℝ) :
    radauRho β = 2 * (β + 1) :=
  rfl

/-- The right-endpoint leading constant `C_{m, β} = (-1)^{m-1} C(β + m, m - 1) / 2^ρ`. -/
@[expose] def radauRightConst (β : ℝ) (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m - 1) * Ring.choose (β + 1 + ((m - 1 : ℕ) : ℝ)) (m - 1) / (2 : ℝ) ^ (radauRho β)

/-- Definitional expansion of `radauRightConst`. -/
theorem radauRightConst_def (β : ℝ) (m : ℕ) :
    radauRightConst β m =
      (-1 : ℝ) ^ (m - 1) * Ring.choose (β + 1 + ((m - 1 : ℕ) : ℝ)) (m - 1) /
        (2 : ℝ) ^ (radauRho β) :=
  rfl

/-- Strict positivity of `radauFreq β m` for `-1 < β` and `1 ≤ m`. -/
theorem radauFreq_pos {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    0 < radauFreq β m := by
  rw [radauFreq_def, Real.sqrt_pos]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact mul_pos (by linarith) (by linarith)

/-- Squared frequency identity `radauFreq β m ^ 2 = m * (m + β)` for `-1 < β` and `m : ℕ`. -/
theorem radauFreq_sq {β : ℝ} (hβ : -1 < β) (m : ℕ) :
    radauFreq β m ^ 2 = (m : ℝ) * ((m : ℝ) + β) := by
  rw [radauFreq_def]
  refine Real.sq_sqrt ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_nonneg (by linarith) (by linarith)

/-- Positivity of `radauRho β = 2 * (β + 1)` for `-1 < β`. -/
theorem radauRho_pos {β : ℝ} (hβ : -1 < β) : 0 < radauRho β := by
  rw [radauRho_def]
  linarith

/-- Nonvanishing of `radauRightConst β m` for `-1 < β` and `m : ℕ`. -/
theorem radauRightConst_ne_zero {β : ℝ} (hβ : -1 < β) (m : ℕ) :
    radauRightConst β m ≠ 0 := by
  rw [radauRightConst_def]
  have hsign := Polynomial.eval_neg_one_jacobiPoly_sign 0 (by linarith : -1 < β + 1) (m - 1)
  rw [Polynomial.eval_neg_one_jacobiPoly, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul] at hsign
  have h2 : (2 : ℝ) ^ (radauRho β) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hsign.ne') h2

/-- Strict positivity of `radauDamping β θ` for `-1 / 2 ≤ β` and `θ ∈ (0, π)`. -/
theorem radauDamping_pos {β : ℝ} (hβ : -1 / 2 ≤ β) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < radauDamping β θ := by
  rw [radauDamping_def]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have h1c : 0 < 1 - Real.cos θ :=
    TauCeti.one_sub_cos_pos hθ.1 (lt_trans hθ.2 (by linarith [Real.pi_pos]))
  have hc1 : 0 < 1 + Real.cos θ :=
    TauCeti.one_add_cos_pos (by linarith [hθ.1, Real.pi_pos]) hθ.2
  have hnum : β + 1 - β * Real.cos θ =
      (2 * β + 1) * (1 - Real.cos θ) / 2 + (1 + Real.cos θ) / 2 := by ring
  refine div_pos ?_ hsin
  rw [hnum]
  have h1 : 0 ≤ (2 * β + 1) * (1 - Real.cos θ) / 2 :=
    div_nonneg (mul_nonneg (by linarith) h1c.le) (by norm_num)
  linarith

/-- Weighted Jacobi differentiation identity: for `1 ≤ m` and `-1 < x`,
`d/dt ((1 + t)^{β+1} P_{m-1}^{(0, β+1)}(t))|_{t=x} = (m + β) (1 + x)^β P_{m-1}^{(1, β)}(x)`. -/
theorem hasDerivAt_one_add_rpow_mul_jacobiPoly (β : ℝ) {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : -1 < x) :
    HasDerivAt
      (fun t ↦ (1 + t) ^ (β + 1) * (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).eval t)
      (((m : ℝ) + β) * (1 + x) ^ β * (Polynomial.jacobiPoly ℝ 1 β (m - 1)).eval x) x := by
  have hx1 : 0 < 1 + x := by linarith
  have hdrpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (β + 1)) ((β + 1) * (1 + x) ^ β) x :=
    (((hasDerivAt_id x).const_add 1).rpow_const (Or.inl hx1.ne')).congr_deriv
      (by simp [add_sub_cancel_right])
  have hdpoly := (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).hasDerivAt x
  refine (hdrpow.mul hdpoly).congr_deriv ?_
  have hr : (1 + x) ^ (β + 1) = (1 + x) ^ β * (x + 1) := by
    rw [Real.rpow_add hx1, Real.rpow_one, add_comm 1 x]
  have hshift := congrArg (Polynomial.eval x)
    (Polynomial.jacobiPoly_differential_shift ℝ 0 (β + 1) (m - 1))
  simp only [eval_add, eval_mul, eval_X, eval_one, eval_C, zero_add, add_sub_cancel_right]
    at hshift
  have hm_cast : ((m - 1 : ℕ) : ℝ) + (β + 1) = (m : ℝ) + β := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    ring
  rw [hm_cast] at hshift
  rw [hr]
  calc (β + 1) * (1 + x) ^ β * (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).eval x +
        (1 + x) ^ β * (x + 1) * (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).derivative.eval x
      = (1 + x) ^ β * ((x + 1) * (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).derivative.eval x +
          (β + 1) * (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).eval x) := by ring
    _ = (1 + x) ^ β * (((m : ℝ) + β) * (Polynomial.jacobiPoly ℝ 1 β (m - 1)).eval x) := by
          rw [hshift]
    _ = ((m : ℝ) + β) * (1 + x) ^ β * (Polynomial.jacobiPoly ℝ 1 β (m - 1)).eval x := by ring

/-- Derivative of `jacobiRadau β m` on `(-1, ∞)` for `β : ℝ`, `1 ≤ m`, and `-1 < x`. -/
theorem hasDerivAt_jacobiRadau (β : ℝ) {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : -1 < x) :
    HasDerivAt (jacobiRadau β m)
      (((m : ℝ) + β) / 2 ^ (β + 1) * (1 + x) ^ β *
        (Polynomial.jacobiPoly ℝ 1 β (m - 1)).eval x) x := by
  have hfun : jacobiRadau β m = fun t ↦ 2 ^ (-β - 1) *
      ((1 + t) ^ (β + 1) * (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).eval t) := by
    ext t
    rw [jacobiRadau_def, mul_assoc]
  rw [hfun]
  refine ((hasDerivAt_one_add_rpow_mul_jacobiPoly β hm hx).const_mul (2 ^ (-β - 1))).congr_deriv ?_
  have h2 : (2 : ℝ) ^ (-β - 1) = (2 ^ (β + 1))⁻¹ := by
    rw [show (-β - 1 : ℝ) = -(β + 1) by ring, Real.rpow_neg two_pos.le]
  rw [h2]
  ring

/-- Continuity of `jacobiRadau β m` on `ℝ` for `-1 < β`. -/
theorem continuous_jacobiRadau {β : ℝ} (hβ : -1 < β) (m : ℕ) :
    Continuous (jacobiRadau β m) := by
  have hfun : jacobiRadau β m = fun x ↦
      2 ^ (-β - 1) * (1 + x) ^ (β + 1) * (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).eval x :=
    rfl
  rw [hfun]
  have hrpow : Continuous (fun x : ℝ ↦ (1 + x) ^ (β + 1)) :=
    (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)
  exact (continuous_const.mul hrpow).mul (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).continuous

/-- Continuity of `jacobiRadau β m` on `[-1, 1]` for `-1 < β`. -/
theorem continuousOn_jacobiRadau_Icc {β : ℝ} (hβ : -1 < β) (m : ℕ) :
    ContinuousOn (jacobiRadau β m) (Set.Icc (-1 : ℝ) 1) :=
  (continuous_jacobiRadau hβ m).continuousOn

/-- Interval integrability of `deriv (jacobiRadau β m)` on `[-1, 1]` for `-1 < β` and `1 ≤ m`. -/
theorem integrable_deriv_jacobiRadau {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    IntervalIntegrable (deriv (jacobiRadau β m)) volume (-1) 1 := by
  let g : ℝ → ℝ := fun x ↦
    ((m : ℝ) + β) / 2 ^ (β + 1) * (1 + x) ^ β * (Polynomial.jacobiPoly ℝ 1 β (m - 1)).eval x
  have hg_int : IntervalIntegrable g volume (-1) 1 := by
    have h0 := (Polynomial.intervalIntegrable_jacobiWeight_mul (α := (0 : ℝ)) (β := β)
      (by norm_num) hβ (Polynomial.jacobiPoly ℝ 1 β (m - 1)).continuous.continuousOn).const_mul
      (((m : ℝ) + β) / 2 ^ (β + 1))
    refine h0.congr (fun x _ ↦ ?_)
    simp only [g, Real.rpow_zero, one_mul]
    ring
  refine hg_int.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with x hx
  exact (hasDerivAt_jacobiRadau β hm hx.1).deriv.symm

/-- Primitive kernel identity: for `-1 < β`, `n : ℕ`, and `-1 < x`,
`(1 + x) ^ β * jacobiKernel 0 β n 1 x = deriv (jacobiRadau β (n + 1)) x`. -/
theorem jacobiKernel_one_left_mul_rpow_eq_deriv {β : ℝ} (hβ : -1 < β) (n : ℕ) {x : ℝ}
    (hx : -1 < x) :
    (1 + x) ^ β * jacobiKernel 0 β n 1 x = deriv (jacobiRadau β (n + 1)) x := by
  rw [jacobiKernel_one_left hβ n x, (hasDerivAt_jacobiRadau β (by omega : 1 ≤ n + 1) hx).deriv,
    Nat.add_sub_cancel]
  push_cast
  ring

/-- Right endpoint value `jacobiRadau β m 1 = 1`. -/
@[simp]
theorem jacobiRadau_one (β : ℝ) (m : ℕ) : jacobiRadau β m 1 = 1 := by
  rw [jacobiRadau_def, Polynomial.eval_one_jacobiPoly, zero_add, Ring.choose_natCast,
    Nat.choose_self, Nat.cast_one, mul_one, show (1 : ℝ) + 1 = 2 by norm_num,
    ← Real.rpow_add two_pos, show (-β - 1) + (β + 1) = 0 by ring, Real.rpow_zero]

/-- Left endpoint value `jacobiRadau β m (-1) = 0` for `-1 < β`. -/
@[simp]
theorem jacobiRadau_neg_one {β : ℝ} (hβ : -1 < β) (m : ℕ) : jacobiRadau β m (-1) = 0 := by
  rw [jacobiRadau_def, add_neg_cancel, Real.zero_rpow (by linarith), mul_zero, zero_mul]

/-- Right endpoint derivative `deriv (jacobiRadau β m) 1 = radauFreq β m ^ 2 / 2` for `-1 < β`
and `1 ≤ m`. -/
theorem deriv_jacobiRadau_one {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    deriv (jacobiRadau β m) 1 = radauFreq β m ^ 2 / 2 := by
  rw [(hasDerivAt_jacobiRadau β hm (by norm_num : (-1 : ℝ) < 1)).deriv,
    Polynomial.eval_one_jacobiPoly]
  have hch : Ring.choose ((1 : ℝ) + ((m - 1 : ℕ) : ℝ)) (m - 1) = (m : ℝ) := by
    rw [show (1 : ℝ) + ((m - 1 : ℕ) : ℝ) = (m : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one]; ring,
      Ring.choose_natCast]
    have hcm : m.choose (m - 1) = m := by
      conv_lhs => rw [← Nat.choose_symm (Nat.sub_le m 1), Nat.sub_sub_self hm, Nat.choose_one_right]
    exact_mod_cast hcm
  have h2pow : (2 : ℝ) ^ (β + 1) = 2 ^ β * 2 := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
  have h2ne : (2 : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos two_pos β).ne'
  rw [hch, show (1 : ℝ) + 1 = 2 by norm_num, h2pow, radauFreq_sq hβ m]
  field_simp [h2ne]

/-- At `β = 0` and `1 ≤ m`, `jacobiRadau 0 m x = P_m^{(0, -1)}(x)`. -/
theorem jacobiRadau_zero_eq_neg_one {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    jacobiRadau 0 m x = (Polynomial.jacobiPoly ℝ 0 (-1) m).eval x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 := congrArg (Polynomial.eval x)
    (Polynomial.one_add_X_mul_jacobiPoly_cleared ℝ 0 0 k)
  have h2 := congrArg (Polynomial.eval x)
    (Polynomial.jacobiPoly_param_shift_beta_cleared ℝ 0 0 k)
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, add_zero, zero_add, zero_sub] at h1 h2
  have hk : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  rw [jacobiRadau_def, Nat.add_sub_cancel, neg_zero, zero_sub, zero_add, Real.rpow_neg_one,
    Real.rpow_one]
  have h1' : (2 * (k : ℝ) + 2) * (2⁻¹ * (x + 1)) * (Polynomial.jacobiPoly ℝ 0 1 k).eval x =
      (2 * ((k : ℝ) + 1)) * (Polynomial.jacobiPoly ℝ 0 (-1) (k + 1)).eval x := by
    linarith [h1, h2]
  have hk2 : 2 * (k : ℝ) + 2 = 2 * ((k : ℝ) + 1) := by ring
  rw [hk2] at h1'
  apply mul_left_cancel₀ hk
  linear_combination h1'

/-- At `β = 0` and `1 ≤ m`, `jacobiRadau 0 m x = (P_m(x) + P_{m-1}(x)) / 2`. -/
theorem jacobiRadau_zero_eq_legendre_avg {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    jacobiRadau 0 m x =
      ((Polynomial.jacobiPoly ℝ 0 0 m).eval x +
        (Polynomial.jacobiPoly ℝ 0 0 (m - 1)).eval x) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 := congrArg (Polynomial.eval x)
    (Polynomial.one_add_X_mul_jacobiPoly_cleared ℝ 0 0 k)
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, add_zero, zero_add] at h1
  rw [jacobiRadau_def, Nat.add_sub_cancel, neg_zero, zero_sub, zero_add, Real.rpow_neg_one,
    Real.rpow_one]
  apply mul_left_cancel₀ (by positivity : (2 * ((k : ℝ) + 1)) ≠ 0)
  linear_combination h1

/-- Smoothness (`C^ω`, hence `C^∞`) of `jacobiRadau β m` on `(-1, ∞)`. -/
theorem contDiffOn_jacobiRadau (β : ℝ) (m : ℕ) :
    ContDiffOn ℝ ⊤ (jacobiRadau β m) (Set.Ioi (-1 : ℝ)) := by
  have hfun : jacobiRadau β m = fun x ↦
      2 ^ (-β - 1) * (1 + x) ^ (β + 1) * (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).eval x :=
    rfl
  rw [hfun]
  have h1 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ (1 + x) ^ (β + 1)) (Set.Ioi (-1 : ℝ)) :=
    (contDiffOn_const.add contDiffOn_id).rpow_const_of_ne fun x hx ↦
      by dsimp; linarith [Set.mem_Ioi.mp hx]
  have hpoly : ContDiff ℝ ⊤
      (fun x : ℝ ↦ (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).eval x) := by
    simpa using (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).contDiff_aeval (𝕜 := ℝ) ⊤
  exact (contDiffOn_const.mul h1).mul hpoly.contDiffOn

private lemma hasDerivAt_jacobiRadau_aux (β : ℝ) (m : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (jacobiRadau β m)
      (2 ^ (-β - 1) * ((β + 1) * (1 + x) ^ β *
        (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).eval x +
        (1 + x) ^ (β + 1) * (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).derivative.eval x))
      x := by
  have hx1 : 0 < 1 + x := by linarith
  have hdrpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (β + 1)) ((β + 1) * (1 + x) ^ β) x :=
    (((hasDerivAt_id x).const_add 1).rpow_const (Or.inl hx1.ne')).congr_deriv
      (by simp [add_sub_cancel_right])
  have hfun : jacobiRadau β m = fun t ↦ 2 ^ (-β - 1) *
      ((1 + t) ^ (β + 1) * (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).eval t) := by
    ext t; rw [jacobiRadau_def, mul_assoc]
  rw [hfun]
  exact (hdrpow.mul ((Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).hasDerivAt x)).const_mul
    (2 ^ (-β - 1))

/-- Second derivative of `jacobiRadau β m` on `(-1, ∞)` expressed via `U = P_{m-1}^{(0, β+1)}`.
-/
theorem jacobiRadau_second_deriv (β : ℝ) (m : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 2 (jacobiRadau β m) x =
      2 ^ (-β - 1) *
        ((β + 1) * β * (1 + x) ^ (β - 1) * (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).eval x +
          2 * (β + 1) * (1 + x) ^ β *
            (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).derivative.eval x +
          (1 + x) ^ (β + 1) *
            (Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)).derivative.derivative.eval x) := by
  let U := Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)
  let g : ℝ → ℝ := fun t ↦
    2 ^ (-β - 1) * ((β + 1) * (1 + t) ^ β * U.eval t + (1 + t) ^ (β + 1) * U.derivative.eval t)
  have hev : deriv (jacobiRadau β m) =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact (hasDerivAt_jacobiRadau_aux β m ht).deriv
  have hx1 : 0 < 1 + x := by linarith
  have hd_b : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ β) (β * (1 + x) ^ (β - 1)) x :=
    (((hasDerivAt_id x).const_add 1).rpow_const (Or.inl hx1.ne')).congr_deriv
      (by simp [sub_eq_add_neg])
  have hd_b1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (β + 1)) ((β + 1) * (1 + x) ^ β) x :=
    (((hasDerivAt_id x).const_add 1).rpow_const (Or.inl hx1.ne')).congr_deriv
      (by simp [add_sub_cancel_right])
  have hd_g : HasDerivAt g
      (2 ^ (-β - 1) * ((β + 1) * β * (1 + x) ^ (β - 1) * U.eval x +
        2 * (β + 1) * (1 + x) ^ β * U.derivative.eval x +
        (1 + x) ^ (β + 1) * U.derivative.derivative.eval x)) x := by
    have h1 := (hd_b.const_mul (β + 1)).mul (U.hasDerivAt x)
    have h2 := hd_b1.mul (U.derivative.hasDerivAt x)
    exact ((h1.add h2).const_mul (2 ^ (-β - 1))).congr_deriv (by ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hd_g.congr_of_eventuallyEq hev).deriv

/-- **Jacobi–Radau second-order differential equation** on `(-1, ∞)`: for `-1 < β`, `1 ≤ m`, and
`-1 < x`, `(1 - x^2) Q_m''(x) + ((β - 1) x - (β + 1)) Q_m'(x) + ω_m^2 Q_m(x) = 0`. -/
theorem jacobiRadau_ode {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : -1 < x) :
    (1 - x ^ 2) * iteratedDeriv 2 (jacobiRadau β m) x +
      ((β - 1) * x - (β + 1)) * deriv (jacobiRadau β m) x +
      radauFreq β m ^ 2 * jacobiRadau β m x = 0 := by
  let U := Polynomial.jacobiPoly ℝ 0 (β + 1) (m - 1)
  have hx1 : 0 < 1 + x := by linarith
  have hQ' := (hasDerivAt_jacobiRadau_aux β m hx).deriv
  have hQ'' := jacobiRadau_second_deriv β m hx
  have hr_b : (1 + x) ^ β = (1 + x) * (1 + x) ^ (β - 1) := by
    calc (1 + x) ^ β = (1 + x) ^ (1 + (β - 1)) := by congr 1; ring
      _ = (1 + x) * (1 + x) ^ (β - 1) := by rw [Real.rpow_add hx1, Real.rpow_one]
  have hr_b1 : (1 + x) ^ (β + 1) = (1 + x) ^ 2 * (1 + x) ^ (β - 1) := by
    calc (1 + x) ^ (β + 1) = (1 + x) ^ ((2 : ℝ) + (β - 1)) := by congr 1; ring
      _ = (1 + x) ^ 2 * (1 + x) ^ (β - 1) := by rw [Real.rpow_add hx1, Real.rpow_two]
  have hodeU := congrArg (Polynomial.eval x) (Polynomial.jacobiPoly_ode ℝ 0 (β + 1) (m - 1))
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, zero_add,
    add_zero, eval_zero] at hodeU
  have hdeg : ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) + (β + 1) + 1) =
      (m : ℝ) * ((m : ℝ) + β) - (β + 1) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    ring
  rw [hdeg] at hodeU
  rw [hQ'', hQ', jacobiRadau_def, radauFreq_sq hβ m]
  change (1 - x ^ 2) * (2 ^ (-β - 1) * ((β + 1) * β * (1 + x) ^ (β - 1) * U.eval x +
      2 * (β + 1) * (1 + x) ^ β * U.derivative.eval x +
      (1 + x) ^ (β + 1) * U.derivative.derivative.eval x)) +
    ((β - 1) * x - (β + 1)) * (2 ^ (-β - 1) * ((β + 1) * (1 + x) ^ β * U.eval x +
      (1 + x) ^ (β + 1) * U.derivative.eval x)) +
    (m : ℝ) * ((m : ℝ) + β) * (2 ^ (-β - 1) * (1 + x) ^ (β + 1) * U.eval x) = 0
  rw [hr_b, hr_b1]
  linear_combination (2 ^ (-β - 1) * (1 + x) ^ 2 * (1 + x) ^ (β - 1)) * hodeU

end WeightedJacobiRadau

end Papers.arxiv_2609_13030
