module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Heredia, "From Adam to Adam-Like
   Lagrangians: Second-Order Nonlocal Dynamics", arXiv:2602.09101 (v1),
   https://arxiv.org/abs/2602.09101. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09101.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc
import Papers.arxiv_2602_09101.AlphaRecovery
import Papers.arxiv_2602_09101.InertialDynamics

/-!
# Rosenbrock-Type Bifurcation, Running Envelope, and Picard IDE Witness

Formalizes the one-dimensional Rosenbrock-type objective landscape and pitchfork/saddle-node
critical-point bifurcation at `c = 2`, the fast-mode explicit Euler amplification factor, the
backward running upper envelope exponential-plus-offset bound, and a genuine non-degenerate
multi-dimensional (`d = 2`) continuous-time trajectory solving `SolvesInertialAdamOn` via Banach's
contraction mapping theorem (`ContractingWith.efixedPoint'`) for `arXiv:2602.09101v1` (*From Adam
to Adam-Like Lagrangians: Second-Order Nonlocal Dynamics* by Carlos Heredia).

## Main declarations

- **1D Rosenbrock-type objective & critical-point bifurcation**: `rosenbrock1d`,
  `rosenbrock1d_one`, `rosenbrock1d_nonneg`, `rosenbrock1d_eq_zero_iff`, `contDiff_rosenbrock1d`,
  `isCompact_sublevelSet_rosenbrock1d`, `hasDerivAt_rosenbrock1d`, `deriv_rosenbrock1d`,
  `deriv_rosenbrock1d_factored`, `deriv_deriv_rosenbrock1d`, `iteratedDeriv_two_rosenbrock1d`,
  `deriv_rosenbrock1d_eq_zero_iff_of_lt_two`, `deriv_rosenbrock1d_eq_zero_iff_of_eq_two`,
  `rosenbrockCritPlus`, `rosenbrockCritMinus`, `rosenbrockCritMinus_lt_rosenbrockCritPlus`,
  `rosenbrockCritPlus_neg`, `rosenbrockCritMinus_neg`,
  `deriv_rosenbrock1d_eq_zero_iff_of_gt_two`, `deriv_deriv_rosenbrock1d_one_pos`,
  `isLocalMin_rosenbrock1d_one`, `deriv_deriv_rosenbrock1d_critPlus_neg`,
  `isLocalMax_rosenbrock1d_critPlus`, `deriv_deriv_rosenbrock1d_critMinus_pos`,
  `isLocalMin_rosenbrock1d_critMinus`, `rosenbrock1d_critMinus_pos`,
  `exists_rosenbrock1d_sub_eq_half_second_deriv`, `abs_rosenbrock1d_sub_le_half_second_deriv_sq`.
- **Convex baseline, fast-mode Euler factor & running envelope**: `rosenbrock1d_zero`,
  `strongConvexOn_rosenbrock1d_zero`, `fastModeEulerFactor`, `fastModeEulerFactor_self`,
  `fastModeEulerFactor_div_five`, `abs_fastModeEulerFactor_lt_one_iff`, `runningEnvelope`,
  `le_runningEnvelope`, `exists_mem_Icc_eq_runningEnvelope`, `runningEnvelope_le_exp_offset`.
- **Picard fixed-point IDE witness on `EuclideanSpace ℝ (Fin 2)`**: `witnessLoss`, `witnessInit`,
  `norm_witnessInit`, `witnessInit_ne_zero`, `witnessLoss_witnessInit`, `contDiff_witnessLoss`,
  `gradient_witnessLoss`, `gradient_witnessLoss_witnessInit_ne_zero`,
  `sublevelSet_witnessLoss_eq_closedBall`, `isCompact_sublevelSet_witnessLoss`,
  `convex_sublevelSet_witnessLoss`, `strongConvexOn_witnessLoss`,
  `sInf_witnessLoss_sublevelSet`, `exists_witness_inertialAdam_solution`.

## Source correspondence

Read against `iclr_conference.tex` (`arXiv:2602.09101v1`), under
standard Lean axioms:
- Section 5 (`\label{sec:Numerical_Simulations}`, lines 1394–1414): `rosenbrock1d` and its
  unimodal (`c < 2`),
  critical (`c = 2`), and bistable (`2 < c`) critical-point classification.
- Section 5.1 (`\label{alg:IDESolver}`, lines 1424–1483): `fastModeEulerFactor` and the Picard
  contraction fixed-point construction `exists_witness_inertialAdam_solution`.
- Section 5.2 (lines 1498–1501): `exists_rosenbrock1d_sub_eq_half_second_deriv` and
  `abs_rosenbrock1d_sub_le_half_second_deriv_sq`.
- Section 5.4 (`\label{eq:exp_offset_bound}`, lines 1541–1559): `rosenbrock1d_zero`,
  `strongConvexOn_rosenbrock1d_zero`, `runningEnvelope`, and `runningEnvelope_le_exp_offset`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09101

open BoundedContinuousFunction Filter MeasureTheory Optimization Real Set
open scoped ContDiff NNReal RealInnerProductSpace Topology

/-! ### 1. One-Dimensional Rosenbrock-Type Objective and Critical-Point Bifurcation -/

/-- One-dimensional Rosenbrock-type quartic objective `f_c(θ) = (1 - θ)^2 + c * (θ^2 - 1)^2`
with nonconvexity parameter `c : ℝ`. -/
def rosenbrock1d (c θ : ℝ) : ℝ := (1 - θ) ^ 2 + c * (θ ^ 2 - 1) ^ 2

/-- Unfolding equation for `rosenbrock1d`. -/
theorem rosenbrock1d_def (c θ : ℝ) : rosenbrock1d c θ = (1 - θ) ^ 2 + c * (θ ^ 2 - 1) ^ 2 := rfl

/-- Vanishing `rosenbrock1d c 1 = 0` at `θ = 1`. -/
@[simp, grind =]
theorem rosenbrock1d_one (c : ℝ) : rosenbrock1d c 1 = 0 := by simp [rosenbrock1d]

/-- Nonnegativity `0 ≤ rosenbrock1d c θ` for all `c ≥ 0` and `θ : ℝ`. -/
theorem rosenbrock1d_nonneg {c : ℝ} (hc : 0 ≤ c) (θ : ℝ) : 0 ≤ rosenbrock1d c θ :=
  add_nonneg (sq_nonneg _) (mul_nonneg hc (sq_nonneg _))

/-- For every `c ≥ 0`, `θ = 1` is the unique zero (and unique global minimizer) of
`rosenbrock1d c`. -/
theorem rosenbrock1d_eq_zero_iff {c θ : ℝ} (hc : 0 ≤ c) : rosenbrock1d c θ = 0 ↔ θ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rosenbrock1d_one c⟩
  rw [rosenbrock1d_def] at h
  linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (1 - θ), sq_nonneg (θ ^ 2 - 1)] :
    (1 - θ) ^ 2 = 0)]

/-- Smoothness (`C^∞`) of the Rosenbrock-type objective `θ ↦ rosenbrock1d c θ`. -/
theorem contDiff_rosenbrock1d (c : ℝ) : ContDiff ℝ ∞ (rosenbrock1d c) := by
  rw [funext (rosenbrock1d_def c)]; fun_prop

/-- Coercivity of the quadratic term implies compactness of `{θ : ℝ | rosenbrock1d c θ ≤ R}`
when `c ≥ 0`. -/
theorem isCompact_sublevelSet_rosenbrock1d {c : ℝ} (hc : 0 ≤ c) (R : ℝ) :
    IsCompact {θ : ℝ | rosenbrock1d c θ ≤ R} := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall 1 (Real.sqrt R))
    (isClosed_le (contDiff_rosenbrock1d c).continuous continuous_const) fun θ hθ ↦ ?_
  rw [Metric.mem_closedBall, Real.dist_eq]
  have hsq : (θ - 1) ^ 2 ≤ R := by
    linarith [rosenbrock1d_def c θ, mul_nonneg hc (sq_nonneg (θ ^ 2 - 1)),
      show (θ - 1) ^ 2 = (1 - θ) ^ 2 by ring, show rosenbrock1d c θ ≤ R from hθ]
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

/-- Pointwise derivative `HasDerivAt` of `rosenbrock1d c` at `θ`. -/
theorem hasDerivAt_rosenbrock1d (c θ : ℝ) :
    HasDerivAt (rosenbrock1d c) (2 * (θ - 1) + 4 * c * θ * (θ ^ 2 - 1)) θ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - θ) * (-1)) θ :=
    (((hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id' θ)).fun_pow 2).congr_deriv (by ring)
  have hpow2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * θ) θ :=
    (((hasDerivAt_id' θ).fun_pow 2).sub_const 1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ c * (x ^ 2 - 1) ^ 2) (c * (2 * (θ ^ 2 - 1) * (2 * θ))) θ :=
    ((hpow2.fun_pow 2).const_mul c).congr_deriv (by ring)
  exact (h1.fun_add h2).congr_deriv (by ring)

/-- First derivative formula `f'_c(θ) = 2(θ - 1) + 4 c θ (θ^2 - 1)`. -/
theorem deriv_rosenbrock1d (c θ : ℝ) :
    deriv (rosenbrock1d c) θ = 2 * (θ - 1) + 4 * c * θ * (θ ^ 2 - 1) :=
  (hasDerivAt_rosenbrock1d c θ).deriv

/-- Factored first derivative `f'_c(θ) = 2(θ - 1)(2 c θ^2 + 2 c θ + 1)`. -/
theorem deriv_rosenbrock1d_factored (c θ : ℝ) :
    deriv (rosenbrock1d c) θ = 2 * (θ - 1) * (2 * c * θ ^ 2 + 2 * c * θ + 1) := by
  rw [deriv_rosenbrock1d]; ring

/-- Second derivative `f''_c(θ) = 2 + 12 c θ^2 - 4 c`. -/
theorem deriv_deriv_rosenbrock1d (c θ : ℝ) :
    deriv (deriv (rosenbrock1d c)) θ = 2 + 12 * c * θ ^ 2 - 4 * c := by
  rw [funext (deriv_rosenbrock1d c)]
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * (x - 1)) 2 θ :=
    (((hasDerivAt_id' θ).sub_const 1).const_mul 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ 4 * c * x * (x ^ 2 - 1))
      ((4 * c) * (θ ^ 2 - 1) + (4 * c * θ) * (2 * θ)) θ :=
    (((hasDerivAt_id' θ).const_mul (4 * c)).congr_deriv (by ring)).mul
      ((((hasDerivAt_id' θ).pow 2).sub_const 1).congr_deriv (by ring))
  exact ((h1.add h2).congr_deriv (by ring)).deriv

/-- Second iterated derivative `iteratedDeriv 2 (rosenbrock1d c) θ = 2 + 12 c θ^2 - 4 c`. -/
theorem iteratedDeriv_two_rosenbrock1d (c θ : ℝ) :
    iteratedDeriv 2 (rosenbrock1d c) θ = 2 + 12 * c * θ ^ 2 - 4 * c := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_rosenbrock1d]

/-- Unimodal regime (`0 ≤ c < 2`): `θ = 1` is the unique critical point of `rosenbrock1d c`. -/
theorem deriv_rosenbrock1d_eq_zero_iff_of_lt_two {c θ : ℝ} (hc0 : 0 ≤ c) (hc2 : c < 2) :
    deriv (rosenbrock1d c) θ = 0 ↔ θ = 1 := by
  rw [deriv_rosenbrock1d_factored]
  have hq : 0 < 2 * c * θ ^ 2 + 2 * c * θ + 1 := by
    linarith [mul_nonneg (by linarith : 0 ≤ 2 * c) (sq_nonneg (θ + 1 / 2)),
      show 2 * c * θ ^ 2 + 2 * c * θ + 1 = 2 * c * (θ + 1 / 2) ^ 2 + (1 - c / 2) by ring]
  exact ⟨fun h ↦ by rcases mul_eq_zero.mp h with h1 | h2 <;> linarith, fun h ↦ by subst h; ring⟩

/-- Critical coalescence at `c = 2`: the critical points of `rosenbrock1d 2` are `1` and
`-1 / 2`. -/
theorem deriv_rosenbrock1d_eq_zero_iff_of_eq_two {θ : ℝ} :
    deriv (rosenbrock1d 2) θ = 0 ↔ θ = 1 ∨ θ = -1 / 2 := by
  rw [deriv_rosenbrock1d_factored,
    show 2 * (θ - 1) * (2 * 2 * θ ^ 2 + 2 * 2 * θ + 1) = 2 * (θ - 1) * (2 * θ + 1) ^ 2 by ring]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> ring⟩
  rcases mul_eq_zero.mp h with h1 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith [sq_eq_zero_iff.mp h2])

/-- Upper negative critical point `θ_+ = (-1 + √(1 - 2 / c)) / 2` in the bistable regime
`c > 2`. -/
def rosenbrockCritPlus (c : ℝ) : ℝ := (-1 + Real.sqrt (1 - 2 / c)) / 2

/-- Unfolding equation for `rosenbrockCritPlus`. -/
theorem rosenbrockCritPlus_def (c : ℝ) :
    rosenbrockCritPlus c = (-1 + Real.sqrt (1 - 2 / c)) / 2 := rfl

/-- Lower negative critical point `θ_- = (-1 - √(1 - 2 / c)) / 2` in the bistable regime
`c > 2`. -/
def rosenbrockCritMinus (c : ℝ) : ℝ := (-1 - Real.sqrt (1 - 2 / c)) / 2

/-- Unfolding equation for `rosenbrockCritMinus`. -/
theorem rosenbrockCritMinus_def (c : ℝ) :
    rosenbrockCritMinus c = (-1 - Real.sqrt (1 - 2 / c)) / 2 := rfl

private lemma disc_bounds_of_gt_two {c : ℝ} (hc : 2 < c) : 0 < 1 - 2 / c ∧ 1 - 2 / c < 1 := by
  have hc0 : 0 < c := by linarith
  exact ⟨by linarith [(div_lt_one hc0).mpr hc], by linarith [div_pos zero_lt_two hc0]⟩

/-- Strict ordering `θ_- < θ_+` between the two negative critical points when `2 < c`. -/
theorem rosenbrockCritMinus_lt_rosenbrockCritPlus {c : ℝ} (hc : 2 < c) :
    rosenbrockCritMinus c < rosenbrockCritPlus c := by
  rw [rosenbrockCritMinus_def, rosenbrockCritPlus_def]
  linarith [Real.sqrt_pos.mpr (disc_bounds_of_gt_two hc).1]

/-- Strict negativity `θ_+ < 0` of the upper secondary critical point for `2 < c`. -/
theorem rosenbrockCritPlus_neg {c : ℝ} (hc : 2 < c) : rosenbrockCritPlus c < 0 := by
  rw [rosenbrockCritPlus_def]
  have hb := disc_bounds_of_gt_two hc
  linarith [show Real.sqrt (1 - 2 / c) < 1 by simpa using Real.sqrt_lt_sqrt hb.1.le hb.2]

/-- Strict negativity `θ_- < 0` of the lower secondary critical point for `2 < c`. -/
theorem rosenbrockCritMinus_neg {c : ℝ} (hc : 2 < c) : rosenbrockCritMinus c < 0 :=
  (rosenbrockCritMinus_lt_rosenbrockCritPlus hc).trans (rosenbrockCritPlus_neg hc)

/-- Bistable regime (`2 < c`): `deriv (rosenbrock1d c) θ = 0` iff `θ ∈ {1, θ_+, θ_-}`. -/
theorem deriv_rosenbrock1d_eq_zero_iff_of_gt_two {c θ : ℝ} (hc : 2 < c) :
    deriv (rosenbrock1d c) θ = 0 ↔
      θ = 1 ∨ θ = rosenbrockCritPlus c ∨ θ = rosenbrockCritMinus c := by
  have hc0 : c ≠ 0 := by linarith
  have hsq : Real.sqrt (1 - 2 / c) ^ 2 = 1 - 2 / c := Real.sq_sqrt (disc_bounds_of_gt_two hc).1.le
  have hfac : 2 * c * θ ^ 2 + 2 * c * θ + 1 =
      2 * c * (θ - rosenbrockCritPlus c) * (θ - rosenbrockCritMinus c) := by
    rw [rosenbrockCritPlus_def, rosenbrockCritMinus_def]
    calc 2 * c * θ ^ 2 + 2 * c * θ + 1
      _ = 2 * c * (θ ^ 2 + θ + (1 - (1 - 2 / c)) / 4) := by field_simp [hc0]; ring
      _ = 2 * c * (θ ^ 2 + θ + (1 - Real.sqrt (1 - 2 / c) ^ 2) / 4) := by rw [hsq]
      _ = _ := by ring
  rw [deriv_rosenbrock1d_factored, hfac]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl) <;> ring⟩
  rcases mul_eq_zero.mp h with h1 | h23
  · exact Or.inl (by linarith)
  · rcases mul_eq_zero.mp h23 with h2 | h3
    · exact Or.inr (Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by positivity))))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

private lemma isLocalMin_of_deriv_deriv_pos {f : ℝ → ℝ} {a : ℝ} (hdiff : Differentiable ℝ f)
    (hd1_diff : Differentiable ℝ (deriv f)) (hd2_cont : Continuous (deriv (deriv f)))
    (hd1 : deriv f a = 0) (hd2 : 0 < deriv (deriv f) a) : IsLocalMin f a := by
  rcases Metric.eventually_nhds_iff.mp (hd2_cont.continuousAt.eventually (lt_mem_nhds hd2)) with
    ⟨δ, hδ, hball⟩
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  rw [Real.dist_eq] at hx
  rcases lt_trichotomy a x with hax | rfl | hxa
  · obtain ⟨η, hη, hslope⟩ := exists_deriv_eq_slope f hax
      hdiff.continuous.continuousOn hdiff.differentiableOn
    obtain ⟨ξ, hξ, hslope2⟩ := exists_deriv_eq_slope (deriv f) hη.1
      hd1_diff.continuous.continuousOn hd1_diff.differentiableOn
    have hpos2 : 0 < deriv (deriv f) ξ := hball (by
      rw [Real.dist_eq, abs_of_pos (by linarith [hξ.1])]
      linarith [hξ.2, hη.2, abs_of_pos (sub_pos.mpr hax)])
    rw [hd1, sub_zero, eq_div_iff (sub_ne_zero.mpr hη.1.ne')] at hslope2
    have hpos1 : 0 < deriv f η := by nlinarith [hη.1]
    rw [eq_div_iff (sub_ne_zero.mpr hax.ne')] at hslope
    nlinarith
  · exact le_rfl
  · obtain ⟨η, hη, hslope⟩ := exists_deriv_eq_slope f hxa
      hdiff.continuous.continuousOn hdiff.differentiableOn
    obtain ⟨ξ, hξ, hslope2⟩ := exists_deriv_eq_slope (deriv f) hη.2
      hd1_diff.continuous.continuousOn hd1_diff.differentiableOn
    have hpos2 : 0 < deriv (deriv f) ξ := hball (by
      rw [Real.dist_eq, abs_of_neg (by linarith [hξ.2])]
      linarith [hξ.1, hη.1, abs_of_neg (sub_neg.mpr hxa)])
    rw [hd1, zero_sub, eq_div_iff (sub_ne_zero.mpr hη.2.ne')] at hslope2
    have hneg1 : deriv f η < 0 := by nlinarith [hη.2]
    rw [eq_div_iff (sub_ne_zero.mpr hxa.ne')] at hslope
    nlinarith

private lemma isLocalMax_of_deriv_deriv_neg {f : ℝ → ℝ} {a : ℝ} (hdiff : Differentiable ℝ f)
    (hd1_diff : Differentiable ℝ (deriv f)) (hd2_cont : Continuous (deriv (deriv f)))
    (hd1 : deriv f a = 0) (hd2 : deriv (deriv f) a < 0) : IsLocalMax f a := by
  have hd_neg : deriv (-f) = -deriv f := funext fun _ ↦ deriv.neg
  have hd2_neg : deriv (deriv (-f)) = -deriv (deriv f) :=
    hd_neg ▸ funext fun _ ↦ deriv.neg
  exact (isLocalMin_of_deriv_deriv_pos hdiff.neg (hd_neg ▸ hd1_diff.neg)
    (hd2_neg ▸ hd2_cont.neg) (by simp [hd_neg, hd1])
    (by rw [hd2_neg, Pi.neg_apply]; linarith)).mono fun _ hx ↦ neg_le_neg_iff.mp hx

private lemma differentiable_deriv_rosenbrock1d (c : ℝ) :
    Differentiable ℝ (deriv (rosenbrock1d c)) := by
  rw [funext (deriv_rosenbrock1d c)]; fun_prop

private lemma continuous_deriv_deriv_rosenbrock1d (c : ℝ) :
    Continuous (deriv (deriv (rosenbrock1d c))) := by
  rw [funext (deriv_deriv_rosenbrock1d c)]; fun_prop

/-- Positive curvature `0 < f''_c(1)` at the global minimizer `θ = 1` for `c ≥ 0`. -/
theorem deriv_deriv_rosenbrock1d_one_pos {c : ℝ} (hc : 0 ≤ c) :
    0 < deriv (deriv (rosenbrock1d c)) 1 := by rw [deriv_deriv_rosenbrock1d]; linarith

/-- Local (and global) minimum property of `rosenbrock1d c` at `θ = 1` for `c ≥ 0`. -/
theorem isLocalMin_rosenbrock1d_one {c : ℝ} (hc : 0 ≤ c) : IsLocalMin (rosenbrock1d c) 1 :=
  Eventually.of_forall fun θ ↦ (rosenbrock1d_one c).symm ▸ rosenbrock1d_nonneg hc θ

/-- Negative curvature `f''_c(θ_+) < 0` at the barrier point `θ_+` in the bistable regime
`2 < c`. -/
theorem deriv_deriv_rosenbrock1d_critPlus_neg {c : ℝ} (hc : 2 < c) :
    deriv (deriv (rosenbrock1d c)) (rosenbrockCritPlus c) < 0 := by
  have hc0 : 0 < c := by linarith
  set s := Real.sqrt (1 - 2 / c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (disc_bounds_of_gt_two hc).1
  have hsq : s ^ 2 = 1 - 2 / c := Real.sq_sqrt (disc_bounds_of_gt_two hc).1.le
  have hval : deriv (deriv (rosenbrock1d c)) (rosenbrockCritPlus c) =
      (2 * c - 4) - 6 * c * s := by
    rw [deriv_deriv_rosenbrock1d, rosenbrockCritPlus_def,
      show Real.sqrt (1 - 2 / c) = s from rfl]
    calc 2 + 12 * c * ((-1 + s) / 2) ^ 2 - 4 * c
      _ = 2 + 3 * c * (1 - 2 * s + s ^ 2) - 4 * c := by ring
      _ = 2 + 3 * c * (1 - 2 * s + (1 - 2 / c)) - 4 * c := by rw [hsq]
      _ = (2 * c - 4) - 6 * c * s := by field_simp [hc0.ne']; ring
  have hdiff_sq : (6 * c * s) ^ 2 - (2 * c - 4) ^ 2 = 4 * (c - 2) * (8 * c + 2) := by
    calc (6 * c * s) ^ 2 - (2 * c - 4) ^ 2
      _ = 36 * c ^ 2 * (1 - 2 / c) - (2 * c - 4) ^ 2 := by rw [← hsq]; ring
      _ = 4 * (c - 2) * (8 * c + 2) := by field_simp [hc0.ne']; ring
  rw [hval]; nlinarith [show 0 < 6 * c * s by positivity]

/-- In the bistable regime `2 < c`, `rosenbrockCritPlus c` is a local maximum of
`rosenbrock1d c`. -/
theorem isLocalMax_rosenbrock1d_critPlus {c : ℝ} (hc : 2 < c) :
    IsLocalMax (rosenbrock1d c) (rosenbrockCritPlus c) :=
  isLocalMax_of_deriv_deriv_neg ((contDiff_rosenbrock1d c).differentiable (by decide))
    (differentiable_deriv_rosenbrock1d c) (continuous_deriv_deriv_rosenbrock1d c)
    ((deriv_rosenbrock1d_eq_zero_iff_of_gt_two hc).mpr (Or.inr (Or.inl rfl)))
    (deriv_deriv_rosenbrock1d_critPlus_neg hc)

/-- Positive curvature `0 < f''_c(θ_-)` at the secondary minimum `θ_-` in the bistable regime
`2 < c`. -/
theorem deriv_deriv_rosenbrock1d_critMinus_pos {c : ℝ} (hc : 2 < c) :
    0 < deriv (deriv (rosenbrock1d c)) (rosenbrockCritMinus c) := by
  have hc0 : 0 < c := by linarith
  set s := Real.sqrt (1 - 2 / c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (disc_bounds_of_gt_two hc).1
  have hsq : s ^ 2 = 1 - 2 / c := Real.sq_sqrt (disc_bounds_of_gt_two hc).1.le
  have hval : deriv (deriv (rosenbrock1d c)) (rosenbrockCritMinus c) =
      (2 * c - 4) + 6 * c * s := by
    rw [deriv_deriv_rosenbrock1d, rosenbrockCritMinus_def,
      show Real.sqrt (1 - 2 / c) = s from rfl]
    calc 2 + 12 * c * ((-1 - s) / 2) ^ 2 - 4 * c
      _ = 2 + 3 * c * (1 + 2 * s + (1 - 2 / c)) - 4 * c := by rw [← hsq]; ring
      _ = (2 * c - 4) + 6 * c * s := by field_simp [hc0.ne']; ring
  rw [hval]; nlinarith [mul_pos hc0 hs_pos]

/-- In the bistable regime `2 < c`, `rosenbrockCritMinus c` is a local minimum of
`rosenbrock1d c`. -/
theorem isLocalMin_rosenbrock1d_critMinus {c : ℝ} (hc : 2 < c) :
    IsLocalMin (rosenbrock1d c) (rosenbrockCritMinus c) :=
  isLocalMin_of_deriv_deriv_pos ((contDiff_rosenbrock1d c).differentiable (by decide))
    (differentiable_deriv_rosenbrock1d c) (continuous_deriv_deriv_rosenbrock1d c)
    ((deriv_rosenbrock1d_eq_zero_iff_of_gt_two hc).mpr (Or.inr (Or.inr rfl)))
    (deriv_deriv_rosenbrock1d_critMinus_pos hc)

/-- Strict positivity `0 < rosenbrock1d c (rosenbrockCritMinus c)` for `2 < c`, confirming that
the secondary local minimum is strictly above the global minimum `0` at `θ = 1`. -/
theorem rosenbrock1d_critMinus_pos {c : ℝ} (hc : 2 < c) :
    0 < rosenbrock1d c (rosenbrockCritMinus c) :=
  lt_of_le_of_ne (rosenbrock1d_nonneg (by linarith) _) fun h ↦ by
    linarith [(rosenbrock1d_eq_zero_iff (by linarith : 0 ≤ c)).mp h.symm,
      rosenbrockCritMinus_neg hc]

/-- Exact second-order Lagrange Taylor identity for `rosenbrock1d c` between any `θ₁, θ₂ : ℝ`. -/
theorem exists_rosenbrock1d_sub_eq_half_second_deriv (c θ₁ θ₂ : ℝ) :
    ∃ ξ ∈ uIcc θ₁ θ₂,
      rosenbrock1d c θ₁ - rosenbrock1d c θ₂ - deriv (rosenbrock1d c) θ₂ * (θ₁ - θ₂) =
        (1 / 2) * deriv (deriv (rosenbrock1d c)) ξ * (θ₁ - θ₂) ^ 2 := by
  set f := rosenbrock1d c
  have hf : ∀ x, HasDerivAt f (deriv f x) x :=
    fun x ↦ ((contDiff_rosenbrock1d c).differentiable (by decide) x).hasDerivAt
  have hdf : Differentiable ℝ (deriv f) := differentiable_deriv_rosenbrock1d c
  let R : ℝ → ℝ := fun x ↦ f x - f θ₂ - deriv f θ₂ * (x - θ₂)
  let Q : ℝ → ℝ := fun x ↦ (x - θ₂) ^ 2
  have hdR : ∀ x, HasDerivAt R (deriv f x - deriv f θ₂) x := fun x ↦
    (((hf x).sub_const (f θ₂)).sub
      (((hasDerivAt_id' x).sub_const θ₂).const_mul (deriv f θ₂))).congr_deriv (by ring)
  have hdQ : ∀ x, HasDerivAt Q (2 * (x - θ₂)) x := fun x ↦
    (((hasDerivAt_id' x).sub_const θ₂).pow 2).congr_deriv (by ring)
  rcases lt_trichotomy θ₂ θ₁ with hlt | rfl | hgt
  · obtain ⟨η, hη, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope R _ hlt
      (fun x _ ↦ (hdR x).continuousAt.continuousWithinAt) (fun x _ ↦ hdR x) Q _
      (fun x _ ↦ (hdQ x).continuousAt.continuousWithinAt) (fun x _ ↦ hdQ x)
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv f) hη.1
      hdf.continuous.continuousOn hdf.differentiableOn
    refine ⟨ξ, uIcc_of_ge hlt.le ▸ ⟨hξ.1.le, (hξ.2.trans hη.2).le⟩, ?_⟩
    have hη_ne : η - θ₂ ≠ 0 := sub_ne_zero.mpr hη.1.ne'
    rw [eq_div_iff hη_ne] at hslope
    dsimp only [R, Q] at hratio; simp only [sub_self, mul_zero, zero_pow two_ne_zero] at hratio
    have hkey : 2 * (η - θ₂) * (f θ₁ - f θ₂ - deriv f θ₂ * (θ₁ - θ₂) -
        (1 / 2) * deriv (deriv f) ξ * (θ₁ - θ₂) ^ 2) = 0 := by
      linear_combination -hratio - (θ₁ - θ₂) ^ 2 * hslope
    exact sub_eq_zero.mp ((mul_eq_zero.mp hkey).resolve_left (mul_ne_zero two_ne_zero hη_ne))
  · exact ⟨θ₂, left_mem_uIcc, by ring⟩
  · obtain ⟨η, hη, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope R _ hgt
      (fun x _ ↦ (hdR x).continuousAt.continuousWithinAt) (fun x _ ↦ hdR x) Q _
      (fun x _ ↦ (hdQ x).continuousAt.continuousWithinAt) (fun x _ ↦ hdQ x)
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv f) hη.2
      hdf.continuous.continuousOn hdf.differentiableOn
    refine ⟨ξ, uIcc_of_le hgt.le ▸ ⟨(hη.1.trans hξ.1).le, hξ.2.le⟩, ?_⟩
    rw [eq_div_iff (sub_ne_zero.mpr hη.2.ne')] at hslope
    dsimp only [R, Q] at hratio; simp only [sub_self, mul_zero, zero_pow two_ne_zero] at hratio
    have hkey : 2 * (η - θ₂) * (f θ₁ - f θ₂ - deriv f θ₂ * (θ₁ - θ₂) -
        (1 / 2) * deriv (deriv f) ξ * (θ₁ - θ₂) ^ 2) = 0 := by
      linear_combination hratio + (θ₁ - θ₂) ^ 2 * hslope
    exact sub_eq_zero.mp ((mul_eq_zero.mp hkey).resolve_left
      (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hη.2.ne)))

/-- Quadratic objective-vs-state discrepancy bound near any critical point `θStar` of
`rosenbrock1d c`. -/
theorem abs_rosenbrock1d_sub_le_half_second_deriv_sq {c θStar R M : ℝ}
    (hcrit : deriv (rosenbrock1d c) θStar = 0)
    (hM : ∀ ξ ∈ Metric.closedBall θStar R, |deriv (deriv (rosenbrock1d c)) ξ| ≤ M)
    {θ : ℝ} (hθ : θ ∈ Metric.closedBall θStar R) :
    |rosenbrock1d c θ - rosenbrock1d c θStar| ≤ (M / 2) * (θ - θStar) ^ 2 := by
  obtain ⟨ξ, hξ, hlag⟩ := exists_rosenbrock1d_sub_eq_half_second_deriv c θ θStar
  rw [hcrit, zero_mul, sub_zero] at hlag
  have hξ_ball : ξ ∈ Metric.closedBall θStar R := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hθ ⊢
    rcases mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hlag, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow, sq_abs]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM ξ hξ_ball) (by positivity))
    (sq_nonneg _)).trans_eq (by ring)

/-! ### 2. Convex Baseline (`c = 0`), Fast-Mode Euler Factor, and Running Envelope -/

/-- At `c = 0`, `rosenbrock1d 0 θ` reduces to the convex quadratic `(1 - θ) ^ 2`. -/
@[simp, grind =]
theorem rosenbrock1d_zero (θ : ℝ) : rosenbrock1d 0 θ = (1 - θ) ^ 2 := by simp [rosenbrock1d]

/-- Strong convexity with parameter `2` of `rosenbrock1d 0` on any convex subset `s ⊆ ℝ`. -/
theorem strongConvexOn_rosenbrock1d_zero (s : Set ℝ) (hs : Convex ℝ s) :
    StrongConvexOn s 2 (rosenbrock1d 0) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨hs, fun _ _ _ _ _ _ _ _ hab ↦ le_of_eq ?_⟩
  simp only [rosenbrock1d_zero, Real.norm_eq_abs, sq_abs, smul_eq_mul]; linear_combination -hab

/-- Explicit Euler amplification factor `1 - 2 * h / α` for the fast velocity relaxation mode
`u' = -(2 / α) u` under integration step `h` and learning-rate scale `α`. -/
def fastModeEulerFactor (α h : ℝ) : ℝ := 1 - 2 * h / α

/-- Unfolding equation for `fastModeEulerFactor`. -/
theorem fastModeEulerFactor_def (α h : ℝ) : fastModeEulerFactor α h = 1 - 2 * h / α := rfl

/-- Unrefined step `h = α` (`α ≠ 0`) gives amplification factor `-1` at the stability boundary. -/
theorem fastModeEulerFactor_self {α : ℝ} (hα : α ≠ 0) : fastModeEulerFactor α α = -1 := by
  rw [fastModeEulerFactor_def]; field_simp [hα]; ring

/-- Five-fold step refinement `h = α / 5` (`α ≠ 0`) yields contractive factor `3 / 5`. -/
theorem fastModeEulerFactor_div_five {α : ℝ} (hα : α ≠ 0) :
    fastModeEulerFactor α (α / 5) = 3 / 5 := by
  rw [fastModeEulerFactor_def]; field_simp [hα]; ring

/-- Strict contractivity `|fastModeEulerFactor α h| < 1` for `0 < α` holds iff `0 < h < α`. -/
theorem abs_fastModeEulerFactor_lt_one_iff {α h : ℝ} (hα : 0 < α) :
    |fastModeEulerFactor α h| < 1 ↔ 0 < h ∧ h < α := by
  rw [fastModeEulerFactor_def, abs_lt]
  refine ⟨fun ⟨hl, hu⟩ ↦ ⟨?_, ?_⟩, fun ⟨hh0, hhα⟩ ↦ ⟨?_, ?_⟩⟩
  · linarith [(div_pos_iff_of_pos_right hα).mp (by linarith : 0 < 2 * h / α)]
  · linarith [(div_lt_iff₀ hα).mp (by linarith : 2 * h / α < 2)]
  · linarith [(div_lt_iff₀ hα).mpr (by linarith : 2 * h < 2 * α)]
  · linarith [div_pos (by linarith : 0 < 2 * h) hα]

/-- Backward running upper envelope `env_w(Φ)(t) = sup_{s ∈ [t - w, t]} Φ(s)` over a physical
time window of width `w`. -/
def runningEnvelope (w : ℝ) (Φ : ℝ → ℝ) (t : ℝ) : ℝ := sSup (Φ '' Icc (t - w) t)

/-- Unfolding equation for `runningEnvelope`. -/
theorem runningEnvelope_def (w : ℝ) (Φ : ℝ → ℝ) (t : ℝ) :
    runningEnvelope w Φ t = sSup (Φ '' Icc (t - w) t) := rfl

/-- Pointwise domination `Φ s ≤ runningEnvelope w Φ t` for `s ∈ [t - w, t]` when `Φ` is
continuous on `[t - w, t]`. -/
theorem le_runningEnvelope {w t s : ℝ} {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Icc (t - w) t)) (hs : s ∈ Icc (t - w) t) :
    Φ s ≤ runningEnvelope w Φ t :=
  le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨s, hs, rfl⟩

/-- Attainment of `runningEnvelope w Φ t` on `[t - w, t]` when `0 ≤ w` and `Φ` is continuous. -/
theorem exists_mem_Icc_eq_runningEnvelope {w t : ℝ} {Φ : ℝ → ℝ} (hw : 0 ≤ w)
    (hcont : ContinuousOn Φ (Icc (t - w) t)) :
    ∃ s ∈ Icc (t - w) t, Φ s = runningEnvelope w Φ t :=
  (isCompact_Icc.image_of_continuousOn hcont).sSup_mem ((nonempty_Icc.mpr (by linarith)).image Φ)

/-- Exponential-plus-offset upper bound propagated from `Φ` to its backward running envelope of
width `w ≥ 0`, inflating the exponential prefactor by `exp(rate * w)`. -/
theorem runningEnvelope_le_exp_offset {w A₀ rate δ B t : ℝ} {Φ : ℝ → ℝ}
    (hw : 0 ≤ w) (hA₀ : 0 ≤ A₀) (hrate : 0 ≤ rate) (hcont : ContinuousOn Φ (Icc (t - w) t))
    (hbound : ∀ s ∈ Icc (t - w) t, Φ s ≤ A₀ * Real.exp (-rate * (s - δ)) + B) :
    runningEnvelope w Φ t ≤ (A₀ * Real.exp (rate * w)) * Real.exp (-rate * (t - δ)) + B := by
  obtain ⟨s, hs, hseq⟩ := exists_mem_Icc_eq_runningEnvelope hw hcont
  rw [← hseq]; refine (hbound s hs).trans ?_
  have hexp : Real.exp (-rate * (s - δ)) ≤ Real.exp (rate * w) * Real.exp (-rate * (t - δ)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hs.1])
  linarith [mul_le_mul_of_nonneg_left hexp hA₀]

/-! ### 3. Multi-Dimensional (`d = 2`) Picard Fixed-Point IDE Witness -/

/-- Canonical two-dimensional quadratic witness objective `f(θ) = (1 / 2) * ‖θ‖ ^ 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
def witnessLoss (θ : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2) * ‖θ‖ ^ 2

/-- Unfolding equation for `witnessLoss`. -/
theorem witnessLoss_def (θ : EuclideanSpace ℝ (Fin 2)) : witnessLoss θ = (1 / 2) * ‖θ‖ ^ 2 := rfl

/-- Non-degenerate two-dimensional initial parameter `θ₀ = (1, -1)` in
`EuclideanSpace ℝ (Fin 2)`. -/
def witnessInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]

/-- Unfolding equation for `witnessInit`. -/
theorem witnessInit_def : witnessInit = WithLp.toLp 2 ![1, -1] := rfl

private lemma norm_witnessInit_sq : ‖witnessInit‖ ^ 2 = 2 := by
  rw [witnessInit_def, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num

/-- Euclidean norm `‖witnessInit‖ = √2`. -/
theorem norm_witnessInit : ‖witnessInit‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_witnessInit_sq]

/-- Non-degeneracy `witnessInit ≠ 0`. -/
theorem witnessInit_ne_zero : witnessInit ≠ 0 := by
  intro h; have hsq := norm_witnessInit_sq; simp [h] at hsq

/-- Initial objective value `witnessLoss witnessInit = 1`. -/
@[simp, grind =]
theorem witnessLoss_witnessInit : witnessLoss witnessInit = 1 := by
  rw [witnessLoss_def, norm_witnessInit_sq]; norm_num

/-- Smoothness (`C^∞`) of `witnessLoss`. -/
theorem contDiff_witnessLoss : ContDiff ℝ ∞ witnessLoss := by
  rw [funext witnessLoss_def]; exact contDiff_const.mul (contDiff_norm_sq ℝ)

/-- Identity gradient `∇ witnessLoss θ = θ` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem gradient_witnessLoss (θ : EuclideanSpace ℝ (Fin 2)) : gradient witnessLoss θ = θ :=
  HasGradientAt.gradient (by
    rw [hasGradientAt_iff_hasFDerivAt, funext witnessLoss_def]
    exact ((hasStrictFDerivAt_norm_sq θ).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext v; simp))

/-- Non-vanishing initial gradient `gradient witnessLoss witnessInit ≠ 0`. -/
theorem gradient_witnessLoss_witnessInit_ne_zero : gradient witnessLoss witnessInit ≠ 0 := by
  simpa using witnessInit_ne_zero

/-- Initial sublevel set of `witnessLoss` at `witnessInit` is the closed ball of radius `√2`. -/
theorem sublevelSet_witnessLoss_eq_closedBall :
    sublevelSet witnessLoss witnessInit = Metric.closedBall 0 (Real.sqrt 2) := by
  ext θ
  rw [mem_sublevelSet_iff, witnessLoss_witnessInit, witnessLoss_def, Metric.mem_closedBall,
    dist_zero_right]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Real.sqrt_sq (norm_nonneg θ)] using Real.sqrt_le_sqrt (by linarith : ‖θ‖ ^ 2 ≤ 2)
  · have h2 := pow_le_pow_left₀ (norm_nonneg θ) h 2
    rw [Real.sq_sqrt zero_le_two] at h2; linarith

/-- Compactness of `sublevelSet witnessLoss witnessInit`. -/
theorem isCompact_sublevelSet_witnessLoss : IsCompact (sublevelSet witnessLoss witnessInit) :=
  sublevelSet_witnessLoss_eq_closedBall ▸ isCompact_closedBall 0 (Real.sqrt 2)

/-- Convexity of `sublevelSet witnessLoss witnessInit`. -/
theorem convex_sublevelSet_witnessLoss : Convex ℝ (sublevelSet witnessLoss witnessInit) :=
  sublevelSet_witnessLoss_eq_closedBall ▸ convex_closedBall 0 (Real.sqrt 2)

/-- Strong convexity with parameter `1` of `witnessLoss` on its initial sublevel set. -/
theorem strongConvexOn_witnessLoss :
    StrongConvexOn (sublevelSet witnessLoss witnessInit) 1 witnessLoss :=
  strongConvexOn_iff_convex.mpr ⟨convex_sublevelSet_witnessLoss,
    fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq (by simp [witnessLoss_def])⟩

/-- Minimum objective value `sInf (witnessLoss '' sublevelSet witnessLoss witnessInit) = 0`. -/
theorem sInf_witnessLoss_sublevelSet :
    sInf (witnessLoss '' sublevelSet witnessLoss witnessInit) = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ sublevelSet witnessLoss witnessInit := by
    simp [witnessLoss_def]
  refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨0, h0, by simp [witnessLoss_def]⟩)
    (le_csInf ⟨0, 0, h0, by simp [witnessLoss_def]⟩ ?_) <;>
    (rintro _ ⟨θ, -, rfl⟩; rw [witnessLoss_def]; positivity)

private lemma witnessBall_bounds {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x - witnessInit‖ ≤ 1 / 4) (hy : ‖y - witnessInit‖ ≤ 1 / 4) :
    (3 / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ 2) ∧ 1 ≤ ⟪x, y⟫ := by
  have hw_sq : ‖witnessInit‖ ^ 2 = 2 := norm_witnessInit_sq
  have hw_lo : 5 / 4 < ‖witnessInit‖ := by nlinarith [norm_nonneg witnessInit]
  have hw_hi : ‖witnessInit‖ < 3 / 2 := by nlinarith [norm_nonneg witnessInit]
  have htr := norm_sub_norm_le witnessInit x; rw [norm_sub_rev] at htr
  refine ⟨⟨by linarith, by linarith [norm_le_norm_add_norm_sub' x witnessInit]⟩, ?_⟩
  set d₁ := x - witnessInit; set d₂ := y - witnessInit
  have hexp : ⟪x, y⟫ = 2 + ⟪witnessInit, d₂⟫ + ⟪d₁, witnessInit⟫ + ⟪d₁, d₂⟫ := by
    rw [show x = witnessInit + d₁ by simp [d₁], show y = witnessInit + d₂ by simp [d₂],
      inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, hw_sq]; ring
  have hi1 : |⟪witnessInit, d₂⟫| ≤ 3 / 8 :=
    (abs_real_inner_le_norm witnessInit d₂).trans (by nlinarith [norm_nonneg d₂])
  have hi2 : |⟪d₁, witnessInit⟫| ≤ 3 / 8 :=
    (abs_real_inner_le_norm d₁ witnessInit).trans (by nlinarith [norm_nonneg d₁])
  have hi3 : |⟪d₁, d₂⟫| ≤ 1 / 16 :=
    (abs_real_inner_le_norm d₁ d₂).trans (by nlinarith [norm_nonneg d₁, norm_nonneg d₂])
  linarith [neg_abs_le ⟪witnessInit, d₂⟫, neg_abs_le ⟪d₁, witnessInit⟫, neg_abs_le ⟪d₁, d₂⟫]

private lemma le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have hd : ∀ u, HasDerivAt (fun t ↦ Real.sinh t - t) (Real.cosh u - 1) u :=
      fun u ↦ (Real.hasDerivAt_sinh u).fun_sub (hasDerivAt_id' u)
    obtain ⟨ξ, -, hslope⟩ := exists_deriv_eq_slope (fun t ↦ Real.sinh t - t) hpos
      (Differentiable.continuous fun u ↦ (hd u).differentiableAt).continuousOn
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
    rw [(hd ξ).deriv, Real.sinh_zero, sub_zero, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hslope
    have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hcosh : 1 ≤ Real.cosh ξ := by
      rw [Real.cosh_eq]; nlinarith [sq_nonneg (Real.exp ξ - 1), Real.exp_pos (-ξ)]
    nlinarith

private lemma adamKernel_ge_crit_of_half_le {α β s : ℝ} (hα : 0 < α) (hβ : 1 / 2 ≤ β)
    (hs : 0 ≤ s) : (2 * s / α) * Real.exp (-s / α) ≤ adamKernel α β s := by
  rcases eq_or_lt_of_le hβ with rfl | hgt
  · rw [adamKernel_one_half]
  · have hκ : 0 < overdampedKappa β := Real.sqrt_pos.mpr (by linarith)
    rw [adamKernel_of_gt_half hgt, show (2 * s / α) * Real.exp (-s / α) =
      (2 / overdampedKappa β) * Real.exp (-s / α) * (overdampedKappa β * s / α) by
      field_simp [hκ.ne', hα.ne']]
    exact mul_le_mul_of_nonneg_left (le_sinh_of_nonneg (div_nonneg (mul_nonneg hκ.le hs) hα.le))
      (mul_nonneg (div_pos zero_lt_two hκ).le (Real.exp_nonneg _))

private lemma secondOrderKernel_integral_bounds {α β w : ℝ} (hα : 0 < α) (hβ₀ : 1 / 2 ≤ β)
    (hβ₁ : β < 1) (hw : α / 2 ≤ w) :
    ((1 - β) / 8) * Real.exp (-1 / 2) ≤ ∫ τ in (0 : ℝ)..w, secondOrderKernel α β τ ∧
      ∫ τ in (0 : ℝ)..w, secondOrderKernel α β τ ≤ 1 + 48 / (1 - β) ^ 2 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hcont : Continuous (secondOrderKernel α β) := by
    rw [funext (secondOrderKernel_def α β)]
    exact continuous_const.mul (contDiff_adamKernel α β).continuous
  have hnn : ∀ τ, 0 ≤ τ → 0 ≤ secondOrderKernel α β τ := fun τ hτ ↦
    mul_nonneg (momentRate_pos hα hβ₁).le (adamKernel_nonneg_of_half_le hα hβ₀ hτ)
  refine ⟨?_, ?_⟩
  · have hsp1 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (α / 4))
      (hcont.intervalIntegrable (μ := volume) (α / 4) (α / 2))).symm
    have hsp2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (α / 2))
      (hcont.intervalIntegrable (μ := volume) (α / 2) w)).symm
    have hi1 := intervalIntegral.integral_nonneg (μ := volume) (by linarith : (0 : ℝ) ≤ α / 4)
      fun τ hτ ↦ hnn τ hτ.1
    have hi3 := intervalIntegral.integral_nonneg (μ := volume) hw
      fun τ hτ ↦ hnn τ (by linarith [hτ.1])
    set c := momentRate α β * ((1 / 2) * Real.exp (-1 / 2))
    have hi2 : (α / 2 - α / 4) * c ≤ ∫ τ in (α / 4)..(α / 2), secondOrderKernel α β τ := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const c]
      refine intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable (μ := volume) _ _)
        (hcont.intervalIntegrable (μ := volume) _ _) fun τ hτ ↦ ?_
      rw [secondOrderKernel_def]
      refine mul_le_mul_of_nonneg_left ((?_ : (1 / 2) * Real.exp (-1 / 2) ≤ _).trans
        (adamKernel_ge_crit_of_half_le hα hβ₀ (by linarith [hτ.1]))) (momentRate_pos hα hβ₁).le
      exact mul_le_mul ((le_div_iff₀ hα).mpr (by linarith [hτ.1]))
        (Real.exp_le_exp.mpr (by rw [div_le_div_iff₀ two_pos hα]; linarith [hτ.2]))
        (Real.exp_nonneg _) (div_nonneg (by linarith [hτ.1]) hα.le)
    have hval : (α / 2 - α / 4) * c = ((1 - β) / 8) * Real.exp (-1 / 2) := by
      simp only [c, momentRate_def]; field_simp [hα.ne']; ring
    linarith
  · have htail := abs_integral_secondOrderKernel_sub_one_le hα (by linarith) hβ₁ (half_pos hα) hw
    have hsimp : (12 / (α / 2) ^ 2) * (α / (1 - β)) ^ 2 = 48 / (1 - β) ^ 2 := by
      field_simp [hα.ne', h1β.ne']; ring
    linarith [(abs_le.mp htail).2]

private lemma eta_eps_props {cfg : AdamParams} (hα : 0 < cfg.lr) (hβ₁₀ : 1 / 2 ≤ cfg.beta1)
    (hβ₁₁ : cfg.beta1 < 1) (hβ₂₀ : 1 / 2 ≤ cfg.beta2) (hβ₂₁ : cfg.beta2 < 1) (hε : 0 < cfg.eps) :
    ContDiffOn ℝ ∞ (adamEta cfg) (Ioi 0) ∧ ContDiffOn ℝ ∞ (adamEps cfg) (Ioi 0) ∧
      ∀ w, cfg.lr / 2 ≤ w →
        0 < adamEta cfg w ∧ adamEta cfg w ≤ (1 - cfg.beta1 ^ (1 / 2 : ℝ))⁻¹ ∧
          0 < adamEps cfg w := by
  have hb1 : 0 < cfg.beta1 := by linarith
  have hb2 : 0 < cfg.beta2 := by linarith
  have hp1 : ∀ w ∈ Ioi (0 : ℝ), cfg.beta1 ^ (w / cfg.lr) < 1 :=
    fun w hw ↦ Real.rpow_lt_one hb1.le hβ₁₁ (div_pos hw hα)
  have hp2 : ∀ w ∈ Ioi (0 : ℝ), cfg.beta2 ^ (w / cfg.lr) < 1 :=
    fun w hw ↦ Real.rpow_lt_one hb2.le hβ₂₁ (div_pos hw hα)
  have hcd1 : ContDiff ℝ ∞ (fun w : ℝ ↦ 1 - cfg.beta1 ^ (w / cfg.lr)) := by
    rw [show (fun w : ℝ ↦ 1 - cfg.beta1 ^ (w / cfg.lr)) =
      fun w ↦ 1 - Real.exp (Real.log cfg.beta1 * (w / cfg.lr)) from
        funext fun _ ↦ by rw [Real.rpow_def_of_pos hb1]]; fun_prop
  have hcd2 : ContDiff ℝ ∞ (fun w : ℝ ↦ 1 - cfg.beta2 ^ (w / cfg.lr)) := by
    rw [show (fun w : ℝ ↦ 1 - cfg.beta2 ^ (w / cfg.lr)) =
      fun w ↦ 1 - Real.exp (Real.log cfg.beta2 * (w / cfg.lr)) from
        funext fun _ ↦ by rw [Real.rpow_def_of_pos hb2]]; fun_prop
  have hsqrt2 : ContDiffOn ℝ ∞ (fun w ↦ Real.sqrt (1 - cfg.beta2 ^ (w / cfg.lr))) (Ioi 0) :=
    hcd2.contDiffOn.sqrt fun w hw ↦ (sub_pos.mpr (hp2 w hw)).ne'
  refine ⟨?_, ?_, fun w hw ↦ ?_⟩
  · rw [funext (adamEta_def cfg)]
    exact hsqrt2.div hcd1.contDiffOn fun w hw ↦ (sub_pos.mpr (hp1 w hw)).ne'
  · rw [funext (adamEps_def cfg)]; exact contDiffOn_const.mul hsqrt2
  · have hw0 : 0 < w := lt_of_lt_of_le (half_pos hα) hw
    have hr1 : cfg.beta1 ^ (w / cfg.lr) ≤ cfg.beta1 ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hb1 hβ₁₁.le ((le_div_iff₀ hα).mpr (by linarith))
    have hr1_half : cfg.beta1 ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one hb1.le hβ₁₁ (by norm_num)
    have hnum_pos : 0 < Real.sqrt (1 - cfg.beta2 ^ (w / cfg.lr)) :=
      Real.sqrt_pos.mpr (sub_pos.mpr (hp2 w hw0))
    have hnum_le : Real.sqrt (1 - cfg.beta2 ^ (w / cfg.lr)) ≤ 1 :=
      (Real.sqrt_le_sqrt (by linarith [Real.rpow_nonneg hb2.le (w / cfg.lr)])).trans_eq
        Real.sqrt_one
    rw [adamEta_def, adamEps_def]
    exact ⟨div_pos hnum_pos (sub_pos.mpr (hp1 w hw0)),
      (div_le_div_of_nonneg_right hnum_le (by linarith)).trans
        ((div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)).trans_eq
          (one_div _)),
      mul_pos hε hnum_pos⟩

private lemma ratio_lip_away_from_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v₀ v₁ v₂ e : ℝ} (hv₀ : 0 < v₀) (hv₁ : v₀ ≤ v₁) (hv₂ : v₀ ≤ v₂) (he : 0 ≤ e)
    (m₁ m₂ : E) :
    ‖(Real.sqrt v₁ + e)⁻¹ • m₁‖ ≤ ‖m₁‖ / Real.sqrt v₀ ∧
      ‖(Real.sqrt v₁ + e)⁻¹ • m₁ - (Real.sqrt v₂ + e)⁻¹ • m₂‖ ≤
        ‖m₁ - m₂‖ / Real.sqrt v₀ + (‖m₂‖ / (2 * v₀ * Real.sqrt v₀)) * |v₁ - v₂| := by
  set s₀ := Real.sqrt v₀; have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr hv₀
  set d₁ := Real.sqrt v₁ + e; set d₂ := Real.sqrt v₂ + e
  have hs₁ : s₀ ≤ Real.sqrt v₁ := Real.sqrt_le_sqrt hv₁
  have hs₂ : s₀ ≤ Real.sqrt v₂ := Real.sqrt_le_sqrt hv₂
  have hd₁ : s₀ ≤ d₁ := by linarith
  have hd₂ : s₀ ≤ d₂ := by linarith
  have hd₁_pos : 0 < d₁ := hs₀.trans_le hd₁
  have hd₂_pos : 0 < d₂ := hs₀.trans_le hd₂
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd₁_pos, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hs₀ hd₁
  · have hsq_diff : (Real.sqrt v₂ - Real.sqrt v₁) * (Real.sqrt v₂ + Real.sqrt v₁) = v₂ - v₁ := by
      calc (Real.sqrt v₂ - Real.sqrt v₁) * (Real.sqrt v₂ + Real.sqrt v₁)
        _ = Real.sqrt v₂ ^ 2 - Real.sqrt v₁ ^ 2 := by ring
        _ = v₂ - v₁ := by rw [Real.sq_sqrt (hv₀.le.trans hv₂), Real.sq_sqrt (hv₀.le.trans hv₁)]
    have hsqrt_lip : |Real.sqrt v₂ - Real.sqrt v₁| ≤ |v₁ - v₂| / (2 * s₀) := by
      rw [le_div_iff₀ (by positivity), abs_sub_comm v₁ v₂, ← hsq_diff, abs_mul,
        abs_of_pos (a := Real.sqrt v₂ + Real.sqrt v₁) (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    rw [show d₁⁻¹ • m₁ - d₂⁻¹ • m₂ = d₁⁻¹ • (m₁ - m₂) + ((Real.sqrt v₂ - Real.sqrt v₁) /
        (d₁ * d₂)) • m₂ by
      rw [show (Real.sqrt v₂ - Real.sqrt v₁) / (d₁ * d₂) = d₁⁻¹ - d₂⁻¹ by
        rw [inv_sub_inv hd₁_pos.ne' hd₂_pos.ne']; congr 1; simp only [d₁, d₂]; ring,
        smul_sub, sub_smul]; abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd₁_pos, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hs₀ hd₁
    · have hprod : v₀ ≤ d₁ * d₂ :=
        (Real.mul_self_sqrt hv₀.le).symm.trans_le (mul_le_mul hd₁ hd₂ hs₀.le hd₁_pos.le)
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hd₁_pos hd₂_pos),
        div_mul_eq_mul_div]
      exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_lip (norm_nonneg _))
        (mul_pos hd₁_pos hd₂_pos).le).trans
        (div_le_div_of_nonneg_left (by positivity) hv₀ hprod)).trans_eq
        (by field_simp [hv₀.ne', hs₀.ne'])

private def picardVel (α : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (2 / α) • ∫ s in (0 : ℝ)..t, Real.exp (-2 * (t - s) / α) • Φ s

private lemma picardVel_props {α : ℝ} (hα : 0 < α) {Φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : Continuous Φ) :
    (∀ t, HasDerivAt (picardVel α Φ) ((2 / α) • (Φ t - picardVel α Φ t)) t) ∧
      ∀ {B t : ℝ}, 0 ≤ B → 0 ≤ t → (∀ s, ‖Φ s‖ ≤ B) → ‖picardVel α Φ t‖ ≤ B := by
  set g : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Real.exp (2 * s / α) • Φ s
  have hg_cont : Continuous g :=
    (by fun_prop : Continuous fun s ↦ Real.exp (2 * s / α)).smul hcont
  set I : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hdI : ∀ t, HasDerivAt I (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hfac : picardVel α Φ = fun t ↦ ((2 / α) * Real.exp (-2 * t / α)) • I t :=
    funext fun t ↦ by
      simp only [picardVel, I, g]
      rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [show -2 * (t - s) / α = -2 * t / α + 2 * s / α by ring, Real.exp_add,
        smul_smul, smul_smul, mul_assoc]
  refine ⟨fun t ↦ ?_, fun {B t} hB ht hb ↦ ?_⟩
  · have hexp : HasDerivAt (fun u ↦ (2 / α) * Real.exp (-2 * u / α))
        ((2 / α) * (Real.exp (-2 * t / α) * (-2 / α))) t :=
      ((((hasDerivAt_id' t).const_mul (-2)).div_const α).exp.const_mul (2 / α)).congr_deriv
        (by ring)
    rw [hfac]; refine (hexp.smul (hdI t)).congr_deriv ?_
    have hmul : Real.exp (-2 * t / α) * Real.exp (2 * t / α) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero; ring
    dsimp only [g]
    rw [smul_sub, smul_smul, smul_smul, mul_assoc (2 / α) (Real.exp (-2 * t / α)), hmul, mul_one,
      show (2 / α) * (Real.exp (-2 * t / α) * (-2 / α)) =
        -((2 / α) * ((2 / α) * Real.exp (-2 * t / α))) by ring, neg_smul]; abel
  · rw [picardVel, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_two hα)]
    have hint := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun s ↦ Real.exp (-2 * (t - s) / α) • Φ s)
      (g := fun s ↦ Real.exp (-2 * (t - s) / α) * B) ht (ae_of_all volume fun s _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hb s) (Real.exp_nonneg _))
      (((by fun_prop : Continuous fun s ↦ Real.exp (-2 * (t - s) / α)).mul
        continuous_const).intervalIntegrable 0 t)
    have hexact : ∫ s in (0 : ℝ)..t, Real.exp (-2 * (t - s) / α) =
        (α / 2) * (1 - Real.exp (-2 * t / α)) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt
          (fun u ↦ (α / 2) * Real.exp (-2 * (t - u) / α)) (Real.exp (-2 * (t - s) / α)) s :=
        fun s _ ↦ (((((hasDerivAt_const s t).fun_sub (hasDerivAt_id' s)).const_mul (-2)).div_const
          α).exp.const_mul (α / 2)).congr_deriv (by field_simp [hα.ne']; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s ↦ Real.exp (-2 * (t - s) / α)).intervalIntegrable 0 t)]
      simp; ring
    rw [intervalIntegral.integral_mul_const, hexact] at hint
    calc (2 / α) * ‖∫ s in (0 : ℝ)..t, Real.exp (-2 * (t - s) / α) • Φ s‖
      _ ≤ (2 / α) * ((α / 2) * (1 - Real.exp (-2 * t / α)) * B) :=
          mul_le_mul_of_nonneg_left hint (div_pos zero_lt_two hα).le
      _ = (1 - Real.exp (-2 * t / α)) * B := by field_simp [hα.ne']
      _ ≤ B := by nlinarith [Real.exp_pos (-2 * t / α)]

private def witnessClamp (H : ℝ) (hH : 0 ≤ H) (u : ℝ →ᵇ EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  u (projIcc 0 H hH s)

private def witnessForcing (cfg : AdamParams) (H : ℝ) (hH : 0 ≤ H)
    (u : ℝ →ᵇ EuclideanSpace ℝ (Fin 2)) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  -(adamEta cfg (max (s + cfg.lr) (cfg.lr / 2)) •
    adamNormalizedForce cfg witnessLoss (witnessClamp H hH u) (max (s + cfg.lr) (cfg.lr / 2)))

private lemma witnessClamp_mem_ball {H : ℝ} (hH : 0 ≤ H)
    {u : ℝ →ᵇ EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.closedBall (BoundedContinuousFunction.const ℝ witnessInit) (1 / 4))
    (s : ℝ) : ‖witnessClamp H hH u s - witnessInit‖ ≤ 1 / 4 := by
  have hd : dist u (BoundedContinuousFunction.const ℝ witnessInit) ≤ 1 / 4 :=
    Metric.mem_closedBall.mp hu
  have hpt := (BoundedContinuousFunction.dist_coe_le_dist (f := u)
    (g := BoundedContinuousFunction.const ℝ witnessInit) (projIcc 0 H hH s)).trans hd
  simpa only [witnessClamp, BoundedContinuousFunction.const_apply, dist_eq_norm] using hpt

private lemma witnessMoment_bounds {cfg : AdamParams} {H : ℝ} (hH : 0 ≤ H) (hα : 0 < cfg.lr)
    (hβ₁₀ : 1 / 2 ≤ cfg.beta1) (hβ₁₁ : cfg.beta1 < 1) (hβ₂₀ : 1 / 2 ≤ cfg.beta2)
    (hβ₂₁ : cfg.beta2 < 1) {u₁ u₂ : ℝ →ᵇ EuclideanSpace ℝ (Fin 2)}
    (hu₁ : u₁ ∈ Metric.closedBall (BoundedContinuousFunction.const ℝ witnessInit) (1 / 4))
    (hu₂ : u₂ ∈ Metric.closedBall (BoundedContinuousFunction.const ℝ witnessInit) (1 / 4))
    {w : ℝ} (hw : cfg.lr / 2 ≤ w) :
    (9 / 128) * (1 - cfg.beta2) * Real.exp (-1 / 2) ≤
        adamMoment2 cfg witnessLoss (witnessClamp H hH u₁) w ∧
      ‖adamMoment1 cfg witnessLoss (witnessClamp H hH u₁) w‖ ≤
        2 * (1 + 48 / (1 - cfg.beta1) ^ 2) ∧
      ‖adamMoment1 cfg witnessLoss (witnessClamp H hH u₁) w -
        adamMoment1 cfg witnessLoss (witnessClamp H hH u₂) w‖ ≤
        (1 + 48 / (1 - cfg.beta1) ^ 2) * dist u₁ u₂ ∧
      |adamMoment2 cfg witnessLoss (witnessClamp H hH u₁) w -
        adamMoment2 cfg witnessLoss (witnessClamp H hH u₂) w| ≤
        4 * (1 + 48 / (1 - cfg.beta2) ^ 2) * dist u₁ u₂ := by
  have hw0 : 0 ≤ w := (half_pos hα).le.trans hw
  obtain ⟨-, hI1_hi⟩ := secondOrderKernel_integral_bounds hα hβ₁₀ hβ₁₁ hw
  obtain ⟨hI2_lo, hI2_hi⟩ := secondOrderKernel_integral_bounds hα hβ₂₀ hβ₂₁ hw
  have hK1_c : Continuous (secondOrderKernel cfg.lr cfg.beta1) := by
    rw [funext (secondOrderKernel_def _ _)]
    exact continuous_const.mul (contDiff_adamKernel _ _).continuous
  have hK2_c : Continuous (secondOrderKernel cfg.lr cfg.beta2) := by
    rw [funext (secondOrderKernel_def _ _)]
    exact continuous_const.mul (contDiff_adamKernel _ _).continuous
  have hK1_nn : ∀ τ ∈ Icc 0 w, 0 ≤ secondOrderKernel cfg.lr cfg.beta1 τ := fun τ hτ ↦
    mul_nonneg (momentRate_pos hα hβ₁₁).le (adamKernel_nonneg_of_half_le hα hβ₁₀ hτ.1)
  have hK2_nn : ∀ τ ∈ Icc 0 w, 0 ≤ secondOrderKernel cfg.lr cfg.beta2 τ := fun τ hτ ↦
    mul_nonneg (momentRate_pos hα hβ₂₁).le (adamKernel_nonneg_of_half_le hα hβ₂₀ hτ.1)
  have hc1 : Continuous (witnessClamp H hH u₁) :=
    u₁.continuous.comp (continuous_subtype_val.comp continuous_projIcc)
  have hc2 : Continuous (witnessClamp H hH u₂) :=
    u₂.continuous.comp (continuous_subtype_val.comp continuous_projIcc)
  have hn1 : ∀ s, 3 / 4 ≤ ‖witnessClamp H hH u₁ s‖ ∧ ‖witnessClamp H hH u₁ s‖ ≤ 2 :=
    fun s ↦ (witnessBall_bounds (witnessClamp_mem_ball hH hu₁ s)
      (witnessClamp_mem_ball hH hu₁ s)).1
  have hn2 : ∀ s, 3 / 4 ≤ ‖witnessClamp H hH u₂ s‖ ∧ ‖witnessClamp H hH u₂ s‖ ≤ 2 :=
    fun s ↦ (witnessBall_bounds (witnessClamp_mem_ball hH hu₂ s)
      (witnessClamp_mem_ball hH hu₂ s)).1
  have hdp : ∀ s, ‖witnessClamp H hH u₁ s - witnessClamp H hH u₂ s‖ ≤ dist u₁ u₂ := fun s ↦ by
    rw [witnessClamp, witnessClamp, ← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [adamMoment2_eq_sub_conv]
    have hlo : (∫ τ in (0 : ℝ)..w, secondOrderKernel cfg.lr cfg.beta2 τ * (9 / 16 : ℝ)) ≤
        ∫ τ in (0 : ℝ)..w,
          secondOrderKernel cfg.lr cfg.beta2 τ *
            ‖gradient witnessLoss (witnessClamp H hH u₁ (w - τ))‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on hw0
        ((hK2_c.mul continuous_const).intervalIntegrable 0 w)
        (by simpa only [gradient_witnessLoss] using ((by fun_prop : Continuous fun τ ↦
          secondOrderKernel cfg.lr cfg.beta2 τ *
            ‖witnessClamp H hH u₁ (w - τ)‖ ^ 2).intervalIntegrable 0 w)) fun τ hτ ↦ ?_
      rw [gradient_witnessLoss]
      exact mul_le_mul_of_nonneg_left (by nlinarith [(hn1 (w - τ)).1]) (hK2_nn τ hτ)
    rw [intervalIntegral.integral_mul_const] at hlo
    nlinarith [Real.exp_pos (-1 / 2)]
  · rw [adamMoment1_eq_sub_conv]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (f := fun τ ↦ secondOrderKernel cfg.lr cfg.beta1 τ •
        gradient witnessLoss (witnessClamp H hH u₁ (w - τ)))
      (g := fun τ ↦ secondOrderKernel cfg.lr cfg.beta1 τ * 2) hw0
      (ae_of_all volume fun τ hτ ↦ ?_)
      ((hK1_c.mul continuous_const).intervalIntegrable 0 w)).trans ?_
    · rw [gradient_witnessLoss, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hK1_nn τ ⟨hτ.1.le, hτ.2⟩)]
      exact mul_le_mul_of_nonneg_left (hn1 (w - τ)).2 (hK1_nn τ ⟨hτ.1.le, hτ.2⟩)
    · rw [intervalIntegral.integral_mul_const]; nlinarith
  · rw [adamMoment1_eq_sub_conv, adamMoment1_eq_sub_conv]; simp only [gradient_witnessLoss]
    have hi1 : Continuous (fun τ ↦ secondOrderKernel cfg.lr cfg.beta1 τ •
        witnessClamp H hH u₁ (w - τ)) := hK1_c.smul (hc1.comp (continuous_const.sub continuous_id'))
    have hi2 : Continuous (fun τ ↦ secondOrderKernel cfg.lr cfg.beta1 τ •
        witnessClamp H hH u₂ (w - τ)) := hK1_c.smul (hc2.comp (continuous_const.sub continuous_id'))
    rw [← intervalIntegral.integral_sub (hi1.intervalIntegrable 0 w) (hi2.intervalIntegrable 0 w)]
    simp only [← smul_sub]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (f := fun τ ↦ secondOrderKernel cfg.lr cfg.beta1 τ •
        (witnessClamp H hH u₁ (w - τ) - witnessClamp H hH u₂ (w - τ)))
      (g := fun τ ↦ secondOrderKernel cfg.lr cfg.beta1 τ * dist u₁ u₂) hw0
      (ae_of_all volume fun τ hτ ↦ ?_)
      ((hK1_c.mul continuous_const).intervalIntegrable 0 w)).trans ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hK1_nn τ ⟨hτ.1.le, hτ.2⟩)]
      exact mul_le_mul_of_nonneg_left (hdp (w - τ)) (hK1_nn τ ⟨hτ.1.le, hτ.2⟩)
    · rw [intervalIntegral.integral_mul_const]; nlinarith [dist_nonneg (x := u₁) (y := u₂)]
  · rw [adamMoment2_eq_sub_conv, adamMoment2_eq_sub_conv]; simp only [gradient_witnessLoss]
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun τ ↦
        secondOrderKernel cfg.lr cfg.beta2 τ * ‖witnessClamp H hH u₁ (w - τ)‖ ^ 2)
        |>.intervalIntegrable 0 w)
      ((by fun_prop : Continuous fun τ ↦
        secondOrderKernel cfg.lr cfg.beta2 τ * ‖witnessClamp H hH u₂ (w - τ)‖ ^ 2)
        |>.intervalIntegrable 0 w)]
    simp only [← mul_sub, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (f := fun τ ↦ secondOrderKernel cfg.lr cfg.beta2 τ *
        (‖witnessClamp H hH u₁ (w - τ)‖ ^ 2 - ‖witnessClamp H hH u₂ (w - τ)‖ ^ 2))
      (g := fun τ ↦ secondOrderKernel cfg.lr cfg.beta2 τ * (4 * dist u₁ u₂)) hw0
      (ae_of_all volume fun τ hτ ↦ ?_)
      ((hK2_c.mul continuous_const).intervalIntegrable 0 w)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK2_nn τ ⟨hτ.1.le, hτ.2⟩)]
      refine mul_le_mul_of_nonneg_left ?_ (hK2_nn τ ⟨hτ.1.le, hτ.2⟩)
      have hfac : ‖witnessClamp H hH u₁ (w - τ)‖ ^ 2 - ‖witnessClamp H hH u₂ (w - τ)‖ ^ 2 =
          (‖witnessClamp H hH u₁ (w - τ)‖ - ‖witnessClamp H hH u₂ (w - τ)‖) *
            (‖witnessClamp H hH u₁ (w - τ)‖ + ‖witnessClamp H hH u₂ (w - τ)‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity :
        0 ≤ ‖witnessClamp H hH u₁ (w - τ)‖ + ‖witnessClamp H hH u₂ (w - τ)‖)]
      have hd_n := (abs_norm_sub_norm_le _ _).trans (hdp (w - τ))
      have hs_n : ‖witnessClamp H hH u₁ (w - τ)‖ + ‖witnessClamp H hH u₂ (w - τ)‖ ≤ 4 := by
        linarith [(hn1 (w - τ)).2, (hn2 (w - τ)).2]
      exact (mul_le_mul hd_n hs_n (by positivity) dist_nonneg).trans_eq (by ring)
    · rw [intervalIntegral.integral_mul_const]; nlinarith [dist_nonneg (x := u₁) (y := u₂)]

private lemma witnessForcing_props {cfg : AdamParams} {H : ℝ} (hH : 0 ≤ H) (hα : 0 < cfg.lr)
    (hβ₁₀ : 1 / 2 ≤ cfg.beta1) (hβ₁₁ : cfg.beta1 < 1) (hβ₂₀ : 1 / 2 ≤ cfg.beta2)
    (hβ₂₁ : cfg.beta2 < 1) (hε : 0 < cfg.eps) :
    let v₀ := (9 / 128) * (1 - cfg.beta2) * Real.exp (-1 / 2)
    let s₀ := Real.sqrt v₀
    let K₁ := 1 + 48 / (1 - cfg.beta1) ^ 2
    let K₂ := 1 + 48 / (1 - cfg.beta2) ^ 2
    let ηMax := (1 - cfg.beta1 ^ (1 / 2 : ℝ))⁻¹
    let B := Metric.closedBall (BoundedContinuousFunction.const ℝ witnessInit) (1 / 4)
    (∀ u, Continuous (witnessForcing cfg H hH u)) ∧
      (∀ u ∈ B, ∀ s, ‖witnessForcing cfg H hH u s‖ ≤ ηMax * (2 * K₁ / s₀)) ∧
      (∀ u₁ ∈ B, ∀ u₂ ∈ B, ∀ s, ‖witnessForcing cfg H hH u₁ s - witnessForcing cfg H hH u₂ s‖ ≤
        ηMax * (K₁ / s₀ + (2 * K₁ / (2 * v₀ * s₀)) * (4 * K₂)) * dist u₁ u₂) ∧
      (∀ u ∈ B, ContDiffOn ℝ 2 (witnessForcing cfg H hH u) (Ioo (-cfg.lr / 2) (H / 2))) := by
  intro v₀ s₀ K₁ K₂ ηMax B
  have h1β₁ : 0 < 1 - cfg.beta1 := sub_pos.mpr hβ₁₁
  have h1β₂ : 0 < 1 - cfg.beta2 := sub_pos.mpr hβ₂₁
  have hv₀ : 0 < v₀ := by positivity
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr hv₀
  have hηMax : 0 < ηMax :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one (by linarith) hβ₁₁ (by norm_num)))
  obtain ⟨hcd_η, hcd_ε, hηε_bd⟩ := eta_eps_props hα hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε
  have hclamp_c : ∀ u : ℝ →ᵇ EuclideanSpace ℝ (Fin 2), Continuous (witnessClamp H hH u) :=
    fun u ↦ u.continuous.comp (continuous_subtype_val.comp continuous_projIcc)
  have hclamp_nsq : ∀ u : ℝ →ᵇ EuclideanSpace ℝ (Fin 2),
      Continuous (fun t ↦ ‖gradient witnessLoss (witnessClamp H hH u t)‖ ^ 2) :=
    fun u ↦ by simp only [gradient_witnessLoss]; have := hclamp_c u; fun_prop
  set wC : ℝ → ℝ := fun s ↦ max (s + cfg.lr) (cfg.lr / 2)
  have hwC_c : Continuous wC := (continuous_id'.add continuous_const).max continuous_const
  have hwC_ge : ∀ s, cfg.lr / 2 ≤ wC s := fun _ ↦ le_max_right _ _
  have hwC_pos : ∀ s, wC s ∈ Ioi (0 : ℝ) := fun s ↦ lt_of_lt_of_le (half_pos hα) (hwC_ge s)
  refine ⟨fun u ↦ ?_, fun u hu s ↦ ?_, fun u₁ hu₁ u₂ hu₂ s ↦ ?_, fun u hu ↦ ?_⟩
  · have hm1 := (contDiff_adamMoment1 hα.ne' witnessLoss (witnessClamp H hH u)
      (by simpa using hclamp_c u)).continuous.comp hwC_c
    have hm2 := (contDiff_adamMoment2 hα.ne' witnessLoss (witnessClamp H hH u)
      (hclamp_nsq u)).continuous.comp hwC_c
    have hηc := hcd_η.continuousOn.comp_continuous hwC_c hwC_pos
    have hεc := hcd_ε.continuousOn.comp_continuous hwC_c hwC_pos
    have hden : ∀ s, Real.sqrt (adamMoment2 cfg witnessLoss (witnessClamp H hH u) (wC s)) +
        adamEps cfg (wC s) ≠ 0 := fun s ↦
      (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (hηε_bd (wC s) (hwC_ge s)).2.2).ne'
    have hfc : Continuous (fun s ↦
        adamNormalizedForce cfg witnessLoss (witnessClamp H hH u) (wC s)) := by
      simp only [adamNormalizedForce_def]
      exact (((Real.continuous_sqrt.comp hm2).add hεc).inv₀ hden).smul hm1
    exact (hηc.smul hfc).neg
  · obtain ⟨hv1, hm1_hi, -, -⟩ := witnessMoment_bounds hH hα hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hu hu (hwC_ge s)
    obtain ⟨hη_pos, hη_hi, hε_pos⟩ := hηε_bd (wC s) (hwC_ge s)
    obtain ⟨hr_bd, -⟩ := ratio_lip_away_from_zero hv₀ hv1 hv1 hε_pos.le
      (adamMoment1 cfg witnessLoss (witnessClamp H hH u) (wC s))
      (adamMoment1 cfg witnessLoss (witnessClamp H hH u) (wC s))
    rw [witnessForcing, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos,
      adamNormalizedForce_def]
    exact mul_le_mul hη_hi (hr_bd.trans (div_le_div_of_nonneg_right hm1_hi hs₀.le))
      (norm_nonneg _) hηMax.le
  · obtain ⟨hv1, -, hm1_d, hm2_d⟩ :=
      witnessMoment_bounds hH hα hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hu₁ hu₂ (hwC_ge s)
    obtain ⟨hv2, hm2_hi, -, -⟩ :=
      witnessMoment_bounds hH hα hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hu₂ hu₁ (hwC_ge s)
    obtain ⟨hη_pos, hη_hi, hε_pos⟩ := hηε_bd (wC s) (hwC_ge s)
    obtain ⟨-, hr_lip⟩ := ratio_lip_away_from_zero hv₀ hv1 hv2 hε_pos.le
      (adamMoment1 cfg witnessLoss (witnessClamp H hH u₁) (wC s))
      (adamMoment1 cfg witnessLoss (witnessClamp H hH u₂) (wC s))
    rw [witnessForcing, witnessForcing, show -(adamEta cfg (wC s) • _) -
        -(adamEta cfg (wC s) • _) = -(adamEta cfg (wC s) •
          (adamNormalizedForce cfg witnessLoss (witnessClamp H hH u₁) (wC s) -
            adamNormalizedForce cfg witnessLoss (witnessClamp H hH u₂) (wC s))) by
      rw [smul_sub]; abel, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos,
      adamNormalizedForce_def, adamNormalizedForce_def]
    have hp1 : ‖adamMoment1 cfg witnessLoss (witnessClamp H hH u₁) (wC s) -
        adamMoment1 cfg witnessLoss (witnessClamp H hH u₂) (wC s)‖ / s₀ ≤
        (K₁ / s₀) * dist u₁ u₂ := (div_le_div_of_nonneg_right hm1_d hs₀.le).trans_eq (by ring)
    have hp2 : (‖adamMoment1 cfg witnessLoss (witnessClamp H hH u₂) (wC s)‖ / (2 * v₀ * s₀)) *
        |adamMoment2 cfg witnessLoss (witnessClamp H hH u₁) (wC s) -
          adamMoment2 cfg witnessLoss (witnessClamp H hH u₂) (wC s)| ≤
        ((2 * K₁ / (2 * v₀ * s₀)) * (4 * K₂)) * dist u₁ u₂ :=
      (mul_le_mul (div_le_div_of_nonneg_right hm2_hi (by positivity)) hm2_d
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hcomb : ‖(Real.sqrt (adamMoment2 cfg witnessLoss (witnessClamp H hH u₁) (wC s)) +
          adamEps cfg (wC s))⁻¹ • adamMoment1 cfg witnessLoss (witnessClamp H hH u₁) (wC s) -
        (Real.sqrt (adamMoment2 cfg witnessLoss (witnessClamp H hH u₂) (wC s)) +
          adamEps cfg (wC s))⁻¹ • adamMoment1 cfg witnessLoss (witnessClamp H hH u₂) (wC s)‖ ≤
        (K₁ / s₀ + (2 * K₁ / (2 * v₀ * s₀)) * (4 * K₂)) * dist u₁ u₂ :=
      hr_lip.trans ((add_le_add hp1 hp2).trans_eq (by ring))
    exact (mul_le_mul hη_hi hcomb (norm_nonneg _) hηMax.le).trans_eq (by ring)
  · set J := Ioo (-cfg.lr / 2) (H / 2)
    have hshift : ContDiffOn ℝ 2 (fun s : ℝ ↦ s + cfg.lr) J :=
      (contDiff_id.add contDiff_const).contDiffOn
    have hmaps : MapsTo (fun s : ℝ ↦ s + cfg.lr) J (Ioi 0) :=
      fun s hs ↦ by change 0 < s + cfg.lr; linarith [hs.1]
    have hη_J := (hcd_η.of_le (by decide)).comp hshift hmaps
    have hε_J := (hcd_ε.of_le (by decide)).comp hshift hmaps
    have hm1_J : ContDiffOn ℝ 2
        (fun s ↦ adamMoment1 cfg witnessLoss (witnessClamp H hH u) (s + cfg.lr)) J :=
      ((contDiff_adamMoment1 hα.ne' witnessLoss (witnessClamp H hH u)
        (by simpa using hclamp_c u)).comp (contDiff_id.add contDiff_const)).contDiffOn
    have hm2_J : ContDiffOn ℝ 2
        (fun s ↦ adamMoment2 cfg witnessLoss (witnessClamp H hH u) (s + cfg.lr)) J :=
      ((contDiff_adamMoment2 hα.ne' witnessLoss (witnessClamp H hH u)
        (hclamp_nsq u)).comp (contDiff_id.add contDiff_const)).contDiffOn
    have hden_J : ContDiffOn ℝ 2 (fun s ↦
        (Real.sqrt (adamMoment2 cfg witnessLoss (witnessClamp H hH u) (s + cfg.lr)) +
          adamEps cfg (s + cfg.lr))⁻¹) J := by
      refine ((hm2_J.sqrt fun s hs ↦ ?_).add hε_J).inv fun s hs ↦ ?_
      · exact (hv₀.trans_le (witnessMoment_bounds hH hα hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hu hu
          (w := s + cfg.lr) (by linarith [hs.1])).1).ne'
      · exact (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
          (hηε_bd (s + cfg.lr) (by linarith [hs.1])).2.2).ne'
    refine ((hη_J.smul (hden_J.smul hm1_J)).neg).congr fun s hs ↦ ?_
    have hmax : max (s + cfg.lr) (cfg.lr / 2) = s + cfg.lr := max_eq_left (by linarith [hs.1])
    simp [witnessForcing, adamNormalizedForce_def, hmax]

private lemma exists_picard_fixedPoint {cfg : AdamParams} {H BΦ LΦ : ℝ} (hH : 0 < H)
    (hα : 0 < cfg.lr) (hBΦ : 0 < BΦ) (hLΦ : 0 < LΦ) (hHB : H * BΦ ≤ 1 / 4)
    (hHL : H * LΦ ≤ 1 / 2)
    (hΦ_c : ∀ u, Continuous (witnessForcing cfg H hH.le u))
    (hΦ_bd : ∀ u ∈ Metric.closedBall (BoundedContinuousFunction.const ℝ witnessInit) (1 / 4),
      ∀ s, ‖witnessForcing cfg H hH.le u s‖ ≤ BΦ)
    (hΦ_lip : ∀ u₁ ∈ Metric.closedBall (BoundedContinuousFunction.const ℝ witnessInit) (1 / 4),
      ∀ u₂ ∈ Metric.closedBall (BoundedContinuousFunction.const ℝ witnessInit) (1 / 4),
      ∀ s, ‖witnessForcing cfg H hH.le u₁ s - witnessForcing cfg H hH.le u₂ s‖ ≤
        LΦ * dist u₁ u₂) :
    ∃ uStar ∈ Metric.closedBall (BoundedContinuousFunction.const ℝ witnessInit) (1 / 4),
      ∀ t ∈ Icc 0 H,
        uStar t = witnessInit +
          ∫ τ in (0 : ℝ)..t, picardVel cfg.lr (witnessForcing cfg H hH.le uStar) τ := by
  set u₀ := BoundedContinuousFunction.const ℝ witnessInit
  set B := Metric.closedBall u₀ (1 / 4)
  have hv_c : ∀ u, Continuous (picardVel cfg.lr (witnessForcing cfg H hH.le u)) := fun u ↦
    Differentiable.continuous fun t ↦ (picardVel_props hα (hΦ_c u)).1 t |>.differentiableAt
  let rawP : (ℝ →ᵇ EuclideanSpace ℝ (Fin 2)) → C(Icc 0 H, EuclideanSpace ℝ (Fin 2)) := fun u ↦
    ⟨fun x ↦ witnessInit + ∫ τ in (0 : ℝ)..(x : ℝ),
        picardVel cfg.lr (witnessForcing cfg H hH.le u) τ, by
      have hprim : Continuous (fun s : ℝ ↦
          ∫ τ in (0 : ℝ)..s, picardVel cfg.lr (witnessForcing cfg H hH.le u) τ) :=
        Differentiable.continuous fun t ↦
          (intervalIntegral.integral_hasDerivAt_right ((hv_c u).intervalIntegrable 0 t)
            ((hv_c u).stronglyMeasurableAtFilter volume (𝓝 t)) (hv_c u).continuousAt)
            |>.differentiableAt
      exact continuous_const.add (hprim.comp continuous_subtype_val)⟩
  let P : (ℝ →ᵇ EuclideanSpace ℝ (Fin 2)) → (ℝ →ᵇ EuclideanSpace ℝ (Fin 2)) := fun u ↦
    (BoundedContinuousFunction.mkOfCompact (rawP u)).compContinuous
      ⟨projIcc 0 H hH.le, continuous_projIcc⟩
  have hP_app : ∀ u t, P u t = witnessInit +
      ∫ τ in (0 : ℝ)..(projIcc 0 H hH.le t : ℝ),
        picardVel cfg.lr (witnessForcing cfg H hH.le u) τ := fun _ _ ↦ rfl
  have hsf : MapsTo P B B := by
    intro u hu
    rw [Metric.mem_closedBall, BoundedContinuousFunction.dist_le (by norm_num)]
    intro t
    set x : ℝ := (projIcc 0 H hH.le t : ℝ)
    have hx : x ∈ Icc 0 H := (projIcc 0 H hH.le t).2
    rw [hP_app, BoundedContinuousFunction.const_apply, dist_eq_norm, add_sub_cancel_left]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (f := fun τ ↦ picardVel cfg.lr (witnessForcing cfg H hH.le u) τ) (g := fun _ ↦ BΦ) hx.1
      (ae_of_all volume fun τ hτ ↦
        (picardVel_props hα (hΦ_c u)).2 hBΦ.le hτ.1.le (hΦ_bd u hu))
      (continuous_const.intervalIntegrable 0 x)).trans ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hx.2 hBΦ.le).trans hHB
  have hcontr : ContractingWith (1 / 2) (hsf.restrict P B B) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    set x : ℝ := (projIcc 0 H hH.le t : ℝ)
    have hx : x ∈ Icc 0 H := (projIcc 0 H hH.le t).2
    have hv_sub : ∀ τ, picardVel cfg.lr (witnessForcing cfg H hH.le u₁.1) τ -
        picardVel cfg.lr (witnessForcing cfg H hH.le u₂.1) τ =
        picardVel cfg.lr (witnessForcing cfg H hH.le u₁.1 -
          witnessForcing cfg H hH.le u₂.1) τ := fun τ ↦ by
      simp only [picardVel, Pi.sub_apply, smul_sub]
      have hi1 : IntervalIntegrable (fun s ↦ Real.exp (-2 * (τ - s) / cfg.lr) •
          witnessForcing cfg H hH.le u₁.1 s) volume 0 τ :=
        (by have := hΦ_c u₁.1; fun_prop : Continuous _).intervalIntegrable 0 τ
      have hi2 : IntervalIntegrable (fun s ↦ Real.exp (-2 * (τ - s) / cfg.lr) •
          witnessForcing cfg H hH.le u₂.1 s) volume 0 τ :=
        (by have := hΦ_c u₂.1; fun_prop : Continuous _).intervalIntegrable 0 τ
      rw [← smul_sub, ← intervalIntegral.integral_sub hi1 hi2]
    change dist (P u₁.1 t) (P u₂.1 t) ≤ _
    rw [hP_app, hP_app, dist_eq_norm, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub ((hv_c u₁.1).intervalIntegrable 0 x)
        ((hv_c u₂.1).intervalIntegrable 0 x)]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (f := fun τ ↦ picardVel cfg.lr (witnessForcing cfg H hH.le u₁.1) τ -
        picardVel cfg.lr (witnessForcing cfg H hH.le u₂.1) τ)
      (g := fun _ ↦ LΦ * dist u₁.1 u₂.1) hx.1 (ae_of_all volume fun τ hτ ↦ ?_)
      (continuous_const.intervalIntegrable 0 x)).trans ?_
    · rw [hv_sub τ]
      exact (picardVel_props hα ((hΦ_c u₁.1).sub (hΦ_c u₂.1))).2
        (mul_nonneg hLΦ.le dist_nonneg) hτ.1.le (hΦ_lip u₁.1 u₁.2 u₂.1 u₂.2)
    · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hx.2 hLΦ.le).trans hHL) dist_nonneg
  have hB_comp : IsComplete B := Metric.isClosed_closedBall.isComplete
  have hu₀_mem : u₀ ∈ B := Metric.mem_closedBall_self (by norm_num)
  refine ⟨ContractingWith.efixedPoint' P hB_comp hsf hcontr u₀ hu₀_mem (edist_ne_top _ _),
    ContractingWith.efixedPoint_mem' hB_comp hsf hcontr hu₀_mem (edist_ne_top _ _), fun t ht ↦ ?_⟩
  have hfix := congr_arg (fun f : ℝ →ᵇ EuclideanSpace ℝ (Fin 2) ↦ f t)
    (ContractingWith.efixedPoint_isFixedPt' hB_comp hsf hcontr hu₀_mem (edist_ne_top _ _))
  rw [hP_app, projIcc_of_mem hH.le ht] at hfix
  exact hfix.symm

private lemma witness_solution_deriv_ne_zero {cfg : AdamParams} {H : ℝ}
    (hH : 0 < H) (hα_pos : 0 < cfg.lr) (hα_lt : cfg.lr < H / 6)
    (hβ₁₀ : 1 / 2 ≤ cfg.beta1) (hβ₁₁ : cfg.beta1 < 1)
    {uStar : ℝ →ᵇ EuclideanSpace ℝ (Fin 2)}
    (huStar_mem : uStar ∈ Metric.closedBall (BoundedContinuousFunction.const ℝ witnessInit) (1 / 4))
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hd_θ : ∀ t, HasDerivAt θ (picardVel cfg.lr (witnessForcing cfg H hH.le uStar) t) t)
    (hθ_eq_clamp : ∀ t ∈ Icc 0 H, θ t = witnessClamp H hH.le uStar t)
    (hm_congr : ∀ w ∈ Icc 0 H,
      adamMoment1 cfg witnessLoss θ w = adamMoment1 cfg witnessLoss (witnessClamp H hH.le uStar) w ∧
        adamMoment2 cfg witnessLoss θ w =
          adamMoment2 cfg witnessLoss (witnessClamp H hH.le uStar) w)
    (hηε_bd : ∀ w ≥ cfg.lr / 2, 0 < adamEta cfg w ∧
      adamEta cfg w ≤ (1 - cfg.beta1 ^ (1 / 2 : ℝ))⁻¹ ∧ 0 < adamEps cfg w)
    (hΦ_c : Continuous (witnessForcing cfg H hH.le uStar)) :
    ∃ t ∈ Ioo 0 (H / 3), deriv θ t ≠ 0 := by
  let α := cfg.lr; let ΦStar := witnessForcing cfg H hH.le uStar; let vel := picardVel α ΦStar
  have hd_vel : ∀ t, HasDerivAt vel ((2 / α) • (ΦStar t - vel t)) t :=
    (picardVel_props hα_pos hΦ_c).1
  have hderiv_θ : deriv θ = vel := funext fun t ↦ (hd_θ t).deriv
  have hderiv2_θ : ∀ t, deriv (deriv θ) t = (2 / α) • (ΦStar t - vel t) :=
    fun t ↦ hderiv_θ ▸ (hd_vel t).deriv
  by_contra! hzero
  have hα_mem : α ∈ Ioo 0 (H / 3) := ⟨hα_pos, by linarith⟩
  have hev : deriv θ =ᶠ[𝓝 α] (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) :=
    eventually_of_mem (Ioo_mem_nhds hα_mem.1 hα_mem.2) fun s hs ↦ hzero s hs
  have hd1_z : deriv θ α = 0 := hzero α hα_mem
  have hd2_z : deriv (deriv θ) α = 0 := by rw [hev.deriv_eq, deriv_const]
  have hode_α : ΦStar α = 0 := by
    have hc : (α / 2) • deriv (deriv θ) α + deriv θ α = ΦStar α := by
      have hα_ne : α ≠ 0 := hα_pos.ne'
      rw [hderiv2_θ α, hderiv_θ, smul_smul, show (α / 2) * (2 / α) = 1 by field_simp [hα_ne],
        one_smul]; abel
    rw [hd1_z, hd2_z, smul_zero, add_zero] at hc; exact hc.symm
  have hmax_α : max (α + α) (α / 2) = 2 * α := by
    rw [show α + α = 2 * α by ring]; exact max_eq_left (by linarith)
  obtain ⟨hm1_2α, hm2_2α⟩ := hm_congr (2 * α) ⟨by positivity, by linarith⟩
  obtain ⟨hη_2α, -, hε_2α⟩ := hηε_bd (2 * α) (by linarith)
  simp only [ΦStar, witnessForcing, α, hmax_α, adamNormalizedForce_def, ← hm1_2α,
    ← hm2_2α] at hode_α
  rw [neg_eq_zero, smul_smul, smul_eq_zero] at hode_α
  have hm1_z : adamMoment1 cfg witnessLoss θ (2 * α) = 0 := hode_α.resolve_left
    (mul_ne_zero hη_2α.ne' (inv_ne_zero (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε_2α).ne'))
  have hK1_c : Continuous (secondOrderKernel α cfg.beta1) := by
    rw [funext (secondOrderKernel_def α cfg.beta1)]
    exact continuous_const.mul (contDiff_adamKernel α cfg.beta1).continuous
  have hθ_c : Continuous θ := Differentiable.continuous fun s ↦ (hd_θ s).differentiableAt
  have hcomm : (∫ τ in (0 : ℝ)..(2 * α),
        secondOrderKernel α cfg.beta1 τ * ⟪witnessInit, θ (2 * α - τ)⟫) =
      ⟪witnessInit, ∫ τ in (0 : ℝ)..(2 * α),
        secondOrderKernel α cfg.beta1 τ • θ (2 * α - τ)⟫ :=
    (intervalIntegral.integral_congr fun τ _ ↦ by simp [innerSL_apply_apply]).trans
      ((innerSL ℝ witnessInit).intervalIntegral_comp_comm
        (f := fun τ ↦ secondOrderKernel α cfg.beta1 τ • θ (2 * α - τ))
        ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 (2 * α)))
  have hinner_z : ∫ τ in (0 : ℝ)..(2 * α),
      secondOrderKernel α cfg.beta1 τ * ⟪witnessInit, θ (2 * α - τ)⟫ = 0 := by
    rw [hcomm]
    have hm1_conv := adamMoment1_eq_sub_conv cfg witnessLoss θ (2 * α)
    simp only [gradient_witnessLoss] at hm1_conv
    rw [← hm1_conv, hm1_z, inner_zero_right]
  obtain ⟨hI1_lo, -⟩ := secondOrderKernel_integral_bounds hα_pos hβ₁₀ hβ₁₁
    (w := 2 * α) (by linarith)
  have hint_ge : (∫ τ in (0 : ℝ)..(2 * α), secondOrderKernel α cfg.beta1 τ) ≤
      ∫ τ in (0 : ℝ)..(2 * α), secondOrderKernel α cfg.beta1 τ * ⟪witnessInit, θ (2 * α - τ)⟫ := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (hK1_c.intervalIntegrable 0 (2 * α))
      ((hK1_c.mul (continuous_const.inner
        (hθ_c.comp (continuous_const.sub continuous_id')))).intervalIntegrable 0 (2 * α))
      fun τ hτ ↦ ?_
    rw [hθ_eq_clamp (2 * α - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩]
    exact le_mul_of_one_le_right (mul_nonneg (momentRate_pos hα_pos hβ₁₁).le
      (adamKernel_nonneg_of_half_le hα_pos hβ₁₀ hτ.1))
      (witnessBall_bounds (by simp) (witnessClamp_mem_ball hH.le huStar_mem (2 * α - τ))).2
  have hpos : 0 < ((1 - cfg.beta1) / 8) * Real.exp (-1 / 2) := by
    have := sub_pos.mpr hβ₁₁; positivity
  linarith [hI1_lo, hint_ge, hinner_z, hpos]

/-- For any damping parameters `β₁, β₂ ∈ [1 / 2, 1)` and stabilizer `ε > 0`, there exist a horizon
`T > 0` and cutoff `δ ∈ (0, T)` such that for every step
size `α ∈ (0, δ)` (`cfg = ⟨α, β₁, β₂, ε⟩`), the second-order inertial nonlocal Adam IDE on
`witnessLoss` initialized at `(witnessInit, 0)` admits a genuinely dynamic (`deriv θ ≠ 0`) `C^3`
solution on `[0, T]` remaining in `sublevelSet witnessLoss witnessInit` with nonnegative second
moment. -/
theorem exists_witness_inertialAdam_solution {β₁ β₂ ε : ℝ}
    (hβ₁₀ : 1 / 2 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 1 / 2 ≤ β₂) (hβ₂₁ : β₂ < 1) (hε : 0 < ε) :
    ∃ T > 0, ∃ δ ∈ Ioo 0 T, ∀ α ∈ Ioo 0 δ,
      let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
      ∃ θ : ℝ → EuclideanSpace ℝ (Fin 2),
        θ 0 = witnessInit ∧ deriv θ 0 = 0 ∧
        ContDiffOn ℝ 3 θ (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, θ t ∈ sublevelSet witnessLoss witnessInit) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ adamMoment2 cfg witnessLoss θ t) ∧
        SolvesInertialAdamOn cfg witnessLoss θ (Icc 0 T) ∧
        (∃ t ∈ Ioo 0 T, deriv θ t ≠ 0) := by
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁; have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  let v₀ : ℝ := (9 / 128) * (1 - β₂) * Real.exp (-1 / 2); have hv₀ : 0 < v₀ := by positivity
  let s₀ : ℝ := Real.sqrt v₀; have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr hv₀
  let K₁ : ℝ := 1 + 48 / (1 - β₁) ^ 2; let K₂ : ℝ := 1 + 48 / (1 - β₂) ^ 2
  let ηMax : ℝ := (1 - β₁ ^ (1 / 2 : ℝ))⁻¹
  have hηMax : 0 < ηMax :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one (by linarith) hβ₁₁ (by norm_num)))
  let BΦ : ℝ := ηMax * (2 * K₁ / s₀)
  let LΦ : ℝ := ηMax * (K₁ / s₀ + (2 * K₁ / (2 * v₀ * s₀)) * (4 * K₂))
  have hBΦ : 0 < BΦ := by positivity
  have hLΦ : 0 < LΦ := by positivity
  let H : ℝ := min ((1 / 4) / (BΦ + 1)) (1 / (2 * (LΦ + 1)))
  have hH : 0 < H := lt_min (by positivity) (by positivity)
  have hHB : H * BΦ ≤ 1 / 4 := by
    nlinarith [(le_div_iff₀ (by positivity : 0 < BΦ + 1)).mp (min_le_left _ _ : H ≤ _)]
  have hHL : H * LΦ ≤ 1 / 2 := by
    nlinarith [(le_div_iff₀ (by positivity : 0 < 2 * (LΦ + 1))).mp (min_le_right _ _ : H ≤ _)]
  refine ⟨H / 3, by positivity, H / 6, ⟨by positivity, by linarith⟩, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := hα.1; have hα_lt : α < H / 6 := hα.2
  set cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
  obtain ⟨hΦ_c, hΦ_bd, hΦ_lip, hΦ_c2_all⟩ :=
    witnessForcing_props (cfg := cfg) hH.le hα_pos hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε
  obtain ⟨uStar, huStar_mem, huStar_eq⟩ :=
    exists_picard_fixedPoint hH hα_pos hBΦ hLΦ hHB hHL hΦ_c hΦ_bd hΦ_lip
  obtain ⟨-, -, hηε_bd⟩ := eta_eps_props (cfg := cfg) hα_pos hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε
  let ΦStar := witnessForcing cfg H hH.le uStar; let vel := picardVel α ΦStar
  have hd_vel : ∀ t, HasDerivAt vel ((2 / α) • (ΦStar t - vel t)) t :=
    (picardVel_props hα_pos (hΦ_c uStar)).1
  have hv_cont : Continuous vel := Differentiable.continuous fun t ↦ (hd_vel t).differentiableAt
  let θ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ witnessInit + ∫ τ in (0 : ℝ)..t, vel τ
  have hd_θ : ∀ t, HasDerivAt θ (vel t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable 0 t)
      (hv_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hv_cont.continuousAt).const_add witnessInit
  have hderiv_θ : deriv θ = vel := funext fun t ↦ (hd_θ t).deriv
  have hderiv2_θ : ∀ t, deriv (deriv θ) t = (2 / α) • (ΦStar t - vel t) :=
    fun t ↦ hderiv_θ ▸ (hd_vel t).deriv
  have hθ_eq_clamp : ∀ t ∈ Icc 0 H, θ t = witnessClamp H hH.le uStar t := fun t ht ↦ by
    dsimp only [θ, vel]; rw [← huStar_eq t ht, witnessClamp, projIcc_of_mem hH.le ht]
  have hm_congr : ∀ w ∈ Icc 0 H,
      adamMoment1 cfg witnessLoss θ w =
          adamMoment1 cfg witnessLoss (witnessClamp H hH.le uStar) w ∧
        adamMoment2 cfg witnessLoss θ w =
          adamMoment2 cfg witnessLoss (witnessClamp H hH.le uStar) w := fun w hw ↦
    ⟨by rw [adamMoment1_def, adamMoment1_def]; congr 1
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_; rw [uIcc_of_le hw.1] at hτ
        rw [gradient_witnessLoss, gradient_witnessLoss, hθ_eq_clamp τ ⟨hτ.1, hτ.2.trans hw.2⟩],
     by rw [adamMoment2_def, adamMoment2_def]; congr 1
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_; rw [uIcc_of_le hw.1] at hτ
        rw [gradient_witnessLoss, gradient_witnessLoss, hθ_eq_clamp τ ⟨hτ.1, hτ.2.trans hw.2⟩]⟩
  set J : Set ℝ := Ioo (-α / 2) (H / 2); have hJ_u : UniqueDiffOn ℝ J := isOpen_Ioo.uniqueDiffOn
  have hdw_vel : EqOn (derivWithin vel J) (fun s ↦ (2 / α) • (ΦStar s - vel s)) J :=
    fun s hs ↦ (derivWithin_of_isOpen isOpen_Ioo hs).trans (hd_vel s).deriv
  have hvel_diff : DifferentiableOn ℝ vel J :=
    fun s _ ↦ (hd_vel s).differentiableAt.differentiableWithinAt
  have hvel_c1 : ContDiffOn ℝ 1 vel J :=
    (contDiffOn_succ_iff_derivWithin (n := 0) hJ_u).mpr ⟨hvel_diff, by simp,
      ((contDiffOn_zero.mpr ((hΦ_c uStar).continuousOn.sub
        hv_cont.continuousOn)).const_smul (2 / α)).congr hdw_vel⟩
  have hvel_c2 : ContDiffOn ℝ 2 vel J :=
    (contDiffOn_succ_iff_derivWithin (n := 1) hJ_u).mpr ⟨hvel_diff, by simp,
      ((((hΦ_c2_all uStar huStar_mem).of_le (by decide)).sub hvel_c1).const_smul
        (2 / α)).congr hdw_vel⟩
  have hθ_c3 : ContDiffOn ℝ 3 θ J :=
    (contDiffOn_succ_iff_derivWithin (n := 2) hJ_u).mpr
      ⟨fun s _ ↦ (hd_θ s).differentiableAt.differentiableWithinAt, by simp,
        hvel_c2.congr fun s hs ↦ (derivWithin_of_isOpen isOpen_Ioo hs).trans (hd_θ s).deriv⟩
  refine ⟨θ, by simp [θ], by rw [hderiv_θ]; simp [vel, picardVel],
    hθ_c3.mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_,
    fun t ht ↦ adamMoment2_nonneg_of_half_le hα_pos hβ₂₀ hβ₂₁.le witnessLoss θ ht.1, ?_,
    witness_solution_deriv_ne_zero hH hα_pos hα_lt hβ₁₀ hβ₁₁ huStar_mem hd_θ hθ_eq_clamp
      hm_congr hηε_bd (hΦ_c uStar)⟩
  · intro t ht
    have hclamp_c : Continuous (witnessClamp H hH.le uStar) :=
      uStar.continuous.comp (continuous_subtype_val.comp continuous_projIcc)
    have hΦ_in : ∀ x ∈ Icc 0 (H / 3), ∀ s, ⟪θ x, ΦStar s⟫ ≤ 0 := fun x hx s ↦ by
      set w := max (s + α) (α / 2); have hw_ge : α / 2 ≤ w := le_max_right _ _
      obtain ⟨hη_pos, -, hε_pos⟩ := hηε_bd w hw_ge
      set sc := adamEta cfg w * (Real.sqrt (adamMoment2 cfg witnessLoss
        (witnessClamp H hH.le uStar) w) + adamEps cfg w)⁻¹ * momentRate α β₁
      have hsc_nn : 0 ≤ sc := mul_nonneg (mul_nonneg hη_pos.le
        (inv_nonneg.mpr (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε_pos).le))
        (momentRate_pos hα_pos hβ₁₁).le
      have hΦ_eq : ΦStar s = -(sc • ∫ τ in (0 : ℝ)..w,
          adamKernel α β₁ (w - τ) • witnessClamp H hH.le uStar τ) := by
        simp only [ΦStar, witnessForcing, adamNormalizedForce_def, adamMoment1_def,
          gradient_witnessLoss, cfg, w, sc, smul_smul, mul_assoc]
      have hcomm : (∫ τ in (0 : ℝ)..w,
            adamKernel α β₁ (w - τ) * ⟪θ x, witnessClamp H hH.le uStar τ⟫) =
          ⟪θ x, ∫ τ in (0 : ℝ)..w,
            adamKernel α β₁ (w - τ) • witnessClamp H hH.le uStar τ⟫ :=
        (intervalIntegral.integral_congr fun τ _ ↦ by simp [innerSL_apply_apply]).trans
          ((innerSL ℝ (θ x)).intervalIntegral_comp_comm
            (f := fun τ ↦ adamKernel α β₁ (w - τ) • witnessClamp H hH.le uStar τ)
            ((by have := (contDiff_adamKernel α β₁).continuous; fun_prop :
              Continuous _).intervalIntegrable (μ := volume) 0 w))
      have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..w,
          adamKernel α β₁ (w - τ) * ⟪θ x, witnessClamp H hH.le uStar τ⟫ := by
        refine intervalIntegral.integral_nonneg ((half_pos hα_pos).le.trans hw_ge) fun τ hτ ↦
          mul_nonneg (adamKernel_nonneg_of_half_le hα_pos hβ₁₀ (sub_nonneg.mpr hτ.2)) ?_
        rw [hθ_eq_clamp x ⟨hx.1, hx.2.trans (by linarith)⟩]
        exact zero_le_one.trans (witnessBall_bounds
          (witnessClamp_mem_ball hH.le huStar_mem x) (witnessClamp_mem_ball hH.le huStar_mem τ)).2
      rw [hΦ_eq, inner_neg_right, inner_smul_right, ← hcomm]
      exact neg_nonpos.mpr (mul_nonneg hsc_nn hint_nn)
    have hvel_in : ∀ x ∈ Icc 0 (H / 3), ⟪θ x, vel x⟫ ≤ 0 := fun x hx ↦ by
      have hcomm : (∫ s in (0 : ℝ)..x, Real.exp (-2 * (x - s) / α) * ⟪θ x, ΦStar s⟫) =
          ⟪θ x, ∫ s in (0 : ℝ)..x, Real.exp (-2 * (x - s) / α) • ΦStar s⟫ :=
        (intervalIntegral.integral_congr fun s _ ↦ by simp [innerSL_apply_apply]).trans
          ((innerSL ℝ (θ x)).intervalIntegral_comp_comm
            (f := fun s ↦ Real.exp (-2 * (x - s) / α) • ΦStar s)
            ((by have := hΦ_c uStar; fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 x))
      rw [show vel x = (2 / α) • ∫ s in (0 : ℝ)..x,
        Real.exp (-2 * (x - s) / α) • ΦStar s from rfl, inner_smul_right, ← hcomm]
      refine mul_nonpos_of_nonneg_of_nonpos (div_pos zero_lt_two hα_pos).le ?_
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg hx.1 fun s _ ↦
        by nlinarith [hΦ_in x hx s, Real.exp_pos (-2 * (x - s) / α)]
    let φ : ℝ → ℝ := fun s ↦ witnessLoss (θ s)
    have hd_φ : ∀ s, HasDerivAt φ ⟪θ s, vel s⟫ s := fun s ↦
      (((hd_θ s).norm_sq).const_mul (1 / 2)).congr_deriv (by ring)
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 (H / 3))
      (Differentiable.continuous fun s ↦ (hd_φ s).differentiableAt).continuousOn
      (fun s _ ↦ (hd_φ s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hd_φ s).deriv ▸ hvel_in s (interior_subset hs))
    rw [mem_sublevelSet_iff]
    simpa [φ, show θ 0 = witnessInit by simp [θ]] using hanti ⟨le_rfl, by positivity⟩ ht ht.1
  · intro t ht
    have hode : (cfg.lr / 2) • deriv (deriv θ) t + deriv θ t = ΦStar t := by
      rw [hderiv2_θ t, hderiv_θ, smul_smul, show (cfg.lr / 2) * (2 / α) = 1 by
        dsimp only [cfg]; field_simp [hα_pos.ne'], one_smul]; abel
    obtain ⟨hm1_eq, hm2_eq⟩ := hm_congr (t + α) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmax_t : max (t + α) (α / 2) = t + α := max_eq_left (by linarith [ht.1])
    rw [hode]; simp only [ΦStar, witnessForcing, cfg, hmax_t, adamNormalizedForce_def, hm1_eq,
      hm2_eq]

end Papers.arxiv_2602_09101
