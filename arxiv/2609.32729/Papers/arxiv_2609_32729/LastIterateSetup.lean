/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiming Ou, Xiao Wang, "Revisiting AdaGrad
   in Stochastic Convex Optimization: Last Iterates, High Probability, and Lower Bounds",
   arXiv:2609.32729, https://arxiv.org/abs/2609.32729. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2609_32729.Setup

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Last-Iterate Lower-Bound Hard-Instance Constants, Objective, and Product Space

Rate-independent quadratic hard-instance definitions, elementary schedule bounds, and the
product probability space `SpikeΩ := ℕ → Fin 3` used in the last-iterate lower bounds of
Ou and Wang (`arXiv:2609.32729`, Section 2.1 and Appendix A).

## Main declarations

* `Papers.arxiv_2609_32729.lastIterateCurvature`, `Papers.arxiv_2609_32729.lastIterateRadius`,
  `Papers.arxiv_2609_32729.lastIteratePulse`, `Papers.arxiv_2609_32729.lastIterateProbConst`,
  `Papers.arxiv_2609_32729.lastIterateDoubleLogConst`: rate-independent hard-instance constants.
* `Papers.arxiv_2609_32729.lastIterateObj`, `Papers.arxiv_2609_32729.lastIterateGrad`,
  `Papers.arxiv_2609_32729.lastIterateObjLift`, `Papers.arxiv_2609_32729.lastIterateGradLift`:
  fixed 1D strongly convex `L`-smooth quadratic and its `EuclideanSpace ℝ (Fin 1)` lift.
* `Papers.arxiv_2609_32729.doubleLogPulseTime`, `Papers.arxiv_2609_32729.doubleLogSchedule`:
  rate-independent pulse times `⌈exp(exp n)⌉` and evaluation times `⌈exp(exp n)⌉ + 1`.
* `Papers.arxiv_2609_32729.SpikeΩ`, `Papers.arxiv_2609_32729.coordFiltration`,
  `Papers.arxiv_2609_32729.spikeCoordLaw`, `Papers.arxiv_2609_32729.spikeProb`:
  product sample space, coordinate filtration, and schedule-dependent pulse law.

## Source correspondence

* `reults.tex` Section 2.1.
* `appendix-new.tex` Section `\label{app:last}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_32729

/-! ### Fixed objective constants and quadratic model -/

section FixedData

/-- Curvature parameter `ℓ = min L (b₀ / (2 * η))` of the fixed quadratic objective. -/
def lastIterateCurvature (L b₀ η : ℝ) : ℝ := min L (b₀ / (2 * η))

/-- Definitional expansion of `lastIterateCurvature`. -/
theorem lastIterateCurvature_def (L b₀ η : ℝ) :
    lastIterateCurvature L b₀ η = min L (b₀ / (2 * η)) := by
  unfold lastIterateCurvature; rfl

/-- Trajectory displacement radius `d₀ = min (D / 2) (η / 2)`. -/
def lastIterateRadius (D η : ℝ) : ℝ := min (D / 2) (η / 2)

/-- Definitional expansion of `lastIterateRadius`. -/
theorem lastIterateRadius_def (D η : ℝ) : lastIterateRadius D η = min (D / 2) (η / 2) := by
  unfold lastIterateRadius; rfl

/-- Pulse magnitude `M = b₀ * d₀ / √(η ^ 2 - d₀ ^ 2)`. -/
def lastIteratePulse (b₀ η D : ℝ) : ℝ :=
  b₀ * lastIterateRadius D η / Real.sqrt (η ^ 2 - lastIterateRadius D η ^ 2)

/-- Definitional expansion of `lastIteratePulse`. -/
theorem lastIteratePulse_def (b₀ η D : ℝ) : lastIteratePulse b₀ η D =
    b₀ * lastIterateRadius D η / Real.sqrt (η ^ 2 - lastIterateRadius D η ^ 2) := by
  unfold lastIteratePulse; rfl

/-- Base pulse probability constant `q = min (1 / 4) ((e - 1) / (exp (M ^ 2 / σ ^ 2) - 1))`. -/
def lastIterateProbConst (σ b₀ η D : ℝ) : ℝ :=
  min (1 / 4 : ℝ) ((Real.exp 1 - 1) / (Real.exp (lastIteratePulse b₀ η D ^ 2 / σ ^ 2) - 1))

/-- Definitional expansion of `lastIterateProbConst`. -/
theorem lastIterateProbConst_def (σ b₀ η D : ℝ) : lastIterateProbConst σ b₀ η D =
    min (1 / 4 : ℝ) ((Real.exp 1 - 1) / (Real.exp (lastIteratePulse b₀ η D ^ 2 / σ ^ 2) - 1)) := by
  unfold lastIterateProbConst; rfl

/-- Positive constant `c = ℓ * d₀ ^ 2 * q / 4` in the doubly-logarithmic lower bound. -/
def lastIterateDoubleLogConst (L σ b₀ η D : ℝ) : ℝ :=
  lastIterateCurvature L b₀ η * lastIterateRadius D η ^ 2 * lastIterateProbConst σ b₀ η D / 4

/-- Definitional expansion of `lastIterateDoubleLogConst`. -/
theorem lastIterateDoubleLogConst_def (L σ b₀ η D : ℝ) : lastIterateDoubleLogConst L σ b₀ η D =
    lastIterateCurvature L b₀ η * lastIterateRadius D η ^ 2 *
      lastIterateProbConst σ b₀ η D / 4 := by
  unfold lastIterateDoubleLogConst; rfl

/-- Fixed scalar quadratic objective `f x = (ℓ / 2) * x ^ 2`. -/
def lastIterateObj (L b₀ η x : ℝ) : ℝ := (lastIterateCurvature L b₀ η / 2) * x ^ 2

/-- Definitional expansion of `lastIterateObj`. -/
theorem lastIterateObj_def (L b₀ η x : ℝ) :
    lastIterateObj L b₀ η x = (lastIterateCurvature L b₀ η / 2) * x ^ 2 := by
  unfold lastIterateObj; rfl

/-- Derivative `f' x = ℓ * x` of the fixed scalar quadratic objective. -/
def lastIterateGrad (L b₀ η x : ℝ) : ℝ := lastIterateCurvature L b₀ η * x

/-- Definitional expansion of `lastIterateGrad`. -/
theorem lastIterateGrad_def (L b₀ η x : ℝ) :
    lastIterateGrad L b₀ η x = lastIterateCurvature L b₀ η * x := by
  unfold lastIterateGrad; rfl

/-- Canonical lift of `lastIterateObj` to `EuclideanSpace ℝ (Fin 1)`. -/
def lastIterateObjLift (L b₀ η : ℝ) (v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  lastIterateObj L b₀ η (v 0)

/-- Definitional expansion of `lastIterateObjLift`. -/
theorem lastIterateObjLift_def (L b₀ η : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    lastIterateObjLift L b₀ η v = lastIterateObj L b₀ η (v 0) := by
  unfold lastIterateObjLift; rfl

/-- Canonical gradient lift of `lastIterateGrad` to `EuclideanSpace ℝ (Fin 1)`. -/
def lastIterateGradLift (L b₀ η : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ lastIterateGrad L b₀ η (v 0)

/-- Definitional expansion of `lastIterateGradLift`. -/
theorem lastIterateGradLift_def (L b₀ η : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    lastIterateGradLift L b₀ η v = WithLp.toLp 2 fun _ ↦ lastIterateGrad L b₀ η (v 0) := by
  unfold lastIterateGradLift; rfl

/-- Explicit pulse schedule `τ n = ⌈exp (exp n)⌉`. -/
def doubleLogPulseTime (n : ℕ) : ℕ := Nat.ceil (Real.exp (Real.exp (n : ℝ)))

/-- Definitional expansion of `doubleLogPulseTime`. -/
theorem doubleLogPulseTime_def (n : ℕ) :
    doubleLogPulseTime n = Nat.ceil (Real.exp (Real.exp (n : ℝ))) := by
  unfold doubleLogPulseTime; rfl

/-- Explicit evaluation times `T_n = ⌈exp (exp n)⌉ + 1`. -/
def doubleLogSchedule (n : ℕ) : ℕ := doubleLogPulseTime n + 1

/-- Definitional expansion of `doubleLogSchedule`. -/
theorem doubleLogSchedule_def (n : ℕ) :
    doubleLogSchedule n = doubleLogPulseTime n + 1 := by
  unfold doubleLogSchedule; rfl

/-- Positivity of `lastIterateCurvature` for positive parameters. -/
theorem lastIterateCurvature_pos {L b₀ η : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀) (hη : 0 < η) :
    0 < lastIterateCurvature L b₀ η := lt_min hL (by positivity)

/-- Upper bound `lastIterateCurvature L b₀ η ≤ L`. -/
theorem lastIterateCurvature_le_left (L b₀ η : ℝ) : lastIterateCurvature L b₀ η ≤ L :=
  min_le_left _ _

/-- Upper bound `lastIterateCurvature L b₀ η ≤ b₀ / (2 * η)`. -/
theorem lastIterateCurvature_le_right (L b₀ η : ℝ) :
    lastIterateCurvature L b₀ η ≤ b₀ / (2 * η) := min_le_right _ _

/-- Positivity of `lastIterateRadius` for positive parameters. -/
theorem lastIterateRadius_pos {D η : ℝ} (hD : 0 < D) (hη : 0 < η) :
    0 < lastIterateRadius D η := lt_min (by positivity) (by positivity)

/-- Upper bound `lastIterateRadius D η ≤ D / 2`. -/
theorem lastIterateRadius_le_half_D (D η : ℝ) : lastIterateRadius D η ≤ D / 2 := min_le_left _ _

/-- Upper bound `lastIterateRadius D η ≤ η / 2`. -/
theorem lastIterateRadius_le_half_η (D η : ℝ) : lastIterateRadius D η ≤ η / 2 := min_le_right _ _

private lemma eta_sq_sub_radius_sq_pos {D η : ℝ} (hD : 0 < D) (hη : 0 < η) :
    0 < η ^ 2 - lastIterateRadius D η ^ 2 := by
  have := lastIterateRadius_pos hD hη; have := lastIterateRadius_le_half_η D η; nlinarith

/-- Positivity of `lastIteratePulse` for positive parameters. -/
theorem lastIteratePulse_pos {b₀ η D : ℝ} (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) :
    0 < lastIteratePulse b₀ η D := by
  have hd := lastIterateRadius_pos hD hη; have hs := eta_sq_sub_radius_sq_pos hD hη
  rw [lastIteratePulse_def]; positivity

/-- Step displacement identity `η * M / √(b₀ ^ 2 + M ^ 2) = d₀`. -/
theorem pulse_step_displacement {b₀ η D : ℝ} (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) :
    η * lastIteratePulse b₀ η D / Real.sqrt (b₀ ^ 2 + lastIteratePulse b₀ η D ^ 2) =
      lastIterateRadius D η := by
  set d₀ := lastIterateRadius D η; set M := lastIteratePulse b₀ η D
  have hsub : 0 < η ^ 2 - d₀ ^ 2 := eta_sq_sub_radius_sq_pos hD hη
  have hs_pos : 0 < Real.sqrt (η ^ 2 - d₀ ^ 2) := Real.sqrt_pos.mpr hsub
  have hbM : b₀ ^ 2 + M ^ 2 = (b₀ * η / Real.sqrt (η ^ 2 - d₀ ^ 2)) ^ 2 := by
    dsimp only [M]; rw [lastIteratePulse_def]
    change b₀ ^ 2 + (b₀ * d₀ / Real.sqrt (η ^ 2 - d₀ ^ 2)) ^ 2 = _
    field_simp [hs_pos.ne']; rw [Real.sq_sqrt hsub.le]; ring
  rw [hbM, Real.sqrt_sq (by positivity)]; dsimp only [M]; rw [lastIteratePulse_def]
  change η * (b₀ * d₀ / Real.sqrt (η ^ 2 - d₀ ^ 2)) / (b₀ * η / Real.sqrt (η ^ 2 - d₀ ^ 2)) = d₀
  field_simp [hb₀.ne', hη.ne', hs_pos.ne']

/-- Positivity of `lastIterateProbConst` for positive parameters. -/
theorem lastIterateProbConst_pos {σ b₀ η D : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η)
    (hD : 0 < D) : 0 < lastIterateProbConst σ b₀ η D := by
  have hM := lastIteratePulse_pos hb₀ hη hD
  exact lt_min (by norm_num) (div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))))

/-- Upper bound `lastIterateProbConst σ b₀ η D ≤ 1 / 4`. -/
theorem lastIterateProbConst_le_quarter (σ b₀ η D : ℝ) :
    lastIterateProbConst σ b₀ η D ≤ 1 / 4 := min_le_left _ _

/-- Moment-generating upper bound on `lastIterateProbConst`. -/
theorem lastIterateProbConst_le_mgf (σ b₀ η D : ℝ) : lastIterateProbConst σ b₀ η D ≤
    (Real.exp 1 - 1) / (Real.exp (lastIteratePulse b₀ η D ^ 2 / σ ^ 2) - 1) := min_le_right _ _

/-- Positivity of `lastIterateDoubleLogConst` for positive parameters. -/
theorem lastIterateDoubleLogConst_pos {L σ b₀ η D : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (hb₀ : 0 < b₀) (hη : 0 < η) (hD : 0 < D) : 0 < lastIterateDoubleLogConst L σ b₀ η D := by
  have := lastIterateCurvature_pos hL hb₀ hη; have := lastIterateRadius_pos hD hη
  have := lastIterateProbConst_pos hσ hb₀ hη hD; rw [lastIterateDoubleLogConst_def]; positivity

private lemma hasLipschitzGrad_half_mul_norm_sq_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    TauCeti.HasLipschitzGrad ℓ (fun x : E ↦ (ℓ / 2) * ‖x‖ ^ 2) (fun x : E ↦ ℓ • x) := by
  refine ⟨hℓ, fun x ↦ ?_, fun x y ↦ by rw [← smul_sub, norm_smul, Real.norm_of_nonneg hℓ]⟩
  have hm := ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt x).const_mul ℓ
  have hfun : (fun z : E ↦ ℓ * (‖z‖ ^ 2 / 2)) = fun z ↦ (ℓ / 2) * ‖z‖ ^ 2 := by ext z; ring
  have hder : ℓ • innerSL ℝ (id x) = innerSL ℝ (ℓ • x) := by ext w; simp
  rwa [hfun, hder] at hm

/-- Strong convexity of `lastIterateObj L b₀ η` with modulus `lastIterateCurvature L b₀ η`. -/
theorem strongConvexOn_lastIterateObj (L b₀ η : ℝ) :
    StrongConvexOn Set.univ (lastIterateCurvature L b₀ η) (lastIterateObj L b₀ η) := by
  rw [show lastIterateObj L b₀ η = fun x : ℝ ↦ (lastIterateCurvature L b₀ η / 2) * ‖x‖ ^ 2 from
    funext fun x ↦ by simp [lastIterateObj_def, Real.norm_eq_abs, sq_abs]]
  exact TauCeti.strongConvexOn_half_mul_norm_sq _

/-- Convexity of `lastIterateObj L b₀ η` on `Set.univ`. -/
theorem convexOn_lastIterateObj {L b₀ η : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀) (hη : 0 < η) :
    ConvexOn ℝ Set.univ (lastIterateObj L b₀ η) :=
  ((strongConvexOn_lastIterateObj L b₀ η).strictConvexOn
    (lastIterateCurvature_pos hL hb₀ hη)).convexOn

/-- `L`-smoothness of `lastIterateObj L b₀ η` with derivative `lastIterateGrad L b₀ η`. -/
theorem hasLipschitzGrad_lastIterateObj {L b₀ η : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀) (hη : 0 < η) :
    TauCeti.HasLipschitzGrad L (lastIterateObj L b₀ η) (lastIterateGrad L b₀ η) := by
  rw [show lastIterateObj L b₀ η = fun x : ℝ ↦ (lastIterateCurvature L b₀ η / 2) * ‖x‖ ^ 2 from
      funext fun x ↦ by simp [lastIterateObj_def, Real.norm_eq_abs, sq_abs],
    show lastIterateGrad L b₀ η = fun x : ℝ ↦ lastIterateCurvature L b₀ η • x from
      funext fun x ↦ by simp [lastIterateGrad_def, smul_eq_mul]]
  exact (hasLipschitzGrad_half_mul_norm_sq_local
    (lastIterateCurvature_pos hL hb₀ hη).le).mono (lastIterateCurvature_le_left L b₀ η)

/-- Global minimality of `0` for `lastIterateObj L b₀ η`. -/
theorem isMinOn_lastIterateObj {L b₀ η : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀) (hη : 0 < η) :
    IsMinOn (lastIterateObj L b₀ η) Set.univ 0 := fun x _ ↦ by
  change lastIterateObj L b₀ η 0 ≤ lastIterateObj L b₀ η x
  rw [lastIterateObj_def, lastIterateObj_def, zero_pow two_ne_zero, mul_zero]
  exact mul_nonneg (div_nonneg (lastIterateCurvature_pos hL hb₀ hη).le zero_le_two) (sq_nonneg x)

/-- Strong convexity of `lastIterateObjLift L b₀ η` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem strongConvexOn_lastIterateObjLift (L b₀ η : ℝ) :
    StrongConvexOn Set.univ (lastIterateCurvature L b₀ η) (lastIterateObjLift L b₀ η) := by
  rw [show lastIterateObjLift L b₀ η =
      fun v : EuclideanSpace ℝ (Fin 1) ↦ (lastIterateCurvature L b₀ η / 2) * ‖v‖ ^ 2 from
    funext fun v ↦ by simp [lastIterateObjLift_def, lastIterateObj_def, PiLp.norm_sq_eq_of_L2]]
  exact TauCeti.strongConvexOn_half_mul_norm_sq _

/-- Convexity of `lastIterateObjLift L b₀ η` on `Set.univ`. -/
theorem convexOn_lastIterateObjLift {L b₀ η : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀) (hη : 0 < η) :
    ConvexOn ℝ Set.univ (lastIterateObjLift L b₀ η) :=
  ((strongConvexOn_lastIterateObjLift L b₀ η).strictConvexOn
    (lastIterateCurvature_pos hL hb₀ hη)).convexOn

/-- `L`-smoothness of `lastIterateObjLift L b₀ η` with gradient `lastIterateGradLift L b₀ η`. -/
theorem hasLipschitzGrad_lastIterateObjLift {L b₀ η : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀)
    (hη : 0 < η) :
    TauCeti.HasLipschitzGrad L (lastIterateObjLift L b₀ η) (lastIterateGradLift L b₀ η) := by
  rw [show lastIterateObjLift L b₀ η =
      fun v : EuclideanSpace ℝ (Fin 1) ↦ (lastIterateCurvature L b₀ η / 2) * ‖v‖ ^ 2 from
      funext fun v ↦ by simp [lastIterateObjLift_def, lastIterateObj_def, PiLp.norm_sq_eq_of_L2],
    show lastIterateGradLift L b₀ η =
      fun v : EuclideanSpace ℝ (Fin 1) ↦ lastIterateCurvature L b₀ η • v from
      funext fun v ↦ by
        ext i; fin_cases i; simp [lastIterateGradLift_def, lastIterateGrad_def, smul_eq_mul]]
  exact (hasLipschitzGrad_half_mul_norm_sq_local
    (lastIterateCurvature_pos hL hb₀ hη).le).mono (lastIterateCurvature_le_left L b₀ η)

/-- Global minimality of `0` for `lastIterateObjLift L b₀ η`. -/
theorem isMinOn_lastIterateObjLift {L b₀ η : ℝ} (hL : 0 < L) (hb₀ : 0 < b₀) (hη : 0 < η) :
    IsMinOn (lastIterateObjLift L b₀ η) Set.univ 0 := fun v _ ↦ by
  change lastIterateObjLift L b₀ η 0 ≤ lastIterateObjLift L b₀ η v
  rw [lastIterateObjLift_def, lastIterateObjLift_def, PiLp.zero_apply, lastIterateObj_def,
    lastIterateObj_def, zero_pow two_ne_zero, mul_zero]
  exact mul_nonneg (div_nonneg (lastIterateCurvature_pos hL hb₀ hη).le zero_le_two)
    (sq_nonneg (v 0))

end FixedData

/-! ### Elementary series, product, and schedule inequalities -/

section Helpers

/-- Finite reciprocal-square partial sum bound `∑ j < n, 1 / (j + 1) ^ 2 < 2`. -/
theorem sum_inv_sq_succ_lt_two (n : ℕ) :
    ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2 < 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have hsplit : ∑ j ∈ Finset.range (m + 1), (1 / ((j : ℝ) + 1) ^ 2) =
        1 + ∑ j ∈ Finset.Ico 1 (m + 1), 1 / ((j : ℝ) + 1) ^ 2 := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]; norm_num
    have hbound : ∀ j ∈ Finset.Ico 1 (m + 1),
        1 / ((j : ℝ) + 1) ^ 2 ≤ 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) := fun j hj ↦ by
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Ico.mp hj).1
      have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      rw [div_sub_div _ _ hj_pos.ne' hj1_pos.ne', one_mul, mul_one,
        show (j : ℝ) + 1 - (j : ℝ) = 1 by ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have htelesc : ∀ k : ℕ, ∑ j ∈ Finset.Ico 1 (k + 1),
        (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) = 1 - 1 / ((k : ℝ) + 1) := fun k ↦ by
      induction k with
      | zero => simp
      | succ r ih => rw [Finset.sum_Ico_succ_top (Nat.le_add_left 1 r), ih]; push_cast; ring
    have hle := (Finset.sum_le_sum hbound).trans_eq (htelesc m)
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith

/-- Union-bound lower estimate `1 - ∑ j ∈ s, a j ≤ ∏ j ∈ s, (1 - a j)` for `a j ∈ [0, 1]`. -/
theorem one_sub_sum_le_prod (a : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (s : Finset ℕ) : 1 - ∑ j ∈ s, a j ≤ ∏ j ∈ s, (1 - a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.prod_insert hjs]
    have hmul := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (ha1 j))
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i _ ↦ ha0 i
    nlinarith [mul_nonneg (ha0 j) hsum_nn]

/-- Strict monotonicity of the doubly-exponential pulse schedule `doubleLogPulseTime`. -/
theorem strictMono_doubleLogPulseTime : StrictMono doubleLogPulseTime := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have he1 : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have harg : Real.exp (n : ℝ) + 1 ≤ Real.exp ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_succ, Real.exp_add]; nlinarith [Real.one_le_exp (Nat.cast_nonneg n)]
  have h1 : Real.exp 1 * Real.exp (Real.exp (n : ℝ)) ≤
      Real.exp (Real.exp ((n + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add, add_comm 1]; exact Real.exp_le_exp.mpr harg
  have h2 : 2 < Real.exp (Real.exp (n : ℝ)) :=
    he1.trans_le (Real.exp_le_exp.mpr (Real.one_le_exp (Nat.cast_nonneg n)))
  have hceil_lt : (doubleLogPulseTime n : ℝ) < Real.exp (Real.exp (n : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hle_ceil : Real.exp (Real.exp ((n + 1 : ℕ) : ℝ)) ≤ (doubleLogPulseTime (n + 1) : ℝ) :=
    Nat.le_ceil _
  have hlt_cast : ((doubleLogPulseTime n + 1 : ℕ) : ℝ) < (doubleLogPulseTime (n + 1) : ℝ) := by
    push_cast; nlinarith
  exact Nat.lt_of_succ_le (Nat.cast_le.mp hlt_cast.le)

/-- Lower bound `4 ≤ doubleLogSchedule n` for all `n : ℕ`. -/
theorem four_le_doubleLogSchedule (n : ℕ) : 4 ≤ doubleLogSchedule n := by
  have he1 : (2 : ℝ) < Real.exp (Real.exp ((0 : ℕ) : ℝ)) := by
    simpa using lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlt : (2 : ℝ) < (doubleLogPulseTime 0 : ℝ) := he1.trans_le (Nat.le_ceil _)
  have h0 : 3 ≤ doubleLogPulseTime 0 := by
    have : (2 : ℕ) < doubleLogPulseTime 0 := by exact_mod_cast hlt
    omega
  have hmono := strictMono_doubleLogPulseTime.monotone (Nat.zero_le n)
  rw [doubleLogSchedule_def]; change doubleLogPulseTime n + 1 ≥ 4; omega

/-- Doubly-logarithmic growth bound `n + 1 < 1 + log (log (doubleLogSchedule n))`. -/
theorem nat_add_one_lt_one_add_log_log_doubleLogSchedule (n : ℕ) :
    (n : ℝ) + 1 < 1 + Real.log (Real.log (doubleLogSchedule n : ℝ)) := by
  have hlt_T : Real.exp (Real.exp (n : ℝ)) < (doubleLogSchedule n : ℝ) := by
    rw [doubleLogSchedule_def, doubleLogPulseTime_def]; push_cast
    linarith [Nat.le_ceil (Real.exp (Real.exp (n : ℝ)))]
  have hlog1 : Real.exp (n : ℝ) < Real.log (doubleLogSchedule n : ℝ) := by
    rw [← Real.log_exp (Real.exp (n : ℝ))]; exact Real.log_lt_log (Real.exp_pos _) hlt_T
  have hlog2 : (n : ℝ) < Real.log (Real.log (doubleLogSchedule n : ℝ)) := by
    rw [← Real.log_exp (n : ℝ)]; exact Real.log_lt_log (Real.exp_pos _) hlog1
  linarith

end Helpers

/-! ### Product probability space on `ℕ → Fin 3` and conditional expectations -/

section ProbabilitySpace

/-- Three-point Rademacher-with-zero sign map `0 ↦ 0`, `1 ↦ 1`, `2 ↦ -1`. -/
def pulseSign : Fin 3 → ℝ | 0 => 0 | 1 => 1 | 2 => -1

/-- Value of `pulseSign` at `0`. -/
@[simp] theorem pulseSign_zero : pulseSign 0 = 0 := by unfold pulseSign; rfl

/-- Value of `pulseSign` at `1`. -/
@[simp] theorem pulseSign_one : pulseSign 1 = 1 := by unfold pulseSign; rfl

/-- Value of `pulseSign` at `2`. -/
@[simp] theorem pulseSign_two : pulseSign 2 = -1 := by unfold pulseSign; rfl

/-- Absolute bound `|pulseSign a| ≤ 1`. -/
theorem abs_pulseSign_le_one (a : Fin 3) : |pulseSign a| ≤ 1 := by
  fin_cases a <;> norm_num [pulseSign]

/-- On nonzero symbols `a ≠ 0`, `pulseSign a ^ 2 = 1`. -/
theorem pulseSign_sq_eq_one_of_ne_zero {a : Fin 3} (ha : a ≠ 0) : pulseSign a ^ 2 = 1 := by
  fin_cases a <;> simp_all [pulseSign]

/-- Characterization `pulseSign a = 0 ↔ a = 0`. -/
theorem pulseSign_eq_zero_iff (a : Fin 3) : pulseSign a = 0 ↔ a = 0 := by
  fin_cases a <;> simp [pulseSign]

/-- Symmetric three-point coordinate measure `(1 - p) δ₀ + (p / 2) δ₁ + (p / 2) δ₂` on `Fin 3`. -/
def coordMeasure (p : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 +
    ENNReal.ofReal (p / 2) • Measure.dirac 1 + ENNReal.ofReal (p / 2) • Measure.dirac 2

/-- `coordMeasure p` is a probability measure whenever `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_coordMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (coordMeasure p) where
  measure_univ := by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1; have hp2 : 0 ≤ p / 2 := div_nonneg hp0 zero_le_two
    simp only [coordMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add h1p hp2, ← ENNReal.ofReal_add (add_nonneg h1p hp2) hp2,
      show 1 - p + p / 2 + p / 2 = 1 by ring, ENNReal.ofReal_one]

/-- Expectation formula under `coordMeasure p`. -/
theorem integral_coordMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : Fin 3 → ℝ) :
    ∫ a, φ a ∂(coordMeasure p) = (1 - p) * φ 0 + (p / 2) * φ 1 + (p / 2) * φ 2 := by
  have hi0 : Integrable φ (ENNReal.ofReal (1 - p) • Measure.dirac (0 : Fin 3)) :=
    Integrable.of_finite.smul_measure (by simp)
  have hi1 : Integrable φ (ENNReal.ofReal (p / 2) • Measure.dirac (1 : Fin 3)) :=
    Integrable.of_finite.smul_measure (by simp)
  have hi2 : Integrable φ (ENNReal.ofReal (p / 2) • Measure.dirac (2 : Fin 3)) :=
    Integrable.of_finite.smul_measure (by simp)
  rw [coordMeasure, integral_add_measure (hi0.add_measure hi1) hi2,
    integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    ENNReal.toReal_ofReal (div_nonneg hp0 zero_le_two)]

/-- Mass of `{0}` under `coordMeasure p`. -/
theorem coordMeasure_apply_zero (p : ℝ) : coordMeasure p {0} = ENNReal.ofReal (1 - p) := by
  have h01 : (1 : Fin 3) ∉ ({0} : Set (Fin 3)) := by decide
  have h02 : (2 : Fin 3) ∉ ({0} : Set (Fin 3)) := by decide
  simp [coordMeasure, h01, h02]

/-- Mass of `{0}ᶜ` under `coordMeasure p` for `0 ≤ p`. -/
theorem coordMeasure_apply_ne_zero {p : ℝ} (hp0 : 0 ≤ p) :
    coordMeasure p ({0}ᶜ) = ENNReal.ofReal p := by
  have h00 : (0 : Fin 3) ∉ ({0}ᶜ : Set (Fin 3)) := by decide
  have h01 : (1 : Fin 3) ∈ ({0}ᶜ : Set (Fin 3)) := by decide
  have h02 : (2 : Fin 3) ∈ ({0}ᶜ : Set (Fin 3)) := by decide
  have hp2 : 0 ≤ p / 2 := div_nonneg hp0 zero_le_two
  have hsimp : coordMeasure p ({0}ᶜ) = ENNReal.ofReal (p / 2) + ENNReal.ofReal (p / 2) := by
    simp [coordMeasure, h00, h01, h02]
  rw [hsimp, ← ENNReal.ofReal_add hp2 hp2, add_halves]

/-- Schedule-induced pulse probability `p_t = ∑ n ≤ t, 1_{τ n = t} q / (n + 1) ^ 2`. -/
def schedProb (τ : ℕ → ℕ) (q : ℝ) (t : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (t + 1), if τ n = t then q / ((n : ℝ) + 1) ^ 2 else 0

/-- Definitional expansion of `schedProb`. -/
theorem schedProb_def (τ : ℕ → ℕ) (q : ℝ) (t : ℕ) : schedProb τ q t =
    ∑ n ∈ Finset.range (t + 1), if τ n = t then q / ((n : ℝ) + 1) ^ 2 else 0 := by
  unfold schedProb; rfl

/-- Evaluation of `schedProb` at a scheduled time `τ n` when `τ` is strictly increasing. -/
theorem schedProb_eq_at_schedule {τ : ℕ → ℕ} (hτ : StrictMono τ) (q : ℝ) (n : ℕ) :
    schedProb τ q (τ n) = q / ((n : ℝ) + 1) ^ 2 := by
  rw [schedProb_def, Finset.sum_eq_single n]
  · simp
  · intro m _ hmn; simp [hτ.injective.ne hmn]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hτ.id_le n))) hn

/-- Vanishing of `schedProb` outside the range of `τ`. -/
theorem schedProb_eq_zero_of_notMem {τ : ℕ → ℕ} (q : ℝ) {t : ℕ}
    (ht : ∀ n, τ n ≠ t) : schedProb τ q t = 0 := by
  rw [schedProb_def, Finset.sum_eq_zero]; intro n _; simp [ht n]

/-- Nonnegativity of `schedProb` for `0 ≤ q`. -/
theorem schedProb_nonneg {τ : ℕ → ℕ} {q : ℝ} (hq : 0 ≤ q) (t : ℕ) :
    0 ≤ schedProb τ q t := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Upper bound `schedProb τ q t ≤ 1 / 4` for `0 ≤ q ≤ 1 / 4` and strictly increasing `τ`. -/
theorem schedProb_le {τ : ℕ → ℕ} (hτ : StrictMono τ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1 / 4) (t : ℕ) : schedProb τ q t ≤ 1 / 4 := by
  by_cases h : ∃ n, τ n = t
  · rcases h with ⟨n, rfl⟩; rw [schedProb_eq_at_schedule hτ]
    have hden : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n by positivity]
      nlinarith
    exact (div_le_self hq0 hden).trans hq1
  · push Not at h; rw [schedProb_eq_zero_of_notMem q h]; norm_num

/-- Product sample space `ℕ → Fin 3` for the infinite-horizon pulse process. -/
abbrev SpikeΩ : Type := ℕ → Fin 3

/-- Coordinate `σ`-algebra generated by `ω ↦ ω s` on `SpikeΩ`. -/
abbrev coordMeasSpace (s : ℕ) : MeasurableSpace SpikeΩ :=
  MeasurableSpace.comap (fun ω : SpikeΩ ↦ ω s) inferInstance

/-- Sub-`σ`-algebra inclusion `coordMeasSpace s ≤ inferInstance`. -/
theorem coordMeasSpace_le (s : ℕ) :
    coordMeasSpace s ≤ (inferInstance : MeasurableSpace SpikeΩ) := (measurable_pi_apply s).comap_le

/-- Natural coordinate filtration on `SpikeΩ`: `⊥` at `0` and `σ(ω 0, ..., ω t)` at `t + 1`. -/
def coordFiltration : Filtration ℕ (inferInstance : MeasurableSpace SpikeΩ) where
  seq | 0 => ⊥ | t + 1 => ⨆ s ∈ Finset.range (t + 1), coordMeasSpace s
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i' => cases j with | zero => omega | succ j' =>
      exact iSup₂_mono' fun s hs ↦ ⟨s, Finset.mem_range.mpr (by rw [Finset.mem_range] at hs; omega),
        le_rfl⟩
  le' n := by
    cases n with
    | zero => exact bot_le
    | succ t => exact iSup₂_le fun s _ ↦ coordMeasSpace_le s

/-- Independence of coordinate `t` from `coordFiltration t` under `Measure.infinitePi ν`. -/
theorem indep_coord_coordFiltration {ν : ℕ → Measure (Fin 3)}
    [∀ t, IsProbabilityMeasure (ν t)] (t : ℕ) :
    Indep (coordMeasSpace t) (coordFiltration t) (Measure.infinitePi ν) := by
  cases t with
  | zero => exact indep_bot_right (coordMeasSpace 0)
  | succ k =>
    have hi := iIndepFun_infinitePi (P := ν) (X := fun _ a ↦ a) (fun _ ↦ measurable_id)
    have hind := indep_iSup_of_disjoint coordMeasSpace_le hi
      (Set.disjoint_singleton_left.mpr (by simp : (k + 1) ∉ (Finset.range (k + 1) : Set ℕ)))
    have hl : (⨆ s ∈ ({k + 1} : Set ℕ), coordMeasSpace s) = coordMeasSpace (k + 1) :=
      le_antisymm (iSup₂_le fun s hs ↦ by rw [Set.mem_singleton_iff.mp hs])
        (le_iSup₂ (f := fun s _ ↦ coordMeasSpace s) (k + 1) (Set.mem_singleton (k + 1)))
    rwa [hl] at hind

/-- Measurability of coordinate `s` with respect to `coordFiltration t` whenever `s < t`. -/
theorem measurable_coord_coordFiltration {s t : ℕ} (hst : s < t) :
    Measurable[coordFiltration t] (fun ω : SpikeΩ ↦ ω s) := by
  cases t with
  | zero => omega
  | succ k =>
    exact measurable_iff_comap_le.mpr
      (le_iSup₂ (f := fun j _ ↦ coordMeasSpace j) s (Finset.mem_range.mpr hst))

/-- Conditional expectation factorization for bounded `coordFiltration t`-measurable factors
multiplied by functions of coordinate `t`. -/
theorem condExp_mul_eval_coordFiltration {ν : ℕ → Measure (Fin 3)}
    [∀ s, IsProbabilityMeasure (ν s)] (t : ℕ) {f : SpikeΩ → ℝ} {C : ℝ}
    (hf_sm : StronglyMeasurable[coordFiltration t] f) (hf_bdd : ∀ ω, |f ω| ≤ C)
    (h : Fin 3 → ℝ) :
    (Measure.infinitePi ν)[fun ω ↦ f ω * h (ω t) | coordFiltration t] =ᵐ[Measure.infinitePi ν]
      fun ω ↦ f ω * ∫ a : Fin 3, h a ∂(ν t) := by
  set P := Measure.infinitePi ν
  have hh_meas_fin : Measurable h := Measurable.of_discrete
  have hh_sm_coord : StronglyMeasurable[coordMeasSpace t] (fun ω : SpikeΩ ↦ h (ω t)) :=
    (hh_meas_fin.comp (comap_measurable (fun ω : SpikeΩ ↦ ω t))).stronglyMeasurable
  have hh_meas : Measurable (fun ω : SpikeΩ ↦ h (ω t)) := hh_meas_fin.comp (measurable_pi_apply t)
  have hB : ∀ a : Fin 3, |h a| ≤ ∑ b : Fin 3, |h b| := fun a ↦
    Finset.single_le_sum (fun b _ ↦ abs_nonneg (h b)) (Finset.mem_univ a)
  have hh_int : Integrable (fun ω : SpikeΩ ↦ h (ω t)) P :=
    (integrable_const (∑ b : Fin 3, |h b|)).mono' hh_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hB (ω t)))
  have hprod_int : Integrable (fun ω ↦ f ω * h (ω t)) P :=
    (integrable_const (max C 0 * ∑ b : Fin 3, |h b|)).mono'
      ((hf_sm.mono (coordFiltration.le t)).aestronglyMeasurable.mul hh_meas.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hf_bdd ω).trans (le_max_left _ _)) (hB (ω t)) (abs_nonneg _)
          (le_max_right _ _))
  have hpull := condExp_mul_of_stronglyMeasurable_left hf_sm hprod_int hh_int
  have hind := condExp_indep_eq (coordMeasSpace_le t) (coordFiltration.le t) hh_sm_coord
    (indep_coord_coordFiltration (ν := ν) t)
  have hint_eq : ∫ ω, h (ω t) ∂P = ∫ a : Fin 3, h a ∂(ν t) := by
    rw [← (measurePreserving_eval_infinitePi ν t).map_eq,
      integral_map (measurable_pi_apply t).aemeasurable hh_meas_fin.aestronglyMeasurable]
  filter_upwards [hpull, hind] with ω hp hi
  change P[f * fun ω' ↦ h (ω' t) | coordFiltration t] ω = f ω * ∫ a : Fin 3, h a ∂(ν t)
  rw [hp, Pi.mul_apply, hi, hint_eq]

/-- Time-`t` marginal law on `Fin 3` induced by schedule `τ`. -/
def spikeCoordLaw (σ b₀ η D : ℝ) (τ : ℕ → ℕ) (t : ℕ) : Measure (Fin 3) :=
  coordMeasure (schedProb τ (lastIterateProbConst σ b₀ η D) t)

/-- Definitional expansion of `spikeCoordLaw`. -/
theorem spikeCoordLaw_def (σ b₀ η D : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    spikeCoordLaw σ b₀ η D τ t = coordMeasure (schedProb τ (lastIterateProbConst σ b₀ η D) t) := by
  unfold spikeCoordLaw; rfl

/-- `spikeCoordLaw σ b₀ η D τ t` is a probability measure for strictly increasing `τ`. -/
theorem isProbabilityMeasure_spikeCoordLaw {σ b₀ η D : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀)
    (hη : 0 < η) (hD : 0 < D) {τ : ℕ → ℕ} (hτ : StrictMono τ) (t : ℕ) :
    IsProbabilityMeasure (spikeCoordLaw σ b₀ η D τ t) :=
  have hq0 := lastIterateProbConst_pos hσ hb₀ hη hD
  isProbabilityMeasure_coordMeasure (schedProb_nonneg hq0.le t)
    ((schedProb_le hτ hq0.le (lastIterateProbConst_le_quarter σ b₀ η D) t).trans (by norm_num))

/-- Infinite-product probability measure on `SpikeΩ` induced by schedule `τ`. -/
def spikeProb (σ b₀ η D : ℝ) (τ : ℕ → ℕ) : Measure SpikeΩ :=
  Measure.infinitePi (spikeCoordLaw σ b₀ η D τ)

/-- Definitional expansion of `spikeProb`. -/
theorem spikeProb_def (σ b₀ η D : ℝ) (τ : ℕ → ℕ) :
    spikeProb σ b₀ η D τ = Measure.infinitePi (spikeCoordLaw σ b₀ η D τ) := by
  unfold spikeProb; rfl

/-- `spikeProb σ b₀ η D τ` is a probability measure for strictly increasing `τ`. -/
theorem isProbabilityMeasure_spikeProb {σ b₀ η D : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀)
    (hη : 0 < η) (hD : 0 < D) {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    IsProbabilityMeasure (spikeProb σ b₀ η D τ) := by
  have hinst : ∀ t, IsProbabilityMeasure (spikeCoordLaw σ b₀ η D τ t) :=
    isProbabilityMeasure_spikeCoordLaw hσ hb₀ hη hD hτ
  rw [spikeProb_def]; infer_instance

end ProbabilitySpace

end Papers.arxiv_2609_32729

end
