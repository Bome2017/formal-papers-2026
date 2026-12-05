module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicoleta Dumitru, Laurentiu Leustean,
   "Quantitative asymptotic regularity and $T$-asymptotic regularity for the inexact generalized
   Halpern iteration", arXiv:2603.17105v2, https://arxiv.org/abs/2603.17105v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuantitativeRates.Basic
public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Tactic.Positivity

/-!
# Inexact Generalized Halpern Iteration: Schemes, Regularity, and Bounds

This module formalizes the iterative schemes, regularity predicates, parameter admissibility,
nonexpansive/contraction operator bridges, and fixed-point bounding sequences for the inexact
generalized Halpern iteration
$$x_{n+1} = \delta_n f(x_n) + \alpha_n x_n + \beta_n T x_n + r_n$$
from Sections 1 and 3 of Dumitru and Leu\c{s}tean (`arXiv:2603.17105v2`, updated `2026-07-15`).
It reuses `IsAsymptoticallyRegular`, `IsRateOfAsymptoticRegularity`, and
`MonotoneOperator.halpernIter` directly from `PaperLib`.

## Main declarations

* `Papers.arxiv_2603_17105.inexactGenHalpern`,
  `Papers.arxiv_2603_17105.kanzowShehuIter`,
  `Papers.arxiv_2603_17105.genHalpernIter`,
  `Papers.arxiv_2603_17105.samIter`: the inexact generalized Halpern iteration and its
  Kanzow--Shehu, exact generalized Halpern, and SAM specializations, plus reduction identities
  connecting `MonotoneOperator.halpernIter`.
* `Papers.arxiv_2603_17105.IsTAsymptoticallyRegular`,
  `Papers.arxiv_2603_17105.isAsymptoticallyRegular_iff_tendsto_norm_sub`,
  `Papers.arxiv_2603_17105.isRateOfAsymptoticRegularity_iff_norm_sub`,
  `isRateOfConvergence_norm_apply_sub_iff`: qualitative and quantitative bridges between `Basic`
  quantitative rate predicates and normed-space residuals.
* `Papers.arxiv_2603_17105.IsHalpernParam`,
  `Papers.arxiv_2603_17105.norm_apply_sub_apply_le_of_lipschitzWith_one`,
  `Papers.arxiv_2603_17105.norm_apply_sub_fixedPt_le`,
  `Papers.arxiv_2603_17105.isRhoContraction_of_contractingWith`,
  `Papers.arxiv_2603_17105.contractingWith_of_norm_sub_le`.
* `Papers.arxiv_2603_17105.halpernBoundZero`,
  `Papers.arxiv_2603_17105.halpernBoundSeq`,
  `Papers.arxiv_2603_17105.halpernConst`: initial bound $K_p^0$, recursive bound $K_p^n$, and
  uniform constant $K_p = \lceil (2 + M_{\alpha,\beta,\delta}) K_p^0 \rceil + M_r + 1$.

## Source correspondence

Corresponds to `Dumitru+Leustean-main.tex`, Section 1 (Equations (1)–(2)) and Section 3
(Equations (5), (8)).
-/

public section

namespace Papers.arxiv_2603_17105

open scoped BigOperators Topology

/-! ### 1. Iterative Schemes -/

section Iterations

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The inexact generalized Halpern iteration starting at `x₀ : X`:
`x (n + 1) = δ n • f (x n) + α n • x n + β n • T (x n) + r n`. -/
@[expose]
def inexactGenHalpern (T f : X → X) (α β δ : ℕ → ℝ) (r : ℕ → X) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 =>
    δ n • f (inexactGenHalpern T f α β δ r x₀ n) +
      α n • inexactGenHalpern T f α β δ r x₀ n +
      β n • T (inexactGenHalpern T f α β δ r x₀ n) + r n

/-- Definitional recurrence for `inexactGenHalpern`. -/
theorem inexactGenHalpern_def (T f : X → X) (α β δ : ℕ → ℝ) (r : ℕ → X) (x₀ : X) :
    ∀ n : ℕ, inexactGenHalpern T f α β δ r x₀ n =
      match n with
      | 0 => x₀
      | m + 1 =>
        δ m • f (inexactGenHalpern T f α β δ r x₀ m) +
          α m • inexactGenHalpern T f α β δ r x₀ m +
          β m • T (inexactGenHalpern T f α β δ r x₀ m) + r m
  | 0 => rfl
  | _ + 1 => rfl

/-- Base case `inexactGenHalpern T f α β δ r x₀ 0 = x₀`. -/
@[simp, grind =]
theorem inexactGenHalpern_zero (T f : X → X) (α β δ : ℕ → ℝ) (r : ℕ → X) (x₀ : X) :
    inexactGenHalpern T f α β δ r x₀ 0 = x₀ :=
  rfl

/-- Step recurrence for `inexactGenHalpern`. -/
@[simp, grind =]
theorem inexactGenHalpern_succ (T f : X → X) (α β δ : ℕ → ℝ) (r : ℕ → X) (x₀ : X) (n : ℕ) :
    inexactGenHalpern T f α β δ r x₀ (n + 1) =
      δ n • f (inexactGenHalpern T f α β δ r x₀ n) +
        α n • inexactGenHalpern T f α β δ r x₀ n +
        β n • T (inexactGenHalpern T f α β δ r x₀ n) + r n :=
  rfl

/-- The Kanzow--Shehu iteration (`\eqref{KanShe-iteration}`) starting at `x₀ : X` with anchor
`u : X`: `x (n + 1) = δ n • u + α n • x n + β n • T (x n) + r n`. -/
@[expose]
def kanzowShehuIter (T : X → X) (u : X) (α β δ : ℕ → ℝ) (r : ℕ → X) (x₀ : X) : ℕ → X :=
  inexactGenHalpern T (fun _ ↦ u) α β δ r x₀

/-- Definitional expansion of `kanzowShehuIter`. -/
theorem kanzowShehuIter_def (T : X → X) (u : X) (α β δ : ℕ → ℝ) (r : ℕ → X) (x₀ : X) :
    kanzowShehuIter T u α β δ r x₀ = inexactGenHalpern T (fun _ ↦ u) α β δ r x₀ :=
  rfl

/-- Pointwise realization of `kanzowShehuIter` as `inexactGenHalpern` with constant map `u`. -/
theorem kanzowShehuIter_eq_inexactGenHalpern (T : X → X) (u : X) (α β δ : ℕ → ℝ) (r : ℕ → X)
    (x₀ : X) (n : ℕ) :
    kanzowShehuIter T u α β δ r x₀ n = inexactGenHalpern T (fun _ ↦ u) α β δ r x₀ n :=
  rfl

/-- Base case `kanzowShehuIter T u α β δ r x₀ 0 = x₀`. -/
@[simp, grind =]
theorem kanzowShehuIter_zero (T : X → X) (u : X) (α β δ : ℕ → ℝ) (r : ℕ → X) (x₀ : X) :
    kanzowShehuIter T u α β δ r x₀ 0 = x₀ :=
  rfl

/-- Step recurrence for `kanzowShehuIter`. -/
@[simp, grind =]
theorem kanzowShehuIter_succ (T : X → X) (u : X) (α β δ : ℕ → ℝ) (r : ℕ → X) (x₀ : X) (n : ℕ) :
    kanzowShehuIter T u α β δ r x₀ (n + 1) =
      δ n • u + α n • kanzowShehuIter T u α β δ r x₀ n +
        β n • T (kanzowShehuIter T u α β δ r x₀ n) + r n :=
  rfl

/-- The exact generalized Halpern iteration (`r = 0`) starting at `x₀ : X`:
`x (n + 1) = δ n • f (x n) + α n • x n + β n • T (x n)`. -/
@[expose]
def genHalpernIter (T f : X → X) (α β δ : ℕ → ℝ) (x₀ : X) : ℕ → X :=
  inexactGenHalpern T f α β δ (fun _ ↦ 0) x₀

/-- Definitional expansion of `genHalpernIter`. -/
theorem genHalpernIter_def (T f : X → X) (α β δ : ℕ → ℝ) (x₀ : X) :
    genHalpernIter T f α β δ x₀ = inexactGenHalpern T f α β δ (fun _ ↦ 0) x₀ :=
  rfl

/-- Pointwise realization of `genHalpernIter` as `inexactGenHalpern` with zero residuals. -/
theorem genHalpernIter_eq_inexactGenHalpern (T f : X → X) (α β δ : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    genHalpernIter T f α β δ x₀ n = inexactGenHalpern T f α β δ (fun _ ↦ 0) x₀ n :=
  rfl

/-- Base case `genHalpernIter T f α β δ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem genHalpernIter_zero (T f : X → X) (α β δ : ℕ → ℝ) (x₀ : X) :
    genHalpernIter T f α β δ x₀ 0 = x₀ :=
  rfl

/-- Step recurrence for `genHalpernIter`. -/
@[simp, grind =]
theorem genHalpernIter_succ (T f : X → X) (α β δ : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    genHalpernIter T f α β δ x₀ (n + 1) =
      δ n • f (genHalpernIter T f α β δ x₀ n) +
        α n • genHalpernIter T f α β δ x₀ n +
        β n • T (genHalpernIter T f α β δ x₀ n) := by
  rw [genHalpernIter_eq_inexactGenHalpern, inexactGenHalpern_succ, add_zero,
    ← genHalpernIter_eq_inexactGenHalpern]

/-- The sequential averaging method (SAM) starting at `x₀ : X`:
`x (n + 1) = δ n • f (x n) + (1 - δ n) • T (x n)`. -/
@[expose]
def samIter (T f : X → X) (δ : ℕ → ℝ) (x₀ : X) : ℕ → X :=
  inexactGenHalpern T f (fun _ ↦ 0) (fun n ↦ 1 - δ n) δ (fun _ ↦ 0) x₀

/-- Definitional expansion of `samIter`. -/
theorem samIter_def (T f : X → X) (δ : ℕ → ℝ) (x₀ : X) :
    samIter T f δ x₀ =
      inexactGenHalpern T f (fun _ ↦ 0) (fun n ↦ 1 - δ n) δ (fun _ ↦ 0) x₀ :=
  rfl

/-- Pointwise realization of `samIter` as `inexactGenHalpern`. -/
theorem samIter_eq_inexactGenHalpern (T f : X → X) (δ : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    samIter T f δ x₀ n =
      inexactGenHalpern T f (fun _ ↦ 0) (fun m ↦ 1 - δ m) δ (fun _ ↦ 0) x₀ n :=
  rfl

/-- Pointwise realization of `samIter` as `genHalpernIter`. -/
theorem samIter_eq_genHalpernIter (T f : X → X) (δ : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    samIter T f δ x₀ n = genHalpernIter T f (fun _ ↦ 0) (fun m ↦ 1 - δ m) δ x₀ n :=
  rfl

/-- Base case `samIter T f δ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem samIter_zero (T f : X → X) (δ : ℕ → ℝ) (x₀ : X) :
    samIter T f δ x₀ 0 = x₀ :=
  rfl

/-- Step recurrence for `samIter`. -/
@[simp, grind =]
theorem samIter_succ (T f : X → X) (δ : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    samIter T f δ x₀ (n + 1) =
      δ n • f (samIter T f δ x₀ n) + (1 - δ n) • T (samIter T f δ x₀ n) := by
  rw [samIter_eq_inexactGenHalpern, inexactGenHalpern_succ, zero_smul, add_zero, add_zero,
    ← samIter_eq_inexactGenHalpern]

/-- Classical Halpern iteration `MonotoneOperator.halpernIter` coincides with `samIter` for the
constant contraction `fun _ ↦ u`. -/
theorem halpernIter_eq_samIter (T : X → X) (u : X) (δ : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    MonotoneOperator.halpernIter T u δ x₀ n = samIter T (fun _ ↦ u) δ x₀ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [MonotoneOperator.halpernIter_succ, samIter_succ, ih]

/-- Classical Halpern iteration `MonotoneOperator.halpernIter` coincides with
`inexactGenHalpern`. -/
theorem halpernIter_eq_inexactGenHalpern (T : X → X) (u : X) (δ : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    MonotoneOperator.halpernIter T u δ x₀ n =
      inexactGenHalpern T (fun _ ↦ u) (fun _ ↦ 0) (fun m ↦ 1 - δ m) δ (fun _ ↦ 0) x₀ n :=
  halpernIter_eq_samIter T u δ x₀ n

/-- Classical Halpern iteration `MonotoneOperator.halpernIter` coincides with `kanzowShehuIter`. -/
theorem halpernIter_eq_kanzowShehuIter (T : X → X) (u : X) (δ : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    MonotoneOperator.halpernIter T u δ x₀ n =
      kanzowShehuIter T u (fun _ ↦ 0) (fun m ↦ 1 - δ m) δ (fun _ ↦ 0) x₀ n :=
  halpernIter_eq_samIter T u δ x₀ n

end Iterations

/-! ### 2. Asymptotic Regularity and Parameter Conditions -/

section AsymptoticRegularity

variable {X : Type*} [NormedAddCommGroup X]

/-- Equivalence between `IsAsymptoticallyRegular x` and
`‖x (n + 1) - x n‖ → 0` in a normed additive group. -/
theorem isAsymptoticallyRegular_iff_tendsto_norm_sub {x : ℕ → X} :
    IsAsymptoticallyRegular x ↔
      Filter.Tendsto (fun n ↦ ‖x (n + 1) - x n‖) Filter.atTop (𝓝 0) := by
  simp only [isAsymptoticallyRegular_iff, dist_eq_norm, norm_sub_rev]

/-- Equivalence between `IsRateOfAsymptoticRegularity x φ` and
`IsRateOfConvergence (fun n ↦ ‖x (n + 1) - x n‖) 0 φ`. -/
theorem isRateOfAsymptoticRegularity_iff_norm_sub {x : ℕ → X} {φ : ℕ → ℕ} :
    IsRateOfAsymptoticRegularity x φ ↔
      IsRateOfConvergence (fun n ↦ ‖x (n + 1) - x n‖) 0 φ := by
  simp only [isRateOfAsymptoticRegularity_iff, isRateOfConvergence_iff, dist_eq_norm, sub_zero,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_sub_rev]

/-- Qualitative `T`-asymptotic regularity of `x : ℕ → X` with respect to `T : X → X`:
`‖x n - T (x n)‖ → 0` as `n → ∞`. -/
@[expose]
def IsTAsymptoticallyRegular (T : X → X) (x : ℕ → X) : Prop :=
  Filter.Tendsto (fun n ↦ ‖x n - T (x n)‖) Filter.atTop (𝓝 0)

/-- Definitional expansion of `IsTAsymptoticallyRegular`. -/
theorem isTAsymptoticallyRegular_def (T : X → X) (x : ℕ → X) :
    IsTAsymptoticallyRegular T x =
      Filter.Tendsto (fun n ↦ ‖x n - T (x n)‖) Filter.atTop (𝓝 0) :=
  rfl

/-- Characterization of `IsTAsymptoticallyRegular`. -/
@[simp, grind =]
theorem isTAsymptoticallyRegular_iff {T : X → X} {x : ℕ → X} :
    IsTAsymptoticallyRegular T x ↔
      Filter.Tendsto (fun n ↦ ‖x n - T (x n)‖) Filter.atTop (𝓝 0) :=
  Iff.rfl

/-- Symmetry of the operator residual in `IsTAsymptoticallyRegular`. -/
theorem isTAsymptoticallyRegular_iff_sub_rev {T : X → X} {x : ℕ → X} :
    IsTAsymptoticallyRegular T x ↔
      Filter.Tendsto (fun n ↦ ‖T (x n) - x n‖) Filter.atTop (𝓝 0) := by
  simp only [isTAsymptoticallyRegular_iff, norm_sub_rev]

/-- Symmetry of quantitative convergence rates for `‖T (x n) - x n‖` and `‖x n - T (x n)‖`. -/
theorem isRateOfConvergence_norm_apply_sub_iff {T : X → X} {x : ℕ → X} {φ : ℕ → ℕ} :
    IsRateOfConvergence (fun n ↦ ‖T (x n) - x n‖) 0 φ ↔
      IsRateOfConvergence (fun n ↦ ‖x n - T (x n)‖) 0 φ := by
  simp only [isRateOfConvergence_iff, norm_sub_rev]

/-- Any quantitative rate of convergence `φ` of `fun n ↦ ‖x n - T (x n)‖` to `0` implies
qualitative `T`-asymptotic regularity of `x`. -/
theorem isTAsymptoticallyRegular_of_isRateOfConvergence {T : X → X} {x : ℕ → X} {φ : ℕ → ℕ}
    (h : IsRateOfConvergence (fun n ↦ ‖x n - T (x n)‖) 0 φ) :
    IsTAsymptoticallyRegular T x :=
  tendsto_of_isRateOfConvergence h

end AsymptoticRegularity

section ParametersAndOperators

/-- Standing admissibility condition on the parameter sequences `(α, β, δ)` of the inexact
generalized Halpern iteration: for all `n : ℕ`, `α n, β n, δ n ∈ [0, 1]` and
`α n + β n + δ n ≤ 1`. -/
@[expose]
def IsHalpernParam (α β δ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, α n ∈ Set.Icc (0 : ℝ) 1 ∧ β n ∈ Set.Icc (0 : ℝ) 1 ∧
    δ n ∈ Set.Icc (0 : ℝ) 1 ∧ α n + β n + δ n ≤ 1

/-- Definitional expansion of `IsHalpernParam`. -/
theorem isHalpernParam_def (α β δ : ℕ → ℝ) :
    IsHalpernParam α β δ =
      (∀ n : ℕ, α n ∈ Set.Icc (0 : ℝ) 1 ∧ β n ∈ Set.Icc (0 : ℝ) 1 ∧
        δ n ∈ Set.Icc (0 : ℝ) 1 ∧ α n + β n + δ n ≤ 1) :=
  rfl

/-- Characterization of `IsHalpernParam`. -/
@[simp, grind =]
theorem isHalpernParam_iff {α β δ : ℕ → ℝ} :
    IsHalpernParam α β δ ↔
      ∀ n : ℕ, α n ∈ Set.Icc (0 : ℝ) 1 ∧ β n ∈ Set.Icc (0 : ℝ) 1 ∧
        δ n ∈ Set.Icc (0 : ℝ) 1 ∧ α n + β n + δ n ≤ 1 :=
  Iff.rfl

theorem IsHalpernParam.alpha_mem {α β δ : ℕ → ℝ} (h : IsHalpernParam α β δ) (n : ℕ) :
    α n ∈ Set.Icc (0 : ℝ) 1 :=
  (h n).1

theorem IsHalpernParam.beta_mem {α β δ : ℕ → ℝ} (h : IsHalpernParam α β δ) (n : ℕ) :
    β n ∈ Set.Icc (0 : ℝ) 1 :=
  (h n).2.1

theorem IsHalpernParam.delta_mem {α β δ : ℕ → ℝ} (h : IsHalpernParam α β δ) (n : ℕ) :
    δ n ∈ Set.Icc (0 : ℝ) 1 :=
  (h n).2.2.1

theorem IsHalpernParam.alpha_nonneg {α β δ : ℕ → ℝ} (h : IsHalpernParam α β δ) (n : ℕ) :
    0 ≤ α n :=
  (h.alpha_mem n).1

theorem IsHalpernParam.beta_nonneg {α β δ : ℕ → ℝ} (h : IsHalpernParam α β δ) (n : ℕ) :
    0 ≤ β n :=
  (h.beta_mem n).1

theorem IsHalpernParam.delta_nonneg {α β δ : ℕ → ℝ} (h : IsHalpernParam α β δ) (n : ℕ) :
    0 ≤ δ n :=
  (h.delta_mem n).1

theorem IsHalpernParam.alpha_le_one {α β δ : ℕ → ℝ} (h : IsHalpernParam α β δ) (n : ℕ) :
    α n ≤ 1 :=
  (h.alpha_mem n).2

theorem IsHalpernParam.beta_le_one {α β δ : ℕ → ℝ} (h : IsHalpernParam α β δ) (n : ℕ) :
    β n ≤ 1 :=
  (h.beta_mem n).2

theorem IsHalpernParam.delta_le_one {α β δ : ℕ → ℝ} (h : IsHalpernParam α β δ) (n : ℕ) :
    δ n ≤ 1 :=
  (h.delta_mem n).2

theorem IsHalpernParam.sum_le_one {α β δ : ℕ → ℝ} (h : IsHalpernParam α β δ) (n : ℕ) :
    α n + β n + δ n ≤ 1 :=
  (h n).2.2.2

theorem IsHalpernParam.one_sub_sum_nonneg {α β δ : ℕ → ℝ} (h : IsHalpernParam α β δ) (n : ℕ) :
    0 ≤ 1 - α n - β n - δ n := by
  linarith [h.sum_le_one n]

theorem IsHalpernParam.one_sub_delta_nonneg {α β δ : ℕ → ℝ} (h : IsHalpernParam α β δ) (n : ℕ) :
    0 ≤ 1 - δ n :=
  sub_nonneg.mpr (h.delta_le_one n)

theorem IsHalpernParam.one_sub_beta_nonneg {α β δ : ℕ → ℝ} (h : IsHalpernParam α β δ) (n : ℕ) :
    0 ≤ 1 - β n :=
  sub_nonneg.mpr (h.beta_le_one n)

theorem IsHalpernParam.alpha_add_beta_le_one_sub_delta {α β δ : ℕ → ℝ}
    (h : IsHalpernParam α β δ) (n : ℕ) :
    α n + β n ≤ 1 - δ n := by
  linarith [h.sum_le_one n]

theorem IsHalpernParam.alpha_add_delta_le_one_sub_beta {α β δ : ℕ → ℝ}
    (h : IsHalpernParam α β δ) (n : ℕ) :
    α n + δ n ≤ 1 - β n := by
  linarith [h.sum_le_one n]

/-- For any sequence `δ` in `[0, 1]`, the SAM parameter triple `(0, 1 - δ, δ)` satisfies
`IsHalpernParam`. -/
theorem isHalpernParam_sam {δ : ℕ → ℝ} (hδ : ∀ n : ℕ, δ n ∈ Set.Icc (0 : ℝ) 1) :
    IsHalpernParam (fun _ ↦ 0) (fun n ↦ 1 - δ n) δ := by
  intro n
  obtain ⟨h0, h1⟩ := hδ n
  exact ⟨⟨le_rfl, zero_le_one⟩, ⟨sub_nonneg.mpr h1, by linarith⟩, ⟨h0, h1⟩, by linarith⟩

variable {X : Type*} [NormedAddCommGroup X]

/-- Any `1`-Lipschitz (nonexpansive) map `T : X → X` satisfies `‖T x - T y‖ ≤ ‖x - y‖`. -/
theorem norm_apply_sub_apply_le_of_lipschitzWith_one {T : X → X} (hT : LipschitzWith 1 T)
    (x y : X) :
    ‖T x - T y‖ ≤ ‖x - y‖ := by
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT.dist_le_mul x y

/-- Characterization of `LipschitzWith 1 T` on a normed additive group via
`∀ x y, ‖T x - T y‖ ≤ ‖x - y‖`. -/
theorem lipschitzWith_one_iff_norm_sub_le {T : X → X} :
    LipschitzWith 1 T ↔ ∀ x y : X, ‖T x - T y‖ ≤ ‖x - y‖ := by
  rw [lipschitzWith_iff_dist_le_mul]
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]

/-- If `T : X → X` is `1`-Lipschitz and `p` is a fixed point of `T`, then `‖T x - p‖ ≤ ‖x - p‖`. -/
theorem norm_apply_sub_fixedPt_le {T : X → X} (hT : LipschitzWith 1 T) {p : X}
    (hp : Function.IsFixedPt T p) (x : X) :
    ‖T x - p‖ ≤ ‖x - p‖ := by
  simpa only [hp.eq] using norm_apply_sub_apply_le_of_lipschitzWith_one hT x p

/-- Bridge from Mathlib's `ContractingWith K f` to real-scalar contraction hypotheses with factor
`ρ = (K : ℝ) ∈ [0, 1)`. -/
theorem isRhoContraction_of_contractingWith {f : X → X} {K : NNReal} (hf : ContractingWith K f) :
    (0 : ℝ) ≤ (K : ℝ) ∧ (K : ℝ) < 1 ∧ ∀ x y : X, ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ := by
  refine ⟨K.coe_nonneg, ?_, fun x y ↦ ?_⟩
  · exact_mod_cast hf.1
  · simpa only [dist_eq_norm] using hf.2.dist_le_mul x y

/-- Bridge from real-scalar `ρ`-contraction hypotheses (`0 ≤ ρ < 1` and
`∀ x y, ‖f x - f y‖ ≤ ρ * ‖x - y‖`) to Mathlib's `ContractingWith`. -/
theorem contractingWith_of_norm_sub_le {f : X → X} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) :
    ContractingWith ⟨ρ, hρ₀⟩ f := by
  refine ⟨NNReal.coe_lt_coe.mp hρ₁, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact hf x y

end ParametersAndOperators

/-! ### 3. Fixed-Point Bounding Quantities -/

section BoundingQuantities

variable {X : Type*} [NormedAddCommGroup X]

/-- Initial fixed-point norm bound `K_p^0 = max ‖x₀ - p‖ (max (‖f p - p‖ / (1 - ρ)) ‖p‖)`
(`\eqref{def-kzp-knp}`). -/
@[expose]
noncomputable def halpernBoundZero (f : X → X) (ρ : ℝ) (x₀ p : X) : ℝ :=
  max ‖x₀ - p‖ (max (‖f p - p‖ / (1 - ρ)) ‖p‖)

/-- Definitional formula for `halpernBoundZero`. -/
theorem halpernBoundZero_def (f : X → X) (ρ : ℝ) (x₀ p : X) :
    halpernBoundZero f ρ x₀ p = max ‖x₀ - p‖ (max (‖f p - p‖ / (1 - ρ)) ‖p‖) :=
  rfl

/-- Initial iterate distance bound `‖x₀ - p‖ ≤ halpernBoundZero f ρ x₀ p`. -/
theorem norm_sub_le_halpernBoundZero (f : X → X) (ρ : ℝ) (x₀ p : X) :
    ‖x₀ - p‖ ≤ halpernBoundZero f ρ x₀ p :=
  le_max_left _ _

/-- Scaled contraction displacement bound `‖f p - p‖ / (1 - ρ) ≤ halpernBoundZero f ρ x₀ p`. -/
theorem div_norm_sub_le_halpernBoundZero (f : X → X) (ρ : ℝ) (x₀ p : X) :
    ‖f p - p‖ / (1 - ρ) ≤ halpernBoundZero f ρ x₀ p :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- Fixed-point norm bound `‖p‖ ≤ halpernBoundZero f ρ x₀ p`. -/
theorem norm_le_halpernBoundZero (f : X → X) (ρ : ℝ) (x₀ p : X) :
    ‖p‖ ≤ halpernBoundZero f ρ x₀ p :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Nonnegativity of `halpernBoundZero`. -/
theorem halpernBoundZero_nonneg (f : X → X) (ρ : ℝ) (x₀ p : X) :
    0 ≤ halpernBoundZero f ρ x₀ p :=
  (norm_nonneg p).trans (norm_le_halpernBoundZero f ρ x₀ p)

/-- Specialization of `halpernBoundZero` to a constant map `fun _ ↦ u` with `ρ = 0`. -/
@[simp]
theorem halpernBoundZero_const (u x₀ p : X) :
    halpernBoundZero (fun _ : X ↦ u) 0 x₀ p = max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖) := by
  simp only [halpernBoundZero_def, sub_zero, div_one]

/-- Recursive sequence `K_p^n` (`\eqref{def-kzp-knp}`) with `K_p^0 = halpernBoundZero f ρ x₀ p`
and `K_p^{n+1} = K_p^n + (1 - α n - β n - δ n) * ‖p‖ + ‖r n‖`. -/
@[expose]
noncomputable def halpernBoundSeq (f : X → X) (ρ : ℝ) (α β δ : ℕ → ℝ) (r : ℕ → X)
    (x₀ p : X) : ℕ → ℝ
  | 0 => halpernBoundZero f ρ x₀ p
  | n + 1 => halpernBoundSeq f ρ α β δ r x₀ p n + (1 - α n - β n - δ n) * ‖p‖ + ‖r n‖

/-- Definitional recurrence for `halpernBoundSeq`. -/
theorem halpernBoundSeq_def (f : X → X) (ρ : ℝ) (α β δ : ℕ → ℝ) (r : ℕ → X) (x₀ p : X) :
    ∀ n : ℕ, halpernBoundSeq f ρ α β δ r x₀ p n =
      match n with
      | 0 => halpernBoundZero f ρ x₀ p
      | m + 1 => halpernBoundSeq f ρ α β δ r x₀ p m + (1 - α m - β m - δ m) * ‖p‖ + ‖r m‖
  | 0 => rfl
  | _ + 1 => rfl

/-- Base case `halpernBoundSeq f ρ α β δ r x₀ p 0 = halpernBoundZero f ρ x₀ p`. -/
@[simp, grind =]
theorem halpernBoundSeq_zero (f : X → X) (ρ : ℝ) (α β δ : ℕ → ℝ) (r : ℕ → X) (x₀ p : X) :
    halpernBoundSeq f ρ α β δ r x₀ p 0 = halpernBoundZero f ρ x₀ p :=
  rfl

/-- Step recurrence for `halpernBoundSeq`. -/
@[simp, grind =]
theorem halpernBoundSeq_succ (f : X → X) (ρ : ℝ) (α β δ : ℕ → ℝ) (r : ℕ → X) (x₀ p : X)
    (n : ℕ) :
    halpernBoundSeq f ρ α β δ r x₀ p (n + 1) =
      halpernBoundSeq f ρ α β δ r x₀ p n + (1 - α n - β n - δ n) * ‖p‖ + ‖r n‖ :=
  rfl

/-- Explicit partial-sum formula for `halpernBoundSeq`:
`K_p^n = K_p^0 + (∑ i < n, (1 - α i - β i - δ i)) * ‖p‖ + ∑ i < n, ‖r i‖`. -/
theorem halpernBoundSeq_eq (f : X → X) (ρ : ℝ) (α β δ : ℕ → ℝ) (r : ℕ → X) (x₀ p : X)
    (n : ℕ) :
    halpernBoundSeq f ρ α β δ r x₀ p n =
      halpernBoundZero f ρ x₀ p +
        (∑ i ∈ Finset.range n, (1 - α i - β i - δ i)) * ‖p‖ +
        ∑ i ∈ Finset.range n, ‖r i‖ := by
  induction n with
  | zero =>
    simp only [halpernBoundSeq_zero, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero]
  | succ m ih =>
    rw [halpernBoundSeq_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, add_mul]
    ring

/-- Under `IsHalpernParam α β δ`, `halpernBoundSeq` is monotone nondecreasing. -/
theorem halpernBoundSeq_monotone {α β δ : ℕ → ℝ} (hparam : IsHalpernParam α β δ)
    (f : X → X) (ρ : ℝ) (r : ℕ → X) (x₀ p : X) :
    Monotone (halpernBoundSeq f ρ α β δ r x₀ p) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [halpernBoundSeq_succ]
  have h1 : 0 ≤ (1 - α n - β n - δ n) * ‖p‖ :=
    mul_nonneg (hparam.one_sub_sum_nonneg n) (norm_nonneg p)
  have h2 : 0 ≤ ‖r n‖ := norm_nonneg (r n)
  linarith

/-- Under `IsHalpernParam α β δ`, `halpernBoundZero f ρ x₀ p ≤ halpernBoundSeq f ρ α β δ r x₀ p n`
for every `n : ℕ`. -/
theorem halpernBoundZero_le_halpernBoundSeq {α β δ : ℕ → ℝ} (hparam : IsHalpernParam α β δ)
    (f : X → X) (ρ : ℝ) (r : ℕ → X) (x₀ p : X) (n : ℕ) :
    halpernBoundZero f ρ x₀ p ≤ halpernBoundSeq f ρ α β δ r x₀ p n := by
  simpa only [halpernBoundSeq_zero] using
    halpernBoundSeq_monotone hparam f ρ r x₀ p (Nat.zero_le n)

/-- Under `IsHalpernParam α β δ`, every term of `halpernBoundSeq` is nonnegative. -/
theorem halpernBoundSeq_nonneg {α β δ : ℕ → ℝ} (hparam : IsHalpernParam α β δ)
    (f : X → X) (ρ : ℝ) (r : ℕ → X) (x₀ p : X) (n : ℕ) :
    0 ≤ halpernBoundSeq f ρ α β δ r x₀ p n :=
  (halpernBoundZero_nonneg f ρ x₀ p).trans
    (halpernBoundZero_le_halpernBoundSeq hparam f ρ r x₀ p n)

/-- Uniform natural-number upper bound
`K_p = ⌈(2 + Mabd) * halpernBoundZero f ρ x₀ p⌉₊ + Mr + 1` (`\eqref{def-Kp}`). -/
@[expose]
noncomputable def halpernConst (f : X → X) (ρ : ℝ) (x₀ p : X) (Mabd Mr : ℕ) : ℕ :=
  Nat.ceil ((2 + (Mabd : ℝ)) * halpernBoundZero f ρ x₀ p) + Mr + 1

/-- Definitional formula for `halpernConst`. -/
theorem halpernConst_def (f : X → X) (ρ : ℝ) (x₀ p : X) (Mabd Mr : ℕ) :
    halpernConst f ρ x₀ p Mabd Mr =
      Nat.ceil ((2 + (Mabd : ℝ)) * halpernBoundZero f ρ x₀ p) + Mr + 1 :=
  rfl

/-- Strict positivity `0 < halpernConst f ρ x₀ p Mabd Mr`. -/
theorem halpernConst_pos (f : X → X) (ρ : ℝ) (x₀ p : X) (Mabd Mr : ℕ) :
    0 < halpernConst f ρ x₀ p Mabd Mr :=
  Nat.succ_pos _

/-- Lower bound `1 ≤ halpernConst f ρ x₀ p Mabd Mr`. -/
theorem halpernConst_ge_one (f : X → X) (ρ : ℝ) (x₀ p : X) (Mabd Mr : ℕ) :
    1 ≤ halpernConst f ρ x₀ p Mabd Mr :=
  Nat.le_add_left 1 _

/-- Specialization of `halpernConst` when `Mabd = 0` and `Mr = 0`. -/
theorem halpernConst_zero_zero (f : X → X) (ρ : ℝ) (x₀ p : X) :
    halpernConst f ρ x₀ p 0 0 = Nat.ceil (2 * halpernBoundZero f ρ x₀ p) + 1 := by
  simp only [halpernConst_def, CharP.cast_eq_zero, add_zero]

/-- Specialization of `halpernConst` to a constant map `fun _ ↦ u` with `ρ = 0`. -/
theorem halpernConst_const (u x₀ p : X) (Mabd Mr : ℕ) :
    halpernConst (fun _ : X ↦ u) 0 x₀ p Mabd Mr =
      Nat.ceil ((2 + (Mabd : ℝ)) * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + Mr + 1 := by
  rw [halpernConst_def, halpernBoundZero_const]

end BoundingQuantities

end Papers.arxiv_2603_17105
