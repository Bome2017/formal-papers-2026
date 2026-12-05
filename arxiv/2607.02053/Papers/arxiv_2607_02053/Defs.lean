module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-En Tsai, Ilyas Fatkhullin, Liang
   Zhang, Niao He, "Lower Bounds for Anytime Acceleration of Gradient Descent",
   arXiv:2607.02053, https://arxiv.org/abs/2607.02053. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.SilverStepsize
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Core Definitions and Quadratic Lower Bounds for Gradient Descent

Formalization of the foundational objects and quadratic lower bounds from
`{introduction.tex,quadratic.tex}` (arXiv:2607.02053):

1. **Positive stepsize schedules, partial sums, and maxima**:
   `IsPosSchedule`, `stepSum` (`\eta_{m:n}`), and `stepMax` (`M_n := \max_{k \in [n]} \eta_k`).
2. **Smooth convex function class and 1-indexed GD iterates**:
   `IsSmoothConvex`, `minimizerSet`, `InFunctionClass` (`\F_L(\R^d)`), and `gdStepSeq`
   (`x_1 = x₁`, `x_{k+1} = x_k - \eta_k \nabla f(x_k)`).
3. **Worst-case convergence rates (`\eqref{eq:r_n}`, `\eqref{eq:g_n}`)**:
   `fnRateSetDim`, `fnRateSet`, `fnRateDim`, `fnRate` (`R_n(\schedule)`),
   `gradRateSetDim`, `gradRateSet`, `gradRateDim`, `gradRate` (`G_n(\schedule)`),
   together with unconditional nonemptiness and `BddAbove` finiteness proofs.
4. **Quadratic polynomial rate (`\eqref{eq:quadratic_lower_bound}`) and 1D scalar lift**:
   `quadPolyFun`, `quadRate` (`Q_n(\schedule)`), strict positivity `quadRate_pos`,
   scalar-to-`EuclideanSpace ℝ (Fin 1)` lift lemmas `fnRateDim_one_ge_of_scalar` and
   `gradRateDim_one_ge_of_scalar`, and the lower bounds `Q_n \le R_n^{(1)} \le R_n` and
   `Q_n \le G_n^{(1)} \le G_n`.
5. **Stepsize counting measure and tail count**:
   `stepMeasure` (`\mu_n := \sum_{k=1}^n \delta_{\eta_k}`) and
   `largeStepCount` (`N_n(t) := |\{k \in [n] : \eta_k > t\}|`).

## Source correspondence

Read against `introduction.tex` and
`quadratic.tex`:

- `introduction.tex`: `gdStepSeq`, `IsSmoothConvex`, `minimizerSet`, `InFunctionClass`,
  `stepSum`.
- `\label{eq:r_n}`: `fnRateSetDim`, `fnRateSet`, `fnRateDim`, `fnRate`.
- `\label{eq:g_n}`: `gradRateSetDim`, `gradRateSet`, `gradRateDim`, `gradRate`.
- `\label{eq:quadratic_lower_bound}`: `quadPolyFun`, `quadRate`, `quadRate_le_fnRate`,
  `quadRate_le_gradRate`.
- `quadratic.tex` and `\label{eq:trivial_upper_bound_on_number}`: `stepMax`, `stepMeasure`,
  `largeStepCount`, `stepMeasure_Ioi_eq_largeStepCount`, `largeStepCount_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2607_02053

/-! ### 1. Positive stepsize schedules, partial sums, and maxima -/

section Stepsizes

/-- A stepsize schedule `η : ℕ → ℝ` is positive (1-indexed) if `0 < η k` for all `k ≥ 1`. -/
def IsPosSchedule (η : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → 0 < η k

/-- Defining condition for `IsPosSchedule`. -/
theorem isPosSchedule_def (η : ℕ → ℝ) :
    IsPosSchedule η = (∀ k : ℕ, 1 ≤ k → 0 < η k) := rfl

/-- Characterization of `IsPosSchedule`. -/
@[simp, grind =]
theorem isPosSchedule_iff {η : ℕ → ℝ} :
    IsPosSchedule η ↔ ∀ k : ℕ, 1 ≤ k → 0 < η k := Iff.rfl

/-- Positivity of `η k` for `k ≥ 1` under `IsPosSchedule η`. -/
theorem IsPosSchedule.pos {η : ℕ → ℝ} (hη : IsPosSchedule η) {k : ℕ} (hk : 1 ≤ k) :
    0 < η k := hη k hk

/-- Nonnegativity of `η k` for `k ≥ 1` under `IsPosSchedule η`. -/
theorem IsPosSchedule.nonneg {η : ℕ → ℝ} (hη : IsPosSchedule η) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ η k := (hη k hk).le

/-- Partial sum of stepsizes `∑ k ∈ [m, n], η k` (equals `0` when `n < m`). -/
def stepSum (η : ℕ → ℝ) (m n : ℕ) : ℝ := ∑ k ∈ Finset.Icc m n, η k

/-- Defining formula for `stepSum`. -/
theorem stepSum_def (η : ℕ → ℝ) (m n : ℕ) :
    stepSum η m n = ∑ k ∈ Finset.Icc m n, η k := rfl

/-- When `n < m`, the partial sum `stepSum η m n` vanishes. -/
@[simp, grind =]
theorem stepSum_of_gt (η : ℕ → ℝ) {m n : ℕ} (h : n < m) : stepSum η m n = 0 := by
  rw [stepSum_def, Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

/-- Single-term partial sum `stepSum η n n = η n`. -/
@[simp, grind =]
theorem stepSum_self (η : ℕ → ℝ) (n : ℕ) : stepSum η n n = η n := by
  rw [stepSum_def, Finset.Icc_self, Finset.sum_singleton]

/-- Nonnegativity of `stepSum η m n` for `1 ≤ m` under `IsPosSchedule η`. -/
theorem stepSum_nonneg {η : ℕ → ℝ} (hη : IsPosSchedule η) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    0 ≤ stepSum η m n := by
  rw [stepSum_def]
  exact Finset.sum_nonneg fun k hk ↦ (hη k (hm.trans (Finset.mem_Icc.1 hk).1)).le

/-- Strict positivity of `stepSum η m n` for `1 ≤ m ≤ n` under `IsPosSchedule η`. -/
theorem stepSum_pos {η : ℕ → ℝ} (hη : IsPosSchedule η) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    0 < stepSum η m n := by
  rw [stepSum_def]
  exact Finset.sum_pos (fun k hk ↦ hη k (hm.trans (Finset.mem_Icc.1 hk).1))
    ⟨m, Finset.mem_Icc.2 ⟨le_rfl, hmn⟩⟩

/-- Right monotonicity of `stepSum η m` for `1 ≤ m` under `IsPosSchedule η`. -/
theorem stepSum_mono_right {η : ℕ → ℝ} (hη : IsPosSchedule η) {m : ℕ} (hm : 1 ≤ m)
    {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : stepSum η m n₁ ≤ stepSum η m n₂ := by
  rw [stepSum_def, stepSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
    fun k hk _ ↦ (hη k (hm.trans (Finset.mem_Icc.1 hk).1)).le

/-- Appending the `(n + 1)`-st step to `stepSum η m n` when `m ≤ n + 1`. -/
theorem stepSum_succ_top (η : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n + 1) :
    stepSum η m (n + 1) = stepSum η m n + η (n + 1) := by
  rw [stepSum_def, stepSum_def]
  have hins : Finset.Icc m (n + 1) = insert (n + 1) (Finset.Icc m n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n + 1 ∉ Finset.Icc m n := by
    simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
  rw [hins, Finset.sum_insert hnot, add_comm]

/-- Splitting a partial sum `stepSum η m n` at an intermediate index `k` (`m ≤ k + 1`, `k ≤ n`). -/
theorem stepSum_split (η : ℕ → ℝ) {m k n : ℕ} (hmk : m ≤ k + 1) (hkn : k ≤ n) :
    stepSum η m n = stepSum η m k + stepSum η (k + 1) n := by
  rw [stepSum_def, stepSum_def, stepSum_def]
  have hunion : Finset.Icc m n = Finset.Icc m k ∪ Finset.Icc (k + 1) n := by
    ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc m k) (Finset.Icc (k + 1) n) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_Icc] at hi1 hi2; omega
  rw [hunion, Finset.sum_union hdisj]

/-- Prefix recurrence `stepSum η 1 (n + 1) = stepSum η 1 n + η (n + 1)`. -/
theorem stepSum_one_succ (η : ℕ → ℝ) (n : ℕ) :
    stepSum η 1 (n + 1) = stepSum η 1 n + η (n + 1) := stepSum_succ_top η (by omega)

/-- Running maximum `M_n := \max_{k \in [n]} \eta_k` of the first `n` stepsizes (`0` if `n = 0`). -/
noncomputable def stepMax (η : ℕ → ℝ) (n : ℕ) : ℝ :=
  if h : (Finset.Icc 1 n).Nonempty then (Finset.Icc 1 n).sup' h η else 0

/-- Defining formula for `stepMax`. -/
theorem stepMax_def (η : ℕ → ℝ) (n : ℕ) :
    stepMax η n = if h : (Finset.Icc 1 n).Nonempty then (Finset.Icc 1 n).sup' h η else 0 := rfl

/-- At horizon `0`, `stepMax η 0 = 0`. -/
@[simp, grind =]
theorem stepMax_zero (η : ℕ → ℝ) : stepMax η 0 = 0 := by
  rw [stepMax_def, dite_eq_right_iff.2]; intro h; simp at h

/-- Every active stepsize `η k` (`k ∈ [1, n]`) is bounded above by `stepMax η n`. -/
theorem le_stepMax {η : ℕ → ℝ} {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) : η k ≤ stepMax η n := by
  have hne : (Finset.Icc 1 n).Nonempty := ⟨k, hk⟩
  rw [stepMax_def, dite_eq_left hne]; exact Finset.le_sup' η hk

/-- Under `IsPosSchedule η`, `stepMax η n` is strictly positive for `1 ≤ n`. -/
theorem stepMax_pos {η : ℕ → ℝ} (hη : IsPosSchedule η) {n : ℕ} (hn : 1 ≤ n) :
    0 < stepMax η n :=
  (hη 1 le_rfl).trans_le (le_stepMax (Finset.mem_Icc.2 ⟨le_rfl, hn⟩))

/-- Nonnegativity of `stepMax η n` under `IsPosSchedule η`. -/
theorem stepMax_nonneg {η : ℕ → ℝ} (hη : IsPosSchedule η) (n : ℕ) : 0 ≤ stepMax η n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (stepMax_pos hη hn).le

/-- Attainment of `stepMax η n` at some index `k ∈ [1, n]` when `1 ≤ n`. -/
theorem exists_eq_stepMax (η : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k ∈ Finset.Icc 1 n, η k = stepMax η n := by
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩
  rw [stepMax_def, dite_eq_left hne]
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' hne η
  exact ⟨k, hk, hkeq.symm⟩

/-- Characterization of `stepMax η n ≤ t` for `1 ≤ n`. -/
theorem stepMax_le_iff (η : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    stepMax η n ≤ t ↔ ∀ k ∈ Finset.Icc 1 n, η k ≤ t := by
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩
  rw [stepMax_def, dite_eq_left hne, Finset.sup'_le_iff]

/-- Monotonicity of `stepMax η` on `1 ≤ m ≤ n`. -/
theorem stepMax_mono (η : ℕ → ℝ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    stepMax η m ≤ stepMax η n :=
  (stepMax_le_iff η hm (stepMax η n)).2 fun _ hk ↦
    le_stepMax (Finset.Icc_subset_Icc_right hmn hk)

end Stepsizes

/-! ### 2. Smooth convex functions and 1-indexed gradient descent iterates -/

section SmoothConvexClass

/-- A function `f : E → ℝ` on a real Hilbert space is `L`-smooth and convex (`IsSmoothConvex L f`)
if it is convex on `Set.univ` and its gradient `gradient f` satisfies `TauCeti.HasLipschitzGrad L`.
-/
def IsSmoothConvex (L : ℝ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f (gradient f)

/-- Defining condition for `IsSmoothConvex`. -/
theorem isSmoothConvex_def (L : ℝ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) :
    IsSmoothConvex L f =
      (ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f (gradient f)) := rfl

/-- Characterization of `IsSmoothConvex`. -/
@[simp, grind =]
theorem isSmoothConvex_iff {L : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} :
    IsSmoothConvex L f ↔ ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f (gradient f) :=
  Iff.rfl

/-- Global convexity from `IsSmoothConvex`. -/
theorem IsSmoothConvex.convexOn {L : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : IsSmoothConvex L f) : ConvexOn ℝ Set.univ f := hf.1

/-- `L`-Lipschitz gradient property from `IsSmoothConvex`. -/
theorem IsSmoothConvex.hasLipschitzGrad {L : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : IsSmoothConvex L f) :
    TauCeti.HasLipschitzGrad L f (gradient f) := hf.2

/-- If `f` has `L`-Lipschitz gradient `g` on a real Hilbert space, then `gradient f = g`. -/
theorem gradient_eq_of_hasLipschitzGrad {L : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) : gradient f = g := by
  refine gradient_eq fun x ↦ ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ E (g x) = innerSL ℝ (g x) := by ext v; simp
  rw [hdual]; exact hsmooth.hasFDerivAt x

/-- Construct `IsSmoothConvex L f` from convexity and `TauCeti.HasLipschitzGrad L f g`. -/
theorem isSmoothConvex_of_hasLipschitzGrad {L : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    IsSmoothConvex L f := by
  refine ⟨hconv, ?_⟩; rwa [gradient_eq_of_hasLipschitzGrad hsmooth]

/-- Set of global minimizers of `f : E → ℝ`. -/
def minimizerSet {E : Type*} (f : E → ℝ) : Set E := {x : E | IsMinOn f Set.univ x}

/-- Defining formula for `minimizerSet`. -/
theorem minimizerSet_def {E : Type*} (f : E → ℝ) :
    minimizerSet f = {x : E | IsMinOn f Set.univ x} := rfl

/-- Membership characterization for `minimizerSet`. -/
@[simp, grind =]
theorem mem_minimizerSet_iff {E : Type*} {f : E → ℝ} {x : E} :
    x ∈ minimizerSet f ↔ IsMinOn f Set.univ x := Iff.rfl

/-- Function class `F_L(\R^d)` of `L`-smooth convex functions on `EuclideanSpace ℝ (Fin d)`
admitting at least one global minimizer. -/
def InFunctionClass (L : ℝ) (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsSmoothConvex L f ∧ (minimizerSet f).Nonempty

/-- Defining condition for `InFunctionClass`. -/
theorem inFunctionClass_def (L : ℝ) (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    InFunctionClass L d f = (IsSmoothConvex L f ∧ (minimizerSet f).Nonempty) := rfl

/-- Characterization of `InFunctionClass`. -/
@[simp, grind =]
theorem inFunctionClass_iff {L : ℝ} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    InFunctionClass L d f ↔ IsSmoothConvex L f ∧ (minimizerSet f).Nonempty := Iff.rfl

/-- Any non-minimizer `x₁ ∉ minimizerSet f` is distinct from any minimizer `xStar`. -/
theorem ne_of_mem_of_notMem_minimizerSet {E : Type*} {f : E → ℝ} {xStar x₁ : E}
    (hxStar : xStar ∈ minimizerSet f) (hx₁ : x₁ ∉ minimizerSet f) : x₁ ≠ xStar := by
  rintro rfl; exact hx₁ hxStar

/-- The squared distance factor `(1 / 2) * ‖x₁ - xStar‖ ^ 2` is strictly positive whenever
`xStar ∈ minimizerSet f` and `x₁ ∉ minimizerSet f`. -/
theorem half_norm_sub_sq_pos_of_notMem_minimizerSet {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} {xStar x₁ : E} (hxStar : xStar ∈ minimizerSet f) (hx₁ : x₁ ∉ minimizerSet f) :
    0 < (1 / 2 : ℝ) * ‖x₁ - xStar‖ ^ 2 := by
  have hne : x₁ - xStar ≠ 0 := sub_ne_zero.2 (ne_of_mem_of_notMem_minimizerSet hxStar hx₁)
  exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.2 hne))

/-- The initial objective gap `f x₁ - f xStar` is strictly positive whenever
`xStar ∈ minimizerSet f` and `x₁ ∉ minimizerSet f`. -/
theorem sub_pos_of_mem_of_notMem_minimizerSet {E : Type*} {f : E → ℝ} {xStar x₁ : E}
    (hxStar : xStar ∈ minimizerSet f) (hx₁ : x₁ ∉ minimizerSet f) : 0 < f x₁ - f xStar := by
  rw [sub_pos]; by_contra! hle; apply hx₁; intro y hy; exact hle.trans (hxStar hy)

/-- 1-indexed gradient descent iterate sequence (`x₁` at index `1`, and
`x_{k+1} = x_k - η k • g (x_k)` for `k ≥ 1`), defined via `Optimization.gdIter`. -/
def gdStepSeq {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) (η : ℕ → ℝ)
    (x₁ : E) (k : ℕ) : E :=
  Optimization.gdIter g (fun j ↦ η (j + 1)) x₁ (k - 1)

/-- Defining formula for `gdStepSeq`. -/
theorem gdStepSeq_def {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) (η : ℕ → ℝ)
    (x₁ : E) (k : ℕ) :
    gdStepSeq g η x₁ k = Optimization.gdIter g (fun j ↦ η (j + 1)) x₁ (k - 1) := rfl

/-- At index `1`, `gdStepSeq` equals the starting point `x₁`. -/
@[simp, grind =]
theorem gdStepSeq_one {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) (η : ℕ → ℝ)
    (x₁ : E) : gdStepSeq g η x₁ 1 = x₁ := rfl

/-- Exact bridge relating `gdStepSeq` at `n + 1` to 0-indexed `Optimization.gdIter` at `n`. -/
@[simp, grind =]
theorem gdStepSeq_add_one_eq_gdIter {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E)
    (η : ℕ → ℝ) (x₁ : E) (n : ℕ) :
    gdStepSeq g η x₁ (n + 1) = Optimization.gdIter g (fun j ↦ η (j + 1)) x₁ n := rfl

/-- One-step recurrence for `gdStepSeq` when `1 ≤ k`. -/
theorem gdStepSeq_succ {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) (η : ℕ → ℝ)
    (x₁ : E) {k : ℕ} (hk : 1 ≤ k) :
    gdStepSeq g η x₁ (k + 1) = gdStepSeq g η x₁ k - η k • g (gdStepSeq g η x₁ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [gdStepSeq_add_one_eq_gdIter, gdStepSeq_add_one_eq_gdIter, Optimization.gdIter_succ]

/-- Finite-horizon stepsize congruence for `gdStepSeq`. -/
theorem gdStepSeq_congr {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E)
    {η₁ η₂ : ℕ → ℝ} (x₁ : E) {n : ℕ} (h : ∀ k ∈ Finset.Icc 1 n, η₁ k = η₂ k) :
    gdStepSeq g η₁ x₁ (n + 1) = gdStepSeq g η₂ x₁ (n + 1) := by
  rw [gdStepSeq_add_one_eq_gdIter, gdStepSeq_add_one_eq_gdIter]
  exact Optimization.gdIter_congr g x₁ fun j hj ↦ h (j + 1) (Finset.mem_Icc.2 ⟨by omega, hj⟩)

/-- Time-shift identity for `gdStepSeq`: advancing `n` more steps from `k + 1`. -/
theorem gdStepSeq_add {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) (η : ℕ → ℝ)
    (x₁ : E) (k n : ℕ) :
    gdStepSeq g η x₁ (k + 1 + n) =
      gdStepSeq g (fun j ↦ η (k + j)) (gdStepSeq g η x₁ (k + 1)) (n + 1) := by
  simp only [gdStepSeq_add_one_eq_gdIter, show k + 1 + n = k + n + 1 by omega]
  rw [Optimization.gdIter_add]
  refine Optimization.gdIter_congr g _ fun j _ ↦ ?_
  rw [add_assoc]

end SmoothConvexClass

/-! ### 3. Worst-case convergence rates `R_n` and `G_n` -/

section ConvergenceRates

/-- Set of worst-case function-value gap ratios in dimension `d` for schedule `η` at step `n`. -/
def fnRateSetDim (d : ℕ) (η : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  {r : ℝ | ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar x₁ : EuclideanSpace ℝ (Fin d)),
    InFunctionClass 1 d f ∧ xStar ∈ minimizerSet f ∧ x₁ ∉ minimizerSet f ∧
    r = (f (gdStepSeq (gradient f) η x₁ (n + 1)) - f xStar) /
      ((1 / 2 : ℝ) * ‖x₁ - xStar‖ ^ 2)}

/-- Defining formula for `fnRateSetDim`. -/
theorem fnRateSetDim_def (d : ℕ) (η : ℕ → ℝ) (n : ℕ) :
    fnRateSetDim d η n =
      {r : ℝ | ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar x₁ : EuclideanSpace ℝ (Fin d)),
        InFunctionClass 1 d f ∧ xStar ∈ minimizerSet f ∧ x₁ ∉ minimizerSet f ∧
        r = (f (gdStepSeq (gradient f) η x₁ (n + 1)) - f xStar) /
          ((1 / 2 : ℝ) * ‖x₁ - xStar‖ ^ 2)} := rfl

/-- Set of worst-case function-value gap ratios across all positive dimensions `d ≥ 1`. -/
def fnRateSet (η : ℕ → ℝ) (n : ℕ) : Set ℝ := ⋃ d ∈ Set.Ici 1, fnRateSetDim d η n

/-- Defining formula for `fnRateSet`. -/
theorem fnRateSet_def (η : ℕ → ℝ) (n : ℕ) :
    fnRateSet η n = ⋃ d ∈ Set.Ici 1, fnRateSetDim d η n := rfl

/-- Dimension-`d` worst-case function-value convergence rate of GD with schedule `η` at step `n`. -/
noncomputable def fnRateDim (d : ℕ) (η : ℕ → ℝ) (n : ℕ) : ℝ := sSup (fnRateSetDim d η n)

/-- Defining formula for `fnRateDim`. -/
theorem fnRateDim_def (d : ℕ) (η : ℕ → ℝ) (n : ℕ) :
    fnRateDim d η n = sSup (fnRateSetDim d η n) := rfl

/-- Worst-case function-value convergence rate `R_n(η)` of GD across all dimensions `d ≥ 1`. -/
noncomputable def fnRate (η : ℕ → ℝ) (n : ℕ) : ℝ := sSup (fnRateSet η n)

/-- Defining formula for `fnRate`. -/
theorem fnRate_def (η : ℕ → ℝ) (n : ℕ) :
    fnRate η n = sSup (fnRateSet η n) := rfl

/-- Set of worst-case gradient-norm ratios in dimension `d` for schedule `η` at step `n`. -/
def gradRateSetDim (d : ℕ) (η : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  {r : ℝ | ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar x₁ : EuclideanSpace ℝ (Fin d)),
    InFunctionClass 1 d f ∧ xStar ∈ minimizerSet f ∧ x₁ ∉ minimizerSet f ∧
    r = ((1 / 2 : ℝ) * ‖gradient f (gdStepSeq (gradient f) η x₁ (n + 1))‖ ^ 2) /
      (f x₁ - f xStar)}

/-- Defining formula for `gradRateSetDim`. -/
theorem gradRateSetDim_def (d : ℕ) (η : ℕ → ℝ) (n : ℕ) :
    gradRateSetDim d η n =
      {r : ℝ | ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar x₁ : EuclideanSpace ℝ (Fin d)),
        InFunctionClass 1 d f ∧ xStar ∈ minimizerSet f ∧ x₁ ∉ minimizerSet f ∧
        r = ((1 / 2 : ℝ) * ‖gradient f (gdStepSeq (gradient f) η x₁ (n + 1))‖ ^ 2) /
          (f x₁ - f xStar)} := rfl

/-- Set of worst-case gradient-norm ratios across all positive dimensions `d ≥ 1`. -/
def gradRateSet (η : ℕ → ℝ) (n : ℕ) : Set ℝ := ⋃ d ∈ Set.Ici 1, gradRateSetDim d η n

/-- Defining formula for `gradRateSet`. -/
theorem gradRateSet_def (η : ℕ → ℝ) (n : ℕ) :
    gradRateSet η n = ⋃ d ∈ Set.Ici 1, gradRateSetDim d η n := rfl

/-- Dimension-`d` worst-case gradient-norm convergence rate of GD with schedule `η` at step `n`. -/
noncomputable def gradRateDim (d : ℕ) (η : ℕ → ℝ) (n : ℕ) : ℝ := sSup (gradRateSetDim d η n)

/-- Defining formula for `gradRateDim`. -/
theorem gradRateDim_def (d : ℕ) (η : ℕ → ℝ) (n : ℕ) :
    gradRateDim d η n = sSup (gradRateSetDim d η n) := rfl

/-- Worst-case gradient-norm convergence rate `G_n(η)` of GD across all dimensions `d ≥ 1`. -/
noncomputable def gradRate (η : ℕ → ℝ) (n : ℕ) : ℝ := sSup (gradRateSet η n)

/-- Defining formula for `gradRate`. -/
theorem gradRate_def (η : ℕ → ℝ) (n : ℕ) :
    gradRate η n = sSup (gradRateSet η n) := rfl

private lemma half_norm_sq_inFunctionClass (d : ℕ) :
    InFunctionClass 1 d (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by ext x; ring
  have hconv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
    (TauCeti.strongConvexOn_half_mul_norm_sq (1 : ℝ)).convexOn fun _ ↦ by positivity
  have hsmooth :
      TauCeti.HasLipschitzGrad 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id :=
    heq ▸ TauCeti.hasLipschitzGrad_half_norm_sq
  refine ⟨isSmoothConvex_of_hasLipschitzGrad hconv hsmooth, ⟨0, fun y _ ↦ ?_⟩⟩
  dsimp only [Set.mem_ofPred_eq]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  positivity

private lemma zero_mem_minimizerSet_half_norm_sq (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      minimizerSet (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  intro y _; dsimp only [Set.mem_ofPred_eq]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  positivity

private lemma single_notMem_minimizerSet_half_norm_sq {d : ℕ} (hd : 1 ≤ d) :
    EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∉
      minimizerSet (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  intro hmin
  have hle : (1 / 2 : ℝ) * ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 :=
    hmin (mem_univ (0 : EuclideanSpace ℝ (Fin d)))
  have hsq : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [PiLp.single_apply]
  rw [hsq, norm_zero, zero_pow two_ne_zero, mul_zero, mul_one] at hle; linarith

/-- For every `d ≥ 1`, `fnRateSetDim d η n` is nonempty. -/
theorem nonempty_fnRateSetDim {d : ℕ} (hd : 1 ≤ d) (η : ℕ → ℝ) (n : ℕ) :
    (fnRateSetDim d η n).Nonempty :=
  ⟨_, _, 0, EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1,
    half_norm_sq_inFunctionClass d, zero_mem_minimizerSet_half_norm_sq d,
    single_notMem_minimizerSet_half_norm_sq hd, rfl⟩

/-- For every `η` and `n`, `fnRateSet η n` is nonempty. -/
theorem nonempty_fnRateSet (η : ℕ → ℝ) (n : ℕ) : (fnRateSet η n).Nonempty :=
  let ⟨r, hr⟩ := nonempty_fnRateSetDim (le_refl 1) η n
  ⟨r, mem_biUnion (le_refl 1) hr⟩

/-- For every `d ≥ 1`, `gradRateSetDim d η n` is nonempty. -/
theorem nonempty_gradRateSetDim {d : ℕ} (hd : 1 ≤ d) (η : ℕ → ℝ) (n : ℕ) :
    (gradRateSetDim d η n).Nonempty :=
  ⟨_, _, 0, EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1,
    half_norm_sq_inFunctionClass d, zero_mem_minimizerSet_half_norm_sq d,
    single_notMem_minimizerSet_half_norm_sq hd, rfl⟩

/-- For every `η` and `n`, `gradRateSet η n` is nonempty. -/
theorem nonempty_gradRateSet (η : ℕ → ℝ) (n : ℕ) : (gradRateSet η n).Nonempty :=
  let ⟨r, hr⟩ := nonempty_gradRateSetDim (le_refl 1) η n
  ⟨r, mem_biUnion (le_refl 1) hr⟩

private lemma prod_one_add_abs_range_eq_Icc (η : ℕ → ℝ) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 + |η (j + 1)|) = ∏ k ∈ Finset.Icc 1 n, (1 + |η k|) := by
  refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.2 (by omega), by omega⟩
  · intro _ _; rfl

private lemma norm_gdIter_sub_isMin_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} (hsmooth : TauCeti.HasLipschitzGrad 1 f g)
    {xStar : E} (hmin : IsMinOn f Set.univ xStar) (η : ℕ → ℝ) (x₁ : E) (n : ℕ) :
    ‖Optimization.gdIter g (fun j ↦ η (j + 1)) x₁ n - xStar‖ ≤
      (∏ k ∈ Finset.Icc 1 n, (1 + |η k|)) * ‖x₁ - xStar‖ := by
  rw [← prod_one_add_abs_range_eq_Icc]
  have hgstar : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_assoc, Optimization.gdIter_succ]
    set y := Optimization.gdIter g (fun j ↦ η (j + 1)) x₁ m
    have hstep : ‖y - η (m + 1) • g y - xStar‖ ≤ (1 + |η (m + 1)|) * ‖y - xStar‖ := by
      have hsub : y - η (m + 1) • g y - xStar = (y - xStar) - η (m + 1) • g y := by abel
      have hgrad : ‖g y‖ ≤ ‖y - xStar‖ := by
        simpa [hgstar, one_mul] using hsmooth.lipschitz y xStar
      calc ‖y - η (m + 1) • g y - xStar‖ = ‖(y - xStar) - η (m + 1) • g y‖ := by rw [hsub]
        _ ≤ ‖y - xStar‖ + ‖η (m + 1) • g y‖ := norm_sub_le _ _
        _ = ‖y - xStar‖ + |η (m + 1)| * ‖g y‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖y - xStar‖ + |η (m + 1)| * ‖y - xStar‖ := by gcongr
        _ = (1 + |η (m + 1)|) * ‖y - xStar‖ := by ring
    have hmul := mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (abs_nonneg (η (m + 1))))
    have hcomm : (1 + |η (m + 1)|) * ((∏ j ∈ Finset.range m, (1 + |η (j + 1)|)) * ‖x₁ - xStar‖) =
        (∏ j ∈ Finset.range m, (1 + |η (j + 1)|)) * ((1 + |η (m + 1)|) * ‖x₁ - xStar‖) := by ring
    exact hstep.trans (hmul.trans_eq hcomm)

private lemma norm_grad_gdIter_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} (hsmooth : TauCeti.HasLipschitzGrad 1 f g)
    (η : ℕ → ℝ) (x₁ : E) (n : ℕ) :
    ‖g (Optimization.gdIter g (fun j ↦ η (j + 1)) x₁ n)‖ ≤
      (∏ k ∈ Finset.Icc 1 n, (1 + |η k|)) * ‖g x₁‖ := by
  rw [← prod_one_add_abs_range_eq_Icc]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_assoc, Optimization.gdIter_succ]
    set y := Optimization.gdIter g (fun j ↦ η (j + 1)) x₁ m
    have hstep : ‖g (y - η (m + 1) • g y)‖ ≤ (1 + |η (m + 1)|) * ‖g y‖ := by
      have hlip : ‖g (y - η (m + 1) • g y) - g y‖ ≤ ‖(y - η (m + 1) • g y) - y‖ := by
        simpa [one_mul] using hsmooth.lipschitz (y - η (m + 1) • g y) y
      have hdiff : (y - η (m + 1) • g y) - y = -(η (m + 1) • g y) := by abel
      rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs] at hlip
      have htri : ‖g (y - η (m + 1) • g y)‖ ≤ ‖g y‖ + ‖g (y - η (m + 1) • g y) - g y‖ := by
        calc ‖g (y - η (m + 1) • g y)‖ = ‖g y + (g (y - η (m + 1) • g y) - g y)‖ := by abel_nf
          _ ≤ ‖g y‖ + ‖g (y - η (m + 1) • g y) - g y‖ := norm_add_le _ _
      linarith
    have hmul := mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (abs_nonneg (η (m + 1))))
    have hcomm : (1 + |η (m + 1)|) * ((∏ j ∈ Finset.range m, (1 + |η (j + 1)|)) * ‖g x₁‖) =
        (∏ j ∈ Finset.range m, (1 + |η (j + 1)|)) * ((1 + |η (m + 1)|) * ‖g x₁‖) := by ring
    exact hstep.trans (hmul.trans_eq hcomm)

private lemma mem_fnRateSetDim_le {d : ℕ} {η : ℕ → ℝ} {n : ℕ} {r : ℝ}
    (hr : r ∈ fnRateSetDim d η n) :
    r ≤ (∏ k ∈ Finset.Icc 1 n, (1 + |η k|)) ^ 2 := by
  rcases hr with ⟨f, xStar, x₁, hf, hxStar, hx₁, rfl⟩
  have hden_pos : 0 < (1 / 2 : ℝ) * ‖x₁ - xStar‖ ^ 2 :=
    half_norm_sub_sq_pos_of_notMem_minimizerSet hxStar hx₁
  rw [div_le_iff₀ hden_pos, gdStepSeq_add_one_eq_gdIter]
  have hsub := hf.1.2.sub_le_half_mul_norm_sub_sq_of_isMin hxStar
    (Optimization.gdIter (gradient f) (fun j ↦ η (j + 1)) x₁ n)
  have hnorm := norm_gdIter_sub_isMin_le hf.1.2 hxStar η x₁ n
  have hsq : ‖Optimization.gdIter (gradient f) (fun j ↦ η (j + 1)) x₁ n - xStar‖ ^ 2 ≤
      ((∏ k ∈ Finset.Icc 1 n, (1 + |η k|)) * ‖x₁ - xStar‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith

private lemma mem_gradRateSetDim_le {d : ℕ} {η : ℕ → ℝ} {n : ℕ} {r : ℝ}
    (hr : r ∈ gradRateSetDim d η n) :
    r ≤ (∏ k ∈ Finset.Icc 1 n, (1 + |η k|)) ^ 2 := by
  rcases hr with ⟨f, xStar, x₁, hf, hxStar, hx₁, rfl⟩
  have hden_pos : 0 < f x₁ - f xStar := sub_pos_of_mem_of_notMem_minimizerSet hxStar hx₁
  rw [div_le_iff₀ hden_pos, gdStepSeq_add_one_eq_gdIter]
  have hnorm := norm_grad_gdIter_le hf.1.2 η x₁ n
  have hsq : ‖gradient f (Optimization.gdIter (gradient f) (fun j ↦ η (j + 1)) x₁ n)‖ ^ 2 ≤
      ((∏ k ∈ Finset.Icc 1 n, (1 + |η k|)) * ‖gradient f x₁‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hself : ‖gradient f x₁‖ ^ 2 ≤ 2 * (1 : ℝ) * (f x₁ - f xStar) :=
    hf.1.2.norm_grad_sq_le_two_mul_sub_of_isMin hxStar x₁
  have hB_sq : 0 ≤ (∏ k ∈ Finset.Icc 1 n, (1 + |η k|)) ^ 2 := sq_nonneg _
  nlinarith

/-- For every `d`, `η`, and `n`, `fnRateSetDim d η n` is bounded above. -/
theorem bddAbove_fnRateSetDim (d : ℕ) (η : ℕ → ℝ) (n : ℕ) : BddAbove (fnRateSetDim d η n) :=
  ⟨(∏ k ∈ Finset.Icc 1 n, (1 + |η k|)) ^ 2, fun _ hr ↦ mem_fnRateSetDim_le hr⟩

/-- For every `η` and `n`, `fnRateSet η n` is bounded above. -/
theorem bddAbove_fnRateSet (η : ℕ → ℝ) (n : ℕ) : BddAbove (fnRateSet η n) := by
  refine ⟨(∏ k ∈ Finset.Icc 1 n, (1 + |η k|)) ^ 2, fun r hr ↦ ?_⟩
  rcases mem_iUnion₂.1 hr with ⟨d, _, hrd⟩; exact mem_fnRateSetDim_le hrd

/-- For every `d`, `η`, and `n`, `gradRateSetDim d η n` is bounded above. -/
theorem bddAbove_gradRateSetDim (d : ℕ) (η : ℕ → ℝ) (n : ℕ) : BddAbove (gradRateSetDim d η n) :=
  ⟨(∏ k ∈ Finset.Icc 1 n, (1 + |η k|)) ^ 2, fun _ hr ↦ mem_gradRateSetDim_le hr⟩

/-- For every `η` and `n`, `gradRateSet η n` is bounded above. -/
theorem bddAbove_gradRateSet (η : ℕ → ℝ) (n : ℕ) : BddAbove (gradRateSet η n) := by
  refine ⟨(∏ k ∈ Finset.Icc 1 n, (1 + |η k|)) ^ 2, fun r hr ↦ ?_⟩
  rcases mem_iUnion₂.1 hr with ⟨d, _, hrd⟩; exact mem_gradRateSetDim_le hrd

/-- Any element of `fnRateSetDim d η n` is bounded above by `fnRateDim d η n`. -/
theorem le_fnRateDim {d : ℕ} {η : ℕ → ℝ} {n : ℕ} {r : ℝ} (hr : r ∈ fnRateSetDim d η n) :
    r ≤ fnRateDim d η n := le_csSup (bddAbove_fnRateSetDim d η n) hr

/-- Any element of `fnRateSet η n` is bounded above by `fnRate η n`. -/
theorem le_fnRate {η : ℕ → ℝ} {n : ℕ} {r : ℝ} (hr : r ∈ fnRateSet η n) :
    r ≤ fnRate η n := le_csSup (bddAbove_fnRateSet η n) hr

/-- For `1 ≤ d`, the dimension-`d` rate `fnRateDim d η n` is at most `fnRate η n`. -/
theorem fnRateDim_le_fnRate {d : ℕ} (hd : 1 ≤ d) (η : ℕ → ℝ) (n : ℕ) :
    fnRateDim d η n ≤ fnRate η n :=
  csSup_le_csSup (bddAbove_fnRateSet η n) (nonempty_fnRateSetDim hd η n)
    (subset_biUnion_of_mem (u := fun k ↦ fnRateSetDim k η n) hd)

/-- Any element of `gradRateSetDim d η n` is bounded above by `gradRateDim d η n`. -/
theorem le_gradRateDim {d : ℕ} {η : ℕ → ℝ} {n : ℕ} {r : ℝ} (hr : r ∈ gradRateSetDim d η n) :
    r ≤ gradRateDim d η n := le_csSup (bddAbove_gradRateSetDim d η n) hr

/-- Any element of `gradRateSet η n` is bounded above by `gradRate η n`. -/
theorem le_gradRate {η : ℕ → ℝ} {n : ℕ} {r : ℝ} (hr : r ∈ gradRateSet η n) :
    r ≤ gradRate η n := le_csSup (bddAbove_gradRateSet η n) hr

/-- For `1 ≤ d`, the dimension-`d` gradient rate `gradRateDim d η n` is at most `gradRate η n`. -/
theorem gradRateDim_le_gradRate {d : ℕ} (hd : 1 ≤ d) (η : ℕ → ℝ) (n : ℕ) :
    gradRateDim d η n ≤ gradRate η n :=
  csSup_le_csSup (bddAbove_gradRateSet η n) (nonempty_gradRateSetDim hd η n)
    (subset_biUnion_of_mem (u := fun k ↦ gradRateSetDim k η n) hd)

/-- Nonnegativity of `fnRateDim d η n`. -/
theorem fnRateDim_nonneg (d : ℕ) (η : ℕ → ℝ) (n : ℕ) : 0 ≤ fnRateDim d η n := by
  rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
  · have hemp : fnRateSetDim 0 η n = ∅ := by
      ext r; simp only [fnRateSetDim_def, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro f xStar x₁ _ hxStar hx₁ _; exact hx₁ (Subsingleton.elim x₁ xStar ▸ hxStar)
    rw [fnRateDim_def, hemp, Real.sSup_empty]
  · obtain ⟨r, hr⟩ := nonempty_fnRateSetDim hd η n
    rcases hr with ⟨f, xStar, x₁, _, hxStar, hx₁, rfl⟩
    have hnum : 0 ≤ f (gdStepSeq (gradient f) η x₁ (n + 1)) - f xStar :=
      sub_nonneg.2 (hxStar (mem_univ _))
    have hden : 0 < (1 / 2 : ℝ) * ‖x₁ - xStar‖ ^ 2 :=
      half_norm_sub_sq_pos_of_notMem_minimizerSet hxStar hx₁
    exact (div_nonneg hnum hden.le).trans (le_fnRateDim ⟨f, xStar, x₁, ‹_›, hxStar, hx₁, rfl⟩)

/-- Nonnegativity of `fnRate η n`. -/
theorem fnRate_nonneg (η : ℕ → ℝ) (n : ℕ) : 0 ≤ fnRate η n :=
  (fnRateDim_nonneg 1 η n).trans (fnRateDim_le_fnRate (le_refl 1) η n)

/-- Nonnegativity of `gradRateDim d η n`. -/
theorem gradRateDim_nonneg (d : ℕ) (η : ℕ → ℝ) (n : ℕ) : 0 ≤ gradRateDim d η n := by
  rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
  · have hemp : gradRateSetDim 0 η n = ∅ := by
      ext r; simp only [gradRateSetDim_def, mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_exists, not_and]
      intro f xStar x₁ _ hxStar hx₁ _; exact hx₁ (Subsingleton.elim x₁ xStar ▸ hxStar)
    rw [gradRateDim_def, hemp, Real.sSup_empty]
  · obtain ⟨r, hr⟩ := nonempty_gradRateSetDim hd η n
    rcases hr with ⟨f, xStar, x₁, _, hxStar, hx₁, rfl⟩
    have hnum : 0 ≤ (1 / 2 : ℝ) * ‖gradient f (gdStepSeq (gradient f) η x₁ (n + 1))‖ ^ 2 := by
      positivity
    have hden : 0 < f x₁ - f xStar := sub_pos_of_mem_of_notMem_minimizerSet hxStar hx₁
    exact (div_nonneg hnum hden.le).trans (le_gradRateDim ⟨f, xStar, x₁, ‹_›, hxStar, hx₁, rfl⟩)

/-- Nonnegativity of `gradRate η n`. -/
theorem gradRate_nonneg (η : ℕ → ℝ) (n : ℕ) : 0 ≤ gradRate η n :=
  (gradRateDim_nonneg 1 η n).trans (gradRateDim_le_gradRate (le_refl 1) η n)

end ConvergenceRates

/-! ### 4. Quadratic polynomial rate `Q_n` and 1D scalar lift -/

section QuadraticRate

/-- Quadratic eigenvalue rate polynomial `λ * ∏ k ∈ [1, n], (1 - η k * λ) ^ 2`. -/
def quadPolyFun (η : ℕ → ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  lam * ∏ k ∈ Finset.Icc 1 n, (1 - η k * lam) ^ 2

/-- Defining formula for `quadPolyFun`. -/
theorem quadPolyFun_def (η : ℕ → ℝ) (n : ℕ) (lam : ℝ) :
    quadPolyFun η n lam = lam * ∏ k ∈ Finset.Icc 1 n, (1 - η k * lam) ^ 2 := rfl

/-- Evaluation of `quadPolyFun` at `0`. -/
@[simp, grind =]
theorem quadPolyFun_zero (η : ℕ → ℝ) (n : ℕ) : quadPolyFun η n 0 = 0 := by simp [quadPolyFun_def]

/-- Nonnegativity of `quadPolyFun η n lam` for `0 ≤ lam`. -/
theorem quadPolyFun_nonneg (η : ℕ → ℝ) (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ quadPolyFun η n lam := by
  rw [quadPolyFun_def]; exact mul_nonneg hlam (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)

/-- Continuity of `quadPolyFun η n`. -/
theorem continuous_quadPolyFun (η : ℕ → ℝ) (n : ℕ) : Continuous (quadPolyFun η n) := by
  rw [show quadPolyFun η n = fun lam ↦ lam * ∏ k ∈ Finset.Icc 1 n, (1 - η k * lam) ^ 2 by rfl]
  fun_prop

/-- Quadratic worst-case rate `Q_n(η) := \sup_{\lambda \in [0, 1]} quadPolyFun η n \lambda`. -/
noncomputable def quadRate (η : ℕ → ℝ) (n : ℕ) : ℝ := sSup (quadPolyFun η n '' Set.Icc (0 : ℝ) 1)

/-- Defining formula for `quadRate`. -/
theorem quadRate_def (η : ℕ → ℝ) (n : ℕ) :
    quadRate η n = sSup (quadPolyFun η n '' Set.Icc (0 : ℝ) 1) := rfl

/-- Upper boundedness of the image of `[0, 1]` under `quadPolyFun η n`. -/
theorem bddAbove_quadPolyFun_image (η : ℕ → ℝ) (n : ℕ) :
    BddAbove (quadPolyFun η n '' Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image (continuous_quadPolyFun η n)).bddAbove

/-- Attainment of the supremum `quadRate η n` at some `lam ∈ [0, 1]`. -/
theorem exists_mem_Icc_quadPolyFun_eq_quadRate (η : ℕ → ℝ) (n : ℕ) :
    ∃ lam ∈ Set.Icc (0 : ℝ) 1, quadPolyFun η n lam = quadRate η n := by
  obtain ⟨lam, hlam_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one)
    (continuous_quadPolyFun η n).continuousOn
  refine ⟨lam, hlam_mem, le_antisymm
    (le_csSup (bddAbove_quadPolyFun_image η n) ⟨lam, hlam_mem, rfl⟩) ?_⟩
  refine csSup_le ((Set.nonempty_Icc.2 zero_le_one).image _) ?_
  rintro _ ⟨μ, hμ_mem, rfl⟩; exact hmax hμ_mem

/-- Every `lam ∈ [0, 1]` gives a lower bound `quadPolyFun η n lam ≤ quadRate η n`. -/
theorem quadPolyFun_le_quadRate {η : ℕ → ℝ} {n : ℕ} {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    quadPolyFun η n lam ≤ quadRate η n :=
  le_csSup (bddAbove_quadPolyFun_image η n) ⟨lam, hlam, rfl⟩

/-- Nonnegativity of `quadRate η n`. -/
theorem quadRate_nonneg (η : ℕ → ℝ) (n : ℕ) : 0 ≤ quadRate η n := by
  simpa using quadPolyFun_le_quadRate (η := η) (n := n) (Set.left_mem_Icc.2 zero_le_one)

/-- Strict positivity of `quadRate η n` for every schedule `η` and every `n : ℕ`. -/
theorem quadRate_pos (η : ℕ → ℝ) (n : ℕ) : 0 < quadRate η n := by
  let S : ℝ := ∑ k ∈ Finset.Icc 1 n, |η k|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let lam : ℝ := 1 / (1 + S)
  have hden_pos : 0 < 1 + S := by linarith
  have hlam_pos : 0 < lam := one_div_pos.2 hden_pos
  have hlam_le : lam ≤ 1 := by
    dsimp only [lam]; rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith)
  have hfac_pos : ∀ k ∈ Finset.Icc 1 n, 0 < (1 - η k * lam) ^ 2 := by
    intro k hk
    have hk_le : |η k| ≤ S := Finset.single_le_sum (fun j _ ↦ abs_nonneg (η j)) hk
    have hmul_lt : η k * lam < 1 := by
      have h1 : η k * lam ≤ |η k| * lam := mul_le_mul_of_nonneg_right (le_abs_self _) hlam_pos.le
      have h2 : |η k| * lam < (1 + S) * lam := mul_lt_mul_of_pos_right (by linarith) hlam_pos
      have h3 : (1 + S) * lam = 1 := by dsimp only [lam]; field_simp
      linarith
    exact sq_pos_of_pos (sub_pos.2 hmul_lt)
  have hval_pos : 0 < quadPolyFun η n lam := by
    rw [quadPolyFun_def]; exact mul_pos hlam_pos (Finset.prod_pos hfac_pos)
  exact hval_pos.trans_le (quadPolyFun_le_quadRate ⟨hlam_pos.le, hlam_le⟩)

private noncomputable def isoRealFinOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private lemma gdIter_isoRealFinOne (g : ℝ → ℝ) (h : ℕ → ℝ) (x₁ : ℝ) (n : ℕ) :
    Optimization.gdIter (fun v ↦ isoRealFinOne (g (isoRealFinOne.symm v))) h
        (isoRealFinOne x₁) n =
      isoRealFinOne (Optimization.gdIter g h x₁ n) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Optimization.gdIter_succ, Optimization.gdIter_succ, ih,
      LinearIsometryEquiv.symm_apply_apply, map_sub, map_smul]

private lemma scalar_lift_properties {f g : ℝ → ℝ} {xStar x₁ : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad 1 f g)
    (hmin : IsMinOn f Set.univ xStar) (hnotmin : ¬ IsMinOn f Set.univ x₁)
    (η : ℕ → ℝ) (n : ℕ) :
    InFunctionClass 1 1 (f ∘ isoRealFinOne.symm) ∧
      isoRealFinOne xStar ∈ minimizerSet (f ∘ isoRealFinOne.symm) ∧
      isoRealFinOne x₁ ∉ minimizerSet (f ∘ isoRealFinOne.symm) ∧
      gradient (f ∘ isoRealFinOne.symm) =
        (fun v ↦ isoRealFinOne (g (isoRealFinOne.symm v))) ∧
      gdStepSeq (gradient (f ∘ isoRealFinOne.symm)) η (isoRealFinOne x₁) (n + 1) =
        isoRealFinOne (gdStepSeq g η x₁ (n + 1)) := by
  set e := isoRealFinOne
  set F : EuclideanSpace ℝ (Fin 1) → ℝ := f ∘ e.symm
  set G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun v ↦ e (g (e.symm v))
  have hF_conv : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simpa [F, map_add, map_smul] using hconv.2 (mem_univ (e.symm u)) (mem_univ (e.symm v)) ha hb hab
  have hF_smooth : TauCeti.HasLipschitzGrad 1 F G := by
    refine ⟨zero_le_one, fun v ↦ ?_, fun u v ↦ ?_⟩
    · have hcomp : HasFDerivAt F
          ((innerSL ℝ (g (e.symm v))).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
          v :=
        (hsmooth.hasFDerivAt (e.symm v)).comp v e.symm.toContinuousLinearEquiv.hasFDerivAt
      refine hcomp.congr_fderiv ?_; ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, innerSL_apply_apply, G]
      simpa using (e.inner_map_map (g (e.symm v)) (e.symm w)).symm
    · rw [one_mul]
      calc ‖G u - G v‖ = ‖e (g (e.symm u) - g (e.symm v))‖ := by simp only [G, map_sub]
        _ = ‖g (e.symm u) - g (e.symm v)‖ := e.norm_map _
        _ ≤ 1 * ‖e.symm u - e.symm v‖ := hsmooth.lipschitz _ _
        _ = ‖e.symm (u - v)‖ := by rw [one_mul, map_sub]
        _ = ‖u - v‖ := e.symm.norm_map _
  have hgradF : gradient F = G := gradient_eq_of_hasLipschitzGrad hF_smooth
  have hF_min : e xStar ∈ minimizerSet F := fun w _ ↦ by
    simpa [F] using hmin (mem_univ (e.symm w))
  have hF_notmin : e x₁ ∉ minimizerSet F := by
    intro hmem; apply hnotmin; intro y _; simpa [F] using hmem (mem_univ (e y))
  have hF_in : InFunctionClass 1 1 F :=
    ⟨isSmoothConvex_of_hasLipschitzGrad hF_conv hF_smooth, ⟨e xStar, hF_min⟩⟩
  have hiter : gdStepSeq (gradient F) η (e x₁) (n + 1) = e (gdStepSeq g η x₁ (n + 1)) := by
    rw [gdStepSeq_add_one_eq_gdIter, gdStepSeq_add_one_eq_gdIter, hgradF]
    exact gdIter_isoRealFinOne g (fun j ↦ η (j + 1)) x₁ n
  exact ⟨hF_in, hF_min, hF_notmin, hgradF, hiter⟩

/-- 1D scalar lift to `fnRateDim 1`: any convex `1`-smooth scalar function `f : ℝ → ℝ` with
derivative `g`, global minimizer `xStar`, and non-minimizer `x₁` gives a lower bound on
`fnRateDim 1 η n`. -/
theorem fnRateDim_one_ge_of_scalar {f g : ℝ → ℝ} {xStar x₁ : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad 1 f g)
    (hmin : IsMinOn f Set.univ xStar) (hnotmin : ¬ IsMinOn f Set.univ x₁)
    (η : ℕ → ℝ) (n : ℕ) :
    (f (gdStepSeq g η x₁ (n + 1)) - f xStar) / ((1 / 2 : ℝ) * (x₁ - xStar) ^ 2) ≤
      fnRateDim 1 η n := by
  obtain ⟨hF_in, hF_min, hF_notmin, _, hiter⟩ :=
    scalar_lift_properties hconv hsmooth hmin hnotmin η n
  have hle := le_fnRateDim (d := 1) (η := η) (n := n)
    ⟨f ∘ isoRealFinOne.symm, isoRealFinOne xStar, isoRealFinOne x₁,
      hF_in, hF_min, hF_notmin, rfl⟩
  have hnorm_sq : ‖isoRealFinOne x₁ - isoRealFinOne xStar‖ ^ 2 = (x₁ - xStar) ^ 2 := by
    rw [← map_sub, isoRealFinOne.norm_map, Real.norm_eq_abs, sq_abs]
  simpa only [hiter, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply, hnorm_sq] using hle

/-- 1D scalar lift to `gradRateDim 1`: any convex `1`-smooth scalar function `f : ℝ → ℝ` with
derivative `g`, global minimizer `xStar`, and non-minimizer `x₁` gives a lower bound on
`gradRateDim 1 η n`. -/
theorem gradRateDim_one_ge_of_scalar {f g : ℝ → ℝ} {xStar x₁ : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad 1 f g)
    (hmin : IsMinOn f Set.univ xStar) (hnotmin : ¬ IsMinOn f Set.univ x₁)
    (η : ℕ → ℝ) (n : ℕ) :
    ((1 / 2 : ℝ) * (g (gdStepSeq g η x₁ (n + 1))) ^ 2) / (f x₁ - f xStar) ≤
      gradRateDim 1 η n := by
  obtain ⟨hF_in, hF_min, hF_notmin, hgradF, hiter⟩ :=
    scalar_lift_properties hconv hsmooth hmin hnotmin η n
  have hle := le_gradRateDim (d := 1) (η := η) (n := n)
    ⟨f ∘ isoRealFinOne.symm, isoRealFinOne xStar, isoRealFinOne x₁,
      hF_in, hF_min, hF_notmin, rfl⟩
  have hgnorm :
      ‖gradient (f ∘ isoRealFinOne.symm) (isoRealFinOne (gdStepSeq g η x₁ (n + 1)))‖ ^ 2 =
        (g (gdStepSeq g η x₁ (n + 1))) ^ 2 := by
    rw [hgradF]; simp [Real.norm_eq_abs, sq_abs]
  simpa only [hiter, hgnorm, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using hle

private lemma gdStepSeq_mul_linear (lam : ℝ) (η : ℕ → ℝ) (n : ℕ) :
    gdStepSeq (fun x : ℝ ↦ lam * x) η 1 (n + 1) =
      ∏ k ∈ Finset.Icc 1 n, (1 - η k * lam) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsucc := gdStepSeq_succ (fun x : ℝ ↦ lam * x) η 1 (by omega : 1 ≤ m + 1)
    have hprod : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega
    rw [hsucc, ih, hprod, Finset.prod_insert hnot, smul_eq_mul]; ring

private lemma convexOn_half_mul_sq {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ (lam / 2) * x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hid : a * (lam / 2 * x ^ 2) + b * (lam / 2 * y ^ 2) -
      lam / 2 * (a * x + b * y) ^ 2 = lam / 2 * (a * b * (x - y) ^ 2) := by
    calc a * (lam / 2 * x ^ 2) + b * (lam / 2 * y ^ 2) - lam / 2 * (a * x + b * y) ^ 2
        = lam / 2 * (a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2) := by ring
      _ = lam / 2 * ((a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2) := by
          rw [hab, one_mul]
      _ = lam / 2 * (a * b * (x - y) ^ 2) := by ring
  have hnn : 0 ≤ lam / 2 * (a * b * (x - y) ^ 2) :=
    mul_nonneg (div_nonneg hlam zero_le_two) (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
  simp only [smul_eq_mul]; linarith

private lemma hasLipschitzGrad_half_mul_sq {lam : ℝ} (hlam : 0 ≤ lam) :
    TauCeti.HasLipschitzGrad lam (fun x : ℝ ↦ (lam / 2) * x ^ 2) (fun x : ℝ ↦ lam * x) := by
  refine ⟨hlam, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hbase := (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).hasFDerivAt x
    have hsmul := hbase.const_smul lam
    have hfun : (lam • fun z : ℝ ↦ ‖z‖ ^ 2 / 2) = fun z : ℝ ↦ (lam / 2) * z ^ 2 := by
      ext z; rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]; ring
    have hfd : lam • innerSL ℝ (id x) = innerSL ℝ (lam * x) := by ext; simp [smul_eq_mul]
    rwa [hfun, hfd] at hsmul
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hlam]

private lemma quad_witness_props {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hlam_pos : 0 < lam) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ (lam / 2) * x ^ 2) ∧
      TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ (lam / 2) * x ^ 2) (fun x : ℝ ↦ lam * x) ∧
      IsMinOn (fun x : ℝ ↦ (lam / 2) * x ^ 2) Set.univ 0 ∧
      ¬ IsMinOn (fun x : ℝ ↦ (lam / 2) * x ^ 2) Set.univ 1 := by
  refine ⟨convexOn_half_mul_sq hlam_pos.le,
    (hasLipschitzGrad_half_mul_sq hlam_pos.le).mono hlam.2, ?_, ?_⟩
  · intro y _; dsimp only [Set.mem_ofPred_eq]; rw [zero_pow two_ne_zero, mul_zero]; positivity
  · intro h1; have hle : (lam / 2) * (1 : ℝ) ^ 2 ≤ (lam / 2) * (0 : ℝ) ^ 2 := h1 (mem_univ (0 : ℝ))
    linarith

private lemma quadPolyFun_le_fnRateDim_one {η : ℕ → ℝ} {n : ℕ} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    quadPolyFun η n lam ≤ fnRateDim 1 η n := by
  rcases hlam.1.eq_or_lt with rfl | hlam_pos
  · simpa using fnRateDim_nonneg 1 η n
  · obtain ⟨hconv, hsmooth, hmin, hnotmin⟩ := quad_witness_props hlam hlam_pos
    have hge := fnRateDim_one_ge_of_scalar hconv hsmooth hmin hnotmin η n
    have hval :
        ((lam / 2) * (gdStepSeq (fun x : ℝ ↦ lam * x) η 1 (n + 1)) ^ 2 -
          (lam / 2) * (0 : ℝ) ^ 2) / ((1 / 2 : ℝ) * (1 - 0) ^ 2) = quadPolyFun η n lam := by
      rw [gdStepSeq_mul_linear, quadPolyFun_def, ← Finset.prod_pow]; ring
    rwa [hval] at hge

private lemma quadPolyFun_le_gradRateDim_one {η : ℕ → ℝ} {n : ℕ} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    quadPolyFun η n lam ≤ gradRateDim 1 η n := by
  rcases hlam.1.eq_or_lt with rfl | hlam_pos
  · simpa using gradRateDim_nonneg 1 η n
  · obtain ⟨hconv, hsmooth, hmin, hnotmin⟩ := quad_witness_props hlam hlam_pos
    have hge := gradRateDim_one_ge_of_scalar hconv hsmooth hmin hnotmin η n
    have hval :
        ((1 / 2 : ℝ) * (lam * gdStepSeq (fun x : ℝ ↦ lam * x) η 1 (n + 1)) ^ 2) /
          ((lam / 2) * (1 : ℝ) ^ 2 - (lam / 2) * (0 : ℝ) ^ 2) = quadPolyFun η n lam := by
      rw [gdStepSeq_mul_linear, quadPolyFun_def, mul_pow, ← Finset.prod_pow]
      have hlam_ne : lam ≠ 0 := hlam_pos.ne'; field_simp; ring
    rwa [hval] at hge

/-- Quadratic lower bound `Q_n(η) ≤ R_n^{(1)}(η)` in dimension 1. -/
theorem quadRate_le_fnRateDim_one (η : ℕ → ℝ) (n : ℕ) : quadRate η n ≤ fnRateDim 1 η n := by
  obtain ⟨lam, hlam, heq⟩ := exists_mem_Icc_quadPolyFun_eq_quadRate η n
  rw [← heq]; exact quadPolyFun_le_fnRateDim_one hlam

/-- Quadratic lower bound `Q_n(η) ≤ R_n(η)`. -/
theorem quadRate_le_fnRate (η : ℕ → ℝ) (n : ℕ) : quadRate η n ≤ fnRate η n :=
  (quadRate_le_fnRateDim_one η n).trans (fnRateDim_le_fnRate (le_refl 1) η n)

/-- Quadratic lower bound `Q_n(η) ≤ G_n^{(1)}(η)` in dimension 1. -/
theorem quadRate_le_gradRateDim_one (η : ℕ → ℝ) (n : ℕ) : quadRate η n ≤ gradRateDim 1 η n := by
  obtain ⟨lam, hlam, heq⟩ := exists_mem_Icc_quadPolyFun_eq_quadRate η n
  rw [← heq]; exact quadPolyFun_le_gradRateDim_one hlam

/-- Quadratic lower bound `Q_n(η) ≤ G_n(η)`. -/
theorem quadRate_le_gradRate (η : ℕ → ℝ) (n : ℕ) : quadRate η n ≤ gradRate η n :=
  (quadRate_le_gradRateDim_one η n).trans (gradRateDim_le_gradRate (le_refl 1) η n)

end QuadraticRate

/-! ### 5. Stepsize counting measure and tail counts -/

section CountingMeasure

/-- Empirical counting measure `μ_n := ∑ k ∈ [1, n], δ_{η k}` of the first `n` stepsizes. -/
noncomputable def stepMeasure (η : ℕ → ℝ) (n : ℕ) : MeasureTheory.Measure ℝ :=
  ∑ k ∈ Finset.Icc 1 n, MeasureTheory.Measure.dirac (η k)

/-- Defining formula for `stepMeasure`. -/
theorem stepMeasure_def (η : ℕ → ℝ) (n : ℕ) :
    stepMeasure η n = ∑ k ∈ Finset.Icc 1 n, MeasureTheory.Measure.dirac (η k) := rfl

/-- Evaluation of `stepMeasure η n` on any set `s : Set ℝ`. -/
theorem stepMeasure_apply (η : ℕ → ℝ) (n : ℕ) (s : Set ℝ) :
    stepMeasure η n s = ∑ k ∈ Finset.Icc 1 n, MeasureTheory.Measure.dirac (η k) s := by
  rw [stepMeasure_def, FunLike.coe_sum, Finset.sum_apply]

/-- Total mass `(stepMeasure η n) Set.univ = n`. -/
@[simp]
theorem stepMeasure_univ (η : ℕ → ℝ) (n : ℕ) :
    stepMeasure η n Set.univ = (n : ℝ≥0∞) := by rw [stepMeasure_apply]; simp

/-- Every `stepMeasure η n` is a finite measure. -/
instance instIsFiniteMeasureStepMeasure (η : ℕ → ℝ) (n : ℕ) :
    MeasureTheory.IsFiniteMeasure (stepMeasure η n) :=
  ⟨by rw [stepMeasure_univ]; exact ENNReal.natCast_lt_top n⟩

/-- Number of stepsizes in the first `n` iterations strictly exceeding `t`:
`N_n(t) := |{k ∈ [1, n] : η k > t}|`. -/
noncomputable def largeStepCount (η : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k ↦ t < η k)).card

/-- Defining formula for `largeStepCount`. -/
theorem largeStepCount_def (η : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    largeStepCount η n t = ((Finset.Icc 1 n).filter (fun k ↦ t < η k)).card := rfl

/-- Bridge identity `μ_n((t, ∞)) = N_n(t)` in `ℝ≥0∞`. -/
theorem stepMeasure_Ioi_eq_largeStepCount (η : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    (stepMeasure η n) (Set.Ioi t) = (largeStepCount η n t : ENNReal) := by
  rw [stepMeasure_apply, largeStepCount_def]
  simp_rw [MeasureTheory.Measure.dirac_apply' _ isOpen_Ioi.measurableSet, Set.indicator_apply,
    Set.mem_Ioi, Pi.one_apply]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- Real-valued bridge identity `μ_n.real((t, ∞)) = N_n(t)`. -/
theorem stepMeasure_real_Ioi_eq_largeStepCount (η : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    (stepMeasure η n).real (Set.Ioi t) = (largeStepCount η n t : ℝ) := by
  rw [MeasureTheory.measureReal_def, stepMeasure_Ioi_eq_largeStepCount, ENNReal.toReal_natCast]

/-- Under `IsPosSchedule η`, all `n` stepsizes exceed `0`, so `N_n(0) = n`. -/
theorem largeStepCount_zero {η : ℕ → ℝ} (hη : IsPosSchedule η) (n : ℕ) :
    largeStepCount η n 0 = n := by
  rw [largeStepCount_def, Finset.filter_true_of_mem]
  · simp
  · intro k hk; exact hη k (Finset.mem_Icc.1 hk).1

/-- For `1 ≤ n` and `t ≥ stepMax η n`, no stepsize exceeds `t`, so `N_n(t) = 0`. -/
theorem largeStepCount_eq_zero_of_ge_stepMax {η : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : stepMax η n ≤ t) : largeStepCount η n t = 0 := by
  rw [largeStepCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk; exact not_lt.2 ((stepMax_le_iff η hn t).1 ht k hk)

/-- Trivial upper bound `N_n(t) ≤ n` for every `t : ℝ`. -/
theorem largeStepCount_le (η : ℕ → ℝ) (n : ℕ) (t : ℝ) : largeStepCount η n t ≤ n := by
  rw [largeStepCount_def]; exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Antitonicity of `N_n(t)` in the threshold `t`. -/
theorem largeStepCount_antitone (η : ℕ → ℝ) (n : ℕ) : Antitone (largeStepCount η n) := by
  intro t₁ t₂ hle; rw [largeStepCount_def, largeStepCount_def]
  refine Finset.card_le_card fun k hk ↦ ?_
  simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hle.trans_lt hk.2⟩

end CountingMeasure

end Papers.arxiv_2607_02053
