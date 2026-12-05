module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Zero-error expectation
   equals amortized query complexity", arXiv:2608.04152, https://arxiv.org/abs/2608.04152.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Computability.QueryComplexity.Randomized.DistributionalCost
public import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2608_04152.TreeSimplex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Complexity Measures and Preliminary Tools (`arXiv:2608.04152`)

Complexity measures, basic inequalities, canonical `Cslib` bridges, and preliminary tools from
Section 2 (`Preliminaries_revised.tex`) of Daiki Suruga, *Zero-error expectation equals amortized
query complexity* (`arXiv:2608.04152`).

## Main definitions

* `abortErrorProb`, `abortProb`, `distAbortErrorProb`, `distAbortProb`: pointwise and
  distributional error and abort probabilities for algorithms with optional aborts.
* `relErrorProb`, `distRelErrorProb`, `detRelErrorProb`: error probabilities for non-aborting
  randomized and deterministic algorithms computing a relation.
* `distExpectedCost`, `distSecondMoment`, `costStdDev`: expected query cost and standard
  deviation `σ(A, μ)`.
* `ValidDistAbort`, `ValidRandAbort`, `ValidDist`, `ValidRand`: admissibility sets
  `[f, μ, ε, δ]`, `[f, ε, δ]`, `[f, μ, ε]`, and `[f, ε]`.
* `expDistAbortComplexity`, `expDistComplexity`, `expRandComplexity`, `distWorstComplexity`,
  `randWorstComplexity`, `detRelComplexity`: expected and worst-case distributional, randomized,
  and deterministic query complexity measures.

## Main results

* `exists_det_eq_expDistComplexity_zero`: attainment of `D̄^μ_0(f)` by a deterministic decision
  tree of depth at most `Fintype.card ι`.
* `detRelComplexity_eq_complexity`, `randWorstComplexity_eq_randomizedComplexity`,
  `expRandComplexity_zero_eq_zeroErrorComplexity`: exact bridges to `Cslib` query complexity.
* `exists_max_distExpectedCost`, `exists_max_costStdDev` (`Fact_conti_expe`): compactness
  attainment of maximum expected cost and standard deviation.
* `expDistComplexity_sub_le_expDistAbortComplexity` (`Lem_abort`):
  `D̄^μ_{ε, 0}(f) - δ R̄_0(f) ≤ D̄^μ_{ε, δ}(f)`.
-/

public section

namespace Papers.arxiv_2608_04152

open Cslib Convexity Finset
open scoped BigOperators NNReal

/-! ### Error probabilities, expected cost, and complexity measures -/

section ComplexityDefs

variable {ι Z : Type*}

/-- Pointwise error probability of a randomized algorithm with optional aborts: an abort (`none`)
is not counted as an error. -/
noncomputable def abortErrorProb (A : RandomizedDecisionTree ι (Option Z))
    (f : (ι → Bool) → Z → Prop) (x : ι → Bool) : ℝ := by
  classical
  exact A.weights.sum fun t w ↦
    w * if (match t.eval x with | some z => ¬ f x z | none => false) then 1 else 0

/-- Pointwise abort probability of a randomized algorithm with optional aborts. -/
noncomputable def abortProb (A : RandomizedDecisionTree ι (Option Z)) (x : ι → Bool) : ℝ := by
  classical
  exact A.weights.sum fun t w ↦ w * if t.eval x = none then 1 else 0

/-- Distributional error probability under `μ` of a randomized algorithm with optional aborts. -/
noncomputable def distAbortErrorProb (A : RandomizedDecisionTree ι (Option Z))
    (μ : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → Z → Prop) : ℝ :=
  μ.weights.sum fun x w ↦ w * abortErrorProb A f x

/-- Distributional abort probability under `μ` of a randomized algorithm with optional aborts. -/
noncomputable def distAbortProb (A : RandomizedDecisionTree ι (Option Z))
    (μ : StdSimplex ℝ (ι → Bool)) : ℝ :=
  μ.weights.sum fun x w ↦ w * abortProb A x

/-- Pointwise error probability of a non-aborting randomized algorithm for a relation `f`. -/
noncomputable def relErrorProb (A : RandomizedDecisionTree ι Z)
    (f : (ι → Bool) → Z → Prop) (x : ι → Bool) : ℝ := by
  classical
  exact A.weights.sum fun t w ↦ w * if f x (t.eval x) then 0 else 1

/-- Distributional error probability under `μ` of a non-aborting randomized algorithm for `f`. -/
noncomputable def distRelErrorProb (A : RandomizedDecisionTree ι Z)
    (μ : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → Z → Prop) : ℝ :=
  μ.weights.sum fun x w ↦ w * relErrorProb A f x

/-- Distributional error probability under `μ` of a deterministic decision tree for `f`. -/
noncomputable def detRelErrorProb (t : DecisionTree ι Z)
    (μ : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → Z → Prop) : ℝ := by
  classical
  exact μ.weights.sum fun x w ↦ w * if f x (t.eval x) then 0 else 1

/-- Expected query cost of a randomized algorithm under input distribution `μ`. -/
noncomputable def distExpectedCost {β : Type*} (A : RandomizedDecisionTree ι β)
    (μ : StdSimplex ℝ (ι → Bool)) : ℝ :=
  μ.weights.sum fun x w ↦ w * A.expectedCost x

/-- Second moment of the query cost of `A` under input distribution `μ`. -/
noncomputable def distSecondMoment {β : Type*} (A : RandomizedDecisionTree ι β)
    (μ : StdSimplex ℝ (ι → Bool)) : ℝ :=
  μ.weights.sum fun x w ↦ w * (A.weights.sum fun t v ↦ v * (t.cost x : ℝ) ^ 2)

/-- Standard deviation `σ(A, μ)` of the query cost of `A` under input distribution `μ`. -/
noncomputable def costStdDev {β : Type*} (A : RandomizedDecisionTree ι β)
    (μ : StdSimplex ℝ (ι → Bool)) : ℝ :=
  Real.sqrt (distSecondMoment A μ - (distExpectedCost A μ) ^ 2)

/-- Admissibility `[f, μ, ε, δ]` for distributional algorithms with aborts. -/
@[expose] def ValidDistAbort (A : RandomizedDecisionTree ι (Option Z))
    (f : (ι → Bool) → Z → Prop) (μ : StdSimplex ℝ (ι → Bool)) (ε δ : ℝ) : Prop :=
  distAbortErrorProb A μ f ≤ ε ∧ distAbortProb A μ ≤ δ

/-- Admissibility `[f, ε, δ]` for worst-case-error randomized algorithms with aborts. -/
@[expose] def ValidRandAbort (A : RandomizedDecisionTree ι (Option Z))
    (f : (ι → Bool) → Z → Prop) (X : Set (ι → Bool)) (ε δ : ℝ) : Prop :=
  ∀ x ∈ X, abortErrorProb A f x ≤ ε ∧ abortProb A x ≤ δ

/-- Admissibility `[f, μ, ε]` for non-aborting distributional algorithms. -/
@[expose] def ValidDist (A : RandomizedDecisionTree ι Z)
    (f : (ι → Bool) → Z → Prop) (μ : StdSimplex ℝ (ι → Bool)) (ε : ℝ) : Prop :=
  distRelErrorProb A μ f ≤ ε

/-- Admissibility `[f, ε]` for non-aborting randomized algorithms on domain `X`. -/
@[expose] def ValidRand (A : RandomizedDecisionTree ι Z)
    (f : (ι → Bool) → Z → Prop) (X : Set (ι → Bool)) (ε : ℝ) : Prop :=
  ∀ x ∈ X, relErrorProb A f x ≤ ε

/-- Distributional expected query complexity `D̄^μ_{ε, δ}(f)` with error `ε` and abort bound `δ`. -/
noncomputable def expDistAbortComplexity (f : (ι → Bool) → Z → Prop)
    (μ : StdSimplex ℝ (ι → Bool)) (ε δ : ℝ) : ℝ :=
  sInf {c : ℝ | ∃ A : RandomizedDecisionTree ι (Option Z),
    ValidDistAbort A f μ ε δ ∧ distExpectedCost A μ = c}

/-- Distributional expected query complexity `D̄^μ_ε(f) := D̄^μ_{ε, 0}(f)` without aborts. -/
@[expose] noncomputable def expDistComplexity (f : (ι → Bool) → Z → Prop)
    (μ : StdSimplex ℝ (ι → Bool)) (ε : ℝ) : ℝ :=
  expDistAbortComplexity f μ ε 0

/-- Randomized expected query complexity `R̄_ε(f)` on domain `X`. -/
noncomputable def expRandComplexity (f : (ι → Bool) → Z → Prop)
    (X : Set (ι → Bool)) (ε : ℝ) : ℝ :=
  sInf {c : ℝ | ∃ A : RandomizedDecisionTree ι Z,
    ValidRand A f X ε ∧ ∀ x ∈ X, A.expectedCost x ≤ c}

/-- Distributional worst-case query complexity `D^μ_ε(f)` (minimum worst-case cost over
`supp(μ)` of a deterministic decision tree with distributional error `≤ ε`). -/
noncomputable def distWorstComplexity (f : (ι → Bool) → Z → Prop)
    (μ : StdSimplex ℝ (ι → Bool)) (ε : ℝ) : ℕ :=
  sInf {d : ℕ | ∃ t : DecisionTree ι Z,
    detRelErrorProb t μ f ≤ ε ∧ ∀ x ∈ μ.weights.support, t.cost x ≤ d}

/-- Randomized worst-case query complexity `R_ε(f)` on domain `X`. -/
noncomputable def randWorstComplexity (f : (ι → Bool) → Z → Prop)
    (X : Set (ι → Bool)) (ε : ℝ) : ℕ :=
  sInf {d : ℕ | ∃ A : RandomizedDecisionTree ι Z,
    ValidRand A f X ε ∧ ∀ t ∈ A.weights.support, ∀ x ∈ X, t.cost x ≤ d}

/-- Deterministic query complexity `D(f)` of a total relation `f` on domain `X`. -/
noncomputable def detRelComplexity (f : (ι → Bool) → Z → Prop) (X : Set (ι → Bool)) : ℕ :=
  sInf {d : ℕ | ∃ t : DecisionTree ι Z,
    (∀ x ∈ X, f x (t.eval x)) ∧ ∀ x ∈ X, t.cost x ≤ d}

end ComplexityDefs

/-! ### Basic properties of costs, probabilities, and complexity measures -/

section BasicProps

variable {ι Z : Type*}

/-- Sum formula for `abortErrorProb` with any decidable relation. -/
theorem abortErrorProb_eq_sum (A : RandomizedDecisionTree ι (Option Z))
    (f : (ι → Bool) → Z → Prop) (x : ι → Bool) [∀ z, Decidable (f x z)] :
    abortErrorProb A f x = A.weights.sum fun t w ↦
      w * match t.eval x with | some z => if f x z then (0 : ℝ) else 1 | none => 0 := by
  classical
  unfold abortErrorProb
  refine Finsupp.sum_congr fun t _ ↦ congrArg (A.weights t * ·) ?_
  cases t.eval x with
  | none => simp
  | some z => by_cases h : f x z <;> simp [h]

/-- Sum formula for `abortProb`. -/
theorem abortProb_eq_sum (A : RandomizedDecisionTree ι (Option Z)) (x : ι → Bool) :
    abortProb A x = A.weights.sum fun t w ↦ w * if t.eval x = none then 1 else 0 := by
  classical
  unfold abortProb
  rfl

/-- Sum formula for `distAbortErrorProb`. -/
theorem distAbortErrorProb_eq_sum (A : RandomizedDecisionTree ι (Option Z))
    (μ : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → Z → Prop) :
    distAbortErrorProb A μ f = μ.weights.sum fun x w ↦ w * abortErrorProb A f x := by
  unfold distAbortErrorProb
  rfl

/-- Sum formula for `distAbortProb`. -/
theorem distAbortProb_eq_sum (A : RandomizedDecisionTree ι (Option Z))
    (μ : StdSimplex ℝ (ι → Bool)) :
    distAbortProb A μ = μ.weights.sum fun x w ↦ w * abortProb A x := by
  unfold distAbortProb
  rfl

/-- Sum formula for `relErrorProb` with any decidable relation. -/
theorem relErrorProb_eq_sum (A : RandomizedDecisionTree ι Z)
    (f : (ι → Bool) → Z → Prop) (x : ι → Bool) [∀ z, Decidable (f x z)] :
    relErrorProb A f x = A.weights.sum fun t w ↦ w * if f x (t.eval x) then 0 else 1 := by
  classical
  unfold relErrorProb
  refine Finsupp.sum_congr fun t _ ↦ congrArg (A.weights t * ·) ?_
  congr 1

/-- Sum formula for `distRelErrorProb`. -/
theorem distRelErrorProb_eq_sum (A : RandomizedDecisionTree ι Z)
    (μ : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → Z → Prop) :
    distRelErrorProb A μ f = μ.weights.sum fun x w ↦ w * relErrorProb A f x := by
  unfold distRelErrorProb
  rfl

/-- Sum formula for `detRelErrorProb`. -/
theorem detRelErrorProb_eq_sum (t : DecisionTree ι Z)
    (μ : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → Z → Prop)
    [∀ x z, Decidable (f x z)] :
    detRelErrorProb t μ f = μ.weights.sum fun x w ↦ w * if f x (t.eval x) then 0 else 1 := by
  classical
  unfold detRelErrorProb
  refine Finsupp.sum_congr fun x _ ↦ congrArg (μ.weights x * ·) ?_
  congr 1

/-- Sum formula for `distExpectedCost`. -/
theorem distExpectedCost_eq_sum {β : Type*} (A : RandomizedDecisionTree ι β)
    (μ : StdSimplex ℝ (ι → Bool)) :
    distExpectedCost A μ = μ.weights.sum fun x w ↦ w * A.expectedCost x := by
  unfold distExpectedCost
  rfl

/-- Sum formula for `distSecondMoment`. -/
theorem distSecondMoment_eq_sum {β : Type*} (A : RandomizedDecisionTree ι β)
    (μ : StdSimplex ℝ (ι → Bool)) :
    distSecondMoment A μ =
      μ.weights.sum fun x w ↦ w * (A.weights.sum fun t v ↦ v * (t.cost x : ℝ) ^ 2) := by
  unfold distSecondMoment
  rfl

/-- Formula for `costStdDev`. -/
theorem costStdDev_eq_sqrt {β : Type*} (A : RandomizedDecisionTree ι β)
    (μ : StdSimplex ℝ (ι → Bool)) :
    costStdDev A μ = Real.sqrt (distSecondMoment A μ - (distExpectedCost A μ) ^ 2) := by
  unfold costStdDev
  rfl

/-- `abortErrorProb` of a `simplexBind`. -/
theorem abortErrorProb_simplexBind {α : Type*} (p : StdSimplex ℝ α)
    (k : α → RandomizedDecisionTree ι (Option Z)) (f : (ι → Bool) → Z → Prop) (x : ι → Bool) :
    abortErrorProb (simplexBind p k) f x =
      p.weights.sum fun a w ↦ w * abortErrorProb (k a) f x := by
  classical
  rw [abortErrorProb_eq_sum, sum_weights_simplexBind]
  refine Finsupp.sum_congr fun a _ ↦ congrArg (p.weights a * ·) ?_
  rw [abortErrorProb_eq_sum]

/-- `abortProb` of a `simplexBind`. -/
theorem abortProb_simplexBind {α : Type*} (p : StdSimplex ℝ α)
    (k : α → RandomizedDecisionTree ι (Option Z)) (x : ι → Bool) :
    abortProb (simplexBind p k) x = p.weights.sum fun a w ↦ w * abortProb (k a) x := by
  rw [abortProb_eq_sum, sum_weights_simplexBind]
  refine Finsupp.sum_congr fun a _ ↦ congrArg (p.weights a * ·) ?_
  rw [abortProb_eq_sum]

/-- `expectedCost` of a `simplexBind`. -/
theorem expectedCost_simplexBind {α β : Type*} (p : StdSimplex ℝ α)
    (k : α → RandomizedDecisionTree ι β) (x : ι → Bool) :
    RandomizedDecisionTree.expectedCost (simplexBind p k) x =
      p.weights.sum fun a w ↦ w * (k a).expectedCost x := by
  rw [RandomizedDecisionTree.expectedCost_eq_sum, sum_weights_simplexBind]
  refine Finsupp.sum_congr fun a _ ↦ congrArg (p.weights a * ·) ?_
  rw [RandomizedDecisionTree.expectedCost_eq_sum]

/-- `relErrorProb` of a `simplexBind`. -/
theorem relErrorProb_simplexBind {α : Type*} (p : StdSimplex ℝ α)
    (k : α → RandomizedDecisionTree ι Z) (f : (ι → Bool) → Z → Prop) (x : ι → Bool) :
    relErrorProb (simplexBind p k) f x = p.weights.sum fun a w ↦ w * relErrorProb (k a) f x := by
  classical
  rw [relErrorProb_eq_sum, sum_weights_simplexBind]
  refine Finsupp.sum_congr fun a _ ↦ congrArg (p.weights a * ·) ?_
  rw [relErrorProb_eq_sum]

/-- `abortErrorProb` of a singleton tree. -/
theorem abortErrorProb_single (t : DecisionTree ι (Option Z))
    (f : (ι → Bool) → Z → Prop) (x : ι → Bool) [∀ z, Decidable (f x z)] :
    abortErrorProb (StdSimplex.single t) f x =
      match t.eval x with | some z => if f x z then (0 : ℝ) else 1 | none => 0 := by
  rw [abortErrorProb_eq_sum, StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _),
    one_mul]

/-- `abortProb` of a singleton tree. -/
theorem abortProb_single (t : DecisionTree ι (Option Z)) (x : ι → Bool) :
    abortProb (StdSimplex.single t) x = if t.eval x = none then 1 else 0 := by
  rw [abortProb_eq_sum, StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _), one_mul]

/-- Nonnegativity of `abortErrorProb`. -/
theorem abortErrorProb_nonneg (A : RandomizedDecisionTree ι (Option Z))
    (f : (ι → Bool) → Z → Prop) (x : ι → Bool) :
    0 ≤ abortErrorProb A f x := by
  classical
  exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (A.weights_nonneg t) (by split_ifs <;> norm_num)

/-- Nonnegativity of `abortProb`. -/
theorem abortProb_nonneg (A : RandomizedDecisionTree ι (Option Z)) (x : ι → Bool) :
    0 ≤ abortProb A x := by
  classical
  exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (A.weights_nonneg t) (by split_ifs <;> norm_num)

/-- `abortProb` is at most `1`. -/
theorem abortProb_le_one (A : RandomizedDecisionTree ι (Option Z)) (x : ι → Bool) :
    abortProb A x ≤ 1 := by
  classical
  exact StdSimplex.sum_mul_le_of_forall_le fun t _ ↦ by split_ifs <;> norm_num

/-- Nonnegativity of `distAbortErrorProb`. -/
theorem distAbortErrorProb_nonneg (A : RandomizedDecisionTree ι (Option Z))
    (μ : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → Z → Prop) :
    0 ≤ distAbortErrorProb A μ f :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (μ.weights_nonneg x) (abortErrorProb_nonneg A f x)

/-- Nonnegativity of `distAbortProb`. -/
theorem distAbortProb_nonneg (A : RandomizedDecisionTree ι (Option Z))
    (μ : StdSimplex ℝ (ι → Bool)) :
    0 ≤ distAbortProb A μ :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (μ.weights_nonneg x) (abortProb_nonneg A x)

/-- Nonnegativity of `relErrorProb`. -/
theorem relErrorProb_nonneg (A : RandomizedDecisionTree ι Z)
    (f : (ι → Bool) → Z → Prop) (x : ι → Bool) :
    0 ≤ relErrorProb A f x := by
  classical
  exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (A.weights_nonneg t) (by split_ifs <;> norm_num)

/-- `relErrorProb` is at most `1`. -/
theorem relErrorProb_le_one (A : RandomizedDecisionTree ι Z)
    (f : (ι → Bool) → Z → Prop) (x : ι → Bool) :
    relErrorProb A f x ≤ 1 := by
  classical
  exact StdSimplex.sum_mul_le_of_forall_le fun t _ ↦ by split_ifs <;> norm_num

/-- Pointwise error of a deterministic tree as a singleton randomized tree. -/
theorem relErrorProb_single (t : DecisionTree ι Z) (f : (ι → Bool) → Z → Prop) (x : ι → Bool)
    [Decidable (f x (t.eval x))] :
    relErrorProb (StdSimplex.single t) f x = if f x (t.eval x) then 0 else 1 := by
  classical
  rw [relErrorProb, StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _), one_mul]
  congr 1

/-- If `f x (t.eval x)` holds, the singleton randomized tree has error `0` on `x`. -/
theorem relErrorProb_single_of_pos {t : DecisionTree ι Z} {f : (ι → Bool) → Z → Prop}
    {x : ι → Bool} (h : f x (t.eval x)) :
    relErrorProb (StdSimplex.single t) f x = 0 := by
  classical
  rw [relErrorProb_single, ite_eq_left h]

/-- Nonnegativity of `distRelErrorProb`. -/
theorem distRelErrorProb_nonneg (A : RandomizedDecisionTree ι Z)
    (μ : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → Z → Prop) :
    0 ≤ distRelErrorProb A μ f :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (μ.weights_nonneg x) (relErrorProb_nonneg A f x)

/-- Nonnegativity of `detRelErrorProb`. -/
theorem detRelErrorProb_nonneg (t : DecisionTree ι Z)
    (μ : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → Z → Prop) :
    0 ≤ detRelErrorProb t μ f := by
  classical
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (μ.weights_nonneg x) (by split_ifs <;> norm_num)

/-- Nonnegativity of `distExpectedCost`. -/
theorem distExpectedCost_nonneg {β : Type*} (A : RandomizedDecisionTree ι β)
    (μ : StdSimplex ℝ (ι → Bool)) :
    0 ≤ distExpectedCost A μ :=
  Finset.sum_nonneg fun x _ ↦
    mul_nonneg (μ.weights_nonneg x) RandomizedDecisionTree.expectedCost_nonneg

/-- `distExpectedCost` equals the `A`-average of `DecisionTree.distributionalCost`. -/
theorem distExpectedCost_eq_sum_trees {β : Type*} (A : RandomizedDecisionTree ι β)
    (μ : StdSimplex ℝ (ι → Bool)) :
    distExpectedCost A μ = A.weights.sum fun t w ↦ w * t.distributionalCost μ := by
  simp only [distExpectedCost, RandomizedDecisionTree.expectedCost_eq_sum,
    DecisionTree.distributionalCost_eq_sum, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _

/-- `distExpectedCost` of a single deterministic tree equals `t.distributionalCost μ`. -/
@[simp] theorem distExpectedCost_single {β : Type*} (t : DecisionTree ι β)
    (μ : StdSimplex ℝ (ι → Bool)) :
    distExpectedCost (StdSimplex.single t) μ = t.distributionalCost μ := by
  rw [distExpectedCost_eq_sum_trees, StdSimplex.weights_single,
    Finsupp.sum_single_index (zero_mul _), one_mul]

/-- `distExpectedCost` of a uniform upper bound on `A.expectedCost` over `supp(μ)`. -/
theorem distExpectedCost_le_of_forall_le {β : Type*} (A : RandomizedDecisionTree ι β)
    (μ : StdSimplex ℝ (ι → Bool)) {c : ℝ} (hc : ∀ x ∈ μ.weights.support, A.expectedCost x ≤ c) :
    distExpectedCost A μ ≤ c :=
  StdSimplex.sum_mul_le_of_forall_le hc

/-- `distRelErrorProb` of a single deterministic tree equals `detRelErrorProb`. -/
@[simp] theorem distRelErrorProb_single (t : DecisionTree ι Z)
    (μ : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → Z → Prop) :
    distRelErrorProb (StdSimplex.single t) μ f = detRelErrorProb t μ f := by
  classical
  simp only [distRelErrorProb, detRelErrorProb]
  refine Finsupp.sum_congr fun x _ ↦ congrArg (μ.weights x * ·) ?_
  exact relErrorProb_single t f x

/-- Post-processing the output of a randomized tree does not change expected cost. -/
@[simp] theorem expectedCost_mapOutput {α γ : Type*} (g : α → γ)
    (A : RandomizedDecisionTree ι α) (x : ι → Bool) :
    (RandomizedDecisionTree.mapOutput g A).expectedCost x = A.expectedCost x := by
  rw [RandomizedDecisionTree.mapOutput, RandomizedDecisionTree.mapTree,
    RandomizedDecisionTree.expectedCost_map, RandomizedDecisionTree.expectedCost_eq_sum]
  simp only [cost_map]

/-- Post-processing does not change distributional expected cost. -/
@[simp] theorem distExpectedCost_mapOutput {α γ : Type*} (g : α → γ)
    (A : RandomizedDecisionTree ι α) (μ : StdSimplex ℝ (ι → Bool)) :
    distExpectedCost (RandomizedDecisionTree.mapOutput g A) μ = distExpectedCost A μ := by
  simp only [distExpectedCost, expectedCost_mapOutput]

/-- Embedding a non-aborting randomized algorithm into aborting algorithms via `Option.some`. -/
noncomputable def liftAbort (A : RandomizedDecisionTree ι Z) :
    RandomizedDecisionTree ι (Option Z) :=
  RandomizedDecisionTree.mapOutput some A

/-- `liftAbort A` has zero abort probability on every input. -/
@[simp] theorem abortProb_liftAbort (A : RandomizedDecisionTree ι Z) (x : ι → Bool) :
    abortProb (liftAbort A) x = 0 := by
  classical
  simp only [abortProb, liftAbort, RandomizedDecisionTree.mapOutput,
    RandomizedDecisionTree.mapTree, sum_weights_map, DecisionTree.eval_map]
  simp

/-- `liftAbort A` has zero distributional abort probability. -/
@[simp] theorem distAbortProb_liftAbort (A : RandomizedDecisionTree ι Z)
    (μ : StdSimplex ℝ (ι → Bool)) :
    distAbortProb (liftAbort A) μ = 0 := by
  simp [distAbortProb]

/-- `liftAbort A` has the same pointwise error probability as `A`. -/
@[simp] theorem abortErrorProb_liftAbort (A : RandomizedDecisionTree ι Z)
    (f : (ι → Bool) → Z → Prop) (x : ι → Bool) :
    abortErrorProb (liftAbort A) f x = relErrorProb A f x := by
  classical
  simp only [abortErrorProb, relErrorProb, liftAbort, RandomizedDecisionTree.mapOutput,
    RandomizedDecisionTree.mapTree, sum_weights_map, DecisionTree.eval_map]
  refine Finsupp.sum_congr fun t _ ↦ ?_
  by_cases h : f x (t.eval x) <;> simp [h]

/-- `liftAbort A` has the same distributional error probability as `A`. -/
@[simp] theorem distAbortErrorProb_liftAbort (A : RandomizedDecisionTree ι Z)
    (μ : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → Z → Prop) :
    distAbortErrorProb (liftAbort A) μ f = distRelErrorProb A μ f := by
  simp [distAbortErrorProb, distRelErrorProb]

/-- `liftAbort A` has the same distributional expected cost as `A`. -/
@[simp] theorem distExpectedCost_liftAbort (A : RandomizedDecisionTree ι Z)
    (μ : StdSimplex ℝ (ι → Bool)) :
    distExpectedCost (liftAbort A) μ = distExpectedCost A μ :=
  distExpectedCost_mapOutput some A μ

/-- If `distAbortProb A μ = 0`, then no tree in `supp(A)` aborts on any input in `supp(μ)`. -/
theorem eval_ne_none_of_distAbortProb_eq_zero {A : RandomizedDecisionTree ι (Option Z)}
    {μ : StdSimplex ℝ (ι → Bool)} (h : distAbortProb A μ = 0)
    {x : ι → Bool} (hx : x ∈ μ.weights.support) {t : DecisionTree ι (Option Z)}
    (ht : t ∈ A.weights.support) : t.eval x ≠ none := by
  classical
  have hx0 : abortProb A x = 0 := by
    have hsum : ∑ y ∈ μ.weights.support, μ.weights y * abortProb A y = 0 := h
    rw [Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg (μ.weights_nonneg y) (abortProb_nonneg A y)] at hsum
    exact (mul_eq_zero.mp (hsum x hx)).resolve_left (Finsupp.mem_support_iff.mp hx)
  have ht0 : ∑ s ∈ A.weights.support, A.weights s * (if s.eval x = none then 1 else 0) = 0 := hx0
  rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
    mul_nonneg (A.weights_nonneg s) (by split_ifs <;> norm_num)] at ht0
  have h1 := (mul_eq_zero.mp (ht0 t ht)).resolve_left (Finsupp.mem_support_iff.mp ht)
  intro heq
  simp [heq] at h1

/-- Replacing abort leaves with a default `z₀ : Z` turns a zero-abort algorithm into a
non-aborting algorithm with identical error and cost under `μ`. -/
theorem exists_validDist_of_validDistAbort_zero [Nonempty Z]
    {A : RandomizedDecisionTree ι (Option Z)} {f : (ι → Bool) → Z → Prop}
    {μ : StdSimplex ℝ (ι → Bool)} {ε : ℝ} (hA : ValidDistAbort A f μ ε 0) :
    ∃ B : RandomizedDecisionTree ι Z, ValidDist B f μ ε ∧
      distExpectedCost B μ = distExpectedCost A μ := by
  classical
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have hab0 : distAbortProb A μ = 0 := le_antisymm hA.2 (distAbortProb_nonneg A μ)
  let B : RandomizedDecisionTree ι Z := RandomizedDecisionTree.mapOutput (fun o ↦ o.getD z₀) A
  refine ⟨B, ?_, distExpectedCost_mapOutput _ A μ⟩
  have herr : distRelErrorProb B μ f = distAbortErrorProb A μ f := by
    simp only [distRelErrorProb, distAbortErrorProb, Finsupp.sum]
    refine Finset.sum_congr rfl fun x hx ↦ congrArg (μ.weights x * ·) ?_
    have hpt : relErrorProb B f x = A.weights.sum fun t w ↦
        w * if f x ((t.eval x).getD z₀) then 0 else 1 := by
      rw [relErrorProb, show B = A.map (DecisionTree.map fun o ↦ o.getD z₀) from rfl,
        sum_weights_map]
      simp only [DecisionTree.eval_map]
    rw [hpt, abortErrorProb, Finsupp.sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hne := eval_ne_none_of_distAbortProb_eq_zero hab0 hx ht
    cases hte : t.eval x with
    | none => exact absurd hte hne
    | some z =>
      simp only [Option.getD_some]
      by_cases hf : f x z <;> simp [hf]
  exact herr.le.trans hA.1

/-- Pointwise abort error probability of a convex mixture. -/
theorem abortErrorProb_simplexMix (A B : RandomizedDecisionTree ι (Option Z))
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (f : (ι → Bool) → Z → Prop) (x : ι → Bool) :
    abortErrorProb (simplexMix A B h0 h1) f x =
      lam * abortErrorProb A f x + (1 - lam) * abortErrorProb B f x := by
  classical
  exact sum_weights_simplexMix A B h0 h1 _

/-- Pointwise abort probability of a convex mixture. -/
theorem abortProb_simplexMix (A B : RandomizedDecisionTree ι (Option Z))
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x : ι → Bool) :
    abortProb (simplexMix A B h0 h1) x = lam * abortProb A x + (1 - lam) * abortProb B x := by
  classical
  exact sum_weights_simplexMix A B h0 h1 _

/-- Pointwise expected cost of a convex mixture. -/
theorem expectedCost_simplexMix {β : Type*} (A B : RandomizedDecisionTree ι β)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x : ι → Bool) :
    RandomizedDecisionTree.expectedCost (simplexMix A B h0 h1) x =
      lam * A.expectedCost x + (1 - lam) * B.expectedCost x := by
  simp only [RandomizedDecisionTree.expectedCost_eq_sum]
  exact sum_weights_simplexMix A B h0 h1 _

/-- `distAbortErrorProb` of a convex mixture is the convex combination of the errors. -/
theorem distAbortErrorProb_simplexMix (A B : RandomizedDecisionTree ι (Option Z))
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (μ : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → Z → Prop) :
    distAbortErrorProb (simplexMix A B h0 h1) μ f =
      lam * distAbortErrorProb A μ f + (1 - lam) * distAbortErrorProb B μ f := by
  simp only [distAbortErrorProb, abortErrorProb_simplexMix, Finsupp.sum, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- `distAbortProb` of a convex mixture is the convex combination of the abort probabilities. -/
theorem distAbortProb_simplexMix (A B : RandomizedDecisionTree ι (Option Z))
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (μ : StdSimplex ℝ (ι → Bool)) :
    distAbortProb (simplexMix A B h0 h1) μ =
      lam * distAbortProb A μ + (1 - lam) * distAbortProb B μ := by
  simp only [distAbortProb, abortProb_simplexMix, Finsupp.sum, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- `distExpectedCost` of a convex mixture is the convex combination of the expected costs. -/
theorem distExpectedCost_simplexMix {β : Type*} (A B : RandomizedDecisionTree ι β)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (μ : StdSimplex ℝ (ι → Bool)) :
    distExpectedCost (simplexMix A B h0 h1) μ =
      lam * distExpectedCost A μ + (1 - lam) * distExpectedCost B μ := by
  simp only [distExpectedCost, expectedCost_simplexMix, Finsupp.sum, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- `relErrorProb` of a convex mixture is the convex combination of the error probabilities. -/
theorem relErrorProb_simplexMix (A B : RandomizedDecisionTree ι Z)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (f : (ι → Bool) → Z → Prop) (x : ι → Bool) :
    relErrorProb (simplexMix A B h0 h1) f x =
      lam * relErrorProb A f x + (1 - lam) * relErrorProb B f x := by
  classical
  exact sum_weights_simplexMix A B h0 h1 _

/-- Existence of a deterministic zero-error decision tree of depth at most `card ι` for any total
relation `f` on `X`. -/
theorem exists_det_zero_error [Fintype ι] {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    (hX : X.Nonempty) (hf : TotalOn f X) :
    ∃ t : DecisionTree ι Z, (∀ x ∈ X, f x (t.eval x)) ∧ t.depth ≤ Fintype.card ι := by
  classical
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨z₀, _⟩ := hf x₀ hx₀
  let g : (ι → Bool) → Z := fun x ↦ if hx : x ∈ X then (hf x hx).choose else z₀
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes g
  refine ⟨t, fun x hx ↦ ?_, hd⟩
  have htx : t.eval x = g x := ht x
  rw [htx]
  simp only [g, dite_eq_left hx]
  exact (hf x hx).choose_spec

/-- Existence of a deterministic zero-error decision tree for any `μ` supported on `X`. -/
theorem exists_det_zero_error_dist [Fintype ι] {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X) :
    ∃ t : DecisionTree ι Z, detRelErrorProb t μ f = 0 ∧ t.depth ≤ Fintype.card ι := by
  classical
  obtain ⟨x₀, hx₀⟩ := μ.support_weights_nonempty
  obtain ⟨t, ht, hd⟩ := exists_det_zero_error ⟨x₀, hμ x₀ hx₀⟩ hf
  refine ⟨t, ?_, hd⟩
  simp only [detRelErrorProb, Finsupp.sum]
  exact Finset.sum_eq_zero fun x hx ↦ by simp [ht x (hμ x hx)]

/-- Nonemptiness of the feasible set defining `expDistAbortComplexity`. -/
theorem expDistAbortComplexity_nonempty [Finite ι] {f : (ι → Bool) → Z → Prop}
    {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    {c : ℝ | ∃ A : RandomizedDecisionTree ι (Option Z),
      ValidDistAbort A f μ ε δ ∧ distExpectedCost A μ = c}.Nonempty := by
  have := Fintype.ofFinite ι
  obtain ⟨t, ht, _⟩ := exists_det_zero_error_dist hμ hf
  refine ⟨distExpectedCost (liftAbort (StdSimplex.single t)) μ,
    liftAbort (StdSimplex.single t), ⟨?_, ?_⟩, rfl⟩
  · rw [distAbortErrorProb_liftAbort, distRelErrorProb_single, ht]; exact hε
  · rw [distAbortProb_liftAbort]; exact hδ

/-- Lower bound `0` for `expDistAbortComplexity` feasible set. -/
theorem expDistAbortComplexity_bddBelow (f : (ι → Bool) → Z → Prop)
    (μ : StdSimplex ℝ (ι → Bool)) (ε δ : ℝ) :
    BddBelow {c : ℝ | ∃ A : RandomizedDecisionTree ι (Option Z),
      ValidDistAbort A f μ ε δ ∧ distExpectedCost A μ = c} :=
  ⟨0, fun _ ⟨A, _, hc⟩ ↦ hc ▸ distExpectedCost_nonneg A μ⟩

/-- `expDistAbortComplexity` is bounded by the cost of any valid algorithm. -/
theorem expDistAbortComplexity_le {f : (ι → Bool) → Z → Prop} {μ : StdSimplex ℝ (ι → Bool)}
    {ε δ : ℝ} {A : RandomizedDecisionTree ι (Option Z)} (hA : ValidDistAbort A f μ ε δ) :
    expDistAbortComplexity f μ ε δ ≤ distExpectedCost A μ :=
  csInf_le (expDistAbortComplexity_bddBelow f μ ε δ) ⟨A, hA, rfl⟩

/-- `expDistAbortComplexity` is nonnegative. -/
theorem expDistAbortComplexity_nonneg [Finite ι] {f : (ι → Bool) → Z → Prop}
    {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    0 ≤ expDistAbortComplexity f μ ε δ :=
  le_csInf (expDistAbortComplexity_nonempty hμ hf hε hδ) fun _ ⟨A, _, hc⟩ ↦
    hc ▸ distExpectedCost_nonneg A μ

/-- `expDistAbortComplexity` is at most `Fintype.card ι`. -/
theorem expDistAbortComplexity_le_card [Fintype ι] {f : (ι → Bool) → Z → Prop}
    {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    expDistAbortComplexity f μ ε δ ≤ Fintype.card ι := by
  obtain ⟨t, ht, hd⟩ := exists_det_zero_error_dist hμ hf
  have hvalid : ValidDistAbort (liftAbort (StdSimplex.single t)) f μ ε δ :=
    ⟨by rw [distAbortErrorProb_liftAbort, distRelErrorProb_single, ht]; exact hε,
      by rw [distAbortProb_liftAbort]; exact hδ⟩
  refine (expDistAbortComplexity_le hvalid).trans ?_
  rw [distExpectedCost_liftAbort, distExpectedCost_single, DecisionTree.distributionalCost_eq_sum]
  exact StdSimplex.sum_mul_le_of_forall_le fun x _ ↦
    Nat.cast_le.mpr ((t.cost_le_depth x).trans hd)

/-- Monotonicity (antitonicity) of `expDistAbortComplexity` in `ε` and `δ`. -/
theorem expDistAbortComplexity_anti [Finite ι] {f : (ι → Bool) → Z → Prop}
    {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε₁ ε₂ δ₁ δ₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hδ₁ : 0 ≤ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    expDistAbortComplexity f μ ε₂ δ₂ ≤ expDistAbortComplexity f μ ε₁ δ₁ :=
  csInf_le_csInf (expDistAbortComplexity_bddBelow f μ ε₂ δ₂)
    (expDistAbortComplexity_nonempty hμ hf hε₁ hδ₁)
    fun _ ⟨A, hA, hc⟩ ↦ ⟨A, ⟨hA.1.trans hε, hA.2.trans hδ⟩, hc⟩

/-- Existence of a nearly optimal algorithm for `expDistAbortComplexity`. -/
theorem exists_validDistAbort_cost_lt [Finite ι] {f : (ι → Bool) → Z → Prop}
    {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε δ η : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hη : 0 < η) :
    ∃ A : RandomizedDecisionTree ι (Option Z), ValidDistAbort A f μ ε δ ∧
      distExpectedCost A μ < expDistAbortComplexity f μ ε δ + η := by
  obtain ⟨c, ⟨A, hA, rfl⟩, hc⟩ := exists_lt_of_csInf_lt
    (expDistAbortComplexity_nonempty hμ hf hε hδ) (lt_add_of_pos_right _ hη)
  exact ⟨A, hA, hc⟩

/-- Characterization of `expDistComplexity` using non-aborting algorithms `[f, μ, ε]`. -/
theorem expDistComplexity_eq_sInf_validDist [Finite ι] {f : (ι → Bool) → Z → Prop}
    {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε : ℝ} (hε : 0 ≤ ε) :
    expDistComplexity f μ ε =
      sInf {c : ℝ | ∃ A : RandomizedDecisionTree ι Z, ValidDist A f μ ε ∧
        distExpectedCost A μ = c} := by
  have := Fintype.ofFinite ι
  obtain ⟨x₀, hx₀⟩ := μ.support_weights_nonempty
  obtain ⟨z₀, _⟩ := hf x₀ (hμ x₀ hx₀)
  have : Nonempty Z := ⟨z₀⟩
  have hne : {c : ℝ | ∃ A : RandomizedDecisionTree ι Z, ValidDist A f μ ε ∧
      distExpectedCost A μ = c}.Nonempty := by
    obtain ⟨t, ht, _⟩ := exists_det_zero_error_dist hμ hf
    exact ⟨distExpectedCost (StdSimplex.single t) μ, StdSimplex.single t,
      by rw [ValidDist, distRelErrorProb_single, ht]; exact hε, rfl⟩
  have hbdd : BddBelow {c : ℝ | ∃ A : RandomizedDecisionTree ι Z, ValidDist A f μ ε ∧
      distExpectedCost A μ = c} := ⟨0, fun _ ⟨A, _, hc⟩ ↦ hc ▸ distExpectedCost_nonneg A μ⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne fun _ ⟨A, hA, hc⟩ ↦ ?_
    rw [← hc, ← distExpectedCost_liftAbort]
    exact expDistAbortComplexity_le ⟨by rwa [distAbortErrorProb_liftAbort],
      by rw [distAbortProb_liftAbort]⟩
  · refine le_csInf (expDistAbortComplexity_nonempty hμ hf hε le_rfl) fun _ ⟨A, hA, hc⟩ ↦ ?_
    obtain ⟨B, hB, hcost⟩ := exists_validDist_of_validDistAbort_zero hA
    rw [← hc, ← hcost]
    exact csInf_le hbdd ⟨B, hB, rfl⟩

/-- `expDistComplexity` is bounded by the cost of any valid non-aborting algorithm. -/
theorem expDistComplexity_le {f : (ι → Bool) → Z → Prop} {μ : StdSimplex ℝ (ι → Bool)}
    {ε : ℝ} {A : RandomizedDecisionTree ι Z} (hA : ValidDist A f μ ε) :
    expDistComplexity f μ ε ≤ distExpectedCost A μ := by
  rw [expDistComplexity, ← distExpectedCost_liftAbort]
  exact expDistAbortComplexity_le ⟨by rwa [distAbortErrorProb_liftAbort],
    by rw [distAbortProb_liftAbort]⟩

/-- Existence of a nearly optimal non-aborting algorithm for `expDistComplexity`. -/
theorem exists_validDist_cost_lt [Finite ι] {f : (ι → Bool) → Z → Prop}
    {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) :
    ∃ A : RandomizedDecisionTree ι Z, ValidDist A f μ ε ∧
      distExpectedCost A μ < expDistComplexity f μ ε + η := by
  obtain ⟨x₀, hx₀⟩ := μ.support_weights_nonempty
  obtain ⟨z₀, _⟩ := hf x₀ (hμ x₀ hx₀)
  have : Nonempty Z := ⟨z₀⟩
  obtain ⟨A, hA, hc⟩ := exists_validDistAbort_cost_lt hμ hf hε le_rfl hη
  obtain ⟨B, hB, hcost⟩ := exists_validDist_of_validDistAbort_zero hA
  exact ⟨B, hB, hcost.trans_lt hc⟩

/-- At zero error, `expDistComplexity f μ 0` is attained by a deterministic zero-error tree of
depth at most `Fintype.card ι`. -/
theorem exists_det_eq_expDistComplexity_zero [Fintype ι] [Finite Z]
    {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)}
    (hμ : SupportedOn μ X) (hf : TotalOn f X) :
    ∃ t : DecisionTree ι Z, detRelErrorProb t μ f = 0 ∧ t.depth ≤ Fintype.card ι ∧
      t.distributionalCost μ = expDistComplexity f μ 0 := by
  classical
  let Tset := {t : {t : DecisionTree ι Z // t.depth ≤ Fintype.card ι} //
    detRelErrorProb t.1 μ f = 0}
  have : Finite Tset := by
    have := finite_decisionTree_depth_le (ι := ι) (β := Z) (Fintype.card ι)
    exact Subtype.finite
  obtain ⟨t₀, ht₀, hd₀⟩ := exists_det_zero_error_dist hμ hf
  have : Nonempty Tset := ⟨⟨⟨t₀, hd₀⟩, ht₀⟩⟩
  obtain ⟨tMin, htMin⟩ := Finite.exists_min (fun t : Tset ↦ t.1.1.distributionalCost μ)
  refine ⟨tMin.1.1, tMin.2, tMin.1.2, le_antisymm ?_ ?_⟩
  · have hle : ∀ A : RandomizedDecisionTree ι Z, ValidDist A f μ 0 →
        tMin.1.1.distributionalCost μ ≤ distExpectedCost A μ := by
      intro A hA
      have herr0 : distRelErrorProb A μ f = 0 := le_antisymm hA (distRelErrorProb_nonneg A μ f)
      rw [distExpectedCost_eq_sum_trees]
      obtain ⟨t, ht, htle⟩ := StdSimplex.exists_mem_support_le_sum_mul A
        (fun t ↦ t.distributionalCost μ)
      have hterr : detRelErrorProb t μ f = 0 := by
        have hsum : ∑ x ∈ μ.weights.support, μ.weights x * relErrorProb A f x = 0 := herr0
        rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
          mul_nonneg (μ.weights_nonneg x) (relErrorProb_nonneg A f x)] at hsum
        simp only [detRelErrorProb, Finsupp.sum]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hrx : relErrorProb A f x = 0 :=
          (mul_eq_zero.mp (hsum x hx)).resolve_left (Finsupp.mem_support_iff.mp hx)
        have htsum : ∑ s ∈ A.weights.support,
            A.weights s * (if f x (s.eval x) then 0 else 1) = 0 := hrx
        rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
          mul_nonneg (A.weights_nonneg s) (by split_ifs <;> norm_num)] at htsum
        have hfx : (if f x (t.eval x) then (0 : ℝ) else 1) = 0 :=
          (mul_eq_zero.mp (htsum t ht)).resolve_left (Finsupp.mem_support_iff.mp ht)
        rw [hfx, mul_zero]
      let tp : Tset := ⟨⟨prune t, depth_prune_le_card t⟩, by
        simp only [detRelErrorProb, eval_prune]
        exact hterr⟩
      calc tMin.1.1.distributionalCost μ ≤ (prune t).distributionalCost μ := htMin tp
        _ ≤ t.distributionalCost μ := DecisionTree.distributionalCost_mono (cost_prune_le t) μ
        _ ≤ A.weights.sum fun s w ↦ w * s.distributionalCost μ := htle
    rw [expDistComplexity_eq_sInf_validDist hμ hf le_rfl]
    refine le_csInf ?_ fun _ ⟨A, hA, hc⟩ ↦ hc ▸ hle A hA
    exact ⟨tMin.1.1.distributionalCost μ, StdSimplex.single tMin.1.1,
      by rw [ValidDist, distRelErrorProb_single, tMin.2], by simp⟩
  · simpa using expDistComplexity_le (f := f) (μ := μ) (ε := 0) (A := StdSimplex.single tMin.1.1)
      (by rw [ValidDist, distRelErrorProb_single, tMin.2])

/-- Nonemptiness of the feasible set defining `expRandComplexity`. -/
theorem expRandComplexity_nonempty [Finite ι] {f : (ι → Bool) → Z → Prop}
    {X : Set (ι → Bool)} (hX : X.Nonempty) (hf : TotalOn f X) {ε : ℝ} (hε : 0 ≤ ε) :
    {c : ℝ | ∃ A : RandomizedDecisionTree ι Z,
      ValidRand A f X ε ∧ ∀ x ∈ X, A.expectedCost x ≤ c}.Nonempty := by
  have := Fintype.ofFinite ι
  obtain ⟨t, ht, hd⟩ := exists_det_zero_error hX hf
  refine ⟨(Fintype.card ι : ℝ), StdSimplex.single t,
    fun x hx ↦ (relErrorProb_single_of_pos (ht x hx)).le.trans hε, fun x _ ↦ ?_⟩
  simp only [RandomizedDecisionTree.expectedCost_single]
  exact Nat.cast_le.mpr ((t.cost_le_depth x).trans hd)

/-- Lower bound `0` for `expRandComplexity` feasible set. -/
theorem expRandComplexity_bddBelow {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    (hX : X.Nonempty) (ε : ℝ) :
    BddBelow {c : ℝ | ∃ A : RandomizedDecisionTree ι Z,
      ValidRand A f X ε ∧ ∀ x ∈ X, A.expectedCost x ≤ c} := by
  obtain ⟨x₀, hx₀⟩ := hX
  exact ⟨0, fun _ ⟨A, _, hc⟩ ↦ RandomizedDecisionTree.expectedCost_nonneg.trans (hc x₀ hx₀)⟩

/-- Upper bound on `expRandComplexity` from a valid randomized algorithm. -/
theorem expRandComplexity_le {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)} (hX : X.Nonempty)
    {ε c : ℝ} {A : RandomizedDecisionTree ι Z} (hA : ValidRand A f X ε)
    (hc : ∀ x ∈ X, A.expectedCost x ≤ c) :
    expRandComplexity f X ε ≤ c :=
  csInf_le (expRandComplexity_bddBelow hX ε) ⟨A, hA, hc⟩

/-- Nonnegativity of `expRandComplexity`. -/
theorem expRandComplexity_nonneg [Finite ι] {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    (hX : X.Nonempty) (hf : TotalOn f X) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ expRandComplexity f X ε := by
  obtain ⟨x₀, hx₀⟩ := hX
  exact le_csInf (expRandComplexity_nonempty ⟨x₀, hx₀⟩ hf hε) fun _ ⟨A, _, hc⟩ ↦
    RandomizedDecisionTree.expectedCost_nonneg.trans (hc x₀ hx₀)

/-- `expRandComplexity` is at most `Fintype.card ι`. -/
theorem expRandComplexity_le_card [Fintype ι] {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    (hX : X.Nonempty) (hf : TotalOn f X) {ε : ℝ} (hε : 0 ≤ ε) :
    expRandComplexity f X ε ≤ Fintype.card ι := by
  obtain ⟨t, ht, hd⟩ := exists_det_zero_error hX hf
  refine expRandComplexity_le hX (A := StdSimplex.single t)
    (fun x hx ↦ (relErrorProb_single_of_pos (ht x hx)).le.trans hε) (fun x _ ↦ ?_)
  simp only [RandomizedDecisionTree.expectedCost_single]
  exact Nat.cast_le.mpr ((t.cost_le_depth x).trans hd)

/-- Existence of a nearly optimal algorithm for `expRandComplexity`. -/
theorem exists_validRand_cost_lt [Finite ι] {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    (hX : X.Nonempty) (hf : TotalOn f X) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) :
    ∃ A : RandomizedDecisionTree ι Z, ValidRand A f X ε ∧
      ∀ x ∈ X, A.expectedCost x ≤ expRandComplexity f X ε + η := by
  obtain ⟨c, ⟨A, hA, hc⟩, hlt⟩ := exists_lt_of_csInf_lt
    (expRandComplexity_nonempty hX hf hε) (lt_add_of_pos_right _ hη)
  exact ⟨A, hA, fun x hx ↦ (hc x hx).trans hlt.le⟩

/-- `expDistComplexity f μ ε ≤ expRandComplexity f X ε` for any `μ` supported on `X`. -/
theorem expDistComplexity_le_expRandComplexity [Finite ι] {f : (ι → Bool) → Z → Prop}
    {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε : ℝ} (hε : 0 ≤ ε) :
    expDistComplexity f μ ε ≤ expRandComplexity f X ε := by
  obtain ⟨x₀, hx₀⟩ := μ.support_weights_nonempty
  refine le_csInf (expRandComplexity_nonempty ⟨x₀, hμ x₀ hx₀⟩ hf hε) fun c ⟨A, hA, hc⟩ ↦ ?_
  have hvalid : ValidDist A f μ ε :=
    StdSimplex.sum_mul_le_of_forall_le fun x hx ↦ hA x (hμ x hx)
  exact (expDistComplexity_le hvalid).trans
    (distExpectedCost_le_of_forall_le A μ fun x hx ↦ hc x (hμ x hx))

/-- `expDistComplexity f μ ε ≤ distWorstComplexity f μ ε`. -/
theorem expDistComplexity_le_distWorstComplexity [Finite ι] {f : (ι → Bool) → Z → Prop}
    {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε : ℝ} (hε : 0 ≤ ε) :
    expDistComplexity f μ ε ≤ (distWorstComplexity f μ ε : ℝ) := by
  have := Fintype.ofFinite ι
  have hne : {d : ℕ | ∃ t : DecisionTree ι Z,
      detRelErrorProb t μ f ≤ ε ∧ ∀ x ∈ μ.weights.support, t.cost x ≤ d}.Nonempty := by
    obtain ⟨t, ht, hd⟩ := exists_det_zero_error_dist hμ hf
    exact ⟨Fintype.card ι, t, ht.le.trans hε, fun x _ ↦ (t.cost_le_depth x).trans hd⟩
  obtain ⟨t, ht, hcost⟩ := Nat.sInf_mem hne
  have hvalid : ValidDist (StdSimplex.single t) f μ ε := by
    rwa [ValidDist, distRelErrorProb_single]
  refine (expDistComplexity_le hvalid).trans ?_
  rw [distExpectedCost_single, DecisionTree.distributionalCost_eq_sum]
  exact StdSimplex.sum_mul_le_of_forall_le fun x hx ↦ Nat.cast_le.mpr (hcost x hx)

/-- `expRandComplexity f X ε ≤ randWorstComplexity f X ε`. -/
theorem expRandComplexity_le_randWorstComplexity [Finite ι] {f : (ι → Bool) → Z → Prop}
    {X : Set (ι → Bool)} (hX : X.Nonempty) (hf : TotalOn f X) {ε : ℝ} (hε : 0 ≤ ε) :
    expRandComplexity f X ε ≤ (randWorstComplexity f X ε : ℝ) := by
  have := Fintype.ofFinite ι
  have hne : {d : ℕ | ∃ A : RandomizedDecisionTree ι Z,
      ValidRand A f X ε ∧ ∀ t ∈ A.weights.support, ∀ x ∈ X, t.cost x ≤ d}.Nonempty := by
    obtain ⟨t, ht, hd⟩ := exists_det_zero_error hX hf
    refine ⟨Fintype.card ι, StdSimplex.single t,
      fun x hx ↦ (relErrorProb_single_of_pos (ht x hx)).le.trans hε, fun s hs x _ ↦ ?_⟩
    rw [support_weights_single, Finset.mem_singleton] at hs
    rw [hs]
    exact (t.cost_le_depth x).trans hd
  obtain ⟨A, hA, hcost⟩ := Nat.sInf_mem hne
  refine expRandComplexity_le hX hA fun x hx ↦ ?_
  rw [RandomizedDecisionTree.expectedCost_eq_sum]
  exact StdSimplex.sum_mul_le_of_forall_le fun t ht ↦ Nat.cast_le.mpr (hcost t ht x hx)

/-- `distWorstComplexity` is bounded by the worst-case cost on `supp(μ)` of any valid
deterministic tree. -/
theorem distWorstComplexity_le {f : (ι → Bool) → Z → Prop} {μ : StdSimplex ℝ (ι → Bool)}
    {ε : ℝ} {t : DecisionTree ι Z} {d : ℕ} (ht : detRelErrorProb t μ f ≤ ε)
    (hd : ∀ x ∈ μ.weights.support, t.cost x ≤ d) :
    distWorstComplexity f μ ε ≤ d :=
  Nat.sInf_le ⟨t, ht, hd⟩

/-- `distWorstComplexity` is at most `Fintype.card ι`. -/
theorem distWorstComplexity_le_card [Fintype ι] {f : (ι → Bool) → Z → Prop}
    {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε : ℝ} (hε : 0 ≤ ε) :
    distWorstComplexity f μ ε ≤ Fintype.card ι := by
  obtain ⟨t, ht, hd⟩ := exists_det_zero_error_dist hμ hf
  exact distWorstComplexity_le (ht.le.trans hε) fun x _ ↦ (t.cost_le_depth x).trans hd

/-- `randWorstComplexity` is bounded by the worst-case cost on `X` of any valid randomized
algorithm. -/
theorem randWorstComplexity_le {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    {ε : ℝ} {A : RandomizedDecisionTree ι Z} {d : ℕ} (hA : ValidRand A f X ε)
    (hd : ∀ t ∈ A.weights.support, ∀ x ∈ X, t.cost x ≤ d) :
    randWorstComplexity f X ε ≤ d :=
  Nat.sInf_le ⟨A, hA, hd⟩

/-- `randWorstComplexity` is at most `detRelComplexity`. -/
theorem randWorstComplexity_le_detRelComplexity [Finite ι] {f : (ι → Bool) → Z → Prop}
    {X : Set (ι → Bool)} (hX : X.Nonempty) (hf : TotalOn f X) {ε : ℝ} (hε : 0 ≤ ε) :
    randWorstComplexity f X ε ≤ detRelComplexity f X := by
  have := Fintype.ofFinite ι
  have hne : {d : ℕ | ∃ t : DecisionTree ι Z,
      (∀ x ∈ X, f x (t.eval x)) ∧ ∀ x ∈ X, t.cost x ≤ d}.Nonempty := by
    obtain ⟨t, ht, hd⟩ := exists_det_zero_error hX hf
    exact ⟨Fintype.card ι, t, ht, fun x _ ↦ (t.cost_le_depth x).trans hd⟩
  obtain ⟨t, ht, hcost⟩ := Nat.sInf_mem hne
  refine randWorstComplexity_le (A := StdSimplex.single t)
    (fun x hx ↦ (relErrorProb_single_of_pos (ht x hx)).le.trans hε) (fun s hs x hx ↦ ?_)
  rw [support_weights_single, Finset.mem_singleton] at hs
  subst hs
  exact hcost x hx

/-- `detRelComplexity` is at most `Fintype.card ι`. -/
theorem detRelComplexity_le_card [Fintype ι] {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    (hX : X.Nonempty) (hf : TotalOn f X) :
    detRelComplexity f X ≤ Fintype.card ι := by
  obtain ⟨t, ht, hd⟩ := exists_det_zero_error hX hf
  exact Nat.sInf_le ⟨t, ht, fun x _ ↦ (t.cost_le_depth x).trans hd⟩

/-- `randWorstComplexity` is at most `Fintype.card ι`. -/
theorem randWorstComplexity_le_card [Fintype ι] {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    (hX : X.Nonempty) (hf : TotalOn f X) {ε : ℝ} (hε : 0 ≤ ε) :
    randWorstComplexity f X ε ≤ Fintype.card ι :=
  (randWorstComplexity_le_detRelComplexity hX hf hε).trans (detRelComplexity_le_card hX hf)

/-- Characterization of `detRelComplexity` in terms of structural tree `depth`. -/
theorem detRelComplexity_eq_sInf_depth [Nonempty Z] (f : (ι → Bool) → Z → Prop)
    (X : Set (ι → Bool)) :
    detRelComplexity f X =
      sInf {d : ℕ | ∃ t : DecisionTree ι Z, (∀ x ∈ X, f x (t.eval x)) ∧ t.depth ≤ d} := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  rw [detRelComplexity]
  congr 1
  ext d
  constructor
  · rintro ⟨t, ht, hc⟩
    refine ⟨truncate d z₀ t, fun x hx ↦ ?_, depth_truncate_le d z₀ t⟩
    rw [eval_truncate_of_cost_le (hc x hx)]
    exact ht x hx
  · rintro ⟨t, ht, hd⟩
    exact ⟨t, ht, fun x _ ↦ (t.cost_le_depth x).trans hd⟩

/-- Characterization of `randWorstComplexity` in terms of `RandomizedDecisionTree.depth`. -/
theorem randWorstComplexity_eq_sInf_depth [Nonempty Z] (f : (ι → Bool) → Z → Prop)
    (X : Set (ι → Bool)) (ε : ℝ) :
    randWorstComplexity f X ε =
      sInf {d : ℕ | ∃ A : RandomizedDecisionTree ι Z, ValidRand A f X ε ∧ A.depth ≤ d} := by
  classical
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  rw [randWorstComplexity]
  congr 1
  ext d
  constructor
  · rintro ⟨A, hA, hc⟩
    refine ⟨RandomizedDecisionTree.mapTree (truncate d z₀) A, fun x hx ↦ ?_, ?_⟩
    · have herr : relErrorProb (RandomizedDecisionTree.mapTree (truncate d z₀) A) f x =
          relErrorProb A f x := by
        rw [relErrorProb, relErrorProb]
        change ((A.map (truncate d z₀)).weights.sum fun t w ↦
            w * if f x (t.eval x) then 0 else 1) =
          A.weights.sum fun t w ↦ w * if f x (t.eval x) then 0 else 1
        rw [sum_weights_map, Finsupp.sum, Finsupp.sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [eval_truncate_of_cost_le (hc t ht x hx)]
      rw [herr]
      exact hA x hx
    · rw [RandomizedDecisionTree.depth_le_iff]
      intro u hu
      obtain ⟨t, _, rfl⟩ := RandomizedDecisionTree.exists_of_mem_support_mapTree hu
      exact depth_truncate_le d z₀ t
  · rintro ⟨A, hA, hd⟩
    exact ⟨A, hA, fun t ht x _ ↦
      (t.cost_le_depth x).trans ((RandomizedDecisionTree.depth_le_depth ht).trans hd)⟩

/-- Characterization of `distWorstComplexity` in terms of structural tree `depth`. -/
theorem distWorstComplexity_eq_sInf_depth [Nonempty Z] (f : (ι → Bool) → Z → Prop)
    (μ : StdSimplex ℝ (ι → Bool)) (ε : ℝ) :
    distWorstComplexity f μ ε =
      sInf {d : ℕ | ∃ t : DecisionTree ι Z, detRelErrorProb t μ f ≤ ε ∧ t.depth ≤ d} := by
  classical
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  rw [distWorstComplexity]
  congr 1
  ext d
  constructor
  · rintro ⟨t, ht, hc⟩
    refine ⟨truncate d z₀ t, ?_, depth_truncate_le d z₀ t⟩
    have herr : detRelErrorProb (truncate d z₀ t) μ f = detRelErrorProb t μ f := by
      simp only [detRelErrorProb, Finsupp.sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [eval_truncate_of_cost_le (hc x hx)]
    rwa [herr]
  · rintro ⟨t, ht, hd⟩
    exact ⟨t, ht, fun x _ ↦ (t.cost_le_depth x).trans hd⟩

end BasicProps

/-! ### Bridges to canonical `Cslib` query complexity for total functions -/

section CslibBridges

variable {ι Z : Type*} [Finite ι]

/-- For a total function `g`, `detRelComplexity` on `Set.univ` equals
`Cslib.DecisionTree.complexity g`. -/
theorem detRelComplexity_eq_complexity (g : (ι → Bool) → Z) :
    detRelComplexity (fun x z ↦ z = g x) Set.univ = DecisionTree.complexity g := by
  have : Nonempty Z := ⟨g fun _ ↦ false⟩
  rw [detRelComplexity_eq_sInf_depth, DecisionTree.complexity]
  congr 1
  ext d
  simp [DecisionTree.computes_iff, funext_iff]

/-- For a total function `g` and `ε : ℝ≥0`, `randWorstComplexity` on `Set.univ` equals
`Cslib.QueryComplexity.randomizedComplexity ε g`. -/
theorem randWorstComplexity_eq_randomizedComplexity (ε : ℝ≥0) (g : (ι → Bool) → Z) :
    randWorstComplexity (fun x z ↦ z = g x) Set.univ ε =
      QueryComplexity.randomizedComplexity ε g := by
  classical
  have : Nonempty Z := ⟨g fun _ ↦ false⟩
  rw [randWorstComplexity_eq_sInf_depth, QueryComplexity.randomizedComplexity,
    RandomizedCost.simplexComplexity]
  congr 1
  ext d
  have hEq : ∀ (A : RandomizedDecisionTree ι Z) (x : ι → Bool),
      relErrorProb A (fun x z ↦ z = g x) x =
        StdSimplex.errorProb (fun t : DecisionTree ι Z ↦ t.eval x = g x) A := fun A x ↦ by
    simp only [relErrorProb, StdSimplex.errorProb_eq_sum]
  simp only [ValidRand, Set.mem_univ, forall_const, hEq, DecisionTree.randomizedCost,
    RandomizedDecisionTree.depth]

/-- For a total function `g`, `expRandComplexity` at `ε = 0` on `Set.univ` equals
`Cslib.QueryComplexity.zeroErrorComplexity g`. -/
theorem expRandComplexity_zero_eq_zeroErrorComplexity (g : (ι → Bool) → Z) :
    expRandComplexity (fun x z ↦ z = g x) Set.univ 0 =
      QueryComplexity.zeroErrorComplexity g := by
  classical
  have hEq : ∀ (A : RandomizedDecisionTree ι Z),
      ValidRand A (fun x z ↦ z = g x) Set.univ 0 ↔ A.Computes 0 g := fun A ↦ by
    simp only [ValidRand, Set.mem_univ, forall_const, RandomizedDecisionTree.Computes,
      RandomizedDecisionTree.errorProb, relErrorProb, StdSimplex.errorProb_eq_sum]
  have hTot : TotalOn (fun x z ↦ z = g x) Set.univ := fun x _ ↦ ⟨g x, rfl⟩
  refine le_antisymm ?_ ?_
  · refine QueryComplexity.le_zeroErrorComplexity fun A d hA hd ↦ ?_
    exact expRandComplexity_le Set.univ_nonempty ((hEq A).mpr hA) fun x _ ↦ hd x
  · refine le_csInf (expRandComplexity_nonempty Set.univ_nonempty hTot le_rfl) fun c hc ↦ ?_
    rcases hc with ⟨A, hA, hcA⟩
    exact QueryComplexity.zeroErrorComplexity_le ((hEq A).mp hA) fun x ↦ hcA x (Set.mem_univ x)

end CslibBridges

/-! ### Preliminary tools (`Preliminaries_revised.tex` Section 2.4) -/

section PreliminaryTools

variable {ι Z : Type*} [Finite ι]

/-- **Fact (`Fact_conti_expe`, expected cost):** for any randomized query algorithm `A` on a
nonempty finite domain `X ⊆ {0, 1}^m`, the maximum expected cost `max_μ E_μ[|A|]` over
distributions `μ` supported on `X` is attained. -/
theorem exists_max_distExpectedCost {β : Type*} {X : Set (ι → Bool)} (hX : X.Nonempty)
    (A : RandomizedDecisionTree ι β) :
    ∃ μ : StdSimplex ℝ (ι → Bool), SupportedOn μ X ∧
      ∀ ν : StdSimplex ℝ (ι → Bool), SupportedOn ν X →
        distExpectedCost A ν ≤ distExpectedCost A μ := by
  classical
  have := Fintype.ofFinite {x : ι → Bool // x ∈ X}
  have : Nonempty {x : ι → Bool // x ∈ X} := hX.to_subtype
  let φ : StdSimplex ℝ {x : ι → Bool // x ∈ X} → ℝ :=
    fun p ↦ ∑ x, p.weights x * A.expectedCost x.1
  have hcont : Continuous φ := by fun_prop
  obtain ⟨p, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  refine ⟨ofSubtypeSimplex p, supportedOn_ofSubtypeSimplex p, fun ν hν ↦ ?_⟩
  have hφ_eq (q : StdSimplex ℝ {x : ι → Bool // x ∈ X}) :
      distExpectedCost A (ofSubtypeSimplex q) = φ q := by
    rw [distExpectedCost, sum_weights_ofSubtypeSimplex,
      Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  rw [← ofSubtypeSimplex_toSubtypeSimplex ν hν, hφ_eq, hφ_eq]
  exact isMaxOn_iff.mp hmax _ (Set.mem_univ _)

/-- **Fact (`Fact_conti_expe`, standard deviation):** for any randomized query algorithm `A` on a
nonempty finite domain `X ⊆ {0, 1}^m`, the maximum standard deviation `max_μ σ(A, μ)` over
distributions `μ` supported on `X` is attained. -/
theorem exists_max_costStdDev {β : Type*} {X : Set (ι → Bool)} (hX : X.Nonempty)
    (A : RandomizedDecisionTree ι β) :
    ∃ μ : StdSimplex ℝ (ι → Bool), SupportedOn μ X ∧
      ∀ ν : StdSimplex ℝ (ι → Bool), SupportedOn ν X →
        costStdDev A ν ≤ costStdDev A μ := by
  classical
  have := Fintype.ofFinite {x : ι → Bool // x ∈ X}
  have : Nonempty {x : ι → Bool // x ∈ X} := hX.to_subtype
  let m1 : StdSimplex ℝ {x : ι → Bool // x ∈ X} → ℝ :=
    fun p ↦ ∑ x, p.weights x * A.expectedCost x.1
  let m2 : StdSimplex ℝ {x : ι → Bool // x ∈ X} → ℝ :=
    fun p ↦ ∑ x, p.weights x * (A.weights.sum fun t v ↦ v * (t.cost x.1 : ℝ) ^ 2)
  let σ : StdSimplex ℝ {x : ι → Bool // x ∈ X} → ℝ := fun p ↦ Real.sqrt (m2 p - (m1 p) ^ 2)
  have hcont : Continuous σ := by fun_prop
  obtain ⟨p, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  refine ⟨ofSubtypeSimplex p, supportedOn_ofSubtypeSimplex p, fun ν hν ↦ ?_⟩
  have hσ_eq (q : StdSimplex ℝ {x : ι → Bool // x ∈ X}) :
      costStdDev A (ofSubtypeSimplex q) = σ q := by
    rw [costStdDev, distSecondMoment, distExpectedCost, sum_weights_ofSubtypeSimplex,
      sum_weights_ofSubtypeSimplex, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
      Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  rw [← ofSubtypeSimplex_toSubtypeSimplex ν hν, hσ_eq, hσ_eq]
  exact isMaxOn_iff.mp hmax _ (Set.mem_univ _)

/-- **Lemma (`Lem_abort`, `Preliminaries_revised.tex:197-201`):**
`D̄^μ_{ε, 0}(f) - δ R̄_0(f) ≤ D̄^μ_{ε, δ}(f)` for every total relation `f` on `X`, distribution `μ`
supported on `X`, and `ε, δ ≥ 0`. -/
theorem expDistComplexity_sub_le_expDistAbortComplexity
    {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)} {μ : StdSimplex ℝ (ι → Bool)}
    (hμ : SupportedOn μ X) (hf : TotalOn f X) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    expDistComplexity f μ ε - δ * expRandComplexity f X 0 ≤
      expDistAbortComplexity f μ ε δ := by
  classical
  obtain ⟨x₀, hx₀⟩ := μ.support_weights_nonempty
  have hX : X.Nonempty := ⟨x₀, hμ x₀ hx₀⟩
  suffices h : ∀ η : ℝ, 0 < η →
      expDistComplexity f μ ε ≤
        expDistAbortComplexity f μ ε δ + η + δ * (expRandComplexity f X 0 + η) by
    by_contra! hlt
    set gap := (expDistComplexity f μ ε - δ * expRandComplexity f X 0) -
      expDistAbortComplexity f μ ε δ
    have hgap : 0 < gap := sub_pos.mpr hlt
    have hpos : 0 < 1 + δ := by linarith
    have hη : 0 < gap / (2 * (1 + δ)) := div_pos hgap (by positivity)
    have hspec := h (gap / (2 * (1 + δ))) hη
    have hmul : (1 + δ) * (gap / (2 * (1 + δ))) = gap / 2 := by
      field_simp
    linarith
  intro η hη
  obtain ⟨A₁, hA₁, hc₁⟩ := exists_validDistAbort_cost_lt hμ hf hε hδ hη
  obtain ⟨A₂, hA₂, hc₂⟩ := exists_validRand_cost_lt hX hf le_rfl hη
  let combine : DecisionTree ι (Option Z) × DecisionTree ι Z → DecisionTree ι Z :=
    fun p ↦ p.1.bind fun o ↦ match o with | some z => .leaf z | none => p.2
  let B : RandomizedDecisionTree ι Z := (simplexProd A₁ A₂).map combine
  have hA₂_zero : ∀ t₂ ∈ A₂.weights.support, ∀ x ∈ X, f x (t₂.eval x) := by
    intro t₂ ht₂ x hx
    have h0 : relErrorProb A₂ f x = 0 := le_antisymm (hA₂ x hx) (relErrorProb_nonneg A₂ f x)
    have hsum : ∑ s ∈ A₂.weights.support,
        A₂.weights s * (if f x (s.eval x) then 0 else 1) = 0 := h0
    rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
      mul_nonneg (A₂.weights_nonneg s) (by split_ifs <;> norm_num)] at hsum
    have := (mul_eq_zero.mp (hsum t₂ ht₂)).resolve_left (Finsupp.mem_support_iff.mp ht₂)
    by_contra hnf
    simp [hnf] at this
  have hB_err : ValidDist B f μ ε := by
    have herr_eq : distRelErrorProb B μ f = distAbortErrorProb A₁ μ f := by
      simp only [distRelErrorProb, distAbortErrorProb, Finsupp.sum]
      refine Finset.sum_congr rfl fun x hx ↦ congrArg (μ.weights x * ·) ?_
      simp only [B, relErrorProb, abortErrorProb, sum_weights_map, sum_weights_simplexProd]
      refine Finsupp.sum_congr fun t₁ _ ↦ congrArg (A₁.weights t₁ * ·) ?_
      have hinner : A₂.weights.sum (fun t₂ v ↦
          v * if f x ((combine (t₁, t₂)).eval x) then 0 else 1) =
          A₂.weights.sum (fun t₂ v ↦
            v * if (match t₁.eval x with | some z => ¬ f x z | none => false) then 1 else 0) := by
        refine Finsupp.sum_congr fun t₂ ht₂ ↦ congrArg (A₂.weights t₂ * ·) ?_
        simp only [combine, DecisionTree.eval_bind]
        cases hte : t₁.eval x with
        | none =>
          simp [hA₂_zero t₂ ht₂ x (hμ x hx)]
        | some z =>
          simp only [DecisionTree.eval_leaf]
          by_cases hf' : f x z <;> simp [hf']
      rw [hinner, ← Finsupp.sum_mul, A₂.total, one_mul]
    rw [ValidDist, herr_eq]
    exact hA₁.1
  have hB_cost : distExpectedCost B μ ≤
      distExpectedCost A₁ μ + distAbortProb A₁ μ * (expRandComplexity f X 0 + η) := by
    have hpt : ∀ x ∈ μ.weights.support,
        B.expectedCost x ≤ A₁.expectedCost x + abortProb A₁ x * (expRandComplexity f X 0 + η) := by
      intro x hx
      rw [RandomizedDecisionTree.expectedCost_eq_sum]
      simp only [B, sum_weights_map, sum_weights_simplexProd]
      have hstep : ∀ t₁ ∈ A₁.weights.support,
          (A₂.weights.sum fun t₂ v ↦ v * ((combine (t₁, t₂)).cost x : ℝ)) ≤
            (t₁.cost x : ℝ) + (if t₁.eval x = none then 1 else 0) *
              (expRandComplexity f X 0 + η) := by
        intro t₁ _
        have hce : ∀ t₂ : DecisionTree ι Z, ((combine (t₁, t₂)).cost x : ℝ) =
            (t₁.cost x : ℝ) + if t₁.eval x = none then (t₂.cost x : ℝ) else 0 := by
          intro t₂
          have hwc : (combine (t₁, t₂)).cost x =
              t₁.cost x + if t₁.eval x = none then t₂.cost x else 0 := by
            simp only [combine, DecisionTree.cost, DecisionTree.weightedCost_bind]
            cases t₁.eval x <;> simp
          rw [hwc, Nat.cast_add]
          split_ifs <;> simp
        simp only [hce, mul_add, Finsupp.sum, Finset.sum_add_distrib]
        have htot : ∑ t₂ ∈ A₂.weights.support, A₂.weights t₂ * (t₁.cost x : ℝ) =
            (t₁.cost x : ℝ) := by
          rw [← Finset.sum_mul, show ∑ t₂ ∈ A₂.weights.support, A₂.weights t₂ = 1 from A₂.total,
            one_mul]
        rw [htot]
        refine add_le_add le_rfl ?_
        by_cases hnone : t₁.eval x = none
        · simp only [hnone, ite_true, one_mul]
          simpa [RandomizedDecisionTree.expectedCost_eq_sum, Finsupp.sum] using hc₂ x (hμ x hx)
        · simp [hnone]
      calc (A₁.weights.sum fun t₁ w ↦
              w * (A₂.weights.sum fun t₂ v ↦ v * ((combine (t₁, t₂)).cost x : ℝ)))
          ≤ A₁.weights.sum fun t₁ w ↦
              w * ((t₁.cost x : ℝ) + (if t₁.eval x = none then 1 else 0) *
                (expRandComplexity f X 0 + η)) :=
            Finset.sum_le_sum fun t₁ ht₁ ↦
              mul_le_mul_of_nonneg_left (hstep t₁ ht₁) (A₁.weights_nonneg t₁)
        _ = A₁.expectedCost x + abortProb A₁ x * (expRandComplexity f X 0 + η) := by
            simp only [RandomizedDecisionTree.expectedCost_eq_sum, abortProb, Finsupp.sum,
              mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    calc distExpectedCost B μ
        ≤ μ.weights.sum fun x w ↦
            w * (A₁.expectedCost x + abortProb A₁ x * (expRandComplexity f X 0 + η)) :=
          Finset.sum_le_sum fun x hx ↦
            mul_le_mul_of_nonneg_left (hpt x hx) (μ.weights_nonneg x)
      _ = distExpectedCost A₁ μ + distAbortProb A₁ μ * (expRandComplexity f X 0 + η) := by
          simp only [distExpectedCost, distAbortProb, Finsupp.sum, mul_add, Finset.sum_add_distrib,
            Finset.sum_mul, mul_assoc]
  have hR_nonneg : 0 ≤ expRandComplexity f X 0 + η :=
    add_nonneg (expRandComplexity_nonneg hX hf le_rfl) hη.le
  calc expDistComplexity f μ ε
      ≤ distExpectedCost B μ := expDistComplexity_le hB_err
    _ ≤ distExpectedCost A₁ μ + distAbortProb A₁ μ * (expRandComplexity f X 0 + η) := hB_cost
    _ ≤ (expDistAbortComplexity f μ ε δ + η) + δ * (expRandComplexity f X 0 + η) :=
        add_le_add hc₁.le (mul_le_mul_of_nonneg_right hA₁.2 hR_nonneg)

end PreliminaryTools

end Papers.arxiv_2608_04152
