module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, Milan Korda,
   "Bounding extreme events in dynamical systems over an infinite time horizon",
   arXiv:2609.30821 (v1), https://arxiv.org/abs/2609.30821v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Homeomorph.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Problem Statement, Bounded-Cost Reformulation, and Poincaré Compactification

This module formalizes the autonomous polynomial extreme-value problem and the radial/Poincaré
state-space compactification under standard Lean axioms:

1. **Polynomial vector fields and the bounded-cost extreme-value problem**: evaluation of
   multivariate polynomials (`evalEuclid`) and polynomial vector fields (`evalPolyField`) on
   `EuclideanSpace ℝ (Fin n)`, effective degree `polyFieldDegree`, basic closed semialgebraic sets
   `semialgebraicSet`, finite-horizon trajectories `IsFiniteTrajectory` with positive-time local
   feasibility (`exists_pos_isFiniteTrajectory`), the bounded norm cost `boundedNormCost`, the
   extreme values `origExtremeValue` and `boundedCostExtremeValue`, equivalence of maximizers, and
   exact value recovery (`origExtremeValue_eq_top_iff`, `origExtremeValue_eq_ofReal_sqrt`).
2. **Radial compactification and the Poincaré hemisphere homeomorphism**: coordinate splittings
   `poincareZ`, `poincareW`, `poincarePair` on `EuclideanSpace ℝ (Fin (n + 1))`, the compact
   Poincaré hemisphere `poincareHemisphere`, the smooth embedding `poincareLift`, the intrinsic
   directional-cone topological space `RadialCompactification n`, and the homeomorphism
   `poincareHomeomorph n : RadialCompactification n ≃ₜ poincareHemisphere n`.
3. **Polynomial homogenization and initial-set equivalence**: degree-`d` homogenization
   `homogenizeAt` and canonical homogenization `homogenizePoly`, lifted and homogenized initial
   sets `poincareInitialLift` and `homogenizedInitialSet`, `HasBallConstraint`, equivalence of
   `poincareInitialLift (semialgebraicSet g)` and `homogenizedInitialSet g` under
   `HasBallConstraint`, a planar compact counterexample without the ball constraint
   (`noBallCounterexamplePolys`), and unconditional equivalence for compact basic semialgebraic
   sets in dimension one (`poincareInitialLift_eq_homogenizedInitialSet_dim_one`).

## Main declarations

- `Papers.arxiv_2609_30821.evalEuclid`, `Papers.arxiv_2609_30821.evalPolyField`,
  `Papers.arxiv_2609_30821.polyFieldDegree`, `Papers.arxiv_2609_30821.semialgebraicSet`
- `Papers.arxiv_2609_30821.IsFiniteTrajectory`,
  `Papers.arxiv_2609_30821.exists_pos_isFiniteTrajectory`
- `Papers.arxiv_2609_30821.boundedNormCost`, `Papers.arxiv_2609_30821.origExtremeValue`,
  `Papers.arxiv_2609_30821.boundedCostExtremeValue`,
  `Papers.arxiv_2609_30821.origExtremeValue_eq_top_iff`,
  `Papers.arxiv_2609_30821.origExtremeValue_eq_ofReal_sqrt`
- `Papers.arxiv_2609_30821.poincareZ`, `Papers.arxiv_2609_30821.poincareW`,
  `Papers.arxiv_2609_30821.poincarePair`, `Papers.arxiv_2609_30821.poincareHemisphere`,
  `Papers.arxiv_2609_30821.poincareLift`, `Papers.arxiv_2609_30821.RadialCompactification`,
  `Papers.arxiv_2609_30821.poincareHomeomorph`
- `Papers.arxiv_2609_30821.homogenizeAt`, `Papers.arxiv_2609_30821.homogenizePoly`,
  `Papers.arxiv_2609_30821.poincareInitialLift`,
  `Papers.arxiv_2609_30821.homogenizedInitialSet`,
  `Papers.arxiv_2609_30821.HasBallConstraint`,
  `Papers.arxiv_2609_30821.poincareInitialLift_eq_homogenizedInitialSet`,
  `Papers.arxiv_2609_30821.noBallCounterexamplePolys`,
  `Papers.arxiv_2609_30821.poincareInitialLift_ne_homogenizedInitialSet_noBallCounterexample`,
  `Papers.arxiv_2609_30821.poincareInitialLift_eq_homogenizedInitialSet_dim_one`

## Source correspondence

- `main_submitted.tex`, Section 2 (`\label{sec_problem_statement}`,
  lines 161–192): `\eqref{problem_state_original}`, `\eqref{problem_state_bounded_cost}`, local
  positive-time feasibility (line 176), maximizer equivalence (line 183), and exact objective
  recovery (lines 189–190).
- `main_submitted.tex`, Section 3.1 (`\label{sec_compactification}`,
  lines 310–349 and 360–436): `\eqref{state_coordinate_change}`,
  `\eqref{state_coordinate_constraints}`, Proposition 1, Definition 1,
  `\eqref{eq:initial_set_compact}`, Assumption 1, Proposition 2, Example 4 (lines 419–429), and
  Remark 2 (line 431).

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2609_30821

/-! ### Part 1: Polynomial Dynamical Systems and Bounded-Cost Extreme Value Problem -/

/-- Evaluates a real multivariate polynomial `p` on a Euclidean vector `x ∈ ℝⁿ`. -/
noncomputable def evalEuclid {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval (fun i ↦ x.ofLp i) p

theorem evalEuclid_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclid p x = MvPolynomial.eval (fun i ↦ x.ofLp i) p := by rfl
@[simp] theorem evalEuclid_C {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclid (MvPolynomial.C c) x = c := by simp [evalEuclid]
@[simp] theorem evalEuclid_X {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclid (MvPolynomial.X i) x = x.ofLp i := by simp [evalEuclid]
@[simp] theorem evalEuclid_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclid 0 x = 0 := by simp [evalEuclid]
@[simp] theorem evalEuclid_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclid 1 x = 1 := by simp [evalEuclid]
@[simp] theorem evalEuclid_add {n : ℕ} (p q : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclid (p + q) x = evalEuclid p x + evalEuclid q x := by simp [evalEuclid]
@[simp] theorem evalEuclid_sub {n : ℕ} (p q : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclid (p - q) x = evalEuclid p x - evalEuclid q x := by simp [evalEuclid]
@[simp] theorem evalEuclid_mul {n : ℕ} (p q : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclid (p * q) x = evalEuclid p x * evalEuclid q x := by simp [evalEuclid]
@[simp] theorem evalEuclid_neg {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclid (-p) x = -evalEuclid p x := by simp [evalEuclid]
@[simp] theorem evalEuclid_pow {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclid (p ^ k) x = evalEuclid p x ^ k := by simp [evalEuclid]
@[simp] theorem evalEuclid_smul {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclid (c • p) x = c * evalEuclid p x := by simp [evalEuclid]
@[simp] theorem evalEuclid_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclid (∑ i ∈ s, f i) x = ∑ i ∈ s, evalEuclid (f i) x := by simp [evalEuclid]

/-- Multivariate polynomial evaluation on `EuclideanSpace ℝ (Fin n)` is smooth (`C^∞`). -/
@[fun_prop]
theorem contDiff_evalEuclid {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (evalEuclid p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    change ContDiff ℝ (⊤ : ℕ∞) (fun _ ↦ evalEuclid (MvPolynomial.C a) _)
    simp only [evalEuclid_C]; exact contDiff_const
  | add p q hp hq =>
    change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ evalEuclid (p + q) x)
    simp only [evalEuclid_add]; exact hp.add hq
  | mul_X p i hp =>
    change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ evalEuclid (p * MvPolynomial.X i) x)
    simp only [evalEuclid_mul, evalEuclid_X]
    exact hp.mul (contDiff_piLp_apply (p := 2) (i := i))

@[fun_prop]
theorem continuous_evalEuclid {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (evalEuclid p) := (contDiff_evalEuclid p).continuous

/-- Evaluates an `n`-tuple of multivariate polynomials as a vector field on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def evalPolyField {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ evalEuclid (f i) x)
theorem evalPolyField_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalPolyField f x = WithLp.toLp 2 (fun i ↦ evalEuclid (f i) x) := by rfl
@[simp] theorem evalPolyField_ofLp {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (evalPolyField f x).ofLp = fun i ↦ evalEuclid (f i) x := by rfl
theorem evalPolyField_apply {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    evalPolyField f x i = evalEuclid (f i) x := by rfl

/-- Every polynomial vector field on `EuclideanSpace ℝ (Fin n)` is smooth (`C^∞`). -/
@[fun_prop] theorem contDiff_evalPolyField {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (evalPolyField f) :=
  contDiff_piLp' 2 fun i ↦ contDiff_evalEuclid (f i)
@[fun_prop] theorem continuous_evalPolyField {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    Continuous (evalPolyField f) := (contDiff_evalPolyField f).continuous

/-- Effective degree `max {1, deg(f₁), …, deg(fₙ)}` of a polynomial vector field `f`. -/
def polyFieldDegree {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) : ℕ :=
  (Finset.univ.sup fun i ↦ (f i).totalDegree) ⊔ 1
theorem polyFieldDegree_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    polyFieldDegree f = (Finset.univ.sup fun i ↦ (f i).totalDegree) ⊔ 1 := by rfl
theorem one_le_polyFieldDegree {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    1 ≤ polyFieldDegree f := le_sup_right
theorem polyFieldDegree_pos {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    0 < polyFieldDegree f := Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_polyFieldDegree f)
theorem totalDegree_le_polyFieldDegree {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) (i : Fin n) :
    (f i).totalDegree ≤ polyFieldDegree f :=
  le_trans (Finset.le_sup (f := fun j ↦ (f j).totalDegree) (Finset.mem_univ i)) le_sup_left

/-- Basic closed semialgebraic subset `{x ∈ ℝⁿ | ∀ i, gᵢ(x) ≥ 0}` cut out by a finite family of
multivariate polynomials. -/
def semialgebraicSet {n N : ℕ} (g : Fin N → MvPolynomial (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, 0 ≤ evalEuclid (g i) x}
theorem semialgebraicSet_def {n N : ℕ} (g : Fin N → MvPolynomial (Fin n) ℝ) :
    semialgebraicSet g = {x | ∀ i, 0 ≤ evalEuclid (g i) x} := by rfl
@[simp, grind =] theorem mem_semialgebraicSet_iff {n N : ℕ} {g : Fin N → MvPolynomial (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ semialgebraicSet g ↔ ∀ i, 0 ≤ evalEuclid (g i) x := by rfl

theorem isClosed_semialgebraicSet {n N : ℕ} (g : Fin N → MvPolynomial (Fin n) ℝ) :
    IsClosed (semialgebraicSet g) := by
  have heq : semialgebraicSet g = ⋂ i, {x | 0 ≤ evalEuclid (g i) x} := by ext x; simp
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_evalEuclid (g i))

/-- A classical trajectory `γ` of the autonomous polynomial system `x' = f(x)` on a compact time
interval `[0, τ]` (`τ ≥ 0`) starting in `X₀`. -/
def IsFiniteTrajectory {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (τ : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ τ ∧ ContDiffOn ℝ 1 γ (Set.Icc 0 τ) ∧ γ 0 ∈ X₀ ∧
    ∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt γ (evalPolyField f (γ t)) (Set.Icc 0 τ) t
theorem isFiniteTrajectory_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (τ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsFiniteTrajectory f X₀ τ γ =
      (0 ≤ τ ∧ ContDiffOn ℝ 1 γ (Set.Icc 0 τ) ∧ γ 0 ∈ X₀ ∧
        ∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt γ (evalPolyField f (γ t)) (Set.Icc 0 τ) t) := by rfl
@[simp, grind =] theorem isFiniteTrajectory_iff {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsFiniteTrajectory f X₀ τ γ ↔
      0 ≤ τ ∧ ContDiffOn ℝ 1 γ (Set.Icc 0 τ) ∧ γ 0 ∈ X₀ ∧
        ∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt γ (evalPolyField f (γ t)) (Set.Icc 0 τ) t := by rfl

/-- At horizon `τ = 0`, the constant curve at any `x₀ ∈ X₀` is a valid finite trajectory. -/
theorem isFiniteTrajectory_zero_of_mem {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X₀) :
    IsFiniteTrajectory f X₀ 0 (fun _ ↦ x₀) := by
  refine ⟨le_rfl, contDiffOn_const, hx₀, fun t ht ↦ ?_⟩
  rw [Set.Icc_self] at ht ⊢
  rw [Set.mem_singleton_iff.mp ht, hasDerivWithinAt_iff_hasFDerivWithinAt]
  refine HasFDerivWithinAt.of_not_accPt ?_
  rw [accPt_iff_clusterPt, inf_principal]; simp [ClusterPt]

/-- Restricting a finite trajectory on `[0, τ]` to `[0, τ']` (`0 ≤ τ' ≤ τ`) yields a finite
trajectory. -/
theorem IsFiniteTrajectory.mono_time {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {τ τ' : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsFiniteTrajectory f X₀ τ γ) (hτ'0 : 0 ≤ τ') (hτ' : τ' ≤ τ) :
    IsFiniteTrajectory f X₀ τ' γ := by
  rw [isFiniteTrajectory_iff] at hγ ⊢
  have hsub : Set.Icc 0 τ' ⊆ Set.Icc 0 τ := Set.Icc_subset_Icc_right hτ'
  exact ⟨hτ'0, hγ.2.1.mono hsub, hγ.2.2.1, fun t ht ↦ (hγ.2.2.2 t (hsub ht)).mono hsub⟩

/-- Local positive-time feasibility: since `evalPolyField f` is smooth (`C¹`), for every initial
state `x₀ ∈ X₀` there exists a positive time horizon `τ > 0` and a `C¹` trajectory `γ` on `[0, τ]`
with `γ 0 = x₀`. -/
theorem exists_pos_isFiniteTrajectory {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X₀) :
    ∃ τ > 0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      γ 0 = x₀ ∧ IsFiniteTrajectory f X₀ τ γ := by
  have hv : ContDiffOn ℝ 1 (evalPolyField f) Set.univ :=
    (contDiff_evalPolyField f).contDiffOn.of_le (by simp)
  obtain ⟨J, γ, hJ_open, _, h0J, hγ0, hγ_sol, _, _, _⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv (Set.mem_univ x₀)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  have hsub : Set.Icc 0 (ε / 2) ⊆ Metric.ball 0 ε := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
  refine ⟨ε / 2, half_pos hε, γ, hγ0, ?_⟩
  rw [isFiniteTrajectory_iff, hγ0]
  refine ⟨(half_pos hε).le, ?_, hx₀, fun t ht ↦ (hγ_sol t (hball (hsub ht))).2.hasDerivWithinAt⟩
  have hdiff : DifferentiableOn ℝ γ (Metric.ball 0 ε) := fun t ht ↦
    (hγ_sol t (hball ht)).2.differentiableAt.differentiableWithinAt
  have hcont_deriv : ContDiffOn ℝ 0 (deriv γ) (Metric.ball 0 ε) := by
    rw [contDiffOn_zero]
    exact ((continuous_evalPolyField f).comp_continuousOn hdiff.continuousOn).congr
      fun t ht ↦ (hγ_sol t (hball ht)).2.deriv
  have hC1_ball : ContDiffOn ℝ 1 γ (Metric.ball 0 ε) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball]
    exact ⟨hdiff, by simp, hcont_deriv⟩
  exact hC1_ball.mono hsub

/-- Bounded strictly increasing transformation `‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)` of the squared Euclidean
norm. -/
noncomputable def boundedNormCost {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)

theorem boundedNormCost_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    boundedNormCost x = ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) := by rfl
@[simp] theorem boundedNormCost_zero {n : ℕ} :
    boundedNormCost (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [boundedNormCost]
theorem boundedNormCost_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ boundedNormCost x := div_nonneg (sq_nonneg ‖x‖) (by positivity)
theorem boundedNormCost_lt_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    boundedNormCost x < 1 := by rw [boundedNormCost, div_lt_one (by positivity)]; linarith

/-- The scalar map `s ↦ s / (1 + s)` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_div_one_add : StrictMonoOn (fun s : ℝ ↦ s / (1 + s)) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [div_lt_div_iff₀ (by linarith [Set.mem_Ici.mp ha]) (by linarith [Set.mem_Ici.mp hb])]
  nlinarith

theorem boundedNormCost_le_iff_norm_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    boundedNormCost x ≤ boundedNormCost y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [boundedNormCost, boundedNormCost,
    strictMonoOn_div_one_add.le_iff_le (sq_nonneg ‖x‖) (sq_nonneg ‖y‖),
    sq_le_sq₀ (norm_nonneg x) (norm_nonneg y)]

theorem boundedNormCost_lt_iff_norm_lt {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    boundedNormCost x < boundedNormCost y ↔ ‖x‖ < ‖y‖ := by
  rw [← not_le, boundedNormCost_le_iff_norm_le, not_le]

theorem norm_sq_eq_of_boundedNormCost {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = boundedNormCost x / (1 - boundedNormCost x) := by
  have h1 : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h2 : 1 - boundedNormCost x = 1 / (1 + ‖x‖ ^ 2) := by rw [boundedNormCost]; field_simp; ring
  rw [h2, boundedNormCost, div_div_div_cancel_right₀ h1, div_one]

/-- Original infinite-horizon extreme value `sup_{τ, γ} ‖γ(τ)‖` valued in `ℝ≥0∞`. -/
noncomputable def origExtremeValue {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  sSup {r | ∃ τ γ, IsFiniteTrajectory f X₀ τ γ ∧ r = ENNReal.ofReal ‖γ τ‖}
theorem origExtremeValue_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) :
    origExtremeValue f X₀ =
      sSup {r | ∃ τ γ, IsFiniteTrajectory f X₀ τ γ ∧ r = ENNReal.ofReal ‖γ τ‖} := by rfl

/-- Bounded-cost infinite-horizon extreme value `sup_{τ, γ} ‖γ(τ)‖² / (1 + ‖γ(τ)‖²)` in `ℝ`. -/
noncomputable def boundedCostExtremeValue {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup {r | ∃ τ γ, IsFiniteTrajectory f X₀ τ γ ∧ r = boundedNormCost (γ τ)}
theorem boundedCostExtremeValue_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) :
    boundedCostExtremeValue f X₀ =
      sSup {r | ∃ τ γ, IsFiniteTrajectory f X₀ τ γ ∧ r = boundedNormCost (γ τ)} := by rfl

private theorem bddAbove_boundedCostSet {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) :
    BddAbove {r | ∃ τ γ, IsFiniteTrajectory f X₀ τ γ ∧ r = boundedNormCost (γ τ)} := by
  refine ⟨1, ?_⟩; rintro _ ⟨τ, γ, _, rfl⟩; exact (boundedNormCost_lt_one (γ τ)).le

private theorem nonempty_boundedCostSet {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX₀ : X₀.Nonempty) :
    {r | ∃ τ γ, IsFiniteTrajectory f X₀ τ γ ∧ r = boundedNormCost (γ τ)}.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hX₀
  exact ⟨boundedNormCost x₀, 0, fun _ ↦ x₀, isFiniteTrajectory_zero_of_mem f hx₀, rfl⟩

theorem le_origExtremeValue_of_isFiniteTrajectory {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsFiniteTrajectory f X₀ τ γ) :
    ENNReal.ofReal ‖γ τ‖ ≤ origExtremeValue f X₀ := by
  rw [origExtremeValue_def]; exact le_sSup ⟨τ, γ, hγ, rfl⟩

theorem le_boundedCostExtremeValue_of_isFiniteTrajectory {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {X₀ : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsFiniteTrajectory f X₀ τ γ) :
    boundedNormCost (γ τ) ≤ boundedCostExtremeValue f X₀ := by
  rw [boundedCostExtremeValue_def]; exact le_csSup (bddAbove_boundedCostSet f X₀) ⟨τ, γ, hγ, rfl⟩

/-- When `X₀` is nonempty, `boundedCostExtremeValue f X₀` lies in `[0, 1]`. -/
theorem boundedCostExtremeValue_mem_Icc {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX₀ : X₀.Nonempty) :
    0 ≤ boundedCostExtremeValue f X₀ ∧ boundedCostExtremeValue f X₀ ≤ 1 := by
  obtain ⟨x₀, hx₀⟩ := hX₀
  let c0 : ℝ → EuclideanSpace ℝ (Fin n) := fun _ ↦ x₀
  have h0 : IsFiniteTrajectory f X₀ 0 c0 := isFiniteTrajectory_zero_of_mem f hx₀
  refine ⟨le_trans (boundedNormCost_nonneg (c0 0))
    (le_boundedCostExtremeValue_of_isFiniteTrajectory h0), ?_⟩
  rw [boundedCostExtremeValue_def]
  refine csSup_le (nonempty_boundedCostSet f ⟨x₀, hx₀⟩) ?_
  rintro _ ⟨τ, γ, _, rfl⟩; exact (boundedNormCost_lt_one (γ τ)).le

theorem boundedCostExtremeValue_nonneg {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX₀ : X₀.Nonempty) :
    0 ≤ boundedCostExtremeValue f X₀ := (boundedCostExtremeValue_mem_Icc f hX₀).1
theorem boundedCostExtremeValue_le_one {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX₀ : X₀.Nonempty) :
    boundedCostExtremeValue f X₀ ≤ 1 := (boundedCostExtremeValue_mem_Icc f hX₀).2

/-- Maximizer equivalence in terms of upper bounds over all feasible finite trajectories: `(τ, γ)`
maximizes `‖γ τ‖` if and only if it maximizes `boundedNormCost (γ τ)`. -/
theorem isMaximizer_norm_iff_isMaximizer_boundedNormCost {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {τ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    (∀ τ' γ', IsFiniteTrajectory f X₀ τ' γ' → ‖γ' τ'‖ ≤ ‖γ τ‖) ↔
      (∀ τ' γ', IsFiniteTrajectory f X₀ τ' γ' →
        boundedNormCost (γ' τ') ≤ boundedNormCost (γ τ)) := by
  simp_rw [boundedNormCost_le_iff_norm_le]

/-- A feasible finite trajectory `(τ, γ)` attains `origExtremeValue f X₀` if and only if it attains
`boundedCostExtremeValue f X₀`. -/
theorem origExtremeValue_attained_iff_boundedCostExtremeValue_attained {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {τ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsFiniteTrajectory f X₀ τ γ) :
    ENNReal.ofReal ‖γ τ‖ = origExtremeValue f X₀ ↔
      boundedNormCost (γ τ) = boundedCostExtremeValue f X₀ := by
  have hne : {r | ∃ τ' γ', IsFiniteTrajectory f X₀ τ' γ' ∧ r = boundedNormCost (γ' τ')}.Nonempty :=
    ⟨boundedNormCost (γ τ), τ, γ, hγ, rfl⟩
  have h1 : ENNReal.ofReal ‖γ τ‖ = origExtremeValue f X₀ ↔
      ∀ τ' γ', IsFiniteTrajectory f X₀ τ' γ' → ‖γ' τ'‖ ≤ ‖γ τ‖ := by
    refine ⟨fun heq τ' γ' hγ' ↦ ?_, fun hmax ↦ ?_⟩
    · have hle := le_origExtremeValue_of_isFiniteTrajectory hγ'; rw [← heq] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hle
    · apply le_antisymm (le_origExtremeValue_of_isFiniteTrajectory hγ)
      rw [origExtremeValue_def]; refine sSup_le ?_
      rintro _ ⟨τ', γ', hγ', rfl⟩; exact ENNReal.ofReal_le_ofReal (hmax τ' γ' hγ')
  have h2 : boundedNormCost (γ τ) = boundedCostExtremeValue f X₀ ↔
      ∀ τ' γ', IsFiniteTrajectory f X₀ τ' γ' →
        boundedNormCost (γ' τ') ≤ boundedNormCost (γ τ) := by
    refine ⟨fun heq τ' γ' hγ' ↦ ?_, fun hmax ↦ ?_⟩
    · have hle := le_boundedCostExtremeValue_of_isFiniteTrajectory hγ'; rwa [← heq] at hle
    · apply le_antisymm (le_boundedCostExtremeValue_of_isFiniteTrajectory hγ)
      rw [boundedCostExtremeValue_def]; refine csSup_le hne ?_
      rintro _ ⟨τ', γ', hγ', rfl⟩; exact hmax τ' γ' hγ'
  rw [h1, h2, isMaximizer_norm_iff_isMaximizer_boundedNormCost]

private theorem ofReal_lt_origExtremeValue_of_cost_lt {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hX₀ : X₀.Nonempty) {c : ℝ} (hc0 : 0 ≤ c)
    (hcost : c ^ 2 / (1 + c ^ 2) < boundedCostExtremeValue f X₀) :
    ENNReal.ofReal c < origExtremeValue f X₀ := by
  rw [boundedCostExtremeValue_def] at hcost
  obtain ⟨_, ⟨τ, γ, hγ, rfl⟩, hgt⟩ :=
    (lt_csSup_iff (bddAbove_boundedCostSet f X₀) (nonempty_boundedCostSet f hX₀)).mp hcost
  have hsq_lt : c ^ 2 < ‖γ τ‖ ^ 2 := by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (strictMonoOn_div_one_add.monotoneOn (sq_nonneg _) (sq_nonneg c) hle) hgt
  exact lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).mpr
      (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt))
    (le_origExtremeValue_of_isFiniteTrajectory hγ)

/-- Exact blow-up/unboundedness equivalence: for nonempty `X₀`, `origExtremeValue f X₀ = ⊤` if and
only if `boundedCostExtremeValue f X₀ = 1`. -/
theorem origExtremeValue_eq_top_iff {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX₀ : X₀.Nonempty) :
    origExtremeValue f X₀ = ⊤ ↔ boundedCostExtremeValue f X₀ = 1 := by
  constructor
  · intro htop
    have hle1 : boundedCostExtremeValue f X₀ ≤ 1 := boundedCostExtremeValue_le_one f hX₀
    by_contra hne1
    set m := boundedCostExtremeValue f X₀
    have h1m : 0 < 1 - m := sub_pos.mpr (lt_of_le_of_ne hle1 hne1)
    have hbound : origExtremeValue f X₀ ≤ ENNReal.ofReal (Real.sqrt (m / (1 - m))) := by
      rw [origExtremeValue_def]; refine sSup_le ?_
      rintro _ ⟨τ, γ, hγ, rfl⟩
      have hcost : boundedNormCost (γ τ) ≤ m := le_boundedCostExtremeValue_of_isFiniteTrajectory hγ
      have hsq : ‖γ τ‖ ^ 2 ≤ m / (1 - m) := by
        rw [boundedNormCost, div_le_iff₀ (by positivity)] at hcost; rw [le_div_iff₀ h1m]; linarith
      exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hsq)
    rw [htop, top_le_iff] at hbound; exact ENNReal.ofReal_ne_top hbound
  · intro heq1
    rw [eq_top_iff]; refine le_of_forall_lt fun q hq ↦ ?_
    rw [← ENNReal.ofReal_toReal hq.ne]
    exact ofReal_lt_origExtremeValue_of_cost_lt hX₀ ENNReal.toReal_nonneg
      (by rw [heq1, div_lt_one (by positivity)]; linarith)

/-- Exact finite extreme-value recovery: when `X₀` is nonempty and
`boundedCostExtremeValue f X₀ < 1`, the original extreme value equals
`√(p* / (1 - p*))` in `ℝ≥0∞`. -/
theorem origExtremeValue_eq_ofReal_sqrt {n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX₀ : X₀.Nonempty)
    (hlt : boundedCostExtremeValue f X₀ < 1) :
    origExtremeValue f X₀ =
      ENNReal.ofReal
        (Real.sqrt (boundedCostExtremeValue f X₀ / (1 - boundedCostExtremeValue f X₀))) := by
  set m := boundedCostExtremeValue f X₀
  have hm0 : 0 ≤ m := boundedCostExtremeValue_nonneg f hX₀
  have h1m : 0 < 1 - m := sub_pos.mpr hlt
  set R : ℝ := Real.sqrt (m / (1 - m))
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR_cost : R ^ 2 / (1 + R ^ 2) = m := by
    rw [Real.sq_sqrt (div_nonneg hm0 h1m.le)]; field_simp [h1m.ne']; ring
  apply le_antisymm
  · rw [origExtremeValue_def]; refine sSup_le ?_
    rintro _ ⟨τ, γ, hγ, rfl⟩
    have hcost : boundedNormCost (γ τ) ≤ R ^ 2 / (1 + R ^ 2) := by
      rw [hR_cost]; exact le_boundedCostExtremeValue_of_isFiniteTrajectory hγ
    have hsq : ‖γ τ‖ ^ 2 ≤ R ^ 2 :=
      (strictMonoOn_div_one_add.le_iff_le (sq_nonneg _) (sq_nonneg R)).mp hcost
    exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) hR0).mp hsq)
  · rcases eq_or_lt_of_le hR0 with hR_zero | hR_pos
    · rw [← hR_zero]; simp
    · refine le_of_forall_lt fun q hq ↦ ?_
      have hq_top : q ≠ ⊤ := ne_top_of_lt hq
      let c : ℝ := max (R / 2) q.toReal
      have hc0 : 0 ≤ c := le_trans (half_pos hR_pos).le (le_max_left _ _)
      have hq_toReal_lt : q.toReal < R := by
        have hq_eq : q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hq_top).symm
        rw [hq_eq] at hq; exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mp hq
      have hc_lt_R : c < R := max_lt (half_lt_self hR_pos) hq_toReal_lt
      have hc_cost : c ^ 2 / (1 + c ^ 2) < boundedCostExtremeValue f X₀ := by
        change c ^ 2 / (1 + c ^ 2) < m
        rw [← hR_cost]; exact strictMonoOn_div_one_add (sq_nonneg c) (sq_nonneg R) (by nlinarith)
      have hq_le_c : q ≤ ENNReal.ofReal c := by
        rw [← ENNReal.ofReal_toReal hq_top]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      exact lt_of_le_of_lt hq_le_c (ofReal_lt_origExtremeValue_of_cost_lt hX₀ hc0 hc_cost)

/-! ### Part 2: Radial Compactification and Poincaré Hemisphere Homeomorphism -/

/-- Extracts the first `n` spatial coordinates `z ∈ ℝⁿ` from `(z, w) ∈ ℝⁿ⁺¹`. -/
def poincareZ {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ y.ofLp (Fin.castSucc i))

theorem poincareZ_def {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    poincareZ y = WithLp.toLp 2 (fun i ↦ y.ofLp (Fin.castSucc i)) := by rfl

@[simp] theorem poincareZ_ofLp {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (poincareZ y).ofLp = fun i ↦ y.ofLp (Fin.castSucc i) := by rfl

/-- Extracts the homogenizing coordinate `w = y_{n+1} ∈ ℝ` from `(z, w) ∈ ℝⁿ⁺¹`. -/
def poincareW {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  y.ofLp (Fin.last n)

theorem poincareW_def {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    poincareW y = y.ofLp (Fin.last n) := by rfl

/-- Pairs `z ∈ ℝⁿ` and `w ∈ ℝ` into `(z, w) ∈ ℝⁿ⁺¹`. -/
def poincarePair {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i ↦ z.ofLp i) w)

theorem poincarePair_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    poincarePair z w = WithLp.toLp 2 (Fin.snoc (fun i ↦ z.ofLp i) w) := by rfl
@[simp] theorem poincarePair_ofLp_castSucc {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (w : ℝ)
    (i : Fin n) : (poincarePair z w).ofLp (Fin.castSucc i) = z.ofLp i := by simp [poincarePair]
@[simp] theorem poincarePair_ofLp_last {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    (poincarePair z w).ofLp (Fin.last n) = w := by simp [poincarePair]
@[simp] theorem poincareZ_poincarePair {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    poincareZ (poincarePair z w) = z := by ext i; exact poincarePair_ofLp_castSucc z w i
@[simp] theorem poincareW_poincarePair {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    poincareW (poincarePair z w) = w := poincarePair_ofLp_last z w

@[simp] theorem poincarePair_poincareZ_poincareW {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    poincarePair (poincareZ y) (poincareW y) = y := by
  ext j
  exact Fin.lastCases (poincarePair_ofLp_last _ _) (fun i ↦ poincarePair_ofLp_castSucc _ _ i) j

@[simp] theorem poincareZ_add {n : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    poincareZ (y₁ + y₂) = poincareZ y₁ + poincareZ y₂ := by ext i; rfl
@[simp] theorem poincareZ_smul {n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    poincareZ (c • y) = c • poincareZ y := by ext i; rfl
@[simp] theorem poincareW_add {n : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    poincareW (y₁ + y₂) = poincareW y₁ + poincareW y₂ := by rfl
@[simp] theorem poincareW_smul {n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    poincareW (c • y) = c * poincareW y := by rfl
@[simp] theorem poincarePair_add {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin n)) (w₁ w₂ : ℝ) :
    poincarePair z₁ w₁ + poincarePair z₂ w₂ = poincarePair (z₁ + z₂) (w₁ + w₂) := by
  ext j; refine Fin.lastCases ?_ ?_ j <;> simp [poincarePair]
@[simp] theorem poincarePair_sub {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin n)) (w₁ w₂ : ℝ) :
    poincarePair z₁ w₁ - poincarePair z₂ w₂ = poincarePair (z₁ - z₂) (w₁ - w₂) := by
  ext j; refine Fin.lastCases ?_ ?_ j <;> simp [poincarePair]
@[simp] theorem poincarePair_smul {n : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    c • poincarePair z w = poincarePair (c • z) (c * w) := by
  ext j; refine Fin.lastCases ?_ ?_ j <;> simp [poincarePair]

@[simp] theorem norm_sq_poincarePair {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (w : ℝ) :
    ‖poincarePair z w‖ ^ 2 = ‖z‖ ^ 2 + w ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp [poincarePair]

@[simp] theorem norm_sq_poincareZ_add_poincareW_sq {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖poincareZ y‖ ^ 2 + poincareW y ^ 2 = ‖y‖ ^ 2 := by
  have h := norm_sq_poincarePair (poincareZ y) (poincareW y)
  rw [poincarePair_poincareZ_poincareW] at h; exact h.symm

@[fun_prop] theorem contDiff_poincareZ {n : ℕ} {m : WithTop ℕ∞} : ContDiff ℝ m (@poincareZ n) :=
  contDiff_piLp' 2 fun i ↦ contDiff_piLp_apply (p := 2) (i := Fin.castSucc i)
@[fun_prop] theorem continuous_poincareZ {n : ℕ} : Continuous (@poincareZ n) :=
  (contDiff_poincareZ (m := (⊤ : ℕ∞))).continuous
@[fun_prop] theorem contDiff_poincareW {n : ℕ} {m : WithTop ℕ∞} : ContDiff ℝ m (@poincareW n) :=
  contDiff_piLp_apply (p := 2) (i := Fin.last n)
@[fun_prop] theorem continuous_poincareW {n : ℕ} : Continuous (@poincareW n) :=
  (contDiff_poincareW (m := (⊤ : ℕ∞))).continuous

theorem ContDiff.poincarePair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {m : WithTop ℕ∞} {f : E → EuclideanSpace ℝ (Fin n)} {g : E → ℝ}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (fun x ↦ poincarePair (f x) (g x)) := by
  refine contDiff_piLp' 2 fun j ↦ Fin.lastCases ?_ ?_ j
  · simpa [poincarePair] using hg
  · intro i; simpa [poincarePair] using ((contDiff_piLp 2).mp hf) i

@[fun_prop] theorem contDiff_poincarePair {n : ℕ} {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ poincarePair p.1 p.2) :=
  ContDiff.poincarePair contDiff_fst contDiff_snd
@[fun_prop] theorem continuous_poincarePair {n : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ poincarePair p.1 p.2) :=
  (contDiff_poincarePair (m := (⊤ : ℕ∞))).continuous

theorem Continuous.poincarePair {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : X → EuclideanSpace ℝ (Fin n)} {g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ poincarePair (f x) (g x)) :=
  continuous_poincarePair.comp (hf.prodMk hg)

/-- The closed Poincaré hemisphere `ℬ = {(z, w) ∈ ℝⁿ⁺¹ | ‖(z, w)‖² = 1 ∧ w ≥ 0}`. -/
def poincareHemisphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {y | ‖y‖ ^ 2 = 1 ∧ 0 ≤ poincareW y}
theorem poincareHemisphere_def (n : ℕ) :
    poincareHemisphere n = {y | ‖y‖ ^ 2 = 1 ∧ 0 ≤ poincareW y} := by rfl
@[simp, grind =] theorem mem_poincareHemisphere_iff {n : ℕ}
    {y : EuclideanSpace ℝ (Fin (n + 1))} :
    y ∈ poincareHemisphere n ↔ ‖y‖ ^ 2 = 1 ∧ 0 ≤ poincareW y := by rfl

theorem norm_eq_one_of_mem_poincareHemisphere {n : ℕ} {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ poincareHemisphere n) : ‖y‖ = 1 := by
  rw [mem_poincareHemisphere_iff] at hy
  exact (sq_eq_sq₀ (norm_nonneg y) zero_le_one).mp (by simpa using hy.1)

theorem poincareHemisphere_eq_sphere_inter (n : ℕ) :
    poincareHemisphere n =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ∩ {y | 0 ≤ poincareW y} := by
  ext y
  simp only [mem_poincareHemisphere_iff, Metric.mem_sphere, dist_zero_right, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨hsq, hw⟩ ↦ ⟨norm_eq_one_of_mem_poincareHemisphere (by exact ⟨hsq, hw⟩), hw⟩,
    fun ⟨hn, hw⟩ ↦ ⟨by rw [hn, one_pow], hw⟩⟩

theorem isClosed_poincareHemisphere (n : ℕ) : IsClosed (poincareHemisphere n) := by
  rw [poincareHemisphere_eq_sphere_inter]
  exact isClosed_sphere.inter (isClosed_le continuous_const continuous_poincareW)
theorem isCompact_poincareHemisphere (n : ℕ) : IsCompact (poincareHemisphere n) := by
  rw [poincareHemisphere_eq_sphere_inter]
  exact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).inter_right
    (isClosed_le continuous_const continuous_poincareW)

/-- Smooth Poincaré lifting `x ↦ (x / √(1 + ‖x‖²), 1 / √(1 + ‖x‖²))` of `ℝⁿ` into the open upper
Poincaré hemisphere. -/
noncomputable def poincareLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  poincarePair ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x) (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹
theorem poincareLift_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    poincareLift x =
      poincarePair ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x) (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ := by rfl
@[simp] theorem poincareZ_poincareLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    poincareZ (poincareLift x) = (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x := by simp [poincareLift]
@[simp] theorem poincareW_poincareLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    poincareW (poincareLift x) = (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ := by simp [poincareLift]
theorem poincareW_poincareLift_pos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    0 < poincareW (poincareLift x) := by
  rw [poincareW_poincareLift]; exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem poincareLift_mem_poincareHemisphere {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    poincareLift x ∈ poincareHemisphere n := by
  rw [mem_poincareHemisphere_iff]
  refine ⟨?_, (poincareW_poincareLift_pos x).le⟩
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [poincareLift, norm_sq_poincarePair, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow, inv_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']; ring

theorem inv_poincareW_smul_poincareZ_poincareLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (poincareW (poincareLift x))⁻¹ • poincareZ (poincareLift x) = x := by
  have hne : Real.sqrt (1 + ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [poincareW_poincareLift, poincareZ_poincareLift, inv_inv, smul_smul, mul_inv_cancel₀ hne,
    one_smul]

/-- Right-inverse identity on the open upper Poincaré hemisphere: lifting `(w⁻¹ • z)` recovers
`y` whenever `y ∈ poincareHemisphere n` and `0 < poincareW y`. -/
theorem poincareLift_inv_poincareW_smul_poincareZ {n : ℕ}
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ poincareHemisphere n) (hw : 0 < poincareW y) :
    poincareLift ((poincareW y)⁻¹ • poincareZ y) = y := by
  rw [mem_poincareHemisphere_iff] at hy
  let x := (poincareW y)⁻¹ • poincareZ y
  have hnorm_sq : 1 + ‖x‖ ^ 2 = (poincareW y)⁻¹ ^ 2 := by
    have hy1 : ‖poincareZ y‖ ^ 2 + poincareW y ^ 2 = 1 := by
      rw [norm_sq_poincareZ_add_poincareW_sq, hy.1]
    dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le), mul_pow]
    field_simp [hw.ne']; linarith
  have hsqrt : (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ = poincareW y := by
    rw [hnorm_sq, Real.sqrt_sq (inv_nonneg.mpr hw.le), inv_inv]
  change poincareLift x = y
  rw [poincareLift, hsqrt]; dsimp [x]
  rw [smul_smul, mul_inv_cancel₀ hw.ne', one_smul, poincarePair_poincareZ_poincareW]

/-- Under `poincareLift`, the squared spatial norm `‖z‖²` equals `boundedNormCost x`. -/
theorem norm_sq_poincareZ_poincareLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖poincareZ (poincareLift x)‖ ^ 2 = boundedNormCost x := by
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [poincareZ_poincareLift, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
    Real.sq_sqrt hpos.le, boundedNormCost, inv_mul_eq_div]

theorem poincareLift_injective {n : ℕ} : Function.Injective (@poincareLift n) := by
  intro x y hxy
  rw [← inv_poincareW_smul_poincareZ_poincareLift x,
    ← inv_poincareW_smul_poincareZ_poincareLift y, hxy]

@[fun_prop] theorem contDiff_poincareLift {n : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (@poincareLift n) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖x‖ ^ 2) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖x‖ ^ 2) =
        fun x ↦ 1 + ∑ i : Fin n, (x i) ^ 2 := by ext x; rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    exact contDiff_const.add (ContDiff.sum fun i _ ↦ (contDiff_piLp_apply (p := 2) (i := i)).pow 2)
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (1 + ‖x‖ ^ 2)) :=
    h1.sqrt fun _ ↦ by positivity
  have hinv : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹) :=
    hsqrt.inv fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  exact ContDiff.poincarePair (hinv.smul contDiff_id) hinv
@[fun_prop] theorem continuous_poincareLift {n : ℕ} : Continuous (@poincareLift n) :=
  contDiff_poincareLift.continuous

/-- Intrinsic radial compactification `ℝⁿ ⊔ Sⁿ⁻¹` of `EuclideanSpace ℝ (Fin n)`, adjoining one
point at infinity `∞ · a` for each unit direction `a ∈ Sⁿ⁻¹`. -/
@[expose] def RadialCompactification (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) ⊕ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
/-- Embeds a finite vector `x ∈ ℝⁿ` into `RadialCompactification n`. -/
@[expose] def RadialCompactification.ofFinite {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    RadialCompactification n := Sum.inl x
/-- Embeds a unit direction `a ∈ Sⁿ⁻¹` as the point at infinity `∞ · a` in
`RadialCompactification n`. -/
@[expose] def RadialCompactification.ofDir {n : ℕ}
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : RadialCompactification n := Sum.inr a
theorem RadialCompactification.ofFinite_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    RadialCompactification.ofFinite x = (Sum.inl x : RadialCompactification n) := by rfl
theorem RadialCompactification.ofDir_def {n : ℕ}
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    RadialCompactification.ofDir a = (Sum.inr a : RadialCompactification n) := by rfl

/-- Intrinsic directional-cone topology on `RadialCompactification n`: a subset `S` is open iff
its finite part is open in `ℝⁿ` and every boundary direction `a` in `S` admits an open directional
neighborhood `U ∋ a` and radius threshold `R > 0` whose infinite directions and finite vectors
`x` with `‖x‖ > R` and `‖x‖⁻¹ • x ∈ U` all belong to `S`. -/
instance (n : ℕ) : TopologicalSpace (RadialCompactification n) where
  IsOpen S :=
    IsOpen (RadialCompactification.ofFinite ⁻¹' S) ∧
      ∀ a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        RadialCompactification.ofDir a ∈ S →
        ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ),
          IsOpen U ∧ (a : EuclideanSpace ℝ (Fin n)) ∈ U ∧ 0 < R ∧
          (∀ b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (b : EuclideanSpace ℝ (Fin n)) ∈ U → RadialCompactification.ofDir b ∈ S) ∧
          (∀ x : EuclideanSpace ℝ (Fin n),
            R < ‖x‖ → ‖x‖⁻¹ • x ∈ U → RadialCompactification.ofFinite x ∈ S)
  isOpen_univ :=
    ⟨isOpen_univ, fun _ _ ↦ ⟨Set.univ, 1, isOpen_univ, Set.mem_univ _, zero_lt_one,
      fun _ _ ↦ Set.mem_univ _, fun _ _ _ ↦ Set.mem_univ _⟩⟩
  isOpen_inter S T hS hT := by
    refine ⟨hS.1.inter hT.1, fun a ha ↦ ?_⟩
    obtain ⟨U₁, R₁, hU₁, haU₁, hR₁, hb₁, hx₁⟩ := hS.2 a ha.1
    obtain ⟨U₂, R₂, hU₂, haU₂, _, hb₂, hx₂⟩ := hT.2 a ha.2
    refine ⟨U₁ ∩ U₂, max R₁ R₂, hU₁.inter hU₂, ⟨haU₁, haU₂⟩, lt_max_of_lt_left hR₁,
      fun b hb ↦ ⟨hb₁ b hb.1, hb₂ b hb.2⟩, fun x hx hdir ↦
        ⟨hx₁ x (lt_of_le_of_lt (le_max_left _ _) hx) hdir.1,
          hx₂ x (lt_of_le_of_lt (le_max_right _ _) hx) hdir.2⟩⟩
  isOpen_sUnion s hs := by
    refine ⟨?_, fun a ⟨S, hSs, haS⟩ ↦ ?_⟩
    · rw [Set.preimage_sUnion]; exact isOpen_biUnion fun S hSs ↦ (hs S hSs).1
    · obtain ⟨U, R, hU, haU, hR, hb, hx⟩ := (hs S hSs).2 a haS
      exact ⟨U, R, hU, haU, hR,
        fun b hbU ↦ ⟨S, hSs, hb b hbU⟩, fun x hxR hdir ↦ ⟨S, hSs, hx x hxR hdir⟩⟩

@[simp, grind =]
theorem RadialCompactification.isOpen_iff {n : ℕ} {S : Set (RadialCompactification n)} :
    IsOpen S ↔
      IsOpen ((Sum.inl : EuclideanSpace ℝ (Fin n) → RadialCompactification n) ⁻¹' S) ∧
        ∀ a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (Sum.inr a : RadialCompactification n) ∈ S →
          ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ),
            IsOpen U ∧ (a : EuclideanSpace ℝ (Fin n)) ∈ U ∧ 0 < R ∧
            (∀ b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              (b : EuclideanSpace ℝ (Fin n)) ∈ U → (Sum.inr b : RadialCompactification n) ∈ S) ∧
            (∀ x : EuclideanSpace ℝ (Fin n),
              R < ‖x‖ → ‖x‖⁻¹ • x ∈ U → (Sum.inl x : RadialCompactification n) ∈ S) := by
  rfl

theorem poincareZ_mem_sphere_of_not_poincareW_pos {n : ℕ}
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ poincareHemisphere n)
    (hw : ¬ 0 < poincareW y) :
    poincareZ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [mem_poincareHemisphere_iff] at hy
  have hw0 : poincareW y = 0 := le_antisymm (not_lt.mp hw) hy.2
  have hsq : ‖poincareZ y‖ ^ 2 = 1 ^ 2 := by
    have h := norm_sq_poincareZ_add_poincareW_sq y; rw [hw0, hy.1] at h; linarith
  rw [Metric.mem_sphere, dist_zero_right]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private theorem poincarePair_dir_mem_poincareHemisphere {n : ℕ}
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    poincarePair a.1 0 ∈ poincareHemisphere n := by
  have ha : ‖(a : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
  rw [mem_poincareHemisphere_iff, norm_sq_poincarePair, ha, poincareW_poincarePair]; norm_num

private noncomputable def poincareToHemisphere (n : ℕ) :
    RadialCompactification n → poincareHemisphere n
  | Sum.inl x => ⟨poincareLift x, poincareLift_mem_poincareHemisphere x⟩
  | Sum.inr a => ⟨poincarePair a.1 0, poincarePair_dir_mem_poincareHemisphere a⟩

private noncomputable def poincareFromHemisphere (n : ℕ) (y : poincareHemisphere n) :
    RadialCompactification n :=
  if h : 0 < poincareW y.1 then
    RadialCompactification.ofFinite ((poincareW y.1)⁻¹ • poincareZ y.1)
  else
    RadialCompactification.ofDir ⟨poincareZ y.1, poincareZ_mem_sphere_of_not_poincareW_pos y.2 h⟩

private theorem poincareFromHemisphere_of_pos {n : ℕ} (y : poincareHemisphere n)
    (hw : 0 < poincareW y.1) :
    poincareFromHemisphere n y =
      RadialCompactification.ofFinite ((poincareW y.1)⁻¹ • poincareZ y.1) := by
  dsimp [poincareFromHemisphere]; split_ifs; rfl

private theorem poincareFromHemisphere_of_not_pos {n : ℕ} (y : poincareHemisphere n)
    (hw : ¬ 0 < poincareW y.1) :
    poincareFromHemisphere n y = RadialCompactification.ofDir
      ⟨poincareZ y.1, poincareZ_mem_sphere_of_not_poincareW_pos y.2 hw⟩ := by
  dsimp [poincareFromHemisphere]; split_ifs; rfl

private theorem poincareFrom_to (n : ℕ) (p : RadialCompactification n) :
    poincareFromHemisphere n (poincareToHemisphere n p) = p := by
  cases p with
  | inl x =>
    rw [poincareFromHemisphere_of_pos _ (poincareW_poincareLift_pos x)]
    change RadialCompactification.ofFinite ((poincareW (poincareLift x))⁻¹ •
      poincareZ (poincareLift x)) = RadialCompactification.ofFinite x
    rw [inv_poincareW_smul_poincareZ_poincareLift]
  | inr a =>
    have hnot : ¬ 0 < poincareW (poincarePair a.1 0) := by simp
    rw [poincareFromHemisphere_of_not_pos _ hnot]
    change RadialCompactification.ofDir _ = RadialCompactification.ofDir a
    congr 1; apply Subtype.ext; exact poincareZ_poincarePair a.1 0

private theorem poincareTo_from (n : ℕ) (y : poincareHemisphere n) :
    poincareToHemisphere n (poincareFromHemisphere n y) = y := by
  apply Subtype.ext
  by_cases hw : 0 < poincareW y.1
  · rw [poincareFromHemisphere_of_pos y hw]
    exact poincareLift_inv_poincareW_smul_poincareZ y.2 hw
  · rw [poincareFromHemisphere_of_not_pos y hw]
    have hy := y.2; rw [mem_poincareHemisphere_iff] at hy
    have hw0 : poincareW y.1 = 0 := le_antisymm (not_lt.mp hw) hy.2
    change poincarePair (poincareZ y.1) 0 = y.1
    conv_rhs => rw [← poincarePair_poincareZ_poincareW y.1, hw0]

private theorem dist_poincarePair_zero {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    dist (poincarePair z₁ 0) (poincarePair z₂ 0) = dist z₁ z₂ := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_eq_norm, dist_eq_norm, poincarePair_sub, norm_sq_poincarePair]; ring

private theorem continuous_poincareToHemisphere (n : ℕ) : Continuous (poincareToHemisphere n) := by
  rw [continuous_def]; intro V hV
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hV
  rw [RadialCompactification.isOpen_iff]
  refine ⟨hW_open.preimage continuous_poincareLift, fun a ha ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open (poincarePair a.1 0) ha
  refine ⟨Metric.ball a.1 (ε / 2), 3 / ε, Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos hε), div_pos zero_lt_three hε, ?_, ?_⟩
  · intro b hb; change poincarePair b.1 0 ∈ W; apply hball
    rw [Metric.mem_ball] at hb ⊢; rw [dist_poincarePair_zero]; linarith
  · intro x hxR hdir; change poincareLift x ∈ W; apply hball
    rw [Metric.mem_ball] at hdir ⊢
    have hx_pos : 0 < ‖x‖ := lt_trans (div_pos zero_lt_three hε) hxR
    let u := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']
    have hx_eq : ‖x‖ • u = x := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    let w := (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹
    have hw_pos : 0 < w := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hw_sq : w ^ 2 = (1 + ‖x‖ ^ 2)⁻¹ := by dsimp [w]; rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hwx_sq : (w * ‖x‖) ^ 2 + w ^ 2 = 1 := by rw [mul_pow, hw_sq]; field_simp; ring
    have hwx_le_one : w * ‖x‖ ≤ 1 := by nlinarith [sq_nonneg w, mul_nonneg hw_pos.le hx_pos.le]
    have hdist_u_sq : dist (poincareLift x) (poincarePair u 0) ^ 2 ≤ 2 * w ^ 2 := by
      have hlift_eq : poincareLift x = poincarePair ((w * ‖x‖) • u) w := by
        change poincarePair (w • x) w = _; conv_lhs => rw [← hx_eq, smul_smul]
      rw [hlift_eq, dist_eq_norm, poincarePair_sub, sub_zero, norm_sq_poincarePair,
        show (w * ‖x‖) • u - u = (w * ‖x‖ - 1) • u by rw [sub_smul, one_smul],
        norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
      nlinarith [mul_nonneg hw_pos.le hx_pos.le]
    have hw_lt : w ^ 2 < ε ^ 2 / 9 := by
      rw [hw_sq]
      have hsqx : (3 / ε) ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ hxR (by positivity) (by decide)
      have hinv := inv_strictAnti₀ (by positivity : 0 < 9 / ε ^ 2)
        (by linarith [show (3 / ε) ^ 2 = 9 / ε ^ 2 by ring] : 9 / ε ^ 2 < 1 + ‖x‖ ^ 2)
      rwa [show (9 / ε ^ 2)⁻¹ = ε ^ 2 / 9 by field_simp] at hinv
    have hdist_u : dist (poincareLift x) (poincarePair u 0) < ε / 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith : _ ^ 2 < (ε / 2) ^ 2)
    calc dist (poincareLift x) (poincarePair a.1 0)
        ≤ dist (poincareLift x) (poincarePair u 0) +
            dist (poincarePair u 0) (poincarePair a.1 0) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by rw [dist_poincarePair_zero]; linarith
      _ = ε := add_halves ε

private theorem continuous_poincareFromHemisphere (n : ℕ) :
    Continuous (poincareFromHemisphere n) := by
  rw [continuous_def]; intro S hS; rw [RadialCompactification.isOpen_iff] at hS
  rw [isOpen_iff_forall_mem_open]; intro y hy
  by_cases hw : 0 < poincareW y.1
  · have hy_mem : (poincareW y.1)⁻¹ • poincareZ y.1 ∈
        (Sum.inl : EuclideanSpace ℝ (Fin n) → RadialCompactification n) ⁻¹' S := by
      change poincareFromHemisphere n y ∈ S at hy; rwa [poincareFromHemisphere_of_pos y hw] at hy
    let Opos : Set (EuclideanSpace ℝ (Fin (n + 1))) := {v | 0 < poincareW v}
    have hOpos : IsOpen Opos := isOpen_lt continuous_const continuous_poincareW
    let Φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
      fun v ↦ (poincareW v)⁻¹ • poincareZ v
    have hΦ_cont : ContinuousOn Φ Opos :=
      (continuous_poincareW.continuousOn.inv₀ fun v hv ↦ (Set.mem_ofPred_eq.mp hv).ne').smul
        continuous_poincareZ.continuousOn
    let W := Opos ∩ Φ ⁻¹' ((Sum.inl : _ → RadialCompactification n) ⁻¹' S)
    refine ⟨Subtype.val ⁻¹' W, ?_, (hΦ_cont.isOpen_inter_preimage hOpos hS.1).preimage
      continuous_subtype_val, ⟨hw, hy_mem⟩⟩
    intro q hq; change poincareFromHemisphere n q ∈ S
    rw [poincareFromHemisphere_of_pos q hq.1]; exact hq.2
  · let a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨poincareZ y.1, poincareZ_mem_sphere_of_not_poincareW_pos y.2 hw⟩
    have haS : (Sum.inr a : RadialCompactification n) ∈ S := by
      change poincareFromHemisphere n y ∈ S at hy
      rwa [poincareFromHemisphere_of_not_pos y hw] at hy
    obtain ⟨U, R, hU_open, haU, hR_pos, hbS, hxS⟩ := hS.2 a haS
    let Oz : Set (EuclideanSpace ℝ (Fin (n + 1))) := {v | (1 : ℝ) / 2 < ‖poincareZ v‖}
    have hOz_open : IsOpen Oz := isOpen_lt continuous_const continuous_poincareZ.norm
    let Ψ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
      fun v ↦ ‖poincareZ v‖⁻¹ • poincareZ v
    have hΨ_cont : ContinuousOn Ψ Oz :=
      (continuous_poincareZ.norm.continuousOn.inv₀ fun v hv ↦ by
        linarith [Set.mem_ofPred_eq.mp hv]).smul continuous_poincareZ.continuousOn
    let Ow : Set (EuclideanSpace ℝ (Fin (n + 1))) := {v | poincareW v < 1 / (2 * R)}
    have hOw_open : IsOpen Ow := isOpen_lt continuous_poincareW continuous_const
    let W := (Oz ∩ Ψ ⁻¹' U) ∩ Ow
    have hy_norm : ‖poincareZ y.1‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
    have hyW : y.1 ∈ W := by
      have hy2 := y.2; rw [mem_poincareHemisphere_iff] at hy2
      have hw0 : poincareW y.1 = 0 := le_antisymm (not_lt.mp hw) hy2.2
      change ((1 : ℝ) / 2 < ‖poincareZ y.1‖ ∧ ‖poincareZ y.1‖⁻¹ • poincareZ y.1 ∈ U) ∧
        poincareW y.1 < 1 / (2 * R)
      rw [hy_norm, inv_one, one_smul, hw0]; exact ⟨⟨by norm_num, haU⟩, by positivity⟩
    refine ⟨Subtype.val ⁻¹' W, ?_, ((hΨ_cont.isOpen_inter_preimage hOz_open hU_open).inter
      hOw_open).preimage continuous_subtype_val, hyW⟩
    intro q ⟨⟨hqz, hqΨ⟩, hqw_lt⟩; change poincareFromHemisphere n q ∈ S
    by_cases hqw : 0 < poincareW q.1
    · rw [poincareFromHemisphere_of_pos q hqw]
      let x := (poincareW q.1)⁻¹ • poincareZ q.1
      have hqz_pos : 0 < ‖poincareZ q.1‖ := by linarith [Set.mem_ofPred_eq.mp hqz]
      have hx_norm : ‖x‖ = (poincareW q.1)⁻¹ * ‖poincareZ q.1‖ := by
        dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqw.le)]
      have hxR : R < ‖x‖ := by
        rw [hx_norm, inv_mul_eq_div, lt_div_iff₀ hqw]
        have hlt : poincareW q.1 < 1 / (2 * R) := hqw_lt
        have hmul := mul_lt_mul_of_pos_left hlt hR_pos
        field_simp [hR_pos.ne'] at hmul; linarith [Set.mem_ofPred_eq.mp hqz]
      have hdir_eq : ‖x‖⁻¹ • x = Ψ q.1 := by
        rw [hx_norm]; dsimp [x, Ψ]; rw [smul_smul, mul_inv_rev]; congr 1
        field_simp [hqw.ne', hqz_pos.ne']
      exact hxS x hxR (hdir_eq ▸ hqΨ)
    · let b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨poincareZ q.1, poincareZ_mem_sphere_of_not_poincareW_pos q.2 hqw⟩
      rw [poincareFromHemisphere_of_not_pos q hqw]
      have hb_norm : ‖poincareZ q.1‖ = 1 := mem_sphere_zero_iff_norm.mp b.2
      have heq : (b : EuclideanSpace ℝ (Fin n)) = Ψ q.1 := by
        dsimp [b, Ψ]; rw [hb_norm, inv_one, one_smul]
      exact hbS b (heq ▸ hqΨ)

/-- Homeomorphism between the intrinsic radial compactification `RadialCompactification n` and the
Poincaré hemisphere `poincareHemisphere n`. -/
noncomputable def poincareHomeomorph (n : ℕ) :
    RadialCompactification n ≃ₜ poincareHemisphere n where
  toFun := poincareToHemisphere n
  invFun := poincareFromHemisphere n
  left_inv := poincareFrom_to n
  right_inv := poincareTo_from n
  continuous_toFun := continuous_poincareToHemisphere n
  continuous_invFun := continuous_poincareFromHemisphere n

@[simp] theorem poincareHomeomorph_inl {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (poincareHomeomorph n (Sum.inl x) : EuclideanSpace ℝ (Fin (n + 1))) = poincareLift x := by rfl
@[simp] theorem poincareHomeomorph_ofFinite {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (poincareHomeomorph n (RadialCompactification.ofFinite x) :
      EuclideanSpace ℝ (Fin (n + 1))) = poincareLift x := by rfl
@[simp] theorem poincareHomeomorph_inr {n : ℕ}
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (poincareHomeomorph n (Sum.inr a) : EuclideanSpace ℝ (Fin (n + 1))) = poincarePair a.1 0 := by
  rfl
@[simp] theorem poincareHomeomorph_ofDir {n : ℕ}
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (poincareHomeomorph n (RadialCompactification.ofDir a) :
      EuclideanSpace ℝ (Fin (n + 1))) = poincarePair a.1 0 := by rfl

theorem poincareHomeomorph_symm_of_poincareW_pos {n : ℕ} (y : poincareHemisphere n)
    (hw : 0 < poincareW y.1) :
    (poincareHomeomorph n).symm y = Sum.inl ((poincareW y.1)⁻¹ • poincareZ y.1) :=
  poincareFromHemisphere_of_pos y hw

theorem poincareHomeomorph_symm_of_not_poincareW_pos {n : ℕ} (y : poincareHemisphere n)
    (hw : ¬ 0 < poincareW y.1) :
    (poincareHomeomorph n).symm y =
      Sum.inr ⟨poincareZ y.1, poincareZ_mem_sphere_of_not_poincareW_pos y.2 hw⟩ :=
  poincareFromHemisphere_of_not_pos y hw

instance (n : ℕ) : CompactSpace (RadialCompactification n) := by
  have : CompactSpace (poincareHemisphere n) :=
    isCompact_iff_compactSpace.mp (isCompact_poincareHemisphere n)
  exact (poincareHomeomorph n).symm.compactSpace

instance (n : ℕ) : T2Space (RadialCompactification n) := (poincareHomeomorph n).symm.t2Space

/-! ### Part 3: Polynomial Homogenization and Initial Set Equivalence -/

/-- Degree-`d` homogenization of `p ∈ ℝ[x₁, …, xₙ]` in `ℝ[z₁, …, zₙ, w]`. -/
noncomputable def homogenizeAt {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    MvPolynomial.homogeneousComponent j (MvPolynomial.rename Fin.castSucc p) *
      MvPolynomial.X (Fin.last n) ^ (d - j)

theorem homogenizeAt_def {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    homogenizeAt d p =
      ∑ j ∈ Finset.range (d + 1),
        MvPolynomial.homogeneousComponent j (MvPolynomial.rename Fin.castSucc p) *
          MvPolynomial.X (Fin.last n) ^ (d - j) := by rfl

/-- Canonical homogenization `w^{deg(p)} p(z / w)` of `p ∈ ℝ[x₁, …, xₙ]` at its own total
degree. -/
noncomputable def homogenizePoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin (n + 1)) ℝ := homogenizeAt p.totalDegree p

theorem homogenizePoly_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    homogenizePoly p = homogenizeAt p.totalDegree p := by rfl

theorem isHomogeneous_homogenizeAt {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (homogenizeAt d p).IsHomogeneous d := by
  rw [homogenizeAt_def]; refine MvPolynomial.IsHomogeneous.sum _ _ d fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hmul := (MvPolynomial.homogeneousComponent_isHomogeneous j
    (MvPolynomial.rename Fin.castSucc p)).mul
    (MvPolynomial.isHomogeneous_X_pow (R := ℝ) (Fin.last n) (d - j))
  rwa [Nat.add_sub_cancel' hjd] at hmul

theorem isHomogeneous_homogenizePoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (homogenizePoly p).IsHomogeneous p.totalDegree := by
  rw [homogenizePoly_def]; exact isHomogeneous_homogenizeAt p.totalDegree p
theorem totalDegree_homogenizeAt_le {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (homogenizeAt d p).totalDegree ≤ d := (isHomogeneous_homogenizeAt d p).totalDegree_le
theorem totalDegree_homogenizePoly_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (homogenizePoly p).totalDegree ≤ p.totalDegree :=
  (isHomogeneous_homogenizePoly p).totalDegree_le

private theorem eval_smul_of_isHomogeneous {n j : ℕ} {q : MvPolynomial (Fin n) ℝ}
    (hq : q.IsHomogeneous j) (c : ℝ) (v : Fin n → ℝ) :
    MvPolynomial.eval (c • v) q = c ^ j * MvPolynomial.eval v q := by
  rw [← q.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : ∑ i ∈ m.support, m i = j := (hq.degree_eq_sum_deg_support hm).symm
  simp only [MvPolynomial.eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- Evaluating `homogenizeAt d p` (`deg(p) ≤ d`) at `(z, w)` with `w ≠ 0` yields
`w ^ d * p(w⁻¹ • z)`. -/
theorem evalEuclid_homogenizeAt_poincarePair {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) (z : EuclideanSpace ℝ (Fin n)) {w : ℝ} (hw : w ≠ 0) :
    evalEuclid (homogenizeAt d p) (poincarePair z w) = w ^ d * evalEuclid p (w⁻¹ • z) := by
  rw [homogenizeAt_def, evalEuclid_sum]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      evalEuclid (MvPolynomial.homogeneousComponent j (MvPolynomial.rename Fin.castSucc p) *
        MvPolynomial.X (Fin.last n) ^ (d - j)) (poincarePair z w) =
      w ^ d * evalEuclid (MvPolynomial.homogeneousComponent j p) (w⁻¹ • z) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [evalEuclid_mul, evalEuclid_pow, evalEuclid_X, poincarePair_ofLp_last,
      ← MvPolynomial.rename_homogeneousComponent, evalEuclid_def, MvPolynomial.eval_rename]
    have hcomp : (fun i ↦ (poincarePair z w).ofLp i) ∘ Fin.castSucc =
        w • (fun i ↦ (w⁻¹ • z).ofLp i) := by ext i; simp [poincarePair, mul_inv_cancel_left₀ hw]
    rw [hcomp, eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous j p),
      ← evalEuclid_def]
    calc (w ^ j * evalEuclid (MvPolynomial.homogeneousComponent j p) (w⁻¹ • z)) * w ^ (d - j)
        = w ^ (j + (d - j)) * evalEuclid (MvPolynomial.homogeneousComponent j p) (w⁻¹ • z) := by
          rw [pow_add]; ring
      _ = w ^ d * evalEuclid (MvPolynomial.homogeneousComponent j p) (w⁻¹ • z) := by
          rw [Nat.add_sub_cancel' hjd]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← evalEuclid_sum]
  have hsum_eq : ∑ j ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent j p = p := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp))]
    · exact MvPolynomial.sum_homogeneousComponent p
    · intro j _ hj_not
      exact MvPolynomial.homogeneousComponent_eq_zero j p
        (Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hj_not)))
  rw [hsum_eq]

/-- Evaluating `homogenizePoly p` at `(z, w)` with `w ≠ 0` yields
`w ^ p.totalDegree * p(w⁻¹ • z)`. -/
theorem evalEuclid_homogenizePoly_poincarePair {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) {w : ℝ} (hw : w ≠ 0) :
    evalEuclid (homogenizePoly p) (poincarePair z w) =
      w ^ p.totalDegree * evalEuclid p (w⁻¹ • z) := by
  rw [homogenizePoly_def]; exact evalEuclid_homogenizeAt_poincarePair le_rfl z hw

/-- On the equator `w = 0`, `homogenizeAt d p` evaluates to the degree-`d` homogeneous component
of `p` at `z`. -/
theorem evalEuclid_homogenizeAt_poincarePair_zero {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    evalEuclid (homogenizeAt d p) (poincarePair z 0) =
      evalEuclid (MvPolynomial.homogeneousComponent d p) z := by
  rw [homogenizeAt_def, evalEuclid_sum, Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range d,
      evalEuclid (MvPolynomial.homogeneousComponent j (MvPolynomial.rename Fin.castSucc p) *
        MvPolynomial.X (Fin.last n) ^ (d - j)) (poincarePair z 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [evalEuclid_mul, evalEuclid_pow, evalEuclid_X, poincarePair_ofLp_last,
      zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj)), mul_zero]
  have hf : ((fun i ↦ (poincarePair z 0).ofLp i) ∘ Fin.castSucc) = fun i ↦ z.ofLp i :=
    funext fun i ↦ poincarePair_ofLp_castSucc z 0 i
  rw [hzero, zero_add, Nat.sub_self, pow_zero, mul_one,
    ← MvPolynomial.rename_homogeneousComponent, evalEuclid_def, evalEuclid_def,
    MvPolynomial.eval_rename, hf]

theorem evalEuclid_homogenizePoly_poincarePair_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    evalEuclid (homogenizePoly p) (poincarePair z 0) =
      evalEuclid (MvPolynomial.homogeneousComponent p.totalDegree p) z := by
  rw [homogenizePoly_def]; exact evalEuclid_homogenizeAt_poincarePair_zero p.totalDegree p z

/-- Direct Poincaré image `poincareLift '' X₀` of an initial set `X₀ ⊆ ℝⁿ`. -/
noncomputable def poincareInitialLift {n : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) := poincareLift '' X₀
theorem poincareInitialLift_def {n : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n))) :
    poincareInitialLift X₀ = poincareLift '' X₀ := by rfl
@[simp, grind =] theorem mem_poincareInitialLift_iff {n : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin (n + 1))} :
    y ∈ poincareInitialLift X₀ ↔ ∃ x ∈ X₀, poincareLift x = y := by rfl
theorem poincareInitialLift_subset_poincareHemisphere {n : ℕ}
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) :
    poincareInitialLift X₀ ⊆ poincareHemisphere n := by
  rintro _ ⟨x, _, rfl⟩; exact poincareLift_mem_poincareHemisphere x

/-- Relation between `poincareInitialLift` and `poincareHomeomorph`: `poincareInitialLift X₀` is
the ambient image of `ofFinite '' X₀` under `poincareHomeomorph n`. -/
theorem poincareInitialLift_eq_image_poincareHomeomorph {n : ℕ}
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) :
    poincareInitialLift X₀ =
      Subtype.val '' (poincareHomeomorph n '' (RadialCompactification.ofFinite '' X₀)) := by
  ext y; simp

/-- Homogenized semialgebraic initial set on the Poincaré hemisphere cut out by the homogenized
inequalities `homogenizePoly (g i) ≥ 0`. -/
noncomputable def homogenizedInitialSet {n N : ℕ} (g : Fin N → MvPolynomial (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {y ∈ poincareHemisphere n | ∀ i, 0 ≤ evalEuclid (homogenizePoly (g i)) y}
theorem homogenizedInitialSet_def {n N : ℕ} (g : Fin N → MvPolynomial (Fin n) ℝ) :
    homogenizedInitialSet g =
      {y ∈ poincareHemisphere n | ∀ i, 0 ≤ evalEuclid (homogenizePoly (g i)) y} := by rfl
@[simp, grind =] theorem mem_homogenizedInitialSet_iff {n N : ℕ}
    {g : Fin N → MvPolynomial (Fin n) ℝ} {y : EuclideanSpace ℝ (Fin (n + 1))} :
    y ∈ homogenizedInitialSet g ↔
      y ∈ poincareHemisphere n ∧ ∀ i, 0 ≤ evalEuclid (homogenizePoly (g i)) y := by rfl
theorem homogenizedInitialSet_subset_poincareHemisphere {n N : ℕ}
    (g : Fin N → MvPolynomial (Fin n) ℝ) :
    homogenizedInitialSet g ⊆ poincareHemisphere n :=
  fun _ hy ↦ (mem_homogenizedInitialSet_iff.mp hy).1
theorem isClosed_homogenizedInitialSet {n N : ℕ} (g : Fin N → MvPolynomial (Fin n) ℝ) :
    IsClosed (homogenizedInitialSet g) := by
  have heq : homogenizedInitialSet g =
      poincareHemisphere n ∩ ⋂ i, {y | 0 ≤ evalEuclid (homogenizePoly (g i)) y} := by ext y; simp
  rw [heq]; exact (isClosed_poincareHemisphere n).inter
    (isClosed_iInter fun i ↦ isClosed_le continuous_const
      (continuous_evalEuclid (homogenizePoly (g i))))
theorem isCompact_homogenizedInitialSet {n N : ℕ} (g : Fin N → MvPolynomial (Fin n) ℝ) :
    IsCompact (homogenizedInitialSet g) :=
  (isCompact_poincareHemisphere n).of_isClosed_subset (isClosed_homogenizedInitialSet g)
    (homogenizedInitialSet_subset_poincareHemisphere g)

private theorem poincareInitialLift_eq_of_forall_poincareW_pos {n N : ℕ}
    {g : Fin N → MvPolynomial (Fin n) ℝ}
    (hw_all : ∀ y ∈ homogenizedInitialSet g, 0 < poincareW y) :
    poincareInitialLift (semialgebraicSet g) = homogenizedInitialSet g := by
  ext y; rw [mem_poincareInitialLift_iff, mem_homogenizedInitialSet_iff]; constructor
  · rintro ⟨x, hx, rfl⟩; rw [mem_semialgebraicSet_iff] at hx
    refine ⟨poincareLift_mem_poincareHemisphere x, fun i ↦ ?_⟩
    have hw : poincareW (poincareLift x) ≠ 0 := (poincareW_poincareLift_pos x).ne'
    have hpair : poincareLift x =
        poincarePair (poincareZ (poincareLift x)) (poincareW (poincareLift x)) :=
      (poincarePair_poincareZ_poincareW _).symm
    rw [hpair, evalEuclid_homogenizePoly_poincarePair (g i) _ hw,
      inv_poincareW_smul_poincareZ_poincareLift]
    exact mul_nonneg (pow_nonneg (poincareW_poincareLift_pos x).le _) (hx i)
  · intro hy
    have hw_pos : 0 < poincareW y := hw_all y (mem_homogenizedInitialSet_iff.mpr hy)
    refine ⟨(poincareW y)⁻¹ • poincareZ y, mem_semialgebraicSet_iff.mpr fun i ↦ ?_,
      poincareLift_inv_poincareW_smul_poincareZ hy.1 hw_pos⟩
    have hineq := hy.2 i
    have hpair : y = poincarePair (poincareZ y) (poincareW y) :=
      (poincarePair_poincareZ_poincareW y).symm
    rw [hpair, evalEuclid_homogenizePoly_poincarePair (g i) _ hw_pos.ne'] at hineq
    exact nonneg_of_mul_nonneg_right hineq (pow_pos hw_pos _)

/-- Ball constraint condition: one of the defining polynomials of `semialgebraicSet g` is
`K - ∑ j, xⱼ²`. -/
def HasBallConstraint {n N : ℕ} (g : Fin N → MvPolynomial (Fin n) ℝ) (K : ℝ) : Prop :=
  ∃ i, g i = MvPolynomial.C K - ∑ j : Fin n, MvPolynomial.X j ^ 2

theorem hasBallConstraint_def {n N : ℕ} (g : Fin N → MvPolynomial (Fin n) ℝ) (K : ℝ) :
    HasBallConstraint g K =
      (∃ i, g i = MvPolynomial.C K - ∑ j : Fin n, MvPolynomial.X j ^ 2) := by rfl

@[simp, grind =]
theorem hasBallConstraint_iff {n N : ℕ} {g : Fin N → MvPolynomial (Fin n) ℝ} {K : ℝ} :
    HasBallConstraint g K ↔ ∃ i, g i = MvPolynomial.C K - ∑ j : Fin n, MvPolynomial.X j ^ 2 := by
  rfl

private theorem totalDegree_and_top_of_add {σ : Type*} {d : ℕ} {p top rest : MvPolynomial σ ℝ}
    (heq : p = top + rest) (htop : top.IsHomogeneous d) (htop_ne : top ≠ 0)
    (hrest : rest.totalDegree < d) :
    p.totalDegree = d ∧ MvPolynomial.homogeneousComponent d p = top := by
  have hcomp : MvPolynomial.homogeneousComponent d p = top := by
    rw [heq, map_add, MvPolynomial.homogeneousComponent_eq_self htop,
      MvPolynomial.homogeneousComponent_eq_zero d rest hrest, add_zero]
  have hdeg_le : p.totalDegree ≤ d := by
    rw [heq]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le htop.totalDegree_le hrest.le)
  have hdeg_ge : d ≤ p.totalDegree := by
    by_contra hlt; push Not at hlt
    exact htop_ne (hcomp ▸ MvPolynomial.homogeneousComponent_eq_zero d p hlt)
  exact ⟨le_antisymm hdeg_le hdeg_ge, hcomp⟩

private theorem ballPoly_totalDegree_and_top {n : ℕ} (hn : 0 < n) (K : ℝ) :
    let q : MvPolynomial (Fin n) ℝ := MvPolynomial.C K - ∑ j : Fin n, MvPolynomial.X j ^ 2
    q.totalDegree = 2 ∧
      MvPolynomial.homogeneousComponent 2 q = -∑ j : Fin n, MvPolynomial.X j ^ 2 := by
  intro q
  let s : MvPolynomial (Fin n) ℝ := -∑ j : Fin n, MvPolynomial.X j ^ 2
  have hs_hom : s.IsHomogeneous 2 :=
    (MvPolynomial.IsHomogeneous.sum _ _ 2 fun j _ ↦ MvPolynomial.isHomogeneous_X_pow j 2).neg
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hev : evalEuclid s (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) = -(n : ℝ) := by simp [s]
    rw [hs0, evalEuclid_zero] at hev; linarith [show (0 : ℝ) < n from Nat.cast_pos.mpr hn]
  have hc_lt : (MvPolynomial.C K : MvPolynomial (Fin n) ℝ).totalDegree < 2 :=
    lt_of_le_of_lt (MvPolynomial.isHomogeneous_C (Fin n) K).totalDegree_le (by decide)
  exact totalDegree_and_top_of_add (by simp [q, sub_eq_add_neg, add_comm]) hs_hom hs_ne hc_lt

/-- Under `HasBallConstraint g K`, every point of `homogenizedInitialSet g` has strictly positive
`w`-coordinate. -/
theorem poincareW_pos_of_mem_homogenizedInitialSet {n N : ℕ}
    {g : Fin N → MvPolynomial (Fin n) ℝ} {K : ℝ} (hball : HasBallConstraint g K)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ homogenizedInitialSet g) :
    0 < poincareW y := by
  rw [mem_homogenizedInitialSet_iff] at hy
  have hy_hem := hy.1; rw [mem_poincareHemisphere_iff] at hy_hem
  by_contra hw_not_pos
  have hw0 : poincareW y = 0 := le_antisymm (not_lt.mp hw_not_pos) hy_hem.2
  have hz1 : ‖poincareZ y‖ ^ 2 = 1 := by
    have h := norm_sq_poincareZ_add_poincareW_sq y; rw [hw0, hy_hem.1] at h; linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz0 : ‖poincareZ y‖ ^ 2 = 0 := by rw [EuclideanSpace.real_norm_sq_eq]; simp
    linarith
  · rw [hasBallConstraint_iff] at hball
    obtain ⟨i, hgi⟩ := hball
    obtain ⟨hdeg, htop⟩ := ballPoly_totalDegree_and_top hn K
    have hy_pair : y = poincarePair (poincareZ y) 0 := by
      rw [← hw0, poincarePair_poincareZ_poincareW]
    have hineq : 0 ≤ evalEuclid (homogenizePoly (g i)) y := hy.2 i
    rw [hy_pair, evalEuclid_homogenizePoly_poincarePair_zero, hgi, hdeg, htop] at hineq
    have hev : evalEuclid (-∑ j : Fin n, MvPolynomial.X j ^ 2) (poincareZ y) =
        -‖poincareZ y‖ ^ 2 := by
      rw [evalEuclid_neg, evalEuclid_sum, EuclideanSpace.real_norm_sq_eq]; simp
    rw [hev, hz1] at hineq; linarith

/-- Under `HasBallConstraint g K`, the Poincaré lift of `semialgebraicSet g` coincides with the
homogenized semialgebraic initial set `homogenizedInitialSet g`. -/
theorem poincareInitialLift_eq_homogenizedInitialSet {n N : ℕ}
    {g : Fin N → MvPolynomial (Fin n) ℝ} {K : ℝ} (hball : HasBallConstraint g K) :
    poincareInitialLift (semialgebraicSet g) = homogenizedInitialSet g :=
  poincareInitialLift_eq_of_forall_poincareW_pos
    fun _ hy ↦ poincareW_pos_of_mem_homogenizedInitialSet hball hy

/-- Four-polynomial planar family `x₂² - x₁ + 1`, `x₁`, `x₂`, `1 - x₂` defining a compact basic
semialgebraic set without a ball constraint. -/
noncomputable def noBallCounterexamplePolys : Fin 4 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 + 1,
    MvPolynomial.X 0, MvPolynomial.X 1, 1 - MvPolynomial.X 1]

theorem noBallCounterexamplePolys_def :
    noBallCounterexamplePolys =
      ![MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 + 1,
        MvPolynomial.X 0, MvPolynomial.X 1, 1 - MvPolynomial.X 1] := by rfl
@[simp] theorem noBallCounterexamplePolys_zero :
    noBallCounterexamplePolys 0 = MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 + 1 := by rfl
@[simp] theorem noBallCounterexamplePolys_one :
    noBallCounterexamplePolys 1 = MvPolynomial.X 0 := by rfl
@[simp] theorem noBallCounterexamplePolys_two :
    noBallCounterexamplePolys 2 = MvPolynomial.X 1 := by rfl
@[simp] theorem noBallCounterexamplePolys_three :
    noBallCounterexamplePolys 3 = 1 - MvPolynomial.X 1 := by rfl

/-- The planar semialgebraic set cut out by `noBallCounterexamplePolys` is compact. -/
theorem isCompact_semialgebraicSet_noBallCounterexample :
    IsCompact (semialgebraicSet noBallCounterexamplePolys) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3).of_isClosed_subset
    (isClosed_semialgebraicSet noBallCounterexamplePolys) fun x hx ↦ ?_
  rw [mem_semialgebraicSet_iff] at hx
  have h0 : 0 ≤ (x 1) ^ 2 - x 0 + 1 := by simpa using hx 0
  have h1 : 0 ≤ x 0 := by simpa using hx 1
  have h2 : 0 ≤ x 1 := by simpa using hx 2
  have h3 : 0 ≤ 1 - x 1 := by simpa using hx 3
  have hx1_sq : (x 1) ^ 2 ≤ 1 := by nlinarith
  have hx0_le : x 0 ≤ 2 := by linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 3 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; nlinarith
  exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq

/-- The equatorial point `(1, 0, 0)` belongs to
`homogenizedInitialSet noBallCounterexamplePolys`. -/
theorem mem_homogenizedInitialSet_noBallCounterexample :
    poincarePair !₂[1, 0] 0 ∈ homogenizedInitialSet noBallCounterexamplePolys := by
  rw [mem_homogenizedInitialSet_iff]; refine ⟨?_, fun i ↦ ?_⟩
  · rw [mem_poincareHemisphere_iff, norm_sq_poincarePair, poincareW_poincarePair,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  · rw [evalEuclid_homogenizePoly_poincarePair_zero]
    have hx0_hom : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℝ 0
    have hx1_hom : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℝ 1
    have hc1_hom : (MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C (Fin 2) 1
    fin_cases i
    · simp only [Fin.zero_eta, noBallCounterexamplePolys_zero]
      have htop_ne : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
        intro h; have := congrArg (fun p ↦ evalEuclid p !₂[0, 1]) h; norm_num at this
      have hrest :
          (-MvPolynomial.X 0 + MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).totalDegree < 2 :=
        lt_of_le_of_lt (MvPolynomial.totalDegree_add _ _)
          (max_lt (lt_of_le_of_lt hx0_hom.neg.totalDegree_le (by decide))
            (lt_of_le_of_lt hc1_hom.totalDegree_le (by decide)))
      obtain ⟨hdeg, hcomp⟩ := totalDegree_and_top_of_add
        (p := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 + 1)
        (by simp [sub_eq_add_neg, add_assoc]) (MvPolynomial.isHomogeneous_X_pow 1 2) htop_ne hrest
      rw [hdeg, hcomp]; norm_num
    · simp only [Fin.mk_one, noBallCounterexamplePolys_one]
      have hne : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
        intro h; have := congrArg (fun p ↦ evalEuclid p !₂[1, 0]) h; norm_num at this
      rw [hx0_hom.totalDegree hne, MvPolynomial.homogeneousComponent_eq_self hx0_hom]; norm_num
    · simp only [Fin.reduceFinMk, noBallCounterexamplePolys_two]
      have hne : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
        intro h; have := congrArg (fun p ↦ evalEuclid p !₂[0, 1]) h; norm_num at this
      rw [hx1_hom.totalDegree hne, MvPolynomial.homogeneousComponent_eq_self hx1_hom]; norm_num
    · simp only [Fin.reduceFinMk, noBallCounterexamplePolys_three]
      have hne : (-MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
        intro h; have := congrArg (fun p ↦ evalEuclid p !₂[0, 1]) h; norm_num at this
      obtain ⟨hdeg, hcomp⟩ := totalDegree_and_top_of_add (p := 1 - MvPolynomial.X 1)
        (by simp [sub_eq_add_neg, add_comm]) hx1_hom.neg hne
        (lt_of_le_of_lt hc1_hom.totalDegree_le (by decide))
      rw [hdeg, hcomp]; norm_num

/-- The equatorial point `(1, 0, 0)` does not belong to
`poincareInitialLift (semialgebraicSet noBallCounterexamplePolys)`. -/
theorem notMem_poincareInitialLift_noBallCounterexample :
    poincarePair !₂[1, 0] 0 ∉
      poincareInitialLift (semialgebraicSet noBallCounterexamplePolys) := by
  rw [mem_poincareInitialLift_iff]; rintro ⟨x, _, hx⟩
  have hw := poincareW_poincareLift_pos x; rw [hx, poincareW_poincarePair] at hw
  exact lt_irrefl 0 hw

/-- Without the ball constraint, `poincareInitialLift` and `homogenizedInitialSet` can differ even
when `semialgebraicSet g` is compact. -/
theorem poincareInitialLift_ne_homogenizedInitialSet_noBallCounterexample :
    poincareInitialLift (semialgebraicSet noBallCounterexamplePolys) ≠
      homogenizedInitialSet noBallCounterexamplePolys := fun heq ↦
  notMem_poincareInitialLift_noBallCounterexample
    (heq ▸ mem_homogenizedInitialSet_noBallCounterexample)

private theorem finsupp_fin_one_eq_single (m : Fin 1 →₀ ℕ) : m = Finsupp.single 0 (m 0) :=
  Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0]; simp

private theorem finsupp_fin_one_degree (m : Fin 1 →₀ ℕ) : m.degree = m 0 := by
  conv_lhs => rw [finsupp_fin_one_eq_single m]
  simp [Finsupp.degree_single]

private theorem eq_C_mul_X_pow_of_isHomogeneous_fin_one {j : ℕ} {q : MvPolynomial (Fin 1) ℝ}
    (hq : q.IsHomogeneous j) :
    q = MvPolynomial.C (q.coeff (Finsupp.single 0 j)) * MvPolynomial.X 0 ^ j := by
  ext m
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases hmj : m 0 = j
  · rw [(finsupp_fin_one_eq_single m).trans (congrArg (Finsupp.single 0) hmj)]; simp
  · have hne : Finsupp.single (0 : Fin 1) j ≠ m := fun heq ↦
      hmj (by simpa using (congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) heq).symm)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    exact hq.coeff_eq_zero ((finsupp_fin_one_degree m) ▸ hmj)

private theorem exists_ray_nonneg_of_fin_one (p : MvPolynomial (Fin 1) ℝ)
    {z : EuclideanSpace ℝ (Fin 1)} (hz : ‖z‖ ^ 2 = 1)
    (hp0 : 0 ≤ evalEuclid (homogenizePoly p) (poincarePair z 0)) :
    ∃ M : ℝ, ∀ t : ℝ, M ≤ t → 0 ≤ evalEuclid p (t • z) := by
  rw [evalEuclid_homogenizePoly_poincarePair_zero] at hp0
  rcases Nat.eq_zero_or_pos p.totalDegree with hdeg0 | hdeg_pos
  · refine ⟨1, fun t _ ↦ ?_⟩
    have hp_hom0 : p.IsHomogeneous 0 :=
      (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 1)).mp hdeg0
    rw [hdeg0, MvPolynomial.homogeneousComponent_eq_self hp_hom0] at hp0
    have hp_eq := eq_C_mul_X_pow_of_isHomogeneous_fin_one hp_hom0
    rw [pow_zero, mul_one] at hp_eq; rw [hp_eq] at hp0 ⊢; simpa using hp0
  · set d := p.totalDegree
    have hsupp_ne : p.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.support_eq_empty] at hempty
      simp [d, hempty] at hdeg_pos
    obtain ⟨m, hm_supp, hm_sup⟩ :=
      Finset.exists_mem_eq_sup p.support hsupp_ne fun s : Fin 1 →₀ ℕ ↦ s.sum fun _ e ↦ e
    have hm_eq : m = Finsupp.single 0 d :=
      (finsupp_fin_one_eq_single m).trans
        (congrArg (Finsupp.single 0) ((finsupp_fin_one_degree m).symm.trans hm_sup.symm))
    have hcoeff_ne : p.coeff (Finsupp.single 0 d) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp (hm_eq ▸ hm_supp)
    have htop_eq :=
      eq_C_mul_X_pow_of_isHomogeneous_fin_one (MvPolynomial.homogeneousComponent_isHomogeneous d p)
    rw [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_single,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at htop_eq
    have hz0_sq : (z 0) ^ 2 = 1 := by rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one] at hz
    have hz0_ne : z 0 ≠ 0 := fun h0 ↦ by rw [h0] at hz0_sq; norm_num at hz0_sq
    let ad : ℝ := evalEuclid (MvPolynomial.homogeneousComponent d p) z
    have had_ne : ad ≠ 0 := by
      have had_eq : ad = p.coeff (Finsupp.single 0 d) * (z 0) ^ d := by
        dsimp [ad]; rw [htop_eq]; simp
      rw [had_eq]; exact mul_ne_zero hcoeff_ne (pow_ne_zero d hz0_ne)
    have had_pos : 0 < ad := lt_of_le_of_ne hp0 had_ne.symm
    let B : ℝ := ∑ j ∈ Finset.range d, |evalEuclid (MvPolynomial.homogeneousComponent j p) z|
    refine ⟨max 1 ((B + 1) / ad), fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have ht_ad : B + 1 ≤ t * ad := (div_le_iff₀ had_pos).mp (le_trans (le_max_right _ _) ht)
    have hp_sum : ∑ j ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent j p = p :=
      MvPolynomial.sum_homogeneousComponent p
    conv_rhs => rw [← hp_sum, Finset.sum_range_succ, evalEuclid_add, evalEuclid_sum]
    have hterm_smul : ∀ j, evalEuclid (MvPolynomial.homogeneousComponent j p) (t • z) =
        t ^ j * evalEuclid (MvPolynomial.homogeneousComponent j p) z := fun j ↦
      eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous j p) t z.ofLp
    rw [hterm_smul d]
    change 0 ≤ ∑ j ∈ Finset.range d, evalEuclid (MvPolynomial.homogeneousComponent j p) (t • z) +
      t ^ d * ad
    have hrem_abs :
        |∑ j ∈ Finset.range d, evalEuclid (MvPolynomial.homogeneousComponent j p) (t • z)| ≤
          t ^ (d - 1) * B := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [hterm_smul j, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) j)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ ht1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))) (abs_nonneg _)
    have hrem_low := neg_le_of_abs_le hrem_abs
    have hpow_split : t ^ d = t ^ (d - 1) * t := by
      conv_lhs => rw [← Nat.sub_add_cancel hdeg_pos, pow_succ]
    have hpow_pos : 0 ≤ t ^ (d - 1) := pow_nonneg (by linarith) _
    rw [hpow_split]; nlinarith

/-- In dimension `n = 1`, for every compact basic semialgebraic set `semialgebraicSet g`, the
Poincaré initial lift `poincareInitialLift (semialgebraicSet g)` equals `homogenizedInitialSet g`
without assuming `HasBallConstraint`. -/
theorem poincareInitialLift_eq_homogenizedInitialSet_dim_one {N : ℕ}
    {g : Fin N → MvPolynomial (Fin 1) ℝ} (hcomp : IsCompact (semialgebraicSet g)) :
    poincareInitialLift (semialgebraicSet g) = homogenizedInitialSet g := by
  refine poincareInitialLift_eq_of_forall_poincareW_pos fun y hy ↦ ?_
  rw [mem_homogenizedInitialSet_iff] at hy
  have hy_hem := hy.1; rw [mem_poincareHemisphere_iff] at hy_hem
  by_contra hw_pos
  have hw0 : poincareW y = 0 := le_antisymm (not_lt.mp hw_pos) hy_hem.2
  have hz1 : ‖poincareZ y‖ ^ 2 = 1 := by
    have h := norm_sq_poincareZ_add_poincareW_sq y; rw [hw0, hy_hem.1] at h; linarith
  have hz_norm : ‖poincareZ y‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hz1)
  have hy_pair : y = poincarePair (poincareZ y) 0 := by
    rw [← hw0, poincarePair_poincareZ_poincareW]
  have hray : ∀ i : Fin N, ∃ M : ℝ, ∀ t : ℝ, M ≤ t → 0 ≤ evalEuclid (g i) (t • poincareZ y) :=
    fun i ↦ exists_ray_nonneg_of_fin_one (g i) hz1 (hy_pair ▸ hy.2 i)
  choose M hM using hray
  obtain ⟨Rmax, hRmax⟩ := hcomp.isBounded.exists_norm_le
  let T : ℝ := max 1 (Rmax + 1) + ∑ i : Fin N, max 0 (M i)
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, max 0 (M i) := Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  have hT_pos : 0 < T := by linarith [le_max_left 1 (Rmax + 1)]
  have hT_gt_R : Rmax < T := by linarith [le_max_right 1 (Rmax + 1)]
  have hmem : T • poincareZ y ∈ semialgebraicSet g := by
    rw [mem_semialgebraicSet_iff]; intro i; apply hM i T
    have hi_le : max 0 (M i) ≤ ∑ k : Fin N, max 0 (M k) :=
      Finset.single_le_sum (fun _ _ ↦ le_max_left 0 _) (Finset.mem_univ i)
    linarith [le_max_right 0 (M i), le_max_left 1 (Rmax + 1)]
  have hnorm_le : ‖T • poincareZ y‖ ≤ Rmax := hRmax _ hmem
  rw [norm_smul, Real.norm_of_nonneg hT_pos.le, hz_norm, mul_one] at hnorm_le
  linarith

end Papers.arxiv_2609_30821
