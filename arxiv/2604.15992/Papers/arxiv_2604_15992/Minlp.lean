module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo F. Castro, "Solving Fuzzy
   Satisfiability via Mixed-Integer Non-Linear Programming", arXiv:2604.15992,
   https://arxiv.org/abs/2604.15992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Polynomial MINLP Problems (`arXiv:2604.15992`, Section 2)

This module formalizes Mixed-Integer Non-Linear Programming (MINLP) problems over real
multivariate polynomial constraints (`Mathlib.Algebra.MvPolynomial`), matching Section 2
(`main.tex:160-165`) of Pablo F. Castro, *"Solving Fuzzy Satisfiability via Mixed-Integer
Non-Linear Programming"* (`arXiv:2604.15992`).

## Main definitions

- `PolyConstraint`: polynomial inequality `lhs ≤ rhs` or equality `lhs = rhs` over
  `MvPolynomial V ℝ`.
- `MinlpProblem`: a tuple `⟨I, Z, ∑ x_i * c_i⟩` over a finite variable set `vars`, with
  finite polynomial constraints `constraints`, integer variables `intVars ⊆ vars`, and linear
  minimization objective `obj`.
- `MinlpProblem.Feasible`, `MinlpProblem.Optimal`: feasible set `F(P)` and optimal set `O(P)`.

## Main results

- `MinlpProblem.isClosed_feasible`, `MinlpProblem.isClosed_optimal`: `F(P)` and `O(P)` are
  closed subsets of `ℝ^{vars}`.
- `MinlpProblem.isCompact_feasible_of_bounded`, `MinlpProblem.isCompact_optimal_of_bounded`,
  `MinlpProblem.isClosed_image_feasible_of_bounded`,
  `MinlpProblem.isClosed_image_optimal_of_bounded`: for any bounded polynomial MINLP problem,
  `F(P)` and `O(P)` are compact, so every continuous coordinate projection into a Hausdorff
  space is closed.
- `MinlpProblem.optimal_nonempty_of_bounded`: every nonempty bounded polynomial MINLP problem
  attains an optimal solution.
-/

public section

namespace Papers.arxiv_2604_15992

/-! ### Polynomial constraints and MINLP problems (`main.tex:160-165`) -/

/-- A real multivariate polynomial inequality `lhs ≤ rhs` or equality `lhs = rhs`. -/
inductive PolyConstraint (V : Type*) where
  /-- Inequality constraint `lhs ≤ rhs`. -/
  | le (lhs rhs : MvPolynomial V ℝ)
  /-- Equality constraint `lhs = rhs`. -/
  | eq (lhs rhs : MvPolynomial V ℝ)

/-- Variables occurring in a polynomial constraint. -/
noncomputable def PolyConstraint.vars {V : Type*} [DecidableEq V] :
    PolyConstraint V → Finset V
  | .le p q => p.vars ∪ q.vars
  | .eq p q => p.vars ∪ q.vars

@[simp]
theorem PolyConstraint.vars_le {V : Type*} [DecidableEq V] (p q : MvPolynomial V ℝ) :
    (PolyConstraint.le p q).vars = p.vars ∪ q.vars := by rfl

@[simp]
theorem PolyConstraint.vars_eq {V : Type*} [DecidableEq V] (p q : MvPolynomial V ℝ) :
    (PolyConstraint.eq p q).vars = p.vars ∪ q.vars := by rfl

/-- Satisfaction of a polynomial constraint by an assignment `f : V → ℝ`. -/
def PolyConstraint.Holds {V : Type*} (f : V → ℝ) : PolyConstraint V → Prop
  | .le p q => MvPolynomial.eval f p ≤ MvPolynomial.eval f q
  | .eq p q => MvPolynomial.eval f p = MvPolynomial.eval f q

@[simp]
theorem PolyConstraint.holds_le {V : Type*} (f : V → ℝ) (p q : MvPolynomial V ℝ) :
    (PolyConstraint.le p q).Holds f ↔ MvPolynomial.eval f p ≤ MvPolynomial.eval f q := by
  rfl

@[simp]
theorem PolyConstraint.holds_eq {V : Type*} (f : V → ℝ) (p q : MvPolynomial V ℝ) :
    (PolyConstraint.eq p q).Holds f ↔ MvPolynomial.eval f p = MvPolynomial.eval f q := by
  rfl

/-- Evaluating a multivariate polynomial depends only on the values at `p.vars`. -/
theorem mvPolynomial_eval_eq_of_eq_on_vars {V : Type*}
    {f g : V → ℝ} (p : MvPolynomial V ℝ) (h : ∀ v ∈ p.vars, f v = g v) :
    MvPolynomial.eval f p = MvPolynomial.eval g p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  congr 1
  refine Finsupp.prod_congr fun v hv ↦ ?_
  rw [h v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩)]

/-- Satisfaction of a polynomial constraint depends only on `c.vars`. -/
theorem PolyConstraint.holds_iff_of_eq_on_vars {V : Type*} [DecidableEq V]
    {f g : V → ℝ} (c : PolyConstraint V) (h : ∀ v ∈ c.vars, f v = g v) :
    c.Holds f ↔ c.Holds g := by
  cases c with
  | le p q =>
    have hp := mvPolynomial_eval_eq_of_eq_on_vars p (fun v hv ↦ h v (Finset.mem_union_left _ hv))
    have hq := mvPolynomial_eval_eq_of_eq_on_vars q (fun v hv ↦ h v (Finset.mem_union_right _ hv))
    simp [hp, hq]
  | eq p q =>
    have hp := mvPolynomial_eval_eq_of_eq_on_vars p (fun v hv ↦ h v (Finset.mem_union_left _ hv))
    have hq := mvPolynomial_eval_eq_of_eq_on_vars q (fun v hv ↦ h v (Finset.mem_union_right _ hv))
    simp [hp, hq]

/-- A Mixed-Integer Non-Linear Programming (MINLP) problem `⟨I, Z, ∑ x_i * c_i⟩` over a
finite variable set `vars` (`main.tex:160-165`), with polynomial constraints `constraints`,
integer variables `intVars ⊆ vars`, and linear minimization objective `objCoeff`. -/
@[ext]
structure MinlpProblem (V : Type*) [DecidableEq V] where
  /-- The finite set of real decision variables `X`. -/
  vars : Finset V
  /-- The finite collection `I` of polynomial constraints. -/
  constraints : Set (PolyConstraint V)
  /-- Finiteness of `I`. -/
  constraints_finite : constraints.Finite
  /-- The subset `Z ⊆ X` of variables required to take integer values. -/
  intVars : Finset V
  /-- Inclusion `Z ⊆ X`. -/
  intVars_subset : intVars ⊆ vars
  /-- Every constraint involves only variables in `vars`. -/
  constraints_vars_subset : ∀ c ∈ constraints, c.vars ⊆ vars
  /-- Linear objective coefficients `c_i` for minimizing `∑ x_i * c_i`. -/
  objCoeff : V → ℝ

/-- An assignment `f ∈ ℝ^X` to the finite variable set of a MINLP problem (`main.tex:164`). -/
abbrev Assignment {V : Type*} [DecidableEq V] (P : MinlpProblem V) := P.vars → ℝ

/-- Extend an assignment on `P.vars` by `0` outside `P.vars` for polynomial evaluation. -/
def Assignment.extendZero {V : Type*} [DecidableEq V] {P : MinlpProblem V}
    (f : Assignment P) (v : V) : ℝ :=
  if h : v ∈ P.vars then f ⟨v, h⟩ else 0

@[simp]
theorem Assignment.extendZero_of_mem {V : Type*} [DecidableEq V] {P : MinlpProblem V}
    (f : Assignment P) {v : V} (hv : v ∈ P.vars) :
    f.extendZero v = f ⟨v, hv⟩ := by
  simp [Assignment.extendZero, hv]

/-- Linear minimization objective `∑_{v ∈ vars} f(v) * c_v` (`main.tex:161`). -/
def MinlpProblem.obj {V : Type*} [DecidableEq V] (P : MinlpProblem V)
    (f : Assignment P) : ℝ :=
  ∑ v : P.vars, f v * P.objCoeff v.1

/-- The feasible set `F(P)` of a MINLP problem: assignments satisfying all constraints in `I`
and taking integer values on `Z` (`main.tex:162-165`). -/
def MinlpProblem.Feasible {V : Type*} [DecidableEq V] (P : MinlpProblem V) :
    Set (Assignment P) :=
  { f | (∀ c ∈ P.constraints, c.Holds f.extendZero) ∧
      (∀ z (hz : z ∈ P.intVars), ∃ k : ℤ, f ⟨z, P.intVars_subset hz⟩ = k) }

/-- Membership characterization for `MinlpProblem.Feasible`. -/
theorem MinlpProblem.mem_feasible_iff {V : Type*} [DecidableEq V] {P : MinlpProblem V}
    {f : Assignment P} :
    f ∈ P.Feasible ↔
      (∀ c ∈ P.constraints, c.Holds f.extendZero) ∧
      (∀ z (hz : z ∈ P.intVars), ∃ k : ℤ, f ⟨z, P.intVars_subset hz⟩ = k) := by
  rfl

/-- The set `O(P)` of optimal solutions minimizing `P.obj` over `F(P)` (`main.tex:164-165`). -/
def MinlpProblem.Optimal {V : Type*} [DecidableEq V] (P : MinlpProblem V) :
    Set (Assignment P) :=
  { f | f ∈ P.Feasible ∧ ∀ g ∈ P.Feasible, P.obj f ≤ P.obj g }

/-- Membership characterization for `MinlpProblem.Optimal`. -/
theorem MinlpProblem.mem_optimal_iff {V : Type*} [DecidableEq V] {P : MinlpProblem V}
    {f : Assignment P} :
    f ∈ P.Optimal ↔ f ∈ P.Feasible ∧ ∀ g ∈ P.Feasible, P.obj f ≤ P.obj g := by
  rfl

/-- Every optimal solution is feasible. -/
theorem MinlpProblem.mem_feasible_of_mem_optimal {V : Type*} [DecidableEq V] {P : MinlpProblem V}
    {f : Assignment P} (hf : f ∈ P.Optimal) : f ∈ P.Feasible :=
  (MinlpProblem.mem_optimal_iff.mp hf).1

/-- Objective sum expansion for `MinlpProblem.obj`. -/
theorem MinlpProblem.obj_eq_sum {V : Type*} [DecidableEq V] (P : MinlpProblem V)
    (f : Assignment P) :
    P.obj f = ∑ v : P.vars, f v * P.objCoeff v.1 := by
  rfl

/-! ### Closedness and compactness of bounded polynomial MINLP problems -/

/-- Continuity of polynomial evaluation on `Assignment P`. -/
theorem continuous_eval_extendZero {V : Type*} [DecidableEq V] (P : MinlpProblem V)
    (p : MvPolynomial V ℝ) :
    Continuous (fun f : Assignment P ↦ MvPolynomial.eval f.extendZero p) := by
  have hfun :
      (fun f : Assignment P ↦ MvPolynomial.eval f.extendZero p) =
      fun f ↦ ∑ d ∈ p.support, p.coeff d * ∏ v ∈ d.support, f.extendZero v ^ d v := by
    funext f
    rw [MvPolynomial.eval_eq]
  rw [hfun]
  refine continuous_finsetSum _ fun d _ ↦ continuous_const.mul ?_
  refine continuous_finsetProd _ fun v _ ↦ Continuous.pow ?_ _
  by_cases hv : v ∈ P.vars
  · have hcoord : (fun f : Assignment P ↦ f.extendZero v) = fun f ↦ f ⟨v, hv⟩ := by
      funext f
      exact f.extendZero_of_mem hv
    rw [hcoord]
    exact continuous_apply (⟨v, hv⟩ : P.vars)
  · have hzero : (fun f : Assignment P ↦ f.extendZero v) = fun _ ↦ 0 := by
      funext f
      simp [Assignment.extendZero, hv]
    rw [hzero]
    exact continuous_const

/-- Continuity of the linear objective `P.obj` on `Assignment P`. -/
theorem MinlpProblem.continuous_obj {V : Type*} [DecidableEq V] (P : MinlpProblem V) :
    Continuous P.obj := by
  unfold MinlpProblem.obj
  exact continuous_finsetSum _ fun v _ ↦ (continuous_apply v).mul continuous_const

private theorem isClosed_range_intCast_real : IsClosed (Set.range (Int.cast : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hxne : ∀ m : ℤ, (m : ℝ) ≠ x := fun m hm ↦ hx ⟨m, hm⟩
  set k : ℤ := Int.floor x
  have hlt1 : (k : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hxne k)
  have hlt2 : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  refine ⟨min (x - (k : ℝ)) ((k : ℝ) + 1 - x), lt_min (by linarith) (by linarith), ?_⟩
  intro y hy
  simp only [Metric.mem_ball, Real.dist_eq] at hy
  rintro ⟨m, rfl⟩
  have h1 : |((m : ℝ) - x)| < x - (k : ℝ) := lt_of_lt_of_le hy (min_le_left _ _)
  have h2 : |((m : ℝ) - x)| < (k : ℝ) + 1 - x := lt_of_lt_of_le hy (min_le_right _ _)
  rw [abs_lt] at h1 h2
  have hkm : (k : ℝ) < (m : ℝ) := by linarith
  have hmk : (m : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hkm' : k < m := by exact_mod_cast hkm
  have hmk' : m < k + 1 := by exact_mod_cast hmk
  omega

/-- The feasible set `F(P)` of any polynomial MINLP problem is closed in `ℝ^{vars}`. -/
theorem MinlpProblem.isClosed_feasible {V : Type*} [DecidableEq V] (P : MinlpProblem V) :
    IsClosed P.Feasible := by
  have heq :
      P.Feasible =
        (⋂ c ∈ P.constraints, { f : Assignment P | c.Holds f.extendZero }) ∩
        (⋂ z ∈ P.intVars.attach,
          { f : Assignment P | f ⟨z.1, P.intVars_subset z.2⟩ ∈ Set.range (Int.cast : ℤ → ℝ) }) := by
    ext f
    simp only [MinlpProblem.mem_feasible_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Set.mem_range, Finset.mem_attach, forall_true_left, Subtype.forall]
    constructor
    · rintro ⟨hc, hz⟩
      exact ⟨hc, fun z hzm ↦ by obtain ⟨k, hk⟩ := hz z hzm; exact ⟨k, hk.symm⟩⟩
    · rintro ⟨hc, hz⟩
      exact ⟨hc, fun z hzm ↦ by obtain ⟨k, hk⟩ := hz z hzm; exact ⟨k, hk.symm⟩⟩
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_biInter fun c _ ↦ ?_
    cases c with
    | le p q =>
      exact isClosed_le (continuous_eval_extendZero P p) (continuous_eval_extendZero P q)
    | eq p q =>
      exact isClosed_eq (continuous_eval_extendZero P p) (continuous_eval_extendZero P q)
  · refine isClosed_biInter fun z _ ↦ ?_
    exact isClosed_range_intCast_real.preimage
      (continuous_apply (⟨z.1, P.intVars_subset z.2⟩ : P.vars))

/-- The optimal set `O(P)` of any polynomial MINLP problem is closed in `ℝ^{vars}`. -/
theorem MinlpProblem.isClosed_optimal {V : Type*} [DecidableEq V] (P : MinlpProblem V) :
    IsClosed P.Optimal := by
  have heq :
      P.Optimal = P.Feasible ∩ ⋂ g ∈ P.Feasible, { f : Assignment P | P.obj f ≤ P.obj g } := by
    ext f
    simp only [MinlpProblem.mem_optimal_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  exact P.isClosed_feasible.inter <|
    isClosed_biInter fun _ _ ↦ isClosed_le P.continuous_obj continuous_const

/-- If every variable of `P` is bounded on `F(P)`, then `F(P)` is compact. -/
theorem MinlpProblem.isCompact_feasible_of_bounded {V : Type*} [DecidableEq V]
    (P : MinlpProblem V) (a b : P.vars → ℝ)
    (hbdd : ∀ f ∈ P.Feasible, ∀ v : P.vars, f v ∈ Set.Icc (a v) (b v)) :
    IsCompact P.Feasible := by
  have hbox : IsCompact (Set.univ.pi fun v : P.vars ↦ Set.Icc (a v) (b v)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset P.isClosed_feasible ?_
  intro f hf v _
  exact hbdd f hf v

/-- If every variable of `P` is bounded on `F(P)`, then `O(P)` is compact. -/
theorem MinlpProblem.isCompact_optimal_of_bounded {V : Type*} [DecidableEq V]
    (P : MinlpProblem V) (a b : P.vars → ℝ)
    (hbdd : ∀ f ∈ P.Feasible, ∀ v : P.vars, f v ∈ Set.Icc (a v) (b v)) :
    IsCompact P.Optimal :=
  (P.isCompact_feasible_of_bounded a b hbdd).of_isClosed_subset P.isClosed_optimal
    fun _ hf ↦ P.mem_feasible_of_mem_optimal hf

/-- For any bounded MINLP problem and any continuous projection `π` into a Hausdorff space,
`π '' F(P)` is closed. -/
theorem MinlpProblem.isClosed_image_feasible_of_bounded {V Y : Type*} [DecidableEq V]
    [TopologicalSpace Y] [T2Space Y] (P : MinlpProblem V) (a b : P.vars → ℝ)
    (hbdd : ∀ f ∈ P.Feasible, ∀ v : P.vars, f v ∈ Set.Icc (a v) (b v))
    {π : Assignment P → Y} (hπ : Continuous π) :
    IsClosed (π '' P.Feasible) :=
  ((P.isCompact_feasible_of_bounded a b hbdd).image hπ).isClosed

/-- For any bounded MINLP problem and any continuous projection `π` into a Hausdorff space,
`π '' O(P)` is closed. -/
theorem MinlpProblem.isClosed_image_optimal_of_bounded {V Y : Type*} [DecidableEq V]
    [TopologicalSpace Y] [T2Space Y] (P : MinlpProblem V) (a b : P.vars → ℝ)
    (hbdd : ∀ f ∈ P.Feasible, ∀ v : P.vars, f v ∈ Set.Icc (a v) (b v))
    {π : Assignment P → Y} (hπ : Continuous π) :
    IsClosed (π '' P.Optimal) :=
  ((P.isCompact_optimal_of_bounded a b hbdd).image hπ).isClosed

/-- If `P` is bounded and `F(P)` is nonempty, then `O(P)` is nonempty (Weierstrass extreme
value theorem on the compact feasible set). -/
theorem MinlpProblem.optimal_nonempty_of_bounded {V : Type*} [DecidableEq V]
    (P : MinlpProblem V) (a b : P.vars → ℝ)
    (hbdd : ∀ f ∈ P.Feasible, ∀ v : P.vars, f v ∈ Set.Icc (a v) (b v))
    (hne : P.Feasible.Nonempty) :
    P.Optimal.Nonempty := by
  obtain ⟨f, hf, hmin⟩ :=
    (P.isCompact_feasible_of_bounded a b hbdd).exists_isMinOn hne P.continuous_obj.continuousOn
  exact ⟨f, hf, fun g hg ↦ hmin hg⟩

end Papers.arxiv_2604_15992
