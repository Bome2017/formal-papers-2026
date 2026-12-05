module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anton Herrmann, "Integer Quadratic Programming is W[1]-Hard Parameterized by the Number of
Variables", arXiv:2608.17818 (v1), https://arxiv.org/abs/2608.17818. Original paper copyright
(c) 2026 Anton Herrmann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Computability.Complexity.IndependentSet
public import PaperLib.Computability.Complexity.PolynomialTime.Composition
public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Matrix.Diagonal

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import all PaperLib.Computability.Complexity.KarpReduction.Basic
import all PaperLib.Computability.Complexity.PolynomialTime.Basic
import all PaperLib.Computability.Complexity.PolynomialTime.Composition
import all PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Integer Linear and Quadratic Programming and Parameterized Complexity Preliminaries

Formalizes Section 1 of Anton Herrmann, *Integer Quadratic Programming is W[1]-Hard Parameterized
by the Number of Variables* (`arXiv:2608.17818v1`, `main.tex`):

1. **Integer Linear Programming (`ILPInstance`)**: minimizing a linear objective $c^T x$ subject
   to linear constraints $Ax \le b$ over $x \in \mathbb{Z}^n$, where
   $A \in \mathbb{Z}^{m \times n}$, $c \in \mathbb{Z}^n$, and $b \in \mathbb{Z}^m$.
2. **Integer Quadratic Programming (`IQPInstance`, `IQPDecisionInstance`)**: minimizing a
   quadratic objective $x^T Q x + c^T x$ subject to linear constraints $Ax \le b$ over
   $x \in \mathbb{Z}^n$, where $Q \in \mathbb{Z}^{n \times n}$ is symmetric,
   $A \in \mathbb{Z}^{m \times n}$, $c \in \mathbb{Z}^n$, and $b \in \mathbb{Z}^m$; its decision
   version asking whether there exists $x \in \mathbb{Z}^n$ satisfying $x^T Q x + c^T x \le d$ and
   $Ax \le b$; the embedding of ILP into IQP (`ILPInstance.toIQP`); the maximum coefficient
   magnitude $\alpha$ (`maxCoeffAbs`); the separable concave condition (`IsSeparableConcave`); and
   an injective finite-alphabet list encoding (`encodeIQPDecision`, `encodeIQPDecision_injective`).
3. **Parameterized Complexity (`ComputableInFPTTime`, `IsFPT`, `ParameterizedReduction`,
   `IsW1Hard`)**: fixed-parameter tractable runtime $f(k) \cdot |x|^{O(1)}$ on multi-stack Turing
   machines (`Turing.FinTM2`), parameterized reductions with computable parameter bounds
   $k' \le g(k)$ and FPT running time, downward closure of `IsFPT` under `ParameterizedReduction`,
   and upward transfer of `IsW1Hard` along `ParameterizedReduction`.

## Main declarations

- **ILP and IQP carriers**: `Papers.arxiv_2608_17818.ILPInstance`,
  `Papers.arxiv_2608_17818.IQPInstance`,
  `Papers.arxiv_2608_17818.IQPDecisionInstance`,
  `Papers.arxiv_2608_17818.iqpDecisionLanguage`,
  `Papers.arxiv_2608_17818.ILPInstance.toIQP`,
  `Papers.arxiv_2608_17818.IQPInstance.maxCoeffAbs`,
  `Papers.arxiv_2608_17818.IQPInstance.IsSeparableConcave`.
- **Canonical encoding**: `Papers.arxiv_2608_17818.encodeIntToken`,
  `Papers.arxiv_2608_17818.encodeIntToken_injective`,
  `Papers.arxiv_2608_17818.encodeIQPDecision`,
  `Papers.arxiv_2608_17818.encodeIQPDecision_injective`.
- **Parameterized complexity**: `Papers.arxiv_2608_17818.ComputableInFPTTime`,
  `Papers.arxiv_2608_17818.IsFPT`,
  `Papers.arxiv_2608_17818.ParameterizedReduction`,
  `Papers.arxiv_2608_17818.ParameterizedReduction.of_polyTime`,
  `Papers.arxiv_2608_17818.ParameterizedReduction.refl`,
  `Papers.arxiv_2608_17818.ParameterizedReduction.trans`,
  `Papers.arxiv_2608_17818.IsFPT.of_parameterizedReduction`,
  `Papers.arxiv_2608_17818.IsW1Hard`,
  `Papers.arxiv_2608_17818.IsW1Hard.of_parameterizedReduction`.

## Source correspondence

- `main.tex`, Section 1 (lines 65--132) and Section 2 remark on
  separable concave objectives (lines 168--170).
-/

@[expose] public section

namespace Papers.arxiv_2608_17818

open Computability Matrix Turing

/-! ### Section 1: Integer Linear Programming (ILP) -/

/-- Canonical carrier for **Integer Linear Programming (ILP)**:
$$\min c^T x \quad \text{s.t. } Ax \le b, \quad x \in \mathbb{Z}^n,$$
where $A$ is an $m \times n$ integer matrix and $c \in \mathbb{Z}^n$, $b \in \mathbb{Z}^m$ are
integer vectors. -/
@[ext]
structure ILPInstance where
  /-- Number of integer decision variables $n$. -/
  numVars : ℕ
  /-- Number of linear inequality constraints $m$. -/
  numConstraints : ℕ
  /-- Constraint matrix $A \in \mathbb{Z}^{m \times n}$. -/
  A : Matrix (Fin numConstraints) (Fin numVars) ℤ
  /-- Linear objective vector $c \in \mathbb{Z}^n$. -/
  c : Fin numVars → ℤ
  /-- Right-hand side constraint vector $b \in \mathbb{Z}^m$. -/
  b : Fin numConstraints → ℤ

namespace ILPInstance

/-- The linear objective function $c^T x = \sum_{j=1}^n c_j x_j$ of an ILP instance `P`. -/
def objective (P : ILPInstance) (x : Fin P.numVars → ℤ) : ℤ :=
  dotProduct P.c x

lemma objective_def (P : ILPInstance) (x : Fin P.numVars → ℤ) :
    P.objective x = dotProduct P.c x := rfl

@[simp, grind =]
lemma objective_apply (P : ILPInstance) (x : Fin P.numVars → ℤ) :
    P.objective x = ∑ j : Fin P.numVars, P.c j * x j := rfl

/-- Feasibility predicate $Ax \le b$ for an integer vector $x \in \mathbb{Z}^n$ in an ILP
instance `P`. -/
def IsFeasible (P : ILPInstance) (x : Fin P.numVars → ℤ) : Prop :=
  ∀ i : Fin P.numConstraints, (P.A.mulVec x) i ≤ P.b i

lemma isFeasible_def (P : ILPInstance) (x : Fin P.numVars → ℤ) :
    P.IsFeasible x = (∀ i : Fin P.numConstraints, (P.A.mulVec x) i ≤ P.b i) := rfl

@[simp, grind =]
lemma isFeasible_iff {P : ILPInstance} {x : Fin P.numVars → ℤ} :
    P.IsFeasible x ↔ ∀ i : Fin P.numConstraints, (P.A.mulVec x) i ≤ P.b i := Iff.rfl

instance instDecidablePredIsFeasible (P : ILPInstance) : DecidablePred P.IsFeasible :=
  fun x ↦ inferInstanceAs (Decidable (∀ i : Fin P.numConstraints, (P.A.mulVec x i) ≤ P.b i))

/-- The feasible set $\{x \in \mathbb{Z}^n \mid Ax \le b\}$ of an ILP instance `P`. -/
def feasibleSet (P : ILPInstance) : Set (Fin P.numVars → ℤ) :=
  {x | P.IsFeasible x}

lemma feasibleSet_def (P : ILPInstance) :
    P.feasibleSet = {x : Fin P.numVars → ℤ | P.IsFeasible x} := rfl

@[simp, grind =]
lemma mem_feasibleSet_iff {P : ILPInstance} {x : Fin P.numVars → ℤ} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- An integer point $x \in \mathbb{Z}^n$ is an optimal solution to an ILP instance `P` if $x$ is
feasible and minimizes $c^T x$ over all feasible integer vectors. -/
def IsOptimal (P : ILPInstance) (x : Fin P.numVars → ℤ) : Prop :=
  P.IsFeasible x ∧ ∀ x' : Fin P.numVars → ℤ, P.IsFeasible x' → P.objective x ≤ P.objective x'

lemma isOptimal_def (P : ILPInstance) (x : Fin P.numVars → ℤ) :
    P.IsOptimal x =
      (P.IsFeasible x ∧
        ∀ x' : Fin P.numVars → ℤ, P.IsFeasible x' → P.objective x ≤ P.objective x') := rfl

@[simp, grind =]
lemma isOptimal_iff {P : ILPInstance} {x : Fin P.numVars → ℤ} :
    P.IsOptimal x ↔
      P.IsFeasible x ∧
        ∀ x' : Fin P.numVars → ℤ, P.IsFeasible x' → P.objective x ≤ P.objective x' := Iff.rfl

end ILPInstance

/-! ### Section 2: Integer Quadratic Programming (IQP) and Decision Formulation -/

/-- Canonical carrier for **Integer Quadratic Programming (IQP)**:
$$\min x^T Q x + c^T x \quad \text{s.t. } Ax \le b, \quad x \in \mathbb{Z}^n,$$
where $Q \in \mathbb{Z}^{n \times n}$ is a symmetric integer matrix,
$A \in \mathbb{Z}^{m \times n}$ is an integer constraint matrix, and $c \in \mathbb{Z}^n$,
$b \in \mathbb{Z}^m$ are integer vectors. -/
@[ext]
structure IQPInstance where
  /-- Number of integer decision variables $n$. -/
  numVars : ℕ
  /-- Number of linear inequality constraints $m$. -/
  numConstraints : ℕ
  /-- Quadratic objective matrix $Q \in \mathbb{Z}^{n \times n}$. -/
  Q : Matrix (Fin numVars) (Fin numVars) ℤ
  /-- Symmetry of the quadratic objective matrix ($Q^T = Q$). -/
  isSymm_Q : Q.IsSymm
  /-- Linear constraint matrix $A \in \mathbb{Z}^{m \times n}$. -/
  A : Matrix (Fin numConstraints) (Fin numVars) ℤ
  /-- Linear objective vector $c \in \mathbb{Z}^n$. -/
  c : Fin numVars → ℤ
  /-- Right-hand side constraint vector $b \in \mathbb{Z}^m$. -/
  b : Fin numConstraints → ℤ

namespace IQPInstance

/-- The quadratic objective function $x^T Q x + c^T x$ of an IQP instance `P`. -/
def objective (P : IQPInstance) (x : Fin P.numVars → ℤ) : ℤ :=
  dotProduct x (P.Q.mulVec x) + dotProduct P.c x

lemma objective_def (P : IQPInstance) (x : Fin P.numVars → ℤ) :
    P.objective x = dotProduct x (P.Q.mulVec x) + dotProduct P.c x := rfl

/-- Feasibility predicate $Ax \le b$ for an integer vector $x \in \mathbb{Z}^n$ in an IQP
instance `P`. -/
def IsFeasible (P : IQPInstance) (x : Fin P.numVars → ℤ) : Prop :=
  ∀ i : Fin P.numConstraints, (P.A.mulVec x) i ≤ P.b i

lemma isFeasible_def (P : IQPInstance) (x : Fin P.numVars → ℤ) :
    P.IsFeasible x = (∀ i : Fin P.numConstraints, (P.A.mulVec x) i ≤ P.b i) := rfl

@[simp, grind =]
lemma isFeasible_iff {P : IQPInstance} {x : Fin P.numVars → ℤ} :
    P.IsFeasible x ↔ ∀ i : Fin P.numConstraints, (P.A.mulVec x) i ≤ P.b i := Iff.rfl

instance instDecidablePredIsFeasible (P : IQPInstance) : DecidablePred P.IsFeasible :=
  fun x ↦ inferInstanceAs (Decidable (∀ i : Fin P.numConstraints, (P.A.mulVec x i) ≤ P.b i))

/-- The feasible set $\{x \in \mathbb{Z}^n \mid Ax \le b\}$ of an IQP instance `P`. -/
def feasibleSet (P : IQPInstance) : Set (Fin P.numVars → ℤ) :=
  {x | P.IsFeasible x}

lemma feasibleSet_def (P : IQPInstance) :
    P.feasibleSet = {x : Fin P.numVars → ℤ | P.IsFeasible x} := rfl

@[simp, grind =]
lemma mem_feasibleSet_iff {P : IQPInstance} {x : Fin P.numVars → ℤ} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- An integer point $x \in \mathbb{Z}^n$ is an optimal solution to an IQP instance `P` if $x$ is
feasible and minimizes $x^T Q x + c^T x$ over all feasible integer vectors. -/
def IsOptimal (P : IQPInstance) (x : Fin P.numVars → ℤ) : Prop :=
  P.IsFeasible x ∧ ∀ x' : Fin P.numVars → ℤ, P.IsFeasible x' → P.objective x ≤ P.objective x'

lemma isOptimal_def (P : IQPInstance) (x : Fin P.numVars → ℤ) :
    P.IsOptimal x =
      (P.IsFeasible x ∧
        ∀ x' : Fin P.numVars → ℤ, P.IsFeasible x' → P.objective x ≤ P.objective x') := rfl

@[simp, grind =]
lemma isOptimal_iff {P : IQPInstance} {x : Fin P.numVars → ℤ} :
    P.IsOptimal x ↔
      P.IsFeasible x ∧
        ∀ x' : Fin P.numVars → ℤ, P.IsFeasible x' → P.objective x ≤ P.objective x' := Iff.rfl

/-- `P.AttainsMinLe d` holds when `P` admits a feasible integer solution $x \in \mathbb{Z}^n$ with
objective value $x^T Q x + c^T x \le d$. -/
def AttainsMinLe (P : IQPInstance) (d : ℤ) : Prop :=
  ∃ x : Fin P.numVars → ℤ, P.IsFeasible x ∧ P.objective x ≤ d

lemma attainsMinLe_def (P : IQPInstance) (d : ℤ) :
    P.AttainsMinLe d = (∃ x : Fin P.numVars → ℤ, P.IsFeasible x ∧ P.objective x ≤ d) := rfl

@[simp, grind =]
lemma attainsMinLe_iff {P : IQPInstance} {d : ℤ} :
    P.AttainsMinLe d ↔ ∃ x : Fin P.numVars → ℤ, P.IsFeasible x ∧ P.objective x ≤ d := Iff.rfl

/-- The largest absolute value $\alpha = \max(\max_{i,j} |Q_{i,j}|, \max_{r,j} |A_{r,j}|)$ of the
entries in the matrices $Q$ and $A$ of an IQP instance `P`. -/
def maxCoeffAbs (P : IQPInstance) : ℕ :=
  max (Finset.univ.sup fun ij : Fin P.numVars × Fin P.numVars ↦ (P.Q ij.1 ij.2).natAbs)
    (Finset.univ.sup fun ij : Fin P.numConstraints × Fin P.numVars ↦ (P.A ij.1 ij.2).natAbs)

lemma maxCoeffAbs_def (P : IQPInstance) :
    P.maxCoeffAbs =
      max (Finset.univ.sup fun ij : Fin P.numVars × Fin P.numVars ↦ (P.Q ij.1 ij.2).natAbs)
        (Finset.univ.sup fun ij : Fin P.numConstraints × Fin P.numVars ↦
          (P.A ij.1 ij.2).natAbs) := rfl

/-- Every entry $Q_{i,j}$ of `P.Q` has absolute value at most `P.maxCoeffAbs`. -/
theorem natAbs_Q_le_maxCoeffAbs (P : IQPInstance) (i j : Fin P.numVars) :
    (P.Q i j).natAbs ≤ P.maxCoeffAbs := by
  refine le_trans ?_ (le_max_left _ _)
  exact Finset.le_sup (f := fun ij : Fin P.numVars × Fin P.numVars ↦ (P.Q ij.1 ij.2).natAbs)
    (Finset.mem_univ (i, j))

/-- Every entry $A_{r,j}$ of `P.A` has absolute value at most `P.maxCoeffAbs`. -/
theorem natAbs_A_le_maxCoeffAbs (P : IQPInstance) (r : Fin P.numConstraints)
    (j : Fin P.numVars) : (P.A r j).natAbs ≤ P.maxCoeffAbs := by
  refine le_trans ?_ (le_max_right _ _)
  exact Finset.le_sup
    (f := fun ij : Fin P.numConstraints × Fin P.numVars ↦ (P.A ij.1 ij.2).natAbs)
    (Finset.mem_univ (r, j))

/-- An IQP instance `P` has a **separable concave** objective function if $Q$ is a diagonal matrix
with nonpositive diagonal entries ($Q_{i,i} \le 0$ for all $i$), so that
$x^T Q x + c^T x = \sum_{i=1}^n (Q_{i,i} x_i^2 + c_i x_i)$ is a sum of univariate concave
quadratic functions. -/
def IsSeparableConcave (P : IQPInstance) : Prop :=
  (∀ i j : Fin P.numVars, i ≠ j → P.Q i j = 0) ∧ ∀ i : Fin P.numVars, P.Q i i ≤ 0

lemma isSeparableConcave_def (P : IQPInstance) :
    P.IsSeparableConcave =
      ((∀ i j : Fin P.numVars, i ≠ j → P.Q i j = 0) ∧ ∀ i : Fin P.numVars, P.Q i i ≤ 0) := rfl

@[simp, grind =]
lemma isSeparableConcave_iff {P : IQPInstance} :
    P.IsSeparableConcave ↔
      (∀ i j : Fin P.numVars, i ≠ j → P.Q i j = 0) ∧ ∀ i : Fin P.numVars, P.Q i i ≤ 0 := Iff.rfl

/-- When `P.Q` is diagonal, the quadratic objective $x^T Q x + c^T x$ decomposes into the
coordinatewise separable sum $\sum_{i=1}^n (Q_{i,i} x_i^2 + c_i x_i)$. -/
theorem objective_eq_sum_of_isDiag {P : IQPInstance}
    (hD : ∀ i j : Fin P.numVars, i ≠ j → P.Q i j = 0)
    (x : Fin P.numVars → ℤ) :
    P.objective x = ∑ i : Fin P.numVars, (P.Q i i * (x i) ^ 2 + P.c i * x i) := by
  have hQ : P.Q = Matrix.diagonal (fun i ↦ P.Q i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal, hij, hD i j hij]
  rw [objective_def, hQ, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq]
  ring

/-- For a separable concave IQP instance, the quadratic term $x^T Q x$ is nonpositive for every
$x \in \mathbb{Z}^n$. -/
theorem dotProduct_mulVec_nonpos_of_isSeparableConcave {P : IQPInstance}
    (hSC : P.IsSeparableConcave) (x : Fin P.numVars → ℤ) :
    dotProduct x (P.Q.mulVec x) ≤ 0 := by
  have hQ : P.Q = Matrix.diagonal (fun i ↦ P.Q i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal, hij, hSC.1 i j hij]
  rw [hQ, dotProduct]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal, ← mul_assoc, mul_comm (x i) (P.Q i i), mul_assoc, ← sq]
  exact mul_nonpos_of_nonpos_of_nonneg (hSC.2 i) (sq_nonneg (x i))

end IQPInstance

/-- Canonical embedding of an `ILPInstance` into an `IQPInstance` by setting $Q = 0$, witnessing
that Integer Quadratic Programming generalizes Integer Linear Programming. -/
def ILPInstance.toIQP (P : ILPInstance) : IQPInstance where
  numVars := P.numVars
  numConstraints := P.numConstraints
  Q := 0
  isSymm_Q := Matrix.isSymm_zero
  A := P.A
  c := P.c
  b := P.b

@[simp, grind =]
lemma ILPInstance.toIQP_numVars (P : ILPInstance) : P.toIQP.numVars = P.numVars := rfl

@[simp, grind =]
lemma ILPInstance.toIQP_numConstraints (P : ILPInstance) :
    P.toIQP.numConstraints = P.numConstraints := rfl

@[simp, grind =]
lemma ILPInstance.toIQP_objective (P : ILPInstance) (x : Fin P.numVars → ℤ) :
    P.toIQP.objective x = P.objective x := by
  change dotProduct x ((0 : Matrix (Fin P.numVars) (Fin P.numVars) ℤ).mulVec x) +
    dotProduct P.c x = dotProduct P.c x
  simp

@[simp, grind =]
lemma ILPInstance.toIQP_isFeasible_iff (P : ILPInstance) (x : Fin P.numVars → ℤ) :
    P.toIQP.IsFeasible x ↔ P.IsFeasible x := Iff.rfl

/-- Every embedded ILP instance has a separable concave objective ($Q = 0$). -/
theorem ILPInstance.toIQP_isSeparableConcave (P : ILPInstance) :
    P.toIQP.IsSeparableConcave :=
  ⟨fun _ _ _ ↦ rfl, fun _ ↦ le_rfl⟩

/-- Canonical carrier for the **decision version of Integer Quadratic Programming**:
given $(Q, A, c, b)$ as in `IQPInstance` together with a target integer threshold
$d \in \mathbb{Z}$, decide whether there exists $x \in \mathbb{Z}^n$ satisfying
$$x^T Q x + c^T x \le d \quad \text{and} \quad Ax \le b.$$ -/
@[ext]
structure IQPDecisionInstance extends IQPInstance where
  /-- Target objective threshold $d \in \mathbb{Z}$. -/
  d : ℤ

namespace IQPDecisionInstance

/-- An integer vector $x \in \mathbb{Z}^n$ satisfies the IQP decision instance `I` if
$x^T Q x + c^T x \le d$ and $Ax \le b$. -/
def IsSatisfied (I : IQPDecisionInstance) (x : Fin I.numVars → ℤ) : Prop :=
  I.objective x ≤ I.d ∧ I.IsFeasible x

lemma isSatisfied_def (I : IQPDecisionInstance) (x : Fin I.numVars → ℤ) :
    I.IsSatisfied x = (I.objective x ≤ I.d ∧ I.IsFeasible x) := rfl

@[simp, grind =]
lemma isSatisfied_iff {I : IQPDecisionInstance} {x : Fin I.numVars → ℤ} :
    I.IsSatisfied x ↔ I.objective x ≤ I.d ∧ I.IsFeasible x := Iff.rfl

instance instDecidablePredIsSatisfied (I : IQPDecisionInstance) :
    DecidablePred I.IsSatisfied :=
  fun x ↦ inferInstanceAs (Decidable (I.objective x ≤ I.d ∧ I.IsFeasible x))

/-- `I.IsYes` holds if there exists an integer vector $x \in \mathbb{Z}^n$ satisfying
$x^T Q x + c^T x \le d$ and $Ax \le b$. -/
def IsYes (I : IQPDecisionInstance) : Prop :=
  ∃ x : Fin I.numVars → ℤ, I.IsSatisfied x

lemma isYes_def (I : IQPDecisionInstance) :
    I.IsYes = (∃ x : Fin I.numVars → ℤ, I.IsSatisfied x) := rfl

@[simp, grind =]
lemma isYes_iff {I : IQPDecisionInstance} :
    I.IsYes ↔ ∃ x : Fin I.numVars → ℤ, I.objective x ≤ I.d ∧ I.IsFeasible x := Iff.rfl

/-- Parameter of an IQP decision instance as studied in Theorem 1: the number of variables $n$. -/
def numVarsParam (I : IQPDecisionInstance) : ℕ :=
  I.numVars

lemma numVarsParam_def (I : IQPDecisionInstance) : I.numVarsParam = I.numVars := rfl

@[simp, grind =]
lemma numVarsParam_apply (I : IQPDecisionInstance) : I.numVarsParam = I.numVars := rfl

end IQPDecisionInstance

/-- The canonical **Integer Quadratic Programming decision language** (`iqpDecisionLanguage`):
the set of IQP decision instances $(Q, A, c, b, d)$ for which there exists $x \in \mathbb{Z}^n$
with $x^T Q x + c^T x \le d$ and $Ax \le b$. -/
def iqpDecisionLanguage : Set IQPDecisionInstance :=
  {I | I.IsYes}

lemma iqpDecisionLanguage_def :
    iqpDecisionLanguage = {I : IQPDecisionInstance | I.IsYes} := rfl

@[simp, grind =]
lemma mem_iqpDecisionLanguage_iff {I : IQPDecisionInstance} :
    I ∈ iqpDecisionLanguage ↔
      ∃ x : Fin I.numVars → ℤ, I.objective x ≤ I.d ∧ I.IsFeasible x := Iff.rfl

/-- `I ∈ iqpDecisionLanguage` if and only if the underlying optimization instance `I.toIQPInstance`
attains a feasible objective value of at most `I.d`. -/
theorem mem_iqpDecisionLanguage_iff_attainsMinLe (I : IQPDecisionInstance) :
    I ∈ iqpDecisionLanguage ↔ I.toIQPInstance.AttainsMinLe I.d := by
  simp only [mem_iqpDecisionLanguage_iff, IQPInstance.attainsMinLe_iff, and_comm]

/-! ### Section 3: Injective Finite-Alphabet Encoding of `IQPDecisionInstance` -/

/-- Self-delimiting prefix-free Boolean encoding of an integer $z \in \mathbb{Z}$, consisting of
the sign bit `decide (0 ≤ z)`, followed by `z.natAbs` copies of `true`, terminated by `false`. -/
def encodeIntToken (z : ℤ) : List Bool :=
  (decide (0 ≤ z) :: List.replicate z.natAbs true) ++ [false]

lemma encodeIntToken_def (z : ℤ) :
    encodeIntToken z = (decide (0 ≤ z) :: List.replicate z.natAbs true) ++ [false] := rfl

@[simp, grind =]
lemma length_encodeIntToken (z : ℤ) : (encodeIntToken z).length = z.natAbs + 2 := by
  simp [encodeIntToken]

private lemma replicate_true_append_false_inj :
    ∀ {n₁ n₂ : ℕ} {l₁ l₂ : List Bool},
      List.replicate n₁ true ++ (false :: l₁) = List.replicate n₂ true ++ (false :: l₂) →
        n₁ = n₂ ∧ l₁ = l₂
  | 0, 0, _, _, h => ⟨rfl, List.cons.inj h |>.2⟩
  | 0, _ + 1, _, _, h => by simp [List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | n₁ + 1, n₂ + 1, l₁, l₂, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    rcases replicate_true_append_false_inj h with ⟨hn, hl⟩
    exact ⟨by omega, hl⟩

private lemma int_eq_of_sign_and_natAbs {z₁ z₂ : ℤ}
    (hsign : decide (0 ≤ z₁) = decide (0 ≤ z₂)) (habs : z₁.natAbs = z₂.natAbs) :
    z₁ = z₂ := by
  by_cases h₁ : 0 ≤ z₁
  · have h₂ : 0 ≤ z₂ := by simpa [h₁] using hsign.symm
    have e₁ := Int.natAbs_of_nonneg h₁
    have e₂ := Int.natAbs_of_nonneg h₂
    omega
  · have h₂ : ¬ 0 ≤ z₂ := by simpa [h₁] using hsign.symm
    have e₁ := Int.ofNat_natAbs_of_nonpos (le_of_lt (not_le.mp h₁))
    have e₂ := Int.ofNat_natAbs_of_nonpos (le_of_lt (not_le.mp h₂))
    omega

/-- Prefix-code property of `encodeIntToken`: `encodeIntToken z₁ ++ l₁ = encodeIntToken z₂ ++ l₂`
if and only if `z₁ = z₂` and `l₁ = l₂`. -/
theorem encodeIntToken_append_inj {z₁ z₂ : ℤ} {l₁ l₂ : List Bool} :
    encodeIntToken z₁ ++ l₁ = encodeIntToken z₂ ++ l₂ ↔ z₁ = z₂ ∧ l₁ = l₂ := by
  constructor
  · intro h
    simp only [encodeIntToken, List.cons_append, List.append_assoc, List.cons.injEq] at h
    rcases replicate_true_append_false_inj h.2 with ⟨habs, hl⟩
    exact ⟨int_eq_of_sign_and_natAbs h.1 habs, hl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- `encodeIntToken` is injective on `ℤ`. -/
theorem encodeIntToken_injective : Function.Injective encodeIntToken := by
  intro z₁ z₂ h
  have h' : encodeIntToken z₁ ++ [] = encodeIntToken z₂ ++ [] := by simp [h]
  exact (encodeIntToken_append_inj.mp h').1

private lemma flatMap_encodeIntToken_append_inj {α : Type*} (xs : List α) (f₁ f₂ : α → ℤ)
    {l₁ l₂ : List Bool}
    (h : (xs.flatMap fun a ↦ encodeIntToken (f₁ a)) ++ l₁ =
      (xs.flatMap fun a ↦ encodeIntToken (f₂ a)) ++ l₂) :
    (∀ a ∈ xs, f₁ a = f₂ a) ∧ l₁ = l₂ := by
  induction xs with
  | nil => exact ⟨(fun _ hmem ↦ nomatch hmem), by simpa using h⟩
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.append_assoc] at h
    rcases encodeIntToken_append_inj.mp h with ⟨ha, htl⟩
    rcases ih htl with ⟨hxs, hl⟩
    refine ⟨?_, hl⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact hxs x hx'

private lemma finRange_flatMap_encodeIntToken_append_inj {N : ℕ} (f₁ f₂ : Fin N → ℤ)
    {l₁ l₂ : List Bool}
    (h : ((List.finRange N).flatMap fun i ↦ encodeIntToken (f₁ i)) ++ l₁ =
      ((List.finRange N).flatMap fun i ↦ encodeIntToken (f₂ i)) ++ l₂) :
    f₁ = f₂ ∧ l₁ = l₂ := by
  rcases flatMap_encodeIntToken_append_inj (List.finRange N) f₁ f₂ h with ⟨hf, hl⟩
  exact ⟨funext fun i ↦ hf i (List.mem_finRange i), hl⟩

private lemma rows_flatMap_encodeIntToken_append_inj {R C : ℕ}
    (rs : List (Fin R)) (M₁ M₂ : Matrix (Fin R) (Fin C) ℤ) {l₁ l₂ : List Bool}
    (h : (rs.flatMap fun r ↦
        (List.finRange C).flatMap fun c ↦ encodeIntToken (M₁ r c)) ++ l₁ =
      (rs.flatMap fun r ↦
        (List.finRange C).flatMap fun c ↦ encodeIntToken (M₂ r c)) ++ l₂) :
    (∀ r ∈ rs, M₁ r = M₂ r) ∧ l₁ = l₂ := by
  induction rs with
  | nil => exact ⟨(fun _ hm ↦ nomatch hm), by simpa using h⟩
  | cons r₀ rs₀ ih₀ =>
    simp only [List.flatMap_cons, List.append_assoc] at h
    rcases finRange_flatMap_encodeIntToken_append_inj (M₁ r₀) (M₂ r₀) h with ⟨hr₀, htl₀⟩
    rcases ih₀ htl₀ with ⟨hrs₀, hl₀⟩
    refine ⟨?_, hl₀⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hr₀
    · exact hrs₀ x hx'

private lemma matrix_flatMap_encodeIntToken_append_inj {R C : ℕ}
    (M₁ M₂ : Matrix (Fin R) (Fin C) ℤ) {l₁ l₂ : List Bool}
    (h : ((List.finRange R).flatMap fun r ↦
        (List.finRange C).flatMap fun c ↦ encodeIntToken (M₁ r c)) ++ l₁ =
      ((List.finRange R).flatMap fun r ↦
        (List.finRange C).flatMap fun c ↦ encodeIntToken (M₂ r c)) ++ l₂) :
    M₁ = M₂ ∧ l₁ = l₂ := by
  rcases rows_flatMap_encodeIntToken_append_inj (List.finRange R) M₁ M₂ h with ⟨hM, hl⟩
  exact ⟨Matrix.ext fun i j ↦ congrFun (hM i (List.mem_finRange i)) j, hl⟩

/-- Canonical finite-alphabet encoding of an `IQPDecisionInstance` as a self-delimiting Boolean
bitstring (`List Bool`), serializing `numVars`, `numConstraints`, `d`, `Q`, `c`, `A`, and `b`
in row-major order via `encodeIntToken`. -/
def encodeIQPDecision (I : IQPDecisionInstance) : List Bool :=
  encodeIntToken (I.numVars : ℤ) ++
    encodeIntToken (I.numConstraints : ℤ) ++
    encodeIntToken I.d ++
    ((List.finRange I.numVars).flatMap fun i ↦
      (List.finRange I.numVars).flatMap fun j ↦ encodeIntToken (I.Q i j)) ++
    ((List.finRange I.numVars).flatMap fun i ↦ encodeIntToken (I.c i)) ++
    ((List.finRange I.numConstraints).flatMap fun r ↦
      (List.finRange I.numVars).flatMap fun j ↦ encodeIntToken (I.A r j)) ++
    ((List.finRange I.numConstraints).flatMap fun r ↦ encodeIntToken (I.b r))

lemma encodeIQPDecision_def (I : IQPDecisionInstance) :
    encodeIQPDecision I =
      encodeIntToken (I.numVars : ℤ) ++
        encodeIntToken (I.numConstraints : ℤ) ++
        encodeIntToken I.d ++
        ((List.finRange I.numVars).flatMap fun i ↦
          (List.finRange I.numVars).flatMap fun j ↦ encodeIntToken (I.Q i j)) ++
        ((List.finRange I.numVars).flatMap fun i ↦ encodeIntToken (I.c i)) ++
        ((List.finRange I.numConstraints).flatMap fun r ↦
          (List.finRange I.numVars).flatMap fun j ↦ encodeIntToken (I.A r j)) ++
        ((List.finRange I.numConstraints).flatMap fun r ↦ encodeIntToken (I.b r)) := rfl

/-- `encodeIQPDecision` is injective on `IQPDecisionInstance`. -/
theorem encodeIQPDecision_injective : Function.Injective encodeIQPDecision := by
  rintro ⟨⟨n₁, m₁, Q₁, hQ₁, A₁, c₁, b₁⟩, d₁⟩ ⟨⟨n₂, m₂, Q₂, hQ₂, A₂, c₂, b₂⟩, d₂⟩ h
  simp only [encodeIQPDecision, List.append_assoc] at h
  rcases encodeIntToken_append_inj.mp h with ⟨hn_z, h1⟩
  have hn : n₁ = n₂ := Int.ofNat.inj hn_z
  subst hn
  rcases encodeIntToken_append_inj.mp h1 with ⟨hm_z, h2⟩
  have hm : m₁ = m₂ := Int.ofNat.inj hm_z
  subst hm
  rcases encodeIntToken_append_inj.mp h2 with ⟨hd, h3⟩
  subst hd
  rcases matrix_flatMap_encodeIntToken_append_inj Q₁ Q₂ h3 with ⟨hQ, h4⟩
  subst hQ
  rcases finRange_flatMap_encodeIntToken_append_inj c₁ c₂ h4 with ⟨hc, h5⟩
  subst hc
  rcases matrix_flatMap_encodeIntToken_append_inj A₁ A₂ h5 with ⟨hA, h6⟩
  subst hA
  have h6' : ((List.finRange m₁).flatMap fun r ↦ encodeIntToken (b₁ r)) ++ [] =
      ((List.finRange m₁).flatMap fun r ↦ encodeIntToken (b₂ r)) ++ [] := by simpa using h6
  rcases finRange_flatMap_encodeIntToken_append_inj b₁ b₂ h6' with ⟨hb, _⟩
  subst hb
  rfl

/-! ### Section 4: Parameterized Complexity and Parameterized Reductions -/

/-- Sequential composition of two underlying `Turing.TM2ComputableAux` multi-stack Turing
machines over a finite intermediate alphabet `βΓ`. -/
private noncomputable def compTM2Aux {αΓ βΓ γΓ : Type}
    (M₁ : TM2ComputableAux αΓ βΓ) (M₂ : TM2ComputableAux βΓ γΓ) :
    TM2ComputableAux αΓ γΓ :=
  let dummy₁ : TM2ComputableInPolyTime
      (fun _ : Empty ↦ ([] : List αΓ)) (fun _ : Empty ↦ ([] : List βΓ)) id :=
    { toTM2ComputableAux := M₁, time := 0, outputsFun := fun x ↦ Empty.elim x }
  let dummy₂ : TM2ComputableInPolyTime
      (fun _ : Empty ↦ ([] : List βΓ)) (fun _ : Empty ↦ ([] : List γΓ)) id :=
    { toTM2ComputableAux := M₂, time := 0, outputsFun := fun x ↦ Empty.elim x }
  (dummy₁.comp dummy₂).toTM2ComputableAux

private theorem compTM2Aux_outputsInTime {α β γ αΓ βΓ γΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (ec : γ → List γΓ)
    (f : α → β) (g : β → γ)
    (M₁ : TM2ComputableAux αΓ βΓ) (M₂ : TM2ComputableAux βΓ γΓ)
    (x : α) (t₁ t₂ : ℕ)
    (h₁ : TM2OutputsInTime M₁.tm ((ea x).map M₁.inputAlphabet.invFun)
      (some ((eb (f x)).map M₁.outputAlphabet.invFun)) t₁)
    (h₂ : TM2OutputsInTime M₂.tm ((eb (f x)).map M₂.inputAlphabet.invFun)
      (some ((ec (g (f x))).map M₂.outputAlphabet.invFun)) t₂) :
    Nonempty
      (TM2OutputsInTime (compTM2Aux M₁ M₂).tm
        ((ea x).map (compTM2Aux M₁ M₂).inputAlphabet.invFun)
        (some ((ec (g (f x))).map (compTM2Aux M₁ M₂).outputAlphabet.invFun))
        (t₁ + 2 * ((ea x).length + M₁.tm.stepPushBound * t₁) + 2 + t₂)) := by
  let SubX := {a : α // a = x}
  let SubY := {b : β // b = f x}
  let P₁ : TM2ComputableInPolyTime (fun a : SubX ↦ ea a.1) (fun b : SubY ↦ eb b.1)
      (fun a : SubX ↦ ⟨f a.1, congrArg f a.2⟩) :=
    { toTM2ComputableAux := M₁
      time := Polynomial.C t₁
      outputsFun := fun ⟨a, ha⟩ ↦ by subst ha; simpa using h₁ }
  let P₂ : TM2ComputableInPolyTime (fun b : SubY ↦ eb b.1) ec (fun b : SubY ↦ g b.1) :=
    { toTM2ComputableAux := M₂
      time := Polynomial.C t₂
      outputsFun := fun ⟨b, hb⟩ ↦ by subst hb; simpa using h₂ }
  have hout := (P₁.comp P₂).outputsFun ⟨x, rfl⟩
  have haux : (P₁.comp P₂).toTM2ComputableAux = compTM2Aux M₁ M₂ := by
    refine congrArg (fun m ↦
      ({ tm := { (compTM2Aux M₁ M₂).tm with m := m }
         inputAlphabet := M₁.inputAlphabet
         outputAlphabet := M₂.outputAlphabet } : TM2ComputableAux αΓ γΓ)) ?_
    funext l
    rcases l with ((l | l) | (_ | _)) <;> rfl
  have htime : (P₁.comp P₂).time.eval (ea x).length =
      t₁ + 2 * ((ea x).length + M₁.tm.stepPushBound * t₁) + 2 + t₂ := by
    change (Polynomial.C t₁ +
      Polynomial.C 2 * (Polynomial.X + Polynomial.C M₁.tm.stepPushBound * Polynomial.C t₁) +
      Polynomial.C 2 +
      (Polynomial.C t₂).comp
        (Polynomial.X + Polynomial.C M₁.tm.stepPushBound * Polynomial.C t₁)).eval
      (ea x).length = _
    simp
  change TM2OutputsInTime (P₁.comp P₂).toTM2ComputableAux.tm
    ((ea x).map (P₁.comp P₂).toTM2ComputableAux.inputAlphabet.invFun)
    (some ((ec (g (f x))).map (P₁.comp P₂).toTM2ComputableAux.outputAlphabet.invFun))
    ((P₁.comp P₂).time.eval (ea x).length) at hout
  rw [haux, htime] at hout
  exact ⟨hout⟩

/-- Cumulative sum bound `cumSumBound f k = ∑ i ∈ Finset.range (k + 1), f i + 1`, providing a
monotone positive computable upper bound on `f : ℕ → ℕ`. -/
def cumSumBound (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0 + 1
  | k + 1 => cumSumBound f k + f (k + 1)

lemma le_cumSumBound (f : ℕ → ℕ) {j k : ℕ} (hjk : j ≤ k) : f j ≤ cumSumBound f k := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [cumSumBound]
  | succ k ih =>
    by_cases h : j ≤ k
    · exact (ih h).trans (by simp [cumSumBound])
    · obtain rfl : j = k + 1 := by omega
      simp [cumSumBound]

lemma one_le_cumSumBound (f : ℕ → ℕ) (k : ℕ) : 1 ≤ cumSumBound f k := by
  induction k with
  | zero => simp [cumSumBound]
  | succ k ih => simp [cumSumBound]; omega

private lemma computable_add {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun x ↦ f x + g x) :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma computable_mul {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun x ↦ f x * g x) :=
  Primrec.nat_mul.to_comp.comp hf hg

lemma computable_cumSumBound {f : ℕ → ℕ} (hf : Computable f) :
    Computable (cumSumBound f) := by
  have hh : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) ↦ p.2 + f (p.1 + 1)) :=
    computable_add (Computable.snd.comp Computable.snd)
      (hf.comp (computable_add (Computable.fst.comp Computable.snd) (Computable.const 1)))
  have hcomp : Computable (fun k : ℕ ↦
      Nat.rec (motive := fun _ ↦ ℕ) (f 0 + 1) (fun i acc ↦ acc + f (i + 1)) k) :=
    Computable.nat_rec Computable.id (Computable.const (f 0 + 1)) hh
  have heq : (fun k : ℕ ↦
      Nat.rec (motive := fun _ ↦ ℕ) (f 0 + 1) (fun i acc ↦ acc + f (i + 1)) k) =
      cumSumBound f := by
    funext k
    induction k with
    | zero => rfl
    | succ k ih => simp [cumSumBound, ← ih]
  rwa [heq] at hcomp

/-- **Fixed-Parameter Tractable (FPT) time computability**: a map `R : α → β` is computable in
time $f(k) \cdot |x|^{O(1)}$ relative to encodings `(ea, eb)` and parameter `param : α → ℕ` if
there exist a computable function `f : ℕ → ℕ`, a polynomial `p : Polynomial ℕ`, and a multi-stack
Turing machine `M : TM2ComputableAux αΓ βΓ` that halts and outputs `eb (R x)` on every input
`x : α` in at most `f (param x) * p.eval (ea x).length` steps. -/
def ComputableInFPTTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (param : α → ℕ)
    (eb : β → List βΓ) (R : α → β) : Prop :=
  ∃ (f : ℕ → ℕ) (p : Polynomial ℕ) (M : TM2ComputableAux αΓ βΓ),
    Computable f ∧
      ∀ x : α,
        Nonempty
          (TM2OutputsInTime M.tm
            ((ea x).map M.inputAlphabet.invFun)
            (some ((eb (R x)).map M.outputAlphabet.invFun))
            (f (param x) * p.eval (ea x).length))

lemma computableInFPTTime_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (param : α → ℕ)
    (eb : β → List βΓ) (R : α → β) :
    ComputableInFPTTime ea param eb R =
      (∃ (f : ℕ → ℕ) (p : Polynomial ℕ) (M : TM2ComputableAux αΓ βΓ),
        Computable f ∧
          ∀ x : α,
            Nonempty
              (TM2OutputsInTime M.tm
                ((ea x).map M.inputAlphabet.invFun)
                (some ((eb (R x)).map M.outputAlphabet.invFun))
                (f (param x) * p.eval (ea x).length))) := rfl

@[simp, grind =]
lemma computableInFPTTime_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {param : α → ℕ}
    {eb : β → List βΓ} {R : α → β} :
    ComputableInFPTTime ea param eb R ↔
      ∃ (f : ℕ → ℕ) (p : Polynomial ℕ) (M : TM2ComputableAux αΓ βΓ),
        Computable f ∧
          ∀ x : α,
            Nonempty
              (TM2OutputsInTime M.tm
                ((ea x).map M.inputAlphabet.invFun)
                (some ((eb (R x)).map M.outputAlphabet.invFun))
                (f (param x) * p.eval (ea x).length)) := Iff.rfl

/-- Every polynomial-time computable function (`ComputableInPolyTime ea eb R`) runs in FPT time
$f(k) \cdot |x|^{O(1)}$ (with constant factor $f(k) = 1$) with respect to any parameter
`param : α → ℕ`. -/
theorem ComputableInPolyTime.computableInFPTTime {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {R : α → β}
    (hR : ComputableInPolyTime ea eb R) (param : α → ℕ) :
    ComputableInFPTTime ea param eb R := by
  rcases computableInPolyTime_iff.mp hR with ⟨M⟩
  refine ⟨fun _ ↦ 1, M.time, M.toTM2ComputableAux,
    (Computable.const 1 : Computable (fun _ : ℕ ↦ (1 : ℕ))), fun x ↦ ⟨?_⟩⟩
  simpa using M.outputsFun x

private lemma add4_mul_le_mul_add4 (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ) :
    a₁ * b₁ + a₂ * b₂ + a₃ * b₃ + a₄ * b₄ ≤
      (a₁ + a₂ + a₃ + a₄) * (b₁ + b₂ + b₃ + b₄) := by
  calc a₁ * b₁ + a₂ * b₂ + a₃ * b₃ + a₄ * b₄
      ≤ a₁ * (b₁ + b₂ + b₃ + b₄) + a₂ * (b₁ + b₂ + b₃ + b₄) +
          a₃ * (b₁ + b₂ + b₃ + b₄) + a₄ * (b₁ + b₂ + b₃ + b₄) := by
        gcongr <;> omega
    _ = (a₁ + a₂ + a₃ + a₄) * (b₁ + b₂ + b₃ + b₄) := by ring

/-- Composition of FPT-time computable functions under a computable parameter bound
`paramB (R x) ≤ g (paramA x)`. -/
theorem ComputableInFPTTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {paramA : α → ℕ} {eb : β → List βΓ} {paramB : β → ℕ}
    {ec : γ → List γΓ} {R : α → β} {S : β → γ}
    (hR : ComputableInFPTTime ea paramA eb R)
    (hS : ComputableInFPTTime eb paramB ec S)
    {g : ℕ → ℕ} (hg : Computable g) (hparam : ∀ x : α, paramB (R x) ≤ g (paramA x)) :
    ComputableInFPTTime ea paramA ec (S ∘ R) := by
  rcases hR with ⟨f₁, p₁, M₁, hf₁, hout₁⟩
  rcases hS with ⟨f₂, p₂, M₂, hf₂, hout₂⟩
  let F₁ : ℕ → ℕ := cumSumBound f₁
  let F₂ : ℕ → ℕ := fun k ↦ cumSumBound f₂ (g k)
  let B : ℕ := M₁.tm.stepPushBound + 1
  let F : ℕ → ℕ := fun k ↦ F₁ k + 2 * B * F₁ k + 2 + F₂ k * (B * F₁ k) ^ (p₂.natDegree + 1)
  let qOut : Polynomial ℕ := Polynomial.X + p₁
  let p : Polynomial ℕ := p₁ + Polynomial.C 2 * qOut + Polynomial.C 2 + p₂.comp qOut
  have hF₁_comp : Computable F₁ := computable_cumSumBound hf₁
  have hF₂_comp : Computable F₂ := (computable_cumSumBound hf₂).comp hg
  have hpow_comp : ∀ d : ℕ, Computable (fun k : ℕ ↦ (B * F₁ k) ^ d) := fun d ↦ by
    induction d with
    | zero => exact (Computable.const 1 : Computable (fun _ : ℕ ↦ (1 : ℕ)))
    | succ d ih =>
      simpa [pow_succ] using computable_mul ih (computable_mul (Computable.const B) hF₁_comp)
  have hF_comp : Computable F :=
    computable_add
      (computable_add
        (computable_add hF₁_comp (computable_mul (Computable.const (2 * B)) hF₁_comp))
        (Computable.const 2))
      (computable_mul hF₂_comp (hpow_comp (p₂.natDegree + 1)))
  refine ⟨F, p, compTM2Aux M₁ M₂, hF_comp, fun x ↦ ?_⟩
  rcases hout₁ x with ⟨h₁x⟩
  rcases hout₂ (R x) with ⟨h₂x⟩
  let k := paramA x
  let n := (ea x).length
  let t₁ := f₁ k * p₁.eval n
  let t₂ := f₂ (paramB (R x)) * p₂.eval (eb (R x)).length
  rcases compTM2Aux_outputsInTime ea eb ec R S M₁ M₂ x t₁ t₂ h₁x h₂x with ⟨hcomp⟩
  refine ⟨hcomp.mono ?_⟩
  have hf₁_le : f₁ k ≤ F₁ k := le_cumSumBound f₁ le_rfl
  have hf₂_le : f₂ (paramB (R x)) ≤ F₂ k := le_cumSumBound f₂ (hparam x)
  have hF₁_pos : 1 ≤ F₁ k := one_le_cumSumBound f₁ k
  have hB_pos : 1 ≤ B := by simp [B]
  have hBF₁_pos : 1 ≤ B * F₁ k := Nat.le_mul_of_pos_left _ (by omega) |>.trans' hF₁_pos
  have hlen_out : (eb (R x)).length ≤ (B * F₁ k) * qOut.eval n := by
    have h1 := h₁x.length_le
    simp only [List.length_map] at h1
    change (eb (R x)).length ≤ n + t₁ * M₁.tm.stepPushBound at h1
    have ht₁_le : t₁ * M₁.tm.stepPushBound ≤ (B * F₁ k) * p₁.eval n := by
      have : f₁ k * M₁.tm.stepPushBound ≤ B * F₁ k := by
        rw [mul_comm (f₁ k)]
        exact Nat.mul_le_mul (by simp [B]) hf₁_le
      calc (f₁ k * p₁.eval n) * M₁.tm.stepPushBound
          = (f₁ k * M₁.tm.stepPushBound) * p₁.eval n := by ring
        _ ≤ (B * F₁ k) * p₁.eval n := Nat.mul_le_mul_right _ this
    have hn_le : n ≤ (B * F₁ k) * n := le_mul_of_one_le_left (Nat.zero_le n) hBF₁_pos
    simp only [qOut, Polynomial.eval_add, Polynomial.eval_X]
    linarith
  have hp₂_scale : ∀ (C m : ℕ), 1 ≤ C → p₂.eval (C * m) ≤ C ^ (p₂.natDegree + 1) * p₂.eval m := by
    intro C m hC
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ p₂.natDegree + 1 := le_of_lt (Finset.mem_range.mp hi)
    have hpow : C ^ i ≤ C ^ (p₂.natDegree + 1) := Nat.pow_le_pow_right hC hi_le
    calc p₂.coeff i * (C * m) ^ i
        = C ^ i * (p₂.coeff i * m ^ i) := by rw [mul_pow]; ring
      _ ≤ C ^ (p₂.natDegree + 1) * (p₂.coeff i * m ^ i) := Nat.mul_le_mul_right _ hpow
  have hp₂_le : p₂.eval (eb (R x)).length ≤
      (B * F₁ k) ^ (p₂.natDegree + 1) * (p₂.comp qOut).eval n := by
    calc p₂.eval (eb (R x)).length
        ≤ p₂.eval ((B * F₁ k) * qOut.eval n) := p₂.monotone_eval_nat hlen_out
      _ ≤ (B * F₁ k) ^ (p₂.natDegree + 1) * p₂.eval (qOut.eval n) :=
          hp₂_scale (B * F₁ k) (qOut.eval n) hBF₁_pos
      _ = (B * F₁ k) ^ (p₂.natDegree + 1) * (p₂.comp qOut).eval n := by rw [Polynomial.eval_comp]
  have ht₁_bound : t₁ ≤ F₁ k * p₁.eval n := Nat.mul_le_mul_right _ hf₁_le
  have hmid_bound : 2 * (n + M₁.tm.stepPushBound * t₁) ≤ (2 * B * F₁ k) * (2 * qOut.eval n) := by
    have h1 : M₁.tm.stepPushBound * t₁ ≤ (B * F₁ k) * p₁.eval n := by
      have : M₁.tm.stepPushBound * f₁ k ≤ B * F₁ k :=
        Nat.mul_le_mul (by simp [B]) hf₁_le
      calc M₁.tm.stepPushBound * (f₁ k * p₁.eval n)
          = (M₁.tm.stepPushBound * f₁ k) * p₁.eval n := by ring
        _ ≤ (B * F₁ k) * p₁.eval n := Nat.mul_le_mul_right _ this
    have hn_le : n ≤ (B * F₁ k) * n := le_mul_of_one_le_left (Nat.zero_le n) hBF₁_pos
    have h2 : 2 * (n + M₁.tm.stepPushBound * t₁) ≤ (2 * B * F₁ k) * qOut.eval n := by
      simp only [qOut, Polynomial.eval_add, Polynomial.eval_X]
      linarith
    calc 2 * (n + M₁.tm.stepPushBound * t₁)
        ≤ (2 * B * F₁ k) * qOut.eval n := h2
      _ ≤ (2 * B * F₁ k) * (2 * qOut.eval n) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have ht₂_bound : t₂ ≤ (F₂ k * (B * F₁ k) ^ (p₂.natDegree + 1)) * (p₂.comp qOut).eval n := by
    calc f₂ (paramB (R x)) * p₂.eval (eb (R x)).length
        ≤ F₂ k * ((B * F₁ k) ^ (p₂.natDegree + 1) * (p₂.comp qOut).eval n) :=
          Nat.mul_le_mul hf₂_le hp₂_le
      _ = (F₂ k * (B * F₁ k) ^ (p₂.natDegree + 1)) * (p₂.comp qOut).eval n := by ring
  change t₁ + 2 * (n + M₁.tm.stepPushBound * t₁) + 2 + t₂ ≤ F k * p.eval n
  calc t₁ + 2 * (n + M₁.tm.stepPushBound * t₁) + 2 + t₂
      ≤ F₁ k * p₁.eval n + (2 * B * F₁ k) * (2 * qOut.eval n) + 2 * 2 +
          (F₂ k * (B * F₁ k) ^ (p₂.natDegree + 1)) * (p₂.comp qOut).eval n := by
        omega
    _ ≤ F k * p.eval n := by
        simp only [F, p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        exact add4_mul_le_mul_add4 _ _ _ _ _ _ _ _

/-- **Fixed-Parameter Tractability (`IsFPT`)**: a parameterized problem $(L, \text{param})$ over
encoding `ea : α → List αΓ` is fixed-parameter tractable if it admits a Boolean decision indicator
`d : α → Bool` computable in FPT time $f(k) \cdot |x|^{O(1)}$ for some computable function $f$. -/
def IsFPT {α αΓ : Type} (ea : α → List αΓ) (param : α → ℕ) (L : Set α) : Prop :=
  ∃ d : α → Bool, (∀ x : α, x ∈ L ↔ d x = true) ∧ ComputableInFPTTime ea param encodeBool d

lemma isFPT_def {α αΓ : Type} (ea : α → List αΓ) (param : α → ℕ) (L : Set α) :
    IsFPT ea param L =
      (∃ d : α → Bool,
        (∀ x : α, x ∈ L ↔ d x = true) ∧ ComputableInFPTTime ea param encodeBool d) := rfl

@[simp, grind =]
lemma isFPT_iff {α αΓ : Type} {ea : α → List αΓ} {param : α → ℕ} {L : Set α} :
    IsFPT ea param L ↔
      ∃ d : α → Bool,
        (∀ x : α, x ∈ L ↔ d x = true) ∧ ComputableInFPTTime ea param encodeBool d := Iff.rfl

/-- Every polynomial-time decidable problem (`InP ea L`) is fixed-parameter tractable with respect
to any parameter `param : α → ℕ`. -/
theorem InP.isFPT {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InP ea L)
    (param : α → ℕ) : IsFPT ea param L := by
  rcases inP_iff.mp hL with ⟨d, hd, hpoly⟩
  exact ⟨d, hd, ComputableInPolyTime.computableInFPTTime hpoly param⟩

/-- **Parameterized reduction** (`main.tex` lines 124--130): a reduction from a parameterized
problem `(ea, paramA, LA)` to `(eb, paramB, LB)` is an algorithm `R : α → β` such that:
1. `x ∈ LA ↔ R x ∈ LB` for every instance `x : α`,
2. `paramB (R x) ≤ g (paramA x)` for some computable function `g : ℕ → ℕ`, and
3. `R` runs in FPT time $f(k) \cdot |x|^{O(1)}$ for some computable function $f : ℕ → ℕ$. -/
def ParameterizedReduction {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (paramA : α → ℕ)
    (eb : β → List βΓ) (paramB : β → ℕ)
    (LA : Set α) (LB : Set β) : Prop :=
  ∃ R : α → β,
    (∀ x : α, x ∈ LA ↔ R x ∈ LB) ∧
      (∃ g : ℕ → ℕ, Computable g ∧ ∀ x : α, paramB (R x) ≤ g (paramA x)) ∧
      ComputableInFPTTime ea paramA eb R

lemma parameterizedReduction_def {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (paramA : α → ℕ)
    (eb : β → List βΓ) (paramB : β → ℕ)
    (LA : Set α) (LB : Set β) :
    ParameterizedReduction ea paramA eb paramB LA LB =
      (∃ R : α → β,
        (∀ x : α, x ∈ LA ↔ R x ∈ LB) ∧
          (∃ g : ℕ → ℕ, Computable g ∧ ∀ x : α, paramB (R x) ≤ g (paramA x)) ∧
          ComputableInFPTTime ea paramA eb R) := rfl

@[simp, grind =]
lemma parameterizedReduction_iff {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {paramA : α → ℕ}
    {eb : β → List βΓ} {paramB : β → ℕ}
    {LA : Set α} {LB : Set β} :
    ParameterizedReduction ea paramA eb paramB LA LB ↔
      ∃ R : α → β,
        (∀ x : α, x ∈ LA ↔ R x ∈ LB) ∧
          (∃ g : ℕ → ℕ, Computable g ∧ ∀ x : α, paramB (R x) ≤ g (paramA x)) ∧
          ComputableInFPTTime ea paramA eb R := Iff.rfl

/-- Every polynomial-time reduction `R : α → β` with a computable parameter bound
`paramB (R x) ≤ g (paramA x)` defines a valid `ParameterizedReduction`. -/
theorem ParameterizedReduction.of_polyTime {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {paramA : α → ℕ}
    {eb : β → List βΓ} {paramB : β → ℕ}
    {LA : Set α} {LB : Set β}
    (R : α → β)
    (hiff : ∀ x : α, x ∈ LA ↔ R x ∈ LB)
    {g : ℕ → ℕ} (hg : Computable g) (hparam : ∀ x : α, paramB (R x) ≤ g (paramA x))
    (hpoly : ComputableInPolyTime ea eb R) :
    ParameterizedReduction ea paramA eb paramB LA LB :=
  ⟨R, hiff, ⟨g, hg, hparam⟩, ComputableInPolyTime.computableInFPTTime hpoly paramA⟩

/-- Reflexivity of `ParameterizedReduction` over any finite alphabet. -/
theorem ParameterizedReduction.refl {α αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (param : α → ℕ) (L : Set α) :
    ParameterizedReduction ea param ea param L L :=
  ParameterizedReduction.of_polyTime id (fun _ ↦ Iff.rfl)
    (Computable.id : Computable (id : ℕ → ℕ)) (fun _ ↦ le_rfl)
    (computableInPolyTime_id ea)

/-- Transitivity of `ParameterizedReduction`. -/
theorem ParameterizedReduction.trans {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {paramA : α → ℕ}
    {eb : β → List βΓ} {paramB : β → ℕ}
    {ec : γ → List γΓ} {paramC : γ → ℕ}
    {LA : Set α} {LB : Set β} {LC : Set γ}
    (hAB : ParameterizedReduction ea paramA eb paramB LA LB)
    (hBC : ParameterizedReduction eb paramB ec paramC LB LC) :
    ParameterizedReduction ea paramA ec paramC LA LC := by
  rcases hAB with ⟨R₁, hiff₁, ⟨g₁, hg₁, hparam₁⟩, hfpt₁⟩
  rcases hBC with ⟨R₂, hiff₂, ⟨g₂, hg₂, hparam₂⟩, hfpt₂⟩
  let G : ℕ → ℕ := fun k ↦ cumSumBound g₂ (g₁ k)
  have hG : Computable G := (computable_cumSumBound hg₂).comp hg₁
  refine ⟨R₂ ∘ R₁, fun x ↦ (hiff₁ x).trans (hiff₂ (R₁ x)), ⟨G, hG, fun x ↦ ?_⟩,
    hfpt₁.comp hfpt₂ hg₁ hparam₁⟩
  exact (hparam₂ (R₁ x)).trans (le_cumSumBound g₂ (hparam₁ x))

/-- Downward closure of `IsFPT` under `ParameterizedReduction`: if `(ea, paramA, LA)` admits a
parameterized reduction to `(eb, paramB, LB)` and `(eb, paramB, LB)` is fixed-parameter tractable,
then `(ea, paramA, LA)` is fixed-parameter tractable. -/
theorem IsFPT.of_parameterizedReduction {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {paramA : α → ℕ}
    {eb : β → List βΓ} {paramB : β → ℕ}
    {LA : Set α} {LB : Set β}
    (hred : ParameterizedReduction ea paramA eb paramB LA LB)
    (hB : IsFPT eb paramB LB) :
    IsFPT ea paramA LA := by
  rcases hred with ⟨R, hiff, ⟨g, hg, hparam⟩, hfptR⟩
  rcases hB with ⟨d, hd, hfptD⟩
  exact ⟨d ∘ R, fun x ↦ (hiff x).trans (hd (R x)), hfptR.comp hfptD hg hparam⟩

/-- Target-size parameter $(G, k) \mapsto k$ for `IndependentSetInstance`. -/
def independentSetParam (I : IndependentSetInstance) : ℕ :=
  I.2

lemma independentSetParam_def (I : IndependentSetInstance) :
    independentSetParam I = I.2 := rfl

@[simp, grind =]
lemma independentSetParam_apply (G : SimpleGraph.FinGraph) (k : ℕ) :
    independentSetParam (G, k) = k := rfl

/-- **$\mathrm{W}[1]$-hardness** (`main.tex` lines 123--132, 144): a parameterized problem
`(eb, paramB, LB)` over a finite alphabet `βΓ` is $\mathrm{W}[1]$-hard if the canonical
$\mathrm{W}[1]$-complete `independentSetLanguage` parameterized by solution size
`independentSetParam` reduces to it via a `ParameterizedReduction`. -/
def IsW1Hard {β βΓ : Type} (eb : β → List βΓ) (paramB : β → ℕ) (LB : Set β) : Prop :=
  ParameterizedReduction encodeIndependentSet independentSetParam eb paramB
    independentSetLanguage LB

lemma isW1Hard_def {β βΓ : Type} (eb : β → List βΓ) (paramB : β → ℕ) (LB : Set β) :
    IsW1Hard eb paramB LB =
      ParameterizedReduction encodeIndependentSet independentSetParam eb paramB
        independentSetLanguage LB := rfl

@[simp, grind =]
lemma isW1Hard_iff {β βΓ : Type} {eb : β → List βΓ} {paramB : β → ℕ} {LB : Set β} :
    IsW1Hard eb paramB LB ↔
      ParameterizedReduction encodeIndependentSet independentSetParam eb paramB
        independentSetLanguage LB := Iff.rfl

/-- `independentSetLanguage` parameterized by the target solution size $k$ is $\mathrm{W}[1]$-hard
(`main.tex` line 144). -/
theorem independentSetLanguage_isW1Hard :
    IsW1Hard encodeIndependentSet independentSetParam independentSetLanguage :=
  ParameterizedReduction.refl encodeIndependentSet independentSetParam independentSetLanguage

/-- Upward transfer of $\mathrm{W}[1]$-hardness along parameterized reductions (`main.tex`
line 131: *"if $A$ is W[1]-hard and there exists a parameterized reduction to $B$, then $B$ is
also W[1]-hard"*). -/
theorem IsW1Hard.of_parameterizedReduction {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {paramA : α → ℕ}
    {eb : β → List βΓ} {paramB : β → ℕ}
    {LA : Set α} {LB : Set β}
    (hA : IsW1Hard ea paramA LA)
    (hred : ParameterizedReduction ea paramA eb paramB LA LB) :
    IsW1Hard eb paramB LB :=
  hA.trans hred

/-- Under the standard parameterized complexity hypothesis $\mathrm{FPT} \ne \mathrm{W}[1]$
(formalized as `¬ IsFPT encodeIndependentSet independentSetParam independentSetLanguage`), no
$\mathrm{W}[1]$-hard problem `(eb, paramB, LB)` is fixed-parameter tractable (`main.tex`
lines 54--55, 110--111, 123). -/
theorem IsW1Hard.not_isFPT {β βΓ : Type}
    {eb : β → List βΓ} {paramB : β → ℕ} {LB : Set β}
    (hW1 : IsW1Hard eb paramB LB)
    (hHyp : ¬ IsFPT encodeIndependentSet independentSetParam independentSetLanguage) :
    ¬ IsFPT eb paramB LB :=
  fun hFPT ↦ hHyp (IsFPT.of_parameterizedReduction hW1 hFPT)

end Papers.arxiv_2608_17818
