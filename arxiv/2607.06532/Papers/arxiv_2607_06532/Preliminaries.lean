module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolei Guo, Chenyu Zhou, Jianghao Lin,
   Dongdong Ge, "GraphBU: MILP Instance Generation with Graph-Native Block Units",
   arXiv:2607.06532 (v1), https://arxiv.org/abs/2607.06532v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.BlockAngular
public import PaperLib.Optimization.LinearProgramming.NormalEquations
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Preliminaries: MILP Instances, Bipartite Graphs, and Symmetric Interface Scores

This module formalizes the foundational definitions and basic properties from *GraphBU: MILP
Instance Generation with Graph-Native Block Units* (`arXiv:2607.06532v1`):

1. **Constraint senses (`ConstraintSense`)**:
   relational operators $\bowtie_i \in \{\le, =, \ge\}$ for linear constraints, their evaluation on
   real left- and right-hand sides, and sense flipping under multiplication by $-1$.
2. **Mixed-integer linear programming instances (`MILPInstance`)**:
   sparse constraint matrix $A \in \mathbb{R}^{C \times V}$, right-hand side vector $b$, constraint
   senses $\bowtie$, objective vector $c$, lower/upper variable bounds $l, u$, integer-constrained
   variable subset $I \subseteq V$, objective evaluation $c^\top x$, row satisfaction, bound and
   integrality satisfaction, feasibility, $\le$-normal form (`IsLeForm`), and matrix-transpose
   duality (`MILPInstance.transpose`).
3. **Weighted bipartite graph representation (`MILPInstance.bipartiteGraph`)**:
   the nonzero edge set $E = \{(c_i, v_j) \in C \times V : A_{ij} \ne 0\}$ (`edgeSet`,
   `edgeFinset`), the bipartite `SimpleGraph (C ⊕ V)` connecting constraint nodes and variable
   nodes across nonzero matrix entries, and constraint/variable neighborhoods
   $N(c_i), N(v_j)$ (`constraintNeighbors`, `variableNeighbors`).
4. **Symmetric interface detection scores (`constraintSpan`, `constraintEnt`, `constraintDeg`,
   `constraintScore`, and variable-side duals)**:
   given group labelings $g_C : C \to \mathcal{R}_C$ and $g_V : V \to \mathcal{R}_V$, the neighbor
   group probability distributions $p_i(r)$ and $q_j(r)$, group span, normalized Shannon entropy
   (with the convention $\mathrm{ent} = 0$ when $\mathrm{span} \le 1$), node degree, lexicographic
   ranking triple $(\mathrm{span}, \mathrm{ent}, \mathrm{deg}) \in \mathbb{N} \times_{\mathrm{lex}}
   \mathbb{R} \times_{\mathrm{lex}} \mathbb{N}$, transpose duality between constraint-side and
   variable-side scores, fundamental probability/entropy bounds, and concrete benchmark witnesses
   on `Fin 2`.

## Main declarations

- `Papers.arxiv_2607_06532.ConstraintSense`, `ConstraintSense.eval`, `ConstraintSense.flip`,
  `ConstraintSense.eval_flip_neg_iff`
- `Papers.arxiv_2607_06532.MILPInstance`, `MILPInstance.objective`, `MILPInstance.SatisfiesRow`,
  `MILPInstance.SatisfiesBounds`, `MILPInstance.SatisfiesIntegrality`,
  `MILPInstance.SatisfiesDomain`, `MILPInstance.IsFeasible`, `MILPInstance.IsLeForm`,
  `MILPInstance.isFeasible_of_isLeForm_iff`, `MILPInstance.transpose`
- `MILPInstance.edgeSet`, `MILPInstance.edgeFinset`, `MILPInstance.bipartiteAdj`,
  `MILPInstance.bipartiteGraph`, `MILPInstance.constraintNeighbors`,
  `MILPInstance.variableNeighbors`
- `MILPInstance.constraintDeg`, `MILPInstance.constraintGroupNeighbors`,
  `MILPInstance.constraintNeighborProb`, `MILPInstance.constraintActiveGroups`,
  `MILPInstance.constraintSpan`, `MILPInstance.constraintEnt`, `MILPInstance.constraintScore`
- `MILPInstance.variableDeg`, `MILPInstance.variableGroupNeighbors`,
  `MILPInstance.variableNeighborProb`, `MILPInstance.variableActiveGroups`,
  `MILPInstance.variableSpan`, `MILPInstance.variableEnt`, `MILPInstance.variableScore`
- `MILPInstance.mem_constraintActiveGroups_iff_pos`,
  `MILPInstance.sum_constraintNeighborProb_eq_one`,
  `MILPInstance.constraintSpan_le_constraintDeg`,
  `MILPInstance.constraintEnt_nonneg`,
  `Papers.arxiv_2607_06532.benchmarkMILP_scores_fin_two`

## Source correspondence

- Section 3 (`sections/preliminaries.tex`, lines 1–26, Eq. (1)
  `\label{eq:milp}`) and Appendix A.1 (`sections/appendix.tex`, lines 18–38):
  `ConstraintSense`, `MILPInstance`, `MILPInstance.IsFeasible`, `MILPInstance.edgeSet`,
  `MILPInstance.bipartiteGraph`, `MILPInstance.constraintNeighbors`,
  `MILPInstance.variableNeighbors`.
- Section 4.2 paragraph "Interface detection" (`sections/method.tex`, lines 32–59, Eqs. (4)–(8))
  and Appendix A.2–A.3 (`sections/appendix.tex`, lines 40–80, Eqs. (21)–(24)):
  `MILPInstance.constraintNeighborProb`, `MILPInstance.constraintSpan`,
  `MILPInstance.constraintEnt`, `MILPInstance.constraintDeg`, `MILPInstance.constraintScore`,
  and symmetric variable-side definitions and lemmas.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06532

open Matrix

/-! ### 1. Constraint Senses -/

/-- Relational sense $\bowtie_i \in \{\le, =, \ge\}$ of a linear constraint row in a MILP
instance. -/
inductive ConstraintSense : Type
  | le : ConstraintSense
  | eq : ConstraintSense
  | ge : ConstraintSense
  deriving DecidableEq, Repr, Inhabited

namespace ConstraintSense

/-- Evaluates a constraint sense `s` on real left-hand side `lhs` and right-hand side `rhs`. -/
def eval (s : ConstraintSense) (lhs rhs : ℝ) : Prop :=
  match s with
  | .le => lhs ≤ rhs
  | .eq => lhs = rhs
  | .ge => rhs ≤ lhs

theorem eval_def (s : ConstraintSense) (lhs rhs : ℝ) :
    s.eval lhs rhs =
      match s with
      | .le => lhs ≤ rhs
      | .eq => lhs = rhs
      | .ge => rhs ≤ lhs := rfl

@[simp, grind =]
theorem eval_le (lhs rhs : ℝ) : ConstraintSense.le.eval lhs rhs ↔ lhs ≤ rhs := Iff.rfl

@[simp, grind =]
theorem eval_eq (lhs rhs : ℝ) : ConstraintSense.eq.eval lhs rhs ↔ lhs = rhs := Iff.rfl

@[simp, grind =]
theorem eval_ge (lhs rhs : ℝ) : ConstraintSense.ge.eval lhs rhs ↔ rhs ≤ lhs := Iff.rfl

/-- Reverses the direction of an inequality constraint sense (`le ↔ ge`, `eq ↦ eq`), corresponding
to multiplying a constraint row by `-1`. -/
def flip : ConstraintSense → ConstraintSense
  | .le => .ge
  | .eq => .eq
  | .ge => .le

theorem flip_def (s : ConstraintSense) :
    s.flip =
      match s with
      | .le => .ge
      | .eq => .eq
      | .ge => .le := rfl

@[simp, grind =]
theorem flip_le : ConstraintSense.le.flip = .ge := rfl

@[simp, grind =]
theorem flip_eq : ConstraintSense.eq.flip = .eq := rfl

@[simp, grind =]
theorem flip_ge : ConstraintSense.ge.flip = .le := rfl

@[simp, grind =]
theorem flip_flip (s : ConstraintSense) : s.flip.flip = s := by
  cases s <;> rfl

/-- Multiplying both sides of a constraint by `-1` and flipping its sense preserves satisfaction. -/
@[simp, grind =]
theorem eval_flip_neg_iff (s : ConstraintSense) (lhs rhs : ℝ) :
    s.flip.eval (-lhs) (-rhs) ↔ s.eval lhs rhs := by
  cases s
  · simp [neg_le_neg_iff]
  · simp [neg_inj]
  · simp [neg_le_neg_iff]

end ConstraintSense

/-! ### 2. Mixed-Integer Linear Programming (MILP) Instances -/

/-- A mixed-integer linear programming (MILP) instance over constraint index type `C` and variable
index type `V`:
$$\min_x c^\top x \quad \mathrm{s.t.} \quad (A x)_i \bowtie_i b_i \; (\forall i \in C), \quad
l \le x \le u, \quad x_j \in \mathbb{Z} \; (\forall j \in I).$$ -/
@[ext]
structure MILPInstance (C V : Type*) where
  /-- Sparse linear constraint coefficient matrix $A \in \mathbb{R}^{C \times V}$. -/
  A : Matrix C V ℝ
  /-- Constraint right-hand side vector $b \in \mathbb{R}^C$. -/
  b : C → ℝ
  /-- Constraint relational senses $\bowtie_i \in \{\le, =, \ge\}$ for each $i \in C$. -/
  sense : C → ConstraintSense
  /-- Linear objective coefficient vector $c \in \mathbb{R}^V$. -/
  c : V → ℝ
  /-- Variable lower bound vector $l \in \mathbb{R}^V$. -/
  l : V → ℝ
  /-- Variable upper bound vector $u \in \mathbb{R}^V$. -/
  u : V → ℝ
  /-- Subset $I \subseteq V$ of variables required to take integer values. -/
  intVars : Set V

namespace MILPInstance

variable {C V : Type*}

/-- Linear objective value $c^\top x$ of a candidate assignment $x : V \to \mathbb{R}$. -/
def objective [Fintype V] (P : MILPInstance C V) (x : V → ℝ) : ℝ :=
  P.c ⬝ᵥ x

theorem objective_def [Fintype V] (P : MILPInstance C V) (x : V → ℝ) :
    P.objective x = P.c ⬝ᵥ x := rfl

@[simp, grind =]
theorem objective_apply [Fintype V] (P : MILPInstance C V) (x : V → ℝ) :
    P.objective x = P.c ⬝ᵥ x := rfl

/-- Candidate vector $x : V \to \mathbb{R}$ satisfies linear constraint row $i \in C$:
$(A x)_i \bowtie_i b_i$. -/
def SatisfiesRow [Fintype V] (P : MILPInstance C V) (x : V → ℝ) (i : C) : Prop :=
  (P.sense i).eval ((P.A *ᵥ x) i) (P.b i)

theorem satisfiesRow_def [Fintype V] (P : MILPInstance C V) (x : V → ℝ) (i : C) :
    P.SatisfiesRow x i = (P.sense i).eval ((P.A *ᵥ x) i) (P.b i) := rfl

@[simp, grind =]
theorem satisfiesRow_iff [Fintype V] (P : MILPInstance C V) (x : V → ℝ) (i : C) :
    P.SatisfiesRow x i ↔ (P.sense i).eval ((P.A *ᵥ x) i) (P.b i) := Iff.rfl

/-- Candidate vector $x : V \to \mathbb{R}$ satisfies all box bounds $l_j \le x_j \le u_j$. -/
def SatisfiesBounds (P : MILPInstance C V) (x : V → ℝ) : Prop :=
  ∀ j : V, P.l j ≤ x j ∧ x j ≤ P.u j

theorem satisfiesBounds_def (P : MILPInstance C V) (x : V → ℝ) :
    P.SatisfiesBounds x = (∀ j : V, P.l j ≤ x j ∧ x j ≤ P.u j) := rfl

@[simp, grind =]
theorem satisfiesBounds_iff (P : MILPInstance C V) (x : V → ℝ) :
    P.SatisfiesBounds x ↔ ∀ j : V, P.l j ≤ x j ∧ x j ≤ P.u j := Iff.rfl

/-- Candidate vector $x : V \to \mathbb{R}$ satisfies the integrality restrictions
$x_j \in \mathbb{Z}$ for all $j \in I$. -/
def SatisfiesIntegrality (P : MILPInstance C V) (x : V → ℝ) : Prop :=
  ∀ j ∈ P.intVars, ∃ z : ℤ, x j = (z : ℝ)

theorem satisfiesIntegrality_def (P : MILPInstance C V) (x : V → ℝ) :
    P.SatisfiesIntegrality x = (∀ j ∈ P.intVars, ∃ z : ℤ, x j = (z : ℝ)) := rfl

@[simp, grind =]
theorem satisfiesIntegrality_iff (P : MILPInstance C V) (x : V → ℝ) :
    P.SatisfiesIntegrality x ↔ ∀ j ∈ P.intVars, ∃ z : ℤ, x j = (z : ℝ) := Iff.rfl

/-- Candidate vector $x : V \to \mathbb{R}$ satisfies all variable domain constraints (both box
bounds and integrality restrictions). -/
def SatisfiesDomain (P : MILPInstance C V) (x : V → ℝ) : Prop :=
  P.SatisfiesBounds x ∧ P.SatisfiesIntegrality x

theorem satisfiesDomain_def (P : MILPInstance C V) (x : V → ℝ) :
    P.SatisfiesDomain x = (P.SatisfiesBounds x ∧ P.SatisfiesIntegrality x) := rfl

@[simp, grind =]
theorem satisfiesDomain_iff (P : MILPInstance C V) (x : V → ℝ) :
    P.SatisfiesDomain x ↔ P.SatisfiesBounds x ∧ P.SatisfiesIntegrality x := Iff.rfl

/-- Candidate vector $x : V \to \mathbb{R}$ is feasible for the MILP instance `P` if it satisfies
every constraint row, all variable bounds, and all integrality restrictions. -/
def IsFeasible [Fintype V] (P : MILPInstance C V) (x : V → ℝ) : Prop :=
  (∀ i : C, P.SatisfiesRow x i) ∧ P.SatisfiesBounds x ∧ P.SatisfiesIntegrality x

theorem isFeasible_def [Fintype V] (P : MILPInstance C V) (x : V → ℝ) :
    P.IsFeasible x =
      ((∀ i : C, P.SatisfiesRow x i) ∧ P.SatisfiesBounds x ∧ P.SatisfiesIntegrality x) := rfl

@[simp, grind =]
theorem isFeasible_iff [Fintype V] (P : MILPInstance C V) (x : V → ℝ) :
    P.IsFeasible x ↔
      (∀ i : C, P.SatisfiesRow x i) ∧ P.SatisfiesBounds x ∧ P.SatisfiesIntegrality x := Iff.rfl

/-- A MILP instance is in $\le$-inequality form if every constraint row has sense
`ConstraintSense.le`. -/
def IsLeForm (P : MILPInstance C V) : Prop :=
  ∀ i : C, P.sense i = ConstraintSense.le

theorem isLeForm_def (P : MILPInstance C V) :
    P.IsLeForm = (∀ i : C, P.sense i = ConstraintSense.le) := rfl

@[simp, grind =]
theorem isLeForm_iff (P : MILPInstance C V) :
    P.IsLeForm ↔ ∀ i : C, P.sense i = ConstraintSense.le := Iff.rfl

/-- When `P` is in $\le$-form, row satisfaction at $i \in C$ reduces to $(A x)_i \le b_i$. -/
theorem satisfiesRow_of_isLeForm_iff [Fintype V] {P : MILPInstance C V} (h : P.IsLeForm)
    (x : V → ℝ) (i : C) :
    P.SatisfiesRow x i ↔ (P.A *ᵥ x) i ≤ P.b i := by
  rw [satisfiesRow_iff, h i, ConstraintSense.eval_le]

/-- When `P` is in $\le$-form, feasibility reduces to $A x \le b$ together with box bounds and
integrality. -/
theorem isFeasible_of_isLeForm_iff [Fintype V] {P : MILPInstance C V} (h : P.IsLeForm)
    (x : V → ℝ) :
    P.IsFeasible x ↔ P.A *ᵥ x ≤ P.b ∧ P.SatisfiesBounds x ∧ P.SatisfiesIntegrality x := by
  rw [isFeasible_iff, Pi.le_def]
  simp_rw [satisfiesRow_of_isLeForm_iff h]

/-- Structural transpose of a MILP instance swapping constraint rows `C` and variable columns `V`
by transposing the coefficient matrix $A$. Used to express the symmetry between constraint-side
and variable-side coupling scores. -/
def transpose (P : MILPInstance C V) : MILPInstance V C where
  A := P.Aᵀ
  b := P.c
  sense := fun _ ↦ ConstraintSense.le
  c := P.b
  l := fun _ ↦ 0
  u := fun _ ↦ 0
  intVars := ∅

@[simp, grind =]
theorem transpose_A (P : MILPInstance C V) : P.transpose.A = P.Aᵀ := rfl

/-! ### 3. Weighted Bipartite Graph Representation -/

/-- Set of nonzero constraint-variable edges $E = \{(c_i, v_j) \in C \times V : A_{ij} \ne 0\}$ of
a MILP instance. -/
def edgeSet (P : MILPInstance C V) : Set (C × V) :=
  {p | P.A p.1 p.2 ≠ 0}

theorem edgeSet_def (P : MILPInstance C V) :
    P.edgeSet = {p : C × V | P.A p.1 p.2 ≠ 0} := rfl

@[simp, grind =]
theorem mem_edgeSet_iff (P : MILPInstance C V) (p : C × V) :
    p ∈ P.edgeSet ↔ P.A p.1 p.2 ≠ 0 := Iff.rfl

/-- The bipartite edge set of `P` coincides with `P.A.supportPattern`. -/
theorem edgeSet_eq_supportPattern (P : MILPInstance C V) :
    P.edgeSet = P.A.supportPattern := rfl

/-- Finite set of nonzero constraint-variable edges $E \subseteq C \times V$ when `C` and `V` are
finite. -/
noncomputable def edgeFinset [Fintype C] [Fintype V] (P : MILPInstance C V) : Finset (C × V) := by
  classical
  exact Finset.univ.filter fun p ↦ P.A p.1 p.2 ≠ 0

theorem edgeFinset_def [Fintype C] [Fintype V] (P : MILPInstance C V) :
    P.edgeFinset = by classical exact Finset.univ.filter fun p ↦ P.A p.1 p.2 ≠ 0 := rfl

@[simp, grind =]
theorem mem_edgeFinset_iff [Fintype C] [Fintype V] (P : MILPInstance C V) (p : C × V) :
    p ∈ P.edgeFinset ↔ P.A p.1 p.2 ≠ 0 := by
  classical
  simp [edgeFinset_def]

@[simp]
theorem coe_edgeFinset [Fintype C] [Fintype V] (P : MILPInstance C V) :
    (P.edgeFinset : Set (C × V)) = P.edgeSet := by
  ext p
  simp

/-- Symmetric bipartite adjacency relation on $C \oplus V$: a constraint node `Sum.inl i` and a
variable node `Sum.inr j` are adjacent if and only if $A_{ij} \ne 0$, with no edges inside `C` or
inside `V`. -/
def bipartiteAdj (P : MILPInstance C V) : C ⊕ V → C ⊕ V → Prop
  | Sum.inl i, Sum.inr j => P.A i j ≠ 0
  | Sum.inr j, Sum.inl i => P.A i j ≠ 0
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

/-- The bipartite `SimpleGraph (C ⊕ V)` of a MILP instance `P`. -/
def bipartiteGraph (P : MILPInstance C V) : SimpleGraph (C ⊕ V) where
  Adj := P.bipartiteAdj
  symm := ⟨fun u v huv ↦ by cases u <;> cases v <;> exact huv⟩
  loopless := ⟨fun u hu ↦ by cases u <;> exact hu⟩

@[simp, grind =]
theorem bipartiteGraph_adj_inl_inr (P : MILPInstance C V) (i : C) (j : V) :
    P.bipartiteGraph.Adj (Sum.inl i) (Sum.inr j) ↔ P.A i j ≠ 0 := Iff.rfl

@[simp, grind =]
theorem bipartiteGraph_adj_inr_inl (P : MILPInstance C V) (j : V) (i : C) :
    P.bipartiteGraph.Adj (Sum.inr j) (Sum.inl i) ↔ P.A i j ≠ 0 := Iff.rfl

@[simp]
theorem not_bipartiteGraph_adj_inl_inl (P : MILPInstance C V) (i₁ i₂ : C) :
    ¬ P.bipartiteGraph.Adj (Sum.inl i₁) (Sum.inl i₂) := fun h ↦ h

@[simp]
theorem not_bipartiteGraph_adj_inr_inr (P : MILPInstance C V) (j₁ j₂ : V) :
    ¬ P.bipartiteGraph.Adj (Sum.inr j₁) (Sum.inr j₂) := fun h ↦ h

/-- Neighboring variables $N(c_i) = \{v_j \in V : A_{ij} \ne 0\}$ of constraint $c_i$. -/
noncomputable def constraintNeighbors [Fintype V] (P : MILPInstance C V) (i : C) : Finset V := by
  classical
  exact Finset.univ.filter fun j ↦ P.A i j ≠ 0

theorem constraintNeighbors_def [Fintype V] (P : MILPInstance C V) (i : C) :
    P.constraintNeighbors i = by classical exact Finset.univ.filter fun j ↦ P.A i j ≠ 0 := rfl

@[simp, grind =]
theorem mem_constraintNeighbors_iff [Fintype V] (P : MILPInstance C V) (i : C) (j : V) :
    j ∈ P.constraintNeighbors i ↔ P.A i j ≠ 0 := by
  classical
  simp [constraintNeighbors_def]

/-- Coercion of `P.constraintNeighbors i` to `Set V` equals `P.A.rowSupport i`. -/
theorem coe_constraintNeighbors_eq_rowSupport [Fintype V] (P : MILPInstance C V) (i : C) :
    (P.constraintNeighbors i : Set V) = P.A.rowSupport i := by
  ext j
  simp

/-- Neighboring constraints $N(v_j) = \{c_i \in C : A_{ij} \ne 0\}$ of variable $v_j$. -/
noncomputable def variableNeighbors [Fintype C] (P : MILPInstance C V) (j : V) : Finset C := by
  classical
  exact Finset.univ.filter fun i ↦ P.A i j ≠ 0

theorem variableNeighbors_def [Fintype C] (P : MILPInstance C V) (j : V) :
    P.variableNeighbors j = by classical exact Finset.univ.filter fun i ↦ P.A i j ≠ 0 := rfl

@[simp, grind =]
theorem mem_variableNeighbors_iff [Fintype C] (P : MILPInstance C V) (j : V) (i : C) :
    i ∈ P.variableNeighbors j ↔ P.A i j ≠ 0 := by
  classical
  simp [variableNeighbors_def]

/-- Coercion of `P.variableNeighbors j` to `Set C` equals `P.A.colSupport j`. -/
theorem coe_variableNeighbors_eq_colSupport [Fintype C] (P : MILPInstance C V) (j : V) :
    (P.variableNeighbors j : Set C) = P.A.colSupport j := by
  ext i
  simp

@[simp, grind =]
theorem constraintNeighbors_transpose [Fintype C] (P : MILPInstance C V) (j : V) :
    P.transpose.constraintNeighbors j = P.variableNeighbors j := by
  ext i
  simp

@[simp, grind =]
theorem variableNeighbors_transpose [Fintype V] (P : MILPInstance C V) (i : C) :
    P.transpose.variableNeighbors i = P.constraintNeighbors i := by
  ext j
  simp

/-! ### 4. Interface Detection Scores: Neighbor Distribution, Span, Entropy, and Degree -/

variable {RV RC : Type*}

/-- Degree $\mathrm{deg}(c_i) = |N(c_i)|$ of constraint node $c_i$ in the MILP bipartite graph. -/
noncomputable def constraintDeg [Fintype V] (P : MILPInstance C V) (i : C) : ℕ :=
  (P.constraintNeighbors i).card

theorem constraintDeg_def [Fintype V] (P : MILPInstance C V) (i : C) :
    P.constraintDeg i = (P.constraintNeighbors i).card := rfl

/-- The constraint degree $\mathrm{deg}(c_i)$ coincides with the matrix row nonzero count
`P.A.rowNnz i`. -/
theorem constraintDeg_eq_rowNnz [Fintype V] (P : MILPInstance C V) (i : C) :
    P.constraintDeg i = P.A.rowNnz i := by
  rw [Matrix.rowNnz_def, ← coe_constraintNeighbors_eq_rowSupport, Set.ncard_coe_finset,
    constraintDeg_def]

/-- Neighbors of constraint $c_i$ belonging to variable group $r \in \mathcal{R}_V$ under grouping
$g_V : V \to \mathcal{R}_V$: $\{v_j \in N(c_i) : g_V(v_j) = r\}$. -/
noncomputable def constraintGroupNeighbors [Fintype V] (P : MILPInstance C V) (gV : V → RV)
    (i : C) (r : RV) : Finset V := by
  classical
  exact (P.constraintNeighbors i).filter fun v ↦ gV v = r

theorem constraintGroupNeighbors_def [Fintype V] (P : MILPInstance C V) (gV : V → RV)
    (i : C) (r : RV) :
    P.constraintGroupNeighbors gV i r =
      by classical exact (P.constraintNeighbors i).filter fun v ↦ gV v = r := rfl

@[simp, grind =]
theorem mem_constraintGroupNeighbors_iff [Fintype V] (P : MILPInstance C V) (gV : V → RV)
    (i : C) (r : RV) (v : V) :
    v ∈ P.constraintGroupNeighbors gV i r ↔ P.A i v ≠ 0 ∧ gV v = r := by
  classical
  simp [constraintGroupNeighbors_def]

/-- Empirical neighbor distribution of constraint $c_i$ over variable groups $r \in \mathcal{R}_V$:
$$p_i(r) = \frac{|\{v_j \in N(c_i) : g_V(v_j) = r\}|}{|N(c_i)|}.$$ -/
noncomputable def constraintNeighborProb [Fintype V] (P : MILPInstance C V) (gV : V → RV)
    (i : C) (r : RV) : ℝ :=
  ((P.constraintGroupNeighbors gV i r).card : ℝ) / (P.constraintDeg i : ℝ)

theorem constraintNeighborProb_def [Fintype V] (P : MILPInstance C V) (gV : V → RV)
    (i : C) (r : RV) :
    P.constraintNeighborProb gV i r =
      ((P.constraintGroupNeighbors gV i r).card : ℝ) / (P.constraintDeg i : ℝ) := rfl

/-- Finite set of active variable groups touched by constraint $c_i$ under
$g_V : V \to \mathcal{R}_V$, defined as the image
$g_V(N(c_i)) = \{r \in \mathcal{R}_V : p_i(r) > 0\}$. -/
noncomputable def constraintActiveGroups [Fintype V] (P : MILPInstance C V) (gV : V → RV)
    (i : C) : Finset RV := by
  classical
  exact (P.constraintNeighbors i).image gV

theorem constraintActiveGroups_def [Fintype V] (P : MILPInstance C V) (gV : V → RV) (i : C) :
    P.constraintActiveGroups gV i = by classical exact (P.constraintNeighbors i).image gV := rfl

@[simp, grind =]
theorem mem_constraintActiveGroups_iff [Fintype V] (P : MILPInstance C V) (gV : V → RV)
    (i : C) (r : RV) :
    r ∈ P.constraintActiveGroups gV i ↔ ∃ v : V, P.A i v ≠ 0 ∧ gV v = r := by
  classical
  simp [constraintActiveGroups_def]

/-- Coercion of `P.constraintActiveGroups gV i` to `Set RV` equals
`LinearProgramming.rowBlockSpan P.A gV i`. -/
theorem coe_constraintActiveGroups_eq_rowBlockSpan [Fintype V] (P : MILPInstance C V)
    (gV : V → RV) (i : C) :
    (P.constraintActiveGroups gV i : Set RV) = LinearProgramming.rowBlockSpan P.A gV i := by
  ext r
  simp

/-- Group span $\mathrm{span}(c_i) = |\{r \in \mathcal{R}_V : p_i(r) > 0\}|$ of constraint $c_i$. -/
noncomputable def constraintSpan [Fintype V] (P : MILPInstance C V) (gV : V → RV) (i : C) : ℕ :=
  (P.constraintActiveGroups gV i).card

theorem constraintSpan_def [Fintype V] (P : MILPInstance C V) (gV : V → RV) (i : C) :
    P.constraintSpan gV i = (P.constraintActiveGroups gV i).card := rfl

/-- Normalized group-distribution entropy of constraint $c_i$:
$$\mathrm{ent}(c_i) = -\frac{1}{\log \mathrm{span}(c_i)}
\sum_{r : p_i(r) > 0} p_i(r) \log p_i(r)$$
when $\mathrm{span}(c_i) > 1$, and $\mathrm{ent}(c_i) = 0$ when $\mathrm{span}(c_i) \le 1$. -/
noncomputable def constraintEnt [Fintype V] (P : MILPInstance C V) (gV : V → RV) (i : C) : ℝ :=
  if P.constraintSpan gV i ≤ 1 then 0
  else
    -(1 / Real.log (P.constraintSpan gV i : ℝ)) *
      ∑ r ∈ P.constraintActiveGroups gV i,
        P.constraintNeighborProb gV i r * Real.log (P.constraintNeighborProb gV i r)

theorem constraintEnt_def [Fintype V] (P : MILPInstance C V) (gV : V → RV) (i : C) :
    P.constraintEnt gV i =
      if P.constraintSpan gV i ≤ 1 then 0
      else
        -(1 / Real.log (P.constraintSpan gV i : ℝ)) *
          ∑ r ∈ P.constraintActiveGroups gV i,
            P.constraintNeighborProb gV i r * Real.log (P.constraintNeighborProb gV i r) := rfl

/-- Lexicographic interface ranking score
$(\mathrm{span}(c_i), \mathrm{ent}(c_i), \mathrm{deg}(c_i))$ of constraint $c_i$ in
$\mathbb{N} \times_{\mathrm{lex}} \mathbb{R} \times_{\mathrm{lex}} \mathbb{N}$. -/
noncomputable def constraintScore [Fintype V] (P : MILPInstance C V) (gV : V → RV)
    (i : C) : ℕ ×ₗ ℝ ×ₗ ℕ :=
  toLex (P.constraintSpan gV i, toLex (P.constraintEnt gV i, P.constraintDeg i))

theorem constraintScore_def [Fintype V] (P : MILPInstance C V) (gV : V → RV) (i : C) :
    P.constraintScore gV i =
      toLex (P.constraintSpan gV i, toLex (P.constraintEnt gV i, P.constraintDeg i)) := rfl

/-! ### 5. Symmetric Variable-Side Coupling Scores and Transpose Duality -/

/-- Degree $\mathrm{deg}(v_j) = |N(v_j)|$ of variable node $v_j$ in the MILP bipartite graph. -/
noncomputable def variableDeg [Fintype C] (P : MILPInstance C V) (j : V) : ℕ :=
  (P.variableNeighbors j).card

theorem variableDeg_def [Fintype C] (P : MILPInstance C V) (j : V) :
    P.variableDeg j = (P.variableNeighbors j).card := rfl

/-- The variable degree $\mathrm{deg}(v_j)$ coincides with the matrix column nonzero count
`P.A.colNnz j`. -/
theorem variableDeg_eq_colNnz [Fintype C] (P : MILPInstance C V) (j : V) :
    P.variableDeg j = P.A.colNnz j := by
  rw [Matrix.colNnz_def, ← coe_variableNeighbors_eq_colSupport, Set.ncard_coe_finset,
    variableDeg_def]

/-- Neighbors of variable $v_j$ belonging to constraint group $r \in \mathcal{R}_C$ under grouping
$g_C : C \to \mathcal{R}_C$: $\{c_i \in N(v_j) : g_C(c_i) = r\}$. -/
noncomputable def variableGroupNeighbors [Fintype C] (P : MILPInstance C V) (gC : C → RC)
    (j : V) (r : RC) : Finset C := by
  classical
  exact (P.variableNeighbors j).filter fun c ↦ gC c = r

theorem variableGroupNeighbors_def [Fintype C] (P : MILPInstance C V) (gC : C → RC)
    (j : V) (r : RC) :
    P.variableGroupNeighbors gC j r =
      by classical exact (P.variableNeighbors j).filter fun c ↦ gC c = r := rfl

@[simp, grind =]
theorem mem_variableGroupNeighbors_iff [Fintype C] (P : MILPInstance C V) (gC : C → RC)
    (j : V) (r : RC) (c : C) :
    c ∈ P.variableGroupNeighbors gC j r ↔ P.A c j ≠ 0 ∧ gC c = r := by
  classical
  simp [variableGroupNeighbors_def]

/-- Empirical neighbor distribution of variable $v_j$ over constraint groups $r \in \mathcal{R}_C$:
$$q_j(r) = \frac{|\{c_i \in N(v_j) : g_C(c_i) = r\}|}{|N(v_j)|}.$$ -/
noncomputable def variableNeighborProb [Fintype C] (P : MILPInstance C V) (gC : C → RC)
    (j : V) (r : RC) : ℝ :=
  ((P.variableGroupNeighbors gC j r).card : ℝ) / (P.variableDeg j : ℝ)

theorem variableNeighborProb_def [Fintype C] (P : MILPInstance C V) (gC : C → RC)
    (j : V) (r : RC) :
    P.variableNeighborProb gC j r =
      ((P.variableGroupNeighbors gC j r).card : ℝ) / (P.variableDeg j : ℝ) := rfl

/-- Finite set of active constraint groups touched by variable $v_j$ under
$g_C : C \to \mathcal{R}_C$, defined as the image
$g_C(N(v_j)) = \{r \in \mathcal{R}_C : q_j(r) > 0\}$. -/
noncomputable def variableActiveGroups [Fintype C] (P : MILPInstance C V) (gC : C → RC)
    (j : V) : Finset RC := by
  classical
  exact (P.variableNeighbors j).image gC

theorem variableActiveGroups_def [Fintype C] (P : MILPInstance C V) (gC : C → RC) (j : V) :
    P.variableActiveGroups gC j = by classical exact (P.variableNeighbors j).image gC := rfl

@[simp, grind =]
theorem mem_variableActiveGroups_iff [Fintype C] (P : MILPInstance C V) (gC : C → RC)
    (j : V) (r : RC) :
    r ∈ P.variableActiveGroups gC j ↔ ∃ c : C, P.A c j ≠ 0 ∧ gC c = r := by
  classical
  simp [variableActiveGroups_def]

/-- Coercion of `P.variableActiveGroups gC j` to `Set RC` equals
`LinearProgramming.colBlockSpan P.A gC j`. -/
theorem coe_variableActiveGroups_eq_colBlockSpan [Fintype C] (P : MILPInstance C V)
    (gC : C → RC) (j : V) :
    (P.variableActiveGroups gC j : Set RC) = LinearProgramming.colBlockSpan P.A gC j := by
  ext r
  simp

/-- Group span $\mathrm{span}(v_j) = |\{r \in \mathcal{R}_C : q_j(r) > 0\}|$ of variable $v_j$. -/
noncomputable def variableSpan [Fintype C] (P : MILPInstance C V) (gC : C → RC) (j : V) : ℕ :=
  (P.variableActiveGroups gC j).card

theorem variableSpan_def [Fintype C] (P : MILPInstance C V) (gC : C → RC) (j : V) :
    P.variableSpan gC j = (P.variableActiveGroups gC j).card := rfl

/-- Normalized group-distribution entropy of variable $v_j$:
$$\mathrm{ent}(v_j) = -\frac{1}{\log \mathrm{span}(v_j)}
\sum_{r : q_j(r) > 0} q_j(r) \log q_j(r)$$
when $\mathrm{span}(v_j) > 1$, and $\mathrm{ent}(v_j) = 0$ when $\mathrm{span}(v_j) \le 1$. -/
noncomputable def variableEnt [Fintype C] (P : MILPInstance C V) (gC : C → RC) (j : V) : ℝ :=
  if P.variableSpan gC j ≤ 1 then 0
  else
    -(1 / Real.log (P.variableSpan gC j : ℝ)) *
      ∑ r ∈ P.variableActiveGroups gC j,
        P.variableNeighborProb gC j r * Real.log (P.variableNeighborProb gC j r)

theorem variableEnt_def [Fintype C] (P : MILPInstance C V) (gC : C → RC) (j : V) :
    P.variableEnt gC j =
      if P.variableSpan gC j ≤ 1 then 0
      else
        -(1 / Real.log (P.variableSpan gC j : ℝ)) *
          ∑ r ∈ P.variableActiveGroups gC j,
            P.variableNeighborProb gC j r * Real.log (P.variableNeighborProb gC j r) := rfl

/-- Lexicographic interface ranking score
$(\mathrm{span}(v_j), \mathrm{ent}(v_j), \mathrm{deg}(v_j))$ of variable $v_j$ in
$\mathbb{N} \times_{\mathrm{lex}} \mathbb{R} \times_{\mathrm{lex}} \mathbb{N}$. -/
noncomputable def variableScore [Fintype C] (P : MILPInstance C V) (gC : C → RC)
    (j : V) : ℕ ×ₗ ℝ ×ₗ ℕ :=
  toLex (P.variableSpan gC j, toLex (P.variableEnt gC j, P.variableDeg j))

theorem variableScore_def [Fintype C] (P : MILPInstance C V) (gC : C → RC) (j : V) :
    P.variableScore gC j =
      toLex (P.variableSpan gC j, toLex (P.variableEnt gC j, P.variableDeg j)) := rfl

/-- Variable degree equals constraint degree on the transposed MILP instance. -/
theorem variableDeg_eq_transpose_constraintDeg [Fintype C] (P : MILPInstance C V) (j : V) :
    P.variableDeg j = P.transpose.constraintDeg j := by
  simp [variableDeg_def, constraintDeg_def]

/-- Variable group neighborhood equals constraint group neighborhood on the transposed MILP
instance. -/
theorem variableGroupNeighbors_eq_transpose_constraintGroupNeighbors [Fintype C]
    (P : MILPInstance C V) (gC : C → RC) (j : V) (r : RC) :
    P.variableGroupNeighbors gC j r = P.transpose.constraintGroupNeighbors gC j r := by
  ext c
  simp

/-- Variable neighbor group probability $q_j(r)$ equals constraint neighbor group probability on
the transposed MILP instance. -/
theorem variableNeighborProb_eq_transpose_constraintNeighborProb [Fintype C]
    (P : MILPInstance C V) (gC : C → RC) (j : V) (r : RC) :
    P.variableNeighborProb gC j r = P.transpose.constraintNeighborProb gC j r := by
  simp [variableNeighborProb_def, constraintNeighborProb_def,
    variableGroupNeighbors_eq_transpose_constraintGroupNeighbors,
    variableDeg_eq_transpose_constraintDeg]

/-- Active constraint groups of variable $v_j$ equal active variable groups on the transposed MILP
instance. -/
theorem variableActiveGroups_eq_transpose_constraintActiveGroups [Fintype C]
    (P : MILPInstance C V) (gC : C → RC) (j : V) :
    P.variableActiveGroups gC j = P.transpose.constraintActiveGroups gC j := by
  ext r
  simp

/-- Variable span equals constraint span on the transposed MILP instance. -/
theorem variableSpan_eq_transpose_constraintSpan [Fintype C] (P : MILPInstance C V)
    (gC : C → RC) (j : V) :
    P.variableSpan gC j = P.transpose.constraintSpan gC j := by
  simp [variableSpan_def, constraintSpan_def,
    variableActiveGroups_eq_transpose_constraintActiveGroups]

/-- Variable normalized entropy equals constraint normalized entropy on the transposed MILP
instance. -/
theorem variableEnt_eq_transpose_constraintEnt [Fintype C] (P : MILPInstance C V)
    (gC : C → RC) (j : V) :
    P.variableEnt gC j = P.transpose.constraintEnt gC j := by
  simp only [variableEnt_def, constraintEnt_def, variableSpan_eq_transpose_constraintSpan,
    variableActiveGroups_eq_transpose_constraintActiveGroups,
    variableNeighborProb_eq_transpose_constraintNeighborProb]

/-- Variable lexicographic score equals constraint lexicographic score on the transposed MILP
instance. -/
theorem variableScore_eq_transpose_constraintScore [Fintype C] (P : MILPInstance C V)
    (gC : C → RC) (j : V) :
    P.variableScore gC j = P.transpose.constraintScore gC j := by
  simp only [variableScore_def, constraintScore_def, variableSpan_eq_transpose_constraintSpan,
    variableEnt_eq_transpose_constraintEnt, variableDeg_eq_transpose_constraintDeg]

/-! ### 6. Fundamental Properties of Neighbor Probabilities, Span, and Entropy -/

/-- A variable group $r \in \mathcal{R}_V$ belongs to `P.constraintActiveGroups gV i` if and only
if $p_i(r) > 0$. -/
theorem mem_constraintActiveGroups_iff_pos [Fintype V] (P : MILPInstance C V) (gV : V → RV)
    (i : C) (r : RV) :
    r ∈ P.constraintActiveGroups gV i ↔ 0 < P.constraintNeighborProb gV i r := by
  rw [mem_constraintActiveGroups_iff, constraintNeighborProb_def]
  constructor
  · rintro ⟨v, hv, hgv⟩
    have hv_grp : v ∈ P.constraintGroupNeighbors gV i r :=
      (mem_constraintGroupNeighbors_iff P gV i r v).mpr ⟨hv, hgv⟩
    have hv_nbr : v ∈ P.constraintNeighbors i :=
      (mem_constraintNeighbors_iff P i v).mpr hv
    have hnum : 0 < ((P.constraintGroupNeighbors gV i r).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, hv_grp⟩)
    have hden : 0 < (P.constraintDeg i : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, hv_nbr⟩)
    exact div_pos hnum hden
  · intro hpos
    have hnum_pos : 0 < (P.constraintGroupNeighbors gV i r).card := by
      by_contra hle
      have hzero : (P.constraintGroupNeighbors gV i r).card = 0 := Nat.le_zero.mp (not_lt.mp hle)
      simp [hzero] at hpos
    rcases Finset.card_pos.mp hnum_pos with ⟨v, hv⟩
    exact ⟨v, (mem_constraintGroupNeighbors_iff P gV i r v).mp hv⟩

/-- Each group neighbor probability $p_i(r)$ is nonnegative. -/
theorem constraintNeighborProb_nonneg [Fintype V] (P : MILPInstance C V) (gV : V → RV)
    (i : C) (r : RV) :
    0 ≤ P.constraintNeighborProb gV i r := by
  rw [constraintNeighborProb_def]
  positivity

/-- Each group neighbor probability $p_i(r)$ is at most $1$. -/
theorem constraintNeighborProb_le_one [Fintype V] (P : MILPInstance C V) (gV : V → RV)
    (i : C) (r : RV) :
    P.constraintNeighborProb gV i r ≤ 1 := by
  rw [constraintNeighborProb_def]
  have hsub : P.constraintGroupNeighbors gV i r ⊆ P.constraintNeighbors i := by
    intro v hv
    rw [mem_constraintGroupNeighbors_iff] at hv
    exact (mem_constraintNeighbors_iff P i v).mpr hv.1
  have hle : ((P.constraintGroupNeighbors gV i r).card : ℝ) ≤ (P.constraintDeg i : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact div_le_one_of_le₀ hle (Nat.cast_nonneg _)

/-- The group neighbor counts partition the total degree $\mathrm{deg}(c_i)$. -/
theorem sum_constraintGroupNeighbors_card [Fintype V] (P : MILPInstance C V) (gV : V → RV)
    (i : C) :
    ∑ r ∈ P.constraintActiveGroups gV i, (P.constraintGroupNeighbors gV i r).card =
      P.constraintDeg i := by
  classical
  simpa only [constraintActiveGroups_def, constraintGroupNeighbors_def, constraintDeg_def] using
    (Finset.card_eq_sum_card_image gV (P.constraintNeighbors i)).symm

/-- When $\mathrm{deg}(c_i) > 0$, the neighbor group distribution $p_i(r)$ sums to $1$ over all
active variable groups $r \in \mathrm{constraintActiveGroups}$. -/
theorem sum_constraintNeighborProb_eq_one [Fintype V] {P : MILPInstance C V} (gV : V → RV)
    {i : C} (hdeg : 0 < P.constraintDeg i) :
    ∑ r ∈ P.constraintActiveGroups gV i, P.constraintNeighborProb gV i r = 1 := by
  simp_rw [constraintNeighborProb_def, div_eq_mul_inv, ← Finset.sum_mul]
  have hsum :
      (∑ r ∈ P.constraintActiveGroups gV i, ((P.constraintGroupNeighbors gV i r).card : ℝ)) =
        (P.constraintDeg i : ℝ) := by
    exact_mod_cast sum_constraintGroupNeighbors_card P gV i
  rw [hsum, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hdeg.ne')]

/-- The group span $\mathrm{span}(c_i)$ is at most the degree $\mathrm{deg}(c_i)$. -/
theorem constraintSpan_le_constraintDeg [Fintype V] (P : MILPInstance C V) (gV : V → RV)
    (i : C) :
    P.constraintSpan gV i ≤ P.constraintDeg i := by
  classical
  simpa only [constraintSpan_def, constraintActiveGroups_def, constraintDeg_def] using
    Finset.card_image_le

/-- The group span $\mathrm{span}(c_i)$ vanishes if and only if $\mathrm{deg}(c_i) = 0$. -/
@[simp, grind =]
theorem constraintSpan_eq_zero_iff [Fintype V] (P : MILPInstance C V) (gV : V → RV) (i : C) :
    P.constraintSpan gV i = 0 ↔ P.constraintDeg i = 0 := by
  classical
  simp [constraintSpan_def, constraintActiveGroups_def, constraintDeg_def]

/-- When $\mathrm{span}(c_i) \le 1$, the normalized entropy $\mathrm{ent}(c_i)$ is $0$. -/
theorem constraintEnt_eq_zero_of_le_one [Fintype V] {P : MILPInstance C V} {gV : V → RV}
    {i : C} (h : P.constraintSpan gV i ≤ 1) :
    P.constraintEnt gV i = 0 := by
  rw [constraintEnt_def]
  split_ifs
  rfl

/-- The normalized entropy $\mathrm{ent}(c_i)$ is always nonnegative. -/
theorem constraintEnt_nonneg [Fintype V] (P : MILPInstance C V) (gV : V → RV) (i : C) :
    0 ≤ P.constraintEnt gV i := by
  rw [constraintEnt_def]
  split_ifs with hle
  · exact le_rfl
  · have hlt : (1 : ℝ) < (P.constraintSpan gV i : ℝ) := by
      exact_mod_cast not_le.mp hle
    have hlog_pos : 0 < Real.log (P.constraintSpan gV i : ℝ) := Real.log_pos hlt
    have hsum_nonpos :
        ∑ r ∈ P.constraintActiveGroups gV i,
          P.constraintNeighborProb gV i r * Real.log (P.constraintNeighborProb gV i r) ≤ 0 := by
      refine Finset.sum_nonpos fun r _ ↦ ?_
      have hprob_nonneg : 0 ≤ P.constraintNeighborProb gV i r :=
        P.constraintNeighborProb_nonneg gV i r
      have hprob_le : P.constraintNeighborProb gV i r ≤ 1 :=
        P.constraintNeighborProb_le_one gV i r
      exact mul_nonpos_of_nonneg_of_nonpos hprob_nonneg (Real.log_nonpos hprob_nonneg hprob_le)
    have hRewrite :
        -(1 / Real.log (P.constraintSpan gV i : ℝ)) *
          ∑ r ∈ P.constraintActiveGroups gV i,
            P.constraintNeighborProb gV i r * Real.log (P.constraintNeighborProb gV i r) =
        (1 / Real.log (P.constraintSpan gV i : ℝ)) *
          (-∑ r ∈ P.constraintActiveGroups gV i,
            P.constraintNeighborProb gV i r * Real.log (P.constraintNeighborProb gV i r)) := by
      ring
    rw [hRewrite]
    exact mul_nonneg (one_div_nonneg.mpr hlog_pos.le) (neg_nonneg.mpr hsum_nonpos)

/-- A constraint group $r \in \mathcal{R}_C$ belongs to `P.variableActiveGroups gC j` if and only
if $q_j(r) > 0$. -/
theorem mem_variableActiveGroups_iff_pos [Fintype C] (P : MILPInstance C V) (gC : C → RC)
    (j : V) (r : RC) :
    r ∈ P.variableActiveGroups gC j ↔ 0 < P.variableNeighborProb gC j r := by
  rw [variableActiveGroups_eq_transpose_constraintActiveGroups,
    variableNeighborProb_eq_transpose_constraintNeighborProb]
  exact P.transpose.mem_constraintActiveGroups_iff_pos gC j r

/-- Each variable neighbor group probability $q_j(r)$ is nonnegative. -/
theorem variableNeighborProb_nonneg [Fintype C] (P : MILPInstance C V) (gC : C → RC)
    (j : V) (r : RC) :
    0 ≤ P.variableNeighborProb gC j r := by
  rw [variableNeighborProb_eq_transpose_constraintNeighborProb]
  exact P.transpose.constraintNeighborProb_nonneg gC j r

/-- Each variable neighbor group probability $q_j(r)$ is at most $1$. -/
theorem variableNeighborProb_le_one [Fintype C] (P : MILPInstance C V) (gC : C → RC)
    (j : V) (r : RC) :
    P.variableNeighborProb gC j r ≤ 1 := by
  rw [variableNeighborProb_eq_transpose_constraintNeighborProb]
  exact P.transpose.constraintNeighborProb_le_one gC j r

/-- When $\mathrm{deg}(v_j) > 0$, the variable neighbor group distribution $q_j(r)$ sums to $1$
over all active constraint groups. -/
theorem sum_variableNeighborProb_eq_one [Fintype C] {P : MILPInstance C V} (gC : C → RC)
    {j : V} (hdeg : 0 < P.variableDeg j) :
    ∑ r ∈ P.variableActiveGroups gC j, P.variableNeighborProb gC j r = 1 := by
  rw [variableActiveGroups_eq_transpose_constraintActiveGroups]
  simp_rw [variableNeighborProb_eq_transpose_constraintNeighborProb]
  exact P.transpose.sum_constraintNeighborProb_eq_one gC
    (by rwa [← variableDeg_eq_transpose_constraintDeg])

/-- The variable group span $\mathrm{span}(v_j)$ is at most the degree $\mathrm{deg}(v_j)$. -/
theorem variableSpan_le_variableDeg [Fintype C] (P : MILPInstance C V) (gC : C → RC) (j : V) :
    P.variableSpan gC j ≤ P.variableDeg j := by
  rw [variableSpan_eq_transpose_constraintSpan, variableDeg_eq_transpose_constraintDeg]
  exact P.transpose.constraintSpan_le_constraintDeg gC j

/-- The variable group span $\mathrm{span}(v_j)$ vanishes if and only if $\mathrm{deg}(v_j) = 0$. -/
@[simp, grind =]
theorem variableSpan_eq_zero_iff [Fintype C] (P : MILPInstance C V) (gC : C → RC) (j : V) :
    P.variableSpan gC j = 0 ↔ P.variableDeg j = 0 := by
  rw [variableSpan_eq_transpose_constraintSpan, variableDeg_eq_transpose_constraintDeg]
  exact P.transpose.constraintSpan_eq_zero_iff gC j

/-- When $\mathrm{span}(v_j) \le 1$, the variable normalized entropy $\mathrm{ent}(v_j)$ is $0$. -/
theorem variableEnt_eq_zero_of_le_one [Fintype C] {P : MILPInstance C V} {gC : C → RC}
    {j : V} (h : P.variableSpan gC j ≤ 1) :
    P.variableEnt gC j = 0 := by
  rw [variableEnt_def]
  split_ifs
  rfl

/-- The variable normalized entropy $\mathrm{ent}(v_j)$ is always nonnegative. -/
theorem variableEnt_nonneg [Fintype C] (P : MILPInstance C V) (gC : C → RC) (j : V) :
    0 ≤ P.variableEnt gC j := by
  rw [variableEnt_eq_transpose_constraintEnt]
  exact P.transpose.constraintEnt_nonneg gC j

end MILPInstance

/-! ### 7. Concrete Benchmark Witnesses on `Fin 2` -/

/-- Concrete $2 \times 2$ benchmark MILP instance where row `0` is a local constraint touching only
variable `0` ($A_{0,0} = 1, A_{0,1} = 0$) and row `1` is a coupling master constraint touching
both variables `0` and `1` ($A_{1,0} = 1, A_{1,1} = 1$). -/
def benchmarkMILP : MILPInstance (Fin 2) (Fin 2) where
  A := !![1, 0; 1, 1]
  b := ![1, 2]
  sense := fun _ ↦ ConstraintSense.le
  c := ![1, 1]
  l := ![0, 0]
  u := ![1, 1]
  intVars := Set.univ

/-- Concrete verification on `benchmarkMILP` under the distinct variable group assignment
`id : Fin 2 → Fin 2`:
- the zero vector is feasible and `benchmarkMILP` is in $\le$-form;
- local constraint `0` has $\mathrm{span} = 1$, $\mathrm{ent} = 0$, and $\mathrm{deg} = 1$;
- coupling master constraint `1` has $\mathrm{span} = 2$, $\mathrm{ent} = 1$, $\mathrm{deg} = 2$,
  and strictly higher lexicographic `constraintScore` than constraint `0`. -/
theorem benchmarkMILP_scores_fin_two :
    benchmarkMILP.IsLeForm ∧
    benchmarkMILP.IsFeasible ![0, 0] ∧
    benchmarkMILP.constraintDeg 0 = 1 ∧
    benchmarkMILP.constraintSpan id 0 = 1 ∧
    benchmarkMILP.constraintEnt id 0 = 0 ∧
    benchmarkMILP.constraintDeg 1 = 2 ∧
    benchmarkMILP.constraintSpan id 1 = 2 ∧
    benchmarkMILP.constraintEnt id 1 = 1 ∧
    benchmarkMILP.constraintScore id 0 < benchmarkMILP.constraintScore id 1 := by
  have hle : benchmarkMILP.IsLeForm := fun _ ↦ rfl
  have hfeas : benchmarkMILP.IsFeasible ![0, 0] := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j _ ↦ ⟨0, by fin_cases j <;> simp⟩⟩
    · fin_cases i <;> simp [MILPInstance.SatisfiesRow, benchmarkMILP]
    · fin_cases j <;> simp [benchmarkMILP]
  have hnbr0 : benchmarkMILP.constraintNeighbors 0 = {0} := by
    ext j
    fin_cases j <;> simp [benchmarkMILP]
  have hnbr1 : benchmarkMILP.constraintNeighbors 1 = {0, 1} := by
    ext j
    fin_cases j <;> simp [benchmarkMILP]
  have hdeg0 : benchmarkMILP.constraintDeg 0 = 1 := by
    simp [MILPInstance.constraintDeg, hnbr0]
  have hact0 : benchmarkMILP.constraintActiveGroups id 0 = {0} := by
    ext r
    fin_cases r <;> simp [benchmarkMILP]
  have hspan0 : benchmarkMILP.constraintSpan id 0 = 1 := by
    simp [MILPInstance.constraintSpan, hact0]
  have hent0 : benchmarkMILP.constraintEnt id 0 = 0 :=
    benchmarkMILP.constraintEnt_eq_zero_of_le_one (by omega)
  have hdeg1 : benchmarkMILP.constraintDeg 1 = 2 := by
    simp [MILPInstance.constraintDeg, hnbr1]
  have hact1 : benchmarkMILP.constraintActiveGroups id 1 = {0, 1} := by
    ext r
    fin_cases r <;> simp [benchmarkMILP]
  have hspan1 : benchmarkMILP.constraintSpan id 1 = 2 := by
    simp [MILPInstance.constraintSpan, hact1]
  have hgrp10 : benchmarkMILP.constraintGroupNeighbors id 1 0 = {0} := by
    ext j
    fin_cases j <;> simp [benchmarkMILP]
  have hgrp11 : benchmarkMILP.constraintGroupNeighbors id 1 1 = {1} := by
    ext j
    fin_cases j <;> simp [benchmarkMILP]
  have hprob10 : benchmarkMILP.constraintNeighborProb id 1 0 = (2 : ℝ)⁻¹ := by
    simp [MILPInstance.constraintNeighborProb, hgrp10, hdeg1]
  have hprob11 : benchmarkMILP.constraintNeighborProb id 1 1 = (2 : ℝ)⁻¹ := by
    simp [MILPInstance.constraintNeighborProb, hgrp11, hdeg1]
  have hent1 : benchmarkMILP.constraintEnt id 1 = 1 := by
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hnotle : ¬ benchmarkMILP.constraintSpan id 1 ≤ 1 := by omega
    rw [MILPInstance.constraintEnt_def]
    split_ifs
    rw [hspan1, hact1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hprob10, hprob11,
      Real.log_inv]
    push_cast
    field_simp [hlog2]
    ring
  have hscore : benchmarkMILP.constraintScore id 0 < benchmarkMILP.constraintScore id 1 := by
    rw [MILPInstance.constraintScore_def, MILPInstance.constraintScore_def, hspan0, hspan1]
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by decide))
  exact ⟨hle, hfeas, hdeg0, hspan0, hent0, hdeg1, hspan1, hent1, hscore⟩

end Papers.arxiv_2607_06532
