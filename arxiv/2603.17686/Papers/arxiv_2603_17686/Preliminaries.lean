module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Gheorghe, Daniel Ioan, Cristian
   Flutur, Ionela Prodan, Florin Stoican, "On maximal positive invariant set computation for
   rank-deficient linear systems", arXiv:2603.17686 (v1), https://arxiv.org/abs/2603.17686.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IsLUB

/-!
# Preliminaries: Maximal Positively Invariant Sets, Polyhedra, and Constrained Zonotopes

This module formalizes Section 2 of `arXiv:2603.17686v1` using canonical
carriers from `PaperLib`:
- Discrete-time LTI open-loop dynamics (`\eqref{eq:dynamics_open_loop}`), static feedback
  closed-loop matrix $A_\circ = A + B K$ (`\eqref{eq:LTI_dynamics_closed}`), and bridges to
  `Matrix.controlTrajectory` and `Matrix.IsStabilizable`.
- Closed-loop admissible set $\overline{\mathcal{X}} = \mathcal{X} \cap \{x : K x \in \mathcal{U}\}$
  (`\eqref{eq:barx}`).
- Standard maximal positively invariant (MPI) backward reachability recurrence
  `\eqref{eq:mpi_rec_standard}`, finite-horizon intersection `\eqref{eq:mpi_rec_standard_2}`, and
  bridges to `Dynamics.robustPrecursorAutIter` and `Dynamics.IsPositiveInvariantSet`.
- Polyhedral half-space representations (`\eqref{eq:hrep}`, `\eqref{eq:mpi-recurrence-polyhedral}`)
  on `Matrix.halfspacePolyhedron`.
- Constrained zonotopes (`\eqref{eq:con_poly_zono}`), convexity, compactness, bridge from
  unconstrained zonotopes to `Convex.zonotope` and `Convex.IsPolytope`, intersection closure
  (`\eqref{eq:closedIntersection}`), closed-loop CZ representation (`\eqref{eq:x_constr_zon}`),
  and recursive CZ predecessor steps (`\eqref{eq:mpi_constr_zon}` and singular pullback form).

## Main declarations

- `Papers.arxiv_2603_17686.openLoopStep`: open-loop LTI step $x_{k+1} = A x_k + B u_k$.
- `Papers.arxiv_2603_17686.closedLoopMatrix`: closed-loop state matrix $A_\circ = A + B K$.
- `Papers.arxiv_2603_17686.closedLoopConstraintSet`: closed-loop admissible set
  $\overline{\mathcal{X}} = \mathcal{X} \cap \{x : K x \in \mathcal{U}\}$.
- `Papers.arxiv_2603_17686.mpiSeq`, `Papers.arxiv_2603_17686.mpiFiniteSet`,
  `Papers.arxiv_2603_17686.maximalPositivelyInvariantSet`: MPI recurrence, finite-horizon
  intersection, and infinite-horizon MPI set bridged to `Dynamics.IsPositiveInvariantSet`.
- `Papers.arxiv_2603_17686.closedLoopConstraintSet_polyhedral`,
  `Papers.arxiv_2603_17686.mpiFiniteSet_polyhedral`: polyhedral MPI formulas on
  `Matrix.halfspacePolyhedron`.
- `Papers.arxiv_2603_17686.constrainedZonotope`, `Papers.arxiv_2603_17686.zonotopeSet`,
  `Papers.arxiv_2603_17686.constrainedZonotope_inter`,
  `Papers.arxiv_2603_17686.closedLoopConstraintSet_zonotope`,
  `Papers.arxiv_2603_17686.mpiStep_constrainedZonotope`,
  `Papers.arxiv_2603_17686.mpiStep_constrainedZonotope_of_singular`: constrained zonotope API.

## Source correspondence

- `chapters/2_preliminaries.tex:5-36`: `\eqref{eq:dynamics_open_loop}`,
  `\eqref{eq:LTI_dynamics_closed}`, `\eqref{eq:barx}`, `\eqref{eq:mpi_rec_standard}`,
  `\eqref{eq:mpi_rec_standard_2}`.
- `chapters/2_preliminaries.tex:41-50`: `\eqref{eq:hrep}`, `\eqref{eq:mpi-recurrence-polyhedral}`.
- `chapters/2_preliminaries.tex:52-92`: `\eqref{eq:con_poly_zono}`,
  `\eqref{eq:closedIntersection}`, `\eqref{eq:x_constr_zon}`, `\eqref{eq:mpi_constr_zon}`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2603_17686

open Matrix Set

/-! ### Section 2.1: LTI dynamics and the standard MPI set recurrence -/

section Dynamics

variable {n m : Type*}

/-- Open-loop discrete-time linear time-invariant state update $x_{k+1} = A x_k + B u_k$
(`\eqref{eq:dynamics_open_loop}`). -/
def openLoopStep [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ)
    (u : m → ℝ) : n → ℝ :=
  A *ᵥ x + B *ᵥ u

lemma openLoopStep_def [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    openLoopStep A B = fun x u ↦ A *ᵥ x + B *ᵥ u := by rfl

@[simp]
lemma openLoopStep_apply [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    openLoopStep A B x u = A *ᵥ x + B *ᵥ u := by rfl

/-- Closed-loop state transition matrix $A_\circ := A + B K$ under static feedback $u_k = K x_k$. -/
def closedLoopMatrix [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) :
    Matrix n n ℝ :=
  A + B * K

lemma closedLoopMatrix_def [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) :
    closedLoopMatrix A B K = A + B * K := by rfl

@[simp]
lemma closedLoopMatrix_apply [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) (i j : n) :
    closedLoopMatrix A B K i j = (A + B * K) i j := by rfl

/-- Bridge between additive feedback stabilizability ($A_\circ = A + B K$ Schur stable) and
`Matrix.IsStabilizable A B` (which uses $A - B K'$). -/
theorem exists_isSchurStable_closedLoopMatrix_iff_isStabilizable [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (∃ K : Matrix m n ℝ, (closedLoopMatrix A B K).IsSchurStable) ↔
      Matrix.IsStabilizable A B := by
  rw [Matrix.isStabilizable_iff]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨-K, ?_⟩
    simpa [closedLoopMatrix_def, Matrix.mul_neg, sub_eq_add_neg] using hK
  · rintro ⟨K, hK⟩
    refine ⟨-K, ?_⟩
    simpa [closedLoopMatrix_def, Matrix.mul_neg, sub_eq_add_neg] using hK

/-- Closed-loop state update $x_{k+1} = A_\circ x_k$ (`\eqref{eq:LTI_dynamics_closed}`). -/
def closedLoopStep [Fintype n] (A₀ : Matrix n n ℝ) (x : n → ℝ) : n → ℝ :=
  A₀ *ᵥ x

lemma closedLoopStep_def [Fintype n] (A₀ : Matrix n n ℝ) :
    closedLoopStep A₀ = fun x ↦ A₀ *ᵥ x := by rfl

@[simp]
lemma closedLoopStep_apply [Fintype n] (A₀ : Matrix n n ℝ) (x : n → ℝ) :
    closedLoopStep A₀ x = A₀ *ᵥ x := by rfl

/-- Under the static feedback law $u_k = K x_k$, the open-loop dynamics
`\eqref{eq:dynamics_open_loop}` coincide with the closed-loop dynamics
`\eqref{eq:LTI_dynamics_closed}` with $A_\circ = A + B K$. -/
theorem closedLoopStep_eq_openLoopStep [Fintype n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (K : Matrix m n ℝ) (x : n → ℝ) :
    closedLoopStep (closedLoopMatrix A B K) x = openLoopStep A B x (K *ᵥ x) := by
  simp [closedLoopStep, closedLoopMatrix_def, openLoopStep, add_mulVec, mulVec_mulVec]

/-- Closed-loop state trajectory $x_k = A_\circ^k x_0$ starting from initial state $x_0$. -/
def closedLoopTraj [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    n → ℝ :=
  (A₀ ^ k) *ᵥ x₀

lemma closedLoopTraj_def [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ) (x₀ : n → ℝ) :
    closedLoopTraj A₀ x₀ = fun k ↦ (A₀ ^ k) *ᵥ x₀ := by rfl

@[simp]
lemma closedLoopTraj_apply [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ) (x₀ : n → ℝ)
    (k : ℕ) :
    closedLoopTraj A₀ x₀ k = (A₀ ^ k) *ᵥ x₀ := by rfl

lemma closedLoopTraj_zero [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ) (x₀ : n → ℝ) :
    closedLoopTraj A₀ x₀ 0 = x₀ := by
  simp [closedLoopTraj]

lemma closedLoopTraj_succ [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ) (x₀ : n → ℝ)
    (k : ℕ) :
    closedLoopTraj A₀ x₀ (k + 1) = A₀ *ᵥ closedLoopTraj A₀ x₀ k := by
  simp [closedLoopTraj, pow_succ', mulVec_mulVec]

lemma closedLoopTraj_add [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ) (x₀ : n → ℝ)
    (k l : ℕ) :
    closedLoopTraj A₀ x₀ (k + l) = (A₀ ^ k) *ᵥ closedLoopTraj A₀ x₀ l := by
  simp [closedLoopTraj, pow_add, mulVec_mulVec]

/-- The closed-loop trajectory under $A_\circ = A + B K$ equals the canonical
`Matrix.controlTrajectory` driven by the static state-feedback policy $u_k = K x_k$. -/
theorem closedLoopTraj_eq_controlTrajectory [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    closedLoopTraj (closedLoopMatrix A B K) x₀ k =
      Matrix.controlTrajectory A B x₀
        (fun j ↦ K *ᵥ closedLoopTraj (closedLoopMatrix A B K) x₀ j) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [closedLoopTraj_succ, Matrix.controlTrajectory_succ, ih]
    simp [closedLoopMatrix_def, add_mulVec, mulVec_mulVec]

/-- Closed-loop state constraint set $\overline{\mathcal{X}} = \mathcal{X} \cap \{x : K x \in
\mathcal{U}\}$ combining state constraints $x \in \mathcal{X}$ and feedback input constraints
$K x \in \mathcal{U}$ (`\eqref{eq:barx}`). -/
def closedLoopConstraintSet [Fintype n] (X : Set (n → ℝ)) (U : Set (m → ℝ))
    (K : Matrix m n ℝ) : Set (n → ℝ) :=
  X ∩ {x | K *ᵥ x ∈ U}

lemma closedLoopConstraintSet_def [Fintype n] (X : Set (n → ℝ)) (U : Set (m → ℝ))
    (K : Matrix m n ℝ) :
    closedLoopConstraintSet X U K = X ∩ {x | K *ᵥ x ∈ U} := by rfl

@[simp]
lemma mem_closedLoopConstraintSet_iff [Fintype n] (X : Set (n → ℝ)) (U : Set (m → ℝ))
    (K : Matrix m n ℝ) (x : n → ℝ) :
    x ∈ closedLoopConstraintSet X U K ↔ x ∈ X ∧ K *ᵥ x ∈ U := by rfl

/-- Iterative set recurrence $\Omega_0 = \overline{\mathcal{X}}$,
$\Omega_{k+1} = A_\circ^{-1} \Omega_k \cap \overline{\mathcal{X}}$ computing the maximal
positively invariant set (`\eqref{eq:mpi_rec_standard}`). -/
def mpiSeq [Fintype n] (A₀ : Matrix n n ℝ) (Xbar : Set (n → ℝ)) : ℕ → Set (n → ℝ)
  | 0 => Xbar
  | k + 1 => {x | A₀ *ᵥ x ∈ mpiSeq A₀ Xbar k} ∩ Xbar

lemma mpiSeq_def [Fintype n] (A₀ : Matrix n n ℝ) (Xbar : Set (n → ℝ)) :
    mpiSeq A₀ Xbar = Nat.rec Xbar (fun _ Ω ↦ {x | A₀ *ᵥ x ∈ Ω} ∩ Xbar) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [mpiSeq, ih]

@[simp]
lemma mpiSeq_zero [Fintype n] (A₀ : Matrix n n ℝ) (Xbar : Set (n → ℝ)) :
    mpiSeq A₀ Xbar 0 = Xbar := by rfl

@[simp]
lemma mpiSeq_succ [Fintype n] (A₀ : Matrix n n ℝ) (Xbar : Set (n → ℝ)) (k : ℕ) :
    mpiSeq A₀ Xbar (k + 1) = {x | A₀ *ᵥ x ∈ mpiSeq A₀ Xbar k} ∩ Xbar := by rfl

/-- Finite-horizon intersection form $\Phi_x = \bigcap_{k=0}^{\bar k} \{x : A_\circ^k x \in
\overline{\mathcal{X}}\}$ (`\eqref{eq:mpi_rec_standard_2}`). -/
def mpiFiniteSet [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ) (Xbar : Set (n → ℝ))
    (kbar : ℕ) : Set (n → ℝ) :=
  ⋂ k ≤ kbar, {x | (A₀ ^ k) *ᵥ x ∈ Xbar}

lemma mpiFiniteSet_def [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ) (Xbar : Set (n → ℝ))
    (kbar : ℕ) :
    mpiFiniteSet A₀ Xbar kbar = ⋂ k ≤ kbar, {x | (A₀ ^ k) *ᵥ x ∈ Xbar} := by rfl

@[simp]
lemma mem_mpiFiniteSet_iff [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ)
    (Xbar : Set (n → ℝ)) (kbar : ℕ) (x : n → ℝ) :
    x ∈ mpiFiniteSet A₀ Xbar kbar ↔ ∀ k ≤ kbar, (A₀ ^ k) *ᵥ x ∈ Xbar := by
  simp [mpiFiniteSet]

/-- Equivalence between the iterative predecessor recurrence `\eqref{eq:mpi_rec_standard}` and
the explicit finite-horizon intersection `\eqref{eq:mpi_rec_standard_2}`:
$\Omega_{\bar k} = \bigcap_{k=0}^{\bar k} \{x : A_\circ^k x \in \overline{\mathcal{X}}\}$. -/
theorem mpiSeq_eq_mpiFiniteSet [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ)
    (Xbar : Set (n → ℝ)) (kbar : ℕ) :
    mpiSeq A₀ Xbar kbar = mpiFiniteSet A₀ Xbar kbar := by
  induction kbar with
  | zero =>
    ext x
    simp [mpiFiniteSet]
  | succ k ih =>
    ext x
    simp only [mpiSeq_succ, ih, mem_inter_iff, mem_ofPred_eq, mem_mpiFiniteSet_iff]
    constructor
    · rintro ⟨hstep, hx0⟩ m hm
      cases m with
      | zero => simpa using hx0
      | succ m =>
        have hm' : m ≤ k := Nat.le_of_succ_le_succ hm
        have h := hstep m hm'
        simpa [pow_succ, mulVec_mulVec] using h
    · intro h
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · have hsucc := h (m + 1) (Nat.succ_le_succ hm)
        simpa [pow_succ, mulVec_mulVec] using hsucc
      · simpa using h 0 (Nat.zero_le _)

/-- Bridge connecting `mpiSeq` (`\eqref{eq:mpi_rec_standard}`) with the canonical autonomous
precursor iteration `Dynamics.robustPrecursorAutIter` from
`PaperLib.Optimization.Control.InvariantSet`. -/
theorem mpiSeq_eq_robustPrecursorAutIter [Fintype n] (A₀ : Matrix n n ℝ) (Xbar : Set (n → ℝ))
    (k : ℕ) :
    mpiSeq A₀ Xbar k =
      Dynamics.robustPrecursorAutIter (fun x (_ : Unit) ↦ A₀ *ᵥ x) Xbar {()} k := by
  classical
  have hinter (m : ℕ) :
      {x | A₀ *ᵥ x ∈ mpiSeq A₀ Xbar m} ∩ Xbar =
        {x | A₀ *ᵥ x ∈ mpiSeq A₀ Xbar m} ∩ mpiSeq A₀ Xbar m := by
    rw [mpiSeq_eq_mpiFiniteSet]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_mpiFiniteSet_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa using h2 0 (Nat.zero_le m)⟩⟩
    cases j with
    | zero => simpa using h2
    | succ j =>
      simpa [pow_succ, mulVec_mulVec] using h1 j (Nat.lt_of_succ_le hj).le
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mpiSeq_succ, hinter k, Dynamics.robustPrecursorAutIter_succ, ih]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, Dynamics.mem_robustPrecursorAut_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨hpre, hmem⟩
      exact ⟨fun _ _ ↦ hpre, hmem⟩
    · rintro ⟨hpre, hmem⟩
      exact ⟨hpre () trivial, hmem⟩

/-- The backward reachability sequence $\Omega_k$ is antitone ($\Omega_{k_2} \subseteq
\Omega_{k_1}$ for $k_1 \le k_2$). -/
theorem mpiSeq_antitone [Fintype n] (A₀ : Matrix n n ℝ) (Xbar : Set (n → ℝ)) :
    Antitone (mpiSeq A₀ Xbar) := by
  intro k₁ k₂ hle
  rw [mpiSeq_eq_robustPrecursorAutIter, mpiSeq_eq_robustPrecursorAutIter]
  exact Dynamics.robustPrecursorAutIter_antitone (fun x (_ : Unit) ↦ A₀ *ᵥ x) Xbar {()} hle

/-- The infinite-horizon maximal positively invariant (MPI) subset of $\overline{\mathcal{X}}$:
$\Omega_\infty = \bigcap_{k=0}^\infty \{x : A_\circ^k x \in \overline{\mathcal{X}}\}$. -/
def maximalPositivelyInvariantSet [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ)
    (Xbar : Set (n → ℝ)) : Set (n → ℝ) :=
  ⋂ k : ℕ, {x | (A₀ ^ k) *ᵥ x ∈ Xbar}

lemma maximalPositivelyInvariantSet_def [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ)
    (Xbar : Set (n → ℝ)) :
    maximalPositivelyInvariantSet A₀ Xbar = ⋂ k : ℕ, {x | (A₀ ^ k) *ᵥ x ∈ Xbar} := by rfl

@[simp]
lemma mem_maximalPositivelyInvariantSet_iff [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ)
    (Xbar : Set (n → ℝ)) (x : n → ℝ) :
    x ∈ maximalPositivelyInvariantSet A₀ Xbar ↔ ∀ k : ℕ, (A₀ ^ k) *ᵥ x ∈ Xbar := by
  simp [maximalPositivelyInvariantSet]

/-- The infinite-horizon MPI set $\Omega_\infty$ is contained in $\overline{\mathcal{X}}$. -/
theorem maximalPositivelyInvariantSet_subset [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ)
    (Xbar : Set (n → ℝ)) :
    maximalPositivelyInvariantSet A₀ Xbar ⊆ Xbar := by
  intro x hx
  rw [mem_maximalPositivelyInvariantSet_iff] at hx
  simpa using hx 0

/-- The infinite-horizon MPI set $\Omega_\infty$ satisfies `Dynamics.IsPositiveInvariantSet`
inside $\overline{\mathcal{X}}$ under $x \mapsto A_\circ x$. -/
theorem isPositiveInvariantSet_maximalPositivelyInvariantSet [Fintype n] [DecidableEq n]
    (A₀ : Matrix n n ℝ) (Xbar : Set (n → ℝ)) :
    Dynamics.IsPositiveInvariantSet (fun x ↦ A₀ *ᵥ x) Xbar
      (maximalPositivelyInvariantSet A₀ Xbar) := by
  refine ⟨maximalPositivelyInvariantSet_subset A₀ Xbar, fun x hx ↦ ?_⟩
  rw [mem_maximalPositivelyInvariantSet_iff] at hx ⊢
  intro k
  simpa [pow_succ, mulVec_mulVec] using hx (k + 1)

/-- Maximality of $\Omega_\infty$: every positively invariant subset $S \subseteq
\overline{\mathcal{X}}$ (`Dynamics.IsPositiveInvariantSet`) is contained in $\Omega_\infty$. -/
theorem subset_maximalPositivelyInvariantSet_of_isPositiveInvariantSet [Fintype n] [DecidableEq n]
    (A₀ : Matrix n n ℝ) (Xbar S : Set (n → ℝ))
    (hS : Dynamics.IsPositiveInvariantSet (fun x ↦ A₀ *ᵥ x) Xbar S) :
    S ⊆ maximalPositivelyInvariantSet A₀ Xbar := by
  intro x hx
  rw [mem_maximalPositivelyInvariantSet_iff]
  intro k
  have hmem : (A₀ ^ k) *ᵥ x ∈ S := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec]
      exact hS.2 _ ih
  exact hS.1 hmem

/-- Order-theoretic maximality of $\Omega_\infty$ as `IsGreatest` in the poset of positively
invariant subsets of $\overline{\mathcal{X}}$. -/
theorem isGreatest_maximalPositivelyInvariantSet [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ)
    (Xbar : Set (n → ℝ)) :
    IsGreatest {S : Set (n → ℝ) | Dynamics.IsPositiveInvariantSet (fun x ↦ A₀ *ᵥ x) Xbar S}
      (maximalPositivelyInvariantSet A₀ Xbar) :=
  ⟨isPositiveInvariantSet_maximalPositivelyInvariantSet A₀ Xbar,
    fun _ hS ↦ subset_maximalPositivelyInvariantSet_of_isPositiveInvariantSet A₀ Xbar _ hS⟩

/-- If the recurrence `\eqref{eq:mpi_rec_standard}` reaches a fixed point
$\Omega_{\bar k} = \Omega_{\bar k + 1}$, then $\Omega_{\bar k}$ is positively invariant inside
$\overline{\mathcal{X}}$ (`Dynamics.IsPositiveInvariantSet`). -/
theorem isPositiveInvariantSet_of_mpiSeq_fixed [Fintype n] (A₀ : Matrix n n ℝ)
    (Xbar : Set (n → ℝ)) (kbar : ℕ)
    (hfix : mpiSeq A₀ Xbar kbar = mpiSeq A₀ Xbar (kbar + 1)) :
    Dynamics.IsPositiveInvariantSet (fun x ↦ A₀ *ᵥ x) Xbar (mpiSeq A₀ Xbar kbar) := by
  refine ⟨mpiSeq_antitone A₀ Xbar (Nat.zero_le kbar), fun x hx ↦ ?_⟩
  rw [hfix] at hx
  exact hx.1

/-- If the recurrence `\eqref{eq:mpi_rec_standard}` terminates at a fixed point
$\Omega_{\bar k} = \Omega_{\bar k + 1}$, then $\Omega_{\bar k}$ is `IsGreatest` among all
positively invariant subsets of $\overline{\mathcal{X}}$ (via
`Dynamics.isGreatest_robustPrecursorAutIter_of_succ_eq`). -/
theorem isGreatest_mpiSeq_of_fixed [Fintype n] (A₀ : Matrix n n ℝ) (Xbar : Set (n → ℝ))
    (kbar : ℕ) (hfix : mpiSeq A₀ Xbar kbar = mpiSeq A₀ Xbar (kbar + 1)) :
    IsGreatest {S : Set (n → ℝ) | Dynamics.IsPositiveInvariantSet (fun x ↦ A₀ *ᵥ x) Xbar S}
      (mpiSeq A₀ Xbar kbar) := by
  have hfix' :
      Dynamics.robustPrecursorAutIter (fun x (_ : Unit) ↦ A₀ *ᵥ x) Xbar {()} (kbar + 1) =
        Dynamics.robustPrecursorAutIter (fun x (_ : Unit) ↦ A₀ *ᵥ x) Xbar {()} kbar := by
    rw [← mpiSeq_eq_robustPrecursorAutIter, ← mpiSeq_eq_robustPrecursorAutIter]
    exact hfix.symm
  have hG := Dynamics.isGreatest_robustPrecursorAutIter_of_succ_eq hfix'
  rw [← mpiSeq_eq_robustPrecursorAutIter] at hG
  convert hG using 2
  ext S
  simp [Dynamics.isPositiveInvariantSet_iff, Dynamics.isRobustPositiveInvariantSet_iff]

/-- If the recurrence `\eqref{eq:mpi_rec_standard}` terminates at a fixed point
$\Omega_{\bar k} = \Omega_{\bar k + 1}$, then $\Omega_{\bar k}$ coincides with the
infinite-horizon maximal positively invariant set $\Omega_\infty$
(`chapters/2_preliminaries.tex:32-36`). -/
theorem mpiSeq_eq_maximalPositivelyInvariantSet_of_fixed [Fintype n] [DecidableEq n]
    (A₀ : Matrix n n ℝ) (Xbar : Set (n → ℝ)) (kbar : ℕ)
    (hfix : mpiSeq A₀ Xbar kbar = mpiSeq A₀ Xbar (kbar + 1)) :
    mpiSeq A₀ Xbar kbar = maximalPositivelyInvariantSet A₀ Xbar :=
  (isGreatest_mpiSeq_of_fixed A₀ Xbar kbar hfix).unique
    (isGreatest_maximalPositivelyInvariantSet A₀ Xbar)

end Dynamics

/-! ### Block row and column matrix stacking helpers -/

section Stacking

variable {n q qX qU D₁ D₂ : Type*}

/-- Vertical row stacking $\begin{bmatrix} F_1 \\ F_2 \end{bmatrix}$ of two matrices sharing the
same column index type. -/
def stackRows (F₁ : Matrix qX n ℝ) (F₂ : Matrix qU n ℝ) : Matrix (qX ⊕ qU) n ℝ :=
  Matrix.of (Sum.elim F₁ F₂)

lemma stackRows_def (F₁ : Matrix qX n ℝ) (F₂ : Matrix qU n ℝ) :
    stackRows F₁ F₂ = Matrix.of (Sum.elim F₁ F₂) := by rfl

@[simp]
lemma stackRows_apply_inl (F₁ : Matrix qX n ℝ) (F₂ : Matrix qU n ℝ) (i : qX) (j : n) :
    stackRows F₁ F₂ (Sum.inl i) j = F₁ i j := by rfl

@[simp]
lemma stackRows_apply_inr (F₁ : Matrix qX n ℝ) (F₂ : Matrix qU n ℝ) (i : qU) (j : n) :
    stackRows F₁ F₂ (Sum.inr i) j = F₂ i j := by rfl

/-- Vertical stacking $\begin{bmatrix} \theta_1 \\ \theta_2 \end{bmatrix}$ of two vectors. -/
def stackVec (θ₁ : qX → ℝ) (θ₂ : qU → ℝ) : qX ⊕ qU → ℝ :=
  Sum.elim θ₁ θ₂

lemma stackVec_def (θ₁ : qX → ℝ) (θ₂ : qU → ℝ) :
    stackVec θ₁ θ₂ = Sum.elim θ₁ θ₂ := by rfl

@[simp]
lemma stackVec_apply_inl (θ₁ : qX → ℝ) (θ₂ : qU → ℝ) (i : qX) :
    stackVec θ₁ θ₂ (Sum.inl i) = θ₁ i := by rfl

@[simp]
lemma stackVec_apply_inr (θ₁ : qX → ℝ) (θ₂ : qU → ℝ) (i : qU) :
    stackVec θ₁ θ₂ (Sum.inr i) = θ₂ i := by rfl

@[simp]
lemma stackRows_mulVec [Fintype n] (F₁ : Matrix qX n ℝ) (F₂ : Matrix qU n ℝ) (x : n → ℝ) :
    stackRows F₁ F₂ *ᵥ x = Sum.elim (F₁ *ᵥ x) (F₂ *ᵥ x) := by
  ext (i | i) <;> rfl

@[simp]
lemma stackRows_mul [Fintype n] {k : Type*} (F₁ : Matrix qX n ℝ) (F₂ : Matrix qU n ℝ)
    (M : Matrix n k ℝ) :
    stackRows F₁ F₂ * M = stackRows (F₁ * M) (F₂ * M) := by
  ext (i | i) j <;> rfl

/-- Horizontal column stacking $\begin{bmatrix} G_1 & G_2 \end{bmatrix}$ of two matrices sharing
the same row index type. -/
def stackCols (G₁ : Matrix n D₁ ℝ) (G₂ : Matrix n D₂ ℝ) : Matrix n (D₁ ⊕ D₂) ℝ :=
  Matrix.of fun i ↦ Sum.elim (G₁ i) (G₂ i)

lemma stackCols_def (G₁ : Matrix n D₁ ℝ) (G₂ : Matrix n D₂ ℝ) :
    stackCols G₁ G₂ = Matrix.of fun i ↦ Sum.elim (G₁ i) (G₂ i) := by rfl

@[simp]
lemma stackCols_apply_inl (G₁ : Matrix n D₁ ℝ) (G₂ : Matrix n D₂ ℝ) (i : n) (j : D₁) :
    stackCols G₁ G₂ i (Sum.inl j) = G₁ i j := by rfl

@[simp]
lemma stackCols_apply_inr (G₁ : Matrix n D₁ ℝ) (G₂ : Matrix n D₂ ℝ) (i : n) (j : D₂) :
    stackCols G₁ G₂ i (Sum.inr j) = G₂ i j := by rfl

@[simp]
lemma stackCols_mulVec [Fintype D₁] [Fintype D₂] (G₁ : Matrix n D₁ ℝ) (G₂ : Matrix n D₂ ℝ)
    (lam₁ : D₁ → ℝ) (lam₂ : D₂ → ℝ) :
    stackCols G₁ G₂ *ᵥ Sum.elim lam₁ lam₂ = G₁ *ᵥ lam₁ + G₂ *ᵥ lam₂ := by
  ext i
  simp [stackCols, mulVec, dotProduct]

@[simp]
lemma mul_stackCols [Fintype n] {k : Type*} (M : Matrix k n ℝ) (G₁ : Matrix n D₁ ℝ)
    (G₂ : Matrix n D₂ ℝ) :
    M * stackCols G₁ G₂ = stackCols (M * G₁) (M * G₂) := by
  ext i (j | j) <;> rfl

end Stacking

/-! ### Section 2.2: Polyhedral half-space representation (`Matrix.halfspacePolyhedron`) -/

section Polyhedral

variable {n m q qX qU : Type*}

/-- Closed-loop polyhedral state constraint representation `\eqref{eq:hrep}` on
`Matrix.halfspacePolyhedron`:
when $\mathcal{X} = \{x : F_X x \le \theta_X\}$ and $\mathcal{U} = \{u : F_U u \le \theta_U\}$,
$\overline{\mathcal{X}} = \left\{x : \begin{bmatrix} F_X \\ F_U K \end{bmatrix} x \le
\begin{bmatrix} \theta_X \\ \theta_U \end{bmatrix}\right\}$. -/
theorem closedLoopConstraintSet_polyhedral [Fintype n] [Fintype m] (F_X : Matrix qX n ℝ)
    (θ_X : qX → ℝ) (F_U : Matrix qU m ℝ) (θ_U : qU → ℝ) (K : Matrix m n ℝ) :
    closedLoopConstraintSet (F_X.halfspacePolyhedron θ_X) (F_U.halfspacePolyhedron θ_U) K =
      (stackRows F_X (F_U * K)).halfspacePolyhedron (stackVec θ_X θ_U) := by
  ext x
  simp only [mem_closedLoopConstraintSet_iff, Matrix.mem_halfspacePolyhedron_iff,
    stackRows_mulVec, stackVec_def, ← mulVec_mulVec]
  constructor
  · rintro ⟨hX, hU⟩ (i | j)
    · exact hX i
    · exact hU j
  · intro h
    exact ⟨fun i ↦ h (Sum.inl i), fun j ↦ h (Sum.inr j)⟩

/-- Polyhedral finite-horizon MPI representation `\eqref{eq:mpi-recurrence-polyhedral}`:
$\Phi_x = \bigcap_{k=0}^{\bar k} \{x : F A_\circ^k x \le \theta\}$. -/
theorem mpiFiniteSet_polyhedral [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ)
    (F : Matrix q n ℝ) (θ : q → ℝ) (kbar : ℕ) :
    mpiFiniteSet A₀ (F.halfspacePolyhedron θ) kbar =
      ⋂ k ≤ kbar, {x | (F * (A₀ ^ k)) *ᵥ x ≤ θ} := by
  ext x
  simp [mem_mpiFiniteSet_iff, Matrix.mem_halfspacePolyhedron_iff, mulVec_mulVec]

/-- Explicit stacked matrix half-space presentation of `mpiFiniteSet A₀ (F.halfspacePolyhedron θ)
kbar` with row index type `Fin (kbar + 1) × q`. -/
theorem mpiFiniteSet_halfspacePolyhedron_eq [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ)
    (F : Matrix q n ℝ) (θ : q → ℝ) (kbar : ℕ) :
    mpiFiniteSet A₀ (F.halfspacePolyhedron θ) kbar =
      (Matrix.of fun (p : Fin (kbar + 1) × q) ↦ (F * (A₀ ^ p.1.1)) p.2).halfspacePolyhedron
        (fun p ↦ θ p.2) := by
  ext x
  simp only [mem_mpiFiniteSet_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  have hrow (k : Fin (kbar + 1)) (i : q) :
      ((Matrix.of fun (p : Fin (kbar + 1) × q) ↦ (F * (A₀ ^ p.1.1)) p.2) *ᵥ x) (k, i) =
        (F *ᵥ ((A₀ ^ k.1) *ᵥ x)) i := by
    change ((F * (A₀ ^ k.1)) *ᵥ x) i = (F *ᵥ ((A₀ ^ k.1) *ᵥ x)) i
    rw [← mulVec_mulVec]
  constructor
  · intro h ⟨k, i⟩
    rw [hrow k i]
    exact h k.1 (Nat.lt_succ_iff.mp k.2) i
  · intro h k hk i
    have hki := h (⟨k, Nat.lt_succ_of_le hk⟩, i)
    rwa [hrow ⟨k, Nat.lt_succ_of_le hk⟩ i] at hki

end Polyhedral

/-! ### Section 2.3: Constrained zonotope representation and operations -/

section ConstrainedZonotope

variable {n m D D₁ D₂ p p₁ p₂ : Type*}

/-- Componentwise infinity-norm unit-box constraint $\|\lambda\|_\infty \le 1$, i.e.
$|\lambda_j| \le 1$ for all $j$. -/
def inUnitBox (lam : D → ℝ) : Prop :=
  ∀ j : D, |lam j| ≤ 1

lemma inUnitBox_def (lam : D → ℝ) :
    inUnitBox lam = ∀ j : D, |lam j| ≤ 1 := by rfl

@[simp]
lemma inUnitBox_iff (lam : D → ℝ) :
    inUnitBox lam ↔ ∀ j : D, |lam j| ≤ 1 := by rfl

/-- Equivalence between `inUnitBox lam` and Mathlib's sup-norm bound `‖lam‖ ≤ 1` on
`D → ℝ`. -/
theorem inUnitBox_iff_norm_le_one [Fintype D] (lam : D → ℝ) :
    inUnitBox lam ↔ ‖lam‖ ≤ 1 := by
  rw [inUnitBox_iff, pi_norm_le_iff_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]
  rfl

lemma inUnitBox_sumElim_iff (lam₁ : D₁ → ℝ) (lam₂ : D₂ → ℝ) :
    inUnitBox (Sum.elim lam₁ lam₂) ↔ inUnitBox lam₁ ∧ inUnitBox lam₂ := by
  simp only [inUnitBox_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr]

/-- Constrained zonotope $\mathcal{CZ} = \langle c, G, F, \theta \rangle =
\{x = c + G \lambda : F \lambda = \theta, \|\lambda\|_\infty \le 1\}$
(`\eqref{eq:con_poly_zono}`). -/
def constrainedZonotope [Fintype D] (c : n → ℝ) (G : Matrix n D ℝ) (F : Matrix p D ℝ)
    (θ : p → ℝ) : Set (n → ℝ) :=
  {x | ∃ lam : D → ℝ, inUnitBox lam ∧ F *ᵥ lam = θ ∧ x = c + G *ᵥ lam}

lemma constrainedZonotope_def [Fintype D] (c : n → ℝ) (G : Matrix n D ℝ) (F : Matrix p D ℝ)
    (θ : p → ℝ) :
    constrainedZonotope c G F θ =
      {x | ∃ lam : D → ℝ, inUnitBox lam ∧ F *ᵥ lam = θ ∧ x = c + G *ᵥ lam} := by rfl

@[simp]
lemma mem_constrainedZonotope_iff [Fintype D] (c : n → ℝ) (G : Matrix n D ℝ) (F : Matrix p D ℝ)
    (θ : p → ℝ) (x : n → ℝ) :
    x ∈ constrainedZonotope c G F θ ↔
      ∃ lam : D → ℝ, inUnitBox lam ∧ F *ᵥ lam = θ ∧ x = c + G *ᵥ lam := by rfl

/-- Every constrained zonotope $\langle c, G, F, \theta \rangle$ is convex. -/
theorem convex_constrainedZonotope [Fintype D] (c : n → ℝ) (G : Matrix n D ℝ) (F : Matrix p D ℝ)
    (θ : p → ℝ) :
    Convex ℝ (constrainedZonotope c G F θ) := by
  rintro x ⟨lam₁, hbox₁, hF₁, rfl⟩ y ⟨lam₂, hbox₂, hF₂, rfl⟩ a b ha hb hab
  refine ⟨a • lam₁ + b • lam₂, ?_, ?_, ?_⟩
  · intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      |a * lam₁ j + b * lam₂ j| ≤ |a * lam₁ j| + |b * lam₂ j| := abs_add_le _ _
      _ = a * |lam₁ j| + b * |lam₂ j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hbox₁ j) ha)
          (mul_le_mul_of_nonneg_left (hbox₂ j) hb)
      _ = 1 := by linarith
  · rw [mulVec_add, mulVec_smul, mulVec_smul, hF₁, hF₂, ← add_smul, hab, one_smul]
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul, smul_eq_mul]
    calc
      a * (c i + (G *ᵥ lam₁) i) + b * (c i + (G *ᵥ lam₂) i)
        = (a + b) * c i + (a * (G *ᵥ lam₁) i + b * (G *ᵥ lam₂) i) := by ring
      _ = c i + (a * (G *ᵥ lam₁) i + b * (G *ᵥ lam₂) i) := by rw [hab, one_mul]

/-- Every constrained zonotope $\langle c, G, F, \theta \rangle$ in $\mathbb{R}^n$ is compact
(`chapters/2_preliminaries.tex:52`). -/
theorem isCompact_constrainedZonotope [Fintype D] (c : n → ℝ) (G : Matrix n D ℝ)
    (F : Matrix p D ℝ) (θ : p → ℝ) :
    IsCompact (constrainedZonotope c G F θ) := by
  let K : Set (D → ℝ) := (Set.pi Set.univ fun _ : D ↦ Set.Icc (-1 : ℝ) 1) ∩ {lam | F *ᵥ lam = θ}
  have hK_compact : IsCompact K := by
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
    have hcont : Continuous (fun lam : D → ℝ ↦ F *ᵥ lam) := by
      unfold mulVec dotProduct
      fun_prop
    exact isClosed_singleton.preimage hcont
  have hmap_cont : Continuous (fun lam : D → ℝ ↦ c + G *ᵥ lam) := by
    unfold mulVec dotProduct
    fun_prop
  have heq : constrainedZonotope c G F θ = (fun lam : D → ℝ ↦ c + G *ᵥ lam) '' K := by
    ext x
    simp only [mem_constrainedZonotope_iff, inUnitBox_iff, mem_image, K, mem_inter_iff,
      mem_univ_pi, mem_Icc, abs_le, mem_ofPred_eq]
    tauto
  rw [heq]
  exact hK_compact.image hmap_cont

/-- Equality constraint matrix $\begin{bmatrix} F_1 & 0 \\ 0 & F_2 \\ G_1 & -G_2 \end{bmatrix}$
appearing in the intersection of two constrained zonotopes (`\eqref{eq:closedIntersection}`). -/
def czInterF (F₁ : Matrix p₁ D₁ ℝ) (F₂ : Matrix p₂ D₂ ℝ) (G₁ : Matrix n D₁ ℝ)
    (G₂ : Matrix n D₂ ℝ) : Matrix ((p₁ ⊕ p₂) ⊕ n) (D₁ ⊕ D₂) ℝ :=
  stackRows (Matrix.fromBlocks F₁ 0 0 F₂) (stackCols G₁ (-G₂))

lemma czInterF_def (F₁ : Matrix p₁ D₁ ℝ) (F₂ : Matrix p₂ D₂ ℝ) (G₁ : Matrix n D₁ ℝ)
    (G₂ : Matrix n D₂ ℝ) :
    czInterF F₁ F₂ G₁ G₂ = stackRows (Matrix.fromBlocks F₁ 0 0 F₂) (stackCols G₁ (-G₂)) := by rfl

/-- Equality right-hand side vector $\begin{bmatrix} \theta_1 \\ \theta_2 \\ c_2 - c_1
\end{bmatrix}$ appearing in the intersection of two constrained zonotopes
(`\eqref{eq:closedIntersection}`). -/
def czInterTheta (θ₁ : p₁ → ℝ) (θ₂ : p₂ → ℝ) (c₁ c₂ : n → ℝ) : (p₁ ⊕ p₂) ⊕ n → ℝ :=
  stackVec (stackVec θ₁ θ₂) (c₂ - c₁)

lemma czInterTheta_def (θ₁ : p₁ → ℝ) (θ₂ : p₂ → ℝ) (c₁ c₂ : n → ℝ) :
    czInterTheta θ₁ θ₂ c₁ c₂ = stackVec (stackVec θ₁ θ₂) (c₂ - c₁) := by rfl

@[simp]
lemma czInterTheta_apply_inl_inl (θ₁ : p₁ → ℝ) (θ₂ : p₂ → ℝ) (c₁ c₂ : n → ℝ) (i : p₁) :
    czInterTheta θ₁ θ₂ c₁ c₂ (Sum.inl (Sum.inl i)) = θ₁ i := by rfl

@[simp]
lemma czInterTheta_apply_inl_inr (θ₁ : p₁ → ℝ) (θ₂ : p₂ → ℝ) (c₁ c₂ : n → ℝ) (i : p₂) :
    czInterTheta θ₁ θ₂ c₁ c₂ (Sum.inl (Sum.inr i)) = θ₂ i := by rfl

@[simp]
lemma czInterTheta_apply_inr (θ₁ : p₁ → ℝ) (θ₂ : p₂ → ℝ) (c₁ c₂ : n → ℝ) (i : n) :
    czInterTheta θ₁ θ₂ c₁ c₂ (Sum.inr i) = c₂ i - c₁ i := by rfl

@[simp]
lemma czInterF_mulVec_eq_czInterTheta_iff [Fintype D₁] [Fintype D₂]
    (F₁ : Matrix p₁ D₁ ℝ) (F₂ : Matrix p₂ D₂ ℝ) (G₁ : Matrix n D₁ ℝ) (G₂ : Matrix n D₂ ℝ)
    (θ₁ : p₁ → ℝ) (θ₂ : p₂ → ℝ) (c₁ c₂ : n → ℝ) (lam₁ : D₁ → ℝ) (lam₂ : D₂ → ℝ) :
    czInterF F₁ F₂ G₁ G₂ *ᵥ Sum.elim lam₁ lam₂ = czInterTheta θ₁ θ₂ c₁ c₂ ↔
      F₁ *ᵥ lam₁ = θ₁ ∧ F₂ *ᵥ lam₂ = θ₂ ∧ G₁ *ᵥ lam₁ - G₂ *ᵥ lam₂ = c₂ - c₁ := by
  simp only [czInterF, czInterTheta, stackRows_mulVec, stackVec, fromBlocks_mulVec, zero_mulVec,
    add_zero, zero_add, stackCols_mulVec, neg_mulVec, ← sub_eq_add_neg]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext i
      exact congr_fun h (Sum.inl (Sum.inl i))
    · ext i
      exact congr_fun h (Sum.inl (Sum.inr i))
    · ext i
      exact congr_fun h (Sum.inr i)
  · rintro ⟨h₁, h₂, h₃⟩
    ext ((i | i) | i)
    · exact congr_fun h₁ i
    · exact congr_fun h₂ i
    · exact congr_fun h₃ i

private lemma eq_sumElim_split (lam : D₁ ⊕ D₂ → ℝ) :
    lam = Sum.elim (lam ∘ Sum.inl) (lam ∘ Sum.inr) := by
  ext (j | j) <;> rfl

/-- General pullback-intersection formula for constrained zonotopes: for any matrix
$M \in \mathbb{R}^{m \times n}$, the intersection of $\mathcal{CZ}_1 =
\langle c_1, G_1, F_1, \theta_1 \rangle$ with the preimage $\{x : M x \in \mathcal{CZ}_2\}$ of
$\mathcal{CZ}_2 = \langle c_2, G_2, F_2, \theta_2 \rangle$ is the constrained zonotope
$\left\langle c_1, \begin{bmatrix} G_1 & 0 \end{bmatrix},
\begin{bmatrix} F_1 & 0 \\ 0 & F_2 \\ M G_1 & -G_2 \end{bmatrix},
\begin{bmatrix} \theta_1 \\ \theta_2 \\ c_2 - M c_1 \end{bmatrix} \right\rangle$. -/
theorem constrainedZonotope_inter_preimage [Fintype n] [Fintype D₁] [Fintype D₂]
    (M : Matrix m n ℝ) (c₁ : n → ℝ) (G₁ : Matrix n D₁ ℝ) (F₁ : Matrix p₁ D₁ ℝ) (θ₁ : p₁ → ℝ)
    (c₂ : m → ℝ) (G₂ : Matrix m D₂ ℝ) (F₂ : Matrix p₂ D₂ ℝ) (θ₂ : p₂ → ℝ) :
    constrainedZonotope c₁ G₁ F₁ θ₁ ∩ {x | M *ᵥ x ∈ constrainedZonotope c₂ G₂ F₂ θ₂} =
      constrainedZonotope c₁ (stackCols G₁ (0 : Matrix n D₂ ℝ))
        (czInterF F₁ F₂ (M * G₁) G₂) (czInterTheta θ₁ θ₂ (M *ᵥ c₁) c₂) := by
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_constrainedZonotope_iff]
  constructor
  · rintro ⟨⟨lam₁, hbox₁, hF₁, rfl⟩, ⟨lam₂, hbox₂, hF₂, hMx⟩⟩
    refine ⟨Sum.elim lam₁ lam₂, (inUnitBox_sumElim_iff _ _).2 ⟨hbox₁, hbox₂⟩, ?_, ?_⟩
    · rw [czInterF_mulVec_eq_czInterTheta_iff]
      refine ⟨hF₁, hF₂, ?_⟩
      rw [← mulVec_mulVec]
      rw [mulVec_add] at hMx
      ext i
      have hi := congr_fun hMx i
      simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
      linarith
    · simp [stackCols_mulVec]
  · rintro ⟨lam, hbox, hF, hx⟩
    rw [eq_sumElim_split lam] at hbox hF hx
    rw [inUnitBox_sumElim_iff] at hbox
    rw [czInterF_mulVec_eq_czInterTheta_iff] at hF
    rw [stackCols_mulVec, zero_mulVec, add_zero] at hx
    rcases hbox with ⟨hbox₁, hbox₂⟩
    rcases hF with ⟨hF₁, hF₂, hG⟩
    refine ⟨⟨lam ∘ Sum.inl, hbox₁, hF₁, hx⟩, ⟨lam ∘ Sum.inr, hbox₂, hF₂, ?_⟩⟩
    rw [hx, mulVec_add, mulVec_mulVec]
    ext i
    have hi := congr_fun hG i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith

/-- Constrained zonotopes are closed under set intersection (`\eqref{eq:closedIntersection}`):
$\mathcal{CZ}_1 \cap \mathcal{CZ}_2 = \left\langle c_1, \begin{bmatrix} G_1 & 0 \end{bmatrix},
\begin{bmatrix} F_1 & 0 \\ 0 & F_2 \\ G_1 & -G_2 \end{bmatrix},
\begin{bmatrix} \theta_1 \\ \theta_2 \\ c_2 - c_1 \end{bmatrix} \right\rangle$. -/
theorem constrainedZonotope_inter [Fintype D₁] [Fintype D₂]
    (c₁ : n → ℝ) (G₁ : Matrix n D₁ ℝ) (F₁ : Matrix p₁ D₁ ℝ) (θ₁ : p₁ → ℝ)
    (c₂ : n → ℝ) (G₂ : Matrix n D₂ ℝ) (F₂ : Matrix p₂ D₂ ℝ) (θ₂ : p₂ → ℝ) :
    constrainedZonotope c₁ G₁ F₁ θ₁ ∩ constrainedZonotope c₂ G₂ F₂ θ₂ =
      constrainedZonotope c₁ (stackCols G₁ (0 : Matrix n D₂ ℝ))
        (czInterF F₁ F₂ G₁ G₂) (czInterTheta θ₁ θ₂ c₁ c₂) := by
  ext x
  simp only [mem_inter_iff, mem_constrainedZonotope_iff]
  constructor
  · rintro ⟨⟨lam₁, hbox₁, hF₁, rfl⟩, ⟨lam₂, hbox₂, hF₂, hx₂⟩⟩
    refine ⟨Sum.elim lam₁ lam₂, (inUnitBox_sumElim_iff _ _).2 ⟨hbox₁, hbox₂⟩, ?_, ?_⟩
    · rw [czInterF_mulVec_eq_czInterTheta_iff]
      refine ⟨hF₁, hF₂, ?_⟩
      ext i
      have hi := congr_fun hx₂ i
      simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
      linarith
    · simp [stackCols_mulVec]
  · rintro ⟨lam, hbox, hF, hx⟩
    rw [eq_sumElim_split lam] at hbox hF hx
    rw [inUnitBox_sumElim_iff] at hbox
    rw [czInterF_mulVec_eq_czInterTheta_iff] at hF
    rw [stackCols_mulVec, zero_mulVec, add_zero] at hx
    rcases hbox with ⟨hbox₁, hbox₂⟩
    rcases hF with ⟨hF₁, hF₂, hG⟩
    refine ⟨⟨lam ∘ Sum.inl, hbox₁, hF₁, hx⟩, ⟨lam ∘ Sum.inr, hbox₂, hF₂, ?_⟩⟩
    rw [hx]
    ext i
    have hi := congr_fun hG i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith

/-- Unconstrained zonotope $\langle c, G, [\;], [\;] \rangle = \{x = c + G \lambda :
\|\lambda\|_\infty \le 1\}$ represented as a constrained zonotope with empty equality rows
(`chapters/2_preliminaries.tex:81-82`). -/
def zonotopeSet [Fintype D] (c : n → ℝ) (G : Matrix n D ℝ) : Set (n → ℝ) :=
  constrainedZonotope c G (0 : Matrix Empty D ℝ) Empty.elim

lemma zonotopeSet_def [Fintype D] (c : n → ℝ) (G : Matrix n D ℝ) :
    zonotopeSet c G = constrainedZonotope c G (0 : Matrix Empty D ℝ) Empty.elim := by rfl

@[simp]
lemma mem_zonotopeSet_iff [Fintype D] (c : n → ℝ) (G : Matrix n D ℝ) (x : n → ℝ) :
    x ∈ zonotopeSet c G ↔ ∃ lam : D → ℝ, inUnitBox lam ∧ x = c + G *ᵥ lam := by
  simp only [zonotopeSet, mem_constrainedZonotope_iff]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  have hEmpty : (0 : Matrix Empty D ℝ) *ᵥ lam = Empty.elim := by
    ext i
    exact i.elim
  simp [hEmpty]

/-- Exact bridge between symmetric constrained-zonotope form `zonotopeSet c G`
($c + G [-1, 1]^D$) and canonical `Convex.zonotope Finset.univ (fun j i ↦ 2 * G i j)`
(`PaperLib.Geometry.Convex.Zonotope`). -/
theorem zonotopeSet_eq_translate_convex_zonotope [Fintype D] (c : n → ℝ) (G : Matrix n D ℝ) :
    zonotopeSet c G =
      (fun y : n → ℝ ↦ y + (c - ∑ j : D, fun i ↦ G i j)) ''
        Convex.zonotope (Finset.univ : Finset D) (fun j i ↦ 2 * G i j) := by
  ext x
  simp only [mem_zonotopeSet_iff, Set.mem_image, Convex.mem_zonotope_iff, Finset.mem_univ,
    true_implies, inUnitBox_iff]
  constructor
  · rintro ⟨lam, hbox, rfl⟩
    refine ⟨∑ j : D, ((lam j + 1) / 2) • (fun i ↦ 2 * G i j),
      ⟨fun j ↦ (lam j + 1) / 2, fun j ↦ ?_, rfl⟩, ?_⟩
    · have h := abs_le.mp (hbox j)
      exact ⟨by linarith, by linarith⟩
    · ext i
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mulVec, dotProduct]
      have hsum : (∑ j : D, (lam j + 1) / 2 * (2 * G i j)) - (∑ j : D, G i j) =
          ∑ j : D, G i j * lam j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨fun j ↦ 2 * a j - 1, fun j ↦ ?_, ?_⟩
    · have hj := ha j
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · ext i
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mulVec, dotProduct]
      have hsum : (∑ j : D, a j * (2 * G i j)) - (∑ j : D, G i j) =
          ∑ j : D, G i j * (2 * a j - 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith

/-- Every unconstrained zonotope `zonotopeSet c G` is a convex polytope (`Convex.IsPolytope`). -/
theorem isPolytope_zonotopeSet [Fintype D] (c : n → ℝ) (G : Matrix n D ℝ) :
    Convex.IsPolytope (zonotopeSet c G) := by
  rw [zonotopeSet_eq_translate_convex_zonotope]
  exact (Convex.isPolytope_zonotope Finset.univ (fun j i ↦ 2 * G i j)).translate _

/-- Closed-loop state constraint set $\overline{\mathcal{X}} = \mathcal{X} \cap \{x : K x \in
\mathcal{U}\}$ in constrained-zonotope form `\eqref{eq:x_constr_zon}`: for unconstrained
zonotopes $\mathcal{X} = \langle c, G, [\;], [\;] \rangle$ and
$\mathcal{U} = \langle c_U, G_U, [\;], [\;] \rangle$,
$\overline{\mathcal{X}} = \left\langle c, \begin{bmatrix} G & 0 \end{bmatrix},
\begin{bmatrix} K G & -G_U \end{bmatrix}, c_U - K c \right\rangle$. -/
theorem closedLoopConstraintSet_zonotope [Fintype n] [Fintype D₁] [Fintype D₂]
    (c : n → ℝ) (G : Matrix n D₁ ℝ) (c_U : m → ℝ) (G_U : Matrix m D₂ ℝ) (K : Matrix m n ℝ) :
    closedLoopConstraintSet (zonotopeSet c G) (zonotopeSet c_U G_U) K =
      constrainedZonotope c (stackCols G (0 : Matrix n D₂ ℝ))
        (stackCols (K * G) (-G_U)) (c_U - K *ᵥ c) := by
  ext x
  simp only [mem_closedLoopConstraintSet_iff, mem_zonotopeSet_iff, mem_constrainedZonotope_iff]
  constructor
  · rintro ⟨⟨lam₁, hbox₁, rfl⟩, ⟨lam₂, hbox₂, hKx⟩⟩
    refine ⟨Sum.elim lam₁ lam₂, (inUnitBox_sumElim_iff _ _).2 ⟨hbox₁, hbox₂⟩, ?_, ?_⟩
    · rw [stackCols_mulVec, neg_mulVec, ← mulVec_mulVec]
      rw [mulVec_add] at hKx
      ext i
      have hi := congr_fun hKx i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hi ⊢
      linarith
    · simp [stackCols_mulVec]
  · rintro ⟨lam, hbox, hF, hx⟩
    rw [eq_sumElim_split lam] at hbox hF hx
    rw [inUnitBox_sumElim_iff] at hbox
    rw [stackCols_mulVec, neg_mulVec, ← mulVec_mulVec] at hF
    rw [stackCols_mulVec, zero_mulVec, add_zero] at hx
    rcases hbox with ⟨hbox₁, hbox₂⟩
    refine ⟨⟨lam ∘ Sum.inl, hbox₁, hx⟩, ⟨lam ∘ Sum.inr, hbox₂, ?_⟩⟩
    rw [hx, mulVec_add]
    ext i
    have hi := congr_fun hF i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hi ⊢
    linarith

/-- Recursive constrained-zonotope MPI step `\eqref{eq:mpi_constr_zon}`: when $A_\circ$ is
invertible with inverse $A_\circ^{-1}$ ($A_\circ A_\circ^{-1} = I_n$ and
$A_\circ^{-1} A_\circ = I_n$) and $\Omega_k = \langle c_k, G_k, F_k, \theta_k \rangle$,
$\overline{\mathcal{X}} = \langle c, G, F, \theta \rangle$, the successor set
$\Omega_{k+1} = A_\circ^{-1} \Omega_k \cap \overline{\mathcal{X}}$ is given by
$\left\langle A_\circ^{-1} c_k, \begin{bmatrix} A_\circ^{-1} G_k & 0 \end{bmatrix},
\begin{bmatrix} F_k & 0 \\ 0 & F \\ A_\circ^{-1} G_k & -G \end{bmatrix},
\begin{bmatrix} \theta_k \\ \theta \\ c - A_\circ^{-1} c_k \end{bmatrix} \right\rangle$. -/
theorem mpiStep_constrainedZonotope [Fintype n] [DecidableEq n] [Fintype D₁] [Fintype D₂]
    (A₀ A₀_inv : Matrix n n ℝ) (hL : A₀_inv * A₀ = 1) (hR : A₀ * A₀_inv = 1)
    (c_k : n → ℝ) (G_k : Matrix n D₁ ℝ) (F_k : Matrix p₁ D₁ ℝ) (θ_k : p₁ → ℝ)
    (c : n → ℝ) (G : Matrix n D₂ ℝ) (F : Matrix p₂ D₂ ℝ) (θ : p₂ → ℝ) :
    {x | A₀ *ᵥ x ∈ constrainedZonotope c_k G_k F_k θ_k} ∩ constrainedZonotope c G F θ =
      constrainedZonotope (A₀_inv *ᵥ c_k) (stackCols (A₀_inv * G_k) (0 : Matrix n D₂ ℝ))
        (czInterF F_k F (A₀_inv * G_k) G) (czInterTheta θ_k θ (A₀_inv *ᵥ c_k) c) := by
  have hpre : {x | A₀ *ᵥ x ∈ constrainedZonotope c_k G_k F_k θ_k} =
      constrainedZonotope (A₀_inv *ᵥ c_k) (A₀_inv * G_k) F_k θ_k := by
    ext x
    simp only [mem_ofPred_eq, mem_constrainedZonotope_iff]
    refine exists_congr fun lam ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    constructor
    · intro hAx
      have h := congr_arg (A₀_inv *ᵥ ·) hAx
      simpa [mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, hL] using h
    · intro hx
      have h := congr_arg (A₀ *ᵥ ·) hx
      simpa [mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, hR] using h
  rw [hpre, constrainedZonotope_inter]

/-- Singular-compatible constrained-zonotope MPI step without requiring $A_\circ$ to be
invertible: $\{x : A_\circ x \in \Omega_k\} \cap \overline{\mathcal{X}}$ computed via forward
pullback intersection (`constrainedZonotope_inter_preimage`) with $\overline{\mathcal{X}}$ as
the first argument. -/
theorem mpiStep_constrainedZonotope_of_singular [Fintype n] [Fintype D₁] [Fintype D₂]
    (A₀ : Matrix n n ℝ)
    (c_k : n → ℝ) (G_k : Matrix n D₁ ℝ) (F_k : Matrix p₁ D₁ ℝ) (θ_k : p₁ → ℝ)
    (c : n → ℝ) (G : Matrix n D₂ ℝ) (F : Matrix p₂ D₂ ℝ) (θ : p₂ → ℝ) :
    {x | A₀ *ᵥ x ∈ constrainedZonotope c_k G_k F_k θ_k} ∩ constrainedZonotope c G F θ =
      constrainedZonotope c (stackCols G (0 : Matrix n D₁ ℝ))
        (czInterF F F_k (A₀ * G) G_k) (czInterTheta θ θ_k (A₀ *ᵥ c) c_k) := by
  rw [Set.inter_comm]
  exact constrainedZonotope_inter_preimage A₀ c G F θ c_k G_k F_k θ_k

end ConstrainedZonotope

end Papers.arxiv_2603_17686
