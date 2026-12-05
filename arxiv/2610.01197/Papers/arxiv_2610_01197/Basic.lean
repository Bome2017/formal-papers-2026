module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kübra Tanınmış, Elisabeth Gaar, Jon
   Lee, Ivana Ljubić, Markus Sinnl, "On solving integer bilevel optimization problems with a
   non-convex quadratic follower objective function using disjunctive cuts", arXiv:2610.01197,
   https://arxiv.org/abs/2610.01197v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Problem Formulation and Single-Level Relaxations for ILP-QILP Bilevel Optimization

This module formalizes the optimistic integer bilevel optimization problem with linear leader and
possibly non-convex quadratic follower objective (ILP-QILP BOP), its value function reformulation,
and its single-level relaxations from Sections 1 and 2.1 of Tanınmış, Gaar, Lee, Ljubić, and Sinnl
(`arXiv:2610.01197`).

## Main declarations

- `ILPQILP`: problem data `(c, d, M, N, h, A, B, f, ℓ, u, R, g)` with symmetric integer matrix `R`.
- `ILPQILP.leaderObj`, `ILPQILP.q`, `ILPQILP.qInt`, `ILPQILP.q_add_sub_q`,
  `ILPQILP.qInt_add_sub_qInt`: leader linear objective and follower quadratic objective with exact
  increment identities.
- `ILPQILP.IsLinkingConstraint`: lower-level constraints with nonzero leader row `A i ≠ 0`.
- `ILPQILP.followerFeasible`, `ILPQILP.followerOpt`, `ILPQILP.valueFun`: follower feasible region
  `Y(x)`, optimal response set `Ω(x)`, and lower-level value function `Φ(x)`.
- `ILPQILP.slrRel`, `ILPQILP.slr`, `ILPQILP.feasibleSet`, `ILPQILP.vfrFeasibleSet`,
  `ILPQILP.vfrFeasibleSet_eq_feasibleSet`: LP relaxation `ccrSLR`, integer single-level relaxation
  `SLR`, bilevel-feasible region `F`, and equivalence with the value function reformulation.
- `ILPQILP.IsBilevelFeasible`, `ILPQILP.IsInfeasible`, `ILPQILP.IsBilevelInfeasible`,
  `ILPQILP.IsBilevelFree`, `ILPQILP.IsBilevelOptimal`: feasibility, bilevel-infeasibility,
  bilevel-freeness, and global optimality predicates.
- `ILPQILP.IsBoundedSLR`, `ILPQILP.isConvexPolyhedron_slrRel`, `ILPQILP.isCompact_slrRel`,
  `ILPQILP.exists_intBox_slrRel`, `ILPQILP.finite_slr`: polyhedrality and boundedness properties of
  `ccrSLR` and `SLR`.

## Source correspondence

- `\label{bilevelProblem}` and `\label{llProblem}` (`arxiv.tex` lines 168–206): `ILPQILP`,
  `ILPQILP.leaderObj`, `ILPQILP.q`, `ILPQILP.qInt`, `ILPQILP.IsLinkingConstraint`,
  `ILPQILP.followerFeasible`, `ILPQILP.followerOpt`, `ILPQILP.IsBilevelOptimal`.
- `\label{sec:notation}` and `\label{vfr}` (`arxiv.tex` lines 243–283): `ILPQILP.valueFun`,
  `ILPQILP.vfrFeasibleSet`, `ILPQILP.vfrFeasibleSet_eq_feasibleSet`, `ILPQILP.slrRel`,
  `ILPQILP.slr`, `ILPQILP.feasibleSet`, `ILPQILP.IsBilevelFeasible`, `ILPQILP.IsInfeasible`,
  `ILPQILP.IsBilevelInfeasible`, `ILPQILP.IsBilevelFree`.
- `\label{as:bounded}` (`arxiv.tex` lines 285–287, Assumption 1): `ILPQILP.IsBoundedSLR`,
  `ILPQILP.isConvexPolyhedron_slrRel`, `ILPQILP.isCompact_slrRel`,
  `ILPQILP.exists_intBox_slrRel`, `ILPQILP.finite_slr`.
- `\label{eq:reformulation}` (`arxiv.tex` lines 366–370): `ILPQILP.q_add_sub_q`,
  `ILPQILP.qInt_add_sub_qInt`.

## Formalization Notes

None in Sections 1–2.1 (see `BilevelFreeSets.lean` and `README.md#formalization-notes` regarding
zero-row boundary cases
in Corollary 4).
-/

public section

namespace Papers.arxiv_2610_01197

open scoped Matrix
open Set

/-! ### Problem data and objective functions -/

/-- Optimistic integer bilevel optimization problem data with `n₁` integer leader variables, `n₂`
integer follower variables, `m₁` upper-level linear constraints, `m₂` lower-level linear
constraints, linear leader objective, and symmetric integer quadratic follower objective. -/
structure ILPQILP (n₁ n₂ m₁ m₂ : ℕ) where
  /-- Leader objective coefficients on the leader variables `x`. -/
  c : Fin n₁ → ℝ
  /-- Leader objective coefficients on the follower variables `y`. -/
  d : Fin n₂ → ℝ
  /-- Upper-level constraint matrix on the leader variables `x`. -/
  M : Matrix (Fin m₁) (Fin n₁) ℝ
  /-- Upper-level constraint matrix on the follower variables `y`. -/
  N : Matrix (Fin m₁) (Fin n₂) ℝ
  /-- Upper-level constraint right-hand side vector `h`. -/
  h : Fin m₁ → ℝ
  /-- Lower-level constraint matrix on the leader variables `x`. -/
  A : Matrix (Fin m₂) (Fin n₁) ℤ
  /-- Lower-level constraint matrix on the follower variables `y`. -/
  B : Matrix (Fin m₂) (Fin n₂) ℤ
  /-- Lower-level constraint right-hand side vector `f`. -/
  f : Fin m₂ → ℤ
  /-- Integer lower bounds `ℓ` on the follower variables `y`. -/
  ℓ : Fin n₂ → ℤ
  /-- Integer upper bounds `u` on the follower variables `y`. -/
  u : Fin n₂ → ℤ
  /-- Symmetric integer quadratic matrix `R` of the follower objective. -/
  R : Matrix (Fin n₂) (Fin n₂) ℤ
  /-- Integer linear coefficient vector `g` of the follower objective. -/
  g : Fin n₂ → ℤ
  /-- Symmetry of the quadratic follower matrix `R`. -/
  R_symm : Rᵀ = R

section CoreDefs

variable {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)

/-- Leader linear objective function `cᵀ x + dᵀ y` on `(Fin n₁ → ℝ) × (Fin n₂ → ℝ)`. -/
def ILPQILP.leaderObj (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : ℝ :=
  P.c ⬝ᵥ z.1 + P.d ⬝ᵥ z.2

lemma ILPQILP.leaderObj_def (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    P.leaderObj z = P.c ⬝ᵥ z.1 + P.d ⬝ᵥ z.2 := by
  rfl

@[simp]
lemma ILPQILP.leaderObj_apply (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    P.leaderObj z = P.c ⬝ᵥ z.1 + P.d ⬝ᵥ z.2 := by
  rfl

/-- Follower quadratic objective function `q(y) = yᵀ R y + gᵀ y` evaluated on `ℝ^{n₂}`. -/
def ILPQILP.q (y : Fin n₂ → ℝ) : ℝ :=
  y ⬝ᵥ ((P.R.map Int.cast) *ᵥ y) + (Pi.intCastAddMonoidHom (Fin n₂) P.g) ⬝ᵥ y

lemma ILPQILP.q_def (y : Fin n₂ → ℝ) :
    P.q y = y ⬝ᵥ ((P.R.map Int.cast) *ᵥ y) + (Pi.intCastAddMonoidHom (Fin n₂) P.g) ⬝ᵥ y := by
  rfl

/-- Integer-valued follower quadratic objective `qInt(y) = yᵀ R y + gᵀ y` on `ℤ^{n₂}`. -/
def ILPQILP.qInt (y : Fin n₂ → ℤ) : ℤ :=
  y ⬝ᵥ (P.R *ᵥ y) + P.g ⬝ᵥ y

lemma ILPQILP.qInt_def (y : Fin n₂ → ℤ) :
    P.qInt y = y ⬝ᵥ (P.R *ᵥ y) + P.g ⬝ᵥ y := by
  rfl

/-- Evaluating `P.q` on the cast of an integer vector `y` casts `P.qInt y` to `ℝ`. -/
@[simp]
theorem ILPQILP.q_intCast (y : Fin n₂ → ℤ) :
    P.q (Pi.intCastAddMonoidHom (Fin n₂) y) = (P.qInt y : ℝ) := by
  simp only [ILPQILP.q, ILPQILP.qInt, dotProduct, Matrix.mulVec, Matrix.map_apply,
    Pi.intCastAddMonoidHom_apply]
  push_cast
  rfl

/-- Exact quadratic increment identity `qInt(y + Δy) - qInt(y) = Δyᵀ R Δy + 2 Δyᵀ R y + gᵀ Δy`
over `ℤ^{n₂}` using symmetry `Rᵀ = R`. -/
theorem ILPQILP.qInt_add_sub_qInt (y Δy : Fin n₂ → ℤ) :
    P.qInt (y + Δy) - P.qInt y =
      Δy ⬝ᵥ (P.R *ᵥ Δy) + 2 * (Δy ⬝ᵥ (P.R *ᵥ y)) + P.g ⬝ᵥ Δy := by
  have hcross : y ⬝ᵥ (P.R *ᵥ Δy) = Δy ⬝ᵥ (P.R *ᵥ y) := by
    calc
      y ⬝ᵥ (P.R *ᵥ Δy) = (y ᵥ* P.R) ⬝ᵥ Δy := Matrix.dotProduct_mulVec y P.R Δy
      _ = (P.Rᵀ *ᵥ y) ⬝ᵥ Δy := by rw [Matrix.mulVec_transpose]
      _ = (P.R *ᵥ y) ⬝ᵥ Δy := by rw [P.R_symm]
      _ = Δy ⬝ᵥ (P.R *ᵥ y) := dotProduct_comm _ _
  simp only [ILPQILP.qInt, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hcross]
  ring

/-- Exact quadratic increment identity `q(y + Δy) - q(y) = 2 Δyᵀ R y + Δyᵀ R Δy + gᵀ Δy` over
`ℝ^{n₂}` using symmetry `Rᵀ = R`. -/
theorem ILPQILP.q_add_sub_q (y Δy : Fin n₂ → ℝ) :
    P.q (y + Δy) - P.q y =
      2 * (Δy ⬝ᵥ ((P.R.map Int.cast) *ᵥ y)) +
        Δy ⬝ᵥ ((P.R.map Int.cast) *ᵥ Δy) +
        (Pi.intCastAddMonoidHom (Fin n₂) P.g) ⬝ᵥ Δy := by
  let Rr : Matrix (Fin n₂) (Fin n₂) ℝ := P.R.map Int.cast
  have hRsymm : Rrᵀ = Rr := by
    ext i j
    have hij := congr_fun (congr_fun P.R_symm i) j
    simpa [Rr] using congrArg (Int.cast : ℤ → ℝ) hij
  have hcross : y ⬝ᵥ (Rr *ᵥ Δy) = Δy ⬝ᵥ (Rr *ᵥ y) := by
    calc
      y ⬝ᵥ (Rr *ᵥ Δy) = (y ᵥ* Rr) ⬝ᵥ Δy := Matrix.dotProduct_mulVec y Rr Δy
      _ = (Rrᵀ *ᵥ y) ⬝ᵥ Δy := by rw [Matrix.mulVec_transpose]
      _ = (Rr *ᵥ y) ⬝ᵥ Δy := by rw [hRsymm]
      _ = Δy ⬝ᵥ (Rr *ᵥ y) := dotProduct_comm _ _
  simp only [ILPQILP.q]
  change (y + Δy) ⬝ᵥ (Rr *ᵥ (y + Δy)) + (Pi.intCastAddMonoidHom (Fin n₂) P.g) ⬝ᵥ (y + Δy) -
      (y ⬝ᵥ (Rr *ᵥ y) + (Pi.intCastAddMonoidHom (Fin n₂) P.g) ⬝ᵥ y) =
    2 * (Δy ⬝ᵥ (Rr *ᵥ y)) + Δy ⬝ᵥ (Rr *ᵥ Δy) +
      (Pi.intCastAddMonoidHom (Fin n₂) P.g) ⬝ᵥ Δy
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add, hcross]
  ring

/-- A lower-level constraint row `i` is a linking constraint if at least one leader variable
appears with a nonzero coefficient (`A i ≠ 0`). -/
def ILPQILP.IsLinkingConstraint (i : Fin m₂) : Prop :=
  P.A i ≠ 0

lemma ILPQILP.isLinkingConstraint_def (i : Fin m₂) :
    P.IsLinkingConstraint i = (P.A i ≠ 0) := by
  rfl

@[simp]
lemma ILPQILP.isLinkingConstraint_iff {i : Fin m₂} :
    P.IsLinkingConstraint i ↔ P.A i ≠ 0 := by
  rfl

/-! ### Follower feasible set, optimal responses, and value function -/

/-- Follower integer feasible set `Y(x) = {y ∈ ℤ^{n₂} | A x + B y ≥ f ∧ ℓ ≤ y ≤ u}` for a given
leader decision `x ∈ ℤ^{n₁}`. -/
def ILPQILP.followerFeasible (x : Fin n₁ → ℤ) : Set (Fin n₂ → ℤ) :=
  {y | (∀ i, P.f i ≤ (P.A *ᵥ x) i + (P.B *ᵥ y) i) ∧ (∀ j, P.ℓ j ≤ y j ∧ y j ≤ P.u j)}

lemma ILPQILP.followerFeasible_def (x : Fin n₁ → ℤ) :
    P.followerFeasible x =
      {y | (∀ i, P.f i ≤ (P.A *ᵥ x) i + (P.B *ᵥ y) i) ∧ (∀ j, P.ℓ j ≤ y j ∧ y j ≤ P.u j)} := by
  rfl

@[simp]
lemma ILPQILP.mem_followerFeasible_iff {x : Fin n₁ → ℤ} {y : Fin n₂ → ℤ} :
    y ∈ P.followerFeasible x ↔
      (∀ i, P.f i ≤ (P.A *ᵥ x) i + (P.B *ᵥ y) i) ∧ (∀ j, P.ℓ j ≤ y j ∧ y j ≤ P.u j) := by
  rfl

/-- For every `x ∈ ℤ^{n₁}`, the follower feasible set `Y(x)` is finite because `ℓ ≤ y ≤ u`. -/
theorem ILPQILP.finite_followerFeasible (x : Fin n₁ → ℤ) :
    (P.followerFeasible x).Finite := by
  have hsub : P.followerFeasible x ⊆ Set.pi Set.univ fun j ↦ Set.Icc (P.ℓ j) (P.u j) :=
    fun _ hy j _ ↦ hy.2 j
  exact (Set.Finite.pi fun j ↦ Set.finite_Icc (P.ℓ j) (P.u j)).subset hsub

/-- Globally optimal follower response set `Ω(x) ⊆ Y(x)` minimizing `qInt` over `Y(x)`. -/
def ILPQILP.followerOpt (x : Fin n₁ → ℤ) : Set (Fin n₂ → ℤ) :=
  {y ∈ P.followerFeasible x | ∀ y' ∈ P.followerFeasible x, P.qInt y ≤ P.qInt y'}

lemma ILPQILP.followerOpt_def (x : Fin n₁ → ℤ) :
    P.followerOpt x =
      {y ∈ P.followerFeasible x | ∀ y' ∈ P.followerFeasible x, P.qInt y ≤ P.qInt y'} := by
  rfl

@[simp]
lemma ILPQILP.mem_followerOpt_iff {x : Fin n₁ → ℤ} {y : Fin n₂ → ℤ} :
    y ∈ P.followerOpt x ↔
      y ∈ P.followerFeasible x ∧ ∀ y' ∈ P.followerFeasible x, P.qInt y ≤ P.qInt y' := by
  rfl

/-- Whenever `Y(x)` is nonempty, the follower problem attains its global minimum on `Ω(x)`. -/
theorem ILPQILP.exists_followerOpt_of_nonempty {x : Fin n₁ → ℤ}
    (hne : (P.followerFeasible x).Nonempty) :
    (P.followerOpt x).Nonempty := by
  classical
  let s : Finset (Fin n₂ → ℤ) := (P.finite_followerFeasible x).toFinset
  have hsne : s.Nonempty := (Set.Finite.toFinset_nonempty _).mpr hne
  obtain ⟨y, hyMem, hyMin⟩ := s.exists_min_image P.qInt hsne
  exact ⟨y, (Set.Finite.mem_toFinset _).mp hyMem,
    fun y' hy' ↦ hyMin y' ((Set.Finite.mem_toFinset _).mpr hy')⟩

/-- Lower-level value function `Φ(x) : WithTop ℝ` giving the minimum of `q` over `Y(x)`, or `⊤`
when `Y(x)` is empty. -/
noncomputable def ILPQILP.valueFun (x : Fin n₁ → ℤ) : WithTop ℝ := by
  classical
  exact (P.finite_followerFeasible x).toFinset.inf fun y ↦ ((P.qInt y : ℝ) : WithTop ℝ)

/-- For every feasible follower response `y ∈ Y(x)`, `Φ(x) ≤ q(y)`. -/
theorem ILPQILP.valueFun_le_of_mem_followerFeasible {x : Fin n₁ → ℤ} {y : Fin n₂ → ℤ}
    (hy : y ∈ P.followerFeasible x) :
    P.valueFun x ≤ ((P.qInt y : ℝ) : WithTop ℝ) := by
  classical
  exact Finset.inf_le ((Set.Finite.mem_toFinset _).mpr hy)

/-- Characterization of optimal follower responses `y ∈ Ω(x)` via the value function inequality
`q(y) ≤ Φ(x)`. -/
theorem ILPQILP.mem_followerOpt_iff_valueFun {x : Fin n₁ → ℤ} {y : Fin n₂ → ℤ} :
    y ∈ P.followerOpt x ↔
      y ∈ P.followerFeasible x ∧ ((P.qInt y : ℝ) : WithTop ℝ) ≤ P.valueFun x := by
  classical
  constructor
  · rintro ⟨hy, hmin⟩
    refine ⟨hy, ?_⟩
    change ((P.qInt y : ℝ) : WithTop ℝ) ≤
      (P.finite_followerFeasible x).toFinset.inf fun y' ↦ ((P.qInt y' : ℝ) : WithTop ℝ)
    rw [Finset.le_inf_iff]
    intro y' hy'
    exact WithTop.coe_le_coe.mpr (Int.cast_le.mpr (hmin y' ((Set.Finite.mem_toFinset _).mp hy')))
  · rintro ⟨hy, hle⟩
    refine ⟨hy, fun y' hy' ↦ ?_⟩
    have hinf : P.valueFun x ≤ ((P.qInt y' : ℝ) : WithTop ℝ) :=
      P.valueFun_le_of_mem_followerFeasible hy'
    have hreal : (P.qInt y : ℝ) ≤ (P.qInt y' : ℝ) := WithTop.coe_le_coe.mp (hle.trans hinf)
    exact_mod_cast hreal

/-- For `y ∈ Y(x)`, `y` is follower-optimal if and only if `Φ(x) = q(y)`. -/
theorem ILPQILP.valueFun_eq_coe_iff_mem_followerOpt {x : Fin n₁ → ℤ} {y : Fin n₂ → ℤ}
    (hy : y ∈ P.followerFeasible x) :
    P.valueFun x = ((P.qInt y : ℝ) : WithTop ℝ) ↔ y ∈ P.followerOpt x := by
  rw [P.mem_followerOpt_iff_valueFun]
  exact ⟨fun h ↦ ⟨hy, h.symm.le⟩,
    fun ⟨_, hle⟩ ↦ le_antisymm (P.valueFun_le_of_mem_followerFeasible hy) hle⟩

/-! ### Single-level relaxations, value function reformulation, and feasibility predicates -/

/-- Upper-level linear inequality system `M x + N y ≥ h` on `(Fin n₁ → ℝ) × (Fin n₂ → ℝ)`. -/
def ILPQILP.leaderConstr (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : Prop :=
  ∀ i, P.h i ≤ (P.M *ᵥ z.1) i + (P.N *ᵥ z.2) i

lemma ILPQILP.leaderConstr_def (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    P.leaderConstr z = (∀ i, P.h i ≤ (P.M *ᵥ z.1) i + (P.N *ᵥ z.2) i) := by
  rfl

@[simp]
lemma ILPQILP.leaderConstr_iff {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    P.leaderConstr z ↔ ∀ i, P.h i ≤ (P.M *ᵥ z.1) i + (P.N *ᵥ z.2) i := by
  rfl

/-- Continuous lower-level linear inequality system `A x + B y ≥ f` and `ℓ ≤ y ≤ u` on
`(Fin n₁ → ℝ) × (Fin n₂ → ℝ)`. -/
def ILPQILP.followerConstrReal (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : Prop :=
  (∀ i, (P.f i : ℝ) ≤ (P.A.map Int.cast *ᵥ z.1) i + (P.B.map Int.cast *ᵥ z.2) i) ∧
    (∀ j, (P.ℓ j : ℝ) ≤ z.2 j ∧ z.2 j ≤ (P.u j : ℝ))

lemma ILPQILP.followerConstrReal_def (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    P.followerConstrReal z =
      ((∀ i, (P.f i : ℝ) ≤ (P.A.map Int.cast *ᵥ z.1) i + (P.B.map Int.cast *ᵥ z.2) i) ∧
        (∀ j, (P.ℓ j : ℝ) ≤ z.2 j ∧ z.2 j ≤ (P.u j : ℝ))) := by
  rfl

@[simp]
lemma ILPQILP.followerConstrReal_iff {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    P.followerConstrReal z ↔
      (∀ i, (P.f i : ℝ) ≤ (P.A.map Int.cast *ᵥ z.1) i + (P.B.map Int.cast *ᵥ z.2) i) ∧
        (∀ j, (P.ℓ j : ℝ) ≤ z.2 j ∧ z.2 j ≤ (P.u j : ℝ)) := by
  rfl

/-- Integral lattice points `(Fin n₁ → ℤ) × (Fin n₂ → ℤ)` embedded in
`(Fin n₁ → ℝ) × (Fin n₂ → ℝ)`. -/
def intProd (n₁ n₂ : ℕ) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | z.1 ∈ intPoints (Fin n₁) ∧ z.2 ∈ intPoints (Fin n₂)}

lemma intProd_def (n₁ n₂ : ℕ) :
    intProd n₁ n₂ = {z | z.1 ∈ intPoints (Fin n₁) ∧ z.2 ∈ intPoints (Fin n₂)} := by
  rfl

@[simp]
lemma mem_intProd_iff {n₁ n₂ : ℕ} {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ intProd n₁ n₂ ↔ z.1 ∈ intPoints (Fin n₁) ∧ z.2 ∈ intPoints (Fin n₂) := by
  rfl

/-- Continuous LP relaxation `ccrSLR` of the single-level relaxation. -/
def ILPQILP.slrRel : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | P.leaderConstr z ∧ P.followerConstrReal z}

lemma ILPQILP.slrRel_def :
    P.slrRel = {z | P.leaderConstr z ∧ P.followerConstrReal z} := by
  rfl

@[simp]
lemma ILPQILP.mem_slrRel_iff {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.slrRel ↔ P.leaderConstr z ∧ P.followerConstrReal z := by
  rfl

/-- Integer single-level relaxation `SLR = ccrSLR ∩ ℤ^n`. -/
def ILPQILP.slr : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  P.slrRel ∩ intProd n₁ n₂

lemma ILPQILP.slr_def : P.slr = P.slrRel ∩ intProd n₁ n₂ := by
  rfl

@[simp]
lemma ILPQILP.mem_slr_iff {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.slr ↔ z ∈ P.slrRel ∧ z ∈ intProd n₁ n₂ := by
  rfl

/-- Bilevel-feasible region `F` of the optimistic bilevel optimization problem. -/
def ILPQILP.feasibleSet : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | ∃ (x : Fin n₁ → ℤ) (y : Fin n₂ → ℤ),
    z = (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∧
      P.leaderConstr (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∧
      y ∈ P.followerOpt x}

lemma ILPQILP.feasibleSet_def :
    P.feasibleSet =
      {z | ∃ (x : Fin n₁ → ℤ) (y : Fin n₂ → ℤ),
        z = (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∧
          P.leaderConstr (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∧
          y ∈ P.followerOpt x} := by
  rfl

lemma ILPQILP.mem_feasibleSet_iff {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.feasibleSet ↔
      ∃ (x : Fin n₁ → ℤ) (y : Fin n₂ → ℤ),
        z = (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∧
          P.leaderConstr (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∧
          y ∈ P.followerOpt x := by
  rfl

/-- Feasible region of the value function reformulation requiring `(x, y) ∈ SLR` and
`q(y) ≤ Φ(x)`. -/
def ILPQILP.vfrFeasibleSet : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | ∃ (x : Fin n₁ → ℤ) (y : Fin n₂ → ℤ),
    z = (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∧
      P.leaderConstr (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∧
      y ∈ P.followerFeasible x ∧
      (P.q (Pi.intCastAddMonoidHom (Fin n₂) y) : WithTop ℝ) ≤ P.valueFun x}

@[simp]
lemma ILPQILP.mem_vfrFeasibleSet_iff {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.vfrFeasibleSet ↔
      ∃ (x : Fin n₁ → ℤ) (y : Fin n₂ → ℤ),
        z = (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∧
          P.leaderConstr (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∧
          y ∈ P.followerFeasible x ∧
          (P.q (Pi.intCastAddMonoidHom (Fin n₂) y) : WithTop ℝ) ≤ P.valueFun x := by
  rfl

/-- The feasible set of the value function reformulation equals the bilevel-feasible set `F`. -/
theorem ILPQILP.vfrFeasibleSet_eq_feasibleSet : P.vfrFeasibleSet = P.feasibleSet := by
  ext z
  simp only [mem_vfrFeasibleSet_iff, mem_feasibleSet_iff, q_intCast, mem_followerOpt_iff_valueFun]

/-- Equivalence between `followerConstrReal` at integer casts and membership in `Y(x)`. -/
theorem ILPQILP.followerConstrReal_intCast_iff (x : Fin n₁ → ℤ) (y : Fin n₂ → ℤ) :
    P.followerConstrReal
        (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ↔
      y ∈ P.followerFeasible x := by
  simp only [followerConstrReal_iff, mem_followerFeasible_iff, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Pi.intCastAddMonoidHom_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i ↦ by exact_mod_cast h1 i,
      fun j ↦ ⟨by exact_mod_cast (h2 j).1, by exact_mod_cast (h2 j).2⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i ↦ by exact_mod_cast h1 i,
      fun j ↦ ⟨by exact_mod_cast (h2 j).1, by exact_mod_cast (h2 j).2⟩⟩

/-- Every bilevel-feasible solution belongs to `SLR`. -/
theorem ILPQILP.feasibleSet_subset_slr : P.feasibleSet ⊆ P.slr := by
  rintro z ⟨x, y, rfl, hL, hyOpt⟩
  exact ⟨⟨hL, (P.followerConstrReal_intCast_iff x y).mpr hyOpt.1⟩, ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩⟩

/-- Every bilevel-feasible solution is integer-valued. -/
theorem ILPQILP.feasibleSet_subset_intProd : P.feasibleSet ⊆ intProd n₁ n₂ :=
  P.feasibleSet_subset_slr.trans Set.inter_subset_right

/-- A point `(x, y)` is bilevel-feasible if it belongs to `F`. -/
def ILPQILP.IsBilevelFeasible (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : Prop :=
  z ∈ P.feasibleSet

@[simp]
lemma ILPQILP.isBilevelFeasible_iff {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    P.IsBilevelFeasible z ↔ z ∈ P.feasibleSet := by
  rfl

/-- A point `(x, y)` is infeasible for the bilevel optimization problem if it does not belong to
`F`. -/
def ILPQILP.IsInfeasible (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : Prop :=
  z ∉ P.feasibleSet

@[simp]
lemma ILPQILP.isInfeasible_iff {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    P.IsInfeasible z ↔ z ∉ P.feasibleSet := by
  rfl

/-- A point `(x, y)` is bilevel-infeasible if it is feasible for `SLR` but violates lower-level
optimality (`z ∉ F`). -/
def ILPQILP.IsBilevelInfeasible (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : Prop :=
  z ∈ P.slr ∧ z ∉ P.feasibleSet

@[simp]
lemma ILPQILP.isBilevelInfeasible_iff {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    P.IsBilevelInfeasible z ↔ z ∈ P.slr ∧ z ∉ P.feasibleSet := by
  rfl

/-- Bilevel-infeasibility implies infeasibility, and any point outside `SLR` is neither
bilevel-feasible nor bilevel-infeasible. -/
theorem ILPQILP.not_bilevelFeasible_and_not_bilevelInfeasible_of_notMem_slr
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} (hz : z ∉ P.slr) :
    ¬ P.IsBilevelFeasible z ∧ ¬ P.IsBilevelInfeasible z :=
  ⟨fun hf ↦ hz (P.feasibleSet_subset_slr hf), fun hbi ↦ hz hbi.1⟩

/-- Characterization of bilevel-infeasible solutions in terms of integer vectors `(x, y)` admitting
a strictly improving follower response `y' ∈ Y(x)`. -/
theorem ILPQILP.isBilevelInfeasible_iff_exists {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    P.IsBilevelInfeasible z ↔
      ∃ (x : Fin n₁ → ℤ) (y : Fin n₂ → ℤ),
        z = (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∧
          P.leaderConstr (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∧
          y ∈ P.followerFeasible x ∧
          ∃ y' ∈ P.followerFeasible x, P.qInt y' < P.qInt y := by
  constructor
  · rintro ⟨⟨⟨hL, hF⟩, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩⟩, hnot⟩
    have hz : z = (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) :=
      Prod.ext hx.symm hy.symm
    rw [hz] at hL hF
    have hyFeas : y ∈ P.followerFeasible x := (P.followerConstrReal_intCast_iff x y).mp hF
    have hnotOpt : ¬ y ∈ P.followerOpt x := fun hopt ↦ hnot ⟨x, y, hz, hL, hopt⟩
    simp only [mem_followerOpt_iff, not_and, not_forall, not_le] at hnotOpt
    obtain ⟨y', hy', hlt⟩ := hnotOpt hyFeas
    exact ⟨x, y, hz, hL, hyFeas, y', hy', hlt⟩
  · rintro ⟨x, y, rfl, hL, hyFeas, y'', hy'', hlt⟩
    refine ⟨⟨⟨hL, (P.followerConstrReal_intCast_iff x y).mpr hyFeas⟩, ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩⟩, ?_⟩
    rintro ⟨x', y', heq, _, hyOpt⟩
    have hx' : x' = x := by
      ext i
      exact Int.cast_injective (congr_fun (congr_arg Prod.fst heq) i).symm
    have hy'eq : y' = y := by
      ext j
      exact Int.cast_injective (congr_fun (congr_arg Prod.snd heq) j).symm
    subst hx' hy'eq
    have hle := hyOpt.2 y'' hy''
    omega

/-- A set `C ⊆ ℝ^{n₁} × ℝ^{n₂}` is bilevel-free if it contains no bilevel-feasible solution. -/
def ILPQILP.IsBilevelFree (C : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))) : Prop :=
  Disjoint C P.feasibleSet

lemma ILPQILP.isBilevelFree_def (C : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))) :
    P.IsBilevelFree C = Disjoint C P.feasibleSet := by
  rfl

lemma ILPQILP.isBilevelFree_iff {C : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))} :
    P.IsBilevelFree C ↔ ∀ z ∈ C, z ∉ P.feasibleSet :=
  Set.disjoint_left

/-- Global optimality predicate for the optimistic bilevel optimization problem. -/
def ILPQILP.IsBilevelOptimal (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : Prop :=
  z ∈ P.feasibleSet ∧ ∀ z' ∈ P.feasibleSet, P.leaderObj z ≤ P.leaderObj z'

@[simp]
lemma ILPQILP.isBilevelOptimal_iff {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    P.IsBilevelOptimal z ↔
      z ∈ P.feasibleSet ∧ ∀ z' ∈ P.feasibleSet, P.leaderObj z ≤ P.leaderObj z' := by
  rfl

/-! ### Polyhedrality and boundedness of `ccrSLR` -/

/-- Boundedness condition on the LP relaxation `ccrSLR`. -/
def ILPQILP.IsBoundedSLR : Prop :=
  Bornology.IsBounded P.slrRel

@[simp]
lemma ILPQILP.isBoundedSLR_iff : P.IsBoundedSLR ↔ Bornology.IsBounded P.slrRel := by
  rfl

private noncomputable def affLinearConst {n₁ n₂ : ℕ}
    (w₁ : Fin n₁ → ℝ) (w₂ : Fin n₂ → ℝ) (c₀ : ℝ) :
    ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) →ᴬ[ℝ] ℝ :=
  let L : ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) →L[ℝ] ℝ :=
    (∑ j, w₁ j • (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)) +
      (∑ j, w₂ j • (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _))
  L.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ c₀

private lemma affLinearConst_apply {n₁ n₂ : ℕ}
    (w₁ : Fin n₁ → ℝ) (w₂ : Fin n₂ → ℝ) (c₀ : ℝ)
    (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    affLinearConst w₁ w₂ c₀ z = w₁ ⬝ᵥ z.1 + w₂ ⬝ᵥ z.2 + c₀ := by
  simp only [affLinearConst, ContinuousAffineMap.coe_add, Pi.add_apply,
    ContinuousAffineMap.coe_const, Function.const_apply,
    ContinuousLinearMap.coe_toContinuousAffineMap, add_apply, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]

/-- The LP relaxation `ccrSLR` is a convex polyhedron in `(Fin n₁ → ℝ) × (Fin n₂ → ℝ)`. -/
theorem ILPQILP.isConvexPolyhedron_slrRel : TauCeti.IsConvexPolyhedron P.slrRel := by
  let cL (i : Fin m₁) := affLinearConst (-P.M i) (-P.N i) (P.h i)
  let cF (i : Fin m₂) :=
    affLinearConst (fun j ↦ -(P.A i j : ℝ)) (fun j ↦ -(P.B i j : ℝ)) (P.f i : ℝ)
  let cLo (j : Fin n₂) :=
    affLinearConst (0 : Fin n₁ → ℝ) (Pi.single j (-1 : ℝ)) (P.ℓ j : ℝ)
  let cHi (j : Fin n₂) :=
    affLinearConst (0 : Fin n₁ → ℝ) (Pi.single j (1 : ℝ)) (-(P.u j : ℝ))
  let gAll : Fin m₁ ⊕ Fin m₂ ⊕ Fin n₂ ⊕ Fin n₂ →
      (((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) →ᴬ[ℝ] ℝ) :=
    Sum.elim cL (Sum.elim cF (Sum.elim cLo cHi))
  have hEq : P.slrRel = {z | ∀ k, gAll k z ≤ 0} := by
    ext z
    rw [mem_slrRel_iff, leaderConstr_iff, followerConstrReal_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hL, hF, hB⟩ k
      rcases k with i | i | j | j
      · simp only [gAll, Sum.elim_inl, cL, affLinearConst_apply, neg_dotProduct]
        have hi := hL i
        simp only [Matrix.mulVec] at hi
        linarith
      · simp only [gAll, Sum.elim_inr, Sum.elim_inl, cF, affLinearConst_apply,
          dotProduct, neg_mul, Finset.sum_neg_distrib]
        have hi := hF i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hi
        linarith
      · simp only [gAll, Sum.elim_inr, Sum.elim_inr, Sum.elim_inl, cLo, affLinearConst_apply,
          zero_dotProduct, zero_add, single_dotProduct, neg_mul, one_mul]
        linarith [(hB j).1]
      · simp only [gAll, Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, cHi, affLinearConst_apply,
          zero_dotProduct, zero_add, single_dotProduct, one_mul]
        linarith [(hB j).2]
    · intro hk
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩
      · have hi := hk (Sum.inl i)
        simp only [gAll, Sum.elim_inl, cL, affLinearConst_apply, neg_dotProduct] at hi
        simp only [Matrix.mulVec]
        linarith
      · have hi := hk (Sum.inr (Sum.inl i))
        simp only [gAll, Sum.elim_inr, Sum.elim_inl, cF, affLinearConst_apply,
          dotProduct, neg_mul, Finset.sum_neg_distrib] at hi
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        linarith
      · have hj := hk (Sum.inr (Sum.inr (Sum.inl j)))
        simp only [gAll, Sum.elim_inr, Sum.elim_inr, Sum.elim_inl, cLo, affLinearConst_apply,
          zero_dotProduct, zero_add, single_dotProduct, neg_mul, one_mul] at hj
        linarith
      · have hj := hk (Sum.inr (Sum.inr (Sum.inr j)))
        simp only [gAll, Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, cHi, affLinearConst_apply,
          zero_dotProduct, zero_add, single_dotProduct, one_mul] at hj
        linarith
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall gAll

/-- The LP relaxation `ccrSLR` is closed. -/
theorem ILPQILP.isClosed_slrRel : IsClosed P.slrRel :=
  P.isConvexPolyhedron_slrRel.isClosed

/-- Under `IsBoundedSLR`, the LP relaxation `ccrSLR` is compact. -/
theorem ILPQILP.isCompact_slrRel (hbdd : P.IsBoundedSLR) : IsCompact P.slrRel :=
  Metric.isCompact_of_isClosed_isBounded P.isClosed_slrRel hbdd

/-- Under `IsBoundedSLR`, there exist integer lower and upper bounds `xLo ≤ xHi` enclosing the
leader coordinates of every point in `ccrSLR`. -/
theorem ILPQILP.exists_intBox_slrRel (hbdd : P.IsBoundedSLR) :
    ∃ xLo xHi : Fin n₁ → ℤ, (∀ j, xLo j ≤ xHi j) ∧
      ∀ z ∈ P.slrRel, ∀ j, (xLo j : ℝ) ≤ z.1 j ∧ z.1 j ≤ (xHi j : ℝ) := by
  rw [isBoundedSLR_iff, isBounded_iff_forall_norm_le] at hbdd
  obtain ⟨C, hC⟩ := hbdd
  let B : ℤ := ⌈max C 0⌉
  have hB_nn : 0 ≤ B := Int.ceil_nonneg (le_max_right C 0)
  refine ⟨fun _ ↦ -B, fun _ ↦ B, fun _ ↦ by dsimp; omega, fun z hz j ↦ ?_⟩
  have hnorm_z : ‖z‖ ≤ C := hC z hz
  have hnorm_j : |z.1 j| ≤ C := by
    have h1 : ‖z.1 j‖ ≤ ‖z.1‖ := norm_le_pi_norm z.1 j
    have h2 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    simpa [Real.norm_eq_abs] using h1.trans (h2.trans hnorm_z)
  have hCB : C ≤ (B : ℝ) := (le_max_left C 0).trans (Int.le_ceil _)
  have habs : |z.1 j| ≤ (B : ℝ) := hnorm_j.trans hCB
  have hbounds := abs_le.mp habs
  exact ⟨by simpa using hbounds.1, hbounds.2⟩

/-- Under `IsBoundedSLR`, the integer single-level relaxation `SLR` is finite. -/
theorem ILPQILP.finite_slr (hbdd : P.IsBoundedSLR) : P.slr.Finite := by
  obtain ⟨xLo, xHi, _, hbox⟩ := P.exists_intBox_slrRel hbdd
  let f : (Fin n₁ → ℤ) × (Fin n₂ → ℤ) → (Fin n₁ → ℝ) × (Fin n₂ → ℝ) :=
    fun p ↦ (Pi.intCastAddMonoidHom (Fin n₁) p.1, Pi.intCastAddMonoidHom (Fin n₂) p.2)
  let box : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℤ)) :=
    (Set.pi Set.univ fun j ↦ Set.Icc (xLo j) (xHi j)) ×ˢ
      (Set.pi Set.univ fun j ↦ Set.Icc (P.ℓ j) (P.u j))
  have hbox_fin : box.Finite :=
    (Set.Finite.pi fun j ↦ Set.finite_Icc (xLo j) (xHi j)).prod
      (Set.Finite.pi fun j ↦ Set.finite_Icc (P.ℓ j) (P.u j))
  refine (hbox_fin.image f).subset ?_
  rintro z ⟨hzRel, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩⟩
  refine ⟨(x, y), ⟨fun j _ ↦ ?_, fun j _ ↦ ?_⟩, Prod.ext hx hy⟩
  · have hj := hbox z hzRel j
    rw [← hx, Pi.intCastAddMonoidHom_apply] at hj
    exact ⟨Int.cast_le.mp hj.1, Int.cast_le.mp hj.2⟩
  · have hj := hzRel.2.2 j
    rw [← hy, Pi.intCastAddMonoidHom_apply] at hj
    exact ⟨Int.cast_le.mp hj.1, Int.cast_le.mp hj.2⟩

/-- Under `IsBoundedSLR`, the bilevel-feasible set `F` is finite. -/
theorem ILPQILP.finite_feasibleSet (hbdd : P.IsBoundedSLR) : P.feasibleSet.Finite :=
  (P.finite_slr hbdd).subset P.feasibleSet_subset_slr

end CoreDefs

end Papers.arxiv_2610_01197
