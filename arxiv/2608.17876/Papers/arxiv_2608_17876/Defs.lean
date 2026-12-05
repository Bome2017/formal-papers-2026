module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Beck, "Exact and Heuristic Methods
   for $\Gamma$-Robust Min-Max Problems", arXiv:2608.17876, https://arxiv.org/abs/2608.17876.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Robust.BudgetedUncertainty.DiscreteReduction
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing

/-!
# Core Definitions for $\Gamma$-Robust Mixed-Integer Min-Max Problems

Core problem data, mixed-integer upper-level domains, standing assumptions (`Assumption 1`),
and nominal / $\Gamma$-robust bilevel formulations for `\eqref{eq:min-max-prob}`,
`\eqref{eq:rob-min-max}`, `\eqref{eq:gamma-rc}`, and `\eqref{eq:rob-min-max-epi}` of Yasmine Beck,
*Exact and Heuristic Methods for $\Gamma$-Robust Min-Max Problems* (`arXiv:2608.17876`, Section 1).

## Main declarations

- `GammaRobustMinMaxProblem`, `intCoordSet`, `contFeasUpper`, `feasUpper`.
- `HasBinaryLowerDomain`, `HasNonnegDev`, `HasNonemptyLowerLevel`, `jointFeasibleSet`,
  `HasCompactJointFeasible`, `DependsOnlyOn`, `HasBoundedIntLowerLinking`.
- `robustLowerObj`, `robustLowerVal`, `robustLowerOptSet`, `literalRobFeasibleSet`,
  `literalRobOptVal`, `epiFeasibleSet`, `robOptVal`.
-/

namespace Papers.arxiv_2608_17876

public section

open Optimization PaperLib.Optimization
open scoped Matrix

/-- Mixed-integer linear min-max problem data over `nC` continuous and `nD` integer leader
variables, `nY` binary follower variables, and `m` linear constraints `A * x ≥ a`. -/
@[ext]
structure GammaRobustMinMaxProblem (nC nD nY m : ℕ) where
  /-- Upper-level objective vector `c`. -/
  c : (Fin nC ⊕ Fin nD) → ℝ
  /-- Nominal lower-level objective vector `f`. -/
  f : Fin nY → ℝ
  /-- Lower-level objective deviation vector `Δf`. -/
  Δf : Fin nY → ℝ
  /-- Upper-level constraint matrix `A` in `A * x ≥ a`. -/
  A : Matrix (Fin m) (Fin nC ⊕ Fin nD) ℝ
  /-- Upper-level constraint right-hand side `a` in `A * x ≥ a`. -/
  a : Fin m → ℝ
  /-- Lower-level feasible set map `x ↦ Y(x)`. -/
  Y : ((Fin nC ⊕ Fin nD) → ℝ) → Set (Fin nY → ℝ)

/-- The subset of integer-constrained coordinates `Sum.inr j` inside `Fin nC ⊕ Fin nD`. -/
def intCoordSet (nC nD : ℕ) : Set (Fin nC ⊕ Fin nD) := Set.range Sum.inr

lemma intCoordSet_def (nC nD : ℕ) : intCoordSet nC nD = Set.range Sum.inr := by rfl

@[simp, grind =]
lemma mem_intCoordSet_iff (nC nD : ℕ) (i : Fin nC ⊕ Fin nD) :
    i ∈ intCoordSet nC nD ↔ ∃ j : Fin nD, Sum.inr j = i := by rfl

/-- Coordinate-dependence predicate: `Y x` depends only on coordinates `x i` with `i ∈ I`. -/
def DependsOnlyOn {ι β : Type*} (Y : (ι → ℝ) → β) (I : Set ι) : Prop :=
  ∀ x x', (∀ i ∈ I, x i = x' i) → Y x = Y x'

lemma dependsOnlyOn_def {ι β : Type*} (Y : (ι → ℝ) → β) (I : Set ι) :
    DependsOnlyOn Y I = (∀ x x', (∀ i ∈ I, x i = x' i) → Y x = Y x') := by rfl

@[simp, grind =]
lemma dependsOnlyOn_iff {ι β : Type*} (Y : (ι → ℝ) → β) (I : Set ι) :
    DependsOnlyOn Y I ↔ ∀ x x', (∀ i ∈ I, x i = x' i) → Y x = Y x' := by rfl

/-- If `DependsOnlyOn Y I` and `x, x'` agree on `I`, then `Y x = Y x'`. -/
lemma DependsOnlyOn.eq_of_agree_on {ι β : Type*} {Y : (ι → ℝ) → β} {I : Set ι}
    (hdep : DependsOnlyOn Y I) {x x' : ι → ℝ} (hagree : ∀ i ∈ I, x i = x' i) : Y x = Y x' :=
  hdep x x' hagree

/-- $\Gamma$-robust lower-level objective `f ⬝ᵥ y - discreteBudgetMax Γ (fun i ↦ Δf i * y i)`. -/
noncomputable def robustLowerObj {nY : ℕ} (f Δf : Fin nY → ℝ) (Γ : ℕ) (y : Fin nY → ℝ) : ℝ :=
  f ⬝ᵥ y - discreteBudgetMax Γ (fun i ↦ Δf i * y i)

lemma robustLowerObj_def {nY : ℕ} (f Δf : Fin nY → ℝ) (Γ : ℕ) (y : Fin nY → ℝ) :
    robustLowerObj f Δf Γ y = f ⬝ᵥ y - discreteBudgetMax Γ (fun i ↦ Δf i * y i) := by rfl

@[simp, grind =]
lemma robustLowerObj_apply {nY : ℕ} (f Δf : Fin nY → ℝ) (Γ : ℕ) (y : Fin nY → ℝ) :
    robustLowerObj f Δf Γ y = f ⬝ᵥ y - discreteBudgetMax Γ (fun i ↦ Δf i * y i) := by rfl

namespace GammaRobustMinMaxProblem

variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)

/-- Continuous relaxation `\bar{X} = {x | A * x ≥ a}` of the upper-level feasible set. -/
def contFeasUpper : Set ((Fin nC ⊕ Fin nD) → ℝ) := (-P.A).halfspacePolyhedron (-P.a)

lemma contFeasUpper_def : P.contFeasUpper = (-P.A).halfspacePolyhedron (-P.a) := by rfl

@[simp, grind =]
lemma mem_contFeasUpper_iff {x : (Fin nC ⊕ Fin nD) → ℝ} :
    x ∈ P.contFeasUpper ↔ P.a ≤ P.A *ᵥ x := by
  rw [contFeasUpper_def, Matrix.mem_halfspacePolyhedron_iff, Matrix.neg_mulVec, neg_le_neg_iff]

/-- Upper-level mixed-integer feasible set `X = {x ∈ ℝ^{nC} × ℤ^{nD} | A * x ≥ a}`. -/
def feasUpper : Set ((Fin nC ⊕ Fin nD) → ℝ) :=
  P.contFeasUpper ∩ mixedIntPoints (intCoordSet nC nD)

lemma feasUpper_def : P.feasUpper = P.contFeasUpper ∩ mixedIntPoints (intCoordSet nC nD) := by rfl

@[simp, grind =]
lemma mem_feasUpper_iff {x : (Fin nC ⊕ Fin nD) → ℝ} :
    x ∈ P.feasUpper ↔ P.a ≤ P.A *ᵥ x ∧ ∀ j : Fin nD, ∃ z : ℤ, (z : ℝ) = x (Sum.inr j) := by
  simp only [feasUpper_def, Set.mem_inter_iff, mem_contFeasUpper_iff, mem_mixedIntPoints_iff,
    mem_intCoordSet_iff]
  exact and_congr_right' ⟨fun h j ↦ h (Sum.inr j) ⟨j, rfl⟩, fun h i ⟨j, hij⟩ ↦ hij ▸ h j⟩

/-- Every lower-level feasible set `P.Y x` consists of binary vectors in `{0, 1}^{nY}`. -/
def HasBinaryLowerDomain : Prop := ∀ x, ∀ y ∈ P.Y x, IsBinaryVec y

lemma hasBinaryLowerDomain_def :
    P.HasBinaryLowerDomain = (∀ x, ∀ y ∈ P.Y x, IsBinaryVec y) := by rfl

@[simp, grind =]
lemma hasBinaryLowerDomain_iff :
    P.HasBinaryLowerDomain ↔ ∀ x, ∀ y ∈ P.Y x, IsBinaryVec y := by rfl

/-- Every uncertainty deviation coefficient `P.Δf i` is nonnegative. -/
def HasNonnegDev : Prop := ∀ i : Fin nY, 0 ≤ P.Δf i

lemma hasNonnegDev_def : P.HasNonnegDev = (∀ i : Fin nY, 0 ≤ P.Δf i) := by rfl

@[simp, grind =]
lemma hasNonnegDev_iff : P.HasNonnegDev ↔ ∀ i : Fin nY, 0 ≤ P.Δf i := by rfl

/-- Upper-level feasibility forces every lower-level feasible set `P.Y x` to be nonempty. -/
def HasNonemptyLowerLevel : Prop := ∀ x ∈ P.feasUpper, (P.Y x).Nonempty

lemma hasNonemptyLowerLevel_def :
    P.HasNonemptyLowerLevel = (∀ x ∈ P.feasUpper, (P.Y x).Nonempty) := by rfl

@[simp, grind =]
lemma hasNonemptyLowerLevel_iff :
    P.HasNonemptyLowerLevel ↔ ∀ x ∈ P.feasUpper, (P.Y x).Nonempty := by rfl

/-- Joint upper- and lower-level feasible set `{(x, y) | x ∈ P.feasUpper ∧ y ∈ P.Y x}`. -/
def jointFeasibleSet : Set (((Fin nC ⊕ Fin nD) → ℝ) × (Fin nY → ℝ)) :=
  {p | p.1 ∈ P.feasUpper ∧ p.2 ∈ P.Y p.1}

lemma jointFeasibleSet_def :
    P.jointFeasibleSet = {p | p.1 ∈ P.feasUpper ∧ p.2 ∈ P.Y p.1} := by rfl

@[simp, grind =]
lemma mem_jointFeasibleSet_iff {p : ((Fin nC ⊕ Fin nD) → ℝ) × (Fin nY → ℝ)} :
    p ∈ P.jointFeasibleSet ↔ p.1 ∈ P.feasUpper ∧ p.2 ∈ P.Y p.1 := by rfl

/-- Nonemptiness and compactness of the joint feasible set `P.jointFeasibleSet`. -/
def HasCompactJointFeasible : Prop := P.jointFeasibleSet.Nonempty ∧ IsCompact P.jointFeasibleSet

lemma hasCompactJointFeasible_def :
    P.HasCompactJointFeasible = (P.jointFeasibleSet.Nonempty ∧ IsCompact P.jointFeasibleSet) := by
  rfl

@[simp, grind =]
lemma hasCompactJointFeasible_iff :
    P.HasCompactJointFeasible ↔ P.jointFeasibleSet.Nonempty ∧ IsCompact P.jointFeasibleSet := by
  rfl

/-- All leader coordinates `I` appearing in `P.Y` are bounded integers on `P.feasUpper`. -/
def HasBoundedIntLowerLinking (I : Set (Fin nC ⊕ Fin nD)) : Prop :=
  I ⊆ intCoordSet nC nD ∧ DependsOnlyOn P.Y I ∧
    ∀ i ∈ I, Bornology.IsBounded ((fun x ↦ x i) '' P.feasUpper)

lemma hasBoundedIntLowerLinking_def (I : Set (Fin nC ⊕ Fin nD)) :
    P.HasBoundedIntLowerLinking I = (I ⊆ intCoordSet nC nD ∧ DependsOnlyOn P.Y I ∧
      ∀ i ∈ I, Bornology.IsBounded ((fun x ↦ x i) '' P.feasUpper)) := by rfl

@[simp, grind =]
lemma hasBoundedIntLowerLinking_iff (I : Set (Fin nC ⊕ Fin nD)) :
    P.HasBoundedIntLowerLinking I ↔ I ⊆ intCoordSet nC nD ∧ DependsOnlyOn P.Y I ∧
      ∀ i ∈ I, Bornology.IsBounded ((fun x ↦ x i) '' P.feasUpper) := by rfl

/-- $\Gamma$-robust lower-level optimal-value function `\Phi_{\mathrm{rob}}(x)`. -/
noncomputable def robustLowerVal (Γ : ℕ) (x : (Fin nC ⊕ Fin nD) → ℝ) : ℝ :=
  sSup (robustLowerObj P.f P.Δf Γ '' P.Y x)

lemma robustLowerVal_def (Γ : ℕ) (x : (Fin nC ⊕ Fin nD) → ℝ) :
    P.robustLowerVal Γ x = sSup (robustLowerObj P.f P.Δf Γ '' P.Y x) := by rfl

/-- Set `S_\Gamma(x)` of optimal solutions to the $\Gamma$-robust lower-level problem at `x`. -/
def robustLowerOptSet (Γ : ℕ) (x : (Fin nC ⊕ Fin nD) → ℝ) : Set (Fin nY → ℝ) :=
  {y ∈ P.Y x | robustLowerObj P.f P.Δf Γ y = P.robustLowerVal Γ x}

lemma robustLowerOptSet_def (Γ : ℕ) (x : (Fin nC ⊕ Fin nD) → ℝ) :
    P.robustLowerOptSet Γ x =
      {y ∈ P.Y x | robustLowerObj P.f P.Δf Γ y = P.robustLowerVal Γ x} := by rfl

@[simp, grind =]
lemma mem_robustLowerOptSet_iff {Γ : ℕ} {x : (Fin nC ⊕ Fin nD) → ℝ} {y : Fin nY → ℝ} :
    y ∈ P.robustLowerOptSet Γ x ↔
      y ∈ P.Y x ∧ robustLowerObj P.f P.Δf Γ y = P.robustLowerVal Γ x := by rfl

/-- Literal $\Gamma$-robust bilevel feasible set. -/
def literalRobFeasibleSet (Γ : ℕ) : Set (((Fin nC ⊕ Fin nD) → ℝ) × (Fin nY → ℝ)) :=
  {p | p.1 ∈ P.feasUpper ∧ p.2 ∈ P.robustLowerOptSet Γ p.1}

lemma literalRobFeasibleSet_def (Γ : ℕ) :
    P.literalRobFeasibleSet Γ =
      {p | p.1 ∈ P.feasUpper ∧ p.2 ∈ P.robustLowerOptSet Γ p.1} := by rfl

@[simp, grind =]
lemma mem_literalRobFeasibleSet_iff {Γ : ℕ} {p : ((Fin nC ⊕ Fin nD) → ℝ) × (Fin nY → ℝ)} :
    p ∈ P.literalRobFeasibleSet Γ ↔
      p.1 ∈ P.feasUpper ∧ p.2 ∈ P.robustLowerOptSet Γ p.1 := by rfl

/-- Optimal objective value minimizing `c^\top x + f^\top y` over `x ∈ P.feasUpper` and
`y ∈ P.robustLowerOptSet Γ x`. -/
noncomputable def literalRobOptVal (Γ : ℕ) : ℝ :=
  sInf ((fun p ↦ P.c ⬝ᵥ p.1 + P.f ⬝ᵥ p.2) '' P.literalRobFeasibleSet Γ)

lemma literalRobOptVal_def (Γ : ℕ) :
    P.literalRobOptVal Γ =
      sInf ((fun p ↦ P.c ⬝ᵥ p.1 + P.f ⬝ᵥ p.2) '' P.literalRobFeasibleSet Γ) := by rfl

/-- Epigraph feasible set `{(x, η) | x ∈ P.feasUpper ∧ P.robustLowerVal Γ x ≤ η}`. -/
def epiFeasibleSet (Γ : ℕ) : Set (((Fin nC ⊕ Fin nD) → ℝ) × ℝ) :=
  {p | p.1 ∈ P.feasUpper ∧ P.robustLowerVal Γ p.1 ≤ p.2}

lemma epiFeasibleSet_def (Γ : ℕ) :
    P.epiFeasibleSet Γ = {p | p.1 ∈ P.feasUpper ∧ P.robustLowerVal Γ p.1 ≤ p.2} := by rfl

@[simp, grind =] lemma mem_epiFeasibleSet_iff {Γ : ℕ} {p : ((Fin nC ⊕ Fin nD) → ℝ) × ℝ} :
    p ∈ P.epiFeasibleSet Γ ↔ p.1 ∈ P.feasUpper ∧ P.robustLowerVal Γ p.1 ≤ p.2 := by rfl

/-- Optimal objective value of the $\Gamma$-robust min-max epigraph problem. -/
noncomputable def robOptVal (Γ : ℕ) : ℝ :=
  sInf ((fun p ↦ P.c ⬝ᵥ p.1 + p.2) '' P.epiFeasibleSet Γ)

lemma robOptVal_def (Γ : ℕ) :
    P.robOptVal Γ = sInf ((fun p ↦ P.c ⬝ᵥ p.1 + p.2) '' P.epiFeasibleSet Γ) := by rfl

end GammaRobustMinMaxProblem

end

end Papers.arxiv_2608_17876
