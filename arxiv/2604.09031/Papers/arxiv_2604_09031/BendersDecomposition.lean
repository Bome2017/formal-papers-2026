module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Donkiewicz, "Adaptive Subproblem
   Selection in Benders Decomposition for Survivable Network Design Problems", arXiv:2604.09031,
   https://arxiv.org/abs/2604.09031, DOI: https://doi.org/10.4230/LIPIcs.SEA.2026.17. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09031.ProblemFormulation

import PaperLib.Optimization.IntegerProgramming.Farkas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Benders Decomposition, Feasibility Cuts, and Exact Dual Separation for SNDP

This module formalizes the Benders decomposition of the Survivable Network Design Problem (SNDP)
under standard Lean axioms, connecting the compact multicommodity two-stage formulation in
`Papers.arxiv_2604_09031.ProblemFormulation` to the Benders master problem, scenario
subproblems, dual feasibility rays, Benders feasibility cuts, and cut violation magnitudes:

1. **Dual rays, Benders feasibility cuts, and violation magnitudes**:
   - Dual cone validity `SNDPInstance.IsValidDualRay` on operational edges `e ∉ F` and surviving
     directed arcs, together with the cut left-hand side `bendersCutLHS`, right-hand side
     `bendersCutRHS`, cut satisfaction `SatisfiesBendersCut`, violation magnitude `cutViolation`,
     and cone-scaling/additivity lemmas.
   - Bundled scenario cut record `BendersCut inst` and cut-set ray constructor
     `BendersCut.ofCutSet` recovering combinatorial cut-set capacity bounds as dual rays.
2. **Weak cut validity and Farkas exactness**:
   - Algebraic weak duality `satisfiesBendersCut_of_isScenarioFlowFeasible` and
     `satisfiesBendersCut_of_isCompactFeasible`.
   - Exact subproblem LP Farkas duality
     `exists_isScenarioFlowFeasible_iff_forall_satisfiesBendersCut` derived from
     `Matrix.exists_nonneg_mulVec_le_and_eq_iff`, yielding strict separation by violated Benders
     cuts `exists_violated_bendersCut_of_infeasible`.
3. **Benders master problem and decomposition equivalence**:
   - Base-scenario master feasibility `IsMasterBaseFeasible`, cut-pool master feasibility
     `IsMasterFeasible`, and master optimality `IsMasterOptimal`.
   - Relaxation lower bound `master_lower_bound_le_compactObj`, exact optimality upon
     subproblem feasibility `isCompactOptimal_of_isMasterOptimal_and_all_feasible`, full cut-pool
     equivalence `isCompactFeasible_iff_isMasterBaseFeasible_and_forall_cuts`, and cut-pool
     monotonicity `isMasterFeasible_mono_cuts`, `isMasterOptimal_le_of_subset_cuts`.
4. **Triangle network Benders cut witness**:
   - Instantiates dual rays, cuts, initial empty-pool master optimality (`y_nonSurvivable`,
     objective `1`), strict cut violation (`cutViolation = 1`), and finite convergence to
     compact optimality (`y_one`, objective `3`) on `triangleSNDP`.

## Main declarations

- `Papers.arxiv_2604_09031.SNDPInstance.IsValidDualRay`, `bendersCutLHS`, `bendersCutRHS`,
  `SatisfiesBendersCut`, `cutViolation`, `cutViolation_pos_iff_not_satisfiesBendersCut`,
  `cutViolation_le_zero_iff`: dual ray cone, Benders cut inequality, and cut violation magnitude.
- `Papers.arxiv_2604_09031.BendersCut`, `BendersCut.ofCutSet`: scenario Benders feasibility cut
  record and combinatorial cut-set specialization.
- `Papers.arxiv_2604_09031.satisfiesBendersCut_of_isScenarioFlowFeasible`,
  `satisfiesBendersCut_of_isCompactFeasible`: weak cut validity for scenario and compact solutions.
- `Papers.arxiv_2604_09031.exists_isScenarioFlowFeasible_iff_forall_satisfiesBendersCut`,
  `exists_violated_bendersCut_of_infeasible`, `exists_violated_bendersCut_of_scenario_infeasible`:
  exact subproblem Farkas duality and Benders cut generation.
- `Papers.arxiv_2604_09031.SNDPInstance.IsMasterBaseFeasible`, `IsMasterFeasible`,
  `IsMasterOptimal`: Benders master problem predicates.
- `Papers.arxiv_2604_09031.isCompactFeasible_imp_isMasterFeasible`,
  `master_lower_bound_le_compactObj`, `isCompactOptimal_of_isMasterOptimal_and_all_feasible`,
  `isCompactFeasible_iff_isMasterBaseFeasible_and_forall_cuts`, `isMasterFeasible_mono_cuts`,
  `isMasterOptimal_le_of_subset_cuts`: Benders master relaxation, optimality, and monotonicity.
- `Papers.arxiv_2604_09031.triangleDirectCut`, `isMasterOptimal_empty_y_nonSurvivable`,
  `triangleDirectCut_violation_y_nonSurvivable`, `isMasterOptimal_triangleOptimalCuts_y_one`:
  complete triangle network Benders separation and convergence witness.

## Source correspondence

- `sections/3-problem-formulation.tex`, Subsection 3.2 (Benders Decomposition: Master Problem,
  Subproblem, and Benders Feasibility Cuts, Eqs. `eq:master_obj`--`eq:benders_cut`).
- `sections/4-adaptive-filtering.tex`, Section 4.2.1 (Score Components, cut violation magnitude
  `\nu_s^{t'}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09031

open Finset SimpleGraph

section DualRaysAndCuts

namespace SNDPInstance

variable {V D S : Type*} {M : Sym2 V → Type*}
  [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]

/-- Dual ray validity predicate for the scenario subproblem under failed edge set `F`:
capacity multipliers `π` are nonnegative on operational edges `e ∉ F`, and for every demand `d`
and operational directed dart `a` with edge outside `F`, the reduced dual slack
`π e(a) + σ d a.fst - σ d a.snd` is nonnegative. -/
structure IsValidDualRay (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (π : inst.graph.edgeSet → ℝ) (σ : D → V → ℝ) : Prop where
  /-- Capacity dual variables are nonnegative on every surviving edge `e ∉ F`. -/
  pi_nonneg : ∀ e ∉ F, 0 ≤ π e
  /-- Dual feasibility cone inequality on every demand and surviving directed dart. -/
  dual_cone : ∀ d (a : inst.graph.Dart),
    (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) ∉ F →
      0 ≤ π ⟨a.edge, a.edge_mem⟩ + σ d a.fst - σ d a.snd

/-- Characterization of `IsValidDualRay` as a conjunction of its two cone conditions. -/
theorem isValidDualRay_iff (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (π : inst.graph.edgeSet → ℝ) (σ : D → V → ℝ) :
    inst.IsValidDualRay F π σ ↔
      (∀ e ∉ F, 0 ≤ π e) ∧
      (∀ d (a : inst.graph.Dart),
        (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) ∉ F →
          0 ≤ π ⟨a.edge, a.edge_mem⟩ + σ d a.fst - σ d a.snd) :=
  ⟨fun h ↦ ⟨h.pi_nonneg, h.dual_cone⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- The zero dual multipliers form a valid dual ray for any failed edge set `F`. -/
theorem isValidDualRay_zero (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) : inst.IsValidDualRay F 0 0 := by
  refine ⟨fun _ _ ↦ le_refl 0, fun _ _ _ ↦ ?_⟩
  simp

/-- The valid dual ray cone is closed under pointwise addition. -/
theorem IsValidDualRay.add {inst : SNDPInstance V D S M} [DecidableRel inst.graph.Adj]
    {F : Finset inst.graph.edgeSet} {π₁ π₂ : inst.graph.edgeSet → ℝ} {σ₁ σ₂ : D → V → ℝ}
    (h₁ : inst.IsValidDualRay F π₁ σ₁) (h₂ : inst.IsValidDualRay F π₂ σ₂) :
    inst.IsValidDualRay F (π₁ + π₂) (σ₁ + σ₂) := by
  refine ⟨fun e he ↦ add_nonneg (h₁.pi_nonneg e he) (h₂.pi_nonneg e he), fun d a ha ↦ ?_⟩
  have c₁ := h₁.dual_cone d a ha
  have c₂ := h₂.dual_cone d a ha
  simp only [Pi.add_apply]
  linarith

/-- Scaling a valid dual ray by any nonnegative scalar preserves dual ray validity. -/
theorem IsValidDualRay.smul {inst : SNDPInstance V D S M} [DecidableRel inst.graph.Adj]
    {F : Finset inst.graph.edgeSet} {π : inst.graph.edgeSet → ℝ} {σ : D → V → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (h : inst.IsValidDualRay F π σ) :
    inst.IsValidDualRay F (fun e ↦ c * π e) (fun d v ↦ c * σ d v) := by
  refine ⟨fun e he ↦ mul_nonneg hc (h.pi_nonneg e he), fun d a ha ↦ ?_⟩
  have hcone := h.dual_cone d a ha
  have heq : c * π ⟨a.edge, a.edge_mem⟩ + c * σ d a.fst - c * σ d a.snd =
      c * (π ⟨a.edge, a.edge_mem⟩ + σ d a.fst - σ d a.snd) := by ring
  rw [heq]
  exact mul_nonneg hc hcone

/-- Left-hand side `∑ e ∉ F, π e * installedCap y e` of the Benders feasibility cut. -/
def bendersCutLHS (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (π : inst.graph.edgeSet → ℝ)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) : ℝ :=
  ∑ e : inst.graph.edgeSet with e ∉ F, π e * inst.installedCap y e

/-- Definitional unfolding of `bendersCutLHS`. -/
theorem bendersCutLHS_def (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (π : inst.graph.edgeSet → ℝ)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.bendersCutLHS F π y =
      ∑ e : inst.graph.edgeSet with e ∉ F, π e * inst.installedCap y e :=
  rfl

/-- Application unfolding of `bendersCutLHS`. -/
@[simp, grind =]
theorem bendersCutLHS_apply (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (π : inst.graph.edgeSet → ℝ)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.bendersCutLHS F π y =
      ∑ e : inst.graph.edgeSet with e ∉ F, π e * inst.installedCap y e :=
  rfl

/-- `bendersCutLHS` is nonnegative whenever `π` is nonnegative on surviving edges `e ∉ F`. -/
theorem bendersCutLHS_nonneg (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    {F : Finset inst.graph.edgeSet} {π : inst.graph.edgeSet → ℝ}
    (hπ : ∀ e ∉ F, 0 ≤ π e) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    0 ≤ inst.bendersCutLHS F π y := by
  refine Finset.sum_nonneg fun e he ↦ ?_
  have heF : e ∉ F := (Finset.mem_filter.mp he).2
  exact mul_nonneg (hπ e heF) (inst.installedCap_nonneg y e)

/-- Scaling `π` scales `bendersCutLHS` linearly. -/
theorem bendersCutLHS_smul (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (c : ℝ) (π : inst.graph.edgeSet → ℝ)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.bendersCutLHS F (fun e ↦ c * π e) y = c * inst.bendersCutLHS F π y := by
  simp only [bendersCutLHS_def, mul_assoc, ← Finset.mul_sum]

/-- Right-hand side `- ∑ d, ∑ v, σ d v * netDemand d v` of the Benders feasibility cut. -/
def bendersCutRHS (inst : SNDPInstance V D S M) (σ : D → V → ℝ) : ℝ :=
  -∑ d : D, ∑ v : V, σ d v * inst.netDemand d v

/-- Definitional unfolding of `bendersCutRHS`. -/
theorem bendersCutRHS_def (inst : SNDPInstance V D S M) (σ : D → V → ℝ) :
    inst.bendersCutRHS σ = -∑ d : D, ∑ v : V, σ d v * inst.netDemand d v :=
  rfl

/-- Application unfolding of `bendersCutRHS`. -/
@[simp, grind =]
theorem bendersCutRHS_apply (inst : SNDPInstance V D S M) (σ : D → V → ℝ) :
    inst.bendersCutRHS σ = -∑ d : D, ∑ v : V, σ d v * inst.netDemand d v :=
  rfl

/-- Scaling `σ` scales `bendersCutRHS` linearly. -/
theorem bendersCutRHS_smul (inst : SNDPInstance V D S M) (c : ℝ) (σ : D → V → ℝ) :
    inst.bendersCutRHS (fun d v ↦ c * σ d v) = c * inst.bendersCutRHS σ := by
  simp only [bendersCutRHS_def, mul_assoc, ← Finset.mul_sum, mul_neg]

/-- Satisfaction predicate for the Benders feasibility cut associated with `(F, π, σ)` at
first-stage capacity installation vector `y`. -/
def SatisfiesBendersCut (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (π : inst.graph.edgeSet → ℝ) (σ : D → V → ℝ)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) : Prop :=
  inst.bendersCutRHS σ ≤ inst.bendersCutLHS F π y

/-- Definitional unfolding of `SatisfiesBendersCut`. -/
theorem satisfiesBendersCut_def (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (π : inst.graph.edgeSet → ℝ) (σ : D → V → ℝ)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.SatisfiesBendersCut F π σ y = (inst.bendersCutRHS σ ≤ inst.bendersCutLHS F π y) :=
  rfl

/-- Equivalent inequality characterization of `SatisfiesBendersCut`. -/
theorem satisfiesBendersCut_iff (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (π : inst.graph.edgeSet → ℝ) (σ : D → V → ℝ)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.SatisfiesBendersCut F π σ y ↔
      -∑ d : D, ∑ v : V, σ d v * inst.netDemand d v ≤
        ∑ e : inst.graph.edgeSet with e ∉ F, π e * inst.installedCap y e :=
  Iff.rfl

/-- Positive scaling of `(π, σ)` preserves `SatisfiesBendersCut`. -/
theorem satisfiesBendersCut_smul_iff (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    {F : Finset inst.graph.edgeSet} {π : inst.graph.edgeSet → ℝ} {σ : D → V → ℝ}
    {y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ} {c : ℝ} (hc : 0 < c) :
    inst.SatisfiesBendersCut F (fun e ↦ c * π e) (fun d v ↦ c * σ d v) y ↔
      inst.SatisfiesBendersCut F π σ y := by
  simp only [satisfiesBendersCut_def, bendersCutLHS_smul, bendersCutRHS_smul]
  exact mul_le_mul_iff_right₀ hc

/-- Violation magnitude `ν = bendersCutRHS σ - bendersCutLHS F π y` measuring by how much
a first-stage capacity vector `y` violates the Benders feasibility cut `(F, π, σ)`. -/
def cutViolation (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (π : inst.graph.edgeSet → ℝ) (σ : D → V → ℝ)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) : ℝ :=
  inst.bendersCutRHS σ - inst.bendersCutLHS F π y

/-- Definitional unfolding of `cutViolation`. -/
theorem cutViolation_def (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (π : inst.graph.edgeSet → ℝ) (σ : D → V → ℝ)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.cutViolation F π σ y = inst.bendersCutRHS σ - inst.bendersCutLHS F π y :=
  rfl

/-- Application unfolding of `cutViolation`. -/
@[simp, grind =]
theorem cutViolation_apply (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (π : inst.graph.edgeSet → ℝ) (σ : D → V → ℝ)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.cutViolation F π σ y = inst.bendersCutRHS σ - inst.bendersCutLHS F π y :=
  rfl

/-- Scaling `(π, σ)` by `c` scales `cutViolation` by `c`. -/
theorem cutViolation_smul (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (c : ℝ) (π : inst.graph.edgeSet → ℝ) (σ : D → V → ℝ)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.cutViolation F (fun e ↦ c * π e) (fun d v ↦ c * σ d v) y =
      c * inst.cutViolation F π σ y := by
  simp only [cutViolation_def, bendersCutLHS_smul, bendersCutRHS_smul]
  ring

/-- A Benders feasibility cut has strictly positive violation if and only if `y` fails to
satisfy the cut inequality. -/
theorem cutViolation_pos_iff_not_satisfiesBendersCut (inst : SNDPInstance V D S M)
    [DecidableRel inst.graph.Adj] (F : Finset inst.graph.edgeSet)
    (π : inst.graph.edgeSet → ℝ) (σ : D → V → ℝ)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    0 < inst.cutViolation F π σ y ↔ ¬inst.SatisfiesBendersCut F π σ y := by
  rw [cutViolation_def, satisfiesBendersCut_def, sub_pos, not_le]

/-- A Benders feasibility cut has nonpositive violation if and only if `y` satisfies the cut
inequality. -/
theorem cutViolation_le_zero_iff (inst : SNDPInstance V D S M)
    [DecidableRel inst.graph.Adj] (F : Finset inst.graph.edgeSet)
    (π : inst.graph.edgeSet → ℝ) (σ : D → V → ℝ)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.cutViolation F π σ y ≤ 0 ↔ inst.SatisfiesBendersCut F π σ y := by
  rw [cutViolation_def, satisfiesBendersCut_def, sub_nonpos]

end SNDPInstance

/-- A Benders feasibility cut generated from a failure scenario `s : S`, carrying dual ray
multipliers `(π, σ)` satisfying dual cone validity on surviving edges and darts. -/
@[ext]
structure BendersCut {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj] where
  /-- Failure scenario `s : S` from which this feasibility cut originates. -/
  scenario : S
  /-- Capacity dual multipliers `π_e^s` indexed by network edges. -/
  pi : inst.graph.edgeSet → ℝ
  /-- Flow-conservation dual multipliers `σ_{d,v}^s` indexed by demand and vertex. -/
  sigma : D → V → ℝ
  /-- Nonnegativity of capacity dual variables on surviving edges `e ∉ inst.failed scenario`. -/
  pi_nonneg : ∀ e ∉ inst.failed scenario, 0 ≤ pi e
  /-- Dual feasibility cone inequality for every commodity and surviving directed dart. -/
  dual_cone : ∀ d (a : inst.graph.Dart),
    (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) ∉ inst.failed scenario →
      0 ≤ pi ⟨a.edge, a.edge_mem⟩ + sigma d a.fst - sigma d a.snd

namespace BendersCut

/-- Construct a `BendersCut` from a scenario `s` and an `IsValidDualRay` witness for
`inst.failed s`. -/
def ofDualRay {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (s : S) {π : inst.graph.edgeSet → ℝ} {σ : D → V → ℝ}
    (h : inst.IsValidDualRay (inst.failed s) π σ) : BendersCut inst where
  scenario := s
  pi := π
  sigma := σ
  pi_nonneg := h.pi_nonneg
  dual_cone := h.dual_cone

@[simp] theorem ofDualRay_scenario {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (s : S) {π : inst.graph.edgeSet → ℝ} {σ : D → V → ℝ}
    (h : inst.IsValidDualRay (inst.failed s) π σ) :
    (ofDualRay inst s h).scenario = s := rfl

@[simp] theorem ofDualRay_pi {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (s : S) {π : inst.graph.edgeSet → ℝ} {σ : D → V → ℝ}
    (h : inst.IsValidDualRay (inst.failed s) π σ) :
    (ofDualRay inst s h).pi = π := rfl

@[simp] theorem ofDualRay_sigma {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (s : S) {π : inst.graph.edgeSet → ℝ} {σ : D → V → ℝ}
    (h : inst.IsValidDualRay (inst.failed s) π σ) :
    (ofDualRay inst s h).sigma = σ := rfl

section Operations

variable {V D S : Type*} {M : Sym2 V → Type*}
  [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
  {inst : SNDPInstance V D S M} [DecidableRel inst.graph.Adj]

/-- The failed edge set `inst.failed c.scenario` associated with a Benders cut `c`. -/
def failedEdges (c : BendersCut inst) : Finset inst.graph.edgeSet :=
  inst.failed c.scenario

/-- Definitional unfolding of `BendersCut.failedEdges`. -/
theorem failedEdges_def (c : BendersCut inst) :
    c.failedEdges = inst.failed c.scenario :=
  rfl

/-- Every `BendersCut` induces a valid dual ray for its failed edge set `c.failedEdges`. -/
theorem isValidDualRay (c : BendersCut inst) :
    inst.IsValidDualRay c.failedEdges c.pi c.sigma :=
  ⟨c.pi_nonneg, c.dual_cone⟩

/-- Left-hand side of the Benders cut `c` evaluated at capacity installation vector `y`. -/
def lhs (c : BendersCut inst) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) : ℝ :=
  inst.bendersCutLHS c.failedEdges c.pi y

/-- Definitional unfolding of `BendersCut.lhs`. -/
theorem lhs_def (c : BendersCut inst) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    c.lhs y = inst.bendersCutLHS c.failedEdges c.pi y :=
  rfl

/-- Right-hand side of the Benders cut `c`. -/
def rhs (c : BendersCut inst) : ℝ :=
  inst.bendersCutRHS c.sigma

/-- Definitional unfolding of `BendersCut.rhs`. -/
theorem rhs_def (c : BendersCut inst) :
    c.rhs = inst.bendersCutRHS c.sigma :=
  rfl

/-- Predicate stating that capacity installation vector `y` satisfies Benders cut `c`. -/
def satisfies (c : BendersCut inst) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) : Prop :=
  inst.SatisfiesBendersCut c.failedEdges c.pi c.sigma y

/-- Definitional unfolding of `BendersCut.satisfies`. -/
theorem satisfies_def (c : BendersCut inst) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    c.satisfies y = inst.SatisfiesBendersCut c.failedEdges c.pi c.sigma y :=
  rfl

/-- Cut violation magnitude of `c` at capacity installation vector `y`. -/
def violation (c : BendersCut inst) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) : ℝ :=
  inst.cutViolation c.failedEdges c.pi c.sigma y

/-- Definitional unfolding of `BendersCut.violation`. -/
theorem violation_def (c : BendersCut inst) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    c.violation y = inst.cutViolation c.failedEdges c.pi c.sigma y :=
  rfl

/-- `c.violation y > 0` holds if and only if `y` does not satisfy `c`. -/
theorem violation_pos_iff_not_satisfies (c : BendersCut inst)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    0 < c.violation y ↔ ¬c.satisfies y :=
  inst.cutViolation_pos_iff_not_satisfiesBendersCut c.failedEdges c.pi c.sigma y

end Operations

end BendersCut

end DualRaysAndCuts

section WeakDualityAndCutValidity

private theorem sum_mul_outflow_sub_inflow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : G.Dart → ℝ) (σ : V → ℝ) :
    ∑ v : V, σ v * (outflow G f v - inflow G f v) =
      ∑ a : G.Dart, (σ a.fst - σ a.snd) * f a := by
  have hout : ∑ v : V, σ v * outflow G f v = ∑ a : G.Dart, σ a.fst * f a := by
    calc ∑ v : V, σ v * outflow G f v
        = ∑ v : V, ∑ a : G.Dart with a.fst = v, σ v * f a := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [outflow_def, Finset.mul_sum]
      _ = ∑ v : V, ∑ a : G.Dart with a.fst = v, σ a.fst * f a := by
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
          rw [(Finset.mem_filter.mp ha).2]
      _ = ∑ a : G.Dart, σ a.fst * f a := by
          simpa using Finset.sum_fiberwise
            (Finset.univ : Finset G.Dart) (fun a : G.Dart ↦ a.fst) (fun a ↦ σ a.fst * f a)
  have hin : ∑ v : V, σ v * inflow G f v = ∑ a : G.Dart, σ a.snd * f a := by
    calc ∑ v : V, σ v * inflow G f v
        = ∑ v : V, ∑ a : G.Dart with a.snd = v, σ v * f a := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [inflow_def, Finset.mul_sum]
      _ = ∑ v : V, ∑ a : G.Dart with a.snd = v, σ a.snd * f a := by
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
          rw [(Finset.mem_filter.mp ha).2]
      _ = ∑ a : G.Dart, σ a.snd * f a := by
          simpa using Finset.sum_fiberwise
            (Finset.univ : Finset G.Dart) (fun a : G.Dart ↦ a.snd) (fun a ↦ σ a.snd * f a)
  simp_rw [mul_sub, Finset.sum_sub_distrib, hout, hin, sub_mul, ← Finset.sum_sub_distrib]

/-- **Weak Benders cut validity**: every valid dual ray `(π, σ)` for failure set `F` yields a
Benders feasibility cut satisfied by every capacity vector `y` that admits a scenario-feasible
flow under `F`. -/
theorem satisfiesBendersCut_of_isScenarioFlowFeasible
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    {inst : SNDPInstance V D S M} [DecidableRel inst.graph.Adj]
    {F : Finset inst.graph.edgeSet} {y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ}
    {π : inst.graph.edgeSet → ℝ} {σ : D → V → ℝ}
    (hray : inst.IsValidDualRay F π σ)
    (hfeas : ∃ f, inst.IsScenarioFlowFeasible F y f) :
    inst.SatisfiesBendersCut F π σ y := by
  obtain ⟨f, hf⟩ := hfeas
  rw [SNDPInstance.satisfiesBendersCut_def, SNDPInstance.bendersCutRHS_def,
    SNDPInstance.bendersCutLHS_def, neg_le_iff_add_nonneg']
  have hrhs_eq : (∑ d : D, ∑ v : V, σ d v * inst.netDemand d v) =
      ∑ d : D, ∑ e : inst.graph.edgeSet with e ∉ F,
        ∑ a ∈ edgeDarts inst.graph e, (σ d a.fst - σ d a.snd) * f d a := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hcons : (∑ v : V, σ d v * inst.netDemand d v) =
        ∑ v : V, σ d v * (outflow inst.graph (f d) v - inflow inst.graph (f d) v) :=
      Finset.sum_congr rfl fun v _ ↦ by rw [hf.flow_cons d v]
    rw [hcons, sum_mul_outflow_sub_inflow, sum_dart_eq_sum_edge_darts]
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset inst.graph.edgeSet) (fun e ↦ e ∈ F)]
    have hzero : (∑ e : inst.graph.edgeSet with e ∈ F,
        ∑ a ∈ edgeDarts inst.graph e, (σ d a.fst - σ d a.snd) * f d a) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun a ha ↦ ?_
      have heF : e ∈ F := (Finset.mem_filter.mp he).2
      have hae : a.edge = e.1 := (mem_edgeDarts inst.graph).mp ha
      rw [hf.failed_zero d e heF a hae, mul_zero]
    rw [hzero, zero_add]
  have hlhs_ge : (∑ d : D, ∑ e : inst.graph.edgeSet with e ∉ F,
        ∑ a ∈ edgeDarts inst.graph e, π e * f d a) ≤
      ∑ e : inst.graph.edgeSet with e ∉ F, π e * inst.installedCap y e := by
    calc (∑ d : D, ∑ e : inst.graph.edgeSet with e ∉ F,
            ∑ a ∈ edgeDarts inst.graph e, π e * f d a)
        = ∑ e : inst.graph.edgeSet with e ∉ F,
            ∑ d : D, ∑ a ∈ edgeDarts inst.graph e, π e * f d a := Finset.sum_comm
      _ = ∑ e : inst.graph.edgeSet with e ∉ F,
            π e * (∑ d : D, edgeFlow inst.graph (f d) e) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp_rw [edgeFlow_eq_sum_edgeDarts, Finset.mul_sum]
      _ ≤ ∑ e : inst.graph.edgeSet with e ∉ F, π e * inst.installedCap y e := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          have heF : e ∉ F := (Finset.mem_filter.mp he).2
          exact mul_le_mul_of_nonneg_left (hf.cap_le e heF) (hray.pi_nonneg e heF)
  have hsum_nonneg : 0 ≤ (∑ d : D, ∑ e : inst.graph.edgeSet with e ∉ F,
        ∑ a ∈ edgeDarts inst.graph e, π e * f d a) +
      (∑ d : D, ∑ e : inst.graph.edgeSet with e ∉ F,
        ∑ a ∈ edgeDarts inst.graph e, (σ d a.fst - σ d a.snd) * f d a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun d _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun e he ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun a ha ↦ ?_
    have heF : e ∉ F := (Finset.mem_filter.mp he).2
    have hae : (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) = e :=
      Subtype.ext ((mem_edgeDarts inst.graph).mp ha)
    have hcone : 0 ≤ π e + σ d a.fst - σ d a.snd := by
      have h0 := hray.dual_cone d a (hae ▸ heF)
      rwa [hae] at h0
    have hcomb : π e * f d a + (σ d a.fst - σ d a.snd) * f d a =
        (π e + σ d a.fst - σ d a.snd) * f d a := by ring
    rw [hcomb]
    exact mul_nonneg hcone (hf.nonneg d a)
  linarith

/-- Every compact-feasible capacity vector `y` satisfies every valid Benders feasibility cut for
any failure scenario `s : S`. -/
theorem satisfiesBendersCut_of_isCompactFeasible
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    {inst : SNDPInstance V D S M} [DecidableRel inst.graph.Adj]
    {y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ}
    (hy : inst.IsCompactFeasible y) (s : S)
    {π : inst.graph.edgeSet → ℝ} {σ : D → V → ℝ}
    (hray : inst.IsValidDualRay (inst.failed s) π σ) :
    inst.SatisfiesBendersCut (inst.failed s) π σ y :=
  satisfiesBendersCut_of_isScenarioFlowFeasible hray (by simpa using hy (some s))

/-- Every compact-feasible capacity vector `y` satisfies every scenario `BendersCut`. -/
theorem BendersCut.satisfies_of_isCompactFeasible
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    {inst : SNDPInstance V D S M} [DecidableRel inst.graph.Adj]
    (c : BendersCut inst) {y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ}
    (hy : inst.IsCompactFeasible y) :
    c.satisfies y :=
  satisfiesBendersCut_of_isCompactFeasible hy c.scenario c.isValidDualRay

section CutSetDualRay

variable {V D S : Type*} {M : Sym2 V → Type*}
  [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]

/-- Capacity dual variables induced by the vertex cut `(U, Uᶜ)`: `1` on edges crossing `U` and `0`
elsewhere. -/
def cutSetDualRayPi (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (U : Finset V) (e : inst.graph.edgeSet) : ℝ :=
  if e ∈ cutEdges inst.graph U then 1 else 0

/-- Definitional unfolding of `cutSetDualRayPi`. -/
theorem cutSetDualRayPi_def (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (U : Finset V) (e : inst.graph.edgeSet) :
    cutSetDualRayPi inst U e = if e ∈ cutEdges inst.graph U then 1 else 0 :=
  rfl

/-- Application unfolding of `cutSetDualRayPi`. -/
@[simp] theorem cutSetDualRayPi_apply (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (U : Finset V) (e : inst.graph.edgeSet) :
    cutSetDualRayPi inst U e = if e ∈ cutEdges inst.graph U then 1 else 0 :=
  rfl

/-- Flow-conservation dual variables induced by the vertex cut `(U, Uᶜ)`: `-1` on `U` for demands
originating in `U` and terminating outside `U`, and `0` elsewhere. -/
def cutSetDualRaySigma (inst : SNDPInstance V D S M)
    (U : Finset V) (d : D) (v : V) : ℝ :=
  if inst.orig d ∈ U ∧ inst.dest d ∉ U then (if v ∈ U then -1 else 0) else 0

/-- Definitional unfolding of `cutSetDualRaySigma`. -/
theorem cutSetDualRaySigma_def (inst : SNDPInstance V D S M)
    (U : Finset V) (d : D) (v : V) :
    cutSetDualRaySigma inst U d v =
      if inst.orig d ∈ U ∧ inst.dest d ∉ U then (if v ∈ U then -1 else 0) else 0 :=
  rfl

/-- Application unfolding of `cutSetDualRaySigma`. -/
@[simp] theorem cutSetDualRaySigma_apply (inst : SNDPInstance V D S M)
    (U : Finset V) (d : D) (v : V) :
    cutSetDualRaySigma inst U d v =
      if inst.orig d ∈ U ∧ inst.dest d ∉ U then (if v ∈ U then -1 else 0) else 0 :=
  rfl

/-- For any vertex subset `U` and failure edge set `F`, `(cutSetDualRayPi, cutSetDualRaySigma)`
is a valid dual ray. -/
theorem isValidDualRay_cutSetDualRay (inst : SNDPInstance V D S M)
    [DecidableRel inst.graph.Adj] (F : Finset inst.graph.edgeSet) (U : Finset V) :
    inst.IsValidDualRay F (cutSetDualRayPi inst U) (cutSetDualRaySigma inst U) := by
  refine ⟨fun e _ ↦ ?_, fun d a _ ↦ ?_⟩
  · dsimp [cutSetDualRayPi]
    split_ifs <;> norm_num
  · dsimp [cutSetDualRayPi, cutSetDualRaySigma]
    by_cases hd : inst.orig d ∈ U ∧ inst.dest d ∉ U
    · by_cases hfst : a.fst ∈ U <;> by_cases hsnd : a.snd ∈ U
      · simp [hd, hfst, hsnd]
        split_ifs <;> norm_num
      · have hmem : (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) ∈ cutEdges inst.graph U :=
          (mem_cutEdges inst.graph).mpr ⟨a, rfl, hfst, hsnd⟩
        simp [hd, hfst, hsnd, hmem]
      · simp [hd, hfst, hsnd]
        split_ifs <;> norm_num
      · simp [hd, hfst, hsnd]
        split_ifs <;> norm_num
    · simp only [hd, ↓reduceIte, sub_zero, add_zero]
      split_ifs <;> norm_num

/-- The Benders LHS of the cut-set dual ray equals the surviving cut capacity across `U`. -/
theorem bendersCutLHS_cutSetDualRay (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (U : Finset V)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.bendersCutLHS F (cutSetDualRayPi inst U) y =
      ∑ e ∈ cutEdges inst.graph U \ F, inst.installedCap y e := by
  rw [SNDPInstance.bendersCutLHS_def]
  simp only [cutSetDualRayPi_def, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp [and_comm]

/-- The Benders RHS of the cut-set dual ray equals the total demand crossing from `U` to `Uᶜ`. -/
theorem bendersCutRHS_cutSetDualRay (inst : SNDPInstance V D S M)
    (U : Finset V) :
    inst.bendersCutRHS (cutSetDualRaySigma inst U) =
      ∑ d : D with inst.orig d ∈ U ∧ inst.dest d ∉ U, inst.demand d := by
  rw [SNDPInstance.bendersCutRHS_def, ← Finset.sum_neg_distrib]
  simp only [cutSetDualRaySigma_def]
  have hinner : ∀ d : D,
      -(∑ v : V,
        (if inst.orig d ∈ U ∧ inst.dest d ∉ U then
          (if v ∈ U then (-1 : ℝ) else 0)
        else 0) * inst.netDemand d v) =
      if inst.orig d ∈ U ∧ inst.dest d ∉ U then inst.demand d else 0 := by
    intro d
    by_cases hd : inst.orig d ∈ U ∧ inst.dest d ∉ U
    · have hsum : (∑ v : V,
          (if inst.orig d ∈ U ∧ inst.dest d ∉ U then
            (if v ∈ U then (-1 : ℝ) else 0)
          else 0) * inst.netDemand d v) = -∑ v ∈ U, inst.netDemand d v := by
        have hterm : ∀ v : V,
            (if inst.orig d ∈ U ∧ inst.dest d ∉ U then
              (if v ∈ U then (-1 : ℝ) else 0)
            else 0) * inst.netDemand d v =
            if v ∈ U then -inst.netDemand d v else 0 := by
          intro v
          by_cases hv : v ∈ U <;> simp [hd, hv]
        simp_rw [hterm, ← Finset.sum_filter, Finset.sum_neg_distrib]
        refine congrArg Neg.neg (Finset.sum_congr ?_ fun _ _ ↦ rfl)
        ext v
        simp
      have hU : ∑ v ∈ U, inst.netDemand d v = inst.demand d := by
        have hsplit : ∑ v ∈ U, inst.netDemand d v =
            inst.netDemand d (inst.orig d) +
              ∑ v ∈ U.erase (inst.orig d), inst.netDemand d v :=
          (Finset.add_sum_erase U (fun v ↦ inst.netDemand d v) hd.1).symm
        have hzero : ∑ v ∈ U.erase (inst.orig d), inst.netDemand d v = 0 := by
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          rw [Finset.mem_erase] at hv
          exact inst.netDemand_of_ne d hv.1 fun heq ↦ hd.2 (heq ▸ hv.2)
        rw [hsplit, hzero, add_zero, inst.netDemand_orig]
      rw [hsum, hU, neg_neg, eq_comm, ite_eq_left_iff]
      intro hneg
      exact False.elim (hneg hd)
    · simp [hd]
  simp_rw [hinner, Finset.sum_filter]

/-- Satisfaction of the cut-set Benders cut is equivalent to the cut-set capacity inequality. -/
theorem satisfiesBendersCut_cutSetDualRay_iff (inst : SNDPInstance V D S M)
    [DecidableRel inst.graph.Adj] (F : Finset inst.graph.edgeSet) (U : Finset V)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.SatisfiesBendersCut F (cutSetDualRayPi inst U) (cutSetDualRaySigma inst U) y ↔
      (∑ d : D with inst.orig d ∈ U ∧ inst.dest d ∉ U, inst.demand d) ≤
        ∑ e ∈ cutEdges inst.graph U \ F, inst.installedCap y e := by
  rw [SNDPInstance.satisfiesBendersCut_def, bendersCutLHS_cutSetDualRay,
    bendersCutRHS_cutSetDualRay]

/-- Construct the combinatorial cut-set `BendersCut` for scenario `s` and vertex cut `U`. -/
def BendersCut.ofCutSet (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (s : S) (U : Finset V) : BendersCut inst :=
  BendersCut.ofDualRay inst s (isValidDualRay_cutSetDualRay inst (inst.failed s) U)

@[simp] theorem BendersCut.ofCutSet_scenario (inst : SNDPInstance V D S M)
    [DecidableRel inst.graph.Adj] (s : S) (U : Finset V) :
    (BendersCut.ofCutSet inst s U).scenario = s := rfl

@[simp] theorem BendersCut.ofCutSet_pi (inst : SNDPInstance V D S M)
    [DecidableRel inst.graph.Adj] (s : S) (U : Finset V) :
    (BendersCut.ofCutSet inst s U).pi = cutSetDualRayPi inst U := rfl

@[simp] theorem BendersCut.ofCutSet_sigma (inst : SNDPInstance V D S M)
    [DecidableRel inst.graph.Adj] (s : S) (U : Finset V) :
    (BendersCut.ofCutSet inst s U).sigma = cutSetDualRaySigma inst U := rfl

/-- Satisfaction of `BendersCut.ofCutSet inst s U` is equivalent to the cut-set capacity bound
for `(U, inst.failed s)`. -/
theorem BendersCut.satisfies_ofCutSet_iff (inst : SNDPInstance V D S M)
    [DecidableRel inst.graph.Adj] (s : S) (U : Finset V)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    (BendersCut.ofCutSet inst s U).satisfies y ↔
      (∑ d : D with inst.orig d ∈ U ∧ inst.dest d ∉ U, inst.demand d) ≤
        ∑ e ∈ cutEdges inst.graph U \ inst.failed s, inst.installedCap y e :=
  satisfiesBendersCut_cutSetDualRay_iff inst (inst.failed s) U y

end CutSetDualRay

end WeakDualityAndCutValidity

section FarkasExactness

/-- **Exact Benders subproblem Farkas duality**: for any fixed failure set `F` and capacity
vector `y`, a scenario-feasible flow `f` exists under `F` if and only if `y` satisfies every
Benders feasibility cut induced by a valid dual ray `(π, σ)` for `F`. -/
theorem exists_isScenarioFlowFeasible_iff_forall_satisfiesBendersCut
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    (∃ f, inst.IsScenarioFlowFeasible F y f) ↔
      ∀ (π : inst.graph.edgeSet → ℝ) (σ : D → V → ℝ),
        inst.IsValidDualRay F π σ → inst.SatisfiesBendersCut F π σ y := by
  classical
  constructor
  · intro hfeas π σ hray
    exact satisfiesBendersCut_of_isScenarioFlowFeasible hray hfeas
  · intro hcuts
    let SurvEdge := {e : inst.graph.edgeSet // e ∉ F}
    let SurvDart := {a : inst.graph.Dart // (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) ∉ F}
    let A : Matrix SurvEdge (D × SurvDart) ℝ :=
      Matrix.of fun e da ↦ if da.2.1.edge = e.1.1 then 1 else 0
    let b : SurvEdge → ℝ := fun e ↦ inst.installedCap y e.1
    let E : Matrix (D × V) (D × SurvDart) ℝ :=
      Matrix.of fun dv da ↦
        if dv.1 = da.1 then
          (if da.2.1.fst = dv.2 then 1 else 0) - (if da.2.1.snd = dv.2 then 1 else 0)
        else 0
    let dVec : D × V → ℝ := fun dv ↦ inst.netDemand dv.1 dv.2
    have hdual_all : ∀ (u : SurvEdge → ℝ) (v : D × V → ℝ),
        0 ≤ u → 0 ≤ A.transpose.mulVec u + E.transpose.mulVec v → 0 ≤ b ⬝ᵥ u + dVec ⬝ᵥ v := by
      intro u v hu huv
      let π : inst.graph.edgeSet → ℝ := fun e ↦ if he : e ∉ F then u ⟨e, he⟩ else 0
      let σ : D → V → ℝ := fun d w ↦ v (d, w)
      have hAt_u : ∀ d (a : SurvDart),
          (A.transpose.mulVec u) (d, a) = u ⟨⟨a.1.edge, a.1.edge_mem⟩, a.2⟩ := by
        intro d a
        simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
        have hterm : ∀ e : SurvEdge,
            (if a.1.edge = e.1.1 then (1 : ℝ) else 0) * u e =
              if e = ⟨⟨a.1.edge, a.1.edge_mem⟩, a.2⟩ then u e else 0 := by
          intro e
          by_cases h : e = ⟨⟨a.1.edge, a.1.edge_mem⟩, a.2⟩
          · subst h
            simp
          · have hne : a.1.edge ≠ e.1.1 := by
              intro h1
              apply h
              apply Subtype.ext
              apply Subtype.ext
              exact h1.symm
            simp only [hne, h, ite_false, zero_mul]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hEt_v : ∀ d (a : SurvDart),
          (E.transpose.mulVec v) (d, a) = v (d, a.1.fst) - v (d, a.1.snd) := by
        intro d a
        simp only [E, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Fintype.sum_prod_type]
        have hd_term : ∀ d' : D,
            (∑ w : V,
              (if d' = d then
                (if a.1.fst = w then (1 : ℝ) else 0) - (if a.1.snd = w then 1 else 0)
              else 0) * v (d', w)) =
            if d' = d then
              ∑ w : V, ((if a.1.fst = w then (1 : ℝ) else 0) -
                (if a.1.snd = w then 1 else 0)) * v (d, w)
            else 0 := by
          intro d'
          by_cases hd' : d' = d <;> simp [hd']
        simp_rw [hd_term, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_mul,
          Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      have hpi_eq : ∀ {e : inst.graph.edgeSet} (he : e ∉ F), π e = u ⟨e, he⟩ := by
        intro e he
        dsimp only [π]
        split_ifs
        rfl
      have hray : inst.IsValidDualRay F π σ := by
        refine ⟨fun e he ↦ ?_, fun d a ha ↦ ?_⟩
        · rw [hpi_eq he]
          exact hu ⟨e, he⟩
        · have h0 := huv (d, ⟨a, ha⟩)
          simp only [Pi.add_apply] at h0
          rw [hAt_u d ⟨a, ha⟩, hEt_v d ⟨a, ha⟩, ← hpi_eq ha] at h0
          simpa [σ, add_sub_assoc] using h0
      have hcut := hcuts π σ hray
      rw [SNDPInstance.satisfiesBendersCut_def, SNDPInstance.bendersCutRHS_def,
        SNDPInstance.bendersCutLHS_def, neg_le_iff_add_nonneg'] at hcut
      have hbu : b ⬝ᵥ u = inst.bendersCutLHS F π y := by
        rw [dotProduct, SNDPInstance.bendersCutLHS_def]
        calc (∑ e : SurvEdge, b e * u e)
            = ∑ e : SurvEdge, π e.1 * inst.installedCap y e.1 := by
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              rw [hpi_eq e.2, mul_comm]
          _ = ∑ e ∈ Finset.univ.filter (fun e : inst.graph.edgeSet ↦ e ∉ F),
                π e * inst.installedCap y e :=
              (Finset.sum_subtype
                (Finset.univ.filter (fun e : inst.graph.edgeSet ↦ e ∉ F))
                (fun e ↦ by simp) (fun e ↦ π e * inst.installedCap y e)).symm
      have hdv : dVec ⬝ᵥ v = ∑ d : D, ∑ w : V, σ d w * inst.netDemand d w := by
        simp only [dotProduct, dVec, σ, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        ring
      rw [hbu, hdv, SNDPInstance.bendersCutLHS_def]
      linarith
    obtain ⟨x, hx0, hAx, hEx⟩ :=
      (A.exists_nonneg_mulVec_le_and_eq_iff b E dVec).mpr hdual_all
    let f : D → inst.graph.Dart → ℝ := fun d a ↦
      if ha : (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) ∉ F then x (d, ⟨a, ha⟩) else 0
    have hf_surv : ∀ d (a : SurvDart), f d a.1 = x (d, a) := fun d a ↦ by
      have ha := a.2
      dsimp only [f]
      split_ifs
      rfl
    have hsub_dart : ∀ (g : inst.graph.Dart → ℝ),
        (∑ a : SurvDart, g a.1) =
          ∑ a ∈ Finset.univ.filter
            (fun a : inst.graph.Dart ↦ (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) ∉ F), g a :=
      fun g ↦ (Finset.sum_subtype
        (Finset.univ.filter fun a : inst.graph.Dart ↦
          (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) ∉ F)
        (fun a ↦ by simp) g).symm
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro d w
      have hdw : (E.mulVec x) (d, w) = dVec (d, w) := congrFun hEx (d, w)
      have hEx_eq : (E.mulVec x) (d, w) =
          outflow inst.graph (f d) w - inflow inst.graph (f d) w := by
        simp only [E, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
        have hd_term : ∀ d' : D,
            (∑ a : SurvDart,
              (if d = d' then
                (if a.1.fst = w then (1 : ℝ) else 0) - (if a.1.snd = w then 1 else 0)
              else 0) * x (d', a)) =
            if d = d' then
              ∑ a : SurvDart, ((if a.1.fst = w then (1 : ℝ) else 0) -
                (if a.1.snd = w then 1 else 0)) * x (d, a)
            else 0 := by
          intro d'
          by_cases hd' : d = d' <;> simp [hd']
        simp_rw [hd_term, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_mul,
          Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
        have hout : (∑ a : SurvDart, if a.1.fst = w then x (d, a) else 0) =
            outflow inst.graph (f d) w := by
          have h1 : (∑ a : SurvDart, if a.1.fst = w then x (d, a) else 0) =
              ∑ a : SurvDart, if a.1.fst = w then f d a.1 else 0 :=
            Finset.sum_congr rfl fun a _ ↦ by rw [hf_surv]
          rw [h1, hsub_dart (fun a ↦ if a.fst = w then f d a else 0),
            Finset.sum_filter, outflow_def, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases ha : (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) ∉ F
          · simp [ha]
          · dsimp only [f]
            split_ifs <;> simp_all
        have hin : (∑ a : SurvDart, if a.1.snd = w then x (d, a) else 0) =
            inflow inst.graph (f d) w := by
          have h1 : (∑ a : SurvDart, if a.1.snd = w then x (d, a) else 0) =
              ∑ a : SurvDart, if a.1.snd = w then f d a.1 else 0 :=
            Finset.sum_congr rfl fun a _ ↦ by rw [hf_surv]
          rw [h1, hsub_dart (fun a ↦ if a.snd = w then f d a else 0),
            Finset.sum_filter, inflow_def, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases ha : (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) ∉ F
          · simp [ha]
          · dsimp only [f]
            split_ifs <;> simp_all
        rw [hout, hin]
      rw [← hEx_eq, hdw]
    · intro e he
      have hAe := hAx ⟨e, he⟩
      have hAx_eq : (A.mulVec x) ⟨e, he⟩ = ∑ d : D, edgeFlow inst.graph (f d) e := by
        simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp only [ite_mul, one_mul, zero_mul]
        have h1 : (∑ a : SurvDart, if a.1.edge = e.1 then x (d, a) else 0) =
            ∑ a : SurvDart, if a.1.edge = e.1 then f d a.1 else 0 :=
          Finset.sum_congr rfl fun a _ ↦ by rw [hf_surv]
        rw [h1, hsub_dart (fun a ↦ if a.edge = e.1 then f d a else 0),
          Finset.sum_filter, edgeFlow_def, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) ∉ F
        · simp [ha]
        · dsimp only [f]
          split_ifs <;> simp_all
      simpa [hAx_eq, b] using hAe
    · intro d e he a ha
      have ha_in : (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) ∈ F := by
        have : (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) = e := Subtype.ext ha
        rwa [this]
      dsimp only [f]
      split_ifs
      rfl
    · intro d a
      dsimp only [f]
      split_ifs with h
      · exact le_refl (0 : ℝ)
      · exact hx0 (d, ⟨a, h⟩)

/-- **Benders cut generation**: whenever the scenario subproblem for `(F, y)` is infeasible,
there exists a valid dual ray `(π, σ)` whose Benders feasibility cut has strictly positive
violation magnitude at `y`. -/
theorem exists_violated_bendersCut_of_infeasible
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ)
    (hinfeas : ¬∃ f, inst.IsScenarioFlowFeasible F y f) :
    ∃ (π : inst.graph.edgeSet → ℝ) (σ : D → V → ℝ),
      inst.IsValidDualRay F π σ ∧ 0 < inst.cutViolation F π σ y := by
  have hnot := (exists_isScenarioFlowFeasible_iff_forall_satisfiesBendersCut inst F y).not.mp
    hinfeas
  push Not at hnot
  obtain ⟨π, σ, hray, hnsat⟩ := hnot
  exact ⟨π, σ, hray,
    (inst.cutViolation_pos_iff_not_satisfiesBendersCut F π σ y).mpr hnsat⟩

/-- **Scenario Benders cut generation**: whenever failure scenario `s : S` is infeasible for `y`,
there exists a `BendersCut inst` for scenario `s` with strictly positive violation at `y`. -/
theorem exists_violated_bendersCut_of_scenario_infeasible
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (s : S) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ)
    (hinfeas : ¬∃ f, inst.IsScenarioFlowFeasible (inst.failed s) y f) :
    ∃ c : BendersCut inst, c.scenario = s ∧ 0 < c.violation y := by
  obtain ⟨π, σ, hray, hviol⟩ :=
    exists_violated_bendersCut_of_infeasible inst (inst.failed s) y hinfeas
  exact ⟨BendersCut.ofDualRay inst s hray, rfl, hviol⟩

end FarkasExactness

section MasterProblemAndEquivalence

namespace SNDPInstance

variable {V D S : Type*} {M : Sym2 V → Type*}
  [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]

/-- Base-scenario feasibility predicate for the Benders master problem: there exists a routing
flow satisfying flow conservation, edge capacities, and nonnegativity with no failed edges
(`F = ∅`). -/
def IsMasterBaseFeasible (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) : Prop :=
  ∃ f₀, inst.IsScenarioFlowFeasible ∅ y f₀

/-- Definitional unfolding of `IsMasterBaseFeasible`. -/
theorem isMasterBaseFeasible_def (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.IsMasterBaseFeasible y = ∃ f₀, inst.IsScenarioFlowFeasible ∅ y f₀ :=
  rfl

/-- Equivalent `Prop` characterization of `IsMasterBaseFeasible`. -/
theorem isMasterBaseFeasible_iff (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.IsMasterBaseFeasible y ↔ ∃ f₀, inst.IsScenarioFlowFeasible ∅ y f₀ :=
  Iff.rfl

/-- Master problem feasibility for a finite pool `cuts : Finset (BendersCut inst)`: `y` satisfies
base-scenario flow feasibility and every Benders feasibility cut in `cuts`. -/
def IsMasterFeasible (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (cuts : Finset (BendersCut inst)) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) : Prop :=
  inst.IsMasterBaseFeasible y ∧
    ∀ c ∈ cuts, inst.SatisfiesBendersCut c.failedEdges c.pi c.sigma y

/-- Definitional unfolding of `IsMasterFeasible`. -/
theorem isMasterFeasible_def (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (cuts : Finset (BendersCut inst)) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.IsMasterFeasible cuts y =
      (inst.IsMasterBaseFeasible y ∧
        ∀ c ∈ cuts, inst.SatisfiesBendersCut c.failedEdges c.pi c.sigma y) :=
  rfl

/-- Equivalent `Prop` characterization of `IsMasterFeasible`. -/
theorem isMasterFeasible_iff (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (cuts : Finset (BendersCut inst)) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.IsMasterFeasible cuts y ↔
      inst.IsMasterBaseFeasible y ∧
        ∀ c ∈ cuts, inst.SatisfiesBendersCut c.failedEdges c.pi c.sigma y :=
  Iff.rfl

/-- Master feasibility for the empty cut pool reduces to base-scenario feasibility. -/
theorem isMasterFeasible_empty_iff (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.IsMasterFeasible ∅ y ↔ inst.IsMasterBaseFeasible y := by
  simp [isMasterFeasible_def]

/-- Master problem optimality for cut pool `cuts`: `y` is master feasible and minimizes
`compactObj` over all `IsMasterFeasible inst cuts` capacity vectors. -/
def IsMasterOptimal (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (cuts : Finset (BendersCut inst)) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) : Prop :=
  inst.IsMasterFeasible cuts y ∧
    ∀ y', inst.IsMasterFeasible cuts y' → inst.compactObj y ≤ inst.compactObj y'

/-- Definitional unfolding of `IsMasterOptimal`. -/
theorem isMasterOptimal_def (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (cuts : Finset (BendersCut inst)) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.IsMasterOptimal cuts y =
      (inst.IsMasterFeasible cuts y ∧
        ∀ y', inst.IsMasterFeasible cuts y' → inst.compactObj y ≤ inst.compactObj y') :=
  rfl

/-- Equivalent `Prop` characterization of `IsMasterOptimal`. -/
theorem isMasterOptimal_iff (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (cuts : Finset (BendersCut inst)) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.IsMasterOptimal cuts y ↔
      inst.IsMasterFeasible cuts y ∧
        ∀ y', inst.IsMasterFeasible cuts y' → inst.compactObj y ≤ inst.compactObj y' :=
  Iff.rfl

end SNDPInstance

/-- Every compact-feasible capacity vector `y` is feasible for the Benders master problem under
any finite pool of Benders cuts. -/
theorem isCompactFeasible_imp_isMasterFeasible
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    {inst : SNDPInstance V D S M} [DecidableRel inst.graph.Adj]
    (cuts : Finset (BendersCut inst)) {y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ}
    (hy : inst.IsCompactFeasible y) :
    inst.IsMasterFeasible cuts y := by
  refine ⟨?_, fun c _ ↦ c.satisfies_of_isCompactFeasible hy⟩
  simpa [SNDPInstance.isMasterBaseFeasible_def] using hy none

/-- **Master relaxation lower bound**: the objective value of any optimal Benders master solution
under any finite cut pool is at most the objective value of any compact-feasible solution. -/
theorem master_lower_bound_le_compactObj
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    {inst : SNDPInstance V D S M} [DecidableRel inst.graph.Adj]
    {cuts : Finset (BendersCut inst)}
    {yMaster yCompact : ∀ e : inst.graph.edgeSet, M e.1 → ℕ}
    (hMaster : inst.IsMasterOptimal cuts yMaster)
    (hCompact : inst.IsCompactFeasible yCompact) :
    inst.compactObj yMaster ≤ inst.compactObj yCompact :=
  hMaster.2 yCompact (isCompactFeasible_imp_isMasterFeasible cuts hCompact)

/-- Optimal objective values of any Benders master relaxation bound the compact optimal objective
value from below. -/
theorem master_lower_bound_le_compactObj_of_optimal
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    {inst : SNDPInstance V D S M} [DecidableRel inst.graph.Adj]
    {cuts : Finset (BendersCut inst)}
    {yMaster yCompact : ∀ e : inst.graph.edgeSet, M e.1 → ℕ}
    (hMaster : inst.IsMasterOptimal cuts yMaster)
    (hCompact : inst.IsCompactOptimal yCompact) :
    inst.compactObj yMaster ≤ inst.compactObj yCompact :=
  master_lower_bound_le_compactObj hMaster hCompact.1

/-- **Exact Benders optimality certificate**: if a capacity vector `y` is optimal for the Benders
master problem under some cut pool `cuts` and admits a feasible routing flow for every failure
scenario `s : S`, then `y` is optimal for the full compact formulation. -/
theorem isCompactOptimal_of_isMasterOptimal_and_all_feasible
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    {inst : SNDPInstance V D S M} [DecidableRel inst.graph.Adj]
    {cuts : Finset (BendersCut inst)} {y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ}
    (hMaster : inst.IsMasterOptimal cuts y)
    (hAllFeas : ∀ s : S, ∃ f, inst.IsScenarioFlowFeasible (inst.failed s) y f) :
    inst.IsCompactOptimal y := by
  refine ⟨fun s ↦ ?_, fun y' hy' ↦ hMaster.2 y' (isCompactFeasible_imp_isMasterFeasible cuts hy')⟩
  rcases s with _ | s
  · simpa [SNDPInstance.isMasterBaseFeasible_def] using hMaster.1.1
  · simpa using hAllFeas s

/-- **Full cut-pool equivalence**: a capacity vector `y` is compact feasible if and only if it is
base-scenario feasible and satisfies every valid scenario Benders feasibility cut. -/
theorem isCompactFeasible_iff_isMasterBaseFeasible_and_forall_cuts
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.IsCompactFeasible y ↔
      inst.IsMasterBaseFeasible y ∧ ∀ c : BendersCut inst, c.satisfies y := by
  constructor
  · intro hy
    exact ⟨by simpa [SNDPInstance.isMasterBaseFeasible_def] using hy none,
      fun c ↦ c.satisfies_of_isCompactFeasible hy⟩
  · rintro ⟨hbase, hall⟩ s
    rcases s with _ | s
    · simpa [SNDPInstance.isMasterBaseFeasible_def] using hbase
    · by_contra hinfeas
      have hinfeas' : ¬∃ f, inst.IsScenarioFlowFeasible (inst.failed s) y f := by
        simpa using hinfeas
      obtain ⟨c, _, hviol⟩ :=
        exists_violated_bendersCut_of_scenario_infeasible inst s y hinfeas'
      exact (c.violation_pos_iff_not_satisfies y).mp hviol (hall c)

/-- **Benders optimality/separation dichotomy**: for any master-optimal vector `y`, `y` is
compact optimal if and only if no `BendersCut` has strictly positive violation at `y`. -/
theorem isCompactOptimal_iff_isMasterOptimal_and_no_violated_cut
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    {inst : SNDPInstance V D S M} [DecidableRel inst.graph.Adj]
    {cuts : Finset (BendersCut inst)} {y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ}
    (hMaster : inst.IsMasterOptimal cuts y) :
    inst.IsCompactOptimal y ↔ ¬∃ c : BendersCut inst, 0 < c.violation y := by
  constructor
  · rintro ⟨hcomp, _⟩ ⟨c, hviol⟩
    exact (c.violation_pos_iff_not_satisfies y).mp hviol (c.satisfies_of_isCompactFeasible hcomp)
  · intro hnoviol
    refine isCompactOptimal_of_isMasterOptimal_and_all_feasible hMaster fun s ↦ ?_
    by_contra hinfeas
    obtain ⟨c, _, hviol⟩ :=
      exists_violated_bendersCut_of_scenario_infeasible inst s y hinfeas
    exact hnoviol ⟨c, hviol⟩

/-- Cut-pool monotonicity for master feasibility: enlarging the cut pool shrinks the master
feasible set. -/
theorem isMasterFeasible_mono_cuts
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    {inst : SNDPInstance V D S M} [DecidableRel inst.graph.Adj]
    {cuts₁ cuts₂ : Finset (BendersCut inst)}
    (hsub : cuts₁ ⊆ cuts₂) {y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ}
    (hy : inst.IsMasterFeasible cuts₂ y) :
    inst.IsMasterFeasible cuts₁ y :=
  ⟨hy.1, fun c hc ↦ hy.2 c (hsub hc)⟩

/-- Cut-pool monotonicity for master optimal objectives: adding Benders cuts cannot decrease
the master optimal objective value. -/
theorem isMasterOptimal_le_of_subset_cuts
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    {inst : SNDPInstance V D S M} [DecidableRel inst.graph.Adj]
    {cuts₁ cuts₂ : Finset (BendersCut inst)}
    (hsub : cuts₁ ⊆ cuts₂)
    {y₁ y₂ : ∀ e : inst.graph.edgeSet, M e.1 → ℕ}
    (hy₁ : inst.IsMasterOptimal cuts₁ y₁) (hy₂ : inst.IsMasterOptimal cuts₂ y₂) :
    inst.compactObj y₁ ≤ inst.compactObj y₂ :=
  hy₁.2 y₂ (isMasterFeasible_mono_cuts hsub hy₂.1)

end MasterProblemAndEquivalence

section TriangleBendersWitness

/-- Undirected edge `{0, 1}` in `triangleSNDP.graph`. -/
def triangleEdge01 : triangleSNDP.graph.edgeSet :=
  ⟨s((0 : Fin 3), 1), by decide⟩

/-- Undirected edge `{0, 2}` in `triangleSNDP.graph`. -/
def triangleEdge02 : triangleSNDP.graph.edgeSet :=
  ⟨s((0 : Fin 3), 2), by decide⟩

/-- Undirected edge `{1, 2}` in `triangleSNDP.graph`. -/
def triangleEdge12 : triangleSNDP.graph.edgeSet :=
  ⟨s((1 : Fin 3), 2), by decide⟩

private theorem tri_edge_cases (e : triangleSNDP.graph.edgeSet) :
    e = triangleEdge01 ∨ e = triangleEdge02 ∨ e = triangleEdge12 := by
  rcases e with ⟨e1, he1⟩
  induction e1 using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (⊤ : SimpleGraph (Fin 3)).ne_of_adj he1
    fin_cases u <;> fin_cases v
    · exact False.elim (huv rfl)
    · exact Or.inl (Subtype.ext rfl)
    · exact Or.inr (Or.inl (Subtype.ext rfl))
    · exact Or.inl (Subtype.ext Sym2.eq_swap)
    · exact False.elim (huv rfl)
    · exact Or.inr (Or.inr (Subtype.ext rfl))
    · exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
    · exact Or.inr (Or.inr (Subtype.ext Sym2.eq_swap))
    · exact False.elim (huv rfl)

private theorem tri_installedCap
    (y : ∀ _e : triangleSNDP.graph.edgeSet, Unit → ℕ) (e : triangleSNDP.graph.edgeSet) :
    triangleSNDP.installedCap y e = (y e () : ℝ) := by
  simp only [SNDPInstance.installedCap_apply, Fintype.univ_punit, Finset.sum_singleton]
  change 1 * (y e () : ℝ) = (y e () : ℝ)
  ring

private theorem tri_compactObj
    (y : ∀ _e : triangleSNDP.graph.edgeSet, Unit → ℕ) :
    triangleSNDP.compactObj y = ∑ e : triangleSNDP.graph.edgeSet, (y e () : ℝ) := by
  rw [SNDPInstance.compactObj_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Fintype.univ_punit, Finset.sum_singleton]
  change 1 * (y e () : ℝ) = (y e () : ℝ)
  ring

private theorem tri_compactObj_eq_add_three
    (y : ∀ _e : triangleSNDP.graph.edgeSet, Unit → ℕ) :
    triangleSNDP.compactObj y =
      (y triangleEdge01 () : ℝ) + (y triangleEdge02 () : ℝ) + (y triangleEdge12 () : ℝ) := by
  rw [tri_compactObj]
  have huniv : (Finset.univ : Finset triangleSNDP.graph.edgeSet) =
      {triangleEdge01, triangleEdge02, triangleEdge12} := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact tri_edge_cases e
  have h1 : triangleEdge01 ∉
      ({triangleEdge02, triangleEdge12} : Finset triangleSNDP.graph.edgeSet) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide),
      fun h ↦ absurd (congrArg Subtype.val h) (by decide)⟩
  have h2 : triangleEdge02 ∉ ({triangleEdge12} : Finset triangleSNDP.graph.edgeSet) := by
    simp only [Finset.mem_singleton]
    intro h
    exact absurd (congrArg Subtype.val h) (by decide)
  rw [huniv, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, add_assoc]

private theorem tri_cutEdges_zero :
    cutEdges triangleSNDP.graph {0} = {triangleEdge01, triangleEdge02} := by
  ext e
  rw [mem_cutEdges, Finset.mem_insert, Finset.mem_singleton]
  rcases tri_edge_cases e with rfl | rfl | rfl
  · constructor
    · intro _; exact Or.inl rfl
    · intro _
      refine ⟨⟨(0, 1), by decide⟩, rfl, by simp, by decide⟩
  · constructor
    · intro _; exact Or.inr rfl
    · intro _
      refine ⟨⟨(0, 2), by decide⟩, rfl, by simp, by decide⟩
  · constructor
    · rintro ⟨a, ha, hfst, _⟩
      have h0 : a.fst = 0 := Finset.mem_singleton.mp hfst
      have hmem : (0 : Fin 3) ∈ s((1 : Fin 3), 2) := by
        change (0 : Fin 3) ∈ triangleEdge12.1
        rw [← h0, ← ha]
        exact Sym2.mem_mk_left a.fst a.snd
      exact False.elim (absurd hmem (by decide))
    · rintro (h | h) <;> exact False.elim (absurd (congrArg Subtype.val h) (by decide))

private theorem tri_cutEdges_zero_two :
    cutEdges triangleSNDP.graph {0, 2} = {triangleEdge01, triangleEdge12} := by
  ext e
  rw [mem_cutEdges, Finset.mem_insert, Finset.mem_singleton]
  rcases tri_edge_cases e with rfl | rfl | rfl
  · constructor
    · intro _; exact Or.inl rfl
    · intro _
      refine ⟨⟨(0, 1), by decide⟩, rfl, by simp, by decide⟩
  · constructor
    · rintro ⟨a, ha, _, hsnd⟩
      have hmem : a.snd ∈ s((0 : Fin 3), 2) := by
        change a.snd ∈ triangleEdge02.1
        rw [← ha]
        exact Sym2.mem_mk_right a.fst a.snd
      rw [Sym2.mem_iff] at hmem
      have : a.snd ∈ ({0, 2} : Finset (Fin 3)) := by rcases hmem with h | h <;> simp [h]
      exact False.elim (hsnd this)
    · rintro (h | h) <;> exact False.elim (absurd (congrArg Subtype.val h) (by decide))
  · constructor
    · intro _; exact Or.inr rfl
    · intro _
      refine ⟨⟨(2, 1), by decide⟩, by decide, by simp, by decide⟩

private theorem tri_demand_sum_zero :
    (∑ d : Fin 1 with triangleSNDP.orig d ∈ ({0} : Finset (Fin 3)) ∧
      triangleSNDP.dest d ∉ ({0} : Finset (Fin 3)), triangleSNDP.demand d) = 1 := by
  change (∑ _d : Fin 1 with (0 : Fin 3) ∈ ({0} : Finset (Fin 3)) ∧
    (1 : Fin 3) ∉ ({0} : Finset (Fin 3)), (1 : ℝ)) = 1
  simp

private theorem tri_demand_sum_zero_two :
    (∑ d : Fin 1 with triangleSNDP.orig d ∈ ({0, 2} : Finset (Fin 3)) ∧
      triangleSNDP.dest d ∉ ({0, 2} : Finset (Fin 3)), triangleSNDP.demand d) = 1 := by
  change (∑ _d : Fin 1 with (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) ∧
    (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3)), (1 : ℝ)) = 1
  simp

private theorem tri_failed_01 :
    triangleSNDP.failed ⟨s((0 : Fin 3), 1), by decide⟩ = {triangleEdge01} :=
  rfl

private theorem tri_failed_02 :
    triangleSNDP.failed ⟨s((0 : Fin 3), 2), by decide⟩ = {triangleEdge02} :=
  rfl

private theorem tri_ne_01_02 : triangleEdge01 ≠ triangleEdge02 := by
  intro h
  exact absurd (congrArg Subtype.val h) (by decide)

private theorem tri_ne_01_12 : triangleEdge01 ≠ triangleEdge12 := by
  intro h
  exact absurd (congrArg Subtype.val h) (by decide)

private theorem tri_y_one_apply (e : triangleSNDP.graph.edgeSet) : y_one e () = 1 :=
  rfl

private theorem tri_y_nonSurvivable_01 : y_nonSurvivable triangleEdge01 () = 1 :=
  rfl

private theorem tri_y_nonSurvivable_02 : y_nonSurvivable triangleEdge02 () = 0 :=
  rfl

private theorem tri_y_nonSurvivable_12 : y_nonSurvivable triangleEdge12 () = 0 :=
  rfl

/-- Explicit Benders feasibility cut on `triangleSNDP` for failure scenario `s(0, 1)` induced by
the vertex cut `{0}`. -/
def triangleDirectCut : BendersCut triangleSNDP :=
  BendersCut.ofCutSet triangleSNDP ⟨s((0 : Fin 3), 1), by decide⟩ {0}

/-- Explicit Benders feasibility cut on `triangleSNDP` for failure scenario `s(0, 2)` induced by
the vertex cut `{0}`. -/
def triangleCut02 : BendersCut triangleSNDP :=
  BendersCut.ofCutSet triangleSNDP ⟨s((0 : Fin 3), 2), by decide⟩ {0}

/-- Explicit Benders feasibility cut on `triangleSNDP` for failure scenario `s(0, 1)` induced by
the vertex cut `{0, 2}`. -/
def triangleCut12 : BendersCut triangleSNDP :=
  BendersCut.ofCutSet triangleSNDP ⟨s((0 : Fin 3), 1), by decide⟩ {0, 2}

private theorem tri_sdiff_01_02 :
    ({triangleEdge01, triangleEdge02} : Finset triangleSNDP.graph.edgeSet) \ {triangleEdge01} =
      {triangleEdge02} := by
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hne⟩
    · exact False.elim (hne rfl)
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, tri_ne_01_02.symm⟩

private theorem tri_sdiff_02_01 :
    ({triangleEdge01, triangleEdge02} : Finset triangleSNDP.graph.edgeSet) \ {triangleEdge02} =
      {triangleEdge01} := by
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hne⟩
    · rfl
    · exact False.elim (hne rfl)
  · rintro rfl
    exact ⟨Or.inl rfl, tri_ne_01_02⟩

private theorem tri_sdiff_01_12 :
    ({triangleEdge01, triangleEdge12} : Finset triangleSNDP.graph.edgeSet) \ {triangleEdge01} =
      {triangleEdge12} := by
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hne⟩
    · exact False.elim (hne rfl)
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, tri_ne_01_12.symm⟩

/-- Satisfaction of `triangleDirectCut` on `triangleSNDP` requires at least unit capacity on
edge `s(0, 2)`. -/
theorem satisfies_triangleDirectCut_iff
    (y : ∀ _e : triangleSNDP.graph.edgeSet, Unit → ℕ) :
    triangleDirectCut.satisfies y ↔ 1 ≤ (y triangleEdge02 () : ℝ) := by
  rw [triangleDirectCut, BendersCut.satisfies_ofCutSet_iff, tri_demand_sum_zero, tri_cutEdges_zero,
    tri_failed_01, tri_sdiff_01_02, Finset.sum_singleton, tri_installedCap]

/-- Satisfaction of `triangleCut02` on `triangleSNDP` requires at least unit capacity on
edge `s(0, 1)`. -/
theorem satisfies_triangleCut02_iff
    (y : ∀ _e : triangleSNDP.graph.edgeSet, Unit → ℕ) :
    triangleCut02.satisfies y ↔ 1 ≤ (y triangleEdge01 () : ℝ) := by
  rw [triangleCut02, BendersCut.satisfies_ofCutSet_iff, tri_demand_sum_zero, tri_cutEdges_zero,
    tri_failed_02, tri_sdiff_02_01, Finset.sum_singleton, tri_installedCap]

/-- Satisfaction of `triangleCut12` on `triangleSNDP` requires at least unit capacity on
edge `s(1, 2)`. -/
theorem satisfies_triangleCut12_iff
    (y : ∀ _e : triangleSNDP.graph.edgeSet, Unit → ℕ) :
    triangleCut12.satisfies y ↔ 1 ≤ (y triangleEdge12 () : ℝ) := by
  rw [triangleCut12, BendersCut.satisfies_ofCutSet_iff, tri_demand_sum_zero_two,
    tri_cutEdges_zero_two, tri_failed_01, tri_sdiff_01_12, Finset.sum_singleton,
    tri_installedCap]

/-- At the non-survivable installation vector `y_nonSurvivable`, `triangleDirectCut` has exact
violation magnitude `1`. -/
theorem triangleDirectCut_violation_y_nonSurvivable :
    triangleDirectCut.violation y_nonSurvivable = 1 := by
  rw [BendersCut.violation_def, BendersCut.failedEdges_def, SNDPInstance.cutViolation_def,
    triangleDirectCut, BendersCut.ofCutSet_scenario, BendersCut.ofCutSet_sigma,
    BendersCut.ofCutSet_pi, bendersCutRHS_cutSetDualRay, bendersCutLHS_cutSetDualRay,
    tri_demand_sum_zero, tri_cutEdges_zero, tri_failed_01, tri_sdiff_01_02,
    Finset.sum_singleton, tri_installedCap, tri_y_nonSurvivable_02]
  norm_num

/-- `y_nonSurvivable` violates `triangleDirectCut`. -/
theorem not_satisfies_triangleDirectCut_y_nonSurvivable :
    ¬triangleDirectCut.satisfies y_nonSurvivable := by
  rw [← triangleDirectCut.violation_pos_iff_not_satisfies,
    triangleDirectCut_violation_y_nonSurvivable]
  exact zero_lt_one

/-- `y_one` satisfies `triangleDirectCut`. -/
theorem satisfies_triangleDirectCut_y_one :
    triangleDirectCut.satisfies y_one := by
  rw [satisfies_triangleDirectCut_iff, tri_y_one_apply]
  norm_num

/-- `y_nonSurvivable` is optimal for the initial empty-cut Benders master problem on
`triangleSNDP`, with compact objective `1`. -/
theorem isMasterOptimal_empty_y_nonSurvivable :
    triangleSNDP.IsMasterOptimal ∅ y_nonSurvivable := by
  rw [SNDPInstance.isMasterOptimal_iff, SNDPInstance.isMasterFeasible_empty_iff]
  refine ⟨?_, fun y' hy' ↦ ?_⟩
  · simpa [SNDPInstance.isMasterBaseFeasible_def] using
      isScenarioFlowFeasible_base_y_nonSurvivable
  · rw [SNDPInstance.isMasterFeasible_empty_iff, SNDPInstance.isMasterBaseFeasible_def] at hy'
    obtain ⟨f₀, hf₀⟩ := hy'
    have hbd := exists_demand_sum_le_cut_capacity_of_isScenarioFlowFeasible hf₀ {0}
    rw [tri_demand_sum_zero, tri_cutEdges_zero, Finset.sdiff_empty,
      Finset.sum_pair tri_ne_01_02, tri_installedCap, tri_installedCap] at hbd
    have hobj_ns : triangleSNDP.compactObj y_nonSurvivable = 1 := by
      rw [tri_compactObj_eq_add_three, tri_y_nonSurvivable_01, tri_y_nonSurvivable_02,
        tri_y_nonSurvivable_12]
      norm_num
    rw [hobj_ns, tri_compactObj_eq_add_three]
    have hnonneg : 0 ≤ (y' triangleEdge12 () : ℝ) := Nat.cast_nonneg _
    linarith

/-- Adding `triangleDirectCut` preserves master feasibility of `y_one` while cutting off
`y_nonSurvivable`. -/
theorem isMasterFeasible_singleton_separation :
    triangleSNDP.IsMasterFeasible {triangleDirectCut} y_one ∧
      ¬triangleSNDP.IsMasterFeasible {triangleDirectCut} y_nonSurvivable := by
  refine ⟨isCompactFeasible_imp_isMasterFeasible {triangleDirectCut} isCompactFeasible_y_one, ?_⟩
  intro hy
  exact not_satisfies_triangleDirectCut_y_nonSurvivable
    (hy.2 triangleDirectCut (Finset.mem_singleton_self _))

private theorem tri_direct_ne_cut02 : triangleDirectCut ≠ triangleCut02 := by
  intro h
  have hs := congrArg BendersCut.scenario h
  exact absurd (congrArg Subtype.val hs) (by decide)

private theorem tri_direct_ne_cut12 : triangleDirectCut ≠ triangleCut12 := by
  intro h
  have hsig : triangleDirectCut.sigma 0 2 = triangleCut12.sigma 0 2 := by
    rw [h]
  simp only [triangleDirectCut, triangleCut12, BendersCut.ofCutSet_sigma,
    cutSetDualRaySigma_apply] at hsig
  change (if (0 : Fin 3) ∈ ({0} : Finset (Fin 3)) ∧ (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) then
      (if (2 : Fin 3) ∈ ({0} : Finset (Fin 3)) then (-1 : ℝ) else 0) else 0) =
    (if (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) ∧ (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3)) then
      (if (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) then (-1 : ℝ) else 0) else 0) at hsig
  norm_num at hsig

private theorem tri_cut02_ne_cut12 : triangleCut02 ≠ triangleCut12 := by
  intro h
  have hs := congrArg BendersCut.scenario h
  exact absurd (congrArg Subtype.val hs) (by decide)

/-- The three-cut Benders master pool `{triangleDirectCut, triangleCut02, triangleCut12}` on
`triangleSNDP`. -/
def triangleOptimalCuts : Finset (BendersCut triangleSNDP) :=
  Finset.cons triangleDirectCut
    (Finset.cons triangleCut02 (Finset.cons triangleCut12 ∅ (by simp))
      (by simp [tri_cut02_ne_cut12]))
    (by simp [tri_direct_ne_cut02, tri_direct_ne_cut12])

/-- Definitional unfolding of `triangleOptimalCuts`. -/
theorem triangleOptimalCuts_def :
    triangleOptimalCuts =
      Finset.cons triangleDirectCut
        (Finset.cons triangleCut02 (Finset.cons triangleCut12 ∅ (by simp))
          (by simp [tri_cut02_ne_cut12]))
        (by simp [tri_direct_ne_cut02, tri_direct_ne_cut12]) :=
  rfl

/-- Adding the three cut-set Benders cuts raises the Benders master optimal objective on
`triangleSNDP` from `1` to `3`, where `y_one` is both master optimal and compact optimal. -/
theorem isMasterOptimal_triangleOptimalCuts_y_one :
    triangleSNDP.IsMasterOptimal triangleOptimalCuts y_one := by
  refine ⟨isCompactFeasible_imp_isMasterFeasible triangleOptimalCuts isCompactFeasible_y_one,
    fun y' hy' ↦ ?_⟩
  have hc1 : triangleDirectCut.satisfies y' :=
    hy'.2 triangleDirectCut (Finset.mem_cons_self _ _)
  have hc2 : triangleCut02.satisfies y' :=
    hy'.2 triangleCut02 (Finset.mem_cons.mpr (Or.inr (Finset.mem_cons_self _ _)))
  have hc3 : triangleCut12.satisfies y' :=
    hy'.2 triangleCut12
      (Finset.mem_cons.mpr (Or.inr (Finset.mem_cons.mpr (Or.inr (Finset.mem_cons_self _ _)))))
  rw [satisfies_triangleDirectCut_iff] at hc1
  rw [satisfies_triangleCut02_iff] at hc2
  rw [satisfies_triangleCut12_iff] at hc3
  rw [compactObj_y_one, tri_compactObj_eq_add_three]
  linarith

end TriangleBendersWitness

end Papers.arxiv_2604_09031
