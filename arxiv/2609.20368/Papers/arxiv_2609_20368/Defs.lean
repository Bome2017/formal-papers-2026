module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Niederer, Christoph Hansknecht,
   Andreas Potschka, Ekaterina Kostina, "Constraint Qualifications and Gradient Flows for Block
   Vanishing Constraint Problems", arXiv:2609.20368, https://arxiv.org/abs/2609.20368. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.VanishingConstraints.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Block Vanishing Constraint Problems: Core Definitions and Linearized Cone

Core definitions, active index sets, Lemma 1, and Definitions 1–2 for Mathematical Programs with
Blocks of Vanishing Constraints (MPBVCs) from Niederer, Hansknecht, Potschka, and Kostina,
*Constraint Qualifications and Gradient Flows for Block Vanishing Constraint Problems*
(`arXiv:2609.20368`):

- Problem `(MPBVC)` (`BlockVanishingProgram`), feasibility (`IsFeasible`, `feasibleSet`),
  standard nonlinear program reformulation (`toNonlinearProgram`), and active index sets
  `indexSetPosPos`, `indexSetPos0`, `indexSet0Pos`, `indexSet00`, `indexSet0Neg`, `indexSet0`,
  `activeIneqSet`, together with block-level projections `indexSet*H` and bi-active partitions
  `IsBiActivePartition`, `biActiveVC`.
- **Lemma 1** (`sec:linearized_cone_def`): exact characterization of the linearized cone
  `mpbvcLinearizedCone` of `(MPBVC)` (`toNonlinearProgram_linearizedFeasibleCone_eq`).
- **Definition 1** (`vanishing: def: ACQ`): Abadie (`HasACQ`) and Guignard (`HasGCQ`) constraint
  qualifications for `(MPBVC)`, linked directly to `Optimization.NonlinearProgram.HasGCQ`.
- BVC Lagrangian (`bvcLagrangian`) and **Definition 2** (`vanishing: def: kkt`): strong
  stationarity (`HasStrongStationarySigns`, `IsStronglyStationary`).
-/

public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2609_20368

/-! ### 1. MPBVC Definition, Feasibility, and NLP Reformulation -/

/-- A Mathematical Program with Blocks of Vanishing Constraints `(MPBVC)` over `E`:
minimize `obj x` subject to `eqCon k x = 0` (`k : ιEq`), `0 ≤ ineqCon l x` (`l : ιIneq`),
`0 ≤ controlCon i x` (`i : ιH`), and `0 ≤ vanishCon i j x * controlCon i x`
(`i : ιH`, `j : ιG`). -/
@[ext]
structure BlockVanishingProgram (E ιEq ιIneq ιH ιG : Type*) where
  /-- Objective function `f : E → ℝ`. -/
  obj : E → ℝ
  /-- Equality constraint functions `g_k(x) = 0`. -/
  eqCon : ιEq → E → ℝ
  /-- Standard inequality constraint functions `h_l(x) ≥ 0`. -/
  ineqCon : ιIneq → E → ℝ
  /-- Controlling constraint functions `H_i(x) ≥ 0`. -/
  controlCon : ιH → E → ℝ
  /-- Block vanishing constraint functions `G_{i,j}(x) * H_i(x) ≥ 0`. -/
  vanishCon : ιH → ιG → E → ℝ

namespace BlockVanishingProgram

section FeasibilityAndNLP

variable {E ιEq ιIneq ιH ιG : Type*}

/-- Feasibility predicate for a `BlockVanishingProgram` (`eq:mpbvc`). -/
def IsFeasible (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Prop :=
  (∀ k, P.eqCon k x = 0) ∧ (∀ l, 0 ≤ P.ineqCon l x) ∧
    (∀ i, 0 ≤ P.controlCon i x) ∧ (∀ i j, 0 ≤ P.vanishCon i j x * P.controlCon i x)

/-- Definitional unfolding of `BlockVanishingProgram.IsFeasible`. -/
theorem isFeasible_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.IsFeasible x = ((∀ k, P.eqCon k x = 0) ∧ (∀ l, 0 ≤ P.ineqCon l x) ∧
      (∀ i, 0 ≤ P.controlCon i x) ∧ (∀ i j, 0 ≤ P.vanishCon i j x * P.controlCon i x)) := by rfl

/-- Logical characterization of `BlockVanishingProgram.IsFeasible`. -/
@[simp]
theorem isFeasible_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.IsFeasible x ↔ (∀ k, P.eqCon k x = 0) ∧ (∀ l, 0 ≤ P.ineqCon l x) ∧
      (∀ i, 0 ≤ P.controlCon i x) ∧ (∀ i j, 0 ≤ P.vanishCon i j x * P.controlCon i x) := by rfl

/-- The feasible set `{x | P.IsFeasible x}` of an MPBVC `P`. -/
def feasibleSet (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) : Set E :=
  {x | P.IsFeasible x}

/-- Definitional unfolding of `BlockVanishingProgram.feasibleSet`. -/
theorem feasibleSet_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) :
    P.feasibleSet = {x | P.IsFeasible x} := by rfl

/-- Membership characterization for `BlockVanishingProgram.feasibleSet`. -/
@[simp]
theorem mem_feasibleSet_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := by rfl

/-- Standard `Optimization.NonlinearProgram` reformulation of an MPBVC, collecting `ineqCon`,
`controlCon`, and the product constraints `vanishCon i j * controlCon i` into
`ιIneq ⊕ ιH ⊕ (ιH × ιG)`. -/
def toNonlinearProgram (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) :
    Optimization.NonlinearProgram E ιEq (ιIneq ⊕ ιH ⊕ (ιH × ιG)) where
  obj := P.obj
  eqCon := P.eqCon
  ineqCon := Sum.elim P.ineqCon
    (Sum.elim P.controlCon (fun p x ↦ P.vanishCon p.1 p.2 x * P.controlCon p.1 x))

/-- Definitional unfolding of `BlockVanishingProgram.toNonlinearProgram`. -/
theorem toNonlinearProgram_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) :
    P.toNonlinearProgram =
      { obj := P.obj
        eqCon := P.eqCon
        ineqCon := Sum.elim P.ineqCon
          (Sum.elim P.controlCon (fun p x ↦ P.vanishCon p.1 p.2 x * P.controlCon p.1 x)) } := by rfl

@[simp]
theorem toNonlinearProgram_obj (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) :
    P.toNonlinearProgram.obj = P.obj := by rfl

@[simp]
theorem toNonlinearProgram_eqCon (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) :
    P.toNonlinearProgram.eqCon = P.eqCon := by rfl

@[simp]
theorem toNonlinearProgram_ineqCon_inl (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (l : ιIneq) :
    P.toNonlinearProgram.ineqCon (Sum.inl l) = P.ineqCon l := by rfl

@[simp]
theorem toNonlinearProgram_ineqCon_inr_inl (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (i : ιH) :
    P.toNonlinearProgram.ineqCon (Sum.inr (Sum.inl i)) = P.controlCon i := by rfl

@[simp]
theorem toNonlinearProgram_ineqCon_inr_inr (P : BlockVanishingProgram E ιEq ιIneq ιH ιG)
    (p : ιH × ιG) :
    P.toNonlinearProgram.ineqCon (Sum.inr (Sum.inr p)) =
      (fun x ↦ P.vanishCon p.1 p.2 x * P.controlCon p.1 x) := by rfl

/-- Feasibility of `P.toNonlinearProgram` coincides with `P.IsFeasible`. -/
theorem toNonlinearProgram_isFeasible_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} :
    P.toNonlinearProgram.IsFeasible x ↔ P.IsFeasible x := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, isFeasible_iff]
  simp [Sum.forall, Prod.forall]

/-- The feasible set of `P.toNonlinearProgram` equals `P.feasibleSet`. -/
@[simp]
theorem toNonlinearProgram_feasibleSet (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) :
    P.toNonlinearProgram.feasibleSet = P.feasibleSet := by
  ext x
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, mem_feasibleSet_iff,
    toNonlinearProgram_isFeasible_iff]

end FeasibilityAndNLP

/-! ### 2. Active Index Sets and Block Projections (`vanishing: indexsets`) -/

section IndexSets

variable {E ιEq ιIneq ιH ιG : Type*}

/-- Active standard inequality indices `ℐ_h(x) = {l | h_l(x) = 0}`. -/
def activeIneqSet (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set ιIneq :=
  {l | P.ineqCon l x = 0}

theorem activeIneqSet_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.activeIneqSet x = {l | P.ineqCon l x = 0} := by rfl

@[simp]
theorem mem_activeIneqSet_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} {l : ιIneq} :
    l ∈ P.activeIneqSet x ↔ P.ineqCon l x = 0 := by rfl

/-- Strictly interior VC indices `ℐ_{(+,+)}(x) = {(i,j) | H_i(x) > 0, G_{i,j}(x) > 0}`. -/
def indexSetPosPos (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set (ιH × ιG) :=
  {p | 0 < P.controlCon p.1 x ∧ 0 < P.vanishCon p.1 p.2 x}

theorem indexSetPosPos_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.indexSetPosPos x = {p | 0 < P.controlCon p.1 x ∧ 0 < P.vanishCon p.1 p.2 x} := by rfl

@[simp]
theorem mem_indexSetPosPos_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    {p : ιH × ιG} :
    p ∈ P.indexSetPosPos x ↔ 0 < P.controlCon p.1 x ∧ 0 < P.vanishCon p.1 p.2 x := by rfl

/-- Positive-control, zero-vanishing indices `ℐ_{(+,0)}(x) = {(i,j) | H_i(x) > 0, G_{i,j}(x) = 0}`.
-/
def indexSetPos0 (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set (ιH × ιG) :=
  {p | 0 < P.controlCon p.1 x ∧ P.vanishCon p.1 p.2 x = 0}

theorem indexSetPos0_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.indexSetPos0 x = {p | 0 < P.controlCon p.1 x ∧ P.vanishCon p.1 p.2 x = 0} := by rfl

@[simp]
theorem mem_indexSetPos0_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    {p : ιH × ιG} :
    p ∈ P.indexSetPos0 x ↔ 0 < P.controlCon p.1 x ∧ P.vanishCon p.1 p.2 x = 0 := by rfl

/-- Active-control, positive-vanishing indices
`ℐ_{(0,+)}(x) = {(i,j) | H_i(x) = 0, G_{i,j}(x) > 0}`. -/
def indexSet0Pos (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set (ιH × ιG) :=
  {p | P.controlCon p.1 x = 0 ∧ 0 < P.vanishCon p.1 p.2 x}

theorem indexSet0Pos_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.indexSet0Pos x = {p | P.controlCon p.1 x = 0 ∧ 0 < P.vanishCon p.1 p.2 x} := by rfl

@[simp]
theorem mem_indexSet0Pos_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    {p : ιH × ιG} :
    p ∈ P.indexSet0Pos x ↔ P.controlCon p.1 x = 0 ∧ 0 < P.vanishCon p.1 p.2 x := by rfl

/-- Bi-active indices `ℐ_{(0,0)}(x) = {(i,j) | H_i(x) = 0, G_{i,j}(x) = 0}`. -/
def indexSet00 (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set (ιH × ιG) :=
  {p | P.controlCon p.1 x = 0 ∧ P.vanishCon p.1 p.2 x = 0}

theorem indexSet00_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.indexSet00 x = {p | P.controlCon p.1 x = 0 ∧ P.vanishCon p.1 p.2 x = 0} := by rfl

@[simp]
theorem mem_indexSet00_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    {p : ιH × ιG} :
    p ∈ P.indexSet00 x ↔ P.controlCon p.1 x = 0 ∧ P.vanishCon p.1 p.2 x = 0 := by rfl

/-- Active-control, negative-vanishing indices
`ℐ_{(0,-)}(x) = {(i,j) | H_i(x) = 0, G_{i,j}(x) < 0}`. -/
def indexSet0Neg (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set (ιH × ιG) :=
  {p | P.controlCon p.1 x = 0 ∧ P.vanishCon p.1 p.2 x < 0}

theorem indexSet0Neg_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.indexSet0Neg x = {p | P.controlCon p.1 x = 0 ∧ P.vanishCon p.1 p.2 x < 0} := by rfl

@[simp]
theorem mem_indexSet0Neg_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    {p : ιH × ιG} :
    p ∈ P.indexSet0Neg x ↔ P.controlCon p.1 x = 0 ∧ P.vanishCon p.1 p.2 x < 0 := by rfl

/-- Active-control VC pairs `ℐ_0(x) = ℐ_{(0,+)}(x) ∪ ℐ_{(0,0)}(x) ∪ ℐ_{(0,-)}(x)`. -/
def indexSet0 (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set (ιH × ιG) :=
  {p | P.controlCon p.1 x = 0}

theorem indexSet0_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.indexSet0 x = {p | P.controlCon p.1 x = 0} := by rfl

@[simp]
theorem mem_indexSet0_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} {p : ιH × ιG} :
    p ∈ P.indexSet0 x ↔ P.controlCon p.1 x = 0 := by rfl

/-- Projection of a pair index set `M ⊆ ιH × ιG` onto controlling-constraint indices `ιH`. -/
def projH (M : Set (ιH × ιG)) : Set ιH := {i | ∃ j, (i, j) ∈ M}

theorem projH_def (M : Set (ιH × ιG)) : projH M = {i | ∃ j, (i, j) ∈ M} := by rfl

@[simp]
theorem mem_projH_iff {M : Set (ιH × ιG)} {i : ιH} : i ∈ projH M ↔ ∃ j, (i, j) ∈ M := by rfl

/-- Block projection `ℐ_{(+,+)}^H(x)`. -/
def indexSetPosPosH (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set ιH :=
  projH (P.indexSetPosPos x)

theorem indexSetPosPosH_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.indexSetPosPosH x = projH (P.indexSetPosPos x) := by rfl

@[simp]
theorem mem_indexSetPosPosH_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} {i : ιH} :
    i ∈ P.indexSetPosPosH x ↔ ∃ j, 0 < P.controlCon i x ∧ 0 < P.vanishCon i j x := by rfl

/-- Block projection `ℐ_{(+,0)}^H(x)`. -/
def indexSetPos0H (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set ιH :=
  projH (P.indexSetPos0 x)

theorem indexSetPos0H_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.indexSetPos0H x = projH (P.indexSetPos0 x) := by rfl

@[simp]
theorem mem_indexSetPos0H_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} {i : ιH} :
    i ∈ P.indexSetPos0H x ↔ ∃ j, 0 < P.controlCon i x ∧ P.vanishCon i j x = 0 := by rfl

/-- Block projection `ℐ_{(0,+)}^H(x)`. -/
def indexSet0PosH (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set ιH :=
  projH (P.indexSet0Pos x)

theorem indexSet0PosH_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.indexSet0PosH x = projH (P.indexSet0Pos x) := by rfl

@[simp]
theorem mem_indexSet0PosH_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} {i : ιH} :
    i ∈ P.indexSet0PosH x ↔ ∃ j, P.controlCon i x = 0 ∧ 0 < P.vanishCon i j x := by rfl

/-- Block projection `ℐ_{(0,0)}^H(x)`. -/
def indexSet00H (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set ιH :=
  projH (P.indexSet00 x)

theorem indexSet00H_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.indexSet00H x = projH (P.indexSet00 x) := by rfl

@[simp]
theorem mem_indexSet00H_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} {i : ιH} :
    i ∈ P.indexSet00H x ↔ ∃ j, P.controlCon i x = 0 ∧ P.vanishCon i j x = 0 := by rfl

/-- Block projection `ℐ_{(0,-)}^H(x)`. -/
def indexSet0NegH (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set ιH :=
  projH (P.indexSet0Neg x)

theorem indexSet0NegH_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.indexSet0NegH x = projH (P.indexSet0Neg x) := by rfl

@[simp]
theorem mem_indexSet0NegH_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} {i : ιH} :
    i ∈ P.indexSet0NegH x ↔ ∃ j, P.controlCon i x = 0 ∧ P.vanishCon i j x < 0 := by rfl

/-- Block projection `ℐ_0^H(x)`. Under `[Nonempty ιG]`, this coincides with
`{i | P.controlCon i x = 0}`. -/
def indexSet0H (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set ιH :=
  projH (P.indexSet0 x)

theorem indexSet0H_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.indexSet0H x = projH (P.indexSet0 x) := by rfl

@[simp]
theorem mem_indexSet0H_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} {i : ιH} :
    i ∈ P.indexSet0H x ↔ ∃ _ : ιG, P.controlCon i x = 0 := by rfl

/-- Under `[Nonempty ιG]`, `i ∈ P.indexSet0H x ↔ P.controlCon i x = 0`. -/
theorem mem_indexSet0H_iff_eq_zero [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} {i : ιH} :
    i ∈ P.indexSet0H x ↔ P.controlCon i x = 0 :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Classical.arbitrary ιG, h⟩⟩

/-- Trichotomy decomposition of `P.indexSet0 x`. -/
theorem mem_indexSet0_iff_or (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    {p : ιH × ιG} :
    p ∈ P.indexSet0 x ↔
      p ∈ P.indexSet00 x ∨ p ∈ P.indexSet0Pos x ∨ p ∈ P.indexSet0Neg x := by
  simp only [mem_indexSet0_iff, mem_indexSet00_iff, mem_indexSet0Pos_iff, mem_indexSet0Neg_iff]
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rcases h with h | h | h <;> exact h.1⟩
  rcases lt_trichotomy (P.vanishCon p.1 p.2 x) 0 with hneg | hzero | hpos
  · exact Or.inr (Or.inr ⟨h0, hneg⟩)
  · exact Or.inl ⟨h0, hzero⟩
  · exact Or.inr (Or.inl ⟨h0, hpos⟩)

/-- Decomposition of `P.indexSet0H x` into `ℐ_{(0,0)}^H ∪ ℐ_{(0,+)}^H ∪ ℐ_{(0,-)}^H`. -/
theorem mem_indexSet0H_iff_or (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} {i : ιH} :
    i ∈ P.indexSet0H x ↔
      i ∈ P.indexSet00H x ∨ i ∈ P.indexSet0PosH x ∨ i ∈ P.indexSet0NegH x := by
  simp only [mem_indexSet0H_iff, mem_indexSet00H_iff, mem_indexSet0PosH_iff, mem_indexSet0NegH_iff]
  constructor
  · rintro ⟨j, hj⟩
    rcases lt_trichotomy (P.vanishCon i j x) 0 with hneg | hzero | hpos
    · exact Or.inr (Or.inr ⟨j, hj, hneg⟩)
    · exact Or.inl ⟨j, hj, hzero⟩
    · exact Or.inr (Or.inl ⟨j, hj, hpos⟩)
  · rintro (⟨j, hj, _⟩ | ⟨j, hj, _⟩ | ⟨j, hj, _⟩) <;> exact ⟨j, hj⟩

/-- At a feasible point `x`, every positive-control block satisfies `0 ≤ P.vanishCon i j x`. -/
theorem vanishCon_nonneg_of_controlCon_pos {P : BlockVanishingProgram E ιEq ιIneq ιH ιG} {x : E}
    (hx : P.IsFeasible x) {i : ιH} {j : ιG} (hi : 0 < P.controlCon i x) :
    0 ≤ P.vanishCon i j x :=
  nonneg_of_mul_nonneg_left (hx.2.2.2 i j) hi

/-- At a feasible point `x` with `[Nonempty ιG]`, a controlling index has `0 < P.controlCon i x`
if and only if `i ∈ P.indexSetPosPosH x ∪ P.indexSetPos0H x`. -/
theorem controlCon_pos_iff_mem_posH [Nonempty ιG] {P : BlockVanishingProgram E ιEq ιIneq ιH ιG}
    {x : E} (hx : P.IsFeasible x) {i : ιH} :
    0 < P.controlCon i x ↔ i ∈ P.indexSetPosPosH x ∪ P.indexSetPos0H x := by
  simp only [Set.mem_union, mem_indexSetPosPosH_iff, mem_indexSetPos0H_iff]
  constructor
  · intro hpos
    let j := Classical.arbitrary ιG
    rcases eq_or_lt_of_le (vanishCon_nonneg_of_controlCon_pos hx (j := j) hpos) with h0 | hGpos
    · exact Or.inr ⟨j, hpos, h0.symm⟩
    · exact Or.inl ⟨j, hpos, hGpos⟩
  · rintro (⟨_, hpos, _⟩ | ⟨_, hpos, _⟩) <;> exact hpos

/-- Partition predicate `ℬ_+^H ∪̇ ℬ_0^H = ℐ_{(0,0)}^H(x)` for the bi-active controlling indices. -/
def IsBiActivePartition (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (Bpos Bzero : Set ιH) : Prop :=
  Disjoint Bpos Bzero ∧ Bpos ∪ Bzero = P.indexSet00H x

theorem isBiActivePartition_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (Bpos Bzero : Set ιH) :
    P.IsBiActivePartition x Bpos Bzero =
      (Disjoint Bpos Bzero ∧ Bpos ∪ Bzero = P.indexSet00H x) := by rfl

@[simp]
theorem isBiActivePartition_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (Bpos Bzero : Set ιH) :
    P.IsBiActivePartition x Bpos Bzero ↔
      Disjoint Bpos Bzero ∧ Bpos ∪ Bzero = P.indexSet00H x := by rfl

/-- Bi-active VC index set `ℬ_+ = {(i,j) ∈ ℐ_{(0,0)}(x) | i ∈ ℬ_+^H}` associated to `Bpos`. -/
def biActiveVC (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) (Bpos : Set ιH) :
    Set (ιH × ιG) :=
  {p | p ∈ P.indexSet00 x ∧ p.1 ∈ Bpos}

theorem biActiveVC_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) (Bpos : Set ιH) :
    P.biActiveVC x Bpos = {p | p ∈ P.indexSet00 x ∧ p.1 ∈ Bpos} := by rfl

@[simp]
theorem mem_biActiveVC_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} {Bpos : Set ιH}
    {p : ιH × ιG} :
    p ∈ P.biActiveVC x Bpos ↔ p ∈ P.indexSet00 x ∧ p.1 ∈ Bpos := by rfl

end IndexSets

/-! ### 3. Lemma 1: Linearized Cone of `(MPBVC)` (`sec:linearized_cone_def`) -/

section LinearizedCone

variable {E ιEq ιIneq ιH ιG : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linearized cone `ℒ(x⋆)` of `(MPBVC)` from Lemma 1 (`eq:mpbvc-L(x)`). -/
def mpbvcLinearizedCone (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set E :=
  {d | (∀ k, fderiv ℝ (P.eqCon k) x d = 0) ∧
    (∀ l ∈ P.activeIneqSet x, 0 ≤ fderiv ℝ (P.ineqCon l) x d) ∧
    (∀ i ∈ P.indexSet0NegH x, fderiv ℝ (P.controlCon i) x d = 0) ∧
    (∀ i ∈ P.indexSet00H x ∪ P.indexSet0PosH x, 0 ≤ fderiv ℝ (P.controlCon i) x d) ∧
    (∀ p ∈ P.indexSetPos0 x, 0 ≤ fderiv ℝ (P.vanishCon p.1 p.2) x d)}

theorem mpbvcLinearizedCone_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.mpbvcLinearizedCone x =
      {d | (∀ k, fderiv ℝ (P.eqCon k) x d = 0) ∧
        (∀ l ∈ P.activeIneqSet x, 0 ≤ fderiv ℝ (P.ineqCon l) x d) ∧
        (∀ i ∈ P.indexSet0NegH x, fderiv ℝ (P.controlCon i) x d = 0) ∧
        (∀ i ∈ P.indexSet00H x ∪ P.indexSet0PosH x, 0 ≤ fderiv ℝ (P.controlCon i) x d) ∧
        (∀ p ∈ P.indexSetPos0 x, 0 ≤ fderiv ℝ (P.vanishCon p.1 p.2) x d)} := by rfl

@[simp]
theorem mem_mpbvcLinearizedCone_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x d : E} :
    d ∈ P.mpbvcLinearizedCone x ↔
      (∀ k, fderiv ℝ (P.eqCon k) x d = 0) ∧
        (∀ l ∈ P.activeIneqSet x, 0 ≤ fderiv ℝ (P.ineqCon l) x d) ∧
        (∀ i ∈ P.indexSet0NegH x, fderiv ℝ (P.controlCon i) x d = 0) ∧
        (∀ i ∈ P.indexSet00H x ∪ P.indexSet0PosH x, 0 ≤ fderiv ℝ (P.controlCon i) x d) ∧
        (∀ p ∈ P.indexSetPos0 x, 0 ≤ fderiv ℝ (P.vanishCon p.1 p.2) x d) := by rfl

/-- **Lemma 1** (`sec:linearized_cone_def`, `eq:mpbvc-L(x)`): at a feasible point `x` of `(MPBVC)`
with nonempty block index type `ιG` and Fréchet differentiable controlling and vanishing
constraints, the standard NLP linearized cone of `P.toNonlinearProgram` equals
`P.mpbvcLinearizedCone x`. -/
theorem toNonlinearProgram_linearizedFeasibleCone_eq [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} (hx : P.IsFeasible x)
    (hH : ∀ i, DifferentiableAt ℝ (P.controlCon i) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x) :
    P.toNonlinearProgram.linearizedFeasibleCone x = P.mpbvcLinearizedCone x := by
  ext d
  rw [Optimization.NonlinearProgram.mem_linearizedFeasibleCone_iff, mem_mpbvcLinearizedCone_iff]
  have heq : (∀ k, fderiv ℝ (P.toNonlinearProgram.eqCon k) x d = 0) ↔
      (∀ k, fderiv ℝ (P.eqCon k) x d = 0) := by rfl
  rw [heq]
  refine and_congr_right fun _ ↦ ?_
  have hprod : ∀ p : ιH × ιG,
      fderiv ℝ (fun y ↦ P.vanishCon p.1 p.2 y * P.controlCon p.1 y) x d =
        P.vanishCon p.1 p.2 x * fderiv ℝ (P.controlCon p.1) x d +
          P.controlCon p.1 x * fderiv ℝ (P.vanishCon p.1 p.2) x d := fun p ↦ by
    have hf : fderiv ℝ (fun y ↦ P.vanishCon p.1 p.2 y * P.controlCon p.1 y) x =
        P.vanishCon p.1 p.2 x • fderiv ℝ (P.controlCon p.1) x +
          P.controlCon p.1 x • fderiv ℝ (P.vanishCon p.1 p.2) x :=
      ((hG p.1 p.2).hasFDerivAt.fun_mul (hH p.1).hasFDerivAt).fderiv
    rw [hf]; rfl
  constructor
  · intro hineq
    refine ⟨fun l hl ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun p hp ↦ ?_⟩
    · exact hineq (Sum.inl l) (by rw [Optimization.NonlinearProgram.mem_activeSet_iff]; exact hl)
    · rcases hi with ⟨j, hH0, hGneg⟩
      have h1 : 0 ≤ fderiv ℝ (P.controlCon i) x d :=
        hineq (Sum.inr (Sum.inl i)) (by
          rw [Optimization.NonlinearProgram.mem_activeSet_iff]; exact hH0)
      have h2' := hineq (Sum.inr (Sum.inr (i, j))) (by
        rw [Optimization.NonlinearProgram.mem_activeSet_iff, toNonlinearProgram_ineqCon_inr_inr]
        simp [hH0])
      rw [toNonlinearProgram_ineqCon_inr_inr, hprod (i, j), hH0, zero_mul, add_zero] at h2'
      have hle : fderiv ℝ (P.controlCon i) x d ≤ 0 := by
        by_contra! hgt
        linarith [mul_neg_of_neg_of_pos hGneg hgt]
      exact le_antisymm hle h1
    · have hH0 : P.controlCon i x = 0 := by
        rcases hi with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> exact h0
      exact hineq (Sum.inr (Sum.inl i)) (by
        rw [Optimization.NonlinearProgram.mem_activeSet_iff]; exact hH0)
    · have h2' := hineq (Sum.inr (Sum.inr p)) (by
        rw [Optimization.NonlinearProgram.mem_activeSet_iff, toNonlinearProgram_ineqCon_inr_inr]
        simp [hp.2])
      rw [toNonlinearProgram_ineqCon_inr_inr, hprod p, hp.2, zero_mul, zero_add] at h2'
      exact nonneg_of_mul_nonneg_right h2' hp.1
  · rintro ⟨hIneq, h0Neg, h00p, hPos0⟩ s hs
    rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hs
    rcases s with l | i | p
    · exact hIneq l hs
    · have hi0 : i ∈ P.indexSet0H x := (P.mem_indexSet0H_iff_eq_zero).2 hs
      rcases (P.mem_indexSet0H_iff_or).1 hi0 with hi | hi | hi
      · exact h00p i (Or.inl hi)
      · exact h00p i (Or.inr hi)
      · exact (h0Neg i hi).ge
    · rw [toNonlinearProgram_ineqCon_inr_inr] at hs ⊢
      rw [hprod p]
      rcases mul_eq_zero.1 hs with hGp | hHp
      · rcases eq_or_lt_of_le (hx.2.2.1 p.1) with hH0 | hHpos
        · rw [hGp, ← hH0, zero_mul, zero_mul, add_zero]
        · rw [hGp, zero_mul, zero_add]
          exact mul_nonneg hHpos.le (hPos0 p ⟨hHpos, hGp⟩)
      · rw [hHp, zero_mul, add_zero]
        rcases lt_trichotomy (P.vanishCon p.1 p.2 x) 0 with hneg | hzero | hpos
        · rw [h0Neg p.1 ⟨p.2, hHp, hneg⟩, mul_zero]
        · rw [hzero, zero_mul]
        · exact mul_nonneg hpos.le (h00p p.1 (Or.inr ⟨p.2, hHp, hpos⟩))

/-- Every Bouligand tangent vector to `P.feasibleSet` belongs to `P.mpbvcLinearizedCone x`. -/
theorem tangentConeAt_feasibleSet_subset_mpbvcLinearizedCone [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} (hx : P.IsFeasible x)
    (hEq : ∀ k, DifferentiableAt ℝ (P.eqCon k) x)
    (hIneq : ∀ l, DifferentiableAt ℝ (P.ineqCon l) x)
    (hH : ∀ i, DifferentiableAt ℝ (P.controlCon i) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x) :
    tangentConeAt ℝ≥0 P.feasibleSet x ⊆ P.mpbvcLinearizedCone x := by
  rw [← P.toNonlinearProgram_feasibleSet]
  have hsub := P.toNonlinearProgram.tangentConeAt_feasibleSet_subset_linearizedFeasibleCone
    (P.toNonlinearProgram_isFeasible_iff.2 hx) hEq fun s ↦ by
      rcases s with l | i | p
      · exact hIneq l
      · exact hH i
      · exact (hG p.1 p.2).mul (hH p.1)
  rwa [P.toNonlinearProgram_linearizedFeasibleCone_eq hx hH hG] at hsub

end LinearizedCone

/-! ### 4. Definition 1: Abadie and Guignard Constraint Qualifications (`vanishing: def: ACQ`) -/

section ACQAndGCQ

variable {E ιEq ιIneq ιH ιG : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Definition 1(a)** (`vanishing: def: ACQ`): Abadie Constraint Qualification (ACQ) for
`(MPBVC)` at `x`: `x` is feasible and `tangentConeAt ℝ≥0 P.feasibleSet x = P.mpbvcLinearizedCone x`.
-/
def HasACQ (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Prop :=
  P.IsFeasible x ∧ tangentConeAt ℝ≥0 P.feasibleSet x = P.mpbvcLinearizedCone x

theorem hasACQ_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.HasACQ x =
      (P.IsFeasible x ∧ tangentConeAt ℝ≥0 P.feasibleSet x = P.mpbvcLinearizedCone x) := by rfl

@[simp]
theorem hasACQ_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.HasACQ x ↔
      P.IsFeasible x ∧ tangentConeAt ℝ≥0 P.feasibleSet x = P.mpbvcLinearizedCone x := by rfl

/-- **Definition 1(b)** (`vanishing: def: ACQ`): Guignard Constraint Qualification (GCQ) for
`(MPBVC)` at `x`: `x` is feasible and the polar cones of `tangentConeAt ℝ≥0 P.feasibleSet x` and
`P.mpbvcLinearizedCone x` coincide. -/
def HasGCQ (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Prop :=
  P.IsFeasible x ∧
    Optimization.polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) =
      Optimization.polarCone (P.mpbvcLinearizedCone x)

theorem hasGCQ_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.HasGCQ x = (P.IsFeasible x ∧
      Optimization.polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) =
        Optimization.polarCone (P.mpbvcLinearizedCone x)) := by rfl

@[simp]
theorem hasGCQ_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.HasGCQ x ↔ P.IsFeasible x ∧
      Optimization.polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) =
        Optimization.polarCone (P.mpbvcLinearizedCone x) := by rfl

/-- ACQ implies GCQ for `(MPBVC)`. -/
theorem HasACQ.hasGCQ {P : BlockVanishingProgram E ιEq ιIneq ιH ιG} {x : E} (h : P.HasACQ x) :
    P.HasGCQ x :=
  ⟨h.1, by rw [h.2]⟩

/-- Equivalence between `P.HasGCQ x` and `P.toNonlinearProgram.HasGCQ x` (from
`PaperLib.Optimization.VanishingConstraints.Basic`) under differentiability of controlling and
vanishing constraints. -/
theorem hasGCQ_iff_toNonlinearProgram_hasGCQ [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    (hH : ∀ i, DifferentiableAt ℝ (P.controlCon i) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x) :
    P.HasGCQ x ↔ PaperLib.Optimization.NonlinearProgram.HasGCQ P.toNonlinearProgram x := by
  rw [hasGCQ_iff, PaperLib.Optimization.NonlinearProgram.hasGCQ_iff,
    toNonlinearProgram_isFeasible_iff, toNonlinearProgram_feasibleSet]
  exact ⟨fun ⟨hx, hpol⟩ ↦ ⟨hx, by
      rwa [P.toNonlinearProgram_linearizedFeasibleCone_eq hx hH hG]⟩,
    fun ⟨hx, hpol⟩ ↦ ⟨hx, by
      rwa [P.toNonlinearProgram_linearizedFeasibleCone_eq hx hH hG] at hpol⟩⟩

end ACQAndGCQ

/-! ### 5. BVC Lagrangian and Definition 2: Strong Stationarity (`vanishing: def: kkt`) -/

section StrongStationarity

variable {E ιEq ιIneq ιH ιG : Type*} [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG]

/-- The BVC Lagrange function (`eq:mpbvc-Lagrangian`). -/
def bvcLagrangian (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ) : ℝ :=
  P.obj x - (∑ k, μEq k * P.eqCon k x) - (∑ l, μIneq l * P.ineqCon l x) -
    (∑ p : ιH × ιG, μG p.1 p.2 * P.vanishCon p.1 p.2 x) - (∑ i, μH i * P.controlCon i x)

theorem bvcLagrangian_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) :
    P.bvcLagrangian = fun x μEq μIneq μG μH ↦
      P.obj x - (∑ k, μEq k * P.eqCon k x) - (∑ l, μIneq l * P.ineqCon l x) -
        (∑ p : ιH × ιG, μG p.1 p.2 * P.vanishCon p.1 p.2 x) - (∑ i, μH i * P.controlCon i x) := by
  rfl

@[simp]
theorem bvcLagrangian_apply (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ) :
    P.bvcLagrangian x μEq μIneq μG μH =
      P.obj x - (∑ k, μEq k * P.eqCon k x) - (∑ l, μIneq l * P.ineqCon l x) -
        (∑ p : ιH × ιG, μG p.1 p.2 * P.vanishCon p.1 p.2 x) - (∑ i, μH i * P.controlCon i x) := by
  rfl

/-- Fréchet derivative rule for `bvcLagrangian` with respect to `x`. -/
theorem hasFDerivAt_bvcLagrangian [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ)
    {f' : StrongDual ℝ E} {g' : ιEq → StrongDual ℝ E} {h' : ιIneq → StrongDual ℝ E}
    {G' : ιH → ιG → StrongDual ℝ E} {H' : ιH → StrongDual ℝ E}
    (hf : HasFDerivAt P.obj f' x) (hEq : ∀ k, HasFDerivAt (P.eqCon k) (g' k) x)
    (hIneq : ∀ l, HasFDerivAt (P.ineqCon l) (h' l) x)
    (hG : ∀ i j, HasFDerivAt (P.vanishCon i j) (G' i j) x)
    (hH : ∀ i, HasFDerivAt (P.controlCon i) (H' i) x) :
    HasFDerivAt (fun z ↦ P.bvcLagrangian z μEq μIneq μG μH)
      (f' - (∑ k, μEq k • g' k) - (∑ l, μIneq l • h' l) -
        (∑ p : ιH × ιG, μG p.1 p.2 • G' p.1 p.2) - (∑ i, μH i • H' i)) x :=
  (((hf.fun_sub (HasFDerivAt.fun_sum fun k _ ↦ (hEq k).const_mul (μEq k))).fun_sub
    (HasFDerivAt.fun_sum fun l _ ↦ (hIneq l).const_mul (μIneq l))).fun_sub
      (HasFDerivAt.fun_sum fun p _ ↦ (hG p.1 p.2).const_mul (μG p.1 p.2))).fun_sub
        (HasFDerivAt.fun_sum fun i _ ↦ (hH i).const_mul (μH i))

/-- Formula for `fderiv ℝ (fun z ↦ P.bvcLagrangian z μEq μIneq μG μH) x`. -/
theorem fderiv_bvcLagrangian [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ)
    (hf : DifferentiableAt ℝ P.obj x) (hEq : ∀ k, DifferentiableAt ℝ (P.eqCon k) x)
    (hIneq : ∀ l, DifferentiableAt ℝ (P.ineqCon l) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x)
    (hH : ∀ i, DifferentiableAt ℝ (P.controlCon i) x) :
    fderiv ℝ (fun z ↦ P.bvcLagrangian z μEq μIneq μG μH) x =
      fderiv ℝ P.obj x - (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) -
        (∑ l, μIneq l • fderiv ℝ (P.ineqCon l) x) -
        (∑ p : ιH × ιG, μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) -
        (∑ i, μH i • fderiv ℝ (P.controlCon i) x) :=
  (P.hasFDerivAt_bvcLagrangian μEq μIneq μG μH hf.hasFDerivAt
    (fun k ↦ (hEq k).hasFDerivAt) (fun l ↦ (hIneq l).hasFDerivAt)
    (fun i j ↦ (hG i j).hasFDerivAt) (fun i ↦ (hH i).hasFDerivAt)).fderiv

/-- Formula for `∇ (fun z ↦ P.bvcLagrangian z μEq μIneq μG μH) x`. -/
theorem gradient_bvcLagrangian [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ)
    (hf : DifferentiableAt ℝ P.obj x) (hEq : ∀ k, DifferentiableAt ℝ (P.eqCon k) x)
    (hIneq : ∀ l, DifferentiableAt ℝ (P.ineqCon l) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x)
    (hH : ∀ i, DifferentiableAt ℝ (P.controlCon i) x) :
    ∇ (fun z ↦ P.bvcLagrangian z μEq μIneq μG μH) x =
      ∇ P.obj x - (∑ k, μEq k • ∇ (P.eqCon k) x) -
        (∑ l, μIneq l • ∇ (P.ineqCon l) x) -
        (∑ p : ιH × ιG, μG p.1 p.2 • ∇ (P.vanishCon p.1 p.2) x) -
        (∑ i, μH i • ∇ (P.controlCon i) x) := by
  apply (InnerProductSpace.toDual ℝ E).injective
  have hdual : ∀ φ : E → ℝ, InnerProductSpace.toDual ℝ E (∇ φ x) = fderiv ℝ φ x := fun φ ↦ by
    ext v; simp [gradient]
  simp only [map_sub, map_sum, map_smul, hdual]
  exact P.fderiv_bvcLagrangian μEq μIneq μG μH hf hEq hIneq hG hH

end StrongStationarity

section StrongStationarityPredicates

variable {E ιEq ιIneq ιH ιG : Type*}

/-- Strong-stationarity multiplier sign and complementarity conditions
(`vanishing: kkt-lagrange-multiplier`, Theorem 2 / Definition 2). -/
def HasStrongStationarySigns (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ) : Prop :=
  (∀ l, 0 ≤ μIneq l) ∧ (∀ l, μIneq l * P.ineqCon l x = 0) ∧
    (∀ i ∈ P.indexSetPosPosH x ∪ P.indexSetPos0H x, μH i = 0) ∧
    (∀ i ∈ P.indexSet0H x, i ∉ P.indexSet0NegH x → 0 ≤ μH i) ∧
    (∀ i j, (i, j) ∈ P.indexSetPos0 x → 0 ≤ μG i j) ∧
    (∀ i j, (i, j) ∉ P.indexSetPos0 x → μG i j = 0)

theorem hasStrongStationarySigns_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ) :
    P.HasStrongStationarySigns x μIneq μG μH =
      ((∀ l, 0 ≤ μIneq l) ∧ (∀ l, μIneq l * P.ineqCon l x = 0) ∧
        (∀ i ∈ P.indexSetPosPosH x ∪ P.indexSetPos0H x, μH i = 0) ∧
        (∀ i ∈ P.indexSet0H x, i ∉ P.indexSet0NegH x → 0 ≤ μH i) ∧
        (∀ i j, (i, j) ∈ P.indexSetPos0 x → 0 ≤ μG i j) ∧
        (∀ i j, (i, j) ∉ P.indexSetPos0 x → μG i j = 0)) := by rfl

@[simp]
theorem hasStrongStationarySigns_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ) :
    P.HasStrongStationarySigns x μIneq μG μH ↔
      (∀ l, 0 ≤ μIneq l) ∧ (∀ l, μIneq l * P.ineqCon l x = 0) ∧
        (∀ i ∈ P.indexSetPosPosH x ∪ P.indexSetPos0H x, μH i = 0) ∧
        (∀ i ∈ P.indexSet0H x, i ∉ P.indexSet0NegH x → 0 ≤ μH i) ∧
        (∀ i j, (i, j) ∈ P.indexSetPos0 x → 0 ≤ μG i j) ∧
        (∀ i j, (i, j) ∉ P.indexSetPos0 x → μG i j = 0) := by rfl

/-- **Definition 2** (`vanishing: def: kkt`): `x` is strongly stationary for `(MPBVC)` with
multipliers `(μEq, μIneq, μG, μH)`. -/
def IsStronglyStationary [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ) : Prop :=
  P.IsFeasible x ∧ P.HasStrongStationarySigns x μIneq μG μH ∧
    fderiv ℝ P.obj x - (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) -
      (∑ l, μIneq l • fderiv ℝ (P.ineqCon l) x) -
      (∑ p : ιH × ιG, μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) -
      (∑ i, μH i • fderiv ℝ (P.controlCon i) x) = 0

theorem isStronglyStationary_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ) :
    P.IsStronglyStationary x μEq μIneq μG μH =
      (P.IsFeasible x ∧ P.HasStrongStationarySigns x μIneq μG μH ∧
        fderiv ℝ P.obj x - (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) -
          (∑ l, μIneq l • fderiv ℝ (P.ineqCon l) x) -
          (∑ p : ιH × ιG, μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) -
          (∑ i, μH i • fderiv ℝ (P.controlCon i) x) = 0) := by rfl

@[simp]
theorem isStronglyStationary_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ) :
    P.IsStronglyStationary x μEq μIneq μG μH ↔
      P.IsFeasible x ∧ P.HasStrongStationarySigns x μIneq μG μH ∧
        fderiv ℝ P.obj x - (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) -
          (∑ l, μIneq l • fderiv ℝ (P.ineqCon l) x) -
          (∑ p : ιH × ιG, μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) -
          (∑ i, μH i • fderiv ℝ (P.controlCon i) x) = 0 := by rfl

/-- Gradient characterization of `IsStronglyStationary` (`vanishing: kkt-lagrange-equation`) on a
complete real inner product space when objective and constraints are differentiable at `x`. -/
theorem isStronglyStationary_iff_gradient_bvcLagrangian
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ)
    (hf : DifferentiableAt ℝ P.obj x) (hEq : ∀ k, DifferentiableAt ℝ (P.eqCon k) x)
    (hIneq : ∀ l, DifferentiableAt ℝ (P.ineqCon l) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x)
    (hH : ∀ i, DifferentiableAt ℝ (P.controlCon i) x) :
    P.IsStronglyStationary x μEq μIneq μG μH ↔
      P.IsFeasible x ∧ P.HasStrongStationarySigns x μIneq μG μH ∧
        ∇ (fun z ↦ P.bvcLagrangian z μEq μIneq μG μH) x = 0 := by
  rw [isStronglyStationary_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← P.fderiv_bvcLagrangian μEq μIneq μG μH hf hEq hIneq hG hH]
  have hdual : InnerProductSpace.toDual ℝ E (∇ (fun z ↦ P.bvcLagrangian z μEq μIneq μG μH) x) =
      fderiv ℝ (fun z ↦ P.bvcLagrangian z μEq μIneq μG μH) x := by ext v; simp [gradient]
  rw [← hdual]
  exact ⟨fun h ↦ (InnerProductSpace.toDual ℝ E).injective (by rw [h, map_zero]),
    fun h ↦ by rw [h, map_zero]⟩

end StrongStationarityPredicates

end BlockVanishingProgram

end Papers.arxiv_2609_20368
