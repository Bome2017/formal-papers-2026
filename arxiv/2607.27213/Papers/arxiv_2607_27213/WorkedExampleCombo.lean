module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Souza, Wagner da Rocha, Carlile
   Lavor, "A Rank-Count Theory for the Combinatorial Discretizable Distance Geometry Problem",
   arXiv:2607.27213, https://arxiv.org/abs/2607.27213. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27213.Defs
public import Papers.arxiv_2607_27213.GeneratorsAndViolations

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Seven-Vertex Example: Combinatorial Setup and Ranks

This module formalizes the combinatorial half of Section 7 (`example.tex`) of Souza, da Rocha,
and Lavor (`arXiv:2607.27213`): the 7-vertex graph `G`, predecessor family `U`, partition
`B = B_c ⊔ B_f`, dependency cones, generator mask matrix `M`, labeled violation matrix `V`,
feasible branch-shift space `K_F`, and ranks `rank [M; V] = 4`, `rank V = 2`.

## Main declarations

- `Papers.arxiv_2607_27213.exG`, `Papers.arxiv_2607_27213.exU`,
  `Papers.arxiv_2607_27213.exOrder`: The 7-vertex combinatorial DDGP template (`K = 2`).
- `Papers.arxiv_2607_27213.exRelevantVertices`,
  `Papers.arxiv_2607_27213.exConstrainedBranches`,
  `Papers.arxiv_2607_27213.exFreeBranches`,
  `Papers.arxiv_2607_27213.exFreeBranchCount`: Active vertex sets and `f = 1`.
- `Papers.arxiv_2607_27213.exMaskMatrix_eq`,
  `Papers.arxiv_2607_27213.exViolationMatrix_eq`,
  `Papers.arxiv_2607_27213.exMem_feasibleShiftSpace`: Exact `4 × 7` mask matrix `M`, `2 × 7`
  violation matrix `V`, and 4-element shift space `K_F`.
- `Papers.arxiv_2607_27213.exRank_violationMatrix`,
  `Papers.arxiv_2607_27213.exRank_fromRows`: Exact ranks `rank V = 2` and `rank [M; V] = 4`.

## Source correspondence

- `example.tex` Section 7.1, Tables  and
  .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27213

/-! ### Combinatorial template and pruning decomposition -/

/-- Decidable adjacency predicate for the 7-vertex worked example graph (`v₁..v₇` indexed by
`0..6 : Fin 7`). -/
def exEdgeBool (i j : Fin 7) : Bool :=
  let a := min i.1 j.1
  let b := max i.1 j.1
  (a == 0 && (b == 1 || b == 2 || b == 3 || b == 4 || b == 5 || b == 6)) ||
    (a == 1 && (b == 2 || b == 6)) ||
    (a == 2 && (b == 3 || b == 4 || b == 5)) ||
    (a == 3 && b == 4) ||
    (a == 3 && b == 5)

/-- The 7-vertex graph `G` from Section 7. -/
def exG : SimpleGraph (Fin 7) where
  Adj i j := exEdgeBool i j = true
  symm := ⟨fun _ _ h ↦ by
    simpa only [exEdgeBool, min_comm, max_comm] using h⟩
  loopless := ⟨fun i h ↦ by
    fin_cases i <;> simp [exEdgeBool] at h⟩

/-- Decidable adjacency instance for the seven-vertex worked-example graph `exG`. -/
scoped instance instDecidableRelExGAdj : DecidableRel exG.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (exEdgeBool i j = true))

theorem exG_adj_iff {i j : Fin 7} : exG.Adj i j ↔ exEdgeBool i j = true :=
  Iff.rfl

/-- Predecessor sets `U` for the 7-vertex worked example (`U₃={v₁,v₂}`, `U₄=U₅={v₁,v₃}`,
`U₆={v₁,v₄}`, `U₇={v₁,v₂}`). -/
def exU (i : Fin 7) : Finset (Fin 7) :=
  match i.1 with
  | 2 => {0, 1}
  | 3 => {0, 2}
  | 4 => {0, 2}
  | 5 => {0, 3}
  | 6 => {0, 1}
  | _ => ∅

@[simp]
theorem exU_0 : exU 0 = ∅ := by simp [exU]

@[simp]
theorem exU_1 : exU 1 = ∅ := by simp [exU]

@[simp]
theorem exU_2 : exU 2 = {0, 1} := by simp [exU]

@[simp]
theorem exU_3 : exU 3 = {0, 2} := by simp [exU]

@[simp]
theorem exU_4 : exU 4 = {0, 2} := by simp [exU]

@[simp]
theorem exU_5 : exU 5 = {0, 3} := by simp [exU]

@[simp]
theorem exU_6 : exU 6 = {0, 1} := by simp [exU]

/-- Verification that `(exG, exU)` satisfies `IsCombinatorialDDGPOrder 2 exG exU`. -/
theorem exOrder : IsCombinatorialDDGPOrder 2 exG exU where
  le_dim := by decide
  seed_clique := by
    intro i hi j hj hij
    rw [Set.mem_ofPred_eq] at hi hj
    rw [exG_adj_iff]
    fin_cases i <;> fin_cases j <;> dsimp only at hi hj hij ⊢ <;>
      first | exact absurd hi (by decide) | exact absurd hj (by decide) |
        exact absurd rfl hij | decide
  seed_pred_empty := by
    intro i hi
    fin_cases i <;> dsimp only at hi ⊢
    · exact exU_0
    · exact exU_1
    all_goals exact absurd hi (by decide)
  pred_lt := by
    intro i hi u hu
    fin_cases i <;> dsimp only at hi hu ⊢
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    all_goals
      fin_cases u <;> dsimp only at hu ⊢ <;>
        first | exact absurd hu (by decide) | decide
  pred_card := by
    intro i hi
    fin_cases i <;> dsimp only at hi ⊢
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    all_goals decide
  pred_clique := by
    intro i hi u hu v hv huv
    fin_cases i <;> dsimp only at hi hu hv ⊢
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    all_goals
      rw [exG_adj_iff]
      fin_cases u <;> fin_cases v <;> dsimp only at hu hv huv ⊢ <;>
        first | exact absurd hu (by decide) | exact absurd hv (by decide) |
          exact absurd rfl huv | decide
  pred_adj := by
    intro i hi u hu
    fin_cases i <;> dsimp only at hi hu ⊢
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    all_goals
      rw [exG_adj_iff]
      fin_cases u <;> dsimp only at hu ⊢ <;>
        first | exact absurd hu (by decide) | decide

theorem exSeedVertices : seedVertices 2 7 = {0, 1} := by
  ext i
  rw [mem_seedVertices]
  fin_cases i <;> decide

theorem exBranchVertices : branchVertices 2 7 = {2, 3, 4, 5, 6} := by
  ext i
  rw [mem_branchVertices]
  fin_cases i <;> decide

theorem exFixingSet_0 : fixingSet exU 0 = {0} :=
  fixingSet_seed exU exOrder (by decide)

theorem exFixingSet_1 : fixingSet exU 1 = {1} :=
  fixingSet_seed exU exOrder (by decide)

theorem exFixingSet_2 : fixingSet exU 2 = {0, 1, 2} := by
  rw [fixingSet_eq exU exOrder 2, exU_2, Finset.biUnion_insert, Finset.singleton_biUnion,
    exFixingSet_0, exFixingSet_1]
  decide

theorem exFixingSet_3 : fixingSet exU 3 = {0, 1, 2, 3} := by
  rw [fixingSet_eq exU exOrder 3, exU_3, Finset.biUnion_insert, Finset.singleton_biUnion,
    exFixingSet_0, exFixingSet_2]
  decide

theorem exFixingSet_4 : fixingSet exU 4 = {0, 1, 2, 4} := by
  rw [fixingSet_eq exU exOrder 4, exU_4, Finset.biUnion_insert, Finset.singleton_biUnion,
    exFixingSet_0, exFixingSet_2]
  decide

theorem exFixingSet_5 : fixingSet exU 5 = {0, 1, 2, 3, 5} := by
  rw [fixingSet_eq exU exOrder 5, exU_5, Finset.biUnion_insert, Finset.singleton_biUnion,
    exFixingSet_0, exFixingSet_3]
  decide

theorem exFixingSet_6 : fixingSet exU 6 = {0, 1, 6} := by
  rw [fixingSet_eq exU exOrder 6, exU_6, Finset.biUnion_insert, Finset.singleton_biUnion,
    exFixingSet_0, exFixingSet_1]
  decide

private lemma exMem_discretizationEdges_iff (a b : Fin 7) :
    s(a, b) ∈ discretizationEdges 2 7 exU ↔
      let x := min a.1 b.1
      let y := max a.1 b.1
      (x == 0 && (y == 1 || y == 2 || y == 3 || y == 4 || y == 5 || y == 6)) ||
        (x == 1 && (y == 2 || y == 6)) ||
        (x == 2 && (y == 3 || y == 4)) ||
        (x == 3 && y == 5) := by
  rw [mem_discretizationEdges, exSeedVertices, exBranchVertices]
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  revert a b
  decide

theorem exMem_pruningEdges_iff (a b : Fin 7) :
    s(a, b) ∈ pruningEdges 2 exG exU ↔ s(a, b) = s(2, 5) ∨ s(a, b) = s(3, 4) := by
  rw [mem_pruningEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, exG_adj_iff,
    exMem_discretizationEdges_iff]
  simp only [Sym2.eq_iff]
  revert a b
  decide

/-- Pruning edge set `E_P = {{v₃,v₆}, {v₄,v₅}}` for the worked example. -/
theorem exPruningEdges : pruningEdges 2 exG exU = {s(2, 5), s(3, 4)} := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [exMem_pruningEdges_iff]
    simp

/-- Relevant vertex set `L = {v₁, v₂, v₃, v₄, v₅, v₆}` (`0..5 : Fin 7`). -/
theorem exRelevantVertices : relevantVertices 2 exG exU = {0, 1, 2, 3, 4, 5} := by
  ext w
  rw [mem_relevantVertices]
  simp only [exPruningEdges, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left, Sym2.mem_iff]
  simp only [exFixingSet_2, exFixingSet_5, exFixingSet_3, exFixingSet_4]
  fin_cases w <;> decide

/-- Constrained branch set `B_c = {v₃, v₄, v₅, v₆}` (`2..5 : Fin 7`). -/
theorem exConstrainedBranches : constrainedBranches 2 exG exU = {2, 3, 4, 5} := by
  ext i
  rw [mem_constrainedBranches, exRelevantVertices]
  fin_cases i <;> decide

/-- Free branch set `B_f = {v₇}` (`{6} : Finset (Fin 7)`). -/
theorem exFreeBranches : freeBranches 2 exG exU = {6} := by
  ext i
  rw [mem_freeBranches, exRelevantVertices]
  fin_cases i <;> decide

/-- Free branch count `f = |B_f| = 1` for the worked example. -/
theorem exFreeBranchCount : freeBranchCount 2 exG exU = 1 := by
  rw [freeBranchCount_def, exFreeBranches, Finset.card_singleton]

/-- Predecessor clique set `𝒞 = {{v₁,v₂}, {v₁,v₃}, {v₁,v₄}}`. -/
theorem exPredecessorCliques : predecessorCliques 2 exG exU = {{0, 1}, {0, 2}, {0, 3}} := by
  ext C
  rw [mem_predecessorCliques, exConstrainedBranches]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    exU_2, exU_3, exU_4, exU_5]
  tauto

/-- Decidable predicate characterizing active edges `F = E_D[L] ∪ E_P`. -/
def exActiveEdgeBool (a b : Fin 7) : Bool :=
  exEdgeBool a b && decide (a.1 < 6) && decide (b.1 < 6)

theorem exMem_activeEdges_iff (a b : Fin 7) :
    s(a, b) ∈ activeEdges 2 exG exU ↔ exActiveEdgeBool a b = true := by
  rw [mem_activeEdges, exMem_discretizationEdges_iff, exMem_pruningEdges_iff]
  simp only [exRelevantVertices, Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff,
    forall_eq_or_imp, forall_eq, Sym2.eq_iff]
  revert a b
  decide

theorem exActiveEdge_34 : s(3, 4) ∈ activeEdges 2 exG exU := by
  rw [exMem_activeEdges_iff]
  decide

theorem exActiveEdge_25 : s(2, 5) ∈ activeEdges 2 exG exU := by
  rw [exMem_activeEdges_iff]
  decide

/-! ### Cones, generators, masks, violations, and ranks -/

private lemma exSuccFilter_6 : (Finset.univ.filter fun w : Fin 7 ↦ 6 ∈ exU w) = ∅ := by
  ext w; rw [Finset.mem_filter]; fin_cases w <;> decide

private lemma exSuccFilter_5 : (Finset.univ.filter fun w : Fin 7 ↦ 5 ∈ exU w) = ∅ := by
  ext w; rw [Finset.mem_filter]; fin_cases w <;> decide

private lemma exSuccFilter_4 : (Finset.univ.filter fun w : Fin 7 ↦ 4 ∈ exU w) = ∅ := by
  ext w; rw [Finset.mem_filter]; fin_cases w <;> decide

private lemma exSuccFilter_3 : (Finset.univ.filter fun w : Fin 7 ↦ 3 ∈ exU w) = {5} := by
  ext w; rw [Finset.mem_filter]; fin_cases w <;> decide

private lemma exSuccFilter_2 : (Finset.univ.filter fun w : Fin 7 ↦ 2 ∈ exU w) = {3, 4} := by
  ext w; rw [Finset.mem_filter]; fin_cases w <;> decide

theorem exDependencyCone_6 : dependencyCone exU 6 = {6} := by
  rw [dependencyCone_eq exU exOrder 6, exSuccFilter_6, Finset.biUnion_empty]
  rfl

theorem exDependencyCone_5 : dependencyCone exU 5 = {5} := by
  rw [dependencyCone_eq exU exOrder 5, exSuccFilter_5, Finset.biUnion_empty]
  rfl

theorem exDependencyCone_4 : dependencyCone exU 4 = {4} := by
  rw [dependencyCone_eq exU exOrder 4, exSuccFilter_4, Finset.biUnion_empty]
  rfl

theorem exDependencyCone_3 : dependencyCone exU 3 = {3, 5} := by
  rw [dependencyCone_eq exU exOrder 3, exSuccFilter_3, Finset.singleton_biUnion, exDependencyCone_5]

theorem exDependencyCone_2 : dependencyCone exU 2 = {2, 3, 4, 5} := by
  rw [dependencyCone_eq exU exOrder 2, exSuccFilter_2, Finset.biUnion_insert,
    Finset.singleton_biUnion, exDependencyCone_3, exDependencyCone_4]
  decide

theorem exConeSupport_2 : coneSupport 2 exG exU 2 = {2, 3, 4, 5} := by
  ext x; rw [mem_coneSupport, exConstrainedBranches, exDependencyCone_2]; fin_cases x <;> decide

theorem exConeSupport_3 : coneSupport 2 exG exU 3 = {3, 5} := by
  ext x; rw [mem_coneSupport, exConstrainedBranches, exDependencyCone_3]; fin_cases x <;> decide

theorem exConeSupport_4 : coneSupport 2 exG exU 4 = {4} := by
  ext x; rw [mem_coneSupport, exConstrainedBranches, exDependencyCone_4]; fin_cases x <;> decide

theorem exConeSupport_5 : coneSupport 2 exG exU 5 = {5} := by
  ext x; rw [mem_coneSupport, exConstrainedBranches, exDependencyCone_5]; fin_cases x <;> decide

theorem exConeSupport_6 : coneSupport 2 exG exU 6 = ∅ := by
  ext x; rw [mem_coneSupport, exConstrainedBranches, exDependencyCone_6]; fin_cases x <;> decide

theorem exGeneratorRoots_C0 : generatorRoots 2 exG exU {0, 1} = {2} := by
  ext w; rw [mem_generatorRoots, exConstrainedBranches]; fin_cases w <;> decide

theorem exGeneratorRoots_C1 : generatorRoots 2 exG exU {0, 2} = {3, 4} := by
  ext w; rw [mem_generatorRoots, exConstrainedBranches]; fin_cases w <;> decide

theorem exGeneratorRoots_C2 : generatorRoots 2 exG exU {0, 3} = {5} := by
  ext w; rw [mem_generatorRoots, exConstrainedBranches]; fin_cases w <;> decide

theorem exBaseSupport_C0 : baseSupport 2 exG exU {0, 1} = {2, 3, 4, 5} := by
  rw [baseSupport_eq_biUnion_coneSupport, exGeneratorRoots_C0, Finset.singleton_biUnion,
    exConeSupport_2]

theorem exBaseSupport_C1 : baseSupport 2 exG exU {0, 2} = {3, 4, 5} := by
  rw [baseSupport_eq_biUnion_coneSupport, exGeneratorRoots_C1, Finset.biUnion_insert,
    Finset.singleton_biUnion, exConeSupport_3, exConeSupport_4]
  decide

theorem exBaseSupport_C2 : baseSupport 2 exG exU {0, 3} = {5} := by
  rw [baseSupport_eq_biUnion_coneSupport, exGeneratorRoots_C2, Finset.singleton_biUnion,
    exConeSupport_5]

/-- Ordered equivalence `Fin 4 ≃ ↥B_c` sending `(0,1,2,3)` to `(v₃,v₄,v₅,v₆)`. -/
def exBcEquiv : Fin 4 ≃ ↥(constrainedBranches 2 exG exU) where
  toFun
    | 0 => ⟨2, by rw [exConstrainedBranches]; decide⟩
    | 1 => ⟨3, by rw [exConstrainedBranches]; decide⟩
    | 2 => ⟨4, by rw [exConstrainedBranches]; decide⟩
    | 3 => ⟨5, by rw [exConstrainedBranches]; decide⟩
  invFun q :=
    if q.1 = 2 then 0
    else if q.1 = 3 then 1
    else if q.1 = 4 then 2
    else 3
  left_inv i := by fin_cases i <;> rfl
  right_inv q := by
    rcases q with ⟨q, hq⟩
    rw [exConstrainedBranches] at hq
    fin_cases q <;> simp at hq <;> rfl

theorem exBcEquiv_val (i : Fin 4) :
    (exBcEquiv i).1 = match i.1 with | 0 => 2 | 1 => 3 | 2 => 4 | _ => 5 := by
  fin_cases i <;> rfl

/-- Ordered equivalence `Fin 7 ≃ 𝒢` sending `(0..6)` to `(g₃,g₄,g₅,g₆,g_{C₀},g_{C₁},g_{C₂})`. -/
def exGenEquiv : Fin 7 ≃ GenIndex 2 exG exU where
  toFun
    | 0 => .cone ⟨2, by rw [exConstrainedBranches]; decide⟩
    | 1 => .cone ⟨3, by rw [exConstrainedBranches]; decide⟩
    | 2 => .cone ⟨4, by rw [exConstrainedBranches]; decide⟩
    | 3 => .cone ⟨5, by rw [exConstrainedBranches]; decide⟩
    | 4 => .base ⟨{0, 1}, by rw [exPredecessorCliques]; decide⟩
    | 5 => .base ⟨{0, 2}, by rw [exPredecessorCliques]; decide⟩
    | 6 => .base ⟨{0, 3}, by rw [exPredecessorCliques]; decide⟩
  invFun
    | .cone q =>
      if q.1 = 2 then 0
      else if q.1 = 3 then 1
      else if q.1 = 4 then 2
      else 3
    | .base C =>
      if C.1 = {0, 1} then 4
      else if C.1 = {0, 2} then 5
      else 6
  left_inv j := by fin_cases j <;> rfl
  right_inv g := by
    cases g with
    | cone q =>
      rcases q with ⟨q, hq⟩
      rw [exConstrainedBranches] at hq
      fin_cases q <;> simp at hq <;> rfl
    | base C =>
      rcases C with ⟨C, hC⟩
      rw [exPredecessorCliques] at hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl <;> rfl

theorem exGenSupport_eq (j : Fin 7) :
    genSupport 2 exG exU (exGenEquiv j) =
      match j.1 with
      | 0 => {2, 3, 4, 5}
      | 1 => {3, 5}
      | 2 => {4}
      | 3 => {5}
      | 4 => {2, 3, 4, 5}
      | 5 => {3, 4, 5}
      | _ => {5} := by
  fin_cases j
  · simp [exGenEquiv, exConeSupport_2]
  · simp [exGenEquiv, exConeSupport_3]
  · simp [exGenEquiv, exConeSupport_4]
  · simp [exGenEquiv, exConeSupport_5]
  · simp [exGenEquiv, exBaseSupport_C0]
  · simp [exGenEquiv, exBaseSupport_C1]
  · simp [exGenEquiv, exBaseSupport_C2]

theorem exGenClique_eq (j : Fin 7) :
    genClique 2 exG exU (exGenEquiv j) =
      match j.1 with
      | 0 => {0, 1}
      | 1 => {0, 2}
      | 2 => {0, 2}
      | 3 => {0, 3}
      | 4 => {0, 1}
      | 5 => {0, 2}
      | _ => {0, 3} := by
  fin_cases j <;> simp [exGenEquiv]

/-- Expected `4 × 7` generator mask matrix `M` from Section 7. -/
def exMaskTarget : Matrix (Fin 4) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 | 0, 4 => 1
    | 1, 0 | 1, 1 | 1, 4 | 1, 5 => 1
    | 2, 0 | 2, 2 | 2, 4 | 2, 5 => 1
    | 3, 0 | 3, 1 | 3, 3 | 3, 4 | 3, 5 | 3, 6 => 1
    | _, _ => 0

/-- Verification that the worked-example mask matrix `M` equals `exMaskTarget`. -/
theorem exMaskMatrix_eq :
    (maskMatrix 2 exG exU).submatrix exBcEquiv exGenEquiv = exMaskTarget := by
  ext i j
  rw [Matrix.submatrix_apply, maskMatrix_apply, genMask_apply, exGenSupport_eq]
  fin_cases i <;> fin_cases j <;> simp [exBcEquiv, exMaskTarget]

private lemma exSym2_toFinset (a b : Fin 7) : s(a, b).toFinset = {a, b} := by
  ext z
  simp [Sym2.mem_toFinset]

/-- Characterization of `GenViolates` matching Table . -/
theorem exGenViolates_iff (j a b : Fin 7) :
    GenViolates 2 exG exU (exGenEquiv j) s(a, b) ↔
      (j = 1 ∧ s(a, b) = s(3, 4)) ∨
        (j = 2 ∧ s(a, b) = s(3, 4)) ∨
        (j = 3 ∧ s(a, b) = s(2, 5)) ∨
        (j = 6 ∧ s(a, b) = s(2, 5)) := by
  rw [genViolates_iff, exMem_activeEdges_iff, exSym2_toFinset, exGenSupport_eq, exGenClique_eq]
  simp only [Sym2.eq_iff]
  revert j a b
  decide

/-- Exact labeled violation index set `ℒ`. -/
theorem exLabeledViolations :
    labeledViolations 2 exG exU = {(s(3, 4), {0, 2}), (s(2, 5), {0, 3})} := by
  ext ⟨e, C⟩
  rw [mem_labeledViolations]
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨g, hviol, hC⟩
      obtain ⟨j, rfl⟩ := exGenEquiv.surjective g
      rw [exGenViolates_iff] at hviol
      rw [exGenClique_eq] at hC
      rcases hviol with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
      · left; exact ⟨he, hC.symm⟩
      · left; exact ⟨he, hC.symm⟩
      · right; exact ⟨he, hC.symm⟩
      · right; exact ⟨he, hC.symm⟩
    · rintro (⟨he, rfl⟩ | ⟨he, rfl⟩)
      · refine ⟨exGenEquiv 1, ?_, by rw [exGenClique_eq]; decide⟩
        rw [he, exGenViolates_iff]
        exact Or.inl ⟨rfl, rfl⟩
      · refine ⟨exGenEquiv 3, ?_, by rw [exGenClique_eq]; decide⟩
        rw [he, exGenViolates_iff]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Ordered equivalence `Fin 2 ≃ ↥ℒ` sending `0` to `({v₄,v₅}, C₁)` and `1` to
`({v₃,v₆}, C₂)`. -/
def exViolEquiv : Fin 2 ≃ ↥(labeledViolations 2 exG exU) where
  toFun
    | 0 => ⟨(s(3, 4), {0, 2}), by rw [exLabeledViolations]; decide⟩
    | 1 => ⟨(s(2, 5), {0, 3}), by rw [exLabeledViolations]; decide⟩
  invFun ℓ := if ℓ.1 = (s(3, 4), {0, 2}) then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv ℓ := by
    rcases ℓ with ⟨ℓ, hℓ⟩
    rw [exLabeledViolations] at hℓ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl <;> simp

/-- Expected `2 × 7` labeled violation matrix `V` from Section 7. -/
def exViolationTarget : Matrix (Fin 2) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 1 | 0, 2 => 1
    | 1, 3 | 1, 6 => 1
    | _, _ => 0

/-- Verification that the worked-example violation matrix `V` equals `exViolationTarget`. -/
theorem exViolationMatrix_eq :
    (violationMatrix 2 exG exU).submatrix exViolEquiv exGenEquiv = exViolationTarget := by
  ext i j
  rw [Matrix.submatrix_apply, violationMatrix_apply]
  fin_cases i
  · change (if genClique 2 exG exU (exGenEquiv j) = {0, 2} ∧
        GenViolates 2 exG exU (exGenEquiv j) s(3, 4) then (1 : ZMod 2) else 0) =
      exViolationTarget 0 j
    simp only [exGenClique_eq, exGenViolates_iff, Sym2.eq_iff]
    fin_cases j <;> dsimp only <;> decide
  · change (if genClique 2 exG exU (exGenEquiv j) = {0, 3} ∧
        GenViolates 2 exG exU (exGenEquiv j) s(2, 5) then (1 : ZMod 2) else 0) =
      exViolationTarget 1 j
    simp only [exGenClique_eq, exGenViolates_iff, Sym2.eq_iff]
    fin_cases j <;> dsimp only <;> decide

private lemma exSum_fin7 (f : Fin 7 → ZMod 2) :
    ∑ j : Fin 7, f j = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private lemma exViolationTarget_mul (v : Fin 7 → ZMod 2) :
    (∑ j : Fin 7, exViolationTarget 0 j * v j = v 1 + v 2) ∧
      (∑ j : Fin 7, exViolationTarget 1 j * v j = v 3 + v 6) := by
  rw [exSum_fin7, exSum_fin7]
  constructor
  · change 0 * v 0 + (1 * v 1 + (1 * v 2 + (0 * v 3 + (0 * v 4 + (0 * v 5 + 0 * v 6))))) =
      v 1 + v 2
    ring
  · change 0 * v 0 + (0 * v 1 + (0 * v 2 + (1 * v 3 + (0 * v 4 + (0 * v 5 + 1 * v 6))))) =
      v 3 + v 6
    ring

/-- Characterization of `ker V`: `a₄ + a₅ = 0` and `a₆ + a_{C₂} = 0` over `𝔽₂`. -/
theorem exMem_ker_violationMap (α : GenIndex 2 exG exU → ZMod 2) :
    α ∈ LinearMap.ker (violationMap 2 exG exU) ↔
      α (exGenEquiv 1) = α (exGenEquiv 2) ∧ α (exGenEquiv 3) = α (exGenEquiv 6) := by
  rw [LinearMap.mem_ker]
  have hsum : ∀ ℓ : ↥(labeledViolations 2 exG exU),
      violationMap 2 exG exU α ℓ =
        ∑ j : Fin 7,
          ((violationMatrix 2 exG exU).submatrix exViolEquiv exGenEquiv)
            (exViolEquiv.symm ℓ) j * α (exGenEquiv j) := by
    intro ℓ
    rw [violationMap_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp exGenEquiv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.submatrix_apply]
  have hrows := exViolationTarget_mul (fun j ↦ α (exGenEquiv j))
  constructor
  · intro h0
    have h0' := congrFun h0 (exViolEquiv 0)
    have h1' := congrFun h0 (exViolEquiv 1)
    rw [hsum, exViolationMatrix_eq, Equiv.symm_apply_apply, Pi.zero_apply, hrows.1] at h0'
    rw [hsum, exViolationMatrix_eq, Equiv.symm_apply_apply, Pi.zero_apply, hrows.2] at h1'
    exact ⟨CharTwo.add_eq_zero.mp h0', CharTwo.add_eq_zero.mp h1'⟩
  · rintro ⟨h12, h36⟩
    ext ℓ
    rw [hsum, exViolationMatrix_eq, Pi.zero_apply]
    obtain ⟨i, rfl⟩ := exViolEquiv.surjective ℓ
    rw [Equiv.symm_apply_apply]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [hrows.1, h12, CharTwo.add_self_eq_zero]
    · rw [hrows.2, h36, CharTwo.add_self_eq_zero]

private lemma exMaskMap_coord (α : GenIndex 2 exG exU → ZMod 2) (i : Fin 4) :
    maskMap 2 exG exU α (exBcEquiv i) =
      ∑ j : Fin 7,
        ((maskMatrix 2 exG exU).submatrix exBcEquiv exGenEquiv) i j * α (exGenEquiv j) := by
  rw [maskMap_apply_coord, ← Equiv.sum_comp exGenEquiv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.submatrix_apply, maskMatrix_apply, mul_comm]

private lemma exMaskMap_rows (α : GenIndex 2 exG exU → ZMod 2) :
    maskMap 2 exG exU α (exBcEquiv 0) = α (exGenEquiv 0) + α (exGenEquiv 4) ∧
      maskMap 2 exG exU α (exBcEquiv 1) =
        α (exGenEquiv 0) + α (exGenEquiv 1) + α (exGenEquiv 4) + α (exGenEquiv 5) ∧
      maskMap 2 exG exU α (exBcEquiv 2) =
        α (exGenEquiv 0) + α (exGenEquiv 2) + α (exGenEquiv 4) + α (exGenEquiv 5) ∧
      maskMap 2 exG exU α (exBcEquiv 3) =
        α (exGenEquiv 0) + α (exGenEquiv 1) + α (exGenEquiv 3) + α (exGenEquiv 4) +
          α (exGenEquiv 5) + α (exGenEquiv 6) := by
  simp only [exMaskMap_coord, exMaskMatrix_eq, exSum_fin7]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 1 * _ + (0 * _ + (0 * _ + (0 * _ + (1 * _ + (0 * _ + 0 * _))))) = _
    ring
  · change 1 * _ + (1 * _ + (0 * _ + (0 * _ + (1 * _ + (1 * _ + 0 * _))))) = _
    ring
  · change 1 * _ + (0 * _ + (1 * _ + (0 * _ + (1 * _ + (1 * _ + 0 * _))))) = _
    ring
  · change 1 * _ + (1 * _ + (0 * _ + (1 * _ + (1 * _ + (1 * _ + 1 * _))))) = _
    ring

/-- Exact characterization of `K_F = M(ker V)` in the worked example: the four vectors
`[0,0,0,0]`, `[1,1,1,1]`, `[0,1,1,1]`, and
`[1,0,0,0]`. -/
theorem exMem_feasibleShiftSpace (h : ↥(constrainedBranches 2 exG exU) → ZMod 2) :
    h ∈ feasibleShiftSpace 2 exG exU ↔
      h (exBcEquiv 1) = h (exBcEquiv 2) ∧ h (exBcEquiv 2) = h (exBcEquiv 3) := by
  rw [mem_feasibleShiftSpace]
  constructor
  · rintro ⟨α, hα, rfl⟩
    rw [exMem_ker_violationMap] at hα
    rcases hα with ⟨h12, h36⟩
    rcases exMaskMap_rows α with ⟨_, hr1, hr2, hr3⟩
    rw [hr1, hr2, hr3, h12, h36]
    refine ⟨rfl, ?_⟩
    have h2 : (2 : ZMod 2) = 0 := by decide
    ring_nf
    simp [h2]
  · rintro ⟨h12, h23⟩
    let α : GenIndex 2 exG exU → ZMod 2 := fun g ↦
      match exGenEquiv.symm g with
      | 0 => h (exBcEquiv 0)
      | 5 => h (exBcEquiv 0) + h (exBcEquiv 1)
      | _ => 0
    have hα : α ∈ LinearMap.ker (violationMap 2 exG exU) := by
      rw [exMem_ker_violationMap]
      simp [α]
    refine ⟨α, hα, ?_⟩
    ext q
    obtain ⟨i, rfl⟩ := exBcEquiv.surjective q
    rcases exMaskMap_rows α with ⟨hr0, hr1, hr2, hr3⟩
    have hα_vals : α (exGenEquiv 0) = h (exBcEquiv 0) ∧ α (exGenEquiv 1) = 0 ∧
        α (exGenEquiv 2) = 0 ∧ α (exGenEquiv 3) = 0 ∧ α (exGenEquiv 4) = 0 ∧
        α (exGenEquiv 5) = h (exBcEquiv 0) + h (exBcEquiv 1) ∧ α (exGenEquiv 6) = 0 := by
      simp [α, Equiv.symm_apply_apply]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · rw [hr0, hα_vals.1, hα_vals.2.2.2.2.1, add_zero]
    · rw [hr1, hα_vals.1, hα_vals.2.1, hα_vals.2.2.2.2.1, hα_vals.2.2.2.2.2.1]
      calc h (exBcEquiv 0) + 0 + 0 + (h (exBcEquiv 0) + h (exBcEquiv 1))
          = (h (exBcEquiv 0) + h (exBcEquiv 0)) + h (exBcEquiv 1) := by ring
        _ = h (exBcEquiv 1) := by rw [CharTwo.add_self_eq_zero, zero_add]
    · rw [hr2, hα_vals.1, hα_vals.2.2.1, hα_vals.2.2.2.2.1, hα_vals.2.2.2.2.2.1, ← h12]
      calc h (exBcEquiv 0) + 0 + 0 + (h (exBcEquiv 0) + h (exBcEquiv 1))
          = (h (exBcEquiv 0) + h (exBcEquiv 0)) + h (exBcEquiv 1) := by ring
        _ = h (exBcEquiv 1) := by rw [CharTwo.add_self_eq_zero, zero_add]
    · rw [hr3, hα_vals.1, hα_vals.2.1, hα_vals.2.2.2.1, hα_vals.2.2.2.2.1,
        hα_vals.2.2.2.2.2.1, hα_vals.2.2.2.2.2.2, ← h23, ← h12]
      calc h (exBcEquiv 0) + 0 + 0 + 0 + (h (exBcEquiv 0) + h (exBcEquiv 1)) + 0
          = (h (exBcEquiv 0) + h (exBcEquiv 0)) + h (exBcEquiv 1) := by ring
        _ = h (exBcEquiv 1) := by rw [CharTwo.add_self_eq_zero, zero_add]

/-- Dimension `dim K_F = 2` for the worked-example feasible shift space. -/
theorem exFinrank_feasibleShiftSpace :
    Module.finrank (ZMod 2) (feasibleShiftSpace 2 exG exU) = 2 := by
  let e : ↥(feasibleShiftSpace 2 exG exU) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun h i ↦ if i = 0 then h.1 (exBcEquiv 0) else h.1 (exBcEquiv 1)
      map_add' := fun h₁ h₂ ↦ by
        ext i; fin_cases i <;> simp
      map_smul' := fun c h ↦ by
        ext i; fin_cases i <;> simp
      invFun := fun v ↦
        ⟨fun q ↦ if exBcEquiv.symm q = 0 then v 0 else v 1, by
          rw [exMem_feasibleShiftSpace]
          simp [Equiv.symm_apply_apply]⟩
      left_inv := fun ⟨h, hh⟩ ↦ by
        ext q
        obtain ⟨i, rfl⟩ := exBcEquiv.surjective q
        rw [exMem_feasibleShiftSpace] at hh
        fin_cases i <;> simp [Equiv.symm_apply_apply, hh.1, hh.2]
      right_inv := fun v ↦ by
        ext i; fin_cases i <;> simp [Equiv.symm_apply_apply] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Exact cardinality `|K_F| = 4` for the worked-example feasible shift space. -/
theorem exNatCard_feasibleShiftSpace : Nat.card (feasibleShiftSpace 2 exG exU) = 4 := by
  rw [natCard_feasibleShiftSpace, exFinrank_feasibleShiftSpace]
  norm_num

/-- Exact rank `rank V = 2` over `𝔽₂` in Section 7. -/
theorem exRank_violationMatrix : (violationMatrix 2 exG exU).rank = 2 := by
  rw [Matrix.rank_eq_finrank_span_cols, ← Matrix.range_mulVecLin]
  have hsurj : Function.Surjective (violationMatrix 2 exG exU).mulVecLin := by
    intro y
    refine ⟨fun g ↦
      if g = exGenEquiv 1 then y (exViolEquiv 0)
      else if g = exGenEquiv 3 then y (exViolEquiv 1)
      else 0, ?_⟩
    ext ℓ
    obtain ⟨i, rfl⟩ := exViolEquiv.surjective ℓ
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp exGenEquiv]
    have hcongr : ∑ j : Fin 7,
        violationMatrix 2 exG exU (exViolEquiv i) (exGenEquiv j) *
          (if exGenEquiv j = exGenEquiv 1 then y (exViolEquiv 0)
           else if exGenEquiv j = exGenEquiv 3 then y (exViolEquiv 1) else 0) =
        ∑ j : Fin 7,
          ((violationMatrix 2 exG exU).submatrix exViolEquiv exGenEquiv) i j *
            (if j = 1 then y (exViolEquiv 0)
             else if j = 3 then y (exViolEquiv 1) else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.submatrix_apply]
      simp [exGenEquiv.apply_eq_iff_eq]
    rw [hcongr, exViolationMatrix_eq]
    have hrows := exViolationTarget_mul
      (fun j : Fin 7 ↦ if j = 1 then y (exViolEquiv 0)
        else if j = 3 then y (exViolEquiv 1) else 0)
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [hrows.1]; simp
    · rw [hrows.2]; simp
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, exLabeledViolations, Finset.card_pair (by decide)]

/-- Exact stacked rank `rank [M; V] = 4` over `𝔽₂`. -/
theorem exRank_fromRows :
    (Matrix.fromRows (maskMatrix 2 exG exU) (violationMatrix 2 exG exU)).rank = 4 := by
  have hrank := branchShiftSpace_finrank_eq 2 exG exU
  have hle := rank_violation_le_rank_fromRows 2 exG exU
  rw [exFinrank_feasibleShiftSpace, exRank_violationMatrix] at hrank
  rw [exRank_violationMatrix] at hle
  omega

end Papers.arxiv_2607_27213
