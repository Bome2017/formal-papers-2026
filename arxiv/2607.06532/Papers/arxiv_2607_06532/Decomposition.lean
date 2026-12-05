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

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2607_06532.Preliminaries

/-!
# Graph-Native Decomposition, Interface Separation, Block Units, and Feasible Replacement

This module formalizes the graph-native decomposition, cross-block interface promotion, block-unit
extraction, compatible replacement policy, and feasibility preservation analysis from *GraphBU:
MILP Instance Generation with Graph-Native Block Units* (`arXiv:2607.06532v1`):

1. **Residual graph, block-local interfaces, and coefficient slices**:
   removal of master constraints $M \subseteq C$ and boundary variables $B \subseteq V$ to form
   the residual bipartite graph $G_{\mathrm{res}} = G[(C \setminus M) \cup (V \setminus B)]$
   (`MILPInstance.residualGraph`, `MILPInstance.inducedResidualGraph`), block-local master and
   boundary interface sets $M_k$ and $B_k$ (`MILPInstance.localMasterInterface`,
   `MILPInstance.localBoundaryInterface`, and finite counterparts), and the three coefficient
   slices $\mathcal{A}_k = (A_{C_k, V_k}, A_{M_k, V_k}, A_{C_k, B_k})$ (`localSlice`,
   `masterSlice`, `boundarySlice`).
2. **Cross-block violated edges, promotion trajectories, and interface separation**:
   the violated cross-block edge set $E_\times$ (`violatedEdgeSet`, `violatedEdges`), score-based
   endpoint promotion with fixed constraint-side tie-breaking (`promoteChooseConstraint`,
   `promoteStepM`, `promoteStepB`, `promoteIter`), general valid promotion trajectories
   (`IsValidPromotionTrajectory`), finite-step termination in at most $|C| + |V|$ steps, the
   interface separation property (`HasInterfaceSeparation`,
   `interface_separation_iff_violatedEdges_eq_empty`,
   `interface_separation_of_isValidPromotionTrajectory`), and its block-isolation consequences
   (`localRow_outside_support_subset_localBoundaryInterface`, `outsideRow_localCol_eq_zero`).
3. **Graph-native block units and compatible replacement**:
   the block-unit structure $\mathrm{BU}_k = (C_k, V_k, M_k, B_k, \mathcal{A}_k, \theta_k)$
   (`BlockUnit`), block-unit extraction from a MILP instance (`MILPInstance.extractBlockUnit`),
   the three-slice shape signature $\Phi(\mathrm{BU})$ (`BlockUnit.shapeSignature`), index-aligned
   reindexing and sense-sequence compatibility (`BlockUnit.reindex`, `BlockUnit.IsCompatibleWith`,
   `BlockUnit.shapeSignature_eq_of_isCompatibleWith`), and the slice replacement operator
   (`MILPInstance.replaceBlockSlices`, `MILPInstance.replaceBlockUnit`).
4. **Feasible replacement under interface slack**:
   vector splicing $\tilde{x} = (x_{-V_k}, \tilde{x}_{V_k})$ (`spliceVec`), residual master
   capacity $\rho_{M_k}$ (`residualMasterCapacity`), master slack $s_{M_k}$ (`masterSlack`), the
   algebraic equivalence between residual capacity and local contribution plus master slack
   (`residualMasterCapacity_eq_localSum_add_masterSlack`), feasible replacement under interface
   slack (`feasible_replacement_of_interface_slack` and `feasible_replacement_of_master_slack`),
   and the direct end-to-end pipeline bridge (`isFeasible_replaceBlockSlices_of_interface_slack`).

## Main declarations

- `Papers.arxiv_2607_06532.MILPInstance.residualAdj`, `MILPInstance.residualGraph`,
  `MILPInstance.inducedResidualGraph`, `MILPInstance.localMasterInterface`,
  `MILPInstance.localBoundaryInterface`, `MILPInstance.localMasterFinset`,
  `MILPInstance.localBoundaryFinset`, `MILPInstance.localSlice`, `MILPInstance.masterSlice`,
  `MILPInstance.boundarySlice`
- `MILPInstance.violatedEdgeSet`, `MILPInstance.violatedEdges`,
  `MILPInstance.promoteChooseConstraint`, `MILPInstance.promoteStepM`,
  `MILPInstance.promoteStepB`, `MILPInstance.promoteIter`,
  `MILPInstance.IsValidPromotionTrajectory`, `MILPInstance.HasInterfaceSeparation`
- `MILPInstance.exists_violatedEdges_eq_empty_of_isValidPromotionTrajectory`,
  `MILPInstance.interface_separation_iff_violatedEdges_eq_empty`,
  `MILPInstance.interface_separation_of_isValidPromotionTrajectory`,
  `MILPInstance.localRow_outside_support_subset_localBoundaryInterface`,
  `MILPInstance.outsideRow_localCol_eq_zero`
- `Papers.arxiv_2607_06532.BlockUnit`, `MILPInstance.extractBlockUnit`,
  `BlockUnit.shapeSignature`, `BlockUnit.reindex`, `BlockUnit.IsCompatibleWith`,
  `BlockUnit.shapeSignature_eq_of_isCompatibleWith`, `MILPInstance.replaceBlockSlices`,
  `MILPInstance.replaceBlockUnit`
- `Papers.arxiv_2607_06532.spliceVec`, `MILPInstance.residualMasterCapacity`,
  `MILPInstance.masterSlack`, `MILPInstance.residualMasterCapacity_eq_localSum_add_masterSlack`,
  `MILPInstance.feasible_replacement_of_interface_slack`,
  `MILPInstance.feasible_replacement_of_master_slack`,
  `MILPInstance.isFeasible_replaceBlockSlices_of_interface_slack`

## Source correspondence

- Section 4.2 (`sections/method.tex`, lines 14–108, Eqs. (2)–(12),
  Proposition 1) and Appendix B.2 (`sections/appendix.tex`, lines 119–160, Eqs. (25)–(30)):
  `residualGraph`, `inducedResidualGraph`, `localMasterInterface`, `localBoundaryInterface`,
  `localSlice`, `masterSlice`, `boundarySlice`, `violatedEdgeSet`, `violatedEdges`,
  `promoteChooseConstraint`, `promoteStepM`, `promoteStepB`, `IsValidPromotionTrajectory`,
  `HasInterfaceSeparation`, `interface_separation_iff_violatedEdges_eq_empty`,
  `interface_separation_of_isValidPromotionTrajectory`.
- Section 4.3 (`sections/method.tex`, lines 109–119, Eq. (12)):
  `BlockUnit`, `MILPInstance.extractBlockUnit`.
- Section 4.4 (`sections/method.tex`, lines 120–233, Eqs. (13)–(16), Table 1, Proposition 2) and
  Appendix A.4, B.3 (`sections/appendix.tex`, lines 81–100 and 162–240, Eqs. (31)–(35)):
  `BlockUnit.shapeSignature`, `BlockUnit.IsCompatibleWith`, `MILPInstance.replaceBlockSlices`,
  `spliceVec`, `residualMasterCapacity`, `masterSlack`,
  `feasible_replacement_of_interface_slack`, `feasible_replacement_of_master_slack`,
  `isFeasible_replaceBlockSlices_of_interface_slack`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06532

open Matrix

namespace MILPInstance

variable {C V β RC RV : Type*}

/-! ### 1. Residual Graph, Block-Local Interfaces, and Coefficient Slices -/

/-- Residual bipartite adjacency relation on $C \oplus V$ after removing master constraints
$M \subseteq C$ and boundary variables $B \subseteq V$. -/
def residualAdj (P : MILPInstance C V) (M : Set C) (B : Set V) : C ⊕ V → C ⊕ V → Prop
  | Sum.inl i, Sum.inr j => i ∉ M ∧ j ∉ B ∧ P.A i j ≠ 0
  | Sum.inr j, Sum.inl i => i ∉ M ∧ j ∉ B ∧ P.A i j ≠ 0
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

/-- The residual bipartite graph $G_{\mathrm{res}} = G[(C \setminus M) \cup (V \setminus B)]$ on
$C \oplus V$ retaining only edges between $C \setminus M$ and $V \setminus B$. -/
def residualGraph (P : MILPInstance C V) (M : Set C) (B : Set V) : SimpleGraph (C ⊕ V) where
  Adj := P.residualAdj M B
  symm := ⟨fun u v huv ↦ by cases u <;> cases v <;> exact huv⟩
  loopless := ⟨fun u hu ↦ by cases u <;> exact hu⟩

@[simp, grind =]
theorem residualGraph_adj_inl_inr (P : MILPInstance C V) (M : Set C) (B : Set V) (i : C) (j : V) :
    (P.residualGraph M B).Adj (Sum.inl i) (Sum.inr j) ↔ i ∉ M ∧ j ∉ B ∧ P.A i j ≠ 0 := Iff.rfl

@[simp, grind =]
theorem residualGraph_adj_inr_inl (P : MILPInstance C V) (M : Set C) (B : Set V) (j : V) (i : C) :
    (P.residualGraph M B).Adj (Sum.inr j) (Sum.inl i) ↔ i ∉ M ∧ j ∉ B ∧ P.A i j ≠ 0 := Iff.rfl

@[simp]
theorem not_residualGraph_adj_inl_inl (P : MILPInstance C V) (M : Set C) (B : Set V) (i₁ i₂ : C) :
    ¬ (P.residualGraph M B).Adj (Sum.inl i₁) (Sum.inl i₂) := fun h ↦ h

@[simp]
theorem not_residualGraph_adj_inr_inr (P : MILPInstance C V) (M : Set C) (B : Set V) (j₁ j₂ : V) :
    ¬ (P.residualGraph M B).Adj (Sum.inr j₁) (Sum.inr j₂) := fun h ↦ h

/-- The residual graph $G_{\mathrm{res}}$ is a subgraph of the full bipartite graph $G$. -/
theorem residualGraph_le_bipartiteGraph (P : MILPInstance C V) (M : Set C) (B : Set V) :
    P.residualGraph M B ≤ P.bipartiteGraph := by
  intro u v huv
  cases u <;> cases v
  · exact huv
  · exact huv.2.2
  · exact huv.2.2
  · exact huv

/-- With empty interfaces $M = \emptyset, B = \emptyset$, the residual graph equals $G$. -/
@[simp]
theorem residualGraph_empty (P : MILPInstance C V) :
    P.residualGraph ∅ ∅ = P.bipartiteGraph := by
  ext u v; cases u <;> cases v <;> simp

/-- Enlarging the master or boundary interface sets shrinks the residual graph. -/
theorem residualGraph_anti {P : MILPInstance C V} {M₁ M₂ : Set C} {B₁ B₂ : Set V}
    (hM : M₁ ⊆ M₂) (hB : B₁ ⊆ B₂) :
    P.residualGraph M₂ B₂ ≤ P.residualGraph M₁ B₁ := by
  intro u v huv
  cases u <;> cases v
  · exact huv
  · exact ⟨fun h ↦ huv.1 (hM h), fun h ↦ huv.2.1 (hB h), huv.2.2⟩
  · exact ⟨fun h ↦ huv.1 (hM h), fun h ↦ huv.2.1 (hB h), huv.2.2⟩
  · exact huv

/-- The induced subgraph $G[(C \setminus M) \cup (V \setminus B)]$ on the subtype of non-interface
vertices $\{x \in C \oplus V \mid x \notin \mathrm{inl}(M) \cup \mathrm{inr}(B)\}$. -/
def inducedResidualGraph (P : MILPInstance C V) (M : Set C) (B : Set V) :
    SimpleGraph {x : C ⊕ V | x ∉ Sum.inl '' M ∪ Sum.inr '' B} :=
  P.bipartiteGraph.induce {x : C ⊕ V | x ∉ Sum.inl '' M ∪ Sum.inr '' B}

theorem inducedResidualGraph_def (P : MILPInstance C V) (M : Set C) (B : Set V) :
    P.inducedResidualGraph M B =
      P.bipartiteGraph.induce {x : C ⊕ V | x ∉ Sum.inl '' M ∪ Sum.inr '' B} := rfl

/-- Adjacency in `P.inducedResidualGraph M B` agrees with `P.residualGraph M B`. -/
@[simp, grind =]
theorem inducedResidualGraph_adj_iff (P : MILPInstance C V) (M : Set C) (B : Set V)
    (u v : {x : C ⊕ V | x ∉ Sum.inl '' M ∪ Sum.inr '' B}) :
    (P.inducedResidualGraph M B).Adj u v ↔ (P.residualGraph M B).Adj u.1 v.1 := by
  rcases u with ⟨u | u, hu⟩ <;> rcases v with ⟨v | v, hv⟩
  · simp [inducedResidualGraph]
  · have huM : u ∉ M := fun h ↦ hu (Or.inl ⟨u, h, rfl⟩)
    have hvB : v ∉ B := fun h ↦ hv (Or.inr ⟨v, h, rfl⟩)
    simp [inducedResidualGraph, huM, hvB]
  · have huB : u ∉ B := fun h ↦ hu (Or.inr ⟨u, h, rfl⟩)
    have hvM : v ∉ M := fun h ↦ hv (Or.inl ⟨v, h, rfl⟩)
    simp [inducedResidualGraph, huB, hvM]
  · simp [inducedResidualGraph]

/-- Block-local master interface $M_k = \{m \in M : \exists v \in V_k,\, A_{mv} \ne 0\}$. -/
def localMasterInterface (P : MILPInstance C V) (M : Set C) (Vk : Set V) : Set C :=
  {m ∈ M | ∃ v ∈ Vk, P.A m v ≠ 0}

theorem localMasterInterface_def (P : MILPInstance C V) (M : Set C) (Vk : Set V) :
    P.localMasterInterface M Vk = {m ∈ M | ∃ v ∈ Vk, P.A m v ≠ 0} := rfl

@[simp, grind =]
theorem mem_localMasterInterface_iff (P : MILPInstance C V) (M : Set C) (Vk : Set V) (m : C) :
    m ∈ P.localMasterInterface M Vk ↔ m ∈ M ∧ ∃ v ∈ Vk, P.A m v ≠ 0 := Iff.rfl

theorem localMasterInterface_subset (P : MILPInstance C V) (M : Set C) (Vk : Set V) :
    P.localMasterInterface M Vk ⊆ M := fun _ h ↦ h.1

/-- Block-local boundary interface $B_k = \{b \in B : \exists c \in C_k,\, A_{cb} \ne 0\}$. -/
def localBoundaryInterface (P : MILPInstance C V) (B : Set V) (Ck : Set C) : Set V :=
  {b ∈ B | ∃ c ∈ Ck, P.A c b ≠ 0}

theorem localBoundaryInterface_def (P : MILPInstance C V) (B : Set V) (Ck : Set C) :
    P.localBoundaryInterface B Ck = {b ∈ B | ∃ c ∈ Ck, P.A c b ≠ 0} := rfl

@[simp, grind =]
theorem mem_localBoundaryInterface_iff (P : MILPInstance C V) (B : Set V) (Ck : Set C) (b : V) :
    b ∈ P.localBoundaryInterface B Ck ↔ b ∈ B ∧ ∃ c ∈ Ck, P.A c b ≠ 0 := Iff.rfl

theorem localBoundaryInterface_subset (P : MILPInstance C V) (B : Set V) (Ck : Set C) :
    P.localBoundaryInterface B Ck ⊆ B := fun _ h ↦ h.1

/-- Finite block-local master interface $M_k \subseteq M$ touching $V_k$. -/
noncomputable def localMasterFinset (P : MILPInstance C V) (M : Finset C) (Vk : Finset V) :
    Finset C := by
  classical exact M.filter fun m ↦ ∃ v ∈ Vk, P.A m v ≠ 0

theorem localMasterFinset_def (P : MILPInstance C V) (M : Finset C) (Vk : Finset V) :
    P.localMasterFinset M Vk = by classical exact M.filter fun m ↦ ∃ v ∈ Vk, P.A m v ≠ 0 := rfl

@[simp, grind =]
theorem mem_localMasterFinset_iff (P : MILPInstance C V) (M : Finset C) (Vk : Finset V) (m : C) :
    m ∈ P.localMasterFinset M Vk ↔ m ∈ M ∧ ∃ v ∈ Vk, P.A m v ≠ 0 := by
  classical simp [localMasterFinset_def]

@[simp]
theorem coe_localMasterFinset (P : MILPInstance C V) (M : Finset C) (Vk : Finset V) :
    (P.localMasterFinset M Vk : Set C) = P.localMasterInterface (M : Set C) (Vk : Set V) := by
  ext m; simp

theorem localMasterFinset_subset (P : MILPInstance C V) (M : Finset C) (Vk : Finset V) :
    P.localMasterFinset M Vk ⊆ M :=
  fun m hm ↦ ((P.mem_localMasterFinset_iff M Vk m).mp hm).1

/-- Finite block-local boundary interface $B_k \subseteq B$ touching $C_k$. -/
noncomputable def localBoundaryFinset (P : MILPInstance C V) (B : Finset V) (Ck : Finset C) :
    Finset V := by
  classical exact B.filter fun b ↦ ∃ c ∈ Ck, P.A c b ≠ 0

theorem localBoundaryFinset_def (P : MILPInstance C V) (B : Finset V) (Ck : Finset C) :
    P.localBoundaryFinset B Ck = by classical exact B.filter fun b ↦ ∃ c ∈ Ck, P.A c b ≠ 0 := rfl

@[simp, grind =]
theorem mem_localBoundaryFinset_iff (P : MILPInstance C V) (B : Finset V) (Ck : Finset C) (b : V) :
    b ∈ P.localBoundaryFinset B Ck ↔ b ∈ B ∧ ∃ c ∈ Ck, P.A c b ≠ 0 := by
  classical simp [localBoundaryFinset_def]

@[simp]
theorem coe_localBoundaryFinset (P : MILPInstance C V) (B : Finset V) (Ck : Finset C) :
    (P.localBoundaryFinset B Ck : Set V) = P.localBoundaryInterface (B : Set V) (Ck : Set C) := by
  ext b; simp

theorem localBoundaryFinset_subset (P : MILPInstance C V) (B : Finset V) (Ck : Finset C) :
    P.localBoundaryFinset B Ck ⊆ B :=
  fun b hb ↦ ((P.mem_localBoundaryFinset_iff B Ck b).mp hb).1

/-- Internal local coefficient slice $A_{C_k, V_k}$ of a block $(C_k, V_k)$. -/
def localSlice (P : MILPInstance C V) (Ck : Set C) (Vk : Set V) : Matrix Ck Vk ℝ :=
  P.A.submatrix Subtype.val Subtype.val

theorem localSlice_def (P : MILPInstance C V) (Ck : Set C) (Vk : Set V) :
    P.localSlice Ck Vk = P.A.submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem localSlice_apply (P : MILPInstance C V) (Ck : Set C) (Vk : Set V) (i : Ck) (j : Vk) :
    P.localSlice Ck Vk i j = P.A i.1 j.1 := rfl

/-- Block-local master interface coefficient slice $A_{M_k, V_k}$. -/
def masterSlice (P : MILPInstance C V) (M : Set C) (Vk : Set V) :
    Matrix (P.localMasterInterface M Vk) Vk ℝ :=
  P.A.submatrix Subtype.val Subtype.val

theorem masterSlice_def (P : MILPInstance C V) (M : Set C) (Vk : Set V) :
    P.masterSlice M Vk = P.A.submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem masterSlice_apply (P : MILPInstance C V) (M : Set C) (Vk : Set V)
    (m : P.localMasterInterface M Vk) (j : Vk) :
    P.masterSlice M Vk m j = P.A m.1 j.1 := rfl

/-- Block-local boundary interface coefficient slice $A_{C_k, B_k}$. -/
def boundarySlice (P : MILPInstance C V) (B : Set V) (Ck : Set C) :
    Matrix Ck (P.localBoundaryInterface B Ck) ℝ :=
  P.A.submatrix Subtype.val Subtype.val

theorem boundarySlice_def (P : MILPInstance C V) (B : Set V) (Ck : Set C) :
    P.boundarySlice B Ck = P.A.submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem boundarySlice_apply (P : MILPInstance C V) (B : Set V) (Ck : Set C)
    (i : Ck) (b : P.localBoundaryInterface B Ck) :
    P.boundarySlice B Ck i b = P.A i.1 b.1 := rfl

/-! ### 2. Cross-Block Violated Edges, Promotion Rule, and Interface Separation -/

/-- Set of violated cross-block edges
$E_\times = \{(c, v) \in E : \beta_C(c) \ne \beta_V(v) \wedge c \notin M \wedge v \notin B\}$. -/
def violatedEdgeSet (P : MILPInstance C V) (M : Set C) (B : Set V) (βC : C → β) (βV : V → β) :
    Set (C × V) :=
  {e ∈ P.edgeSet | βC e.1 ≠ βV e.2 ∧ e.1 ∉ M ∧ e.2 ∉ B}

theorem violatedEdgeSet_def (P : MILPInstance C V) (M : Set C) (B : Set V)
    (βC : C → β) (βV : V → β) :
    P.violatedEdgeSet M B βC βV = {e ∈ P.edgeSet | βC e.1 ≠ βV e.2 ∧ e.1 ∉ M ∧ e.2 ∉ B} := rfl

@[simp, grind =]
theorem mem_violatedEdgeSet_iff (P : MILPInstance C V) (M : Set C) (B : Set V)
    (βC : C → β) (βV : V → β) (e : C × V) :
    e ∈ P.violatedEdgeSet M B βC βV ↔
      P.A e.1 e.2 ≠ 0 ∧ βC e.1 ≠ βV e.2 ∧ e.1 ∉ M ∧ e.2 ∉ B := Iff.rfl

theorem violatedEdgeSet_subset_edgeSet (P : MILPInstance C V) (M : Set C) (B : Set V)
    (βC : C → β) (βV : V → β) :
    P.violatedEdgeSet M B βC βV ⊆ P.edgeSet := fun _ h ↦ h.1

/-- Finite set of violated cross-block edges $E_\times \subseteq E$. -/
noncomputable def violatedEdges [Fintype C] [Fintype V] (P : MILPInstance C V)
    (M : Finset C) (B : Finset V) (βC : C → β) (βV : V → β) : Finset (C × V) := by
  classical exact P.edgeFinset.filter fun e ↦ βC e.1 ≠ βV e.2 ∧ e.1 ∉ M ∧ e.2 ∉ B

theorem violatedEdges_def [Fintype C] [Fintype V] (P : MILPInstance C V)
    (M : Finset C) (B : Finset V) (βC : C → β) (βV : V → β) :
    P.violatedEdges M B βC βV =
      by classical exact P.edgeFinset.filter fun e ↦ βC e.1 ≠ βV e.2 ∧ e.1 ∉ M ∧ e.2 ∉ B := rfl

@[simp, grind =]
theorem mem_violatedEdges_iff [Fintype C] [Fintype V] (P : MILPInstance C V)
    (M : Finset C) (B : Finset V) (βC : C → β) (βV : V → β) (e : C × V) :
    e ∈ P.violatedEdges M B βC βV ↔
      P.A e.1 e.2 ≠ 0 ∧ βC e.1 ≠ βV e.2 ∧ e.1 ∉ M ∧ e.2 ∉ B := by
  classical simp [violatedEdges_def]

@[simp]
theorem coe_violatedEdges [Fintype C] [Fintype V] (P : MILPInstance C V)
    (M : Finset C) (B : Finset V) (βC : C → β) (βV : V → β) :
    (P.violatedEdges M B βC βV : Set (C × V)) =
      P.violatedEdgeSet (M : Set C) (B : Set V) βC βV := by
  ext e; simp

/-- Score-based endpoint selection for a violated edge $(c, v) \in E_\times$ with fixed
constraint-side tie-breaking (`sections/method.tex`, line 68). -/
def promoteChooseConstraint [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (c : C) (v : V) : Prop :=
  P.variableScore gC v ≤ P.constraintScore gV c

theorem promoteChooseConstraint_def [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (c : C) (v : V) :
    P.promoteChooseConstraint gC gV c v =
      (P.variableScore gC v ≤ P.constraintScore gV c) := rfl

@[simp, grind =]
theorem promoteChooseConstraint_iff [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (c : C) (v : V) :
    P.promoteChooseConstraint gC gV c v ↔
      P.variableScore gC v ≤ P.constraintScore gV c := Iff.rfl

/-- One-step score-based promotion of master constraints $M$. -/
noncomputable def promoteStepM [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (M : Finset C) (B : Finset V)
    (βC : C → β) (βV : V → β) : Finset C := by
  classical
  exact M ∪ ((P.violatedEdges M B βC βV).filter
    fun e ↦ P.promoteChooseConstraint gC gV e.1 e.2).image Prod.fst

theorem promoteStepM_def [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (M : Finset C) (B : Finset V)
    (βC : C → β) (βV : V → β) :
    P.promoteStepM gC gV M B βC βV =
      by classical exact M ∪ ((P.violatedEdges M B βC βV).filter
        fun e ↦ P.promoteChooseConstraint gC gV e.1 e.2).image Prod.fst := rfl

@[simp, grind =]
theorem mem_promoteStepM_iff [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (M : Finset C) (B : Finset V)
    (βC : C → β) (βV : V → β) (c : C) :
    c ∈ P.promoteStepM gC gV M B βC βV ↔
      c ∈ M ∨ ∃ v : V, (c, v) ∈ P.violatedEdges M B βC βV ∧
        P.promoteChooseConstraint gC gV c v := by
  classical simp [promoteStepM_def]

/-- One-step score-based promotion of boundary variables $B$. -/
noncomputable def promoteStepB [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (M : Finset C) (B : Finset V)
    (βC : C → β) (βV : V → β) : Finset V := by
  classical
  exact B ∪ ((P.violatedEdges M B βC βV).filter
    fun e ↦ ¬ P.promoteChooseConstraint gC gV e.1 e.2).image Prod.snd

theorem promoteStepB_def [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (M : Finset C) (B : Finset V)
    (βC : C → β) (βV : V → β) :
    P.promoteStepB gC gV M B βC βV =
      by classical exact B ∪ ((P.violatedEdges M B βC βV).filter
        fun e ↦ ¬ P.promoteChooseConstraint gC gV e.1 e.2).image Prod.snd := rfl

@[simp, grind =]
theorem mem_promoteStepB_iff [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (M : Finset C) (B : Finset V)
    (βC : C → β) (βV : V → β) (v : V) :
    v ∈ P.promoteStepB gC gV M B βC βV ↔
      v ∈ B ∨ ∃ c : C, (c, v) ∈ P.violatedEdges M B βC βV ∧
        ¬ P.promoteChooseConstraint gC gV c v := by
  classical simp [promoteStepB_def]

/-- Master constraints grow monotonically under `promoteStepM`. -/
theorem subset_promoteStepM [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (M : Finset C) (B : Finset V)
    (βC : C → β) (βV : V → β) :
    M ⊆ P.promoteStepM gC gV M B βC βV :=
  fun c hc ↦ (P.mem_promoteStepM_iff gC gV M B βC βV c).mpr (Or.inl hc)

/-- Boundary variables grow monotonically under `promoteStepB`. -/
theorem subset_promoteStepB [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (M : Finset C) (B : Finset V)
    (βC : C → β) (βV : V → β) :
    B ⊆ P.promoteStepB gC gV M B βC βV :=
  fun v hv ↦ (P.mem_promoteStepB_iff gC gV M B βC βV v).mpr (Or.inl hv)

/-- Every violated edge $e \in E_\times$ has at least one endpoint promoted. -/
theorem mem_promoteStep_of_mem_violatedEdges [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (M : Finset C) (B : Finset V)
    (βC : C → β) (βV : V → β) {e : C × V} (he : e ∈ P.violatedEdges M B βC βV) :
    e.1 ∈ P.promoteStepM gC gV M B βC βV ∨ e.2 ∈ P.promoteStepB gC gV M B βC βV := by
  by_cases hchoose : P.promoteChooseConstraint gC gV e.1 e.2
  · exact Or.inl ((P.mem_promoteStepM_iff gC gV M B βC βV e.1).mpr (Or.inr ⟨e.2, he, hchoose⟩))
  · exact Or.inr ((P.mem_promoteStepB_iff gC gV M B βC βV e.2).mpr (Or.inr ⟨e.1, he, hchoose⟩))

/-- When $E_\times = \emptyset$, `promoteStepM` leaves $M$ unchanged. -/
theorem promoteStepM_of_violatedEdges_eq_empty [Fintype C] [Fintype V] {P : MILPInstance C V}
    (gC : C → RC) (gV : V → RV) {M : Finset C} {B : Finset V}
    {βC : C → β} {βV : V → β} (hempty : P.violatedEdges M B βC βV = ∅) :
    P.promoteStepM gC gV M B βC βV = M := by ext c; simp [hempty]

/-- When $E_\times = \emptyset$, `promoteStepB` leaves $B$ unchanged. -/
theorem promoteStepB_of_violatedEdges_eq_empty [Fintype C] [Fintype V] {P : MILPInstance C V}
    (gC : C → RC) (gV : V → RV) {M : Finset C} {B : Finset V}
    {βC : C → β} {βV : V → β} (hempty : P.violatedEdges M B βC βV = ∅) :
    P.promoteStepB gC gV M B βC βV = B := by ext v; simp [hempty]

/-- Whenever $E_\times$ is nonempty, one promotion step strictly increases $|M| + |B|$. -/
theorem card_lt_promoteStep_of_nonempty [Fintype C] [Fintype V] {P : MILPInstance C V}
    (gC : C → RC) (gV : V → RV) {M : Finset C} {B : Finset V}
    {βC : C → β} {βV : V → β} (hne : (P.violatedEdges M B βC βV).Nonempty) :
    M.card + B.card <
      (P.promoteStepM gC gV M B βC βV).card + (P.promoteStepB gC gV M B βC βV).card := by
  rcases hne with ⟨e, he⟩
  have he_iff := (P.mem_violatedEdges_iff M B βC βV e).mp he
  have hM_le := Finset.card_le_card (P.subset_promoteStepM gC gV M B βC βV)
  have hB_le := Finset.card_le_card (P.subset_promoteStepB gC gV M B βC βV)
  rcases P.mem_promoteStep_of_mem_violatedEdges gC gV M B βC βV he with he1 | he2
  · have hM_lt : M.card < (P.promoteStepM gC gV M B βC βV).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨P.subset_promoteStepM gC gV M B βC βV, fun hEq ↦ he_iff.2.2.1 (hEq ▸ he1)⟩)
    omega
  · have hB_lt : B.card < (P.promoteStepB gC gV M B βC βV).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨P.subset_promoteStepB gC gV M B βC βV, fun hEq ↦ he_iff.2.2.2 (hEq ▸ he2)⟩)
    omega

/-- Iterated score-based promotion sequence starting from $(M_0, B_0)$. -/
noncomputable def promoteIter [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (M₀ : Finset C) (B₀ : Finset V)
    (βC : ℕ → C → β) (βV : ℕ → V → β) : ℕ → Finset C × Finset V
  | 0 => (M₀, B₀)
  | t + 1 =>
    let cur := P.promoteIter gC gV M₀ B₀ βC βV t
    (P.promoteStepM gC gV cur.1 cur.2 (βC t) (βV t),
     P.promoteStepB gC gV cur.1 cur.2 (βC t) (βV t))

@[simp, grind =]
theorem promoteIter_zero [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (M₀ : Finset C) (B₀ : Finset V)
    (βC : ℕ → C → β) (βV : ℕ → V → β) :
    P.promoteIter gC gV M₀ B₀ βC βV 0 = (M₀, B₀) := rfl

@[simp, grind =]
theorem promoteIter_succ [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (M₀ : Finset C) (B₀ : Finset V)
    (βC : ℕ → C → β) (βV : ℕ → V → β) (t : ℕ) :
    P.promoteIter gC gV M₀ B₀ βC βV (t + 1) =
      (P.promoteStepM gC gV (P.promoteIter gC gV M₀ B₀ βC βV t).1
        (P.promoteIter gC gV M₀ B₀ βC βV t).2 (βC t) (βV t),
       P.promoteStepB gC gV (P.promoteIter gC gV M₀ B₀ βC βV t).1
        (P.promoteIter gC gV M₀ B₀ βC βV t).2 (βC t) (βV t)) := rfl

/-- Valid promotion trajectory: interface sets grow monotonically and every violated edge at step
$t$ has at least one endpoint promoted at step $t + 1$ (`sections/method.tex`, Eqs. (10)–(11)). -/
def IsValidPromotionTrajectory [Fintype C] [Fintype V] (P : MILPInstance C V)
    (M : ℕ → Finset C) (B : ℕ → Finset V) (βC : ℕ → C → β) (βV : ℕ → V → β) : Prop :=
  (∀ t, M t ⊆ M (t + 1) ∧ B t ⊆ B (t + 1)) ∧
    ∀ t e, e ∈ P.violatedEdges (M t) (B t) (βC t) (βV t) → e.1 ∈ M (t + 1) ∨ e.2 ∈ B (t + 1)

theorem isValidPromotionTrajectory_def [Fintype C] [Fintype V] (P : MILPInstance C V)
    (M : ℕ → Finset C) (B : ℕ → Finset V) (βC : ℕ → C → β) (βV : ℕ → V → β) :
    P.IsValidPromotionTrajectory M B βC βV =
      ((∀ t, M t ⊆ M (t + 1) ∧ B t ⊆ B (t + 1)) ∧
        ∀ t e, e ∈ P.violatedEdges (M t) (B t) (βC t) (βV t) →
          e.1 ∈ M (t + 1) ∨ e.2 ∈ B (t + 1)) := rfl

@[simp, grind =]
theorem isValidPromotionTrajectory_iff [Fintype C] [Fintype V] (P : MILPInstance C V)
    (M : ℕ → Finset C) (B : ℕ → Finset V) (βC : ℕ → C → β) (βV : ℕ → V → β) :
    P.IsValidPromotionTrajectory M B βC βV ↔
      (∀ t, M t ⊆ M (t + 1) ∧ B t ⊆ B (t + 1)) ∧
        ∀ t e, e ∈ P.violatedEdges (M t) (B t) (βC t) (βV t) →
          e.1 ∈ M (t + 1) ∨ e.2 ∈ B (t + 1) := Iff.rfl

/-- The score-based promotion iteration `promoteIter` forms a valid promotion trajectory. -/
theorem isValidPromotionTrajectory_promoteIter [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (gV : V → RV) (M₀ : Finset C) (B₀ : Finset V)
    (βC : ℕ → C → β) (βV : ℕ → V → β) :
    P.IsValidPromotionTrajectory
      (fun t ↦ (P.promoteIter gC gV M₀ B₀ βC βV t).1)
      (fun t ↦ (P.promoteIter gC gV M₀ B₀ βC βV t).2)
      βC βV :=
  ⟨fun _ ↦ ⟨P.subset_promoteStepM _ _ _ _ _ _, P.subset_promoteStepB _ _ _ _ _ _⟩,
   fun _ _ he ↦ P.mem_promoteStep_of_mem_violatedEdges _ _ _ _ _ _ he⟩

/-- Along any valid promotion trajectory, a nonempty violated edge set at step $t$ forces a strict
increase in $|M^{(t)}| + |B^{(t)}|$. -/
theorem card_lt_succ_of_isValidPromotionTrajectory [Fintype C] [Fintype V]
    {P : MILPInstance C V} {M : ℕ → Finset C} {B : ℕ → Finset V}
    {βC : ℕ → C → β} {βV : ℕ → V → β}
    (h : P.IsValidPromotionTrajectory M B βC βV) {t : ℕ}
    (hne : (P.violatedEdges (M t) (B t) (βC t) (βV t)).Nonempty) :
    (M t).card + (B t).card < (M (t + 1)).card + (B (t + 1)).card := by
  rcases hne with ⟨e, he⟩
  have he_iff := (P.mem_violatedEdges_iff (M t) (B t) (βC t) (βV t) e).mp he
  have hM_le := Finset.card_le_card (h.1 t).1
  have hB_le := Finset.card_le_card (h.1 t).2
  rcases h.2 t e he with he1 | he2
  · have hM_lt : (M t).card < (M (t + 1)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨(h.1 t).1, fun hEq ↦ he_iff.2.2.1 (hEq ▸ he1)⟩)
    omega
  · have hB_lt : (B t).card < (B (t + 1)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨(h.1 t).2, fun hEq ↦ he_iff.2.2.2 (hEq ▸ he2)⟩)
    omega

/-- Any valid promotion trajectory on finite constraint and variable sets reaches a step
$t \le |C| + |V|$ with no violated cross-block edges ($E_\times^{(t)} = \emptyset$). -/
theorem exists_violatedEdges_eq_empty_of_isValidPromotionTrajectory [Fintype C] [Fintype V]
    {P : MILPInstance C V} {M : ℕ → Finset C} {B : ℕ → Finset V}
    {βC : ℕ → C → β} {βV : ℕ → V → β}
    (h : P.IsValidPromotionTrajectory M B βC βV) :
    ∃ t ≤ Fintype.card C + Fintype.card V,
      P.violatedEdges (M t) (B t) (βC t) (βV t) = ∅ := by
  by_contra hnone
  push Not at hnone
  have hgrow : ∀ t ≤ Fintype.card C + Fintype.card V, t ≤ (M t).card + (B t).card := by
    intro t
    induction t with
    | zero => intro _; omega
    | succ t ih =>
      intro ht
      have ht_le : t ≤ Fintype.card C + Fintype.card V := Nat.le_of_succ_le ht
      have hstep := card_lt_succ_of_isValidPromotionTrajectory h (hnone t ht_le)
      have hprev := ih ht_le
      omega
  let N := Fintype.card C + Fintype.card V
  have hN : N ≤ (M N).card + (B N).card := hgrow N le_rfl
  have hstepN : (M N).card + (B N).card < (M (N + 1)).card + (B (N + 1)).card :=
    card_lt_succ_of_isValidPromotionTrajectory h (hnone N le_rfl)
  have hbound : (M (N + 1)).card + (B (N + 1)).card ≤ N :=
    Nat.add_le_add (Finset.card_le_univ (M (N + 1))) (Finset.card_le_univ (B (N + 1)))
  omega

/-- Interface separation property: every nonzero edge $(c, v) \in E$ connecting distinct local
block labels ($\beta_C(c) \ne \beta_V(v)$) has $c \in M$ or $v \in B$. -/
def HasInterfaceSeparation (P : MILPInstance C V) (M : Set C) (B : Set V)
    (βC : C → β) (βV : V → β) : Prop :=
  ∀ c v, P.A c v ≠ 0 → βC c ≠ βV v → c ∈ M ∨ v ∈ B

theorem hasInterfaceSeparation_def (P : MILPInstance C V) (M : Set C) (B : Set V)
    (βC : C → β) (βV : V → β) :
    P.HasInterfaceSeparation M B βC βV =
      (∀ c v, P.A c v ≠ 0 → βC c ≠ βV v → c ∈ M ∨ v ∈ B) := rfl

@[simp, grind =]
theorem hasInterfaceSeparation_iff (P : MILPInstance C V) (M : Set C) (B : Set V)
    (βC : C → β) (βV : V → β) :
    P.HasInterfaceSeparation M B βC βV ↔
      ∀ c v, P.A c v ≠ 0 → βC c ≠ βV v → c ∈ M ∨ v ∈ B := Iff.rfl

/-- Interface separation holds if and only if the violated edge set $E_\times$ is empty. -/
theorem hasInterfaceSeparation_iff_violatedEdgeSet_eq_empty (P : MILPInstance C V)
    (M : Set C) (B : Set V) (βC : C → β) (βV : V → β) :
    P.HasInterfaceSeparation M B βC βV ↔ P.violatedEdgeSet M B βC βV = ∅ := by
  rw [hasInterfaceSeparation_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h e ⟨hA, hβ, hc, hv⟩
    exact (h e.1 e.2 hA hβ).elim hc hv
  · intro h c v hA hβ
    by_contra hnot
    push Not at hnot
    exact h (c, v) ⟨hA, hβ, hnot.1, hnot.2⟩

/-- On finite index types, interface separation holds iff `P.violatedEdges M B βC βV = ∅`. -/
theorem hasInterfaceSeparation_iff_violatedEdges_eq_empty [Fintype C] [Fintype V]
    (P : MILPInstance C V) (M : Finset C) (B : Finset V) (βC : C → β) (βV : V → β) :
    P.HasInterfaceSeparation (M : Set C) (B : Set V) βC βV ↔
      P.violatedEdges M B βC βV = ∅ := by
  rw [hasInterfaceSeparation_iff_violatedEdgeSet_eq_empty, ← coe_violatedEdges,
    Finset.coe_eq_empty]

/-- Equivalence between interface separation and emptiness of the finite violated edge set. -/
theorem interface_separation_iff_violatedEdges_eq_empty [Fintype C] [Fintype V]
    (P : MILPInstance C V) (M : Finset C) (B : Finset V) (βC : C → β) (βV : V → β) :
    P.HasInterfaceSeparation (M : Set C) (B : Set V) βC βV ↔
      P.violatedEdges M B βC βV = ∅ :=
  P.hasInterfaceSeparation_iff_violatedEdges_eq_empty M B βC βV

/-- Every valid promotion trajectory on a finite MILP instance reaches a step $t \le |C| + |V|$
satisfying `HasInterfaceSeparation` (`sections/method.tex`, Proposition 1). -/
theorem exists_hasInterfaceSeparation_of_isValidPromotionTrajectory [Fintype C] [Fintype V]
    {P : MILPInstance C V} {M : ℕ → Finset C} {B : ℕ → Finset V}
    {βC : ℕ → C → β} {βV : ℕ → V → β}
    (h : P.IsValidPromotionTrajectory M B βC βV) :
    ∃ t ≤ Fintype.card C + Fintype.card V,
      P.HasInterfaceSeparation (M t : Set C) (B t : Set V) (βC t) (βV t) := by
  rcases exists_violatedEdges_eq_empty_of_isValidPromotionTrajectory h with ⟨t, ht, hempty⟩
  exact ⟨t, ht, (P.hasInterfaceSeparation_iff_violatedEdges_eq_empty _ _ _ _).mpr hempty⟩

/-- Interface separation after finite-step termination of any valid promotion trajectory. -/
theorem interface_separation_of_isValidPromotionTrajectory [Fintype C] [Fintype V]
    {P : MILPInstance C V} {M : ℕ → Finset C} {B : ℕ → Finset V}
    {βC : ℕ → C → β} {βV : ℕ → V → β}
    (h : P.IsValidPromotionTrajectory M B βC βV) :
    ∃ t ≤ Fintype.card C + Fintype.card V,
      P.HasInterfaceSeparation (M t : Set C) (B t : Set V) (βC t) (βV t) :=
  exists_hasInterfaceSeparation_of_isValidPromotionTrajectory h

/-- Concrete score-based promotion `promoteIter` reaches interface separation in $\le |C| + |V|$
steps. -/
theorem exists_hasInterfaceSeparation_promoteIter [Fintype C] [Fintype V]
    (P : MILPInstance C V) (gC : C → RC) (gV : V → RV)
    (M₀ : Finset C) (B₀ : Finset V) (βC : ℕ → C → β) (βV : ℕ → V → β) :
    ∃ t ≤ Fintype.card C + Fintype.card V,
      P.HasInterfaceSeparation
        ((P.promoteIter gC gV M₀ B₀ βC βV t).1 : Set C)
        ((P.promoteIter gC gV M₀ B₀ βC βV t).2 : Set V)
        (βC t) (βV t) :=
  exists_hasInterfaceSeparation_of_isValidPromotionTrajectory
    (P.isValidPromotionTrajectory_promoteIter gC gV M₀ B₀ βC βV)

/-- Residual local constraint block $C_k = \{c \in C \setminus M : \beta_C(c) = k\}$. -/
def residualBlockConstraints (M : Set C) (βC : C → β) (k : β) : Set C :=
  {c | c ∉ M ∧ βC c = k}

theorem residualBlockConstraints_def (M : Set C) (βC : C → β) (k : β) :
    residualBlockConstraints M βC k = {c | c ∉ M ∧ βC c = k} := rfl

@[simp, grind =]
theorem mem_residualBlockConstraints_iff (M : Set C) (βC : C → β) (k : β) (c : C) :
    c ∈ residualBlockConstraints M βC k ↔ c ∉ M ∧ βC c = k := Iff.rfl

/-- Residual local variable block $V_k = \{v \in V \setminus B : \beta_V(v) = k\}$. -/
def residualBlockVars (B : Set V) (βV : V → β) (k : β) : Set V :=
  {v | v ∉ B ∧ βV v = k}

theorem residualBlockVars_def (B : Set V) (βV : V → β) (k : β) :
    residualBlockVars B βV k = {v | v ∉ B ∧ βV v = k} := rfl

@[simp, grind =]
theorem mem_residualBlockVars_iff (B : Set V) (βV : V → β) (k : β) (v : V) :
    v ∈ residualBlockVars B βV k ↔ v ∉ B ∧ βV v = k := Iff.rfl

/-- A residual constraint block $C_k$ is disjoint from the master interface set $M$. -/
theorem disjoint_residualBlockConstraints_master (M : Set C) (βC : C → β) (k : β) :
    Disjoint (residualBlockConstraints M βC k) M :=
  Set.disjoint_left.mpr fun _ hc ↦ hc.1

/-- A residual variable block $V_k$ is disjoint from the boundary interface set $B$. -/
theorem disjoint_residualBlockVars_boundary (B : Set V) (βV : V → β) (k : β) :
    Disjoint (residualBlockVars B βV k) B :=
  Set.disjoint_left.mpr fun _ hv ↦ hv.1

/-- A residual constraint block $C_k$ is disjoint from any block-local master interface $M_k$. -/
theorem disjoint_residualBlockConstraints_localMasterInterface (P : MILPInstance C V)
    (M : Set C) (Vk : Set V) (βC : C → β) (k : β) :
    Disjoint (residualBlockConstraints M βC k) (P.localMasterInterface M Vk) :=
  (disjoint_residualBlockConstraints_master M βC k).mono_right
    (P.localMasterInterface_subset M Vk)

/-- A residual variable block $V_k$ is disjoint from any block-local boundary interface $B_k$. -/
theorem disjoint_residualBlockVars_localBoundaryInterface (P : MILPInstance C V)
    (B : Set V) (Ck : Set C) (βV : V → β) (k : β) :
    Disjoint (residualBlockVars B βV k) (P.localBoundaryInterface B Ck) :=
  (disjoint_residualBlockVars_boundary B βV k).mono_right
    (P.localBoundaryInterface_subset B Ck)

/-- Under interface separation, any variable $v \notin V_k$ with $A_{cv} \ne 0$ in a local
constraint row $c \in C_k$ belongs to the block-local boundary interface $B_k$. -/
theorem localRow_outside_support_subset_localBoundaryInterface {P : MILPInstance C V}
    {M : Set C} {B : Set V} {βC : C → β} {βV : V → β}
    (hsep : P.HasInterfaceSeparation M B βC βV) (k : β)
    {c : C} (hc : c ∈ residualBlockConstraints M βC k)
    {v : V} (hv : v ∉ residualBlockVars B βV k) (hA : P.A c v ≠ 0) :
    v ∈ P.localBoundaryInterface B (residualBlockConstraints M βC k) := by
  refine ⟨?_, c, hc, hA⟩
  by_contra hvB
  have hβ : βC c ≠ βV v := fun hEq ↦ hv ⟨hvB, hEq.symm.trans hc.2⟩
  exact (hsep c v hA hβ).elim hc.1 hvB

/-- Under interface separation, any entry $A_{cv}$ in a local row $c \in C_k$ outside $V_k \cup B_k$
is zero. -/
theorem localRow_outside_eq_zero_of_hasInterfaceSeparation {P : MILPInstance C V}
    {M : Set C} {B : Set V} {βC : C → β} {βV : V → β}
    (hsep : P.HasInterfaceSeparation M B βC βV) (k : β)
    {c : C} (hc : c ∈ residualBlockConstraints M βC k)
    {v : V} (hvV : v ∉ residualBlockVars B βV k)
    (hvB : v ∉ P.localBoundaryInterface B (residualBlockConstraints M βC k)) :
    P.A c v = 0 := by
  by_contra hA
  exact hvB (localRow_outside_support_subset_localBoundaryInterface hsep k hc hvV hA)

/-- Under interface separation, every row $r \notin C_k \cup M_k$ has zero coefficients on all local
variables $v \in V_k$. -/
theorem outsideRow_localCol_eq_zero {P : MILPInstance C V}
    {M : Set C} {B : Set V} {βC : C → β} {βV : V → β}
    (hsep : P.HasInterfaceSeparation M B βC βV) (k : β)
    {r : C} (hrC : r ∉ residualBlockConstraints M βC k)
    (hrM : r ∉ P.localMasterInterface M (residualBlockVars B βV k))
    {v : V} (hv : v ∈ residualBlockVars B βV k) :
    P.A r v = 0 := by
  by_contra hA
  by_cases hr_master : r ∈ M
  · exact hrM ⟨hr_master, v, hv, hA⟩
  · have hβ : βC r ≠ βV v := fun hEq ↦ hrC ⟨hr_master, hEq.trans hv.2⟩
    exact (hsep r v hA hβ).elim hr_master hv.1

end MILPInstance

/-! ### 3. Graph-Native Block Units (`BlockUnit`) and Compatible Replacement -/

/-- A graph-native block unit $\mathrm{BU}_k = (C_k, V_k, M_k, B_k, \mathcal{A}_k, \theta_k)$
storing the three coefficient slices $\mathcal{A}_k = (A_{C_k, V_k}, A_{M_k, V_k}, A_{C_k, B_k})$
and local constraint/variable metadata $\theta_k$ (`sections/method.tex`, Section 4.3). -/
@[ext]
structure BlockUnit (Ck Vk Mk Bk : Type*) where
  /-- Internal local coefficient slice $A_{C_k, V_k} \in \mathbb{R}^{C_k \times V_k}$. -/
  ACV : Matrix Ck Vk ℝ
  /-- Master-interface coefficient slice $A_{M_k, V_k} \in \mathbb{R}^{M_k \times V_k}$. -/
  AMV : Matrix Mk Vk ℝ
  /-- Boundary-interface coefficient slice $A_{C_k, B_k} \in \mathbb{R}^{C_k \times B_k}$. -/
  ACB : Matrix Ck Bk ℝ
  /-- Local constraint right-hand side vector $b_{C_k} \in \mathbb{R}^{C_k}$. -/
  bLocal : Ck → ℝ
  /-- Local constraint relational senses $\bowtie_{C_k}$. -/
  senseLocal : Ck → ConstraintSense
  /-- Local variable objective coefficients $c_{V_k} \in \mathbb{R}^{V_k}$. -/
  cLocal : Vk → ℝ
  /-- Local variable lower bounds $l_{V_k} \in \mathbb{R}^{V_k}$. -/
  lLocal : Vk → ℝ
  /-- Local variable upper bounds $u_{V_k} \in \mathbb{R}^{V_k}$. -/
  uLocal : Vk → ℝ
  /-- Local integer-constrained variables $I \cap V_k \subseteq V_k$. -/
  intVarsLocal : Set Vk

namespace MILPInstance

variable {C V : Type*} (P : MILPInstance C V) (M : Set C) (B : Set V) (Ck : Set C) (Vk : Set V)

/-- Extracts the graph-native block unit $\mathrm{BU}_k$ for a residual component $(C_k, V_k)$
relative to master constraints $M \subseteq C$ and boundary variables $B \subseteq V$. -/
def extractBlockUnit :
    BlockUnit Ck Vk (P.localMasterInterface M Vk) (P.localBoundaryInterface B Ck) where
  ACV := P.localSlice Ck Vk
  AMV := P.masterSlice M Vk
  ACB := P.boundarySlice B Ck
  bLocal := fun i ↦ P.b i.1
  senseLocal := fun i ↦ P.sense i.1
  cLocal := fun j ↦ P.c j.1
  lLocal := fun j ↦ P.l j.1
  uLocal := fun j ↦ P.u j.1
  intVarsLocal := {j : Vk | j.1 ∈ P.intVars}

@[simp, grind =]
theorem extractBlockUnit_ACV : (P.extractBlockUnit M B Ck Vk).ACV = P.localSlice Ck Vk := rfl

@[simp, grind =]
theorem extractBlockUnit_AMV : (P.extractBlockUnit M B Ck Vk).AMV = P.masterSlice M Vk := rfl

@[simp, grind =]
theorem extractBlockUnit_ACB : (P.extractBlockUnit M B Ck Vk).ACB = P.boundarySlice B Ck := rfl

@[simp, grind =]
theorem extractBlockUnit_bLocal (i : Ck) : (P.extractBlockUnit M B Ck Vk).bLocal i = P.b i.1 := rfl

@[simp, grind =]
theorem extractBlockUnit_senseLocal (i : Ck) :
    (P.extractBlockUnit M B Ck Vk).senseLocal i = P.sense i.1 := rfl

@[simp, grind =]
theorem extractBlockUnit_cLocal (j : Vk) : (P.extractBlockUnit M B Ck Vk).cLocal j = P.c j.1 := rfl

@[simp, grind =]
theorem extractBlockUnit_lLocal (j : Vk) : (P.extractBlockUnit M B Ck Vk).lLocal j = P.l j.1 := rfl

@[simp, grind =]
theorem extractBlockUnit_uLocal (j : Vk) : (P.extractBlockUnit M B Ck Vk).uLocal j = P.u j.1 := rfl

@[simp, grind =]
theorem mem_extractBlockUnit_intVarsLocal_iff (j : Vk) :
    j ∈ (P.extractBlockUnit M B Ck Vk).intVarsLocal ↔ j.1 ∈ P.intVars := Iff.rfl

end MILPInstance

namespace BlockUnit

variable {Ck Vk Mk Bk Ck_t Vk_t Mk_t Bk_t Ck_s Vk_s Mk_s Bk_s : Type*}

/-- Shape signature $\Phi(\mathrm{BU}) = ((|C_k|, |V_k|), (|M_k|, |V_k|), (|C_k|, |B_k|))$ of a
finite block unit (`sections/method.tex`, Eq. (13)). -/
def shapeSignature [Fintype Ck] [Fintype Vk] [Fintype Mk] [Fintype Bk] :
    BlockUnit Ck Vk Mk Bk → (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
  | .mk .. =>
    ((Fintype.card Ck, Fintype.card Vk),
     (Fintype.card Mk, Fintype.card Vk),
     (Fintype.card Ck, Fintype.card Bk))

theorem shapeSignature_def [Fintype Ck] [Fintype Vk] [Fintype Mk] [Fintype Bk]
    (bu : BlockUnit Ck Vk Mk Bk) :
    bu.shapeSignature =
      ((Fintype.card Ck, Fintype.card Vk),
       (Fintype.card Mk, Fintype.card Vk),
       (Fintype.card Ck, Fintype.card Bk)) := rfl

section Reindex

variable (bu_s : BlockUnit Ck_s Vk_s Mk_s Bk_s)
  (eC : Ck_t ≃ Ck_s) (eV : Vk_t ≃ Vk_s) (eM : Mk_t ≃ Mk_s) (eB : Bk_t ≃ Bk_s)

/-- Reindexes a source block unit `bu_s` along index equivalences `(eC, eV, eM, eB)` onto target
index types. -/
def reindex : BlockUnit Ck_t Vk_t Mk_t Bk_t where
  ACV := bu_s.ACV.submatrix eC eV
  AMV := bu_s.AMV.submatrix eM eV
  ACB := bu_s.ACB.submatrix eC eB
  bLocal := bu_s.bLocal ∘ eC
  senseLocal := bu_s.senseLocal ∘ eC
  cLocal := bu_s.cLocal ∘ eV
  lLocal := bu_s.lLocal ∘ eV
  uLocal := bu_s.uLocal ∘ eV
  intVarsLocal := eV ⁻¹' bu_s.intVarsLocal

@[simp, grind =]
theorem reindex_ACV : (bu_s.reindex eC eV eM eB).ACV = bu_s.ACV.submatrix eC eV := rfl

@[simp, grind =]
theorem reindex_AMV : (bu_s.reindex eC eV eM eB).AMV = bu_s.AMV.submatrix eM eV := rfl

@[simp, grind =]
theorem reindex_ACB : (bu_s.reindex eC eV eM eB).ACB = bu_s.ACB.submatrix eC eB := rfl

@[simp, grind =]
theorem reindex_bLocal (i : Ck_t) : (bu_s.reindex eC eV eM eB).bLocal i = bu_s.bLocal (eC i) := rfl

@[simp, grind =]
theorem reindex_senseLocal (i : Ck_t) :
    (bu_s.reindex eC eV eM eB).senseLocal i = bu_s.senseLocal (eC i) := rfl

@[simp, grind =]
theorem reindex_cLocal (j : Vk_t) : (bu_s.reindex eC eV eM eB).cLocal j = bu_s.cLocal (eV j) := rfl

@[simp, grind =]
theorem reindex_lLocal (j : Vk_t) : (bu_s.reindex eC eV eM eB).lLocal j = bu_s.lLocal (eV j) := rfl

@[simp, grind =]
theorem reindex_uLocal (j : Vk_t) : (bu_s.reindex eC eV eM eB).uLocal j = bu_s.uLocal (eV j) := rfl

@[simp, grind =]
theorem mem_reindex_intVarsLocal_iff (j : Vk_t) :
    j ∈ (bu_s.reindex eC eV eM eB).intVarsLocal ↔ eV j ∈ bu_s.intVarsLocal := Iff.rfl

end Reindex

/-- Compatibility of a source block unit `bu_s` with a target block unit `bu_t` along index
alignments `(eC, eV, eM, eB)`: the aligned local constraint sense sequence matches (`Table 1`). -/
def IsCompatibleWith (bu_t : BlockUnit Ck_t Vk_t Mk_t Bk_t)
    (bu_s : BlockUnit Ck_s Vk_s Mk_s Bk_s)
    (eC : Ck_t ≃ Ck_s) (eV : Vk_t ≃ Vk_s) (eM : Mk_t ≃ Mk_s) (eB : Bk_t ≃ Bk_s) : Prop :=
  ∀ i : Ck_t, (bu_s.reindex eC eV eM eB).senseLocal i = bu_t.senseLocal i

theorem isCompatibleWith_def (bu_t : BlockUnit Ck_t Vk_t Mk_t Bk_t)
    (bu_s : BlockUnit Ck_s Vk_s Mk_s Bk_s)
    (eC : Ck_t ≃ Ck_s) (eV : Vk_t ≃ Vk_s) (eM : Mk_t ≃ Mk_s) (eB : Bk_t ≃ Bk_s) :
    bu_t.IsCompatibleWith bu_s eC eV eM eB =
      (∀ i : Ck_t, bu_s.senseLocal (eC i) = bu_t.senseLocal i) := rfl

@[simp, grind =]
theorem isCompatibleWith_iff (bu_t : BlockUnit Ck_t Vk_t Mk_t Bk_t)
    (bu_s : BlockUnit Ck_s Vk_s Mk_s Bk_s)
    (eC : Ck_t ≃ Ck_s) (eV : Vk_t ≃ Vk_s) (eM : Mk_t ≃ Mk_s) (eB : Bk_t ≃ Bk_s) :
    bu_t.IsCompatibleWith bu_s eC eV eM eB ↔
      ∀ i : Ck_t, bu_s.senseLocal (eC i) = bu_t.senseLocal i := Iff.rfl

/-- Compatible block units have identical shape signatures $\Phi(\mathrm{BU}_t) =
\Phi(\mathrm{BU}_s)$. -/
theorem shapeSignature_eq_of_isCompatibleWith
    [Fintype Ck_t] [Fintype Vk_t] [Fintype Mk_t] [Fintype Bk_t]
    [Fintype Ck_s] [Fintype Vk_s] [Fintype Mk_s] [Fintype Bk_s]
    {bu_t : BlockUnit Ck_t Vk_t Mk_t Bk_t} {bu_s : BlockUnit Ck_s Vk_s Mk_s Bk_s}
    {eC : Ck_t ≃ Ck_s} {eV : Vk_t ≃ Vk_s} {eM : Mk_t ≃ Mk_s} {eB : Bk_t ≃ Bk_s}
    (_h : bu_t.IsCompatibleWith bu_s eC eV eM eB) :
    bu_t.shapeSignature = bu_s.shapeSignature := by
  simp only [shapeSignature_def, Fintype.card_congr eC, Fintype.card_congr eV,
    Fintype.card_congr eM, Fintype.card_congr eB]

end BlockUnit

namespace MILPInstance

variable {C V : Type*} (P : MILPInstance C V)
  (Ck : Set C) (Vk : Set V) (Mk : Set C) (Bk : Set V)
  (ACV : Matrix Ck Vk ℝ) (AMV : Matrix Mk Vk ℝ) (ACB : Matrix Ck Bk ℝ)
  (bLocal : Ck → ℝ) (cLocal : Vk → ℝ)

/-- Compatible replacement of block $k$'s local and interface slices in a target MILP instance `P`
following Table 1 (`sections/method.tex`, lines 136–157). -/
noncomputable def replaceBlockSlices : MILPInstance C V where
  A := fun i j ↦ by
    classical
    exact
      if hi : i ∈ Ck then
        if hj : j ∈ Vk then ACV ⟨i, hi⟩ ⟨j, hj⟩
        else if hb : j ∈ Bk then ACB ⟨i, hi⟩ ⟨j, hb⟩
        else 0
      else if hm : i ∈ Mk then
        if hj : j ∈ Vk then AMV ⟨i, hm⟩ ⟨j, hj⟩
        else P.A i j
      else P.A i j
  b := fun i ↦ by classical exact if hi : i ∈ Ck then bLocal ⟨i, hi⟩ else P.b i
  sense := P.sense
  c := fun j ↦ by classical exact if hj : j ∈ Vk then cLocal ⟨j, hj⟩ else P.c j
  l := P.l
  u := P.u
  intVars := P.intVars

/-- Replaces block $k$ in `P` using the slices and local RHS/objective of an aligned `BlockUnit`. -/
noncomputable def replaceBlockUnit (bu : BlockUnit Ck Vk Mk Bk) : MILPInstance C V :=
  P.replaceBlockSlices Ck Vk Mk Bk bu.ACV bu.AMV bu.ACB bu.bLocal bu.cLocal

theorem replaceBlockUnit_def (bu : BlockUnit Ck Vk Mk Bk) :
    P.replaceBlockUnit Ck Vk Mk Bk bu =
      P.replaceBlockSlices Ck Vk Mk Bk bu.ACV bu.AMV bu.ACB bu.bLocal bu.cLocal := rfl

@[simp, grind =]
theorem replaceBlockSlices_sense :
    (P.replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal).sense = P.sense := rfl

@[simp, grind =]
theorem replaceBlockSlices_l :
    (P.replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal).l = P.l := rfl

@[simp, grind =]
theorem replaceBlockSlices_u :
    (P.replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal).u = P.u := rfl

@[simp, grind =]
theorem replaceBlockSlices_intVars :
    (P.replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal).intVars = P.intVars := rfl

/-- `replaceBlockSlices` preserves $\le$-inequality normal form. -/
theorem isLeForm_replaceBlockSlices {P : MILPInstance C V} (h : P.IsLeForm) :
    (P.replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal).IsLeForm := h

@[simp, grind =]
theorem replaceBlockSlices_b_of_mem {i : C} (hi : i ∈ Ck) :
    (P.replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal).b i = bLocal ⟨i, hi⟩ := by
  classical simp [replaceBlockSlices, hi]

@[simp, grind =]
theorem replaceBlockSlices_b_of_notMem {i : C} (hi : i ∉ Ck) :
    (P.replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal).b i = P.b i := by
  classical simp [replaceBlockSlices, hi]

@[simp, grind =]
theorem replaceBlockSlices_c_of_mem {j : V} (hj : j ∈ Vk) :
    (P.replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal).c j = cLocal ⟨j, hj⟩ := by
  classical simp [replaceBlockSlices, hj]

@[simp, grind =]
theorem replaceBlockSlices_c_of_notMem {j : V} (hj : j ∉ Vk) :
    (P.replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal).c j = P.c j := by
  classical simp [replaceBlockSlices, hj]

@[simp, grind =]
theorem replaceBlockSlices_A_local_local {i : C} (hi : i ∈ Ck) {j : V} (hj : j ∈ Vk) :
    (P.replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal).A i j =
      ACV ⟨i, hi⟩ ⟨j, hj⟩ := by
  classical simp [replaceBlockSlices, hi, hj]

@[simp, grind =]
theorem replaceBlockSlices_A_local_boundary {i : C} (hi : i ∈ Ck)
    {j : V} (hjV : j ∉ Vk) (hjB : j ∈ Bk) :
    (P.replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal).A i j =
      ACB ⟨i, hi⟩ ⟨j, hjB⟩ := by
  classical simp [replaceBlockSlices, hi, hjV, hjB]

@[simp, grind =]
theorem replaceBlockSlices_A_local_outside {i : C} (hi : i ∈ Ck)
    {j : V} (hjV : j ∉ Vk) (hjB : j ∉ Bk) :
    (P.replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal).A i j = 0 := by
  classical simp [replaceBlockSlices, hi, hjV, hjB]

@[simp, grind =]
theorem replaceBlockSlices_A_master_local {i : C} (hiC : i ∉ Ck) (hiM : i ∈ Mk)
    {j : V} (hj : j ∈ Vk) :
    (P.replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal).A i j =
      AMV ⟨i, hiM⟩ ⟨j, hj⟩ := by
  classical simp [replaceBlockSlices, hiC, hiM, hj]

@[simp, grind =]
theorem replaceBlockSlices_A_master_outside {i : C} (hiC : i ∉ Ck) (hiM : i ∈ Mk)
    {j : V} (hj : j ∉ Vk) :
    (P.replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal).A i j = P.A i j := by
  classical simp [replaceBlockSlices, hiC, hiM, hj]

@[simp, grind =]
theorem replaceBlockSlices_A_remaining {i : C} (hiC : i ∉ Ck) (hiM : i ∉ Mk) (j : V) :
    (P.replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal).A i j = P.A i j := by
  classical simp [replaceBlockSlices, hiC, hiM]

end MILPInstance

/-! ### 4. Proposition 2: Feasible Replacement Under Interface Slack -/

section FeasibleReplacement

variable {C V : Type*}

/-- Splices an outside assignment `x : V → ℝ` on $V \setminus V_k$ with a local assignment
`xTilde : V → ℝ` on $V_k$, forming $\tilde{x} = (x_{-V_k}, \tilde{x}_{V_k})$. -/
noncomputable def spliceVec (Vk : Set V) (x xTilde : V → ℝ) (j : V) : ℝ := by
  classical exact if j ∈ Vk then xTilde j else x j

theorem spliceVec_def (Vk : Set V) (x xTilde : V → ℝ) (j : V) :
    spliceVec Vk x xTilde j = by classical exact if j ∈ Vk then xTilde j else x j := rfl

@[simp, grind =]
theorem spliceVec_of_mem (Vk : Set V) (x xTilde : V → ℝ) {j : V} (hj : j ∈ Vk) :
    spliceVec Vk x xTilde j = xTilde j := by
  classical simp [spliceVec_def, hj]

@[simp, grind =]
theorem spliceVec_of_notMem (Vk : Set V) (x xTilde : V → ℝ) {j : V} (hj : j ∉ Vk) :
    spliceVec Vk x xTilde j = x j := by
  classical simp [spliceVec_def, hj]

namespace MILPInstance

/-- Residual master capacity $\rho_{M_k}(m) = b_m - \sum_{j \notin V_k} A_{mj} x_j$
(`sections/method.tex`, Eq. (12)). -/
noncomputable def residualMasterCapacity [Fintype V] (P : MILPInstance C V)
    (Vk : Set V) (x : V → ℝ) (m : C) : ℝ := by
  classical exact P.b m - ∑ j ∈ Finset.univ.filter (· ∉ Vk), P.A m j * x j

theorem residualMasterCapacity_def [Fintype V] (P : MILPInstance C V)
    (Vk : Set V) (x : V → ℝ) (m : C) :
    P.residualMasterCapacity Vk x m =
      by classical exact P.b m - ∑ j ∈ Finset.univ.filter (· ∉ Vk), P.A m j * x j := rfl

/-- Master constraint slack $s_{M_k}(m) = b_m - (A x)_m$ (`sections/appendix.tex`, Eq. (32)). -/
def masterSlack [Fintype V] (P : MILPInstance C V) (x : V → ℝ) (m : C) : ℝ :=
  P.b m - (P.A *ᵥ x) m

theorem masterSlack_def [Fintype V] (P : MILPInstance C V) (x : V → ℝ) (m : C) :
    P.masterSlack x m = P.b m - (P.A *ᵥ x) m := rfl

@[simp, grind =]
theorem masterSlack_apply [Fintype V] (P : MILPInstance C V) (x : V → ℝ) (m : C) :
    P.masterSlack x m = P.b m - (P.A *ᵥ x) m := rfl

/-- Decomposes $(A x)_i$ into the sum over $j \in V_k$ plus the sum over $j \notin V_k$. -/
theorem mulVec_eq_sum_filter_add_sum_filter_not [Fintype V] (A : Matrix C V ℝ)
    (Vk : Set V) (x : V → ℝ) (i : C) :
    (A *ᵥ x) i =
      by classical exact
        (∑ j ∈ Finset.univ.filter (· ∈ Vk), A i j * x j) +
        (∑ j ∈ Finset.univ.filter (· ∉ Vk), A i j * x j) := by
  classical
  change ∑ j : V, A i j * x j = _
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Vk) (fun j ↦ A i j * x j)).symm

/-- Algebraic identity connecting residual master capacity $\rho_{M_k}$ and master slack $s_{M_k}$:
$\rho_{M_k}(m) = \sum_{j \in V_k} A_{mj} x_j + s_{M_k}(m)$. -/
theorem residualMasterCapacity_eq_localSum_add_masterSlack [Fintype V]
    (P : MILPInstance C V) (Vk : Set V) (x : V → ℝ) (m : C) :
    P.residualMasterCapacity Vk x m =
      by classical exact
        (∑ j ∈ Finset.univ.filter (· ∈ Vk), P.A m j * x j) + P.masterSlack x m := by
  classical
  rw [residualMasterCapacity_def, masterSlack_def, mulVec_eq_sum_filter_add_sum_filter_not P.A Vk]
  ring

/-- For any feasible solution $x$ of a MILP instance `P` in $\le$-form, $0 \le s_{M_k}(m)$. -/
theorem masterSlack_nonneg_of_isFeasible [Fintype V] {P : MILPInstance C V}
    (hle : P.IsLeForm) {x : V → ℝ} (hfeas : P.IsFeasible x) (m : C) :
    0 ≤ P.masterSlack x m := by
  rw [masterSlack_def, sub_nonneg]
  exact (satisfiesRow_of_isLeForm_iff hle x m).mp (hfeas.1 m)

/-- Domain satisfaction of $\tilde{x} = (x_{-V_k}, \tilde{x}_{V_k})$ under preserved outside
metadata (`sections/method.tex`, Eq. (17)). -/
theorem satisfiesDomain_spliceVec {Pold Pnew : MILPInstance C V} {Vk : Set V}
    {x xTilde : V → ℝ}
    (hbounds_old : Pold.SatisfiesBounds x)
    (hint_old : Pold.SatisfiesIntegrality x)
    (hout_bounds : ∀ j ∉ Vk, Pnew.l j = Pold.l j ∧ Pnew.u j = Pold.u j)
    (hout_int : ∀ j ∉ Vk, j ∈ Pnew.intVars ↔ j ∈ Pold.intVars)
    (hdom_local : (∀ j ∈ Vk, Pnew.l j ≤ xTilde j ∧ xTilde j ≤ Pnew.u j) ∧
      (∀ j ∈ Vk, j ∈ Pnew.intVars → ∃ z : ℤ, xTilde j = (z : ℝ))) :
    Pnew.SatisfiesBounds (spliceVec Vk x xTilde) ∧
      Pnew.SatisfiesIntegrality (spliceVec Vk x xTilde) := by
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hjV : j ∈ Vk
    · rw [spliceVec_of_mem Vk x xTilde hjV]; exact hdom_local.1 j hjV
    · rw [spliceVec_of_notMem Vk x xTilde hjV, (hout_bounds j hjV).1, (hout_bounds j hjV).2]
      exact hbounds_old j
  · by_cases hjV : j ∈ Vk
    · rw [spliceVec_of_mem Vk x xTilde hjV]; exact hdom_local.2 j hjV hj
    · rw [spliceVec_of_notMem Vk x xTilde hjV]; exact hint_old j ((hout_int j hjV).mp hj)

/-- Evaluation of a local row $i \in C_k$ on $\tilde{x}$ when $V_k \cap B_k = \emptyset$ and row $i$
of $A^{\mathrm{new}}$ is supported on $V_k \cup B_k$ (`sections/method.tex`, Eq. (18)). -/
theorem mulVec_spliceVec_localRow [Fintype V] (Pnew : MILPInstance C V)
    {Vk Bk : Set V} (hdisj : Disjoint Vk Bk) (x xTilde : V → ℝ) {i : C}
    (hsupp : ∀ j, j ∉ Vk → j ∉ Bk → Pnew.A i j = 0) :
    (Pnew.A *ᵥ spliceVec Vk x xTilde) i =
      by classical exact
        (∑ j ∈ Finset.univ.filter (· ∈ Vk), Pnew.A i j * xTilde j) +
        (∑ j ∈ Finset.univ.filter (· ∈ Bk), Pnew.A i j * x j) := by
  classical
  rw [mulVec_eq_sum_filter_add_sum_filter_not Pnew.A Vk (spliceVec Vk x xTilde) i]
  have hlocal :
      ∑ j ∈ Finset.univ.filter (· ∈ Vk), Pnew.A i j * spliceVec Vk x xTilde j =
        ∑ j ∈ Finset.univ.filter (· ∈ Vk), Pnew.A i j * xTilde j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    rw [spliceVec_of_mem Vk x xTilde hj.2]
  have hout :
      ∑ j ∈ Finset.univ.filter (· ∉ Vk), Pnew.A i j * spliceVec Vk x xTilde j =
        ∑ j ∈ Finset.univ.filter (· ∈ Bk), Pnew.A i j * x j := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ∉ Vk)) (· ∈ Bk)]
    have hzero :
        ∑ j ∈ (Finset.univ.filter (· ∉ Vk)).filter (· ∉ Bk),
          Pnew.A i j * spliceVec Vk x xTilde j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hsupp j hj.1 hj.2, zero_mul]
    rw [hzero, add_zero]
    have hfilter :
        (Finset.univ.filter (· ∉ Vk)).filter (· ∈ Bk) = Finset.univ.filter (· ∈ Bk) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      exact fun hjB hjV ↦ Set.disjoint_left.mp hdisj hjV hjB
    rw [hfilter]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hjV : j ∉ Vk := fun h ↦ Set.disjoint_left.mp hdisj h hj.2
    rw [spliceVec_of_notMem Vk x xTilde hjV]
  rw [hlocal, hout]

/-- Evaluation of a master row $m \in M_k$ on $\tilde{x}$ when outside-variable coefficients are
preserved (`sections/method.tex`, Eq. (19)). -/
theorem mulVec_spliceVec_masterRow [Fintype V] (Pold Pnew : MILPInstance C V)
    (Vk : Set V) (x xTilde : V → ℝ) {m : C}
    (hmaster : ∀ j ∉ Vk, Pnew.A m j = Pold.A m j) :
    (Pnew.A *ᵥ spliceVec Vk x xTilde) m =
      by classical exact
        (∑ j ∈ Finset.univ.filter (· ∈ Vk), Pnew.A m j * xTilde j) +
        (∑ j ∈ Finset.univ.filter (· ∉ Vk), Pold.A m j * x j) := by
  classical
  rw [mulVec_eq_sum_filter_add_sum_filter_not Pnew.A Vk (spliceVec Vk x xTilde) m]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    rw [spliceVec_of_mem Vk x xTilde hj.2]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    rw [spliceVec_of_notMem Vk x xTilde hj.2, hmaster j hj.2]

/-- Evaluation of a remaining row $r \in R_k$ ($r \notin C_k \cup M_k$) on $\tilde{x}$ when row $r$
is unchanged and vanishes on $V_k$ (`sections/method.tex`, Eq. (20)). -/
theorem mulVec_spliceVec_remainingRow [Fintype V] (Pold Pnew : MILPInstance C V)
    (Vk : Set V) (x xTilde : V → ℝ) {r : C}
    (hrow : ∀ j, Pnew.A r j = Pold.A r j) (hzero : ∀ j ∈ Vk, Pold.A r j = 0) :
    (Pnew.A *ᵥ spliceVec Vk x xTilde) r = (Pold.A *ᵥ x) r := by
  change ∑ j : V, Pnew.A r j * spliceVec Vk x xTilde j = ∑ j : V, Pold.A r j * x j
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hrow j]
  by_cases hj : j ∈ Vk
  · rw [hzero j hj, zero_mul, zero_mul]
  · rw [spliceVec_of_notMem Vk x xTilde hj]

/-- **Feasible replacement under interface slack** (`sections/method.tex`, Proposition 2,
Eqs. (12)–(21)): if `Pold` and `Pnew` are in $\le$-form, $x$ is feasible for `Pold`, only block $k$
is replaced while outside metadata and remaining rows $R_k = C \setminus (C_k \cup M_k)$ are
preserved, and $\tilde{x}$ satisfies Eqs. (13)–(15), then $\tilde{x} = (x_{-V_k}, \tilde{x}_{V_k})$
is feasible for `Pnew`. -/
theorem feasible_replacement_of_interface_slack [Fintype V]
    {Pold Pnew : MILPInstance C V}
    (hle_old : Pold.IsLeForm) (hle_new : Pnew.IsLeForm)
    {x xTilde : V → ℝ} (hfeas : Pold.IsFeasible x)
    {Ck Mk : Set C} {Vk Bk : Set V} (hdisj_VB : Disjoint Vk Bk)
    (hout_bounds : ∀ j ∉ Vk, Pnew.l j = Pold.l j ∧ Pnew.u j = Pold.u j)
    (hout_int : ∀ j ∉ Vk, j ∈ Pnew.intVars ↔ j ∈ Pold.intVars)
    (hlocal_supp : ∀ i ∈ Ck, ∀ j, j ∉ Vk → j ∉ Bk → Pnew.A i j = 0)
    (hmaster_preserve : ∀ m ∈ Mk, Pnew.b m = Pold.b m ∧ ∀ j ∉ Vk, Pnew.A m j = Pold.A m j)
    (hrem_preserve : ∀ r, r ∉ Ck → r ∉ Mk →
      Pnew.b r = Pold.b r ∧ (∀ j, Pnew.A r j = Pold.A r j) ∧ (∀ j ∈ Vk, Pold.A r j = 0))
    (hdom_local : (∀ j ∈ Vk, Pnew.l j ≤ xTilde j ∧ xTilde j ≤ Pnew.u j) ∧
      (∀ j ∈ Vk, j ∈ Pnew.intVars → ∃ z : ℤ, xTilde j = (z : ℝ)))
    (hlocal_cond : ∀ i ∈ Ck,
      by classical exact
        (∑ j ∈ Finset.univ.filter (· ∈ Vk), Pnew.A i j * xTilde j) +
        (∑ j ∈ Finset.univ.filter (· ∈ Bk), Pnew.A i j * x j) ≤ Pnew.b i)
    (hmaster_cond : ∀ m ∈ Mk,
      by classical exact
        (∑ j ∈ Finset.univ.filter (· ∈ Vk), Pnew.A m j * xTilde j) ≤
          Pold.residualMasterCapacity Vk x m) :
    Pnew.IsFeasible (spliceVec Vk x xTilde) := by
  classical
  have hdom := satisfiesDomain_spliceVec hfeas.2.1 hfeas.2.2 hout_bounds hout_int hdom_local
  refine ⟨fun i ↦ (satisfiesRow_of_isLeForm_iff hle_new _ i).mpr ?_, hdom.1, hdom.2⟩
  by_cases hiC : i ∈ Ck
  · rw [mulVec_spliceVec_localRow Pnew hdisj_VB x xTilde (hlocal_supp i hiC)]
    exact hlocal_cond i hiC
  · by_cases hiM : i ∈ Mk
    · rw [mulVec_spliceVec_masterRow Pold Pnew Vk x xTilde (hmaster_preserve i hiM).2,
        (hmaster_preserve i hiM).1]
      have hcap := hmaster_cond i hiM
      rw [residualMasterCapacity_def] at hcap
      linarith
    · rcases hrem_preserve i hiC hiM with ⟨hb, hA, hzero⟩
      rw [mulVec_spliceVec_remainingRow Pold Pnew Vk x xTilde hA hzero, hb]
      exact (satisfiesRow_of_isLeForm_iff hle_old x i).mp (hfeas.1 i)

/-- **Appendix B.3 equivalent master-slack formulation of Proposition 2**
(`sections/appendix.tex`, Section B.3, Eqs. (31)–(35)). -/
theorem feasible_replacement_of_master_slack [Fintype V]
    {Pold Pnew : MILPInstance C V}
    (hle_old : Pold.IsLeForm) (hle_new : Pnew.IsLeForm)
    {x xTilde : V → ℝ} (hfeas : Pold.IsFeasible x)
    {Ck Mk : Set C} {Vk Bk : Set V} (hdisj_VB : Disjoint Vk Bk)
    (hout_bounds : ∀ j ∉ Vk, Pnew.l j = Pold.l j ∧ Pnew.u j = Pold.u j)
    (hout_int : ∀ j ∉ Vk, j ∈ Pnew.intVars ↔ j ∈ Pold.intVars)
    (hlocal_supp : ∀ i ∈ Ck, ∀ j, j ∉ Vk → j ∉ Bk → Pnew.A i j = 0)
    (hmaster_preserve : ∀ m ∈ Mk, Pnew.b m = Pold.b m ∧ ∀ j ∉ Vk, Pnew.A m j = Pold.A m j)
    (hrem_preserve : ∀ r, r ∉ Ck → r ∉ Mk →
      Pnew.b r = Pold.b r ∧ (∀ j, Pnew.A r j = Pold.A r j) ∧ (∀ j ∈ Vk, Pold.A r j = 0))
    (hdom_local : (∀ j ∈ Vk, Pnew.l j ≤ xTilde j ∧ xTilde j ≤ Pnew.u j) ∧
      (∀ j ∈ Vk, j ∈ Pnew.intVars → ∃ z : ℤ, xTilde j = (z : ℝ)))
    (hlocal_cond : ∀ i ∈ Ck,
      by classical exact
        (∑ j ∈ Finset.univ.filter (· ∈ Vk), Pnew.A i j * xTilde j) +
        (∑ j ∈ Finset.univ.filter (· ∈ Bk), Pnew.A i j * x j) ≤ Pnew.b i)
    (hmaster_slack_cond : ∀ m ∈ Mk,
      by classical exact
        (∑ j ∈ Finset.univ.filter (· ∈ Vk), Pnew.A m j * xTilde j) ≤
          (∑ j ∈ Finset.univ.filter (· ∈ Vk), Pold.A m j * x j) + Pold.masterSlack x m) :
    Pnew.IsFeasible (spliceVec Vk x xTilde) := by
  refine feasible_replacement_of_interface_slack hle_old hle_new hfeas hdisj_VB
    hout_bounds hout_int hlocal_supp hmaster_preserve hrem_preserve hdom_local hlocal_cond ?_
  intro m hm
  rw [residualMasterCapacity_eq_localSum_add_masterSlack]
  exact hmaster_slack_cond m hm

/-- **End-to-end pipeline feasibility theorem**: when `Pold` satisfies interface separation and
block $k$ is replaced via `Pold.replaceBlockSlices`, all structural hypotheses of Proposition 2
hold automatically by Proposition 1, so conditions (13)–(15) guarantee feasibility of
`spliceVec Vk x xTilde`. -/
theorem isFeasible_replaceBlockSlices_of_interface_slack {β : Type*} [Fintype V]
    {Pold : MILPInstance C V} (hle_old : Pold.IsLeForm)
    {M : Set C} {B : Set V} {βC : C → β} {βV : V → β}
    (hsep : Pold.HasInterfaceSeparation M B βC βV) (k : β)
    (ACV : Matrix (residualBlockConstraints M βC k) (residualBlockVars B βV k) ℝ)
    (AMV : Matrix (Pold.localMasterInterface M (residualBlockVars B βV k))
      (residualBlockVars B βV k) ℝ)
    (ACB : Matrix (residualBlockConstraints M βC k)
      (Pold.localBoundaryInterface B (residualBlockConstraints M βC k)) ℝ)
    (bLocal : residualBlockConstraints M βC k → ℝ)
    (cLocal : residualBlockVars B βV k → ℝ)
    {x xTilde : V → ℝ} (hfeas : Pold.IsFeasible x)
    (hdom_local :
      (∀ j ∈ residualBlockVars B βV k, Pold.l j ≤ xTilde j ∧ xTilde j ≤ Pold.u j) ∧
      (∀ j ∈ residualBlockVars B βV k, j ∈ Pold.intVars → ∃ z : ℤ, xTilde j = (z : ℝ)))
    (hlocal_cond : ∀ i ∈ residualBlockConstraints M βC k,
      by classical exact
        (∑ j ∈ Finset.univ.filter (· ∈ residualBlockVars B βV k),
          (Pold.replaceBlockSlices (residualBlockConstraints M βC k) (residualBlockVars B βV k)
            (Pold.localMasterInterface M (residualBlockVars B βV k))
            (Pold.localBoundaryInterface B (residualBlockConstraints M βC k))
            ACV AMV ACB bLocal cLocal).A i j * xTilde j) +
        (∑ j ∈ Finset.univ.filter
            (· ∈ Pold.localBoundaryInterface B (residualBlockConstraints M βC k)),
          (Pold.replaceBlockSlices (residualBlockConstraints M βC k) (residualBlockVars B βV k)
            (Pold.localMasterInterface M (residualBlockVars B βV k))
            (Pold.localBoundaryInterface B (residualBlockConstraints M βC k))
            ACV AMV ACB bLocal cLocal).A i j * x j) ≤
        (Pold.replaceBlockSlices (residualBlockConstraints M βC k) (residualBlockVars B βV k)
          (Pold.localMasterInterface M (residualBlockVars B βV k))
          (Pold.localBoundaryInterface B (residualBlockConstraints M βC k))
          ACV AMV ACB bLocal cLocal).b i)
    (hmaster_cond : ∀ m ∈ Pold.localMasterInterface M (residualBlockVars B βV k),
      by classical exact
        (∑ j ∈ Finset.univ.filter (· ∈ residualBlockVars B βV k),
          (Pold.replaceBlockSlices (residualBlockConstraints M βC k) (residualBlockVars B βV k)
            (Pold.localMasterInterface M (residualBlockVars B βV k))
            (Pold.localBoundaryInterface B (residualBlockConstraints M βC k))
            ACV AMV ACB bLocal cLocal).A m j * xTilde j) ≤
          Pold.residualMasterCapacity (residualBlockVars B βV k) x m) :
    (Pold.replaceBlockSlices (residualBlockConstraints M βC k) (residualBlockVars B βV k)
      (Pold.localMasterInterface M (residualBlockVars B βV k))
      (Pold.localBoundaryInterface B (residualBlockConstraints M βC k))
      ACV AMV ACB bLocal cLocal).IsFeasible
        (spliceVec (residualBlockVars B βV k) x xTilde) := by
  let Ck := residualBlockConstraints M βC k
  let Vk := residualBlockVars B βV k
  let Mk := Pold.localMasterInterface M Vk
  let Bk := Pold.localBoundaryInterface B Ck
  have hdisj_CM : Disjoint Ck Mk :=
    Pold.disjoint_residualBlockConstraints_localMasterInterface M Vk βC k
  have hdisj_VB : Disjoint Vk Bk :=
    Pold.disjoint_residualBlockVars_localBoundaryInterface B Ck βV k
  refine feasible_replacement_of_interface_slack hle_old
    (Pold.isLeForm_replaceBlockSlices Ck Vk Mk Bk ACV AMV ACB bLocal cLocal hle_old)
    hfeas hdisj_VB (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ Iff.rfl)
    (fun i hi j hjV hjB ↦
      Pold.replaceBlockSlices_A_local_outside Ck Vk Mk Bk ACV AMV ACB bLocal cLocal hi hjV hjB)
    (fun m hm ↦ by
      have hmC : m ∉ Ck := Set.disjoint_right.mp hdisj_CM hm
      exact ⟨Pold.replaceBlockSlices_b_of_notMem Ck Vk Mk Bk ACV AMV ACB bLocal cLocal hmC,
        fun j hjV ↦ Pold.replaceBlockSlices_A_master_outside Ck Vk Mk Bk ACV AMV ACB bLocal cLocal
          hmC hm hjV⟩)
    (fun r hrC hrM ↦
      ⟨Pold.replaceBlockSlices_b_of_notMem Ck Vk Mk Bk ACV AMV ACB bLocal cLocal hrC,
       fun j ↦ Pold.replaceBlockSlices_A_remaining Ck Vk Mk Bk ACV AMV ACB bLocal cLocal hrC hrM j,
       fun j hjV ↦ outsideRow_localCol_eq_zero hsep k hrC hrM hjV⟩)
    hdom_local hlocal_cond hmaster_cond

end MILPInstance

end FeasibleReplacement

/-! ### 5. Concrete Benchmark Witnesses on `Fin 2` -/

/-- Concrete $2 \times 2$ benchmark MILP instance for decomposition and replacement verification:
row `0` is a local constraint on variable `0` ($A_{0,0} = 1, A_{0,1} = 0$) and row `1` is a
coupling constraint on variables `0` and `1` ($A_{1,0} = 1, A_{1,1} = 1$). -/
def decompBenchmarkMILP : MILPInstance (Fin 2) (Fin 2) where
  A := !![1, 0; 1, 1]
  b := ![1, 2]
  sense := fun _ ↦ ConstraintSense.le
  c := ![1, 1]
  l := ![0, 0]
  u := ![1, 1]
  intVars := Set.univ

/-- Concrete verification of cross-block promotion, interface separation, block-local interfaces,
and feasible replacement on `decompBenchmarkMILP`:
- starting from $M_0 = \emptyset$, $B_0 = \emptyset$ under identity block labels
  $\beta_C = \beta_V = \mathrm{id}$, the unique violated cross-block edge is $(1, 0)$;
- at $(M_1, B_1) = (\{1\}, \emptyset)$, `decompBenchmarkMILP` satisfies `HasInterfaceSeparation`,
  with block-local master interface $M_0 = \{1\}$ and block-local boundary interface
  $B_0 = \emptyset$;
- splicing $\tilde{x}_0 = 1$ with $x_1 = 0$ produces a feasible solution `![1, 0]` of
  `decompBenchmarkMILP` with nonnegative master slack. -/
theorem decompBenchmarkMILP_verification :
    decompBenchmarkMILP.violatedEdges ∅ ∅ id id = {(1, 0)} ∧
    (∃ t ≤ 4,
      decompBenchmarkMILP.HasInterfaceSeparation
        ((decompBenchmarkMILP.promoteIter id id ∅ ∅ (fun _ ↦ id) (fun _ ↦ id) t).1 : Set (Fin 2))
        ((decompBenchmarkMILP.promoteIter id id ∅ ∅ (fun _ ↦ id) (fun _ ↦ id) t).2 : Set (Fin 2))
        id id) ∧
    decompBenchmarkMILP.HasInterfaceSeparation ({1} : Set (Fin 2)) (∅ : Set (Fin 2)) id id ∧
    decompBenchmarkMILP.localMasterFinset {1} {0} = {1} ∧
    decompBenchmarkMILP.localBoundaryFinset ∅ {0} = ∅ ∧
    decompBenchmarkMILP.IsFeasible (spliceVec ({0} : Set (Fin 2)) ![0, 0] ![1, 0]) ∧
    0 ≤ decompBenchmarkMILP.masterSlack (spliceVec ({0} : Set (Fin 2)) ![0, 0] ![1, 0]) 1 := by
  have hviol : decompBenchmarkMILP.violatedEdges ∅ ∅ id id = {(1, 0)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [decompBenchmarkMILP]
  have hterm :
      ∃ t ≤ 4,
        decompBenchmarkMILP.HasInterfaceSeparation
          ((decompBenchmarkMILP.promoteIter id id ∅ ∅ (fun _ ↦ id) (fun _ ↦ id) t).1 : Set (Fin 2))
          ((decompBenchmarkMILP.promoteIter id id ∅ ∅ (fun _ ↦ id) (fun _ ↦ id) t).2 : Set (Fin 2))
          id id :=
    decompBenchmarkMILP.exists_hasInterfaceSeparation_promoteIter id id ∅ ∅
      (fun _ ↦ id) (fun _ ↦ id)
  have hsep :
      decompBenchmarkMILP.HasInterfaceSeparation ({1} : Set (Fin 2)) (∅ : Set (Fin 2)) id id := by
    intro c v hA hβ
    fin_cases c <;> fin_cases v <;> simp_all [decompBenchmarkMILP]
  have hM0 : decompBenchmarkMILP.localMasterFinset {1} {0} = {1} := by
    ext m
    fin_cases m <;> simp [decompBenchmarkMILP]
  have hB0 : decompBenchmarkMILP.localBoundaryFinset ∅ {0} = ∅ := by
    ext b
    simp
  have hle : decompBenchmarkMILP.IsLeForm := fun _ ↦ rfl
  have hfeas_splice :
      decompBenchmarkMILP.IsFeasible (spliceVec ({0} : Set (Fin 2)) ![0, 0] ![1, 0]) := by
    rw [MILPInstance.isFeasible_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j _ ↦ ?_⟩
    · fin_cases i <;>
        simp [MILPInstance.satisfiesRow_iff, decompBenchmarkMILP, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    · fin_cases j <;> simp [decompBenchmarkMILP]
    · fin_cases j
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
  have hslack :
      0 ≤ decompBenchmarkMILP.masterSlack (spliceVec ({0} : Set (Fin 2)) ![0, 0] ![1, 0]) 1 :=
    MILPInstance.masterSlack_nonneg_of_isFeasible hle hfeas_splice 1
  exact ⟨hviol, hterm, hsep, hM0, hB0, hfeas_splice, hslack⟩

end Papers.arxiv_2607_06532
