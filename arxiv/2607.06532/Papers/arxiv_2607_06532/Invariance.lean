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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2607_06532.Decomposition

/-!
# Structural Properties, Permutation Invariance, and Generation Evaluation Metrics

This module formalizes the row-column permutation invariance of the MILP bipartite graph,
Proposition 3 (permutation invariance of interface detection, residual decomposition, cross-block
promotion, and block-unit extraction under equivariant grouping), the compatible replacement budget,
the graph-statistical similarity metric, and a joint end-to-end verification of the GraphBU
pipeline from *GraphBU: MILP Instance Generation with Graph-Native Block Units*
(`arXiv:2607.06532v1`):

1. **Row-column permutations of MILP instances and induced bipartite graph isomorphism**:
   reindexing a MILP instance along constraint and variable permutations
   $\phi_C : C \simeq C'$ and $\phi_V : V \simeq V'$ (`MILPInstance.reindex`), permutation
   equivalence (`MILPInstance.IsPermEquivalent`), invariance of linear objective evaluation and
   feasibility (`MILPInstance.objective_reindex`, `MILPInstance.isFeasible_reindex_iff`), and the
   induced bipartite graph isomorphism $G \simeq_g G'$ (`MILPInstance.bipartiteGraphIso`).
2. **Equivariant grouping and permutation invariance**:
   equivariance of grouping labels $g_C, g_V$ up to group-label renaming $\rho_C, \rho_V$
   (`IsEquivariantGrouping`), preservation of neighbor distributions $p_c(r)$ and $q_v(r)$
   (`constraintNeighborProb_reindex`, `variableNeighborProb_reindex`), exact invariance of span,
   normalized entropy, degree, and lexicographic scores (`constraintSpan_reindex`,
   `constraintEnt_reindex`, `constraintDeg_reindex`, `constraintScore_reindex`, and symmetric
   variable-side theorems), equivariance of initial score-based interface selection
   (`selectMasterByScore_reindex`, `selectBoundaryByScore_reindex`), residual graph isomorphism
   $G'_{\mathrm{res}} \simeq_g G_{\mathrm{res}}$ (`residualGraphIso`), commutation of cross-block
   violated edges and iterative score-based promotion (`violatedEdgeSet_reindex`,
   `violatedEdges_reindex`, `promoteStepM_reindex`, `promoteStepB_reindex`,
   `promoteIter_reindex`, `hasInterfaceSeparation_reindex_iff`), equivariance of block-local
   interfaces and block-unit extraction (`localMasterInterface_reindex`,
   `localBoundaryInterface_reindex`, `extractBlockUnit_reindex`), and the combined permutation
   invariance theorem (`permutation_invariance`).
3. **Compatible replacement budget and graph-statistical similarity**:
   the replacement budget $q = \lfloor \eta |\mathcal{T}| \rfloor$ (`replacementBudget`) and the
   normalized graph-statistical similarity metric
   $\mathrm{Similarity} = |\mathcal{Z}|^{-1} \sum_{z \in \mathcal{Z}} (1 - d_z)$
   (`graphStatSimilarity`), together with unit-interval bounds, monotonicity, and characterization
   of exact agreement ($\mathrm{Similarity} = 1 \iff \forall z \in \mathcal{Z},\, d_z = 0$).
4. **Joint pipeline verification**:
   a unified verification theorem (`joint_graphbu_pipeline_verification`) on a concrete $2 \times 2$
   coupled MILP instance and a nontrivial row-column swap permutation exercising interface
   separation, feasible block-unit replacement under interface slack, and permutation invariance.

## Main declarations

- `Papers.arxiv_2607_06532.MILPInstance.reindex`, `MILPInstance.IsPermEquivalent`,
  `MILPInstance.objective_reindex`, `MILPInstance.isFeasible_reindex_iff`,
  `MILPInstance.bipartiteGraphIso`
- `Papers.arxiv_2607_06532.IsEquivariantGrouping`,
  `MILPInstance.constraintNeighborProb_reindex`, `MILPInstance.variableNeighborProb_reindex`,
  `MILPInstance.constraintScore_reindex`, `MILPInstance.variableScore_reindex`,
  `MILPInstance.selectMasterByScore`, `MILPInstance.selectBoundaryByScore`,
  `MILPInstance.residualGraphIso`
- `MILPInstance.violatedEdgeSet_reindex`, `MILPInstance.violatedEdges_reindex`,
  `MILPInstance.promoteStepM_reindex`, `MILPInstance.promoteStepB_reindex`,
  `MILPInstance.promoteIter_reindex`, `MILPInstance.hasInterfaceSeparation_reindex_iff`
- `MILPInstance.localMasterInterface_reindex`, `MILPInstance.localBoundaryInterface_reindex`,
  `MILPInstance.extractBlockUnit_reindex`, `MILPInstance.permutation_invariance`
- `Papers.arxiv_2607_06532.replacementBudget`, `Papers.arxiv_2607_06532.graphStatSimilarity`,
  `Papers.arxiv_2607_06532.graphStatSimilarity_mem_Icc`,
  `Papers.arxiv_2607_06532.graphStatSimilarity_eq_one_iff`,
  `Papers.arxiv_2607_06532.joint_graphbu_pipeline_verification`

## Source correspondence

- Section 3.2 (`sections/preliminaries.tex`, line 21):
  `MILPInstance.reindex`, `MILPInstance.bipartiteGraphIso`.
- Section 4.4 (`sections/method.tex`, line 132):
  `replacementBudget`, `replacementBudget_le_card`.
- Section 4.5 (`sections/method.tex`, lines 264–311, Proposition 3, Eqs. (20)–(23)):
  `IsEquivariantGrouping`, `constraintNeighborProb_reindex`, `constraintScore_reindex`,
  `variableScore_reindex`, `residualGraphIso`, `promoteStepM_reindex`, `promoteStepB_reindex`,
  `promoteIter_reindex`, `extractBlockUnit_reindex`, `permutation_invariance`.
- Section 5.1 (`sections/experiments.tex`, lines 58–62, Eq. (20)):
  `graphStatSimilarity`, `graphStatSimilarity_mem_Icc`, `graphStatSimilarity_eq_one_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06532

open Matrix

namespace MILPInstance

variable {C V C' V' C'' V'' β β' RC RC' RV RV' : Type*}

/-! ### 1. Row-Column Permutations of MILP Instances and Bipartite Graph Isomorphism -/

/-- Reindexes a MILP instance `P` along a row (constraint) permutation $\phi_C : C \simeq C'$ and
a column (variable) permutation $\phi_V : V \simeq V'$. -/
def reindex (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V) : MILPInstance C' V' where
  A := fun i' j' ↦ P.A (φC.symm i') (φV.symm j')
  b := fun i' ↦ P.b (φC.symm i')
  sense := fun i' ↦ P.sense (φC.symm i')
  c := fun j' ↦ P.c (φV.symm j')
  l := fun j' ↦ P.l (φV.symm j')
  u := fun j' ↦ P.u (φV.symm j')
  intVars := φV '' P.intVars

@[simp, grind =]
theorem reindex_A_apply (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V) (i : C) (j : V) :
    (P.reindex φC φV).A (φC i) (φV j) = P.A i j := by
  simp [reindex]

@[simp, grind =]
theorem reindex_b_apply (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V) (i : C) :
    (P.reindex φC φV).b (φC i) = P.b i := by
  simp [reindex]

@[simp, grind =]
theorem reindex_sense_apply (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V) (i : C) :
    (P.reindex φC φV).sense (φC i) = P.sense i := by
  simp [reindex]

@[simp, grind =]
theorem reindex_c_apply (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V) (j : V) :
    (P.reindex φC φV).c (φV j) = P.c j := by
  simp [reindex]

@[simp, grind =]
theorem reindex_l_apply (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V) (j : V) :
    (P.reindex φC φV).l (φV j) = P.l j := by
  simp [reindex]

@[simp, grind =]
theorem reindex_u_apply (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V) (j : V) :
    (P.reindex φC φV).u (φV j) = P.u j := by
  simp [reindex]

theorem reindex_intVars (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V) :
    (P.reindex φC φV).intVars = φV '' P.intVars := rfl

@[simp, grind =]
theorem mem_reindex_intVars_iff (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V) (j : V) :
    φV j ∈ (P.reindex φC φV).intVars ↔ j ∈ P.intVars := by
  simp [reindex_intVars]

@[simp, grind =]
theorem reindex_refl (P : MILPInstance C V) :
    P.reindex (Equiv.refl C) (Equiv.refl V) = P := by
  ext <;> simp [reindex]

@[simp, grind =]
theorem reindex_symm (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V) :
    (P.reindex φC φV).reindex φC.symm φV.symm = P := by
  ext i j
  · simp [reindex]
  · simp [reindex]
  · simp [reindex]
  · simp [reindex]
  · simp [reindex]
  · simp [reindex]
  · simp [reindex, Set.image_image]

theorem reindex_trans (φC : C ≃ C') (φV : V ≃ V') (ψC : C' ≃ C'') (ψV : V' ≃ V'')
    (P : MILPInstance C V) :
    (P.reindex φC φV).reindex ψC ψV = P.reindex (φC.trans ψC) (φV.trans ψV) := by
  ext <;> simp [reindex, Set.image_image]

/-- Two MILP instances are permutation-equivalent if one is obtained from the other by permuting
constraint rows and variable columns. -/
def IsPermEquivalent (P : MILPInstance C V) (P' : MILPInstance C' V') : Prop :=
  ∃ (φC : C ≃ C') (φV : V ≃ V'), P' = P.reindex φC φV

theorem isPermEquivalent_def (P : MILPInstance C V) (P' : MILPInstance C' V') :
    P.IsPermEquivalent P' = (∃ (φC : C ≃ C') (φV : V ≃ V'), P' = P.reindex φC φV) := rfl

@[simp, grind =]
theorem isPermEquivalent_iff (P : MILPInstance C V) (P' : MILPInstance C' V') :
    P.IsPermEquivalent P' ↔ ∃ (φC : C ≃ C') (φV : V ≃ V'), P' = P.reindex φC φV := Iff.rfl

theorem IsPermEquivalent.refl (P : MILPInstance C V) : P.IsPermEquivalent P :=
  ⟨Equiv.refl C, Equiv.refl V, P.reindex_refl.symm⟩

theorem IsPermEquivalent.symm {P : MILPInstance C V} {P' : MILPInstance C' V'}
    (h : P.IsPermEquivalent P') : P'.IsPermEquivalent P := by
  rcases h with ⟨φC, φV, rfl⟩
  exact ⟨φC.symm, φV.symm, (P.reindex_symm φC φV).symm⟩

theorem IsPermEquivalent.trans {P : MILPInstance C V} {P' : MILPInstance C' V'}
    {P'' : MILPInstance C'' V''}
    (h₁ : P.IsPermEquivalent P') (h₂ : P'.IsPermEquivalent P'') :
    P.IsPermEquivalent P'' := by
  rcases h₁ with ⟨φC, φV, rfl⟩
  rcases h₂ with ⟨ψC, ψV, rfl⟩
  exact ⟨φC.trans ψC, φV.trans ψV, P.reindex_trans φC φV ψC ψV⟩

/-- Linear objective evaluation is invariant under row-column permutations. -/
theorem objective_reindex [Fintype V] [Fintype V'] (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (x : V → ℝ) :
    (P.reindex φC φV).objective (x ∘ φV.symm) = P.objective x := by
  change ∑ j' : V', (P.reindex φC φV).c j' * x (φV.symm j') = ∑ j : V, P.c j * x j
  rw [← φV.sum_comp]
  simp

/-- Matrix-vector product $(A' x')_{\phi_C(i)} = (A x)_i$ under row-column permutations. -/
@[simp, grind =]
theorem mulVec_reindex_apply [Fintype V] [Fintype V'] (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (x : V → ℝ) (i : C) :
    ((P.reindex φC φV).A *ᵥ (x ∘ φV.symm)) (φC i) = (P.A *ᵥ x) i := by
  change ∑ j' : V', (P.reindex φC φV).A (φC i) j' * x (φV.symm j') = ∑ j : V, P.A i j * x j
  rw [← φV.sum_comp]
  simp

/-- Constraint row satisfaction is preserved by row-column permutations. -/
theorem satisfiesRow_reindex_iff [Fintype V] [Fintype V'] (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (x : V → ℝ) (i : C) :
    (P.reindex φC φV).SatisfiesRow (x ∘ φV.symm) (φC i) ↔ P.SatisfiesRow x i := by
  simp

/-- Variable box-bound satisfaction is preserved by row-column permutations. -/
theorem satisfiesBounds_reindex_iff (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (x : V → ℝ) :
    (P.reindex φC φV).SatisfiesBounds (x ∘ φV.symm) ↔ P.SatisfiesBounds x := by
  simp only [satisfiesBounds_iff]
  exact ⟨fun h j ↦ by simpa using h (φV j),
    fun h j' ↦ by obtain ⟨j, rfl⟩ := φV.surjective j'; simpa using h j⟩

/-- Variable integrality satisfaction is preserved by row-column permutations. -/
theorem satisfiesIntegrality_reindex_iff (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (x : V → ℝ) :
    (P.reindex φC φV).SatisfiesIntegrality (x ∘ φV.symm) ↔ P.SatisfiesIntegrality x := by
  simp only [satisfiesIntegrality_iff]
  exact ⟨fun h j hj ↦ by simpa using h (φV j) ((P.mem_reindex_intVars_iff φC φV j).mpr hj),
    fun h j' hj' ↦ by
      obtain ⟨j, rfl⟩ := φV.surjective j'
      simpa using h j ((P.mem_reindex_intVars_iff φC φV j).mp hj')⟩

/-- MILP feasibility is preserved by row-column permutations. -/
theorem isFeasible_reindex_iff [Fintype V] [Fintype V'] (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (x : V → ℝ) :
    (P.reindex φC φV).IsFeasible (x ∘ φV.symm) ↔ P.IsFeasible x := by
  rw [isFeasible_iff, isFeasible_iff, satisfiesBounds_reindex_iff,
    satisfiesIntegrality_reindex_iff]
  refine and_congr_left' ⟨fun h i ↦ (P.satisfiesRow_reindex_iff φC φV x i).mp (h (φC i)),
    fun h i' ↦ by
      obtain ⟨i, rfl⟩ := φC.surjective i'
      exact (P.satisfiesRow_reindex_iff φC φV x i).mpr (h i)⟩

/-- $\le$-normal form is preserved by row-column permutations. -/
theorem isLeForm_reindex_iff (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V) :
    (P.reindex φC φV).IsLeForm ↔ P.IsLeForm := by
  simp only [isLeForm_iff]
  exact ⟨fun h i ↦ by simpa using h (φC i),
    fun h i' ↦ by obtain ⟨i, rfl⟩ := φC.surjective i'; simpa using h i⟩

/-- Graph isomorphism $\phi = (\phi_C, \phi_V) : G \simeq_g G'$ between the bipartite graphs of
`P` and `P.reindex φC φV`. -/
def bipartiteGraphIso (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V) :
    P.bipartiteGraph ≃g (P.reindex φC φV).bipartiteGraph where
  toEquiv := Equiv.sumCongr φC φV
  map_rel_iff' := by
    intro u v
    cases u <;> cases v <;> simp

@[simp, grind =]
theorem bipartiteGraphIso_apply_inl (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V) (i : C) :
    P.bipartiteGraphIso φC φV (Sum.inl i) = Sum.inl (φC i) := rfl

@[simp, grind =]
theorem bipartiteGraphIso_apply_inr (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V) (j : V) :
    P.bipartiteGraphIso φC φV (Sum.inr j) = Sum.inr (φV j) := rfl

end MILPInstance

/-! ### 2. Equivariant Grouping and Permutation Invariance -/

/-- Equivariance of constraint and variable grouping labels $(g_C, g_V)$ and $(g'_C, g'_V)$
with respect to row-column permutations $(\phi_C, \phi_V)$ up to group-label renamings
$(\rho_C, \rho_V)$:
$$g'_C(\phi_C(c)) = \rho_C(g_C(c)), \qquad g'_V(\phi_V(v)) = \rho_V(g_V(v)).$$ -/
def IsEquivariantGrouping {C V C' V' RC RC' RV RV' : Type*}
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (ρV : RV ≃ RV')
    (gC : C → RC) (gV : V → RV) (gC' : C' → RC') (gV' : V' → RV') : Prop :=
  (∀ c : C, gC' (φC c) = ρC (gC c)) ∧ (∀ v : V, gV' (φV v) = ρV (gV v))

theorem isEquivariantGrouping_def {C V C' V' RC RC' RV RV' : Type*}
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (ρV : RV ≃ RV')
    (gC : C → RC) (gV : V → RV) (gC' : C' → RC') (gV' : V' → RV') :
    IsEquivariantGrouping φC φV ρC ρV gC gV gC' gV' =
      ((∀ c : C, gC' (φC c) = ρC (gC c)) ∧ (∀ v : V, gV' (φV v) = ρV (gV v))) := rfl

@[simp, grind =]
theorem isEquivariantGrouping_iff {C V C' V' RC RC' RV RV' : Type*}
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (ρV : RV ≃ RV')
    (gC : C → RC) (gV : V → RV) (gC' : C' → RC') (gV' : V' → RV') :
    IsEquivariantGrouping φC φV ρC ρV gC gV gC' gV' ↔
      (∀ c : C, gC' (φC c) = ρC (gC c)) ∧ (∀ v : V, gV' (φV v) = ρV (gV v)) := Iff.rfl

namespace MILPInstance

variable {C V C' V' β β' RC RC' RV RV' : Type*}

/-! #### Step 1: Neighbor Distribution Preservation Up to Group-Label Renaming -/

/-- Under `reindex φC φV`, the variable neighborhood of $\phi_C(c)$ is $\phi_V(N(c))$. -/
theorem constraintNeighbors_reindex [Fintype V] [Fintype V'] (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (c : C) :
    (P.reindex φC φV).constraintNeighbors (φC c) =
      (P.constraintNeighbors c).map φV.toEmbedding := by
  ext v'
  obtain ⟨v, rfl⟩ := φV.surjective v'
  simp

/-- Under `reindex φC φV`, the constraint neighborhood of $\phi_V(v)$ is $\phi_C(N(v))$. -/
theorem variableNeighbors_reindex [Fintype C] [Fintype C'] (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (v : V) :
    (P.reindex φC φV).variableNeighbors (φV v) =
      (P.variableNeighbors v).map φC.toEmbedding := by
  ext c'
  obtain ⟨c, rfl⟩ := φC.surjective c'
  simp

/-- Under equivariant variable grouping, the group-restricted neighbors of $\phi_C(c)$ in group
$\rho_V(r)$ are the $\phi_V$-image of the group-restricted neighbors of $c$ in group $r$. -/
theorem constraintGroupNeighbors_reindex [Fintype V] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρV : RV ≃ RV') (P : MILPInstance C V)
    {gV : V → RV} {gV' : V' → RV'} (hgV : ∀ v : V, gV' (φV v) = ρV (gV v))
    (c : C) (r : RV) :
    (P.reindex φC φV).constraintGroupNeighbors gV' (φC c) (ρV r) =
      (P.constraintGroupNeighbors gV c r).map φV.toEmbedding := by
  ext v'
  obtain ⟨v, rfl⟩ := φV.surjective v'
  simp [hgV v, ρV.injective.eq_iff]

/-- Under equivariant constraint grouping, the group-restricted neighbors of $\phi_V(v)$ in group
$\rho_C(r)$ are the $\phi_C$-image of the group-restricted neighbors of $v$ in group $r$. -/
theorem variableGroupNeighbors_reindex [Fintype C] [Fintype C']
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (P : MILPInstance C V)
    {gC : C → RC} {gC' : C' → RC'} (hgC : ∀ c : C, gC' (φC c) = ρC (gC c))
    (v : V) (r : RC) :
    (P.reindex φC φV).variableGroupNeighbors gC' (φV v) (ρC r) =
      (P.variableGroupNeighbors gC v r).map φC.toEmbedding := by
  ext c'
  obtain ⟨c, rfl⟩ := φC.surjective c'
  simp [hgC c, ρC.injective.eq_iff]

/-- Constraint degree is invariant under row-column permutations:
$\mathrm{deg}'(\phi_C(c)) = \mathrm{deg}(c)$. -/
@[simp, grind =]
theorem constraintDeg_reindex [Fintype V] [Fintype V'] (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (c : C) :
    (P.reindex φC φV).constraintDeg (φC c) = P.constraintDeg c := by
  simp [constraintDeg_def, constraintNeighbors_reindex]

/-- Variable degree is invariant under row-column permutations:
$\mathrm{deg}'(\phi_V(v)) = \mathrm{deg}(v)$. -/
@[simp, grind =]
theorem variableDeg_reindex [Fintype C] [Fintype C'] (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (v : V) :
    (P.reindex φC φV).variableDeg (φV v) = P.variableDeg v := by
  simp [variableDeg_def, variableNeighbors_reindex]

/-- Under equivariant variable grouping, the constraint neighbor distribution is preserved up to
group-label renaming: $p'_{\phi_C(c)}(\rho_V(r)) = p_c(r)$. -/
theorem constraintNeighborProb_reindex [Fintype V] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρV : RV ≃ RV') (P : MILPInstance C V)
    {gV : V → RV} {gV' : V' → RV'} (hgV : ∀ v : V, gV' (φV v) = ρV (gV v))
    (c : C) (r : RV) :
    (P.reindex φC φV).constraintNeighborProb gV' (φC c) (ρV r) =
      P.constraintNeighborProb gV c r := by
  simp [constraintNeighborProb_def, constraintGroupNeighbors_reindex φC φV ρV P hgV]

/-- Under equivariant constraint grouping, the variable neighbor distribution is preserved up to
group-label renaming: $q'_{\phi_V(v)}(\rho_C(r)) = q_v(r)$. -/
theorem variableNeighborProb_reindex [Fintype C] [Fintype C']
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (P : MILPInstance C V)
    {gC : C → RC} {gC' : C' → RC'} (hgC : ∀ c : C, gC' (φC c) = ρC (gC c))
    (v : V) (r : RC) :
    (P.reindex φC φV).variableNeighborProb gC' (φV v) (ρC r) =
      P.variableNeighborProb gC v r := by
  simp [variableNeighborProb_def, variableGroupNeighbors_reindex φC φV ρC P hgC]

/-! #### Step 2: Coupling Score Invariance (Span, Entropy, Degree, and Lexicographic Triple) -/

/-- Under equivariant variable grouping, the active variable groups of $\phi_C(c)$ are the
$\rho_V$-image of the active variable groups of $c$. -/
theorem constraintActiveGroups_reindex [Fintype V] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρV : RV ≃ RV') (P : MILPInstance C V)
    {gV : V → RV} {gV' : V' → RV'} (hgV : ∀ v : V, gV' (φV v) = ρV (gV v)) (c : C) :
    (P.reindex φC φV).constraintActiveGroups gV' (φC c) =
      (P.constraintActiveGroups gV c).map ρV.toEmbedding := by
  ext r'
  obtain ⟨r, rfl⟩ := ρV.surjective r'
  simp only [mem_constraintActiveGroups_iff, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨v', hv', hgv'⟩
    obtain ⟨v, rfl⟩ := φV.surjective v'
    rw [reindex_A_apply] at hv'
    rw [hgV v, ρV.injective.eq_iff] at hgv'
    exact ⟨v, hv', hgv'⟩
  · rintro ⟨v, hv, hgv⟩
    exact ⟨φV v, by simpa using hv, by simp [hgV v, hgv]⟩

/-- Under equivariant constraint grouping, the active constraint groups of $\phi_V(v)$ are the
$\rho_C$-image of the active constraint groups of $v$. -/
theorem variableActiveGroups_reindex [Fintype C] [Fintype C']
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (P : MILPInstance C V)
    {gC : C → RC} {gC' : C' → RC'} (hgC : ∀ c : C, gC' (φC c) = ρC (gC c)) (v : V) :
    (P.reindex φC φV).variableActiveGroups gC' (φV v) =
      (P.variableActiveGroups gC v).map ρC.toEmbedding := by
  ext r'
  obtain ⟨r, rfl⟩ := ρC.surjective r'
  simp only [mem_variableActiveGroups_iff, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨c', hc', hgc'⟩
    obtain ⟨c, rfl⟩ := φC.surjective c'
    rw [reindex_A_apply] at hc'
    rw [hgC c, ρC.injective.eq_iff] at hgc'
    exact ⟨c, hc', hgc'⟩
  · rintro ⟨c, hc, hgc⟩
    exact ⟨φC c, by simpa using hc, by simp [hgC c, hgc]⟩

/-- Constraint group span is invariant under equivariant grouping:
$\mathrm{span}'(\phi_C(c)) = \mathrm{span}(c)$. -/
theorem constraintSpan_reindex [Fintype V] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρV : RV ≃ RV') (P : MILPInstance C V)
    {gV : V → RV} {gV' : V' → RV'} (hgV : ∀ v : V, gV' (φV v) = ρV (gV v)) (c : C) :
    (P.reindex φC φV).constraintSpan gV' (φC c) = P.constraintSpan gV c := by
  simp [constraintSpan_def, constraintActiveGroups_reindex φC φV ρV P hgV]

/-- Variable group span is invariant under equivariant grouping:
$\mathrm{span}'(\phi_V(v)) = \mathrm{span}(v)$. -/
theorem variableSpan_reindex [Fintype C] [Fintype C']
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (P : MILPInstance C V)
    {gC : C → RC} {gC' : C' → RC'} (hgC : ∀ c : C, gC' (φC c) = ρC (gC c)) (v : V) :
    (P.reindex φC φV).variableSpan gC' (φV v) = P.variableSpan gC v := by
  simp [variableSpan_def, variableActiveGroups_reindex φC φV ρC P hgC]

/-- Constraint normalized entropy is invariant under equivariant grouping:
$\mathrm{ent}'(\phi_C(c)) = \mathrm{ent}(c)$. -/
theorem constraintEnt_reindex [Fintype V] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρV : RV ≃ RV') (P : MILPInstance C V)
    {gV : V → RV} {gV' : V' → RV'} (hgV : ∀ v : V, gV' (φV v) = ρV (gV v)) (c : C) :
    (P.reindex φC φV).constraintEnt gV' (φC c) = P.constraintEnt gV c := by
  rw [constraintEnt_def, constraintEnt_def, constraintSpan_reindex φC φV ρV P hgV,
    constraintActiveGroups_reindex φC φV ρV P hgV, Finset.sum_map]
  simp_rw [Equiv.toEmbedding_apply, constraintNeighborProb_reindex φC φV ρV P hgV]

/-- Variable normalized entropy is invariant under equivariant grouping:
$\mathrm{ent}'(\phi_V(v)) = \mathrm{ent}(v)$. -/
theorem variableEnt_reindex [Fintype C] [Fintype C']
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (P : MILPInstance C V)
    {gC : C → RC} {gC' : C' → RC'} (hgC : ∀ c : C, gC' (φC c) = ρC (gC c)) (v : V) :
    (P.reindex φC φV).variableEnt gC' (φV v) = P.variableEnt gC v := by
  rw [variableEnt_def, variableEnt_def, variableSpan_reindex φC φV ρC P hgC,
    variableActiveGroups_reindex φC φV ρC P hgC, Finset.sum_map]
  simp_rw [Equiv.toEmbedding_apply, variableNeighborProb_reindex φC φV ρC P hgC]

/-- Constraint lexicographic ranking score $(\mathrm{span}, \mathrm{ent}, \mathrm{deg})$ is
invariant under equivariant grouping. -/
theorem constraintScore_reindex [Fintype V] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρV : RV ≃ RV') (P : MILPInstance C V)
    {gV : V → RV} {gV' : V' → RV'} (hgV : ∀ v : V, gV' (φV v) = ρV (gV v)) (c : C) :
    (P.reindex φC φV).constraintScore gV' (φC c) = P.constraintScore gV c := by
  simp only [constraintScore_def, constraintSpan_reindex φC φV ρV P hgV,
    constraintEnt_reindex φC φV ρV P hgV, constraintDeg_reindex]

/-- Variable lexicographic ranking score $(\mathrm{span}, \mathrm{ent}, \mathrm{deg})$ is
invariant under equivariant grouping. -/
theorem variableScore_reindex [Fintype C] [Fintype C']
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (P : MILPInstance C V)
    {gC : C → RC} {gC' : C' → RC'} (hgC : ∀ c : C, gC' (φC c) = ρC (gC c)) (v : V) :
    (P.reindex φC φV).variableScore gC' (φV v) = P.variableScore gC v := by
  simp only [variableScore_def, variableSpan_reindex φC φV ρC P hgC,
    variableEnt_reindex φC φV ρC P hgC, variableDeg_reindex]

/-! #### Step 3: Initial Interface Selection Equivariance -/

/-- Selects candidate master constraints whose lexicographic coupling score satisfies a predicate
or threshold `predC`. -/
noncomputable def selectMasterByScore [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gV : V → RV) (predC : (ℕ ×ₗ ℝ ×ₗ ℕ) → Prop) : Finset C := by
  classical exact Finset.univ.filter fun c ↦ predC (P.constraintScore gV c)

theorem selectMasterByScore_def [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gV : V → RV) (predC : (ℕ ×ₗ ℝ ×ₗ ℕ) → Prop) :
    P.selectMasterByScore gV predC =
      by classical exact Finset.univ.filter fun c ↦ predC (P.constraintScore gV c) := rfl

@[simp, grind =]
theorem mem_selectMasterByScore_iff [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gV : V → RV) (predC : (ℕ ×ₗ ℝ ×ₗ ℕ) → Prop) (c : C) :
    c ∈ P.selectMasterByScore gV predC ↔ predC (P.constraintScore gV c) := by
  classical simp [selectMasterByScore_def]

/-- Selects candidate boundary variables whose lexicographic coupling score satisfies a predicate
or threshold `predV`. -/
noncomputable def selectBoundaryByScore [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (predV : (ℕ ×ₗ ℝ ×ₗ ℕ) → Prop) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ predV (P.variableScore gC v)

theorem selectBoundaryByScore_def [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (predV : (ℕ ×ₗ ℝ ×ₗ ℕ) → Prop) :
    P.selectBoundaryByScore gC predV =
      by classical exact Finset.univ.filter fun v ↦ predV (P.variableScore gC v) := rfl

@[simp, grind =]
theorem mem_selectBoundaryByScore_iff [Fintype C] [Fintype V] (P : MILPInstance C V)
    (gC : C → RC) (predV : (ℕ ×ₗ ℝ ×ₗ ℕ) → Prop) (v : V) :
    v ∈ P.selectBoundaryByScore gC predV ↔ predV (P.variableScore gC v) := by
  classical simp [selectBoundaryByScore_def]

/-- Under equivariant variable grouping, score-based initial master-constraint selection commutes
with $\phi_C$: $M' = \phi_C(M)$. -/
theorem selectMasterByScore_reindex [Fintype C] [Fintype V] [Fintype C'] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρV : RV ≃ RV') (P : MILPInstance C V)
    {gV : V → RV} {gV' : V' → RV'} (hgV : ∀ v : V, gV' (φV v) = ρV (gV v))
    (predC : (ℕ ×ₗ ℝ ×ₗ ℕ) → Prop) :
    (P.reindex φC φV).selectMasterByScore gV' predC =
      (P.selectMasterByScore gV predC).map φC.toEmbedding := by
  ext c'
  obtain ⟨c, rfl⟩ := φC.surjective c'
  simp [constraintScore_reindex φC φV ρV P hgV]

/-- Coercion of `selectMasterByScore` to `Set` commutes with $\phi_C$. -/
theorem coe_selectMasterByScore_reindex [Fintype C] [Fintype V] [Fintype C'] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρV : RV ≃ RV') (P : MILPInstance C V)
    {gV : V → RV} {gV' : V' → RV'} (hgV : ∀ v : V, gV' (φV v) = ρV (gV v))
    (predC : (ℕ ×ₗ ℝ ×ₗ ℕ) → Prop) :
    ((P.reindex φC φV).selectMasterByScore gV' predC : Set C') =
      φC '' (P.selectMasterByScore gV predC : Set C) := by
  rw [selectMasterByScore_reindex φC φV ρV P hgV, Finset.coe_map, Equiv.coe_toEmbedding]

/-- Under equivariant constraint grouping, score-based initial boundary-variable selection commutes
with $\phi_V$: $B' = \phi_V(B)$. -/
theorem selectBoundaryByScore_reindex [Fintype C] [Fintype C'] [Fintype V] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (P : MILPInstance C V)
    {gC : C → RC} {gC' : C' → RC'} (hgC : ∀ c : C, gC' (φC c) = ρC (gC c))
    (predV : (ℕ ×ₗ ℝ ×ₗ ℕ) → Prop) :
    (P.reindex φC φV).selectBoundaryByScore gC' predV =
      (P.selectBoundaryByScore gC predV).map φV.toEmbedding := by
  ext v'
  obtain ⟨v, rfl⟩ := φV.surjective v'
  simp [variableScore_reindex φC φV ρC P hgC]

/-- Coercion of `selectBoundaryByScore` to `Set` commutes with $\phi_V$. -/
theorem coe_selectBoundaryByScore_reindex [Fintype C] [Fintype C'] [Fintype V] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (P : MILPInstance C V)
    {gC : C → RC} {gC' : C' → RC'} (hgC : ∀ c : C, gC' (φC c) = ρC (gC c))
    (predV : (ℕ ×ₗ ℝ ×ₗ ℕ) → Prop) :
    ((P.reindex φC φV).selectBoundaryByScore gC' predV : Set V') =
      φV '' (P.selectBoundaryByScore gC predV : Set V) := by
  rw [selectBoundaryByScore_reindex φC φV ρC P hgC, Finset.coe_map, Equiv.coe_toEmbedding]

/-! #### Step 4: Residual Graph Isomorphism and Residual Block Equivariance -/

/-- Graph isomorphism $G_{\mathrm{res}} \simeq_g G'_{\mathrm{res}}$ between the residual graphs of
`P` at $(M, B)$ and `P.reindex φC φV` at $(\phi_C(M), \phi_V(B))$. -/
def residualGraphIso (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V)
    (M : Set C) (B : Set V) :
    P.residualGraph M B ≃g (P.reindex φC φV).residualGraph (φC '' M) (φV '' B) where
  toEquiv := Equiv.sumCongr φC φV
  map_rel_iff' := by
    intro u v
    cases u <;> cases v <;> simp

@[simp, grind =]
theorem residualGraphIso_apply_inl (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V)
    (M : Set C) (B : Set V) (i : C) :
    P.residualGraphIso φC φV M B (Sum.inl i) = Sum.inl (φC i) := rfl

@[simp, grind =]
theorem residualGraphIso_apply_inr (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V)
    (M : Set C) (B : Set V) (j : V) :
    P.residualGraphIso φC φV M B (Sum.inr j) = Sum.inr (φV j) := rfl

/-- Induced equivalence between connected components of the residual graphs $G_{\mathrm{res}}$
and $G'_{\mathrm{res}}$ via `SimpleGraph.ConnectedComponent.map`. -/
def residualConnectedComponentEquiv (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V)
    (M : Set C) (B : Set V) :
    (P.residualGraph M B).ConnectedComponent ≃
      ((P.reindex φC φV).residualGraph (φC '' M) (φV '' B)).ConnectedComponent :=
  (P.residualGraphIso φC φV M B).connectedComponentEquiv

@[simp, grind =]
theorem residualConnectedComponentEquiv_mk (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V)
    (M : Set C) (B : Set V) (u : C ⊕ V) :
    P.residualConnectedComponentEquiv φC φV M B
      ((P.residualGraph M B).connectedComponentMk u) =
    ((P.reindex φC φV).residualGraph (φC '' M) (φV '' B)).connectedComponentMk
      (P.residualGraphIso φC φV M B u) := rfl

/-- Under equivariant constraint block labels $\beta'_C(\phi_C(c)) = \rho_\beta(\beta_C(c))$,
residual local constraint blocks transform equivariantly:
$C'_{\rho_\beta(k)} = \phi_C(C_k)$. -/
theorem residualBlockConstraints_reindex (φC : C ≃ C') (ρβ : β ≃ β')
    (M : Set C) {βC : C → β} {βC' : C' → β'}
    (hβC : ∀ c : C, βC' (φC c) = ρβ (βC c)) (k : β) :
    residualBlockConstraints (φC '' M) βC' (ρβ k) =
      φC '' residualBlockConstraints M βC k := by
  ext c'
  obtain ⟨c, rfl⟩ := φC.surjective c'
  simp [hβC c, ρβ.injective.eq_iff]

/-- Under equivariant variable block labels $\beta'_V(\phi_V(v)) = \rho_\beta(\beta_V(v))$,
residual local variable blocks transform equivariantly:
$V'_{\rho_\beta(k)} = \phi_V(V_k)$. -/
theorem residualBlockVars_reindex (φV : V ≃ V') (ρβ : β ≃ β')
    (B : Set V) {βV : V → β} {βV' : V' → β'}
    (hβV : ∀ v : V, βV' (φV v) = ρβ (βV v)) (k : β) :
    residualBlockVars (φV '' B) βV' (ρβ k) =
      φV '' residualBlockVars B βV k := by
  ext v'
  obtain ⟨v, rfl⟩ := φV.surjective v'
  simp [hβV v, ρβ.injective.eq_iff]

/-! #### Step 5: Cross-Block Violated Edge Set and Promotion Equivariance -/

/-- Under equivariant block assignments, the violated cross-block edge set $E'_\times$ of the
permuted instance is the $(\phi_C \times \phi_V)$-image of $E_\times$. -/
theorem violatedEdgeSet_reindex (φC : C ≃ C') (φV : V ≃ V') (ρβ : β ≃ β')
    (P : MILPInstance C V) (M : Set C) (B : Set V)
    {βC : C → β} {βV : V → β} {βC' : C' → β'} {βV' : V' → β'}
    (hβC : ∀ c : C, βC' (φC c) = ρβ (βC c))
    (hβV : ∀ v : V, βV' (φV v) = ρβ (βV v)) :
    (P.reindex φC φV).violatedEdgeSet (φC '' M) (φV '' B) βC' βV' =
      Prod.map φC φV '' P.violatedEdgeSet M B βC βV := by
  ext ⟨c', v'⟩
  obtain ⟨c, rfl⟩ := φC.surjective c'
  obtain ⟨v, rfl⟩ := φV.surjective v'
  have hinj : Function.Injective (Prod.map φC φV) := φC.injective.prodMap φV.injective
  change (φC c, φV v) ∈ (P.reindex φC φV).violatedEdgeSet (φC '' M) (φV '' B) βC' βV' ↔
    Prod.map φC φV (c, v) ∈ Prod.map φC φV '' P.violatedEdgeSet M B βC βV
  rw [hinj.mem_set_image]
  simp [hβC c, hβV v, ρβ.injective.ne_iff]

/-- Finite violated cross-block edge set equivariance under row-column permutations. -/
theorem violatedEdges_reindex [Fintype C] [Fintype V] [Fintype C'] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρβ : β ≃ β')
    (P : MILPInstance C V) (M : Finset C) (B : Finset V)
    {βC : C → β} {βV : V → β} {βC' : C' → β'} {βV' : V' → β'}
    (hβC : ∀ c : C, βC' (φC c) = ρβ (βC c))
    (hβV : ∀ v : V, βV' (φV v) = ρβ (βV v)) :
    (P.reindex φC φV).violatedEdges (M.map φC.toEmbedding) (B.map φV.toEmbedding) βC' βV' =
      (P.violatedEdges M B βC βV).map (Equiv.prodCongr φC φV).toEmbedding := by
  ext ⟨c', v'⟩
  obtain ⟨c, rfl⟩ := φC.surjective c'
  obtain ⟨v, rfl⟩ := φV.surjective v'
  simp [hβC c, hβV v, ρβ.injective.ne_iff]

/-- Score-based endpoint selection `promoteChooseConstraint` is invariant under equivariant
grouping. -/
theorem promoteChooseConstraint_reindex [Fintype C] [Fintype V] [Fintype C'] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (ρV : RV ≃ RV')
    (P : MILPInstance C V)
    {gC : C → RC} {gV : V → RV} {gC' : C' → RC'} {gV' : V' → RV'}
    (heq : IsEquivariantGrouping φC φV ρC ρV gC gV gC' gV') (c : C) (v : V) :
    (P.reindex φC φV).promoteChooseConstraint gC' gV' (φC c) (φV v) ↔
      P.promoteChooseConstraint gC gV c v := by
  simp [promoteChooseConstraint_iff, constraintScore_reindex φC φV ρV P heq.2,
    variableScore_reindex φC φV ρC P heq.1]

/-- One-step master constraint promotion `promoteStepM` commutes with $(\phi_C, \phi_V)$. -/
theorem promoteStepM_reindex [Fintype C] [Fintype V] [Fintype C'] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (ρV : RV ≃ RV') (ρβ : β ≃ β')
    (P : MILPInstance C V)
    {gC : C → RC} {gV : V → RV} {gC' : C' → RC'} {gV' : V' → RV'}
    (heq : IsEquivariantGrouping φC φV ρC ρV gC gV gC' gV')
    (M : Finset C) (B : Finset V)
    {βC : C → β} {βV : V → β} {βC' : C' → β'} {βV' : V' → β'}
    (hβC : ∀ c : C, βC' (φC c) = ρβ (βC c))
    (hβV : ∀ v : V, βV' (φV v) = ρβ (βV v)) :
    (P.reindex φC φV).promoteStepM gC' gV'
        (M.map φC.toEmbedding) (B.map φV.toEmbedding) βC' βV' =
      (P.promoteStepM gC gV M B βC βV).map φC.toEmbedding := by
  ext c'
  obtain ⟨c, rfl⟩ := φC.surjective c'
  simp only [mem_promoteStepM_iff, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨v', hv', hchoose⟩
    obtain ⟨v, rfl⟩ := φV.surjective v'
    rw [violatedEdges_reindex φC φV ρβ P M B hβC hβV] at hv'
    rw [promoteChooseConstraint_reindex φC φV ρC ρV P heq c v] at hchoose
    exact ⟨v, by simpa using hv', hchoose⟩
  · rintro ⟨v, hv, hchoose⟩
    refine ⟨φV v, ?_,
      (promoteChooseConstraint_reindex φC φV ρC ρV P heq c v).mpr hchoose⟩
    rw [violatedEdges_reindex φC φV ρβ P M B hβC hβV]
    simpa using hv

/-- One-step boundary variable promotion `promoteStepB` commutes with $(\phi_C, \phi_V)$. -/
theorem promoteStepB_reindex [Fintype C] [Fintype V] [Fintype C'] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (ρV : RV ≃ RV') (ρβ : β ≃ β')
    (P : MILPInstance C V)
    {gC : C → RC} {gV : V → RV} {gC' : C' → RC'} {gV' : V' → RV'}
    (heq : IsEquivariantGrouping φC φV ρC ρV gC gV gC' gV')
    (M : Finset C) (B : Finset V)
    {βC : C → β} {βV : V → β} {βC' : C' → β'} {βV' : V' → β'}
    (hβC : ∀ c : C, βC' (φC c) = ρβ (βC c))
    (hβV : ∀ v : V, βV' (φV v) = ρβ (βV v)) :
    (P.reindex φC φV).promoteStepB gC' gV'
        (M.map φC.toEmbedding) (B.map φV.toEmbedding) βC' βV' =
      (P.promoteStepB gC gV M B βC βV).map φV.toEmbedding := by
  ext v'
  obtain ⟨v, rfl⟩ := φV.surjective v'
  simp only [mem_promoteStepB_iff, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨c', hc', hchoose⟩
    obtain ⟨c, rfl⟩ := φC.surjective c'
    rw [violatedEdges_reindex φC φV ρβ P M B hβC hβV] at hc'
    rw [promoteChooseConstraint_reindex φC φV ρC ρV P heq c v] at hchoose
    exact ⟨c, by simpa using hc', hchoose⟩
  · rintro ⟨c, hc, hchoose⟩
    refine ⟨φC c, ?_,
      mt (promoteChooseConstraint_reindex φC φV ρC ρV P heq c v).mp hchoose⟩
    rw [violatedEdges_reindex φC φV ρβ P M B hβC hβV]
    simpa using hc

/-- Multi-step score-based promotion `promoteIter` commutes with $(\phi_C, \phi_V)$ at every
iteration $t \in \mathbb{N}$. -/
theorem promoteIter_reindex [Fintype C] [Fintype V] [Fintype C'] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (ρV : RV ≃ RV') (ρβ : ℕ → β ≃ β')
    (P : MILPInstance C V)
    {gC : C → RC} {gV : V → RV} {gC' : C' → RC'} {gV' : V' → RV'}
    (heq : IsEquivariantGrouping φC φV ρC ρV gC gV gC' gV')
    (M₀ : Finset C) (B₀ : Finset V)
    {βC : ℕ → C → β} {βV : ℕ → V → β} {βC' : ℕ → C' → β'} {βV' : ℕ → V' → β'}
    (hβC : ∀ t c, βC' t (φC c) = ρβ t (βC t c))
    (hβV : ∀ t v, βV' t (φV v) = ρβ t (βV t v)) (t : ℕ) :
    (P.reindex φC φV).promoteIter gC' gV'
        (M₀.map φC.toEmbedding) (B₀.map φV.toEmbedding) βC' βV' t =
      ((P.promoteIter gC gV M₀ B₀ βC βV t).1.map φC.toEmbedding,
       (P.promoteIter gC gV M₀ B₀ βC βV t).2.map φV.toEmbedding) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [promoteIter_succ, ih, promoteIter_succ,
      promoteStepM_reindex φC φV ρC ρV (ρβ t) P heq _ _ (hβC t) (hβV t),
      promoteStepB_reindex φC φV ρC ρV (ρβ t) P heq _ _ (hβC t) (hβV t)]

/-- Interface separation is preserved under row-column permutations and equivariant block
assignments. -/
theorem hasInterfaceSeparation_reindex_iff
    (φC : C ≃ C') (φV : V ≃ V') (ρβ : β ≃ β')
    (P : MILPInstance C V) (M : Set C) (B : Set V)
    {βC : C → β} {βV : V → β} {βC' : C' → β'} {βV' : V' → β'}
    (hβC : ∀ c : C, βC' (φC c) = ρβ (βC c))
    (hβV : ∀ v : V, βV' (φV v) = ρβ (βV v)) :
    (P.reindex φC φV).HasInterfaceSeparation (φC '' M) (φV '' B) βC' βV' ↔
      P.HasInterfaceSeparation M B βC βV := by
  rw [hasInterfaceSeparation_iff_violatedEdgeSet_eq_empty,
    hasInterfaceSeparation_iff_violatedEdgeSet_eq_empty,
    violatedEdgeSet_reindex φC φV ρβ P M B hβC hβV, Set.image_eq_empty]

/-! #### Step 6: Block-Local Interfaces and Block-Unit Extraction Equivariance -/

/-- Block-local master interfaces transform equivariantly under row-column permutations:
$M'_k = \phi_C(M_k)$. -/
theorem localMasterInterface_reindex (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (M : Set C) (Vk : Set V) :
    (P.reindex φC φV).localMasterInterface (φC '' M) (φV '' Vk) =
      φC '' P.localMasterInterface M Vk := by
  ext m'
  obtain ⟨m, rfl⟩ := φC.surjective m'
  simp only [mem_localMasterInterface_iff, φC.injective.mem_set_image]
  refine and_congr_right' ?_
  constructor
  · rintro ⟨v', ⟨v, hv, rfl⟩, hA⟩
    rw [reindex_A_apply] at hA
    exact ⟨v, hv, hA⟩
  · rintro ⟨v, hv, hA⟩
    exact ⟨φV v, ⟨v, hv, rfl⟩, by simpa using hA⟩

/-- Block-local boundary interfaces transform equivariantly under row-column permutations:
$B'_k = \phi_V(B_k)$. -/
theorem localBoundaryInterface_reindex (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (B : Set V) (Ck : Set C) :
    (P.reindex φC φV).localBoundaryInterface (φV '' B) (φC '' Ck) =
      φV '' P.localBoundaryInterface B Ck := by
  ext b'
  obtain ⟨b, rfl⟩ := φV.surjective b'
  simp only [mem_localBoundaryInterface_iff, φV.injective.mem_set_image]
  refine and_congr_right' ?_
  constructor
  · rintro ⟨c', ⟨c, hc, rfl⟩, hA⟩
    rw [reindex_A_apply] at hA
    exact ⟨c, hc, hA⟩
  · rintro ⟨c, hc, hA⟩
    exact ⟨φC c, ⟨c, hc, rfl⟩, by simpa using hA⟩

/-- Finite block-local master interfaces transform equivariantly under row-column permutations. -/
theorem localMasterFinset_reindex (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (M : Finset C) (Vk : Finset V) :
    (P.reindex φC φV).localMasterFinset (M.map φC.toEmbedding) (Vk.map φV.toEmbedding) =
      (P.localMasterFinset M Vk).map φC.toEmbedding := by
  ext m'
  obtain ⟨m, rfl⟩ := φC.surjective m'
  simp only [mem_localMasterFinset_iff, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  refine and_congr_right' ?_
  constructor
  · rintro ⟨v', hv', hA⟩
    obtain ⟨v, rfl⟩ := φV.surjective v'
    rw [Equiv.symm_apply_apply] at hv'
    rw [reindex_A_apply] at hA
    exact ⟨v, hv', hA⟩
  · rintro ⟨v, hv, hA⟩
    exact ⟨φV v, by simp [hv], by simpa using hA⟩

/-- Finite block-local boundary interfaces transform equivariantly under row-column permutations. -/
theorem localBoundaryFinset_reindex (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (B : Finset V) (Ck : Finset C) :
    (P.reindex φC φV).localBoundaryFinset (B.map φV.toEmbedding) (Ck.map φC.toEmbedding) =
      (P.localBoundaryFinset B Ck).map φV.toEmbedding := by
  ext b'
  obtain ⟨b, rfl⟩ := φV.surjective b'
  simp only [mem_localBoundaryFinset_iff, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  refine and_congr_right' ?_
  constructor
  · rintro ⟨c', hc', hA⟩
    obtain ⟨c, rfl⟩ := φC.surjective c'
    rw [Equiv.symm_apply_apply] at hc'
    rw [reindex_A_apply] at hA
    exact ⟨c, hc', hA⟩
  · rintro ⟨c, hc, hA⟩
    exact ⟨φC c, by simp [hc], by simpa using hA⟩

/-- Induced subtype equivalence $M_k \simeq M'_k$ between the block-local master interfaces of `P`
and `P.reindex φC φV`. -/
def localMasterInterfaceEquiv (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V)
    (M : Set C) (Vk : Set V) :
    P.localMasterInterface M Vk ≃
      (P.reindex φC φV).localMasterInterface (φC '' M) (φV '' Vk) where
  toFun m := ⟨φC m.1, by
    rw [P.localMasterInterface_reindex φC φV M Vk]
    exact ⟨m.1, m.2, rfl⟩⟩
  invFun m' := ⟨φC.symm m'.1, by
    have hm' : m'.1 ∈ φC '' P.localMasterInterface M Vk :=
      P.localMasterInterface_reindex φC φV M Vk ▸ m'.2
    rcases hm' with ⟨m, hm, hEq⟩
    simpa [← hEq] using hm⟩
  left_inv m := Subtype.ext (φC.symm_apply_apply m.1)
  right_inv m' := Subtype.ext (φC.apply_symm_apply m'.1)

@[simp, grind =]
theorem coe_localMasterInterfaceEquiv_apply (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V)
    (M : Set C) (Vk : Set V) (m : P.localMasterInterface M Vk) :
    (P.localMasterInterfaceEquiv φC φV M Vk m : C') = φC m.1 := rfl

/-- Induced subtype equivalence $B_k \simeq B'_k$ between the block-local boundary interfaces of `P`
and `P.reindex φC φV`. -/
def localBoundaryInterfaceEquiv (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V)
    (B : Set V) (Ck : Set C) :
    P.localBoundaryInterface B Ck ≃
      (P.reindex φC φV).localBoundaryInterface (φV '' B) (φC '' Ck) where
  toFun b := ⟨φV b.1, by
    rw [P.localBoundaryInterface_reindex φC φV B Ck]
    exact ⟨b.1, b.2, rfl⟩⟩
  invFun b' := ⟨φV.symm b'.1, by
    have hb' : b'.1 ∈ φV '' P.localBoundaryInterface B Ck :=
      P.localBoundaryInterface_reindex φC φV B Ck ▸ b'.2
    rcases hb' with ⟨b, hb, hEq⟩
    simpa [← hEq] using hb⟩
  left_inv b := Subtype.ext (φV.symm_apply_apply b.1)
  right_inv b' := Subtype.ext (φV.apply_symm_apply b'.1)

@[simp, grind =]
theorem coe_localBoundaryInterfaceEquiv_apply (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V)
    (B : Set V) (Ck : Set C) (b : P.localBoundaryInterface B Ck) :
    (P.localBoundaryInterfaceEquiv φC φV B Ck b : V') = φV b.1 := rfl

/-- Block-unit extraction commutes with row-column permutations: extracting the block unit from
`P.reindex φC φV` on $(\phi_C(C_k), \phi_V(V_k))$ relative to $(\phi_C(M), \phi_V(B))$ and
reindexing along the induced node bijections recovers `P.extractBlockUnit M B Ck Vk`. -/
theorem extractBlockUnit_reindex (φC : C ≃ C') (φV : V ≃ V') (P : MILPInstance C V)
    (M : Set C) (B : Set V) (Ck : Set C) (Vk : Set V) :
    ((P.reindex φC φV).extractBlockUnit (φC '' M) (φV '' B) (φC '' Ck) (φV '' Vk)).reindex
      (Equiv.Set.image φC Ck φC.injective)
      (Equiv.Set.image φV Vk φV.injective)
      (P.localMasterInterfaceEquiv φC φV M Vk)
      (P.localBoundaryInterfaceEquiv φC φV B Ck) =
    P.extractBlockUnit M B Ck Vk := by
  ext <;> simp

/-- The block unit extracted from `P.reindex φC φV` on $(\phi_C(C_k), \phi_V(V_k))$ is compatible
with `P.extractBlockUnit M B Ck Vk` along the induced node bijections. -/
theorem isCompatibleWith_extractBlockUnit_reindex (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (M : Set C) (B : Set V) (Ck : Set C) (Vk : Set V) :
    (P.extractBlockUnit M B Ck Vk).IsCompatibleWith
      ((P.reindex φC φV).extractBlockUnit (φC '' M) (φV '' B) (φC '' Ck) (φV '' Vk))
      (Equiv.Set.image φC Ck φC.injective)
      (Equiv.Set.image φV Vk φV.injective)
      (P.localMasterInterfaceEquiv φC φV M Vk)
      (P.localBoundaryInterfaceEquiv φC φV B Ck) := by
  intro i
  simp

/-- The block unit extracted from `P.reindex φC φV` on $(\phi_C(C_k), \phi_V(V_k))$ has the exact
same three-slice shape signature $\Phi(\mathrm{BU})$ as `P.extractBlockUnit M B Ck Vk`. -/
theorem shapeSignature_extractBlockUnit_reindex (φC : C ≃ C') (φV : V ≃ V')
    (P : MILPInstance C V) (M : Set C) (B : Set V) (Ck : Set C) (Vk : Set V)
    [Fintype Ck] [Fintype Vk]
    [Fintype (P.localMasterInterface M Vk)] [Fintype (P.localBoundaryInterface B Ck)]
    [Fintype ↥(φC '' Ck)] [Fintype ↥(φV '' Vk)]
    [Fintype ((P.reindex φC φV).localMasterInterface (φC '' M) (φV '' Vk))]
    [Fintype ((P.reindex φC φV).localBoundaryInterface (φV '' B) (φC '' Ck))] :
    ((P.reindex φC φV).extractBlockUnit (φC '' M) (φV '' B) (φC '' Ck) (φV '' Vk)).shapeSignature =
      (P.extractBlockUnit M B Ck Vk).shapeSignature :=
  (BlockUnit.shapeSignature_eq_of_isCompatibleWith
    (P.isCompatibleWith_extractBlockUnit_reindex φC φV M B Ck Vk)).symm

/-- **Permutation invariance of the GraphBU decomposition and block-unit extraction pipeline**:
if two MILP instances differ by row-column permutations $(\phi_C, \phi_V)$ and the grouping module
$(g_C, g_V)$ is equivariant up to group-label renaming $(\rho_C, \rho_V)$, then:
1. All constraint and variable coupling scores $(\mathrm{span}, \mathrm{ent}, \mathrm{deg})$ are
   preserved;
2. Score-based initial interface selection produces $M' = \phi_C(M)$ and $B' = \phi_V(B)$;
3. The residual graphs $G_{\mathrm{res}}$ and $G'_{\mathrm{res}}$ are isomorphic via
   $(\phi_C, \phi_V)$;
4. Under equivariant residual block assignments, iterative cross-block promotion commutes with
   $(\phi_C, \phi_V)$ at every step $t \in \mathbb{N}$;
5. Block-local interfaces $(M'_k, B'_k) = (\phi_C(M_k), \phi_V(B_k))$ and extracted block units
   agree up to node renaming. -/
theorem permutation_invariance [Fintype C] [Fintype V] [Fintype C'] [Fintype V']
    (φC : C ≃ C') (φV : V ≃ V') (ρC : RC ≃ RC') (ρV : RV ≃ RV') (ρβ : ℕ → β ≃ β')
    (P : MILPInstance C V)
    {gC : C → RC} {gV : V → RV} {gC' : C' → RC'} {gV' : V' → RV'}
    (heq : IsEquivariantGrouping φC φV ρC ρV gC gV gC' gV')
    (predC : (ℕ ×ₗ ℝ ×ₗ ℕ) → Prop) (predV : (ℕ ×ₗ ℝ ×ₗ ℕ) → Prop)
    (M₀ : Finset C) (B₀ : Finset V)
    {βC : ℕ → C → β} {βV : ℕ → V → β} {βC' : ℕ → C' → β'} {βV' : ℕ → V' → β'}
    (hβC : ∀ t c, βC' t (φC c) = ρβ t (βC t c))
    (hβV : ∀ t v, βV' t (φV v) = ρβ t (βV t v))
    (M : Set C) (B : Set V) (Ck : Set C) (Vk : Set V) :
    (∀ c : C, (P.reindex φC φV).constraintScore gV' (φC c) = P.constraintScore gV c) ∧
    (∀ v : V, (P.reindex φC φV).variableScore gC' (φV v) = P.variableScore gC v) ∧
    (P.reindex φC φV).selectMasterByScore gV' predC =
      (P.selectMasterByScore gV predC).map φC.toEmbedding ∧
    (P.reindex φC φV).selectBoundaryByScore gC' predV =
      (P.selectBoundaryByScore gC predV).map φV.toEmbedding ∧
    Nonempty (P.residualGraph M B ≃g (P.reindex φC φV).residualGraph (φC '' M) (φV '' B)) ∧
    (∀ t : ℕ,
      (P.reindex φC φV).promoteIter gC' gV'
          (M₀.map φC.toEmbedding) (B₀.map φV.toEmbedding) βC' βV' t =
        ((P.promoteIter gC gV M₀ B₀ βC βV t).1.map φC.toEmbedding,
         (P.promoteIter gC gV M₀ B₀ βC βV t).2.map φV.toEmbedding)) ∧
    (P.reindex φC φV).localMasterInterface (φC '' M) (φV '' Vk) =
      φC '' P.localMasterInterface M Vk ∧
    (P.reindex φC φV).localBoundaryInterface (φV '' B) (φC '' Ck) =
      φV '' P.localBoundaryInterface B Ck ∧
    ((P.reindex φC φV).extractBlockUnit (φC '' M) (φV '' B) (φC '' Ck) (φV '' Vk)).reindex
        (Equiv.Set.image φC Ck φC.injective)
        (Equiv.Set.image φV Vk φV.injective)
        (P.localMasterInterfaceEquiv φC φV M Vk)
        (P.localBoundaryInterfaceEquiv φC φV B Ck) =
      P.extractBlockUnit M B Ck Vk :=
  ⟨fun c ↦ P.constraintScore_reindex φC φV ρV heq.2 c,
   fun v ↦ P.variableScore_reindex φC φV ρC heq.1 v,
   P.selectMasterByScore_reindex φC φV ρV heq.2 predC,
   P.selectBoundaryByScore_reindex φC φV ρC heq.1 predV,
   ⟨P.residualGraphIso φC φV M B⟩,
   P.promoteIter_reindex φC φV ρC ρV ρβ heq M₀ B₀ hβC hβV,
   P.localMasterInterface_reindex φC φV M Vk,
   P.localBoundaryInterface_reindex φC φV B Ck,
   P.extractBlockUnit_reindex φC φV M B Ck Vk⟩

end MILPInstance

/-! ### 3. Generation Budget and Graph-Statistical Similarity Metrics -/

section GenerationMetrics

variable {α ζ : Type*}

/-- Block-unit replacement budget $q = \lfloor \eta |\mathcal{T}| \rfloor$ for modification ratio
$\eta \in \mathbb{R}$ and target block-unit set $\mathcal{T}$. -/
noncomputable def replacementBudget (η : ℝ) (T : Finset α) : ℕ :=
  ⌊η * (T.card : ℝ)⌋₊

theorem replacementBudget_def (η : ℝ) (T : Finset α) :
    replacementBudget η T = ⌊η * (T.card : ℝ)⌋₊ := rfl

@[simp, grind =]
theorem replacementBudget_zero (T : Finset α) :
    replacementBudget 0 T = 0 := by
  simp [replacementBudget_def]

@[simp, grind =]
theorem replacementBudget_empty (η : ℝ) :
    replacementBudget η (∅ : Finset α) = 0 := by
  simp [replacementBudget_def]

/-- The replacement budget $q = \lfloor \eta |\mathcal{T}| \rfloor$ is monotone in the modification
ratio $\eta$. -/
theorem replacementBudget_mono_eta {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (T : Finset α) :
    replacementBudget η₁ T ≤ replacementBudget η₂ T :=
  Nat.floor_le_floor (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg T.card))

/-- When $\eta \le 1$, the replacement budget $q = \lfloor \eta |\mathcal{T}| \rfloor$ does not
exceed the total number of target block units $|\mathcal{T}|$. -/
theorem replacementBudget_le_card {η : ℝ} (hη : η ≤ 1) (T : Finset α) :
    replacementBudget η T ≤ T.card := by
  calc
    replacementBudget η T ≤ replacementBudget 1 T := replacementBudget_mono_eta hη T
    _ = T.card := by simp [replacementBudget_def]

/-- Graph-statistical similarity metric over a finite set of structural statistics $\mathcal{Z}$
with normalized clipped distributional distances $d_z \in [0, 1]$:
$$\mathrm{Similarity}(\mathcal{Z}, d) = |\mathcal{Z}|^{-1} \sum_{z \in \mathcal{Z}} (1 - d_z).$$ -/
noncomputable def graphStatSimilarity (Z : Finset ζ) (d : ζ → ℝ) : ℝ :=
  (Z.card : ℝ)⁻¹ * ∑ z ∈ Z, (1 - d z)

theorem graphStatSimilarity_def (Z : Finset ζ) (d : ζ → ℝ) :
    graphStatSimilarity Z d = (Z.card : ℝ)⁻¹ * ∑ z ∈ Z, (1 - d z) := rfl

@[simp, grind =]
theorem graphStatSimilarity_empty (d : ζ → ℝ) :
    graphStatSimilarity (∅ : Finset ζ) d = 0 := by
  simp [graphStatSimilarity_def]

/-- When all normalized distances satisfy $d_z \le 1$, `graphStatSimilarity Z d` is nonnegative. -/
theorem graphStatSimilarity_nonneg {Z : Finset ζ} {d : ζ → ℝ}
    (hd : ∀ z ∈ Z, d z ≤ 1) :
    0 ≤ graphStatSimilarity Z d := by
  rw [graphStatSimilarity_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg Z.card)) ?_
  exact Finset.sum_nonneg fun z hz ↦ sub_nonneg.mpr (hd z hz)

/-- When all normalized distances satisfy $0 \le d_z$, `graphStatSimilarity Z d ≤ 1`. -/
theorem graphStatSimilarity_le_one {Z : Finset ζ} {d : ζ → ℝ}
    (hd : ∀ z ∈ Z, 0 ≤ d z) :
    graphStatSimilarity Z d ≤ 1 := by
  rw [graphStatSimilarity_def]
  by_cases hZ : Z.card = 0
  · simp [hZ]
  · have hpos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hZ)
    have hsum : ∑ z ∈ Z, (1 - d z) ≤ (Z.card : ℝ) := by
      calc
        ∑ z ∈ Z, (1 - d z) ≤ ∑ _z ∈ Z, (1 : ℝ) :=
          Finset.sum_le_sum fun z hz ↦ sub_le_self 1 (hd z hz)
        _ = (Z.card : ℝ) := by simp
    calc
      (Z.card : ℝ)⁻¹ * ∑ z ∈ Z, (1 - d z) ≤ (Z.card : ℝ)⁻¹ * (Z.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- For a nonempty statistic set $\mathcal{Z}$ and normalized distances $d_z \in [0, 1]$,
$\mathrm{Similarity}(\mathcal{Z}, d) \in [0, 1]$. -/
theorem graphStatSimilarity_mem_Icc {Z : Finset ζ} {d : ζ → ℝ}
    (hd : ∀ z ∈ Z, d z ∈ Set.Icc (0 : ℝ) 1) :
    graphStatSimilarity Z d ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨graphStatSimilarity_nonneg fun z hz ↦ (hd z hz).2,
   graphStatSimilarity_le_one fun z hz ↦ (hd z hz).1⟩

/-- For a nonempty statistic set $\mathcal{Z}$ and nonnegative distances $d_z \ge 0$,
$\mathrm{Similarity}(\mathcal{Z}, d) = 1$ if and only if $d_z = 0$ for every $z \in \mathcal{Z}$. -/
theorem graphStatSimilarity_eq_one_iff {Z : Finset ζ} (hZ : Z.Nonempty) {d : ζ → ℝ}
    (hd : ∀ z ∈ Z, 0 ≤ d z) :
    graphStatSimilarity Z d = 1 ↔ ∀ z ∈ Z, d z = 0 := by
  have hcard_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hZ)
  rw [graphStatSimilarity_def, inv_mul_eq_one₀ hcard_pos.ne']
  have hsum_one : (Z.card : ℝ) = ∑ _z ∈ Z, (1 : ℝ) := by simp
  rw [hsum_one, eq_comm]
  constructor
  · intro hEq
    have hterm : ∀ z ∈ Z, 1 - d z = 1 :=
      (Finset.sum_eq_sum_iff_of_le fun z hz ↦ sub_le_self 1 (hd z hz)).mp hEq
    intro z hz
    linarith [hterm z hz]
  · intro hzero
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp [hzero z hz]

/-- Smaller distributional distances $d_1 \le d_2$ yield higher graph-statistical similarity. -/
theorem graphStatSimilarity_antitone {Z : Finset ζ} {d₁ d₂ : ζ → ℝ}
    (hle : ∀ z ∈ Z, d₁ z ≤ d₂ z) :
    graphStatSimilarity Z d₂ ≤ graphStatSimilarity Z d₁ := by
  rw [graphStatSimilarity_def, graphStatSimilarity_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg Z.card))
  exact Finset.sum_le_sum fun z hz ↦ sub_le_sub_left (hle z hz) 1

end GenerationMetrics

/-! ### 4. Joint Intended-Domain Pipeline Verification -/

/-- Joint end-to-end verification of the GraphBU pipeline on `decompBenchmarkMILP` together with the
nontrivial row-column permutation $\sigma = \mathrm{swap}(0, 1)$ on `Fin 2`:
1. **Interface separation**: score-based cross-block promotion terminates in
   $\le 4$ steps at an interface-separated state, and $(M, B) = (\{1\}, \emptyset)$ separates
   blocks `0` and `1`;
2. **Feasible replacement under interface slack**: replacing local block `0`'s
   assignment by $\tilde{x}_0 = 1$ while keeping $x_1 = 0$ fixed via `spliceVec` produces a verified
   feasible integer solution of `decompBenchmarkMILP` with nonnegative master slack;
3. **Permutation invariance**: permuting rows and columns by
   $\sigma = \mathrm{swap}(0, 1)$ under equivariant identity grouping preserves all constraint and
   variable coupling scores, commutes with iterative cross-block promotion at every step $t$,
   induces a residual graph isomorphism, and preserves extracted block units up to node renaming. -/
theorem joint_graphbu_pipeline_verification :
    let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let P := decompBenchmarkMILP
    let P' := P.reindex σ σ
    -- (1) Cross-block promotion termination and interface separation
    (∃ t ≤ 4,
      P.HasInterfaceSeparation
        ((P.promoteIter id id ∅ ∅ (fun _ ↦ id) (fun _ ↦ id) t).1 : Set (Fin 2))
        ((P.promoteIter id id ∅ ∅ (fun _ ↦ id) (fun _ ↦ id) t).2 : Set (Fin 2))
        id id) ∧
    P.HasInterfaceSeparation ({1} : Set (Fin 2)) (∅ : Set (Fin 2)) id id ∧
    -- (2) Feasible replacement via spliceVec and nonnegative master slack
    P.IsFeasible (spliceVec ({0} : Set (Fin 2)) ![0, 0] ![1, 0]) ∧
    0 ≤ P.masterSlack (spliceVec ({0} : Set (Fin 2)) ![0, 0] ![1, 0]) 1 ∧
    -- (3) Full permutation invariance under nontrivial swap σ = Equiv.swap 0 1
    P.IsPermEquivalent P' ∧
    (∀ c : Fin 2, P'.constraintScore id (σ c) = P.constraintScore id c) ∧
    (∀ v : Fin 2, P'.variableScore id (σ v) = P.variableScore id v) ∧
    (∀ t : ℕ,
      P'.promoteIter id id ∅ ∅ (fun _ ↦ id) (fun _ ↦ id) t =
        ((P.promoteIter id id ∅ ∅ (fun _ ↦ id) (fun _ ↦ id) t).1.map σ.toEmbedding,
         (P.promoteIter id id ∅ ∅ (fun _ ↦ id) (fun _ ↦ id) t).2.map σ.toEmbedding)) ∧
    Nonempty
      (P.residualGraph ({1} : Set (Fin 2)) (∅ : Set (Fin 2)) ≃g
        P'.residualGraph (σ '' ({1} : Set (Fin 2))) (σ '' (∅ : Set (Fin 2)))) ∧
    (P'.extractBlockUnit
        (σ '' ({1} : Set (Fin 2))) (σ '' (∅ : Set (Fin 2)))
        (σ '' ({0} : Set (Fin 2))) (σ '' ({0} : Set (Fin 2)))).reindex
      (Equiv.Set.image σ ({0} : Set (Fin 2)) σ.injective)
      (Equiv.Set.image σ ({0} : Set (Fin 2)) σ.injective)
      (P.localMasterInterfaceEquiv σ σ ({1} : Set (Fin 2)) ({0} : Set (Fin 2)))
      (P.localBoundaryInterfaceEquiv σ σ (∅ : Set (Fin 2)) ({0} : Set (Fin 2))) =
    P.extractBlockUnit
      ({1} : Set (Fin 2)) (∅ : Set (Fin 2)) ({0} : Set (Fin 2)) ({0} : Set (Fin 2)) := by
  dsimp only
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hbench := decompBenchmarkMILP_verification
  have heq : IsEquivariantGrouping σ σ σ σ id id id id := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hβ : ∀ (_ : ℕ) (x : Fin 2), (id : Fin 2 → Fin 2) (σ x) = σ ((id : Fin 2 → Fin 2) x) :=
    fun _ _ ↦ rfl
  have hprop3 :=
    decompBenchmarkMILP.permutation_invariance σ σ σ σ (fun _ ↦ σ) heq
      (fun _ ↦ True) (fun _ ↦ True) ∅ ∅ hβ hβ
      ({1} : Set (Fin 2)) (∅ : Set (Fin 2)) ({0} : Set (Fin 2)) ({0} : Set (Fin 2))
  refine ⟨hbench.2.1, hbench.2.2.1, hbench.2.2.2.2.2.1, hbench.2.2.2.2.2.2,
    ⟨σ, σ, rfl⟩, hprop3.1, hprop3.2.1, ?_, hprop3.2.2.2.2.1, hprop3.2.2.2.2.2.2.2.2⟩
  intro t
  simpa using hprop3.2.2.2.2.2.1 t

end Papers.arxiv_2607_06532
