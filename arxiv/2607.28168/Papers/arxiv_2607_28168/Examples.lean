module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanhao Zhao, "On Leader Selection for
   Strong Structural Controllability in Matrix-Weighted Networks", arXiv:2607.28168,
   https://arxiv.org/abs/2607.28168. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28168.Defs
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Optimization.Control.Controllability.Hautus
public import Mathlib.Basic.Real.Basic

/-!
# Numerical Examples and Exhaustive Verification (Topologies A, B, and C)

This module formalizes Section V of Lanhao Zhao, *On Leader Selection for Strong Structural
Controllability in Matrix-Weighted Networks* (`arXiv:2607.28168`):

1. **Global Parameters (`d = 2`)**: the uncoupled internal dynamic matrix `exampleDynMatrix`
   ($A = \begin{bmatrix} 0 & 1 \\ -1 & -2 \end{bmatrix}$) and the orthogonal basis matrices
   `exampleBasisB1` ($B_1 = I_2$) and `exampleBasisB2`
   ($B_2 = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$), certified linearly independent over
   `ℝ` (`exampleBasis_linearIndependent`, `exampleBasisDecomp`).
2. **Topology A (`Fin 4`, `fig:topology_A`)**: two disconnected basis layers (`0 → 1` on $B_1$,
   `2 → 3` on $B_2$) with structural source components `{0}` in $G_1$ and `{2}` in $G_2$; a
   single leader `{0}` traps `controllableDim ≤ 4 < 8`, whereas $V_{\mathrm{roots}} = \{0, 2\}$
   achieves full controllability `controllableDim = 8`.
3. **Topology B (`Fin 6`, `fig:topology_B`)**: a uniform bidirectional 6-node ring with edge weight
   $B_1 + B_2$; single leader `{0}` yields the 4-cell equitable partition
   `{{0}, {1, 5}, {2, 4}, {3}}` with Shannon entropy $\log 6 - \frac{2}{3}\log 2$ and
   `controllableDim ≤ 8 < 12`, adding the opposite node `{0, 3}` preserves the exact same 4-cell
   partition and entropy (zero entropy gain, `controllableDim ≤ 8`), whereas adding an adjacent
   node `{0, 1}` shatters all symmetries into 6 singletons with entropy $\log 6$ and full
   controllability `controllableDim = 12`.
4. **Topology C (`Fin 8`, `fig:topology_design`)**: an asymmetric cascaded grid (`0 → {1, 2, 3}`,
   `1 → 4`, `2 → 5`, `3 → 6`, `{4, 5, 6} → 7` on $B_1$, plus cross-couplings `1 → 5` and `3 → 5`
   on $B_2$); leaders `{0}` and `{0, 5}` yield the 6-cell equitable partition
   `{{0}, {1, 3}, {2}, {4, 6}, {5}, {7}}` (`controllableDim ≤ 12 < 16`, zero marginal cell gain
   for adding node `5`), whereas `{0, 1}` achieves the 8-singleton equitable partition
   (`8 * 2 = 16`).

## Main declarations

* `Papers.arxiv_2607_28168.exampleDynMatrix`, `Papers.arxiv_2607_28168.exampleBasisB1`,
  `Papers.arxiv_2607_28168.exampleBasisB2`,
  `Papers.arxiv_2607_28168.exampleBasis_linearIndependent`,
  `Papers.arxiv_2607_28168.exampleBasisDecomp`.
* `Papers.arxiv_2607_28168.IsVertexPartition`,
  `Papers.arxiv_2607_28168.IsGeneralizedEquitablePartition`.
* `Papers.arxiv_2607_28168.topologyAGraph`, `Papers.arxiv_2607_28168.topologyALayerWeights`,
  `Papers.arxiv_2607_28168.topologyA_controllableDim_singleton_le`,
  `Papers.arxiv_2607_28168.topologyA_isControllable_vRoots`,
  `Papers.arxiv_2607_28168.topologyA_controllableDim_vRoots`.
* `Papers.arxiv_2607_28168.topologyBGraph`, `Papers.arxiv_2607_28168.topologyBPartition0`,
  `Papers.arxiv_2607_28168.topologyBEntropy_singleLeader`,
  `Papers.arxiv_2607_28168.topologyBEntropy_oppositeLeaders`,
  `Papers.arxiv_2607_28168.topologyBEntropy_adjacentLeaders`,
  `Papers.arxiv_2607_28168.topologyB_isControllable_adjacentLeaders`,
  `Papers.arxiv_2607_28168.topologyB_controllableDim_adjacentLeaders`.
* `Papers.arxiv_2607_28168.topologyCGraph`, `Papers.arxiv_2607_28168.topologyCPartition0`,
  `Papers.arxiv_2607_28168.topologyCGraph_not_isControllable_unit`,
  `Papers.arxiv_2607_28168.topologyCGenericGraph`,
  `Papers.arxiv_2607_28168.topologyCGeneric_isControllable`,
  `Papers.arxiv_2607_28168.topologyCGeneric_controllableDim`.

## Source correspondence

Corresponds to `0730ldzxz.tex` (`arXiv:2607.28168`), Section V:
* Global parameters: Section V (`A`, `B_1`, `B_2`).
* Topology A: Section V.A (`fig:topology_A`).
* Topology B: Section V.B (`fig:topology_B`).
* Topology C: Section V.C (`fig:topology_design`).

## Formalization Notes

In Section V.C (`fig:topology_design`), setting every active edge scalar weight equal to `1`
(`topologyCGraph`) achieves the 8-singleton equitable partition (`8 * 2 = 16`) for `V_L = {0, 1}`,
but creates an exact spectral coincidence at $\lambda = -2$ because $A - d_2 = A - d_3 = A - I_2$
share the left eigenvector $(1, 1)$ (`topologyCGraph_not_isControllable_unit`). Perturbing two
$B_1$-weights (`w 0 3 0 = 2`, `w 0 6 3 = 2`) within the exact same layer support
(`topologyCGenericGraph`) breaks the spectral coincidence and achieves full controllability
(`controllableDim = 16`, `topologyCGeneric_isControllable`).
-/

public section

namespace Papers.arxiv_2607_28168

open scoped BigOperators Kronecker
open Finset Matrix

/-! ### 1. Global Parameters (`d = 2`) -/

section GlobalParameters

/-- Uncoupled agent dynamics matrix $A = \begin{bmatrix} 0 & 1 \\ -1 & -2 \end{bmatrix}$
used across all Section V numerical examples. -/
def exampleDynMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then -1
    else if i = 1 ∧ j = 1 then -2
    else 0

/-- First interaction basis matrix $B_1 = I_2 = \begin{bmatrix} 1 & 0 \\ 0 & 1 \end{bmatrix}$. -/
def exampleBasisB1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 0

/-- Second interaction basis matrix $B_2 = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$. -/
def exampleBasisB2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- The two basis matrices `exampleBasisB1` and `exampleBasisB2` are linearly independent over `ℝ`.
-/
theorem exampleBasis_linearIndependent :
    LinearIndependent ℝ ![exampleBasisB1, exampleBasisB2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h00 := congrFun (congrFun hc 0) 0
  have h01 := congrFun (congrFun hc 0) 1
  fin_cases i
  · simpa [Fin.sum_univ_two, exampleBasisB1, exampleBasisB2] using h00
  · simpa [Fin.sum_univ_two, exampleBasisB1, exampleBasisB2] using h01

/-- Bundled basis decomposition `{B₁, B₂}` of dimension `2` over `Fin 2`. -/
def exampleBasisDecomp : BasisDecomp 2 (Fin 2) where
  basis := ![exampleBasisB1, exampleBasisB2]
  linearIndependent := exampleBasis_linearIndependent

end GlobalParameters

/-! ### 2. Partition Predicates and Shared Controllability Helpers -/

section SharedHelpers

/-- A collection of vertex subsets `cells : Finset (Finset V)` is a partition of `V` when its
cells are nonempty, pairwise disjoint, and cover `Finset.univ`. -/
def IsVertexPartition {V : Type*} [Fintype V] [DecidableEq V]
    (cells : Finset (Finset V)) : Prop :=
  (∀ c ∈ cells, c.Nonempty) ∧
    (cells : Set (Finset V)).PairwiseDisjoint id ∧
    cells.biUnion id = Finset.univ

/-- A family of vertex cells `cells : Finset (Finset V)` is a generalized equitable partition of `G`
when any two nodes `r, s` in the same cell `c₁ ∈ cells` have identical aggregate incoming matrix
weights from every cell `c₂ ∈ cells`. -/
def IsGeneralizedEquitablePartition {V : Type*} {d : ℕ}
    (G : MatrixWeightedGraph V d) (cells : Finset (Finset V)) : Prop :=
  ∀ c₁ ∈ cells, ∀ c₂ ∈ cells, ∀ r ∈ c₁, ∀ s ∈ c₁,
    ∑ t ∈ c₂, G.weight r t = ∑ t ∈ c₂, G.weight s t

/-- The discrete partition into singletons is always a generalized equitable partition. -/
theorem isGeneralizedEquitablePartition_singletons {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (G : MatrixWeightedGraph V d) :
    IsGeneralizedEquitablePartition G (Finset.univ.image singleton) := by
  intro c₁ hc₁ c₂ _ r hr s hs
  rcases Finset.mem_image.mp hc₁ with ⟨x, _, rfl⟩
  rw [Finset.mem_singleton.mp hr, Finset.mem_singleton.mp hs]

private theorem controllableDim_le_of_invariant_equiv {V : Type*} [Fintype V] [DecidableEq V]
    {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {G : MatrixWeightedGraph V d}
    {leaders : Finset V} (S : Submodule ℝ (V × Fin d → ℝ))
    (e : S ≃ₗ[ℝ] (Fin k × Fin d → ℝ))
    (hM : ∀ u : V × Fin d → ℝ, (leaderInputMatrix (d := d) leaders *ᵥ u) ∈ S)
    (hL : ∀ x ∈ S, ((G.stateMatrix A) *ᵥ x) ∈ S) :
    controllableDim A G leaders ≤ k * d := by
  have hpow : ∀ (m : ℕ) (u : V × Fin d → ℝ),
      (((G.stateMatrix A) ^ m * leaderInputMatrix (d := d) leaders) *ᵥ u) ∈ S := by
    intro m
    induction m with
    | zero =>
      intro u
      simpa using hM u
    | succ m ih =>
      intro u
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      exact hL _ (ih u)
  have hle : controllableSubspace A G leaders ≤ S := by
    rintro _ ⟨w, rfl⟩
    have hsum :
        Matrix.controllabilityMatrix (G.stateMatrix A) (leaderInputMatrix leaders) *ᵥ w =
          ∑ t : Fin (Fintype.card (V × Fin d)),
            ((G.stateMatrix A) ^ (t : ℕ) * leaderInputMatrix (d := d) leaders) *ᵥ
              fun q ↦ w (t, q) := by
      ext p
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]
    rw [Matrix.mulVecLin_apply, hsum]
    exact Submodule.sum_mem S fun t _ ↦ hpow (t : ℕ) _
  have hfin : Module.finrank ℝ S = k * d := by
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  calc
    controllableDim A G leaders =
        Module.finrank ℝ (controllableSubspace A G leaders) := rfl
    _ ≤ Module.finrank ℝ S := Submodule.finrank_mono hle
    _ = k * d := hfin

private lemma pbh_leader_coord_eq_zero {n : ℕ} {leaders : Finset (Fin n)}
    {v : Fin n × Fin 2 → ℂ}
    (hM : ((leaderInputMatrix (d := 2) leaders)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = 0)
    {i : Fin n} (hi : i ∈ leaders) (α : Fin 2) :
    v (i, α) = 0 := by
  have h0 := congrFun hM (i, α)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
    leaderInputMatrix_apply, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single (i, α)
    (fun q _ hq ↦ by
      have hne : ¬ (q.1 ∈ leaders ∧ q = (i, α)) := fun h ↦ hq h.2
      simp [hne])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))] at h0
  simpa [hi] using h0

end SharedHelpers

/-! ### 3. Topology A: Independent Layer Reachability (`Fin 4`, `fig:topology_A`) -/

section TopologyA

/-- Four-node matrix-weighted network for Topology A (`fig:topology_A`): edge `0 → 1` carries
weight `exampleBasisB1`, edge `2 → 3` carries `exampleBasisB2`, and all other edges vanish. -/
def topologyAGraph : MatrixWeightedGraph (Fin 4) 2 where
  weight i j :=
    if i = 1 ∧ j = 0 then exampleBasisB1
    else if i = 3 ∧ j = 2 then exampleBasisB2
    else 0
  weight_diag v := by fin_cases v <;> rfl

/-- Two-layer scalar decomposition of `topologyAGraph` along `{B₁, B₂}`. -/
def topologyALayerWeights : Fin 2 → Fin 4 → Fin 4 → ℝ
  | 0, 1, 0 => 1
  | 1, 3, 2 => 1
  | _, _, _ => 0

/-- `topologyALayerWeights` decomposes `topologyAGraph` over `exampleBasisDecomp`. -/
theorem topologyA_isLayerDecomp :
    IsLayerDecomp exampleBasisDecomp topologyALayerWeights topologyAGraph := by
  intro i j
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [topologyAGraph, topologyALayerWeights, exampleBasisDecomp, exampleBasisB1,
      exampleBasisB2, Fin.sum_univ_two]

/-- In layer `0` ($G_1$), `(0, 1)` is the unique directed edge. -/
theorem topologyA_layer0_adj_iff (j i : Fin 4) :
    (layerDigraph topologyALayerWeights 0).Adj j i ↔ j = 0 ∧ i = 1 := by
  fin_cases j <;> fin_cases i <;> simp [layerDigraph_adj, topologyALayerWeights]

/-- In layer `1` ($G_2$), `(2, 3)` is the unique directed edge. -/
theorem topologyA_layer1_adj_iff (j i : Fin 4) :
    (layerDigraph topologyALayerWeights 1).Adj j i ↔ j = 2 ∧ i = 3 := by
  fin_cases j <;> fin_cases i <;> simp [layerDigraph_adj, topologyALayerWeights]

/-- In layer `0` ($G_1$), vertex `0` forms a singleton strongly connected component that is a
structural source component (`SSC-1 = {0}`). -/
theorem topologyA_layer0_ssc :
    IsStructuralSourceComponent (layerDigraph topologyALayerWeights 0)
      (@Quiver.StronglyConnectedComponent.mk (Fin 4)
        ⟨(layerDigraph topologyALayerWeights 0).AdjHom⟩ 0) := by
  rw [isStructuralSourceComponent_iff]
  intro u v hv huv
  rw [Digraph.stronglyConnectedComponent_mk_eq_mk_iff] at hv
  have hv0 : v = 0 := by
    rcases hv.1 with _ | ⟨_, hadj⟩
    · rfl
    · exact absurd ((topologyA_layer0_adj_iff _ _).mp hadj).2 (by decide)
  subst hv0
  exact absurd ((topologyA_layer0_adj_iff _ _).mp huv).2 (by decide)

/-- In layer `0` ($G_1$), nodes `2` and `3` are unreachable from node `0`. -/
theorem topologyA_layer0_unreachable :
    ¬ Relation.ReflTransGen (layerDigraph topologyALayerWeights 0).Adj 0 2 ∧
      ¬ Relation.ReflTransGen (layerDigraph topologyALayerWeights 0).Adj 0 3 := by
  have hreach : ∀ x : Fin 4,
      Relation.ReflTransGen (layerDigraph topologyALayerWeights 0).Adj 0 x →
        x = 0 ∨ x = 1 := by
    intro x hx
    induction hx with
    | refl => exact Or.inl rfl
    | tail _ hadj _ => exact Or.inr ((topologyA_layer0_adj_iff _ _).mp hadj).2
  exact ⟨fun h ↦ by rcases hreach 2 h with h0 | h1 <;> contradiction,
    fun h ↦ by rcases hreach 3 h with h0 | h1 <;> contradiction⟩

/-- In layer `1` ($G_2$), vertex `2` forms a singleton strongly connected component that is a
structural source component (`SSC-2 = {2}`). -/
theorem topologyA_layer1_ssc :
    IsStructuralSourceComponent (layerDigraph topologyALayerWeights 1)
      (@Quiver.StronglyConnectedComponent.mk (Fin 4)
        ⟨(layerDigraph topologyALayerWeights 1).AdjHom⟩ 2) := by
  rw [isStructuralSourceComponent_iff]
  intro u v hv huv
  rw [Digraph.stronglyConnectedComponent_mk_eq_mk_iff] at hv
  have hv2 : v = 2 := by
    rcases hv.1 with _ | ⟨_, hadj⟩
    · rfl
    · exact absurd ((topologyA_layer1_adj_iff _ _).mp hadj).2 (by decide)
  subst hv2
  exact absurd ((topologyA_layer1_adj_iff _ _).mp huv).2 (by decide)

/-- In layer `1` ($G_2$), nodes `0` and `1` are unreachable from node `2`. -/
theorem topologyA_layer1_unreachable :
    ¬ Relation.ReflTransGen (layerDigraph topologyALayerWeights 1).Adj 2 0 ∧
      ¬ Relation.ReflTransGen (layerDigraph topologyALayerWeights 1).Adj 2 1 := by
  have hreach : ∀ x : Fin 4,
      Relation.ReflTransGen (layerDigraph topologyALayerWeights 1).Adj 2 x →
        x = 2 ∨ x = 3 := by
    intro x hx
    induction hx with
    | refl => exact Or.inl rfl
    | tail _ hadj _ => exact Or.inr ((topologyA_layer1_adj_iff _ _).mp hadj).2
  exact ⟨fun h ↦ by rcases hreach 0 h with h2 | h3 <;> contradiction,
    fun h ↦ by rcases hreach 1 h with h2 | h3 <;> contradiction⟩

private def topologyASubspace0 : Submodule ℝ (Fin 4 × Fin 2 → ℝ) where
  carrier := {v | ∀ α : Fin 2, v (2, α) = 0 ∧ v (3, α) = 0}
  zero_mem' _ := ⟨rfl, rfl⟩
  add_mem' ha hb α := ⟨by simp [(ha α).1, (hb α).1], by simp [(ha α).2, (hb α).2]⟩
  smul_mem' _ {_} ha α := ⟨by simp [(ha α).1], by simp [(ha α).2]⟩

private def topologyASubspace0Equiv : topologyASubspace0 ≃ₗ[ℝ] (Fin 2 × Fin 2 → ℝ) where
  toFun x b := x.1 (if b.1 = 0 then 0 else 1, b.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun p ↦ if p.1 = 0 then w (0, p.2) else if p.1 = 1 then w (1, p.2) else 0,
    fun _ ↦ ⟨rfl, rfl⟩⟩
  left_inv x := by
    ext ⟨i, α⟩
    fin_cases i <;> simp [x.2 α]
  right_inv w := by
    ext ⟨b, α⟩
    fin_cases b <;> rfl

/-- With single leader `{0}`, Topology A is uncontrollable: `controllableDim ≤ 4 < 8` because
the `B₂`-component `{2, 3}` is isolated from `{0}`. -/
theorem topologyA_controllableDim_singleton_le :
    controllableDim exampleDynMatrix topologyAGraph {0} ≤ 4 := by
  refine (controllableDim_le_of_invariant_equiv topologyASubspace0 topologyASubspace0Equiv
    (fun u α ↦ ⟨by simp [leaderInputMatrix_mulVec], by simp [leaderInputMatrix_mulVec]⟩)
    (fun x hx α ↦ ?_)).trans (by norm_num)
  have h2 := hx 0
  have h3 := hx 1
  fin_cases α <;>
    simp only [Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two,
      MatrixWeightedGraph.stateMatrix_apply, MatrixWeightedGraph.blockInDegree_def,
      topologyAGraph, exampleDynMatrix, exampleBasisB1, exampleBasisB2] <;>
    simp [h2.1, h2.2, h3.1, h3.2]

private lemma topologyA_pbh_row (v : Fin 4 × Fin 2 → ℂ) (j : Fin 4) (β : Fin 2) :
    (((topologyAGraph.stateMatrix exampleDynMatrix)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) (j, β) =
      ∑ i : Fin 4, ∑ α : Fin 2,
        algebraMap ℝ ℂ (topologyAGraph.stateMatrix exampleDynMatrix (i, α) (j, β)) * v (i, α) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- With `vRoots = {0, 2}`, Topology A is controllable over `ℝ`. -/
theorem topologyA_isControllable_vRoots :
    Matrix.IsControllable (topologyAGraph.stateMatrix exampleDynMatrix)
      (leaderInputMatrix ({0, 2} : Finset (Fin 4))) := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv heig hM
  have hv00 : v (0, 0) = 0 := pbh_leader_coord_eq_zero hM (by decide) 0
  have hv01 : v (0, 1) = 0 := pbh_leader_coord_eq_zero hM (by decide) 1
  have hv20 : v (2, 0) = 0 := pbh_leader_coord_eq_zero hM (by decide) 0
  have hv21 : v (2, 1) = 0 := pbh_leader_coord_eq_zero hM (by decide) 1
  have h00 := congrFun heig (0, 0)
  have h01 := congrFun heig (0, 1)
  have h20 := congrFun heig (2, 0)
  have h21 := congrFun heig (2, 1)
  rw [topologyA_pbh_row] at h00 h01 h20 h21
  have hv10 : v (1, 0) = 0 := by
    simpa [Fin.sum_univ_four, Fin.sum_univ_two, topologyAGraph, exampleDynMatrix,
      exampleBasisB1, exampleBasisB2, hv00, hv01] using h00
  have hv11 : v (1, 1) = 0 := by
    simpa [Fin.sum_univ_four, Fin.sum_univ_two, topologyAGraph, exampleDynMatrix,
      exampleBasisB1, exampleBasisB2, hv00, hv01] using h01
  have hv31 : v (3, 1) = 0 := by
    simpa [Fin.sum_univ_four, Fin.sum_univ_two, topologyAGraph, exampleDynMatrix,
      exampleBasisB1, exampleBasisB2, hv20, hv21] using h20
  have hv30 : v (3, 0) = 0 := by
    simpa [Fin.sum_univ_four, Fin.sum_univ_two, topologyAGraph, exampleDynMatrix,
      exampleBasisB1, exampleBasisB2, hv20, hv21] using h21
  apply hv
  ext ⟨i, α⟩
  fin_cases i <;> fin_cases α <;> simp [hv00, hv01, hv10, hv11, hv20, hv21, hv30, hv31]

/-- With `vRoots = {0, 2}`, Topology A achieves full controllable dimension `8`. -/
theorem topologyA_controllableDim_vRoots :
    controllableDim exampleDynMatrix topologyAGraph {0, 2} = 8 := by
  have hfull := (Matrix.controllabilityRank_eq_card_iff_isControllable _ _).mpr
    topologyA_isControllable_vRoots
  simpa [controllableDim_def] using hfull

end TopologyA

/-! ### 4. Topology B: Highly Symmetric 6-Node Ring (`Fin 6`, `fig:topology_B`) -/

section TopologyB

/-- Six-node bidirectional ring network for Topology B (`fig:topology_B`): adjacent ring pairs
`i + 1 = j ∨ j + 1 = i` carry weight `exampleBasisB1 + exampleBasisB2`, and all other pairs vanish.
-/
def topologyBGraph : MatrixWeightedGraph (Fin 6) 2 where
  weight i j := if i + 1 = j ∨ j + 1 = i then exampleBasisB1 + exampleBasisB2 else 0
  weight_diag v := by fin_cases v <;> rfl

/-- Four-cell bilateral-symmetry partition `{{0}, {1, 5}, {2, 4}, {3}}` for leader `{0}`. -/
def topologyBPartition0 : Finset (Finset (Fin 6)) :=
  {{0}, {1, 5}, {2, 4}, {3}}

/-- Four-cell partition `{{0}, {3}, {1, 5}, {2, 4}}` for opposite leaders `{0, 3}`. -/
def topologyBPartition03 : Finset (Finset (Fin 6)) :=
  {{0}, {3}, {1, 5}, {2, 4}}

/-- Six-singleton partition `{{0}, {1}, {2}, {3}, {4}, {5}}` for adjacent leaders `{0, 1}`. -/
def topologyBSingletonPartition : Finset (Finset (Fin 6)) :=
  Finset.univ.image singleton

/-- `topologyBPartition0` is a 4-cell partition of `Fin 6`. -/
theorem topologyBPartition0_isPartition :
    IsVertexPartition topologyBPartition0 ∧ topologyBPartition0.card = 4 := by
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  simp [topologyBPartition0, Set.PairwiseDisjoint, Set.Pairwise,
    Finset.disjoint_left]

/-- `topologyBPartition0` is a generalized equitable partition of `topologyBGraph`. -/
theorem topologyBPartition0_equitable :
    IsGeneralizedEquitablePartition topologyBGraph topologyBPartition0 := by
  intro c₁ hc₁ c₂ hc₂ r hr s hs
  simp only [topologyBPartition0, Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
  rcases hc₁ with rfl | rfl | rfl | rfl <;>
    rcases hc₂ with rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs <;>
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [topologyBGraph, exampleBasisB1, exampleBasisB2]

/-- `topologyBPartition03` coincides with `topologyBPartition0` and remains a 4-cell generalized
equitable partition of `topologyBGraph`. -/
theorem topologyBPartition03_equitable :
    IsGeneralizedEquitablePartition topologyBGraph topologyBPartition03 ∧
      topologyBPartition03.card = 4 := by
  have heq : topologyBPartition03 = topologyBPartition0 := by decide
  rw [heq]
  exact ⟨topologyBPartition0_equitable, by decide⟩

/-- `topologyBSingletonPartition` is a 6-cell generalized equitable partition of `topologyBGraph`.
-/
theorem topologyBSingletonPartition_equitable :
    IsGeneralizedEquitablePartition topologyBGraph topologyBSingletonPartition ∧
      topologyBSingletonPartition.card = 6 :=
  ⟨isGeneralizedEquitablePartition_singletons topologyBGraph, by decide⟩

/-- Baseline Shannon entropy for `leaders = {0}` on Topology B equals
$\log 6 - \frac{2}{3} \log 2$. -/
theorem topologyBEntropy_singleLeader :
    InformationTheory.finiteShannonEntropy (![1 / 6, 2 / 6, 2 / 6, 1 / 6] : Fin 4 → ℝ) =
      Real.log 6 - (2 / 3) * Real.log 2 := by
  let p : Fin 4 → ℝ := ![1 / 6, 2 / 6, 2 / 6, 1 / 6]
  have hp0 : p 0 = 1 / 6 := rfl
  have hp1 : p 1 = 2 / 6 := rfl
  have hp2 : p 2 = 2 / 6 := rfl
  have hp3 : p 3 = 1 / 6 := rfl
  change InformationTheory.finiteShannonEntropy p = _
  rw [InformationTheory.finiteShannonEntropy_def, Fin.sum_univ_four, hp0, hp1, hp2, hp3]
  have h16 : Real.log (1 / 6 : ℝ) = -Real.log 6 := by
    rw [one_div, Real.log_inv]
  have h26 : Real.log (2 / 6 : ℝ) = Real.log 2 - Real.log 6 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  rw [h16, h26]
  ring

/-- Adding opposite leader `3` (`leaders = {0, 3}`) leaves the Shannon entropy unchanged at
$\log 6 - \frac{2}{3} \log 2$ (zero marginal entropy gain). -/
theorem topologyBEntropy_oppositeLeaders :
    InformationTheory.finiteShannonEntropy (![1 / 6, 1 / 6, 2 / 6, 2 / 6] : Fin 4 → ℝ) =
      Real.log 6 - (2 / 3) * Real.log 2 := by
  let p : Fin 4 → ℝ := ![1 / 6, 1 / 6, 2 / 6, 2 / 6]
  have hp0 : p 0 = 1 / 6 := rfl
  have hp1 : p 1 = 1 / 6 := rfl
  have hp2 : p 2 = 2 / 6 := rfl
  have hp3 : p 3 = 2 / 6 := rfl
  change InformationTheory.finiteShannonEntropy p = _
  rw [InformationTheory.finiteShannonEntropy_def, Fin.sum_univ_four, hp0, hp1, hp2, hp3]
  have h16 : Real.log (1 / 6 : ℝ) = -Real.log 6 := by
    rw [one_div, Real.log_inv]
  have h26 : Real.log (2 / 6 : ℝ) = Real.log 2 - Real.log 6 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  rw [h16, h26]
  ring

/-- Adding adjacent leader `1` (`leaders = {0, 1}`) achieves the theoretical maximum Shannon
entropy $\log 6$. -/
theorem topologyBEntropy_adjacentLeaders :
    InformationTheory.finiteShannonEntropy (fun _ : Fin 6 ↦ (1 / 6 : ℝ)) = Real.log 6 := by
  rw [InformationTheory.finiteShannonEntropy_def, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, one_div, Real.log_inv]
  ring

private def topologyBSubspace : Submodule ℝ (Fin 6 × Fin 2 → ℝ) where
  carrier := {v | ∀ α : Fin 2, v (1, α) = v (5, α) ∧ v (2, α) = v (4, α)}
  zero_mem' _ := ⟨rfl, rfl⟩
  add_mem' ha hb α := ⟨by simp [(ha α).1, (hb α).1], by simp [(ha α).2, (hb α).2]⟩
  smul_mem' _ {_} ha α := ⟨by simp [(ha α).1], by simp [(ha α).2]⟩

private def topologyBSubspaceEquiv : topologyBSubspace ≃ₗ[ℝ] (Fin 4 × Fin 2 → ℝ) where
  toFun x b := x.1 (⟨b.1.1, by omega⟩, b.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun p ↦
    if p.1 = 0 then w (0, p.2)
    else if p.1 = 1 ∨ p.1 = 5 then w (1, p.2)
    else if p.1 = 2 ∨ p.1 = 4 then w (2, p.2)
    else w (3, p.2), fun _ ↦ ⟨rfl, rfl⟩⟩
  left_inv x := by
    ext ⟨i, α⟩
    fin_cases i <;> simp [x.2 α]
  right_inv w := by
    ext ⟨b, α⟩
    fin_cases b <;> rfl

private lemma topologyBSubspace_invariant (x : Fin 6 × Fin 2 → ℝ) (hx : x ∈ topologyBSubspace) :
    ((topologyBGraph.stateMatrix exampleDynMatrix) *ᵥ x) ∈ topologyBSubspace := by
  have h0 := hx 0
  have h1 := hx 1
  intro α
  fin_cases α <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_six, Fin.sum_univ_two,
      MatrixWeightedGraph.stateMatrix_apply, MatrixWeightedGraph.blockInDegree_def,
      topologyBGraph, exampleDynMatrix, exampleBasisB1, exampleBasisB2, h0.1, h0.2, h1.1, h1.2] <;>
    constructor <;> ring

/-- With single leader `{0}`, Topology B has `controllableDim ≤ 8 < 12`. -/
theorem topologyB_controllableDim_singleLeader_le :
    controllableDim exampleDynMatrix topologyBGraph {0} ≤ 4 * 2 := by
  refine controllableDim_le_of_invariant_equiv topologyBSubspace topologyBSubspaceEquiv
    (fun u α ↦ ⟨by simp [leaderInputMatrix_mulVec], by simp [leaderInputMatrix_mulVec]⟩)
    topologyBSubspace_invariant

/-- With opposite leaders `{0, 3}`, Topology B remains trapped inside the exact same 8-dimensional
bilateral symmetry subspace (`controllableDim ≤ 8 < 12`). -/
theorem topologyB_controllableDim_oppositeLeaders_le :
    controllableDim exampleDynMatrix topologyBGraph {0, 3} ≤ 4 * 2 := by
  refine controllableDim_le_of_invariant_equiv topologyBSubspace topologyBSubspaceEquiv
    (fun u α ↦ ⟨by simp [leaderInputMatrix_mulVec], by simp [leaderInputMatrix_mulVec]⟩)
    topologyBSubspace_invariant

private lemma topologyB_pbh_row (v : Fin 6 × Fin 2 → ℂ) (j : Fin 6) (β : Fin 2) :
    (((topologyBGraph.stateMatrix exampleDynMatrix)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) (j, β) =
      ∑ i : Fin 6, ∑ α : Fin 2,
        algebraMap ℝ ℂ (topologyBGraph.stateMatrix exampleDynMatrix (i, α) (j, β)) * v (i, α) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- With adjacent leaders `{0, 1}`, Topology B is completely controllable over `ℝ`. -/
theorem topologyB_isControllable_adjacentLeaders :
    Matrix.IsControllable (topologyBGraph.stateMatrix exampleDynMatrix)
      (leaderInputMatrix ({0, 1} : Finset (Fin 6))) := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv heig hM
  have hv00 : v (0, 0) = 0 := pbh_leader_coord_eq_zero hM (by decide) 0
  have hv01 : v (0, 1) = 0 := pbh_leader_coord_eq_zero hM (by decide) 1
  have hv10 : v (1, 0) = 0 := pbh_leader_coord_eq_zero hM (by decide) 0
  have hv11 : v (1, 1) = 0 := pbh_leader_coord_eq_zero hM (by decide) 1
  have hstep : ∀ (j : Fin 6), v (j, 0) = 0 → v (j, 1) = 0 →
      (((topologyBGraph.stateMatrix exampleDynMatrix)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) (j, 0) = 0 ∧
      (((topologyBGraph.stateMatrix exampleDynMatrix)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) (j, 1) = 0 := by
    intro j hj0 hj1
    exact ⟨by rw [congrFun heig (j, 0), Pi.smul_apply, hj0, smul_zero],
      by rw [congrFun heig (j, 1), Pi.smul_apply, hj1, smul_zero]⟩
  have ⟨h10, h11⟩ := hstep 1 hv10 hv11
  rw [topologyB_pbh_row] at h10 h11
  simp only [Fin.sum_univ_six, Fin.sum_univ_two, topologyBGraph, exampleDynMatrix,
    exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at h10 h11
  norm_num at h10 h11
  have hv20 : v (2, 0) = 0 := by linear_combination (1 / 2 : ℂ) * (h10 + h11)
  have hv21 : v (2, 1) = 0 := by linear_combination (1 / 2 : ℂ) * (h11 - h10)
  have ⟨h20, h21⟩ := hstep 2 hv20 hv21
  rw [topologyB_pbh_row] at h20 h21
  simp only [Fin.sum_univ_six, Fin.sum_univ_two, topologyBGraph, exampleDynMatrix,
    exampleBasisB1, exampleBasisB2, hv10, hv11, hv20, hv21] at h20 h21
  norm_num at h20 h21
  have hv30 : v (3, 0) = 0 := by linear_combination (1 / 2 : ℂ) * (h20 + h21)
  have hv31 : v (3, 1) = 0 := by linear_combination (1 / 2 : ℂ) * (h21 - h20)
  have ⟨h30, h31⟩ := hstep 3 hv30 hv31
  rw [topologyB_pbh_row] at h30 h31
  simp only [Fin.sum_univ_six, Fin.sum_univ_two, topologyBGraph, exampleDynMatrix,
    exampleBasisB1, exampleBasisB2, hv20, hv21, hv30, hv31] at h30 h31
  norm_num at h30 h31
  have hv40 : v (4, 0) = 0 := by linear_combination (1 / 2 : ℂ) * (h30 + h31)
  have hv41 : v (4, 1) = 0 := by linear_combination (1 / 2 : ℂ) * (h31 - h30)
  have ⟨h40, h41⟩ := hstep 4 hv40 hv41
  rw [topologyB_pbh_row] at h40 h41
  simp only [Fin.sum_univ_six, Fin.sum_univ_two, topologyBGraph, exampleDynMatrix,
    exampleBasisB1, exampleBasisB2, hv30, hv31, hv40, hv41] at h40 h41
  norm_num at h40 h41
  have hv50 : v (5, 0) = 0 := by linear_combination (1 / 2 : ℂ) * (h40 + h41)
  have hv51 : v (5, 1) = 0 := by linear_combination (1 / 2 : ℂ) * (h41 - h40)
  apply hv
  ext ⟨i, α⟩
  fin_cases i <;> fin_cases α <;>
    simp [hv00, hv01, hv10, hv11, hv20, hv21, hv30, hv31, hv40, hv41, hv50, hv51]

/-- With adjacent leaders `{0, 1}`, Topology B achieves full controllable dimension `12`. -/
theorem topologyB_controllableDim_adjacentLeaders :
    controllableDim exampleDynMatrix topologyBGraph {0, 1} = 12 := by
  have hfull := (Matrix.controllabilityRank_eq_card_iff_isControllable _ _).mpr
    topologyB_isControllable_adjacentLeaders
  simpa [controllableDim_def] using hfull

end TopologyB

/-! ### 5. Topology C: Asymmetric Cascaded Grid (`Fin 8`, `fig:topology_design`) -/

section TopologyC

/-- Eight-node asymmetric cascaded network for Topology C (`fig:topology_design`):
`0 → {1, 2, 3}`, `1 → 4`, `2 → 5`, `3 → 6`, `{4, 5, 6} → 7` carry weight `exampleBasisB1`,
cross-couplings `1 → 5` and `3 → 5` carry weight `exampleBasisB2`, and all other pairs vanish. -/
def topologyCGraph : MatrixWeightedGraph (Fin 8) 2 where
  weight i j :=
    if (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) ∨
       (j = 1 ∧ i = 4) ∨ (j = 2 ∧ i = 5) ∨ (j = 3 ∧ i = 6) ∨
       ((j = 4 ∨ j = 5 ∨ j = 6) ∧ i = 7) then exampleBasisB1
    else if (j = 1 ∨ j = 3) ∧ i = 5 then exampleBasisB2
    else 0
  weight_diag v := by fin_cases v <;> rfl

/-- Two-layer scalar decomposition of `topologyCGraph` along `{B₁, B₂}`. -/
def topologyCLayerWeights : Fin 2 → Fin 8 → Fin 8 → ℝ
  | 0, i, j =>
    if (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) ∨
       (j = 1 ∧ i = 4) ∨ (j = 2 ∧ i = 5) ∨ (j = 3 ∧ i = 6) ∨
       ((j = 4 ∨ j = 5 ∨ j = 6) ∧ i = 7) then 1 else 0
  | 1, i, j => if (j = 1 ∨ j = 3) ∧ i = 5 then 1 else 0

/-- `topologyCLayerWeights` decomposes `topologyCGraph` over `exampleBasisDecomp`. -/
theorem topologyC_isLayerDecomp :
    IsLayerDecomp exampleBasisDecomp topologyCLayerWeights topologyCGraph := by
  intro i j
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [topologyCGraph, topologyCLayerWeights, exampleBasisDecomp, exampleBasisB1,
      exampleBasisB2, Fin.sum_univ_two]

/-- Six-cell equitable partition `{{0}, {1, 3}, {2}, {4, 6}, {5}, {7}}` for leaders `{0}` and
`{0, 5}` on Topology C. -/
def topologyCPartition0 : Finset (Finset (Fin 8)) :=
  {{0}, {1, 3}, {2}, {4, 6}, {5}, {7}}

/-- Eight-singleton partition `{{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}}` for leaders `{0, 1}` on
Topology C. -/
def topologyCSingletonPartition : Finset (Finset (Fin 8)) :=
  Finset.univ.image singleton

/-- `topologyCPartition0` is a 6-cell partition of `Fin 8`. -/
theorem topologyCPartition0_isPartition :
    IsVertexPartition topologyCPartition0 ∧ topologyCPartition0.card = 6 := by
  refine ⟨⟨?_, ?_, ?_⟩, by decide⟩
  · intro c hc
    simp only [topologyCPartition0, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp [topologyCPartition0, Set.PairwiseDisjoint, Set.Pairwise,
      Finset.disjoint_left]
  · ext x
    fin_cases x <;> simp [topologyCPartition0]

/-- `topologyCPartition0` is a generalized equitable partition of `topologyCGraph` (serving both
`leaders = {0}` and `leaders = {0, 5}` with zero marginal cell gain). -/
theorem topologyCPartition0_equitable :
    IsGeneralizedEquitablePartition topologyCGraph topologyCPartition0 := by
  intro c₁ hc₁ c₂ hc₂ r hr s hs
  simp only [topologyCPartition0, Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
  rcases hc₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs <;>
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [topologyCGraph, exampleBasisB1, exampleBasisB2]

/-- `topologyCSingletonPartition` is an 8-cell generalized equitable partition of `topologyCGraph`
(`8 * 2 = 16 = nd`). -/
theorem topologyCSingletonPartition_equitable :
    IsGeneralizedEquitablePartition topologyCGraph topologyCSingletonPartition ∧
      topologyCSingletonPartition.card = 8 :=
  ⟨isGeneralizedEquitablePartition_singletons topologyCGraph, by decide⟩

private def topologyCSubspace : Submodule ℝ (Fin 8 × Fin 2 → ℝ) where
  carrier := {v | ∀ α : Fin 2, v (1, α) = v (3, α) ∧ v (4, α) = v (6, α)}
  zero_mem' _ := ⟨rfl, rfl⟩
  add_mem' ha hb α := ⟨by simp [(ha α).1, (hb α).1], by simp [(ha α).2, (hb α).2]⟩
  smul_mem' _ {_} ha α := ⟨by simp [(ha α).1], by simp [(ha α).2]⟩

private def topologyCSubspaceEquiv : topologyCSubspace ≃ₗ[ℝ] (Fin 6 × Fin 2 → ℝ) where
  toFun x b :=
    let idx : Fin 8 := match b.1.1 with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 4
      | 4 => 5
      | _ => 7
    x.1 (idx, b.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun p ↦
    if p.1 = 0 then w (0, p.2)
    else if p.1 = 1 ∨ p.1 = 3 then w (1, p.2)
    else if p.1 = 2 then w (2, p.2)
    else if p.1 = 4 ∨ p.1 = 6 then w (3, p.2)
    else if p.1 = 5 then w (4, p.2)
    else w (5, p.2), fun _ ↦ ⟨rfl, rfl⟩⟩
  left_inv x := by
    ext ⟨i, α⟩
    fin_cases i <;> simp [x.2 α]
  right_inv w := by
    ext ⟨b, α⟩
    fin_cases b <;> rfl

private lemma topologyCSubspace_invariant (x : Fin 8 × Fin 2 → ℝ) (hx : x ∈ topologyCSubspace) :
    ((topologyCGraph.stateMatrix exampleDynMatrix) *ᵥ x) ∈ topologyCSubspace := by
  have h0 := hx 0
  have h1 := hx 1
  intro α
  fin_cases α <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_eight, Fin.sum_univ_two,
      MatrixWeightedGraph.stateMatrix_apply, MatrixWeightedGraph.blockInDegree_def,
      topologyCGraph, exampleDynMatrix, exampleBasisB1, exampleBasisB2, h0.1, h0.2, h1.1, h1.2]

/-- With single leader `{0}`, Topology C has `controllableDim ≤ 12 < 16`. -/
theorem topologyC_controllableDim_singleLeader_le :
    controllableDim exampleDynMatrix topologyCGraph {0} ≤ 6 * 2 := by
  refine controllableDim_le_of_invariant_equiv topologyCSubspace topologyCSubspaceEquiv
    (fun u α ↦ ⟨by simp [leaderInputMatrix_mulVec], by simp [leaderInputMatrix_mulVec]⟩)
    topologyCSubspace_invariant

/-- Adding leader `5` (node `6` in 1-based indexing) yields zero marginal cell gain and leaves
`controllableDim ≤ 12 < 16`. -/
theorem topologyC_controllableDim_middleLeader_le :
    controllableDim exampleDynMatrix topologyCGraph {0, 5} ≤ 6 * 2 := by
  refine controllableDim_le_of_invariant_equiv topologyCSubspace topologyCSubspaceEquiv
    (fun u α ↦ ⟨by simp [leaderInputMatrix_mulVec], by simp [leaderInputMatrix_mulVec]⟩)
    topologyCSubspace_invariant

/-- At the degenerate unit-weight point `w = 1` (`topologyCGraph`), `V_L = {0, 1}` is not
controllable because `v_2 = (1, 1)`, `v_3 = (-1, -1)` is a left eigenvector of `stateMatrix` for
`λ = -2` annihilated by `(leaderInputMatrix {0, 1})ᵀ`. -/
theorem topologyCGraph_not_isControllable_unit :
    ¬ Matrix.IsControllable (topologyCGraph.stateMatrix exampleDynMatrix)
      (leaderInputMatrix ({0, 1} : Finset (Fin 8))) := by
  rw [Matrix.isControllable_real_iff_pbh]
  push Not
  let v : Fin 8 × Fin 2 → ℂ := fun p ↦ if p.1 = 2 then 1 else if p.1 = 3 then -1 else 0
  refine ⟨-2, v, ?_, ?_, ?_⟩
  · intro h0
    have h20 := congrFun h0 (2, 0)
    simp [v] at h20
  · ext ⟨j, β⟩
    fin_cases j <;> fin_cases β <;>
      simp [v, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_eight,
        Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
        MatrixWeightedGraph.blockInDegree_def, topologyCGraph, exampleDynMatrix,
        exampleBasisB1, exampleBasisB2] <;> norm_num
  · ext ⟨j, β⟩
    fin_cases j <;> fin_cases β <;>
      simp [v, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_eight,
        Fin.sum_univ_two, leaderInputMatrix_apply]

/-- Generic same-support realization of Topology C (`w 0 3 0 = 2`, `w 0 6 3 = 2`, and `1` on all
other active edges) breaking the unit-weight eigenvalue coincidence at `λ = -2`. -/
def topologyCGenericGraph : MatrixWeightedGraph (Fin 8) 2 where
  weight i j :=
    if (j = 0 ∧ i = 3) ∨ (j = 3 ∧ i = 6) then (2 : ℝ) • exampleBasisB1
    else topologyCGraph.weight i j
  weight_diag v := by fin_cases v <;> rfl

/-- `topologyCGenericGraph` has the exact same block edge support as `topologyCGraph`. -/
theorem topologyCGeneric_isSameSupport :
    IsSameSupport topologyCGenericGraph topologyCGraph := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [topologyCGenericGraph, topologyCGraph]

private lemma topologyCGeneric_pbh_row (v : Fin 8 × Fin 2 → ℂ) (j : Fin 8) (β : Fin 2) :
    (((topologyCGenericGraph.stateMatrix exampleDynMatrix)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) (j, β) =
      ∑ i : Fin 8, ∑ α : Fin 2,
        algebraMap ℝ ℂ
          (topologyCGenericGraph.stateMatrix exampleDynMatrix (i, α) (j, β)) * v (i, α) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

private lemma topologyCGeneric_pbh_equations (lam : ℂ) (v : Fin 8 × Fin 2 → ℂ)
    (heig : ((topologyCGenericGraph.stateMatrix exampleDynMatrix)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v =
      lam • v)
    (hM : ((leaderInputMatrix (d := 2) ({0, 1} : Finset (Fin 8)))ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = 0) :
    v (0, 0) = 0 ∧ v (0, 1) = 0 ∧ v (1, 0) = 0 ∧ v (1, 1) = 0 ∧
      v (2, 0) = -2 * v (3, 0) ∧ v (2, 1) = -2 * v (3, 1) ∧
      v (4, 0) = v (5, 1) ∧ v (4, 1) = -v (5, 0) ∧
      (-v (2, 0) - v (2, 1) + v (5, 0) = lam * v (2, 0)) ∧
      (v (2, 0) - 3 * v (2, 1) + v (5, 1) = lam * v (2, 1)) ∧
      (-2 * v (3, 0) - v (3, 1) + 2 * v (6, 0) - v (5, 1) = lam * v (3, 0)) ∧
      (v (3, 0) - 4 * v (3, 1) + 2 * v (6, 1) + v (5, 0) = lam * v (3, 1)) ∧
      (-v (4, 0) - v (4, 1) + v (7, 0) = lam * v (4, 0)) ∧
      (v (4, 0) - 3 * v (4, 1) + v (7, 1) = lam * v (4, 1)) ∧
      (-v (5, 0) + v (5, 1) + v (7, 0) = lam * v (5, 0)) ∧
      (-v (5, 0) - 3 * v (5, 1) + v (7, 1) = lam * v (5, 1)) ∧
      (-2 * v (6, 0) - v (6, 1) + v (7, 0) = lam * v (6, 0)) ∧
      (v (6, 0) - 4 * v (6, 1) + v (7, 1) = lam * v (6, 1)) ∧
      (-3 * v (7, 0) - v (7, 1) = lam * v (7, 0)) ∧
      (v (7, 0) - 5 * v (7, 1) = lam * v (7, 1)) := by
  have hv00 : v (0, 0) = 0 := pbh_leader_coord_eq_zero hM (by decide) 0
  have hv01 : v (0, 1) = 0 := pbh_leader_coord_eq_zero hM (by decide) 1
  have hv10 : v (1, 0) = 0 := pbh_leader_coord_eq_zero hM (by decide) 0
  have hv11 : v (1, 1) = 0 := pbh_leader_coord_eq_zero hM (by decide) 1
  have eqAt : ∀ (j : Fin 8) (β : Fin 2),
      ∑ i : Fin 8, ∑ α : Fin 2,
        algebraMap ℝ ℂ
          (topologyCGenericGraph.stateMatrix exampleDynMatrix (i, α) (j, β)) * v (i, α) =
        lam * v (j, β) := fun j β ↦ by
    rw [← topologyCGeneric_pbh_row, congrFun heig (j, β), Pi.smul_apply, smul_eq_mul]
  have e00 := eqAt 0 0; have e01 := eqAt 0 1
  have e10 := eqAt 1 0; have e11 := eqAt 1 1
  have e20 := eqAt 2 0; have e21 := eqAt 2 1
  have e30 := eqAt 3 0; have e31 := eqAt 3 1
  have e40 := eqAt 4 0; have e41 := eqAt 4 1
  have e50 := eqAt 5 0; have e51 := eqAt 5 1
  have e60 := eqAt 6 0; have e61 := eqAt 6 1
  have e70 := eqAt 7 0; have e71 := eqAt 7 1
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e00
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e01
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e10
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e11
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e20
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e21
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e30
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e31
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e40
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e41
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e50
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e51
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e60
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e61
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e70
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
    MatrixWeightedGraph.blockInDegree_def, topologyCGenericGraph, topologyCGraph,
    exampleDynMatrix, exampleBasisB1, exampleBasisB2, hv00, hv01, hv10, hv11] at e71
  norm_num at e00 e01 e10 e11 e20 e21 e30 e31 e40 e41 e50 e51 e60 e61 e70 e71
  refine ⟨hv00, hv01, hv10, hv11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination e00
  · linear_combination e01
  · linear_combination e10
  · linear_combination e11
  · linear_combination e20
  · linear_combination e21
  · linear_combination e30
  · linear_combination e31
  · linear_combination e40
  · linear_combination e41
  · linear_combination e50
  · linear_combination e51
  · linear_combination e60
  · linear_combination e61
  · linear_combination e70
  · linear_combination e71

/-- With leaders `{0, 1}`, the generic realization `topologyCGenericGraph` is completely
controllable over `ℝ`. -/
theorem topologyCGeneric_isControllable :
    Matrix.IsControllable (topologyCGenericGraph.stateMatrix exampleDynMatrix)
      (leaderInputMatrix ({0, 1} : Finset (Fin 8))) := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv heig hM
  obtain ⟨hv00, hv01, hv10, hv11, hv20, hv21, hv40, hv41,
    e20, e21, e30, e31, e40, e41, e50, e51, e60, e61, e70, e71⟩ :=
    topologyCGeneric_pbh_equations lam v heig hM
  have hv7 : v (7, 0) = 0 ∧ v (7, 1) = 0 := by
    have hpoly : (lam + 4) ^ 2 * v (7, 0) = 0 := by
      linear_combination -((lam + 5) * e70 - e71)
    rcases mul_eq_zero.mp hpoly with hlam4 | h70
    · have hlam : lam = -4 := by
        have hbase : lam + 4 = 0 := sq_eq_zero_iff.mp hlam4
        linear_combination hbase
      subst hlam
      have h7eq : v (7, 1) = v (7, 0) := by linear_combination -e70
      have h4diff : v (4, 1) = v (4, 0) := by
        linear_combination (-1 / 2 : ℂ) * (e40 - e41 + h7eq)
      have h74 : v (7, 0) = -2 * v (4, 0) := by
        linear_combination e40 + h4diff
      have h40 : v (4, 0) = 0 := by
        linear_combination (-1 / 4 : ℂ) * (e50 - 3 * hv41 + hv40 + 3 * h4diff - h74)
      have h70 : v (7, 0) = 0 := by rw [h74, h40, mul_zero]
      exact ⟨h70, by rw [h7eq, h70]⟩
    · exact ⟨h70, by linear_combination -e70 - (lam + 3) * h70⟩
  rcases hv7 with ⟨hv70, hv71⟩
  simp only [hv70, hv71, add_zero] at e40 e41 e50 e51 e60 e61
  have hpoly4 : (lam + 2) ^ 2 * v (4, 1) = 0 := by
    linear_combination -(e40 + (lam + 1) * e41)
  by_cases hlam2 : (lam + 2) ^ 2 = 0
  · have hlam : lam = -2 := by
      have hbase : lam + 2 = 0 := sq_eq_zero_iff.mp hlam2
      linear_combination hbase
    subst hlam
    have h4eq : v (4, 1) = v (4, 0) := by linear_combination -e40
    have h40 : v (4, 0) = 0 := by
      linear_combination (1 / 2 : ℂ) * (hv40 + hv41 - h4eq - (e20 - e21))
    have hv41_zero : v (4, 1) = 0 := by rw [h4eq, h40]
    have hv50 : v (5, 0) = 0 := by rw [← neg_eq_zero, ← hv41, hv41_zero]
    have hv51 : v (5, 1) = 0 := by linear_combination -hv40 + h40
    have hv61 : v (6, 1) = 0 := by linear_combination -e60
    have hv60 : v (6, 0) = 0 := by linear_combination e61 + 2 * hv61
    have hv31 : v (3, 1) = 0 := by linear_combination -e30 + 2 * hv60 - hv51
    have hv30 : v (3, 0) = 0 := by linear_combination e31 + 2 * hv31 - 2 * hv61 - hv50
    apply hv
    ext ⟨i, α⟩
    fin_cases i <;> fin_cases α <;>
      simp [hv00, hv01, hv10, hv11, hv20, hv21, hv30, hv31, h40, hv41_zero,
        hv50, hv51, hv60, hv61, hv70, hv71]
  · have hv41_zero : v (4, 1) = 0 := Or.resolve_left (mul_eq_zero.mp hpoly4) hlam2
    have hv40_zero : v (4, 0) = 0 := by linear_combination e41 + (lam + 3) * hv41_zero
    have hv50 : v (5, 0) = 0 := by rw [← neg_eq_zero, ← hv41, hv41_zero]
    have hv51 : v (5, 1) = 0 := by linear_combination -hv40 + hv40_zero
    have hpoly6 : (lam + 3) ^ 2 * v (6, 1) = 0 := by
      linear_combination -(e60 + (lam + 2) * e61)
    have hv61 : v (6, 1) = 0 := by
      rcases mul_eq_zero.mp hpoly6 with hlam3 | h61
      · have hlam : lam = -3 := by
          have hbase : lam + 3 = 0 := sq_eq_zero_iff.mp hlam3
          linear_combination hbase
        subst hlam
        have hv20_zero : v (2, 0) = 0 := by linear_combination e21 - hv51
        have hv21_zero : v (2, 1) = 0 := by linear_combination -e20 + 2 * hv20_zero + hv50
        have hv30_zero : v (3, 0) = 0 := by linear_combination (1 / 2 : ℂ) * (hv20 - hv20_zero)
        have hv31_zero : v (3, 1) = 0 := by linear_combination (1 / 2 : ℂ) * (hv21 - hv21_zero)
        linear_combination (1 / 2 : ℂ) * (e31 - hv30_zero + hv31_zero - hv50)
      · exact h61
    have hv60 : v (6, 0) = 0 := by linear_combination e61 + (lam + 4) * hv61
    have hpoly2 : (lam + 2) ^ 2 * v (2, 1) = 0 := by
      linear_combination -(e20 + (lam + 1) * e21 - hv50 - (lam + 1) * hv51)
    have hv21_zero : v (2, 1) = 0 := Or.resolve_left (mul_eq_zero.mp hpoly2) hlam2
    have hv20_zero : v (2, 0) = 0 := by
      linear_combination e21 + (lam + 3) * hv21_zero - hv51
    have hv30 : v (3, 0) = 0 := by linear_combination (1 / 2 : ℂ) * (hv20 - hv20_zero)
    have hv31 : v (3, 1) = 0 := by linear_combination (1 / 2 : ℂ) * (hv21 - hv21_zero)
    apply hv
    ext ⟨i, α⟩
    fin_cases i <;> fin_cases α <;>
      simp [hv00, hv01, hv10, hv11, hv20_zero, hv21_zero, hv30, hv31, hv40_zero, hv41_zero,
        hv50, hv51, hv60, hv61, hv70, hv71]

/-- With leaders `{0, 1}`, the generic realization `topologyCGenericGraph` achieves full
controllable dimension `16 = nd`. -/
theorem topologyCGeneric_controllableDim :
    controllableDim exampleDynMatrix topologyCGenericGraph {0, 1} = 16 := by
  have hfull := (Matrix.controllabilityRank_eq_card_iff_isControllable _ _).mpr
    topologyCGeneric_isControllable
  simpa [controllableDim_def] using hfull

end TopologyC

end Papers.arxiv_2607_28168
