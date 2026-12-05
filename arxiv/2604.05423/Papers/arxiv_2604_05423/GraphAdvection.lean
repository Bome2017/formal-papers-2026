module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranali Roy Chowdhury, Soumyendu Raha, "A
   graph based advection framework for climate-driven species distribution", arXiv:2604.05423,
   https://arxiv.org/abs/2604.05423. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Laplacian, Environmental Gradient Flow, and Discrete Advection Operators

Formalization of Section 2 (`Mathematical framework`) of Pranali Roy Chowdhury and Soumyendu Raha,
*A graph based advection framework for climate-driven species distribution* (`arXiv:2604.05423`):

1. **Graph neighborhoods, degrees, directed degrees, and graph Laplacian**:
   bridges canonical `SimpleGraph` (`G.neighborFinset`, `G.degree`, `G.adjMatrix ℝ`,
   `G.degMatrix ℝ`, `G.lapMatrix ℝ`) with Definitions 2.1–2.3 and the diffusive flux identity
   `((-d • G.lapMatrix ℝ) *ᵥ u) i = d * ∑ j ∈ G.neighborFinset i, (u j - u i)`.
2. **Environmental gradient target selection (`optimalTarget`) and directed movement**:
   selects for each non-isolated patch `i` a neighbor `j ∈ G.neighborFinset i` minimizing
   `thermalDeviation Θ θOpt j = |Θ j - θOpt|`, inducing the directed adjacency matrix
   `directedAdjacencyMatrix G Θ θOpt` and edge relation `IsDirectedFlowEdge G Θ θOpt` with
   out-degree at most `1` (equal to `1` iff `i` is non-isolated).
3. **Discrete advection operators (`advectionMatrix` and `upwindAdvectionMatrix`)**:
   formalizes both the skew-symmetric-plus-divergence advection matrix from Algorithm 1 and the
   upwind directed out-Laplacian `D^{out} - (A^{dir})ᵀ` used in the node-level balance equations.
4. **Conservation and non-normality (Lemmas 2.1 and 2.2)**:
   proves zero column sums (`advectionMatrix_colSum_eq_zero`,
   `upwindAdvectionMatrix_colSum_eq_zero`), total-mass conservation under pure advective flow
   (`totalMass_eq_of_pureAdvection`), exact commutator characterization
   `((A * Aᵀ - Aᵀ * A) i j) = 2 * A i j * (A j j - A i i)`, and a concrete `Fin 3` path-graph
   witness establishing asymmetry and non-normality.

## Main declarations

- `rowSumDegree`, `colSumDegree`, `mem_neighborFinset_iff_adjMatrix_eq_one`, `thermalDeviation`,
  `IsOptimalNeighbor`, `optimalTarget`
- `IsDirectedFlowEdge`, `directedAdjacencyMatrix`, `advectionMatrix`, `upwindAdvectionMatrix`
- `neg_smul_lapMatrix_mulVec_apply`, `advectionMatrix_mulVec_apply`,
  `upwindAdvectionMatrix_mulVec_apply`
- `advectionMatrix_colSum_eq_zero`, `upwindAdvectionMatrix_colSum_eq_zero`,
  `totalMass_deriv_eq_zero_of_pureAdvection`, `totalMass_eq_of_pureAdvection`
- `advectionMatrix_commutator_apply`, `isSymm_advectionMatrix_iff`, `advectionMatrix_normal_iff`,
  `not_normal_advectionMatrix_of_entry_ne`, `pathThreeGraph`, `pathThreeTheta`

## Source correspondence

- `Main_Manuscript.tex`:
  - Section 2, Definitions 2.1–2.3 (lines 137–170): `G.neighborFinset`,
    `mem_neighborFinset_iff_adjMatrix_eq_one`, `G.degree`, `rowSumDegree`, `colSumDegree`.
  - Section 2, Graph Laplacian (lines 182–191): `SimpleGraph.lapMatrix`,
    `neg_smul_lapMatrix_mulVec_apply`.
  - Section 2, Environmental gradient & Algorithm 1 (lines 194–288): `thermalDeviation`,
    `IsOptimalNeighbor`, `optimalTarget`, `IsDirectedFlowEdge`, `directedAdjacencyMatrix`,
    `advectionMatrix`, `advectionMatrix_mulVec_apply`, `upwindAdvectionMatrix`.
  - Section 2, Lemma 2.1 (lines 311–322): `advectionMatrix_colSum_eq_zero`,
    `upwindAdvectionMatrix_colSum_eq_zero`, `totalMass_deriv_eq_zero_of_pureAdvection`,
    `totalMass_eq_of_pureAdvection`.
  - Section 2, Lemma 2.2 (lines 323–356): `advectionMatrix_commutator_apply`,
    `isSymm_advectionMatrix_iff`, `advectionMatrix_normal_iff`,
    `not_normal_advectionMatrix_of_entry_ne`, `pathThreeGraph`, `pathThreeTheta`.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2604_05423

section GraphDegreesAndLaplacian

variable {V : Type*} [Fintype V]

/-- Row sum `∑ j, A i j` of a square matrix `A`, corresponding to the first degree sum in
Definition 2.3 (or out-degree under row-to-column arc orientation). -/
def rowSumDegree {R : Type*} [AddCommMonoid R] (A : Matrix V V R) (i : V) : R :=
  ∑ j : V, A i j

/-- Column sum `∑ j, A j i` of a square matrix `A`, corresponding to the second degree sum in
Definition 2.3 (or in-degree under row-to-column arc orientation). -/
def colSumDegree {R : Type*} [AddCommMonoid R] (A : Matrix V V R) (i : V) : R :=
  ∑ j : V, A j i

/-- Definitional unfolding of `rowSumDegree`. -/
lemma rowSumDegree_def {R : Type*} [AddCommMonoid R] (A : Matrix V V R) (i : V) :
    rowSumDegree A i = ∑ j : V, A i j := rfl

/-- Definitional unfolding of `colSumDegree`. -/
lemma colSumDegree_def {R : Type*} [AddCommMonoid R] (A : Matrix V V R) (i : V) :
    colSumDegree A i = ∑ j : V, A j i := rfl

/-- Membership in `G.neighborFinset i` coincides with unit entry in `G.adjMatrix ℝ`
(Definition 2.1). -/
theorem mem_neighborFinset_iff_adjMatrix_eq_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V) : j ∈ G.neighborFinset i ↔ G.adjMatrix ℝ i j = 1 := by
  simp [SimpleGraph.adjMatrix_apply]

/-- Vertex degree equals the row sum of the real adjacency matrix (Definition 2.2). -/
theorem degree_eq_rowSumDegree_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (G.degree i : ℝ) = rowSumDegree (G.adjMatrix ℝ) i := by
  rw [rowSumDegree_def, G.degree_eq_sum_if_adj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [SimpleGraph.adjMatrix_apply]

/-- Diffusive flux identity:
`((-d • G.lapMatrix ℝ) *ᵥ u) i = d * ∑ j ∈ G.neighborFinset i, (u j - u i)`. -/
theorem neg_smul_lapMatrix_mulVec_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℝ) (u : V → ℝ) (i : V) :
    ((-d • G.lapMatrix ℝ) *ᵥ u) i = d * ∑ j ∈ G.neighborFinset i, (u j - u i) := by
  rw [neg_smul, Matrix.neg_mulVec, Pi.neg_apply, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply,
    G.degMatrix_mulVec_apply, G.adjMatrix_mulVec_apply]
  have hdeg : (G.degree i : ℝ) * u i = ∑ j ∈ G.neighborFinset i, u i := by
    rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
  rw [hdeg, ← Finset.sum_sub_distrib, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The graph Laplacian has zero column sums (`∑ i, (G.lapMatrix ℝ) i j = 0`). -/
theorem lapMatrix_colSum_eq_zero [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    colSumDegree (G.lapMatrix ℝ) j = 0 := by
  rw [colSumDegree_def]
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [G.degree_eq_sum_if_adj, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : G.Adj j i
  · simp [h, h.symm, SimpleGraph.adjMatrix_apply]
  · have h' : ¬G.Adj i j := fun hij ↦ h hij.symm
    simp [h, h', SimpleGraph.adjMatrix_apply]

end GraphDegreesAndLaplacian

section EnvironmentalGradientAndAdvection

variable {V : Type*}

/-- Absolute deviation `|Θ j - θOpt|` of patch `j`'s environmental value from `θOpt`. -/
def thermalDeviation (Θ : V → ℝ) (θOpt : ℝ) (j : V) : ℝ :=
  |Θ j - θOpt|

/-- Definitional unfolding of `thermalDeviation`. -/
lemma thermalDeviation_def (Θ : V → ℝ) (θOpt : ℝ) (j : V) :
    thermalDeviation Θ θOpt j = |Θ j - θOpt| := rfl

@[simp]
theorem thermalDeviation_nonneg (Θ : V → ℝ) (θOpt : ℝ) (j : V) :
    0 ≤ thermalDeviation Θ θOpt j :=
  abs_nonneg _

/-- `j` is an optimal neighbor of `i` if `G.Adj i j` and `j` minimizes `thermalDeviation Θ θOpt`
over all neighbors of `i`. -/
def IsOptimalNeighbor (G : SimpleGraph V) (Θ : V → ℝ) (θOpt : ℝ) (i j : V) : Prop :=
  G.Adj i j ∧ ∀ k : V, G.Adj i k → thermalDeviation Θ θOpt j ≤ thermalDeviation Θ θOpt k

/-- Definitional unfolding of `IsOptimalNeighbor`. -/
lemma isOptimalNeighbor_def (G : SimpleGraph V) (Θ : V → ℝ) (θOpt : ℝ) (i j : V) :
    IsOptimalNeighbor G Θ θOpt i j ↔
      G.Adj i j ∧ ∀ k : V, G.Adj i k → thermalDeviation Θ θOpt j ≤ thermalDeviation Θ θOpt k :=
  Iff.rfl

variable [Fintype V]

/-- Canonical environmental-gradient target `p^u(i)` (Algorithm 1): returns `none` when
`G.neighborFinset i` is empty, and selects an optimal neighbor minimizing `|Θ j - θOpt|`
otherwise. -/
noncomputable def optimalTarget (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) (i : V) : Option V :=
  if h : (G.neighborFinset i).Nonempty then
    some (Finset.exists_min_image (G.neighborFinset i) (thermalDeviation Θ θOpt) h).choose
  else
    none

/-- `optimalTarget` returns `none` iff node `i` is isolated (`G.neighborFinset i = ∅`). -/
@[simp]
theorem optimalTarget_eq_none_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) (i : V) :
    optimalTarget G Θ θOpt i = none ↔ G.neighborFinset i = ∅ := by
  unfold optimalTarget
  split_ifs with h
  · simp [h.ne_empty]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Whenever `optimalTarget G Θ θOpt i = some j`, `j` is an optimal neighbor of `i`. -/
theorem isOptimalNeighbor_of_optimalTarget_eq_some (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) {i j : V} (h : optimalTarget G Θ θOpt i = some j) :
    IsOptimalNeighbor G Θ θOpt i j := by
  unfold optimalTarget at h
  split_ifs at h with hne
  · cases h
    have hspec :=
      (Finset.exists_min_image (G.neighborFinset i) (thermalDeviation Θ θOpt) hne).choose_spec
    exact ⟨(G.mem_neighborFinset i _).mp hspec.1,
      fun k hik ↦ hspec.2 k ((G.mem_neighborFinset i k).mpr hik)⟩

/-- When `thermalDeviation Θ θOpt` is injective on `G.neighborFinset i`, any optimal neighbor `j`
coincides with `optimalTarget G Θ θOpt i`. -/
theorem optimalTarget_eq_some_of_injOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) {i j : V}
    (hinj : Set.InjOn (thermalDeviation Θ θOpt) (G.neighborFinset i))
    (hopt : IsOptimalNeighbor G Θ θOpt i j) :
    optimalTarget G Θ θOpt i = some j := by
  have hne : (G.neighborFinset i).Nonempty := ⟨j, (G.mem_neighborFinset i j).mpr hopt.1⟩
  have hsome : ∃ j₀, optimalTarget G Θ θOpt i = some j₀ := by
    unfold optimalTarget
    simp [hne]
  rcases hsome with ⟨j₀, hj₀⟩
  have hopt₀ := isOptimalNeighbor_of_optimalTarget_eq_some G Θ θOpt hj₀
  have heq_val : thermalDeviation Θ θOpt j₀ = thermalDeviation Θ θOpt j :=
    le_antisymm (hopt₀.2 j hopt.1) (hopt.2 j₀ hopt₀.1)
  have hj₀_eq : j₀ = j :=
    hinj ((G.mem_neighborFinset i j₀).mpr hopt₀.1) ((G.mem_neighborFinset i j).mpr hopt.1) heq_val
  simpa [hj₀_eq] using hj₀

/-- Directed arc relation `i → j` in the gradient-induced subgraph `\tilde{G}`
(`optimalTarget G Θ θOpt i = some j`). -/
def IsDirectedFlowEdge (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) (i j : V) : Prop :=
  optimalTarget G Θ θOpt i = some j

/-- Definitional unfolding of `IsDirectedFlowEdge`. -/
lemma isDirectedFlowEdge_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) (i j : V) :
    IsDirectedFlowEdge G Θ θOpt i j ↔ optimalTarget G Θ θOpt i = some j :=
  Iff.rfl

/-- Every arc of `IsDirectedFlowEdge` is an undirected edge of `G`. -/
theorem directedFlow_imp_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) {i j : V} (h : IsDirectedFlowEdge G Θ θOpt i j) :
    G.Adj i j :=
  (isOptimalNeighbor_of_optimalTarget_eq_some G Θ θOpt h).1

/-- Directed movement matrix `A_u^{dir}` (Algorithm 1): `1` at `(i, p^u(i))` when `i` has
neighbors, and `0` otherwise. -/
noncomputable def directedAdjacencyMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if optimalTarget G Θ θOpt i = some j then 1 else 0

/-- Entry characterization of `directedAdjacencyMatrix`. -/
@[simp]
theorem directedAdjacencyMatrix_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) (i j : V) :
    directedAdjacencyMatrix G Θ θOpt i j = if optimalTarget G Θ θOpt i = some j then 1 else 0 :=
  rfl

/-- `directedAdjacencyMatrix` has zero diagonal. -/
theorem directedAdjacencyMatrix_diag [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) (i : V) :
    directedAdjacencyMatrix G Θ θOpt i i = 0 := by
  rw [directedAdjacencyMatrix_apply, ite_eq_right_iff]
  intro h
  exact absurd (directedFlow_imp_adj G Θ θOpt h) (G.loopless.irrefl i)

/-- Every entry of `directedAdjacencyMatrix` is nonnegative. -/
theorem directedAdjacencyMatrix_nonneg [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) (i j : V) :
    0 ≤ directedAdjacencyMatrix G Θ θOpt i j := by
  rw [directedAdjacencyMatrix_apply]
  split_ifs <;> norm_num

/-- Out-degree row sum of `directedAdjacencyMatrix` equals `1` if `i` has neighbors and `0` if
isolated (`d_i^{out} ≤ 1`). -/
theorem rowSumDegree_directedAdjacencyMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Θ : V → ℝ) (θOpt : ℝ) (i : V) :
    rowSumDegree (directedAdjacencyMatrix G Θ θOpt) i =
      if (G.neighborFinset i).Nonempty then 1 else 0 := by
  rw [rowSumDegree_def]
  by_cases hne : (G.neighborFinset i).Nonempty
  · have hex : ∃ j₀, optimalTarget G Θ θOpt i = some j₀ := by
      unfold optimalTarget
      simp [hne]
    rcases hex with ⟨j₀, hj₀⟩
    rw [ite_eq_left]
    · rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hjj₀
        simp [hj₀, hjj₀.symm]
      · intro hmem
        exact absurd (Finset.mem_univ j₀) hmem
    · exact hne
  · rw [ite_eq_right]
    · have hnone : optimalTarget G Θ θOpt i = none :=
        (optimalTarget_eq_none_iff G Θ θOpt i).mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      simp [hnone]
    · intro hp
      exact absurd hp hne

/-- Every node has out-degree at most `1` in `directedAdjacencyMatrix`. -/
theorem rowSumDegree_directedAdjacencyMatrix_le_one [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Θ : V → ℝ) (θOpt : ℝ) (i : V) :
    rowSumDegree (directedAdjacencyMatrix G Θ θOpt) i ≤ 1 := by
  rw [rowSumDegree_directedAdjacencyMatrix]
  split_ifs <;> norm_num

/-- Discrete advection matrix `A_u^{adv}` from Algorithm 1 and Eq. (244): off-diagonal entries
`v_{ij} - v_{ji}` and diagonal entries `∑_k (v_{ik} - v_{ki})`. -/
noncomputable def advectionMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) : Matrix V V ℝ :=
  let v := directedAdjacencyMatrix G Θ θOpt
  (v - vᵀ) + Matrix.diagonal fun i ↦ ∑ k : V, (v i k - v k i)

/-- Upwind discrete advection matrix `A_u^{up} = D^{out} - (A_u^{dir})ᵀ` used in the node-level
inflow-outflow balance equations (Eqs. 433 and 456). -/
noncomputable def upwindAdvectionMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) : Matrix V V ℝ :=
  let v := directedAdjacencyMatrix G Θ θOpt
  Matrix.diagonal (fun i ↦ ∑ k : V, v i k) - vᵀ

/-- Entry characterization of `upwindAdvectionMatrix`. -/
@[simp]
theorem upwindAdvectionMatrix_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) (i j : V) :
    upwindAdvectionMatrix G Θ θOpt i j =
      (if i = j then ∑ k : V, directedAdjacencyMatrix G Θ θOpt i k else 0) -
        directedAdjacencyMatrix G Θ θOpt j i :=
  rfl

/-- Off-diagonal entries of `advectionMatrix` equal `v_{ij} - v_{ji}`. -/
theorem advectionMatrix_apply_of_ne [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) {i j : V} (hij : i ≠ j) :
    advectionMatrix G Θ θOpt i j =
      directedAdjacencyMatrix G Θ θOpt i j - directedAdjacencyMatrix G Θ θOpt j i := by
  simp [advectionMatrix, hij]

/-- Diagonal entries of `advectionMatrix` equal `∑ k, (v_{ik} - v_{ki})`. -/
theorem advectionMatrix_apply_diag [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) (i : V) :
    advectionMatrix G Θ θOpt i i =
      ∑ k : V, (directedAdjacencyMatrix G Θ θOpt i k - directedAdjacencyMatrix G Θ θOpt k i) := by
  simp [advectionMatrix]

/-- Discrete divergence expansion of `advectionMatrix *ᵥ u` (Eq. 244). -/
theorem advectionMatrix_mulVec_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) (u : V → ℝ) (i : V) :
    (advectionMatrix G Θ θOpt *ᵥ u) i =
      (∑ j ∈ G.neighborFinset i,
        (directedAdjacencyMatrix G Θ θOpt i j - directedAdjacencyMatrix G Θ θOpt j i) * u j) -
      (∑ j ∈ G.neighborFinset i,
        (directedAdjacencyMatrix G Θ θOpt j i - directedAdjacencyMatrix G Θ θOpt i j)) * u i := by
  have hsupport : ∀ j : V, j ∉ G.neighborFinset i →
      directedAdjacencyMatrix G Θ θOpt i j - directedAdjacencyMatrix G Θ θOpt j i = 0 := by
    intro j hj
    have hnotadj : ¬G.Adj i j := by simpa [SimpleGraph.mem_neighborFinset] using hj
    have hv1 : directedAdjacencyMatrix G Θ θOpt i j = 0 := by
      rw [directedAdjacencyMatrix_apply, ite_eq_right_iff]
      exact fun h ↦ absurd (directedFlow_imp_adj G Θ θOpt h) hnotadj
    have hv2 : directedAdjacencyMatrix G Θ θOpt j i = 0 := by
      rw [directedAdjacencyMatrix_apply, ite_eq_right_iff]
      exact fun h ↦ absurd (directedFlow_imp_adj G Θ θOpt h).symm hnotadj
    rw [hv1, hv2, sub_self]
  rw [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : advectionMatrix G Θ θOpt i i * u i =
      -(∑ j ∈ G.neighborFinset i,
        (directedAdjacencyMatrix G Θ θOpt j i - directedAdjacencyMatrix G Θ θOpt i j)) * u i := by
    rw [advectionMatrix_apply_diag]
    have hsum1 : ∑ k : V,
        (directedAdjacencyMatrix G Θ θOpt i k - directedAdjacencyMatrix G Θ θOpt k i) =
        ∑ k ∈ G.neighborFinset i,
          (directedAdjacencyMatrix G Θ θOpt i k - directedAdjacencyMatrix G Θ θOpt k i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ hsupport k hk
    rw [hsum1]
    have hneg : ∑ k ∈ G.neighborFinset i,
        (directedAdjacencyMatrix G Θ θOpt i k - directedAdjacencyMatrix G Θ θOpt k i) =
        -(∑ k ∈ G.neighborFinset i,
          (directedAdjacencyMatrix G Θ θOpt k i - directedAdjacencyMatrix G Θ θOpt i k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hneg]
  have hoff : ∑ j ∈ Finset.univ.erase i, advectionMatrix G Θ θOpt i j * u j =
      ∑ j ∈ G.neighborFinset i,
        (directedAdjacencyMatrix G Θ θOpt i j - directedAdjacencyMatrix G Θ θOpt j i) * u j := by
    have hsub : G.neighborFinset i ⊆ Finset.univ.erase i := by
      intro j hj
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ j⟩
      intro hji
      subst hji
      exact G.loopless.irrefl j ((G.mem_neighborFinset j j).mp hj)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp (hsub hj)).1.symm
      rw [advectionMatrix_apply_of_ne G Θ θOpt hij]
    · intro j hj hnot
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [advectionMatrix_apply_of_ne G Θ θOpt hij, hsupport j hnot, zero_mul]
  rw [hdiag, hoff]
  ring

/-- Action of `upwindAdvectionMatrix` on a density vector `u`: outflow minus inflow
`d_i^{out} u_i - ∑_j v_{ji} u_j`. -/
theorem upwindAdvectionMatrix_mulVec_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) (u : V → ℝ) (i : V) :
    (upwindAdvectionMatrix G Θ θOpt *ᵥ u) i =
      rowSumDegree (directedAdjacencyMatrix G Θ θOpt) i * u i -
        ∑ j : V, directedAdjacencyMatrix G Θ θOpt j i * u j := by
  simp only [upwindAdvectionMatrix, Matrix.mulVec, dotProduct, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, sub_mul, Finset.sum_sub_distrib,
    rowSumDegree_def]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

end EnvironmentalGradientAndAdvection

section ConservationAndNonNormality

variable {V : Type*} [Fintype V]

/-- **Lemma 2.1 (Column-sum zero property for `advectionMatrix`)**: every column of
`advectionMatrix G Θ θOpt` sums to zero. -/
theorem advectionMatrix_colSum_eq_zero [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) (j : V) :
    colSumDegree (advectionMatrix G Θ θOpt) j = 0 := by
  rw [colSumDegree_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    advectionMatrix_apply_diag, Finset.sum_sub_distrib]
  have hoff : ∑ i ∈ Finset.univ.erase j, advectionMatrix G Θ θOpt i j =
      ∑ i ∈ Finset.univ.erase j,
        (directedAdjacencyMatrix G Θ θOpt i j - directedAdjacencyMatrix G Θ θOpt j i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact advectionMatrix_apply_of_ne G Θ θOpt (Finset.mem_erase.mp hi).1
  rw [hoff, Finset.sum_sub_distrib]
  have h1 : ∑ i : V, directedAdjacencyMatrix G Θ θOpt j i =
      ∑ i ∈ Finset.univ.erase j, directedAdjacencyMatrix G Θ θOpt j i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), directedAdjacencyMatrix_diag, zero_add]
  have h2 : ∑ i : V, directedAdjacencyMatrix G Θ θOpt i j =
      ∑ i ∈ Finset.univ.erase j, directedAdjacencyMatrix G Θ θOpt i j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), directedAdjacencyMatrix_diag, zero_add]
  linarith

/-- **Lemma 2.1 (Column-sum zero property for `upwindAdvectionMatrix`)**: every column of
`upwindAdvectionMatrix G Θ θOpt` sums to zero. -/
theorem upwindAdvectionMatrix_colSum_eq_zero [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Θ : V → ℝ) (θOpt : ℝ) (j : V) :
    colSumDegree (upwindAdvectionMatrix G Θ θOpt) j = 0 := by
  rw [colSumDegree_def]
  simp [upwindAdvectionMatrix, Matrix.sub_apply, Matrix.diagonal_apply]

/-- Total spatial dispersal matrix `-d L - α A` has zero column sums. -/
theorem dispersal_colSum_eq_zero [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) (d α : ℝ) (j : V) :
    colSumDegree (-d • G.lapMatrix ℝ - α • upwindAdvectionMatrix G Θ θOpt) j = 0 := by
  rw [colSumDegree_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hL : ∑ i : V, (G.lapMatrix ℝ) i j = 0 := lapMatrix_colSum_eq_zero G j
  have hA : ∑ i : V, upwindAdvectionMatrix G Θ θOpt i j = 0 :=
    upwindAdvectionMatrix_colSum_eq_zero G Θ θOpt j
  rw [hL, hA]
  ring

/-- **Lemma 2.1 (Mass conservation, instantaneous form)**: if `u : ℝ → V → ℝ` solves the pure
advection equation `du/dt = -α A u` for any column-sum-zero matrix `A`, then the time derivative
of total population `∑ i, u t i` vanishes identically. -/
theorem totalMass_deriv_eq_zero_of_pureAdvection {A : Matrix V V ℝ}
    (hcol : ∀ j : V, colSumDegree A j = 0) {α : ℝ} {u : ℝ → V → ℝ}
    (hode : ∀ t : ℝ, ∀ i : V, HasDerivAt (fun τ ↦ u τ i) (((-α • A) *ᵥ u t) i) t) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∑ i : V, u τ i) 0 t := by
  have hsum : HasDerivAt (fun τ ↦ ∑ i : V, u τ i) (∑ i : V, (((-α • A) *ᵥ u t) i)) t := by
    convert HasDerivAt.sum fun i _ ↦ hode t i using 1
    ext τ
    simp
  have hzero : ∑ i : V, (((-α • A) *ᵥ u t) i) = 0 := by
    have hstep : ∑ i : V, (((-α • A) *ᵥ u t) i) = -α * ∑ i : V, ∑ j : V, A i j * u t j := by
      have hterm : ∀ i : V, (((-α • A) *ᵥ u t) i) = -α * ∑ j : V, A i j * u t j := fun i ↦ by
        rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      simp_rw [hterm]
      rw [← Finset.mul_sum]
    rw [hstep, Finset.sum_comm]
    have hinner : ∀ j : V, ∑ i : V, A i j * u t j = 0 := fun j ↦ by
      rw [← Finset.sum_mul, show ∑ i : V, A i j = colSumDegree A j from rfl, hcol j, zero_mul]
    simp [hinner]
  rwa [hzero] at hsum

/-- **Lemma 2.1 (Mass conservation, integrated form)**: along any pure-advection trajectory
`du/dt = -α A u` with column-sum-zero `A`, total population `∑ i, u t i` is constant in time. -/
theorem totalMass_eq_of_pureAdvection {A : Matrix V V ℝ}
    (hcol : ∀ j : V, colSumDegree A j = 0) {α : ℝ} {u : ℝ → V → ℝ}
    (hode : ∀ t : ℝ, ∀ i : V, HasDerivAt (fun τ ↦ u τ i) (((-α • A) *ᵥ u t) i) t) (t : ℝ) :
    ∑ i : V, u t i = ∑ i : V, u 0 i :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (totalMass_deriv_eq_zero_of_pureAdvection hcol hode s).differentiableAt)
    (fun s ↦ (totalMass_deriv_eq_zero_of_pureAdvection hcol hode s).deriv) t 0

/-- **Lemma 2.2 (Exact commutator formula)**: for `A = advectionMatrix G Θ θOpt`, the `(i, j)`
entry of `A * Aᵀ - Aᵀ * A` equals `2 * A i j * (A j j - A i i)`. -/
theorem advectionMatrix_commutator_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) (i j : V) :
    (advectionMatrix G Θ θOpt * (advectionMatrix G Θ θOpt)ᵀ -
      (advectionMatrix G Θ θOpt)ᵀ * advectionMatrix G Θ θOpt) i j =
      2 * advectionMatrix G Θ θOpt i j *
        (advectionMatrix G Θ θOpt j j - advectionMatrix G Θ θOpt i i) := by
  let A := advectionMatrix G Θ θOpt
  let D : Matrix V V ℝ := Matrix.diagonal fun k ↦ A k k
  let S : Matrix V V ℝ := A - D
  have hA_eq : A = D + S := by
    ext a b
    simp [S]
  have hS_skew : Sᵀ = -S := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [S, D]
    · have hba : b ≠ a := Ne.symm hab
      simp [S, D, A, hab, hba,
        advectionMatrix_apply_of_ne G Θ θOpt hab, advectionMatrix_apply_of_ne G Θ θOpt hba]
  have hD_symm : Dᵀ = D := Matrix.isSymm_diagonal _
  have hAT : Aᵀ = D - S := by
    rw [hA_eq, Matrix.transpose_add, hD_symm, hS_skew, sub_eq_add_neg]
  have hcomm : A * Aᵀ - Aᵀ * A = (2 : ℝ) • (S * D - D * S) := by
    calc A * Aᵀ - Aᵀ * A
      _ = (D + S) * (D - S) - (D - S) * (D + S) := by rw [hAT, hA_eq]
      _ = (2 : ℝ) • (S * D - D * S) := by
        ext a b
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.add_mul, Matrix.mul_add,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_apply, smul_eq_mul]
        ring
  rw [hcomm, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  have hSD : (S * D) i j = S i j * A j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [D]
    · intro k _ hkj
      simp [D, hkj]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  have hDS : (D * S) i j = A i i * S i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [D]
    · intro k _ hki
      simp [D, hki.symm]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  rw [hSD, hDS]
  by_cases hij : i = j
  · subst hij
    simp [S, D]
  · have hSij : S i j = A i j := by simp [S, D, hij]
    rw [hSij]
    ring

/-- **Lemma 2.2 (Symmetry characterization)**: `advectionMatrix G Θ θOpt` is symmetric if and only
if `directedAdjacencyMatrix G Θ θOpt` is symmetric. -/
theorem isSymm_advectionMatrix_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) :
    (advectionMatrix G Θ θOpt).IsSymm ↔ (directedAdjacencyMatrix G Θ θOpt).IsSymm := by
  constructor
  · intro hsymm
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · have h1 : advectionMatrix G Θ θOpt j i = advectionMatrix G Θ θOpt i j :=
        congr_fun (congr_fun hsymm i) j
      rw [advectionMatrix_apply_of_ne G Θ θOpt (Ne.symm hij),
        advectionMatrix_apply_of_ne G Θ θOpt hij] at h1
      simp only [Matrix.transpose_apply]
      linarith
  · intro hsymm
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [Matrix.transpose_apply]
      rw [advectionMatrix_apply_of_ne G Θ θOpt (Ne.symm hij),
        advectionMatrix_apply_of_ne G Θ θOpt hij]
      have hv : directedAdjacencyMatrix G Θ θOpt j i = directedAdjacencyMatrix G Θ θOpt i j :=
        congr_fun (congr_fun hsymm i) j
      linarith

/-- **Lemma 2.2 (Normality criterion)**: `advectionMatrix G Θ θOpt` is normal
(`A * Aᵀ = Aᵀ * A`) if and only if every off-diagonal nonzero entry connects vertices with equal
net divergence `A i i = A j j`. -/
theorem advectionMatrix_normal_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (θOpt : ℝ) :
    advectionMatrix G Θ θOpt * (advectionMatrix G Θ θOpt)ᵀ =
      (advectionMatrix G Θ θOpt)ᵀ * advectionMatrix G Θ θOpt ↔
      ∀ i j : V, advectionMatrix G Θ θOpt i j ≠ 0 →
        advectionMatrix G Θ θOpt i i = advectionMatrix G Θ θOpt j j := by
  rw [← sub_eq_zero]
  constructor
  · intro h i j hij
    have h0 : (advectionMatrix G Θ θOpt * (advectionMatrix G Θ θOpt)ᵀ -
        (advectionMatrix G Θ θOpt)ᵀ * advectionMatrix G Θ θOpt) i j = 0 := by
      rw [h]; rfl
    rw [advectionMatrix_commutator_apply] at h0
    have hmul : 2 * advectionMatrix G Θ θOpt i j ≠ 0 := mul_ne_zero two_ne_zero hij
    have hdiff : advectionMatrix G Θ θOpt j j - advectionMatrix G Θ θOpt i i = 0 :=
      (mul_eq_zero.mp h0).resolve_left hmul
    linarith
  · intro h
    ext i j
    rw [advectionMatrix_commutator_apply, Matrix.zero_apply]
    by_cases hij : advectionMatrix G Θ θOpt i j = 0
    · simp [hij]
    · simp [h i j hij]

/-- Sufficient condition for non-normality in Lemma 2.2: if there is an asymmetric arc
`A i j ≠ 0` between vertices of unequal discrete divergence `A i i ≠ A j j`, then `A` is not
normal (`A * Aᵀ ≠ Aᵀ * A`). -/
theorem not_normal_advectionMatrix_of_entry_ne [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Θ : V → ℝ) (θOpt : ℝ) {i j : V}
    (hij : advectionMatrix G Θ θOpt i j ≠ 0)
    (hdiv : advectionMatrix G Θ θOpt i i ≠ advectionMatrix G Θ θOpt j j) :
    advectionMatrix G Θ θOpt * (advectionMatrix G Θ θOpt)ᵀ ≠
      (advectionMatrix G Θ θOpt)ᵀ * advectionMatrix G Θ θOpt := by
  intro hnorm
  exact hdiv ((advectionMatrix_normal_iff G Θ θOpt).mp hnorm i j hij)

/-- Concrete 3-node path graph `0 — 1 — 2` on `Fin 3` witnessing asymmetry and non-normality
in Lemma 2.2. -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

/-- Adjacency characterization for `pathThreeGraph`. -/
@[simp]
theorem pathThreeGraph_adj_iff (i j : Fin 3) :
    pathThreeGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) :=
  Iff.rfl

instance instDecidableRelPathThreeGraph : DecidableRel pathThreeGraph.Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

/-- Temperature profile `Θ = [18, 22, 20]` on `pathThreeGraph` with thermal optimum `20`. -/
def pathThreeTheta : Fin 3 → ℝ
  | 0 => 18
  | 1 => 22
  | 2 => 20

/-- Witness for Lemma 2.2: on `pathThreeGraph` with `pathThreeTheta` and `θOpt = 20`, the
directed flow is `0 → 1`, `1 ↔ 2`, giving `A 0 1 = 1`, `A 0 0 = 1`, `A 1 1 = -1`, so
`advectionMatrix` is both asymmetric and non-normal. -/
theorem pathThree_advectionMatrix_not_isSymm_and_not_normal :
    ¬(advectionMatrix pathThreeGraph pathThreeTheta 20).IsSymm ∧
      advectionMatrix pathThreeGraph pathThreeTheta 20 *
        (advectionMatrix pathThreeGraph pathThreeTheta 20)ᵀ ≠
      (advectionMatrix pathThreeGraph pathThreeTheta 20)ᵀ *
        advectionMatrix pathThreeGraph pathThreeTheta 20 := by
  have ht0 : optimalTarget pathThreeGraph pathThreeTheta 20 0 = some 1 := by
    refine optimalTarget_eq_some_of_injOn pathThreeGraph pathThreeTheta 20 ?_
      ⟨by simp [pathThreeGraph], ?_⟩
    · intro a ha b hb _
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at ha hb
      fin_cases a <;> fin_cases b <;> revert ha hb <;> decide
    · intro k hk
      fin_cases k <;> simp [pathThreeGraph] at hk
      norm_num [thermalDeviation, pathThreeTheta]
  have ht1 : optimalTarget pathThreeGraph pathThreeTheta 20 1 = some 2 := by
    refine optimalTarget_eq_some_of_injOn pathThreeGraph pathThreeTheta 20 ?_
      ⟨by simp [pathThreeGraph], ?_⟩
    · intro a ha b hb heq
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at ha hb
      fin_cases a <;> fin_cases b <;> first
        | (exfalso; revert ha hb; decide)
        | rfl
        | (norm_num [thermalDeviation, pathThreeTheta] at heq)
    · intro k hk
      fin_cases k <;> simp [pathThreeGraph] at hk <;>
        norm_num [thermalDeviation, pathThreeTheta]
  have ht2 : optimalTarget pathThreeGraph pathThreeTheta 20 2 = some 1 := by
    refine optimalTarget_eq_some_of_injOn pathThreeGraph pathThreeTheta 20 ?_
      ⟨by simp [pathThreeGraph], ?_⟩
    · intro a ha b hb _
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at ha hb
      fin_cases a <;> fin_cases b <;> revert ha hb <;> decide
    · intro k hk
      fin_cases k <;> simp [pathThreeGraph] at hk
      norm_num [thermalDeviation, pathThreeTheta]
  have h01 : advectionMatrix pathThreeGraph pathThreeTheta 20 0 1 = 1 := by
    rw [advectionMatrix_apply_of_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1)]
    simp [directedAdjacencyMatrix_apply, ht0, ht1]
  have h10 : advectionMatrix pathThreeGraph pathThreeTheta 20 1 0 = -1 := by
    rw [advectionMatrix_apply_of_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0)]
    simp [directedAdjacencyMatrix_apply, ht0, ht1]
  have h00 : advectionMatrix pathThreeGraph pathThreeTheta 20 0 0 = 1 := by
    rw [advectionMatrix_apply_diag, Fin.sum_univ_three]
    simp [directedAdjacencyMatrix_apply, ht0, ht1, ht2]
  have h11 : advectionMatrix pathThreeGraph pathThreeTheta 20 1 1 = -1 := by
    rw [advectionMatrix_apply_diag, Fin.sum_univ_three]
    simp [directedAdjacencyMatrix_apply, ht0, ht1, ht2]
  refine ⟨?_, ?_⟩
  · intro hsymm
    have h := congr_fun (congr_fun hsymm 0) 1
    simp only [Matrix.transpose_apply] at h
    rw [h01, h10] at h
    norm_num at h
  · exact not_normal_advectionMatrix_of_entry_ne pathThreeGraph pathThreeTheta 20
      (by rw [h01]; norm_num) (by rw [h00, h11]; norm_num)

end ConservationAndNonNormality

end Papers.arxiv_2604_05423
