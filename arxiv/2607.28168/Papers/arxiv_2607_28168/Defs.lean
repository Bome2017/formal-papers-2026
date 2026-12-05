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

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Matrix-Weighted Networks, Dynamical Matrices, and Partition Operators

This module formalizes the foundational mathematical objects of Lanhao Zhao,
*On Leader Selection for Strong Structural Controllability in Matrix-Weighted Networks*
(`arXiv:2607.28168`, Sections II and III.A–III.B):

* directed matrix-weighted graphs `MatrixWeightedGraph V d` with `d × d` interaction weight
  blocks and zero self-loops;
* the underlying structural digraph `MatrixWeightedGraph.supportDigraph`, in-neighbor sets,
  block in-degrees `MatrixWeightedGraph.blockInDegree`, generalized block Laplacian
  `MatrixWeightedGraph.blockLaplacian`, global state evolution matrix
  `MatrixWeightedGraph.stateMatrix`, and leader input matrix `leaderInputMatrix`;
* the controllable subspace `controllableSubspace`, controllable dimension `controllableDim`,
  strong structural controllability `IsStronglyStructurallyControllable`, and minimum SSCS
  dimension `sscsDim` across all same-support parameter realizations;
* the partition characteristic matrix `characteristicMatrix` (`P_π`) and its rank bound; and
* basis decompositions `BasisDecomp`, layer-specific subgraphs `layerDigraph`, and structural
  source components `IsStructuralSourceComponent` (`SSC-m`).

## Main declarations

* `Papers.arxiv_2607_28168.MatrixWeightedGraph`: directed matrix-weighted graph structure.
* `Papers.arxiv_2607_28168.MatrixWeightedGraph.supportDigraph`,
  `Papers.arxiv_2607_28168.MatrixWeightedGraph.blockInDegree`,
  `Papers.arxiv_2607_28168.MatrixWeightedGraph.blockLaplacian`,
  `Papers.arxiv_2607_28168.MatrixWeightedGraph.stateMatrix`,
  `Papers.arxiv_2607_28168.leaderInputMatrix`.
* `Papers.arxiv_2607_28168.controllableSubspace`,
  `Papers.arxiv_2607_28168.controllableDim`,
  `Papers.arxiv_2607_28168.IsStronglyStructurallyControllable`,
  `Papers.arxiv_2607_28168.sscsDim`,
  `Papers.arxiv_2607_28168.isStronglyStructurallyControllable_iff_sscsDim_eq`.
* `Papers.arxiv_2607_28168.characteristicMatrix`,
  `Papers.arxiv_2607_28168.rank_characteristicMatrix_le`.
* `Papers.arxiv_2607_28168.BasisDecomp`,
  `Papers.arxiv_2607_28168.IsLayerDecomp`,
  `Papers.arxiv_2607_28168.IsSameLayerSupport`,
  `Papers.arxiv_2607_28168.layerDigraph`,
  `Papers.arxiv_2607_28168.IsStructuralSourceComponent`.

## Source correspondence

Corresponds to `0730ldzxz.tex` (`arXiv:2607.28168`), Section II
(`eq:P_pi`, `eq:nodal_dyn`, `eq:global_dyn`, `eq:krylov`) and Section III.B (`G_m = (V, E_m)`).

## Formalization Notes

None in this definitions module; discrepancies in Lemma 2 / Theorem 1 and Theorem 5 are
documented and formalized in `Bottlenecks.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_28168

open scoped Kronecker
open Matrix

section GraphDefinitions

variable {V : Type*} {d : ℕ}

/-- A directed matrix-weighted network on vertex set `V` with `d`-dimensional agent states and
zero self-loops (`weight v v = 0`). The block `weight i j` represents the interaction matrix
$\mathcal{A}_{ij} \in \mathbb{R}^{d \times d}$ along the directed edge $v_j \to v_i$. -/
@[ext]
structure MatrixWeightedGraph (V : Type*) (d : ℕ) where
  /-- The $d \times d$ matrix weight $\mathcal{A}_{ij}$ along directed edge $v_j \to v_i$. -/
  weight : V → V → Matrix (Fin d) (Fin d) ℝ
  /-- Absence of self-loops: $\mathcal{A}_{ii} = 0_{d \times d}$ for every $v_i \in V$. -/
  weight_diag : ∀ v : V, weight v v = 0

attribute [simp] MatrixWeightedGraph.weight_diag

/-- The underlying structural directed graph $G = (V, E)$ of a matrix-weighted network, where
$(v_j, v_i) \in E$ (`Adj j i`) if and only if $\mathcal{A}_{ij} \neq 0$. -/
@[expose] def MatrixWeightedGraph.supportDigraph (G : MatrixWeightedGraph V d) : Digraph V where
  Adj j i := G.weight i j ≠ 0

/-- Definitional unfolding of `MatrixWeightedGraph.supportDigraph`. -/
theorem MatrixWeightedGraph.supportDigraph_def (G : MatrixWeightedGraph V d) :
    G.supportDigraph = ⟨fun j i ↦ G.weight i j ≠ 0⟩ :=
  rfl

/-- Adjacency characterization for `MatrixWeightedGraph.supportDigraph`. -/
@[simp, grind =]
theorem MatrixWeightedGraph.supportDigraph_adj (G : MatrixWeightedGraph V d) (j i : V) :
    G.supportDigraph.Adj j i ↔ G.weight i j ≠ 0 :=
  Iff.rfl

/-- The set of in-neighbors $N_i = \{v_j \in V \mid (v_j, v_i) \in E\}$ of vertex `i`. -/
@[expose] noncomputable def MatrixWeightedGraph.inNeighbors [Fintype V]
    (G : MatrixWeightedGraph V d) (i : V) : Finset V := by
  classical
  exact Finset.univ.filter fun j ↦ G.weight i j ≠ 0

/-- Definitional unfolding of `MatrixWeightedGraph.inNeighbors`. -/
theorem MatrixWeightedGraph.inNeighbors_def [Fintype V]
    (G : MatrixWeightedGraph V d) (i : V) :
    G.inNeighbors i = by
      classical
      exact Finset.univ.filter fun j ↦ G.weight i j ≠ 0 :=
  rfl

/-- Membership characterization for `MatrixWeightedGraph.inNeighbors`. -/
@[simp, grind =]
theorem MatrixWeightedGraph.mem_inNeighbors_iff [Fintype V]
    (G : MatrixWeightedGraph V d) (i j : V) :
    j ∈ G.inNeighbors i ↔ G.weight i j ≠ 0 := by
  classical
  simp [inNeighbors]

/-- The generalized block in-degree $d_i = \sum_{j \in N_i} \mathcal{A}_{ij}$ of vertex `i`. -/
@[expose] def MatrixWeightedGraph.blockInDegree [Fintype V]
    (G : MatrixWeightedGraph V d) (i : V) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j : V, G.weight i j

/-- Definitional unfolding of `MatrixWeightedGraph.blockInDegree`. -/
theorem MatrixWeightedGraph.blockInDegree_def [Fintype V]
    (G : MatrixWeightedGraph V d) (i : V) :
    G.blockInDegree i = ∑ j : V, G.weight i j :=
  rfl

/-- `MatrixWeightedGraph.blockInDegree` equals the sum over `inNeighbors`. -/
theorem MatrixWeightedGraph.blockInDegree_eq_sum_inNeighbors [Fintype V]
    (G : MatrixWeightedGraph V d) (i : V) :
    G.blockInDegree i = ∑ j ∈ G.inNeighbors i, G.weight i j := by
  classical
  rw [blockInDegree_def, inNeighbors_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : G.weight i j = 0 <;> simp [h]

/-- The generalized block Laplacian matrix $L = D - \mathcal{A} \in \mathbb{R}^{nd \times nd}$,
indexed by `V × Fin d`. -/
@[expose] def MatrixWeightedGraph.blockLaplacian [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) : Matrix (V × Fin d) (V × Fin d) ℝ :=
  Matrix.of fun p q ↦
    (if p.1 = q.1 then G.blockInDegree p.1 p.2 q.2 else 0) - G.weight p.1 q.1 p.2 q.2

/-- Definitional unfolding of `MatrixWeightedGraph.blockLaplacian`. -/
theorem MatrixWeightedGraph.blockLaplacian_def [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) :
    G.blockLaplacian = Matrix.of fun p q ↦
      (if p.1 = q.1 then G.blockInDegree p.1 p.2 q.2 else 0) - G.weight p.1 q.1 p.2 q.2 :=
  rfl

/-- Entrywise evaluation of `MatrixWeightedGraph.blockLaplacian`. -/
@[simp, grind =]
theorem MatrixWeightedGraph.blockLaplacian_apply [Fintype V] [DecidableEq V]
    (G : MatrixWeightedGraph V d) (p q : V × Fin d) :
    G.blockLaplacian p q =
      (if p.1 = q.1 then G.blockInDegree p.1 p.2 q.2 else 0) - G.weight p.1 q.1 p.2 q.2 :=
  rfl

/-- The global structural state evolution matrix $\bar{L} = (I_n \otimes A) - L$ on `V × Fin d`. -/
@[expose] def MatrixWeightedGraph.stateMatrix [Fintype V] [DecidableEq V]
    (A : Matrix (Fin d) (Fin d) ℝ) (G : MatrixWeightedGraph V d) :
    Matrix (V × Fin d) (V × Fin d) ℝ :=
  (1 : Matrix V V ℝ) ⊗ₖ A - G.blockLaplacian

/-- Definitional unfolding of `MatrixWeightedGraph.stateMatrix`. -/
theorem MatrixWeightedGraph.stateMatrix_def [Fintype V] [DecidableEq V]
    (A : Matrix (Fin d) (Fin d) ℝ) (G : MatrixWeightedGraph V d) :
    G.stateMatrix A = (1 : Matrix V V ℝ) ⊗ₖ A - G.blockLaplacian :=
  rfl

/-- Entrywise evaluation of `MatrixWeightedGraph.stateMatrix`. -/
@[simp, grind =]
theorem MatrixWeightedGraph.stateMatrix_apply [Fintype V] [DecidableEq V]
    (A : Matrix (Fin d) (Fin d) ℝ) (G : MatrixWeightedGraph V d) (p q : V × Fin d) :
    G.stateMatrix A p q =
      if p.1 = q.1 then (A - G.blockInDegree p.1) p.2 q.2 else G.weight p.1 q.1 p.2 q.2 := by
  simp only [stateMatrix_def, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    blockLaplacian_apply]
  split_ifs with h
  · simp [h]
  · simp

/-- The block-diagonal leader input matrix $M \in \mathbb{R}^{nd \times nd}$ whose $i$-th diagonal
block is $I_d$ if $v_i \in V_L$ and $0_d$ otherwise. -/
@[expose] def leaderInputMatrix [DecidableEq V] (leaders : Finset V) :
    Matrix (V × Fin d) (V × Fin d) ℝ :=
  Matrix.of fun p q ↦ if p.1 ∈ leaders ∧ p = q then 1 else 0

/-- Definitional unfolding of `leaderInputMatrix`. -/
theorem leaderInputMatrix_def [DecidableEq V] (leaders : Finset V) :
    leaderInputMatrix (d := d) leaders =
      Matrix.of fun p q ↦ if p.1 ∈ leaders ∧ p = q then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `leaderInputMatrix`. -/
@[simp, grind =]
theorem leaderInputMatrix_apply [DecidableEq V] (leaders : Finset V) (p q : V × Fin d) :
    leaderInputMatrix (d := d) leaders p q = if p.1 ∈ leaders ∧ p = q then 1 else 0 :=
  rfl

/-- Multiplication of a state vector by `leaderInputMatrix leaders` restricts coordinates to
`leaders`. -/
@[simp, grind =]
theorem leaderInputMatrix_mulVec [Fintype V] [DecidableEq V] (leaders : Finset V)
    (y : V × Fin d → ℝ) (p : V × Fin d) :
    (leaderInputMatrix (d := d) leaders *ᵥ y) p = if p.1 ∈ leaders then y p else 0 := by
  simp only [Matrix.mulVec, dotProduct, leaderInputMatrix_apply]
  by_cases hp : p.1 ∈ leaders
  · simp [hp]
  · simp [hp]

end GraphDefinitions

section ControllabilityDefinitions

variable {V : Type*} {d : ℕ}

/-- Two matrix-weighted networks on `V` have the same structural non-zero edge pattern
($w \in \Omega$) when `G'.weight i j ≠ 0 ↔ G.weight i j ≠ 0` for all `i, j`. -/
@[expose] def IsSameSupport (G' G : MatrixWeightedGraph V d) : Prop :=
  ∀ i j : V, G'.weight i j ≠ 0 ↔ G.weight i j ≠ 0

/-- Definitional unfolding of `IsSameSupport`. -/
theorem isSameSupport_def (G' G : MatrixWeightedGraph V d) :
    IsSameSupport G' G = ∀ i j : V, G'.weight i j ≠ 0 ↔ G.weight i j ≠ 0 :=
  rfl

/-- `IsSameSupport` is reflexive. -/
@[simp]
theorem isSameSupport_refl (G : MatrixWeightedGraph V d) : IsSameSupport G G :=
  fun _ _ ↦ Iff.rfl

/-- `IsSameSupport` is symmetric. -/
theorem IsSameSupport.symm {G' G : MatrixWeightedGraph V d} (h : IsSameSupport G' G) :
    IsSameSupport G G' :=
  fun i j ↦ (h i j).symm

/-- `IsSameSupport` is transitive. -/
theorem IsSameSupport.trans {G₁ G₂ G₃ : MatrixWeightedGraph V d}
    (h₁₂ : IsSameSupport G₁ G₂) (h₂₃ : IsSameSupport G₂ G₃) :
    IsSameSupport G₁ G₃ :=
  fun i j ↦ (h₁₂ i j).trans (h₂₃ i j)

variable [Fintype V] [DecidableEq V]

/-- The controllable subspace $\mathcal{W}_w = \sum_{k=0}^{nd-1} \mathrm{im}(\bar{L}^k M)$ of
the matrix-weighted networked system `(G, A)` with leader set `leaders`. -/
@[expose] noncomputable def controllableSubspace (A : Matrix (Fin d) (Fin d) ℝ)
    (G : MatrixWeightedGraph V d) (leaders : Finset V) : Submodule ℝ (V × Fin d → ℝ) :=
  Matrix.controllabilitySubspace (G.stateMatrix A) (leaderInputMatrix leaders)

/-- Definitional unfolding of `controllableSubspace`. -/
theorem controllableSubspace_def (A : Matrix (Fin d) (Fin d) ℝ)
    (G : MatrixWeightedGraph V d) (leaders : Finset V) :
    controllableSubspace A G leaders =
      Matrix.controllabilitySubspace (G.stateMatrix A) (leaderInputMatrix leaders) :=
  rfl

/-- The dimension $\dim(\mathcal{W}_w)$ of the controllable subspace for a fixed realization. -/
@[expose] noncomputable def controllableDim (A : Matrix (Fin d) (Fin d) ℝ)
    (G : MatrixWeightedGraph V d) (leaders : Finset V) : ℕ :=
  Matrix.controllabilityRank (G.stateMatrix A) (leaderInputMatrix leaders)

/-- Definitional unfolding of `controllableDim`. -/
theorem controllableDim_def (A : Matrix (Fin d) (Fin d) ℝ)
    (G : MatrixWeightedGraph V d) (leaders : Finset V) :
    controllableDim A G leaders =
      Matrix.controllabilityRank (G.stateMatrix A) (leaderInputMatrix leaders) :=
  rfl

/-- Global strong structural controllability ($\mathcal{W}' = nd$): the pair
$(\bar{L}(w), M)$ is controllable for every admissible same-support realization $w \in \Omega$. -/
@[expose] def IsStronglyStructurallyControllable (A : Matrix (Fin d) (Fin d) ℝ)
    (G : MatrixWeightedGraph V d) (leaders : Finset V) : Prop :=
  ∀ G' : MatrixWeightedGraph V d, IsSameSupport G' G →
    Matrix.IsControllable (G'.stateMatrix A) (leaderInputMatrix leaders)

/-- Definitional unfolding of `IsStronglyStructurallyControllable`. -/
theorem isStronglyStructurallyControllable_def (A : Matrix (Fin d) (Fin d) ℝ)
    (G : MatrixWeightedGraph V d) (leaders : Finset V) :
    IsStronglyStructurallyControllable A G leaders =
      ∀ G' : MatrixWeightedGraph V d, IsSameSupport G' G →
        Matrix.IsControllable (G'.stateMatrix A) (leaderInputMatrix leaders) :=
  rfl

/-- The minimum controllable subspace dimension
$\mathcal{W}' = \min_{w \in \Omega} \dim(\mathcal{W}_w)$
over all admissible same-support realizations. -/
@[expose] noncomputable def sscsDim (A : Matrix (Fin d) (Fin d) ℝ)
    (G : MatrixWeightedGraph V d) (leaders : Finset V) : ℕ :=
  sInf {k : ℕ | ∃ G' : MatrixWeightedGraph V d,
    IsSameSupport G' G ∧ controllableDim A G' leaders = k}

/-- Definitional unfolding of `sscsDim`. -/
theorem sscsDim_def (A : Matrix (Fin d) (Fin d) ℝ)
    (G : MatrixWeightedGraph V d) (leaders : Finset V) :
    sscsDim A G leaders =
      sInf {k : ℕ | ∃ G' : MatrixWeightedGraph V d,
        IsSameSupport G' G ∧ controllableDim A G' leaders = k} :=
  rfl

/-- For every admissible realization `G'` with the same support as `G`, `sscsDim` is bounded above
by `controllableDim A G' leaders`. -/
theorem sscsDim_le_controllableDim {A : Matrix (Fin d) (Fin d) ℝ}
    {G G' : MatrixWeightedGraph V d} (hsupp : IsSameSupport G' G) (leaders : Finset V) :
    sscsDim A G leaders ≤ controllableDim A G' leaders :=
  Nat.sInf_le ⟨G', hsupp, rfl⟩

/-- `sscsDim` is always bounded above by the nominal `controllableDim A G leaders`. -/
theorem sscsDim_le_self (A : Matrix (Fin d) (Fin d) ℝ)
    (G : MatrixWeightedGraph V d) (leaders : Finset V) :
    sscsDim A G leaders ≤ controllableDim A G leaders :=
  sscsDim_le_controllableDim (isSameSupport_refl G) leaders

/-- Global strong structural controllability holds if and only if $\mathcal{W}' = nd$. -/
theorem isStronglyStructurallyControllable_iff_sscsDim_eq (A : Matrix (Fin d) (Fin d) ℝ)
    (G : MatrixWeightedGraph V d) (leaders : Finset V) :
    IsStronglyStructurallyControllable A G leaders ↔
      sscsDim A G leaders = Fintype.card V * d := by
  let S : Set ℕ := {k : ℕ | ∃ G' : MatrixWeightedGraph V d,
    IsSameSupport G' G ∧ controllableDim A G' leaders = k}
  have hne : S.Nonempty := ⟨controllableDim A G leaders, G, isSameSupport_refl G, rfl⟩
  have hle_top : ∀ G' : MatrixWeightedGraph V d,
      controllableDim A G' leaders ≤ Fintype.card V * d := by
    intro G'
    simpa [controllableDim_def] using
      Matrix.controllabilityRank_le (G'.stateMatrix A) (leaderInputMatrix leaders)
  constructor
  · intro hsscs
    rw [sscsDim_def]
    refine le_antisymm ?_ (le_csInf hne ?_)
    · obtain ⟨k, hk⟩ := hne
      rcases hk with ⟨G', hsupp, rfl⟩
      have hmem : controllableDim A G' leaders ∈ S := ⟨G', hsupp, rfl⟩
      exact (Nat.sInf_le hmem).trans (hle_top G')
    · rintro k ⟨G', hsupp, rfl⟩
      have hfull := (Matrix.controllabilityRank_eq_card_iff_isControllable
        (G'.stateMatrix A) (leaderInputMatrix leaders)).mpr (hsscs G' hsupp)
      simpa [controllableDim_def] using hfull.ge
  · intro heq G' hsupp
    have hlow : Fintype.card V * d ≤ controllableDim A G' leaders :=
      heq ▸ sscsDim_le_controllableDim hsupp leaders
    have hdim : controllableDim A G' leaders = Fintype.card V * d :=
      le_antisymm (hle_top G') hlow
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable]
    simpa [controllableDim_def] using hdim

end ControllabilityDefinitions

section PartitionOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The partition characteristic matrix $P_\pi \in \mathbb{R}^{nd \times kd}$ mapping cell-level
vectors to node-level state vectors: $(P_\pi)_{(i,\alpha),(c,\beta)} = 1$ if $v_i \in c$ and
$\alpha = \beta$, and $0$ otherwise. -/
@[expose] def characteristicMatrix (π : Finpartition (Finset.univ : Finset V)) :
    Matrix (V × Fin d) (π.parts × Fin d) ℝ :=
  Matrix.of fun p q ↦ if p.1 ∈ q.1.1 ∧ p.2 = q.2 then 1 else 0

/-- Definitional unfolding of `characteristicMatrix`. -/
theorem characteristicMatrix_def (π : Finpartition (Finset.univ : Finset V)) :
    characteristicMatrix (d := d) π =
      Matrix.of fun p q ↦ if p.1 ∈ q.1.1 ∧ p.2 = q.2 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `characteristicMatrix`. -/
@[simp, grind =]
theorem characteristicMatrix_apply (π : Finpartition (Finset.univ : Finset V))
    (p : V × Fin d) (q : π.parts × Fin d) :
    characteristicMatrix (d := d) π p q = if p.1 ∈ q.1.1 ∧ p.2 = q.2 then 1 else 0 :=
  rfl

/-- The rank of the partition characteristic matrix $P_\pi \in \mathbb{R}^{nd \times kd}$ is at
most $|\pi| \cdot d$. -/
theorem rank_characteristicMatrix_le (π : Finpartition (Finset.univ : Finset V)) :
    (characteristicMatrix (d := d) π).rank ≤ π.parts.card * d := by
  calc
    (characteristicMatrix (d := d) π).rank ≤ Fintype.card (π.parts × Fin d) := by
      simpa [Matrix.rank] using
        LinearMap.finrank_range_le (characteristicMatrix (d := d) π).mulVecLin
    _ = π.parts.card * d := by simp

end PartitionOperators

section BasisDecomposition

variable {V ι : Type*} {d : ℕ}

/-- A basis decomposition of $\mathbb{R}^{d \times d}$ (or the interaction matrix space) into a
family of linearly independent basis matrices $\{B_m\}_{m \in \iota}$. -/
structure BasisDecomp (d : ℕ) (ι : Type*) where
  /-- The basis matrices $B_m \in \mathbb{R}^{d \times d}$. -/
  basis : ι → Matrix (Fin d) (Fin d) ℝ
  /-- Linear independence of the basis family over $\mathbb{R}$. -/
  linearIndependent : LinearIndependent ℝ basis

/-- A scalar layer decomposition $w_{ij}^{(m)}$ of a matrix-weighted network `G` along a basis
family `B` satisfies $\mathcal{A}_{ij} = \sum_{m \in \iota} w_{ij}^{(m)} B_m$. -/
@[expose] def IsLayerDecomp [Fintype ι] (B : BasisDecomp d ι)
    (w : ι → V → V → ℝ) (G : MatrixWeightedGraph V d) : Prop :=
  ∀ i j : V, G.weight i j = ∑ m : ι, w m i j • B.basis m

/-- Definitional unfolding of `IsLayerDecomp`. -/
theorem isLayerDecomp_def [Fintype ι] (B : BasisDecomp d ι)
    (w : ι → V → V → ℝ) (G : MatrixWeightedGraph V d) :
    IsLayerDecomp B w G = ∀ i j : V, G.weight i j = ∑ m : ι, w m i j • B.basis m :=
  rfl

/-- Two layer-scalar decompositions `w'` and `w` preserve the exact layer-by-layer support pattern
when `w' m i j ≠ 0 ↔ w m i j ≠ 0` for every layer `m` and pair `i, j`. -/
@[expose] def IsSameLayerSupport (w' w : ι → V → V → ℝ) : Prop :=
  ∀ (m : ι) (i j : V), w' m i j ≠ 0 ↔ w m i j ≠ 0

/-- Definitional unfolding of `IsSameLayerSupport`. -/
theorem isSameLayerSupport_def (w' w : ι → V → V → ℝ) :
    IsSameLayerSupport w' w = ∀ (m : ι) (i j : V), w' m i j ≠ 0 ↔ w m i j ≠ 0 :=
  rfl

/-- Preserving layer-by-layer support along a linearly independent basis `B` implies preserving
block-level edge support `IsSameSupport G' G`. -/
theorem IsSameLayerSupport.isSameSupport [Fintype ι] {B : BasisDecomp d ι}
    {w' w : ι → V → V → ℝ} {G' G : MatrixWeightedGraph V d}
    (hw' : IsLayerDecomp B w' G') (hw : IsLayerDecomp B w G)
    (hsupp : IsSameLayerSupport w' w) :
    IsSameSupport G' G := by
  intro i j
  rw [hw' i j, hw i j]
  have hiff : (∑ m : ι, w' m i j • B.basis m = 0) ↔ (∑ m : ι, w m i j • B.basis m = 0) := by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hw0 := Fintype.linearIndependent_iff.mp B.linearIndependent (fun m ↦ w' m i j) h0
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [(not_iff_not.mp (hsupp m i j)).mp (hw0 m), zero_smul]
    · have hw0 := Fintype.linearIndependent_iff.mp B.linearIndependent (fun m ↦ w m i j) h0
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [(not_iff_not.mp (hsupp m i j)).mpr (hw0 m), zero_smul]
  exact not_iff_not.mpr hiff

/-- The layer-specific directed subgraph $G_m = (V, E_m)$ governed by basis $B_m$, where
$(j, i) \in E_m$ (`Adj j i`) if and only if $w_{ij}^{(m)} \neq 0$. -/
@[expose] def layerDigraph (w : ι → V → V → ℝ) (m : ι) : Digraph V where
  Adj j i := w m i j ≠ 0

/-- Definitional unfolding of `layerDigraph`. -/
theorem layerDigraph_def (w : ι → V → V → ℝ) (m : ι) :
    layerDigraph w m = ⟨fun j i ↦ w m i j ≠ 0⟩ :=
  rfl

/-- Adjacency characterization for `layerDigraph`. -/
@[simp, grind =]
theorem layerDigraph_adj (w : ι → V → V → ℝ) (m : ι) (j i : V) :
    (layerDigraph w m).Adj j i ↔ w m i j ≠ 0 :=
  Iff.rfl

/-- A Structural Source Component (`SSC-m`) in a directed graph `D` is a strongly connected
component `C` having zero incoming edges from outside `C`, i.e., a source in `D.condensation`. -/
@[expose] def IsStructuralSourceComponent (D : Digraph V)
    (C : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩) : Prop :=
  D.condensation.IsSource C

/-- Definitional unfolding of `IsStructuralSourceComponent`. -/
theorem isStructuralSourceComponent_def (D : Digraph V)
    (C : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩) :
    IsStructuralSourceComponent D C = D.condensation.IsSource C :=
  rfl

/-- A strongly connected component `C` is a structural source component iff no vertex outside `C`
has a directed edge into any vertex inside `C`. -/
theorem isStructuralSourceComponent_iff (D : Digraph V)
    (C : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩) :
    IsStructuralSourceComponent D C ↔
      ∀ u v : V, @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v = C →
        D.Adj u v → @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u = C := by
  rw [isStructuralSourceComponent_def, Digraph.isSource_iff]
  constructor
  · intro h u v hv huv
    by_contra hu
    apply h (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u)
    rw [Digraph.condensation_adj]
    exact ⟨hu, u, v, rfl, hv, huv⟩
  · intro h C' hC'
    rw [Digraph.condensation_adj] at hC'
    rcases hC' with ⟨hne, u, v, rfl, rfl, huv⟩
    exact hne (h u v rfl huv)

end BasisDecomposition

end Papers.arxiv_2607_28168
