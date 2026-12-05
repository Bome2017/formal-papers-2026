module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanhao Zhao, "On the Strong Structural
   Controllability of Matrix-Weighted Networks", arXiv:2607.27852 (v1),
   https://arxiv.org/abs/2607.27852. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Matrix-Weighted Network Dynamics, Equitable Partitions, and Layered Evaluation

Formalizes the dynamical model, generalized equitable partition theory, upper bound on the
strong structural controllable subspace (SSCS), and matrix space basis decomposition from Sections 2
and 3.1--3.2 of `arXiv:2607.27852v1` (*On the Strong Structural Controllability of Matrix-Weighted
Networks* by Lanhao Zhao).

## Main declarations

* `Papers.«arxiv-2607.27852».MatrixWeightedNetwork`: directed matrix-weighted multi-agent network
  with higher-order internal agent dynamics `dyn` and leader set `leaders`.
* `Papers.«arxiv-2607.27852».MatrixWeightedNetwork.inDegree`,
  `Papers.«arxiv-2607.27852».MatrixWeightedNetwork.origLaplacian`,
  `Papers.«arxiv-2607.27852».MatrixWeightedNetwork.systemMatrix`: generalized in-degree,
  Laplacian, and closed-loop state matrix `L = (I_n ⊗ A) - L_orig`.
* `Papers.«arxiv-2607.27852».leaderInputMatrix`,
  `Papers.«arxiv-2607.27852».MatrixWeightedNetwork.controllableSubspace`,
  `Papers.«arxiv-2607.27852».sscsSubspace`, `Papers.«arxiv-2607.27852».sscsMinDim`: leader input
  matrix, controllable subspace, strong structural controllable subspace (SSCS), and minimum
  controllable subspace dimension across admissible weight selections.
* `Papers.«arxiv-2607.27852».sscsSubspace_le_of_forall_le`: Lemma 1 (uniform upper bound on SSCS).
* `Papers.«arxiv-2607.27852».IsMatrixEquitable`, `Papers.«arxiv-2607.27852».charMatrix`,
  `Papers.«arxiv-2607.27852».exists_quotientMatrix_of_isMatrixEquitable`,
  `Papers.«arxiv-2607.27852».range_charMatrix_invariant`: Definition 1 and Lemma 2 (quotient
  matrix intertwiner `L P_π = P_π L_π` and `L`-invariance of `im(P_π)`).
* `Papers.«arxiv-2607.27852».sscsSubspace_le_range_charMatrix`,
  `Papers.«arxiv-2607.27852».finrank_sscsSubspace_le`,
  `Papers.«arxiv-2607.27852».sscsMinDim_le`: Theorem 1 (`W' ⊆ im(P_{π_jm})` and
  `dim(W') ≤ |π_jm| * d`).
* `Papers.«arxiv-2607.27852».layerWeight`, `Papers.«arxiv-2607.27852».layerProjectedAdj`,
  `Papers.«arxiv-2607.27852».isMatrixEquitable_layerProjectedAdj_iff`,
  `Papers.«arxiv-2607.27852».layered_quotient_and_invariant`: Theorem 2 (layered evaluation via
  matrix space basis decomposition).

## Source correspondence

* `0729djhf.tex`, Section 2 (`0729djhf.tex:51-92`):
  `MatrixWeightedNetwork`, `inDegree`, `origLaplacian`, `systemMatrix`, `leaderInputMatrix`,
  `charMatrix`.
* Section 3.1 (`0729djhf.tex:95-140`):
  * Lemma 1 (`0729djhf.tex:102`): `sscsSubspace_le_of_forall_le`.
  * Definition 1 (`0729djhf.tex:106-109`): `IsMatrixEquitable`.
  * Lemma 2 (`0729djhf.tex:111`): `exists_quotientMatrix_of_isMatrixEquitable`,
    `range_charMatrix_invariant`.
  * Theorem 1 (`0729djhf.tex:129`): `sscsSubspace_le_range_charMatrix`,
    `finrank_sscsSubspace_le`, `sscsMinDim_le`.
* Section 3.2 (`0729djhf.tex:141-173`):
  * Theorem 2 (`0729djhf.tex:161-164`): `isMatrixEquitable_layerProjectedAdj_iff`,
    `layered_quotient_and_invariant`.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2607_27852

section NetworkModel

variable {V ι : Type*}

/-- A directed matrix-weighted multi-agent network on vertex set `V` with agent state space
`ι → ℝ`. The block entry `adj i j` specifies the directed matrix weight from node `j` to node `i`,
`dyn` is the internal agent dynamics matrix, and `leaders` is the set of leader vertices. -/
structure MatrixWeightedNetwork (V ι : Type*) where
  /-- Block adjacency weights `adj i j` for information directed from `j` to `i`. -/
  adj : V → V → Matrix ι ι ℝ
  /-- Absence of self-loops (`adj v v = 0`). -/
  adj_diag : ∀ v : V, adj v v = 0
  /-- Common internal agent dynamics matrix `A`. -/
  dyn : Matrix ι ι ℝ
  /-- Set of leader vertices receiving external control inputs. -/
  leaders : Finset V

/-- The matrix in-degree `d_i = ∑ j, adj i j` of vertex `i` in a matrix-weighted network. -/
def MatrixWeightedNetwork.inDegree [Fintype V] (G : MatrixWeightedNetwork V ι) (i : V) :
    Matrix ι ι ℝ :=
  ∑ j : V, G.adj i j

/-- Definitional unfolding of `MatrixWeightedNetwork.inDegree`. -/
theorem MatrixWeightedNetwork.inDegree_def [Fintype V] (G : MatrixWeightedNetwork V ι) (i : V) :
    G.inDegree i = ∑ j : V, G.adj i j :=
  rfl

/-- The generalized block Laplacian matrix `L_orig = D - A` of a matrix-weighted network, with
diagonal blocks `d_i` and off-diagonal blocks `-adj i j`. -/
def MatrixWeightedNetwork.origLaplacian [Fintype V] [DecidableEq V]
    (G : MatrixWeightedNetwork V ι) : Matrix (V × ι) (V × ι) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then G.inDegree p.1 p.2 q.2 else -G.adj p.1 q.1 p.2 q.2

/-- Definitional unfolding of `MatrixWeightedNetwork.origLaplacian`. -/
theorem MatrixWeightedNetwork.origLaplacian_def [Fintype V] [DecidableEq V]
    (G : MatrixWeightedNetwork V ι) :
    G.origLaplacian =
      Matrix.of fun p q ↦ if p.1 = q.1 then G.inDegree p.1 p.2 q.2 else -G.adj p.1 q.1 p.2 q.2 :=
  rfl

/-- Entrywise evaluation of `MatrixWeightedNetwork.origLaplacian`. -/
@[simp]
theorem MatrixWeightedNetwork.origLaplacian_apply [Fintype V] [DecidableEq V]
    (G : MatrixWeightedNetwork V ι) (i j : V) (a b : ι) :
    G.origLaplacian (i, a) (j, b) =
      if i = j then G.inDegree i a b else -G.adj i j a b :=
  rfl

/-- The closed-loop higher-order system matrix `L = (I_n ⊗ A) - L_orig` integrating the internal
dynamics `dyn` into the diagonal blocks of the generalized Laplacian. -/
def MatrixWeightedNetwork.systemMatrix [Fintype V] [DecidableEq V]
    (G : MatrixWeightedNetwork V ι) : Matrix (V × ι) (V × ι) ℝ :=
  (1 : Matrix V V ℝ) ⊗ₖ G.dyn - G.origLaplacian

/-- Definitional unfolding of `MatrixWeightedNetwork.systemMatrix`. -/
theorem MatrixWeightedNetwork.systemMatrix_def [Fintype V] [DecidableEq V]
    (G : MatrixWeightedNetwork V ι) :
    G.systemMatrix = (1 : Matrix V V ℝ) ⊗ₖ G.dyn - G.origLaplacian :=
  rfl

/-- Entrywise block formula for `MatrixWeightedNetwork.systemMatrix`: diagonal blocks equal
`dyn - inDegree i`, and off-diagonal blocks equal `adj i j`. -/
@[simp]
theorem MatrixWeightedNetwork.systemMatrix_apply [Fintype V] [DecidableEq V]
    (G : MatrixWeightedNetwork V ι) (i j : V) (a b : ι) :
    G.systemMatrix (i, a) (j, b) =
      if i = j then (G.dyn - G.inDegree i) a b else G.adj i j a b := by
  by_cases h : i = j
  · subst h
    simp [systemMatrix, Matrix.kroneckerMap_apply]
  · simp [systemMatrix, Matrix.kroneckerMap_apply, h]

/-- The leader input matrix `M` over `R` with block-diagonal entries `I` on `leaders` and `0` on
followers. -/
def leaderInputMatrix (leaders : Finset V) (ι : Type*) (R : Type*)
    [DecidableEq V] [DecidableEq ι] [Zero R] [One R] :
    Matrix (V × ι) ({v : V // v ∈ leaders} × ι) R :=
  Matrix.of fun p q ↦ if p.1 = q.1.1 ∧ p.2 = q.2 then 1 else 0

/-- Definitional unfolding of `leaderInputMatrix`. -/
theorem leaderInputMatrix_def (leaders : Finset V) (ι : Type*) (R : Type*)
    [DecidableEq V] [DecidableEq ι] [Zero R] [One R] :
    leaderInputMatrix leaders ι R =
      Matrix.of fun p q ↦ if p.1 = q.1.1 ∧ p.2 = q.2 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `leaderInputMatrix`. -/
@[simp]
theorem leaderInputMatrix_apply (leaders : Finset V) (ι : Type*) (R : Type*)
    [DecidableEq V] [DecidableEq ι] [Zero R] [One R]
    (i : V) (a : ι) (l : {v : V // v ∈ leaders}) (b : ι) :
    leaderInputMatrix leaders ι R (i, a) (l, b) = if i = l.1 ∧ a = b then 1 else 0 :=
  rfl

/-- The Kalman controllable subspace `⟨L | M⟩` of a matrix-weighted network `G`. -/
noncomputable def MatrixWeightedNetwork.controllableSubspace
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : MatrixWeightedNetwork V ι) : Submodule ℝ (V × ι → ℝ) :=
  Matrix.controllabilitySubspace G.systemMatrix (leaderInputMatrix G.leaders ι ℝ)

/-- Definitional unfolding of `MatrixWeightedNetwork.controllableSubspace`. -/
theorem MatrixWeightedNetwork.controllableSubspace_def
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : MatrixWeightedNetwork V ι) :
    G.controllableSubspace =
      Matrix.controllabilitySubspace G.systemMatrix (leaderInputMatrix G.leaders ι ℝ) :=
  rfl

/-- Equivalence between `controllableSubspace` and the infinite-horizon Kalman reachable
submodule `Matrix.reachableSubmodule`. -/
theorem MatrixWeightedNetwork.controllableSubspace_eq_reachableSubmodule
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : MatrixWeightedNetwork V ι) :
    G.controllableSubspace =
      Matrix.reachableSubmodule G.systemMatrix (leaderInputMatrix G.leaders ι ℝ) :=
  Matrix.controllabilitySubspace_eq_reachableSubmodule _ _

end NetworkModel

section EquitableAndUpperBound

variable {V ι κ : Type*}

/-- The strong structural controllable subspace (SSCS) `W' = ⋂_{G ∈ adm} W_G` across an admissible
family `adm` of matrix-weighted network configurations. -/
noncomputable def sscsSubspace [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (adm : Set (MatrixWeightedNetwork V ι)) : Submodule ℝ (V × ι → ℝ) :=
  ⨅ G ∈ adm, G.controllableSubspace

/-- Definitional unfolding of `sscsSubspace`. -/
theorem sscsSubspace_def [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (adm : Set (MatrixWeightedNetwork V ι)) :
    sscsSubspace adm = ⨅ G ∈ adm, G.controllableSubspace :=
  rfl

/-- Minimum controllable subspace dimension across a family `adm` of admissible matrix-weighted
network realizations. -/
noncomputable def sscsMinDim [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (adm : Set (MatrixWeightedNetwork V ι)) : ℕ :=
  sInf ((fun G ↦ Module.finrank ℝ G.controllableSubspace) '' adm)

/-- Definitional unfolding of `sscsMinDim`. -/
theorem sscsMinDim_def [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (adm : Set (MatrixWeightedNetwork V ι)) :
    sscsMinDim adm = sInf ((fun G ↦ Module.finrank ℝ G.controllableSubspace) '' adm) :=
  rfl

/-- The SSCS `sscsSubspace adm` is contained in `G.controllableSubspace` for every admissible
configuration `G ∈ adm`. -/
theorem sscsSubspace_le_of_mem [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {adm : Set (MatrixWeightedNetwork V ι)} {G : MatrixWeightedNetwork V ι} (hG : G ∈ adm) :
    sscsSubspace adm ≤ G.controllableSubspace :=
  iInf₂_le G hG

/-- **Lemma 1** (`0729djhf.tex:102`): If `G.controllableSubspace ≤ W_star` for every admissible
configuration `G ∈ adm` in a nonempty admissible family `adm`, then `sscsSubspace adm ≤ W_star`. -/
theorem sscsSubspace_le_of_forall_le [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (adm : Set (MatrixWeightedNetwork V ι)) (hadm : adm.Nonempty)
    {W_star : Submodule ℝ (V × ι → ℝ)}
    (h : ∀ G ∈ adm, G.controllableSubspace ≤ W_star) :
    sscsSubspace adm ≤ W_star :=
  let ⟨G, hG⟩ := hadm
  (sscsSubspace_le_of_mem hG).trans (h G hG)

/-- **Definition 1** (`0729djhf.tex:106-109`): A partition `π : V → κ` of `V` is an equitable
partition (EP) for matrix weights `adj` if for every pair of nodes `r, s` in the same cell
(`π r = π s`) and every target cell `c : κ`, their incoming matrix weight sums from cell `c`
agree. -/
def IsMatrixEquitable [Fintype V] [DecidableEq κ]
    (π : V → κ) (adj : V → V → Matrix ι ι ℝ) : Prop :=
  ∀ r s : V, π r = π s → ∀ c : κ,
    ∑ t ∈ Finset.univ.filter (fun t ↦ π t = c), adj r t =
      ∑ t ∈ Finset.univ.filter (fun t ↦ π t = c), adj s t

/-- Definitional unfolding of `IsMatrixEquitable`. -/
theorem isMatrixEquitable_def [Fintype V] [DecidableEq κ]
    (π : V → κ) (adj : V → V → Matrix ι ι ℝ) :
    IsMatrixEquitable π adj ↔
      ∀ r s : V, π r = π s → ∀ c : κ,
        ∑ t ∈ Finset.univ.filter (fun t ↦ π t = c), adj r t =
          ∑ t ∈ Finset.univ.filter (fun t ↦ π t = c), adj s t :=
  Iff.rfl

/-- The block characteristic matrix `P_π ∈ ℝ^{(V × ι) × (κ × ι)}` of a partition `π : V → κ`,
placing `I_d` in block `(v, c)` when `π v = c` and `0` otherwise. -/
def charMatrix (π : V → κ) (ι : Type*) [DecidableEq κ] [DecidableEq ι] :
    Matrix (V × ι) (κ × ι) ℝ :=
  Matrix.of fun p q ↦ if π p.1 = q.1 ∧ p.2 = q.2 then 1 else 0

/-- Definitional unfolding of `charMatrix`. -/
theorem charMatrix_def (π : V → κ) (ι : Type*) [DecidableEq κ] [DecidableEq ι] :
    charMatrix π ι = Matrix.of fun p q ↦ if π p.1 = q.1 ∧ p.2 = q.2 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `charMatrix`. -/
@[simp]
theorem charMatrix_apply (π : V → κ) (ι : Type*) [DecidableEq κ] [DecidableEq ι]
    (v : V) (a : ι) (c : κ) (b : ι) :
    charMatrix π ι (v, a) (c, b) = if π v = c ∧ a = b then 1 else 0 :=
  rfl

/-- Action of `charMatrix π ι` on a cell-level vector `y : κ × ι → ℝ`. -/
@[simp]
theorem charMatrix_mulVec [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (π : V → κ) (y : κ × ι → ℝ) (v : V) (a : ι) :
    (charMatrix π ι *ᵥ y) (v, a) = y (π v, a) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, charMatrix_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single (π v)]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [Ne.symm hka]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro c _ hcr; simp [Ne.symm hcr]
  · intro hpr; exact absurd (Finset.mem_univ (π v)) hpr

/-- Helper computing the `(r, a), (j, b)` entry of `G.systemMatrix * charMatrix π ι`. -/
private theorem systemMatrix_mul_charMatrix_apply
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : MatrixWeightedNetwork V ι) (π : V → κ) (r : V) (a : ι) (j : κ) (b : ι) :
    (G.systemMatrix * charMatrix π ι) (r, a) (j, b) =
      (if π r = j then G.dyn a b - ∑ c ∈ Finset.univ.filter (fun c ↦ c ≠ j),
          (∑ t ∈ Finset.univ.filter (fun t ↦ π t = c), G.adj r t) a b
       else (∑ t ∈ Finset.univ.filter (fun t ↦ π t = j), G.adj r t) a b) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ t : V,
      ∑ k : ι, G.systemMatrix (r, a) (t, k) * charMatrix π ι (t, k) (j, b) =
        if π t = j then G.systemMatrix (r, a) (t, b) else 0 := by
    intro t
    by_cases hpt : π t = j <;> simp [hpt]
  simp_rw [hinner, ← Finset.sum_filter]
  by_cases hpr : π r = j
  · simp only [hpr, ↓reduceIte]
    have hsplit : ∑ t ∈ Finset.univ.filter (fun t ↦ π t = j), G.systemMatrix (r, a) (t, b) =
        G.systemMatrix (r, a) (r, b) +
          ∑ t ∈ (Finset.univ.filter (fun t ↦ π t = j)).erase r, G.systemMatrix (r, a) (t, b) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpr⟩)]
    rw [hsplit, G.systemMatrix_apply r r a b]
    simp only [↓reduceIte, Matrix.sub_apply]
    have hoff : ∑ t ∈ (Finset.univ.filter (fun t ↦ π t = j)).erase r,
        G.systemMatrix (r, a) (t, b) =
        ∑ t ∈ Finset.univ.filter (fun t ↦ π t = j), G.adj r t a b := by
      have h1 : ∑ t ∈ (Finset.univ.filter (fun t ↦ π t = j)).erase r,
          G.systemMatrix (r, a) (t, b) =
          ∑ t ∈ (Finset.univ.filter (fun t ↦ π t = j)).erase r, G.adj r t a b := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htr : t ≠ r := (Finset.mem_erase.mp ht).1
        simp [htr.symm]
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpr⟩),
        G.adj_diag r, Matrix.zero_apply, zero_add]
    rw [hoff]
    have hdeg : G.inDegree r a b =
        (∑ t ∈ Finset.univ.filter (fun t ↦ π t = j), G.adj r t a b) +
          ∑ c ∈ Finset.univ.filter (fun c ↦ c ≠ j),
            (∑ t ∈ Finset.univ.filter (fun t ↦ π t = c), G.adj r t) a b := by
      rw [MatrixWeightedNetwork.inDegree_def, Matrix.sum_apply]
      have hfib := (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset κ))
        (g := π) (fun _ _ ↦ Finset.mem_univ _) (fun t ↦ G.adj r t a b)).symm
      rw [hfib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      rw [Finset.filter_ne']
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.sum_apply]
    rw [hdeg]
    simp only [Matrix.sum_apply]
    ring
  · simp only [hpr, ↓reduceIte, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hpt : π t = j := (Finset.mem_filter.mp ht).2
    have hrt : r ≠ t := fun h ↦ hpr (h ▸ hpt)
    simp [hrt]

/-- **Lemma 2 (part 1)** (`0729djhf.tex:111`): If `π : V → κ` is an equitable partition for
`G.adj`, there exists a quotient matrix `L_π : Matrix (κ × ι) (κ × ι) ℝ` satisfying the
intertwining relation `G.systemMatrix * charMatrix π ι = charMatrix π ι * L_π`. -/
theorem exists_quotientMatrix_of_isMatrixEquitable
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : MatrixWeightedNetwork V ι) {π : V → κ} (hπ : IsMatrixEquitable π G.adj) :
    ∃ L_π : Matrix (κ × ι) (κ × ι) ℝ,
      G.systemMatrix * charMatrix π ι = charMatrix π ι * L_π := by
  classical
  let rep : κ → Option V := fun i ↦ (Finset.univ.filter fun v ↦ π v = i).toList.head?
  have hrep : ∀ i : κ, ∀ v : V, rep i = some v → π v = i := by
    intro i v hv
    have hmem : v ∈ (Finset.univ.filter fun u ↦ π u = i).toList := List.mem_of_mem_head? hv
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
  let L_π : Matrix (κ × ι) (κ × ι) ℝ := Matrix.of fun p q ↦
    match rep p.1 with
    | none => 0
    | some r => (G.systemMatrix * charMatrix π ι) (r, p.2) (q.1, q.2)
  refine ⟨L_π, ?_⟩
  ext ⟨r, a⟩ ⟨j, b⟩
  have hcol : ∑ c : κ, ∑ k : ι, charMatrix π ι (r, a) (c, k) * L_π (c, k) (j, b) =
      L_π (π r, a) (j, b) := by
    rw [Finset.sum_eq_single (π r)]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [Ne.symm hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro c _ hcr; simp [Ne.symm hcr]
    · intro hpr; exact absurd (Finset.mem_univ (π r)) hpr
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, hcol]
  have hne : (Finset.univ.filter fun v ↦ π v = π r).toList ≠ [] := by
    rw [ne_eq, Finset.toList_eq_nil, Finset.filter_eq_empty_iff]
    push Not
    exact ⟨r, Finset.mem_univ r, rfl⟩
  cases hopt : rep (π r) with
  | none =>
    exfalso
    exact hne (List.head?_eq_none_iff.mp hopt)
  | some r₀ =>
    have hpr₀ : π r₀ = π r := hrep (π r) r₀ hopt
    dsimp only [L_π, Matrix.of_apply]
    rw [hopt]
    dsimp only
    rw [← Fintype.sum_prod_type (f := fun p : V × ι ↦
          G.systemMatrix (r, a) p * charMatrix π ι p (j, b)),
      ← Matrix.mul_apply, systemMatrix_mul_charMatrix_apply,
      systemMatrix_mul_charMatrix_apply, hpr₀]
    by_cases hpr : π r = j
    · simp only [hpr, ↓reduceIte]
      have hsum : ∑ c ∈ Finset.univ.filter (fun c : κ ↦ c ≠ j),
            (∑ t ∈ Finset.univ.filter (fun t ↦ π t = c), G.adj r t) a b =
          ∑ c ∈ Finset.univ.filter (fun c : κ ↦ c ≠ j),
            (∑ t ∈ Finset.univ.filter (fun t ↦ π t = c), G.adj r₀ t) a b := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hπ r r₀ hpr₀.symm c]
      rw [hsum]
    · simp only [hpr, ↓reduceIte]
      rw [hπ r r₀ hpr₀.symm j]

/-- **Lemma 2 (part 2)** (`0729djhf.tex:111`): If `π : V → κ` is an equitable partition for
`G.adj`, then `LinearMap.range (charMatrix π ι).mulVecLin` is `G.systemMatrix`-invariant. -/
theorem range_charMatrix_invariant
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : MatrixWeightedNetwork V ι) {π : V → κ} (hπ : IsMatrixEquitable π G.adj)
    {x : V × ι → ℝ} (hx : x ∈ LinearMap.range (charMatrix π ι).mulVecLin) :
    G.systemMatrix *ᵥ x ∈ LinearMap.range (charMatrix π ι).mulVecLin := by
  obtain ⟨L_π, hL⟩ := exists_quotientMatrix_of_isMatrixEquitable G hπ
  obtain ⟨y, rfl⟩ := hx
  refine ⟨L_π *ᵥ y, ?_⟩
  simp [Matrix.mulVec_mulVec, hL]

/-- Helper: when every leader lies in a singleton cell of `π`, the column space of
`leaderInputMatrix leaders ι ℝ` is contained in `LinearMap.range (charMatrix π ι).mulVecLin`. -/
theorem range_leaderInputMatrix_le_range_charMatrix
    [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (leaders : Finset V) {π : V → κ}
    (hsingle : ∀ l ∈ leaders, ∀ u : V, π u = π l → u = l) :
    LinearMap.range (leaderInputMatrix leaders ι ℝ).mulVecLin ≤
      LinearMap.range (charMatrix π ι).mulVecLin := by
  rintro x ⟨u, rfl⟩
  refine ⟨fun q ↦ if h : ∃ l : {v : V // v ∈ leaders}, π l.1 = q.1 then
      u (Classical.choose h, q.2) else 0, ?_⟩
  ext ⟨v, a⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, charMatrix_mulVec]
  by_cases hv : v ∈ leaders
  · have hex : ∃ l : {w : V // w ∈ leaders}, π l.1 = π v := ⟨⟨v, hv⟩, rfl⟩
    split_ifs with hex'
    · have hch : Classical.choose hex' = ⟨v, hv⟩ :=
        Subtype.ext (hsingle v hv (Classical.choose hex').1 (Classical.choose_spec hex'))
      rw [hch]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ⟨v, hv⟩]
      · simp
      · intro l _ hlv
        have hne : v ≠ l.1 := fun h ↦ hlv (Subtype.ext h.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · exact absurd hex hex'
  · have hnex : ¬ ∃ l : {w : V // w ∈ leaders}, π l.1 = π v := by
      rintro ⟨⟨l, hl⟩, hpl⟩
      exact hv (hsingle l hl v hpl.symm ▸ hl)
    split_ifs with hex'
    · exact absurd hex' hnex
    · symm
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hvl : v ≠ l.1 := fun h ↦ hv (h ▸ l.2)
      simp [hvl]

/-- Controllable subspace upper bound for a single realization possessing an equitable partition
`π` whose leader cells are singletons. -/
theorem controllableSubspace_le_range_charMatrix
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : MatrixWeightedNetwork V ι) {π : V → κ} (hπ : IsMatrixEquitable π G.adj)
    (hsingle : ∀ l ∈ G.leaders, ∀ u : V, π u = π l → u = l) :
    G.controllableSubspace ≤ LinearMap.range (charMatrix π ι).mulVecLin := by
  rw [MatrixWeightedNetwork.controllableSubspace_eq_reachableSubmodule,
    Matrix.reachableSubmodule_def]
  refine iSup_le fun k ↦ ?_
  induction k with
  | zero =>
    simpa using range_leaderInputMatrix_le_range_charMatrix G.leaders hsingle
  | succ k ih =>
    rintro x ⟨u, rfl⟩
    have hprev : (G.systemMatrix ^ k * leaderInputMatrix G.leaders ι ℝ) *ᵥ u ∈
        LinearMap.range (charMatrix π ι).mulVecLin := ih ⟨u, rfl⟩
    have hstep : G.systemMatrix *ᵥ
        ((G.systemMatrix ^ k * leaderInputMatrix G.leaders ι ℝ) *ᵥ u) ∈
        LinearMap.range (charMatrix π ι).mulVecLin :=
      range_charMatrix_invariant G hπ hprev
    simpa [pow_succ', Matrix.mul_assoc, Matrix.mulVec_mulVec] using hstep

/-- Dimension of the column space of `charMatrix π ι` is bounded by `|κ| * |ι|`. -/
theorem finrank_range_charMatrix_le
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (π : V → κ) :
    Module.finrank ℝ (LinearMap.range (charMatrix π ι).mulVecLin) ≤
      Fintype.card κ * Fintype.card ι := by
  calc
    Module.finrank ℝ (LinearMap.range (charMatrix π ι).mulVecLin)
      ≤ Module.finrank ℝ (κ × ι → ℝ) := LinearMap.finrank_range_le _
    _ = Fintype.card κ * Fintype.card ι := by
      simp [Fintype.card_prod]

/-- **Theorem 1 (subspace inclusion)** (`0729djhf.tex:129`): If `G_jm ∈ adm` admits an equitable
partition `π` with singleton leader cells, then `sscsSubspace adm ≤ im(P_π)`. -/
theorem sscsSubspace_le_range_charMatrix
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (adm : Set (MatrixWeightedNetwork V ι))
    {G_jm : MatrixWeightedNetwork V ι} (hG : G_jm ∈ adm)
    {π : V → κ} (hπ : IsMatrixEquitable π G_jm.adj)
    (hsingle : ∀ l ∈ G_jm.leaders, ∀ u : V, π u = π l → u = l) :
    sscsSubspace adm ≤ LinearMap.range (charMatrix π ι).mulVecLin :=
  (sscsSubspace_le_of_mem hG).trans (controllableSubspace_le_range_charMatrix G_jm hπ hsingle)

/-- **Theorem 1 (dimension bound on SSCS)** (`0729djhf.tex:129`): Under the hypotheses of
`sscsSubspace_le_range_charMatrix`, `Module.finrank ℝ (sscsSubspace adm) ≤ |κ| * |ι|`. -/
theorem finrank_sscsSubspace_le
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (adm : Set (MatrixWeightedNetwork V ι))
    {G_jm : MatrixWeightedNetwork V ι} (hG : G_jm ∈ adm)
    {π : V → κ} (hπ : IsMatrixEquitable π G_jm.adj)
    (hsingle : ∀ l ∈ G_jm.leaders, ∀ u : V, π u = π l → u = l) :
    Module.finrank ℝ (sscsSubspace adm) ≤ Fintype.card κ * Fintype.card ι :=
  (Submodule.finrank_mono (sscsSubspace_le_range_charMatrix adm hG hπ hsingle)).trans
    (finrank_range_charMatrix_le π)

/-- **Theorem 1 (minimum-dimension bound)** (`0729djhf.tex:129`): The minimum controllable
subspace dimension `sscsMinDim adm` is at most `|κ| * |ι|`. -/
theorem sscsMinDim_le
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (adm : Set (MatrixWeightedNetwork V ι))
    {G_jm : MatrixWeightedNetwork V ι} (hG : G_jm ∈ adm)
    {π : V → κ} (hπ : IsMatrixEquitable π G_jm.adj)
    (hsingle : ∀ l ∈ G_jm.leaders, ∀ u : V, π u = π l → u = l) :
    sscsMinDim adm ≤ Fintype.card κ * Fintype.card ι := by
  have hmem : Module.finrank ℝ G_jm.controllableSubspace ∈
      (fun G : MatrixWeightedNetwork V ι ↦ Module.finrank ℝ G.controllableSubspace) '' adm :=
    ⟨G_jm, hG, rfl⟩
  exact (Nat.sInf_le hmem).trans
    ((Submodule.finrank_mono (controllableSubspace_le_range_charMatrix G_jm hπ hsingle)).trans
      (finrank_range_charMatrix_le π))

end EquitableAndUpperBound

section LayeredEvaluation

variable {V ι κ μ : Type*}

/-- Scalar weight `w_{ij}^{(m)}` of edge `(j → i)` along basis element `ℬ m` for a basis `ℬ` of
`Matrix ι ι ℝ`. -/
noncomputable def layerWeight (ℬ : Module.Basis μ ℝ (Matrix ι ι ℝ))
    (adj : V → V → Matrix ι ι ℝ) (m : μ) (i j : V) : ℝ :=
  ℬ.repr (adj i j) m

/-- Definitional unfolding of `layerWeight`. -/
theorem layerWeight_def (ℬ : Module.Basis μ ℝ (Matrix ι ι ℝ))
    (adj : V → V → Matrix ι ι ℝ) (m : μ) (i j : V) :
    layerWeight ℬ adj m i j = ℬ.repr (adj i j) m :=
  rfl

/-- Projected adjacency weights `∑ m ∈ 𝒦, w_{ij}^{(m)} • B_m` restricted to a subset `𝒦` of
basis layers. -/
noncomputable def layerProjectedAdj (ℬ : Module.Basis μ ℝ (Matrix ι ι ℝ))
    (adj : V → V → Matrix ι ι ℝ) (𝒦 : Finset μ) (i j : V) : Matrix ι ι ℝ :=
  ∑ m ∈ 𝒦, layerWeight ℬ adj m i j • ℬ m

/-- Definitional unfolding of `layerProjectedAdj`. -/
theorem layerProjectedAdj_def (ℬ : Module.Basis μ ℝ (Matrix ι ι ℝ))
    (adj : V → V → Matrix ι ι ℝ) (𝒦 : Finset μ) (i j : V) :
    layerProjectedAdj ℬ adj 𝒦 i j = ∑ m ∈ 𝒦, layerWeight ℬ adj m i j • ℬ m :=
  rfl

/-- Scalar equitable partition condition on a single scalar weight layer `w : V → V → ℝ`. -/
def IsScalarLayerEquitable [Fintype V] [DecidableEq κ]
    (π : V → κ) (w : V → V → ℝ) : Prop :=
  ∀ r s : V, π r = π s → ∀ c : κ,
    ∑ t ∈ Finset.univ.filter (fun t ↦ π t = c), w r t =
      ∑ t ∈ Finset.univ.filter (fun t ↦ π t = c), w s t

/-- Definitional unfolding of `IsScalarLayerEquitable`. -/
theorem isScalarLayerEquitable_def [Fintype V] [DecidableEq κ]
    (π : V → κ) (w : V → V → ℝ) :
    IsScalarLayerEquitable π w ↔
      ∀ r s : V, π r = π s → ∀ c : κ,
        ∑ t ∈ Finset.univ.filter (fun t ↦ π t = c), w r t =
          ∑ t ∈ Finset.univ.filter (fun t ↦ π t = c), w s t :=
  Iff.rfl

/-- Network projected onto the basis layer subset `𝒦`. -/
noncomputable def MatrixWeightedNetwork.layerProjected
    (G : MatrixWeightedNetwork V ι) (ℬ : Module.Basis μ ℝ (Matrix ι ι ℝ)) (𝒦 : Finset μ) :
    MatrixWeightedNetwork V ι where
  adj := layerProjectedAdj ℬ G.adj 𝒦
  adj_diag v := by
    simp [layerProjectedAdj_def, layerWeight_def, G.adj_diag v]
  dyn := G.dyn
  leaders := G.leaders

/-- **Theorem 2 (basis characterization)** (`0729djhf.tex:161-164`): The `𝒦`-projected matrix
weights satisfy the generalized equitable partition condition `IsMatrixEquitable` if and only if
each scalar layer `m ∈ 𝒦` satisfies `IsScalarLayerEquitable`. -/
theorem isMatrixEquitable_layerProjectedAdj_iff [Fintype V] [DecidableEq κ]
    (ℬ : Module.Basis μ ℝ (Matrix ι ι ℝ)) (adj : V → V → Matrix ι ι ℝ)
    (𝒦 : Finset μ) (π : V → κ) :
    IsMatrixEquitable π (layerProjectedAdj ℬ adj 𝒦) ↔
      ∀ m ∈ 𝒦, IsScalarLayerEquitable π (layerWeight ℬ adj m) := by
  classical
  have heval : ∀ (S : Finset μ) (g : μ → ℝ) (m : μ),
      (∑ x ∈ S, Finsupp.single x (g x)) m = if m ∈ S then g m else 0 := by
    intro S g m
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      simp only [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih,
        Finset.mem_insert]
      split_ifs <;> simp_all
  constructor
  · intro h m hm r s hrs c
    have hmat := h r s hrs c
    simp only [layerProjectedAdj_def] at hmat
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter (fun t ↦ π t = c))] at hmat
    simp_rw [← Finset.sum_smul] at hmat
    have hcoeff := congrArg (fun M ↦ ℬ.repr M m) hmat
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, heval, hm, ↓reduceIte] at hcoeff
    exact hcoeff
  · intro h r s hrs c
    simp only [layerProjectedAdj_def]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter (fun t ↦ π t = c))]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp_rw [← Finset.sum_smul]
    rw [h m hm r s hrs c]

/-- **Theorem 2 (quotient and invariance)** (`0729djhf.tex:161-171`): If `π` is scalar-equitable on
every layer `m ∈ 𝒦`, then the projected system matrix `L_𝒦` admits a quotient matrix
`L_π` satisfying `L_𝒦 * P_π = P_π * L_π` and leaves `im(P_π)` invariant. -/
theorem layered_quotient_and_invariant
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : MatrixWeightedNetwork V ι) (ℬ : Module.Basis μ ℝ (Matrix ι ι ℝ))
    (𝒦 : Finset μ) {π : V → κ}
    (h : ∀ m ∈ 𝒦, IsScalarLayerEquitable π (layerWeight ℬ G.adj m)) :
    (∃ L_π : Matrix (κ × ι) (κ × ι) ℝ,
      (G.layerProjected ℬ 𝒦).systemMatrix * charMatrix π ι = charMatrix π ι * L_π) ∧
      ∀ x ∈ LinearMap.range (charMatrix π ι).mulVecLin,
        (G.layerProjected ℬ 𝒦).systemMatrix *ᵥ x ∈ LinearMap.range (charMatrix π ι).mulVecLin := by
  have hπ : IsMatrixEquitable π (G.layerProjected ℬ 𝒦).adj :=
    (isMatrixEquitable_layerProjectedAdj_iff ℬ G.adj 𝒦 π).mpr h
  exact ⟨exists_quotientMatrix_of_isMatrixEquitable (G.layerProjected ℬ 𝒦) hπ,
    fun _ hx ↦ range_charMatrix_invariant (G.layerProjected ℬ 𝒦) hπ hx⟩

end LayeredEvaluation

end Papers.arxiv_2607_27852
