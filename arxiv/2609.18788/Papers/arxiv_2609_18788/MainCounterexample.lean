module

/- Source paper attribution (adapted work):
   Adapted from: Sergey Korotov and Jérôme Michaud, "Largest-dihedral-angle bisection algorithm
   does not preserve mesh regularity for tetrahedral partitions", arXiv:2609.18788v1,
   https://arxiv.org/abs/2609.18788v1. Copyright (c) 2026 Sergey Korotov, Jérôme Michaud, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2609_18788.ConformingMesh
public import Papers.arxiv_2609_18788.InvariantFamily

/-!
# Fixed-Seed Counterexample, Conforming Adaptive Partitions, and Local LAB Tree Degeneration

This module assembles the concrete conforming adaptive tetrahedral partitions $\mathcal{T}_n$, the
complete local largest-dihedral-angle bisection (LAB) descendant-tree degeneration results, and the
unconditional fixed-seed counterexample from Sergey Korotov and Jérôme Michaud,
*Largest-dihedral-angle bisection algorithm does not preserve mesh regularity for tetrahedral
partitions* (`arXiv:2609.18788v1`), formalized under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_18788`:

- **Concrete conforming adaptive partition $\mathcal{T}_n$ and simplicial-complex realization**:
  `labConformingPartition`, `card_labConformingPartition`,
  `isTieFreeLABCutPartition_labConformingPartition`,
  `isLABCutPartition_labConformingPartition`,
  `isConformingTetraPartition_labConformingPartition`,
  `union_closedSimplex_labConformingPartition`,
  `disjoint_openSimplex_labConformingPartition`,
  `labSibling_inter_labBranch_succ`,
  `labSibling_inter_labBranch_add_two`,
  `labSibling_inter_labBranch_of_add_two_lt`,
  `labSibling_inter_labSibling_succ`,
  `labSibling_inter_labSibling_add_two`,
  `labSibling_inter_labSibling_of_add_two_lt`,
  `labConformingSimplicialComplex`,
  `labConformingSimplicialComplex_space`,
  `labBranchTetrahedron_vertexFinset_mem_facets`,
  `labSiblingTetrahedron_vertexFinset_mem_facets`,
  `exists_conforming_tieFreeLABCutPartition`,
  `exists_conforming_labCutPartition`.
- **Complete local LAB descendant tree degeneration**:
  `exists_completeLABLevel_seq_seed`,
  `minFaceAngle_completeLABLevel_pos`,
  `minFaceAngle_completeLABLevel_le`,
  `one_le_diam_le_maxDiam_completeLABLevel`,
  `tendsto_minFaceAngle_completeLABLevel`,
  `complete_local_lab_tree_degeneration`.
- **Main unconditional fixed-seed counterexample**:
  `fixed_seed_lab_counterexample`.

## Source correspondence

Corresponds to `Version-ArXiV-CP.tex` (`arXiv:2609.18788v1`):
- Section 1, Theorem 1.2 and seed-volume remark: `fixed_seed_lab_counterexample`.
- Section 4, Theorem 4.1: `labConformingPartition`, `card_labConformingPartition`,
  `isTieFreeLABCutPartition_labConformingPartition`,
  `isLABCutPartition_labConformingPartition`,
  `isConformingTetraPartition_labConformingPartition`,
  `labSibling_inter_labBranch_succ`, `labSibling_inter_labBranch_add_two`,
  `labSibling_inter_labBranch_of_add_two_lt`, `labConformingSimplicialComplex`,
  `exists_conforming_tieFreeLABCutPartition`, `exists_conforming_labCutPartition`.
- Section 4, Corollary 4.2: `exists_completeLABLevel_seq_seed`, `minFaceAngle_completeLABLevel_le`,
  `one_le_diam_le_maxDiam_completeLABLevel`, `tendsto_minFaceAngle_completeLABLevel`,
  `complete_local_lab_tree_degeneration`.
-/

@[expose] public section

open scoped EuclideanGeometry

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace Papers.arxiv_2609_18788

/-! ### 1. Concrete conforming adaptive partition $\mathcal{T}_n$ -/

private lemma branch_points_zero (k : ℕ) : (labBranchTetrahedron k).points 0 = labOrigin :=
  labBranchTetrahedron_points_zero k

private lemma branch_points_one (k : ℕ) : (labBranchTetrahedron k).points 1 = labApex :=
  labBranchTetrahedron_points_one k

private lemma branch_points_three_succ (k : ℕ) :
    (labBranchTetrahedron (k + 1)).points 3 = (labBranchTetrahedron k).points 2 := by
  rw [labBranchTetrahedron_points_three, labBranchTetrahedron_points_two, labBranchPointB_succ]

private lemma branch_points_two_succ_mem (k : ℕ) :
    (labBranchTetrahedron (k + 1)).points 2 ∈
      openSegment ℝ labOrigin ((labBranchTetrahedron k).points 3) := by
  rw [labBranchTetrahedron_points_two, labBranchTetrahedron_points_three]
  exact labBranchPointA_succ_mem_openSegment k

private lemma sibling_points_zero (k : ℕ) : (labSiblingTetrahedron k).points 0 = labApex :=
  labSiblingTetrahedron_points_zero k

private lemma sibling_points_one (k : ℕ) :
    (labSiblingTetrahedron k).points 1 = (labBranchTetrahedron k).points 2 := by
  rw [labSiblingTetrahedron_points_one, labBranchTetrahedron_points_two]

private lemma sibling_points_two (k : ℕ) :
    (labSiblingTetrahedron k).points 2 = (labBranchTetrahedron k).points 3 := by
  rw [labSiblingTetrahedron_points_two, labBranchTetrahedron_points_three]

private lemma sibling_points_three (k : ℕ) :
    (labSiblingTetrahedron k).points 3 = (labBranchTetrahedron (k + 1)).points 2 := by
  rw [labSiblingTetrahedron_points_three, labBranchTetrahedron_points_two]

/-- The concrete adaptive tetrahedral partition $\mathcal{T}_n = \{S_0, \dots, S_{n - 1}, T_n\}$ of
the seed tetrahedron $T_0$ obtained after $n$ single-branch LAB cuts. -/
noncomputable def labConformingPartition (n : ℕ) : Finset (Affine.Simplex ℝ ℝ³ 3) :=
  apexConeChainPartition labBranchTetrahedron labSiblingTetrahedron n

/-- Definitional unfolding of `Papers.arxiv_2609_18788.labConformingPartition`. -/
theorem labConformingPartition_def (n : ℕ) :
    labConformingPartition n =
      apexConeChainPartition labBranchTetrahedron labSiblingTetrahedron n := rfl

@[simp, grind =] theorem mem_labConformingPartition_iff {n : ℕ}
    {s : Affine.Simplex ℝ ℝ³ 3} :
    s ∈ labConformingPartition n ↔
      s = labBranchTetrahedron n ∨ ∃ k < n, s = labSiblingTetrahedron k := by
  rw [labConformingPartition_def, mem_apexConeChainPartition_iff]

/-- At depth $0$, `labConformingPartition 0` is the singleton $\{T_0\}$. -/
@[simp] theorem labConformingPartition_zero :
    labConformingPartition 0 = {labSeedTetrahedron} := by
  rw [labConformingPartition_def, apexConeChainPartition_zero,
    ← labSeedTetrahedron_def]

/-- The active branch tetrahedron $T_n$ belongs to `labConformingPartition n` for every $n$. -/
theorem labBranchTetrahedron_mem_labConformingPartition (n : ℕ) :
    labBranchTetrahedron n ∈ labConformingPartition n :=
  mem_labConformingPartition_iff.mpr (Or.inl rfl)

/-- Every unrefined sibling tetrahedron $S_k$ with $k < n$ belongs to `labConformingPartition n`. -/
theorem labSiblingTetrahedron_mem_labConformingPartition {k n : ℕ} (hkn : k < n) :
    labSiblingTetrahedron k ∈ labConformingPartition n :=
  mem_labConformingPartition_iff.mpr (Or.inr ⟨k, hkn, rfl⟩)

/-- For every $n$, the partition `labConformingPartition n` contains exactly $n + 1$ tetrahedra. -/
theorem card_labConformingPartition (n : ℕ) :
    (labConformingPartition n).card = n + 1 := by
  rw [labConformingPartition_def]
  exact card_apexConeChainPartition branch_points_zero branch_points_one
    branch_points_three_succ branch_points_two_succ_mem sibling_points_zero sibling_points_one
    sibling_points_two sibling_points_three n

/-- For every $n$, `labConformingPartition n` is obtained from `labSeedTetrahedron` by $n$
tie-free single-element LAB cuts. -/
theorem isTieFreeLABCutPartition_labConformingPartition (n : ℕ) :
    IsTieFreeLABCutPartition labSeedTetrahedron n (labConformingPartition n) := by
  rw [labConformingPartition_def, labSeedTetrahedron_def]
  exact isTieFreeLABCutPartition_apexConeChainPartition branch_points_zero
    branch_points_one branch_points_three_succ branch_points_two_succ_mem sibling_points_zero
    sibling_points_one sibling_points_two sibling_points_three
    isTieFreeLABBisection_labBranchTetrahedron n

/-- For every $n$, `labConformingPartition n` is an $n$-cut LAB partition of
`labSeedTetrahedron`. -/
theorem isLABCutPartition_labConformingPartition (n : ℕ) :
    IsLABCutPartition labSeedTetrahedron n (labConformingPartition n) :=
  (isTieFreeLABCutPartition_labConformingPartition n).isLABCutPartition

/-- For every $n$, `labConformingPartition n` is a Ciarlet face-to-face conforming tetrahedral
partition of `labSeedTetrahedron.closedSimplex`. -/
theorem isConformingTetraPartition_labConformingPartition (n : ℕ) :
    IsConformingTetraPartition
      labSeedTetrahedron.closedSimplex (labConformingPartition n) := by
  rw [labConformingPartition_def, labSeedTetrahedron_def]
  exact isConformingTetraPartition_apexConeChainPartition branch_points_zero
    branch_points_one branch_points_three_succ branch_points_two_succ_mem sibling_points_zero
    sibling_points_one sibling_points_two sibling_points_three n

/-- The closed simplices in `labConformingPartition n` cover `labSeedTetrahedron.closedSimplex`. -/
theorem union_closedSimplex_labConformingPartition (n : ℕ) :
    (⋃ s ∈ labConformingPartition n, s.closedSimplex) = labSeedTetrahedron.closedSimplex :=
  (isConformingTetraPartition_labConformingPartition n).union_closedSimplex

/-- Distinct tetrahedra in `labConformingPartition n` have disjoint open interiors. -/
theorem disjoint_openSimplex_labConformingPartition {n : ℕ}
    {s₁ s₂ : Affine.Simplex ℝ ℝ³ 3}
    (hs₁ : s₁ ∈ labConformingPartition n) (hs₂ : s₂ ∈ labConformingPartition n)
    (hne : s₁ ≠ s₂) :
    Disjoint s₁.openSimplex s₂.openSimplex :=
  (isConformingTetraPartition_labConformingPartition n).disjoint_openSimplex hs₁ hs₂ hne

/-- At lag $1$ ($m + 1 = n$), the sibling $S_m$ and active branch element $T_n$ intersect in their
shared interior triangular face $\mathrm{conv}\{P, A_n, B_n\}$. -/
theorem labSibling_inter_labBranch_succ {m n : ℕ} (hmn : m + 1 = n) :
    (labSiblingTetrahedron m).closedSimplex ∩ (labBranchTetrahedron n).closedSimplex =
      convexHull ℝ ({labApex, labBranchPointA n, labBranchPointB n} : Set ℝ³) := by
  rw [apexConeChain_sibling_inter_branch_succ branch_points_zero branch_points_one
      branch_points_three_succ branch_points_two_succ_mem sibling_points_zero sibling_points_one
      sibling_points_two sibling_points_three hmn,
    labBranchTetrahedron_points_two, labBranchTetrahedron_points_three]

/-- At lag $2$ ($m + 2 = n$), the sibling $S_m$ and active branch element $T_n$ intersect in their
shared edge $\mathrm{conv}\{P, B_n\}$. -/
theorem labSibling_inter_labBranch_add_two {m n : ℕ} (hmn : m + 2 = n) :
    (labSiblingTetrahedron m).closedSimplex ∩ (labBranchTetrahedron n).closedSimplex =
      convexHull ℝ ({labApex, labBranchPointB n} : Set ℝ³) := by
  rw [apexConeChain_sibling_inter_branch_add_two branch_points_zero branch_points_one
      branch_points_three_succ branch_points_two_succ_mem sibling_points_zero sibling_points_one
      sibling_points_two sibling_points_three hmn,
    labBranchTetrahedron_points_three]

/-- At lag at least $3$ ($m + 2 < n$), the sibling $S_m$ and active branch element $T_n$ intersect
solely at the common apex $\mathrm{conv}\{P\}$. -/
theorem labSibling_inter_labBranch_of_add_two_lt {m n : ℕ} (hmn : m + 2 < n) :
    (labSiblingTetrahedron m).closedSimplex ∩ (labBranchTetrahedron n).closedSimplex =
      convexHull ℝ ({labApex} : Set ℝ³) :=
  apexConeChain_sibling_inter_branch_of_add_two_lt branch_points_zero
    branch_points_one branch_points_three_succ branch_points_two_succ_mem sibling_points_zero
    sibling_points_one sibling_points_two sibling_points_three hmn

/-- Consecutive siblings $S_{m_1}$ and $S_{m_2}$ ($m_1 + 1 = m_2$) intersect in their shared
triangular face $\mathrm{conv}\{P, A_{m_2}, B_{m_2}\}$. -/
theorem labSibling_inter_labSibling_succ {m₁ m₂ : ℕ} (hm : m₁ + 1 = m₂) :
    (labSiblingTetrahedron m₁).closedSimplex ∩ (labSiblingTetrahedron m₂).closedSimplex =
      convexHull ℝ ({labApex, labBranchPointA m₂, labBranchPointB m₂} : Set ℝ³) := by
  rw [apexConeChain_sibling_inter_sibling_succ branch_points_zero branch_points_one
      branch_points_three_succ branch_points_two_succ_mem sibling_points_zero sibling_points_one
      sibling_points_two sibling_points_three hm,
    labBranchTetrahedron_points_two, labBranchTetrahedron_points_three]

/-- Siblings $S_{m_1}$ and $S_{m_2}$ at lag $2$ ($m_1 + 2 = m_2$) intersect in their shared edge
$\mathrm{conv}\{P, B_{m_2}\}$. -/
theorem labSibling_inter_labSibling_add_two {m₁ m₂ : ℕ} (hm : m₁ + 2 = m₂) :
    (labSiblingTetrahedron m₁).closedSimplex ∩ (labSiblingTetrahedron m₂).closedSimplex =
      convexHull ℝ ({labApex, labBranchPointB m₂} : Set ℝ³) := by
  rw [apexConeChain_sibling_inter_sibling_add_two branch_points_zero
      branch_points_one branch_points_three_succ branch_points_two_succ_mem sibling_points_zero
      sibling_points_one sibling_points_two sibling_points_three hm,
    labBranchTetrahedron_points_three]

/-- Siblings $S_{m_1}$ and $S_{m_2}$ at lag at least $3$ ($m_1 + 2 < m_2$) intersect solely at the
common apex $\mathrm{conv}\{P\}$. -/
theorem labSibling_inter_labSibling_of_add_two_lt {m₁ m₂ : ℕ} (hm : m₁ + 2 < m₂) :
    (labSiblingTetrahedron m₁).closedSimplex ∩ (labSiblingTetrahedron m₂).closedSimplex =
      convexHull ℝ ({labApex} : Set ℝ³) :=
  apexConeChain_sibling_inter_sibling_of_add_two_lt branch_points_zero
    branch_points_one branch_points_three_succ branch_points_two_succ_mem sibling_points_zero
    sibling_points_one sibling_points_two sibling_points_three hm

/-- Geometric `SimplicialComplex` in $\mathbb{R}^3$ canonically induced by the conforming adaptive
partition `labConformingPartition n`. -/
noncomputable def labConformingSimplicialComplex (n : ℕ) : Geometry.SimplicialComplex ℝ ℝ³ :=
  (isConformingTetraPartition_labConformingPartition n).toSimplicialComplex

/-- Definitional unfolding of `Papers.arxiv_2609_18788.labConformingSimplicialComplex`. -/
theorem labConformingSimplicialComplex_def (n : ℕ) :
    labConformingSimplicialComplex n =
      (isConformingTetraPartition_labConformingPartition n).toSimplicialComplex := rfl

@[simp, grind =] theorem mem_labConformingSimplicialComplex_faces {n : ℕ} {σ : Finset ℝ³} :
    σ ∈ (labConformingSimplicialComplex n).faces ↔
      σ.Nonempty ∧ ∃ s ∈ labConformingPartition n, σ ⊆ vertexFinset s := by
  rw [labConformingSimplicialComplex_def,
    IsConformingTetraPartition.mem_toSimplicialComplex_faces]

/-- The underlying geometric space of `labConformingSimplicialComplex n` equals the seed closed
tetrahedron $T_0$. -/
theorem labConformingSimplicialComplex_space (n : ℕ) :
    (labConformingSimplicialComplex n).space = labSeedTetrahedron.closedSimplex := by
  rw [labConformingSimplicialComplex_def]
  exact (isConformingTetraPartition_labConformingPartition n).toSimplicialComplex_space

/-- The vertex set of the active branch tetrahedron $T_n$ is a facet of
`labConformingSimplicialComplex n`. -/
theorem labBranchTetrahedron_vertexFinset_mem_facets (n : ℕ) :
    vertexFinset (labBranchTetrahedron n) ∈ (labConformingSimplicialComplex n).facets := by
  rw [labConformingSimplicialComplex_def]
  exact (isConformingTetraPartition_labConformingPartition n).vertexFinset_mem_facets
    (labBranchTetrahedron_mem_labConformingPartition n)

/-- For every $k < n$, the vertex set of the unrefined sibling tetrahedron $S_k$ is a facet of
`labConformingSimplicialComplex n`. -/
theorem labSiblingTetrahedron_vertexFinset_mem_facets {k n : ℕ} (hkn : k < n) :
    vertexFinset (labSiblingTetrahedron k) ∈ (labConformingSimplicialComplex n).facets := by
  rw [labConformingSimplicialComplex_def]
  exact (isConformingTetraPartition_labConformingPartition n).vertexFinset_mem_facets
    (labSiblingTetrahedron_mem_labConformingPartition hkn)

/-- For every $n$, there exists a Ciarlet conforming tetrahedral partition $\mathcal{T}$ of $T_0$
obtained by $n$ tie-free LAB cuts, containing $T_n$, and having cardinality $n + 1$. -/
theorem exists_conforming_tieFreeLABCutPartition (n : ℕ) :
    ∃ 𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3),
      IsConformingTetraPartition labSeedTetrahedron.closedSimplex 𝒯 ∧
        IsTieFreeLABCutPartition labSeedTetrahedron n 𝒯 ∧
        labBranchTetrahedron n ∈ 𝒯 ∧
        𝒯.card = n + 1 :=
  ⟨labConformingPartition n,
    isConformingTetraPartition_labConformingPartition n,
    isTieFreeLABCutPartition_labConformingPartition n,
    labBranchTetrahedron_mem_labConformingPartition n,
    card_labConformingPartition n⟩

/-- For every $n$, there exists a Ciarlet conforming tetrahedral partition $\mathcal{T}$ of $T_0$
obtained by $n$ LAB cuts, containing $T_n$, and having cardinality $n + 1$. -/
theorem exists_conforming_labCutPartition (n : ℕ) :
    ∃ 𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3),
      IsConformingTetraPartition labSeedTetrahedron.closedSimplex 𝒯 ∧
        IsLABCutPartition labSeedTetrahedron n 𝒯 ∧
        labBranchTetrahedron n ∈ 𝒯 ∧
        𝒯.card = n + 1 :=
  ⟨labConformingPartition n,
    isConformingTetraPartition_labConformingPartition n,
    isLABCutPartition_labConformingPartition n,
    labBranchTetrahedron_mem_labConformingPartition n,
    card_labConformingPartition n⟩

/-! ### 2. Complete local LAB descendant tree -/

/-- Non-vacuity of complete local LAB descendant towers from `labSeedTetrahedron`: there exists a
sequence $\mathcal{D}_n$ of depth-$n$ complete local LAB descendant levels of $T_0$. -/
theorem exists_completeLABLevel_seq_seed :
    ∃ 𝒟 : ℕ → Finset (Affine.Simplex ℝ ℝ³ 3),
      ∀ n, IsCompleteLABLevel labSeedTetrahedron n (𝒟 n) := by
  classical
  choose c₁ c₂ hlab using exists_isLABBisection
  let 𝒟 : ℕ → Finset (Affine.Simplex ℝ ℝ³ 3) :=
    Nat.rec {labSeedTetrahedron} fun _ D ↦ D.biUnion fun s ↦ {c₁ s, c₂ s}
  refine ⟨𝒟, fun n ↦ ?_⟩
  induction n with
  | zero => exact .zero
  | succ k ih =>
    exact .step ih c₁ c₂ (fun s _ ↦ hlab s) fun t ↦ by
      simp only [𝒟, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]

/-- Across any depth-$n$ complete local LAB descendant level $\mathcal{D}$ of $T_0$, the minimum
face angle is strictly positive. -/
theorem minFaceAngle_completeLABLevel_pos {n : ℕ} {𝒟 : Finset (Affine.Simplex ℝ ℝ³ 3)}
    (h𝒟 : IsCompleteLABLevel labSeedTetrahedron n 𝒟) :
    0 < 𝒟.inf' h𝒟.nonempty minFaceAngle :=
  (Finset.lt_inf'_iff h𝒟.nonempty).mpr fun s _ ↦ minFaceAngle_pos s

/-- Across any depth-$n$ complete local LAB descendant level $\mathcal{D}$ of $T_0$ (independently
of tie-breaking outside the constructed branch), the minimum face angle is at most
$\frac{1}{5} \left(\frac{4}{5}\right)^n$. -/
theorem minFaceAngle_completeLABLevel_le {n : ℕ} {𝒟 : Finset (Affine.Simplex ℝ ℝ³ 3)}
    (h𝒟 : IsCompleteLABLevel labSeedTetrahedron n 𝒟) :
    𝒟.inf' h𝒟.nonempty minFaceAngle ≤ (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ n := by
  have h𝒟' : IsCompleteLABLevel (labBranchTetrahedron 0) n 𝒟 :=
    labSeedTetrahedron_def ▸ h𝒟
  exact (h𝒟'.inf'_minFaceAngle_le_of_tieFree_branch
    isTieFreeLABBisection_labBranchTetrahedron).trans (minFaceAngle_labBranchTetrahedron_le n)

/-- Across any depth-$n$ complete local LAB descendant level $\mathcal{D}$ of $T_0$ (independently
of tie-breaking outside the constructed branch), the maximum element diameter is bounded below by
$h_{T_n} \ge 1$. -/
theorem one_le_diam_le_maxDiam_completeLABLevel {n : ℕ} {𝒟 : Finset (Affine.Simplex ℝ ℝ³ 3)}
    (h𝒟 : IsCompleteLABLevel labSeedTetrahedron n 𝒟) :
    1 ≤ Metric.diam (labBranchTetrahedron n).closedSimplex ∧
      Metric.diam (labBranchTetrahedron n).closedSimplex ≤
        𝒟.sup' h𝒟.nonempty (fun T ↦ Metric.diam T.closedSimplex) := by
  have h𝒟' : IsCompleteLABLevel (labBranchTetrahedron 0) n 𝒟 :=
    labSeedTetrahedron_def ▸ h𝒟
  exact ⟨one_le_diam_labBranchTetrahedron n,
    h𝒟'.diam_closedSimplex_le_sup'_of_tieFree_branch
      isTieFreeLABBisection_labBranchTetrahedron⟩

/-- For any sequence $\mathcal{D}_n$ of depth-$n$ complete local LAB descendant levels of $T_0$,
the level-wise minimum face angle converges to $0$ as $n \to \infty$. -/
theorem tendsto_minFaceAngle_completeLABLevel {𝒟 : ℕ → Finset (Affine.Simplex ℝ ℝ³ 3)}
    (h𝒟 : ∀ n, IsCompleteLABLevel labSeedTetrahedron n (𝒟 n)) :
    Filter.Tendsto (fun n ↦ (𝒟 n).inf' (h𝒟 n).nonempty minFaceAngle)
      Filter.atTop (nhds 0) := by
  have hpow :
      Filter.Tendsto (fun n : ℕ ↦ (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num : (4 / 5 : ℝ) < 1)).const_mul (1 / 5 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun n ↦ (minFaceAngle_completeLABLevel_pos (h𝒟 n)).le)
    (fun n ↦ minFaceAngle_completeLABLevel_le (h𝒟 n))

/-- Complete local LAB descendant-tree degeneration: for every sequence $\mathcal{D}_n$ of
depth-$n$ complete local LAB descendant levels of `labSeedTetrahedron` (independently of
tie-breaking outside the constructed branch), the minimum face angle across $\mathcal{D}_n$ tends
to $0$ while the maximum element diameter across $\mathcal{D}_n$ stays at least $h_{T_n} \ge 1$ for
every $n$. -/
theorem complete_local_lab_tree_degeneration {𝒟 : ℕ → Finset (Affine.Simplex ℝ ℝ³ 3)}
    (h𝒟 : ∀ n, IsCompleteLABLevel labSeedTetrahedron n (𝒟 n)) :
    Filter.Tendsto (fun n ↦ (𝒟 n).inf' (h𝒟 n).nonempty minFaceAngle)
      Filter.atTop (nhds 0) ∧
    ∀ n : ℕ,
      1 ≤ Metric.diam (labBranchTetrahedron n).closedSimplex ∧
        Metric.diam (labBranchTetrahedron n).closedSimplex ≤
          (𝒟 n).sup' (h𝒟 n).nonempty (fun T ↦ Metric.diam T.closedSimplex) :=
  ⟨tendsto_minFaceAngle_completeLABLevel h𝒟,
    fun n ↦ one_le_diam_le_maxDiam_completeLABLevel (h𝒟 n)⟩

/-! ### 3. Main fixed-seed counterexample theorem -/

/-- Fixed-seed counterexample to mesh regularity and diameter decay under tetrahedral
largest-dihedral-angle bisection: from the nondegenerate seed tetrahedron
$T_0 = \mathrm{conv}\{O, P, A_0, B_0\}$ of volume $\sqrt{15} / 1024$, the nested LAB branch
$T_n = \mathrm{conv}\{O, P, A_n, B_n\}$ selects the strictly unique largest dihedral edge $PA_n$ at
every step, satisfies exponential face-angle decay $\angle O P A_n \le \frac{1}{5}(4 / 5)^n$ and
exponential aspect-ratio blowup $h_{T_n} / r_{T_n} \ge \frac{64}{\sqrt{15}}(5 / 4)^n$, has diameter
converging to $1$ and nested intersection $[O, P]$, keeps every internal dihedral angle in
$[\gamma, G]$ and $\Gamma(T_n) \le G < \pi$ with $\gamma = \arccos(7 / 8)$ and
$G = \arccos(-1 / 4)$, and embeds for every $n$ into a Ciarlet conforming $(n + 1)$-element $n$-cut
LAB partition of $T_0$. -/
theorem fixed_seed_lab_counterexample :
    labSeedTetrahedron.closedSimplex =
        convexHull ℝ {labOrigin, labApex, labSeedPointA0, labSeedPointB0} ∧
      labSeedTetrahedron.volume = Real.sqrt 15 / 1024 ∧
      labBranchTetrahedron 0 = labSeedTetrahedron ∧
      (∀ n : ℕ,
        (labBranchTetrahedron n).closedSimplex =
          convexHull ℝ {labOrigin, labApex, labBranchPointA n, labBranchPointB n}) ∧
      (∀ n : ℕ,
        (labBranchTetrahedron (n + 1)).closedSimplex ⊆
          (labBranchTetrahedron n).closedSimplex) ∧
      (∀ n : ℕ,
        IsTieFreeLABBisection (labBranchTetrahedron n)
          (labBranchTetrahedron (n + 1)) (labSiblingTetrahedron n)) ∧
      (∀ n : ℕ, IsUniqueLargestDihedralEdge (labBranchTetrahedron n) 1 2) ∧
      (∀ n : ℕ,
        ∠ labOrigin labApex (labBranchPointA n) ≤ (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ n) ∧
      (∀ n : ℕ,
        (64 / Real.sqrt 15) * (5 / 4 : ℝ) ^ n ≤
          Metric.diam (labBranchTetrahedron n).closedSimplex /
            (labBranchTetrahedron n).inradius) ∧
      Filter.Tendsto (fun n ↦ Metric.diam (labBranchTetrahedron n).closedSimplex)
        Filter.atTop (nhds 1) ∧
      (⋂ n : ℕ, (labBranchTetrahedron n).closedSimplex) = segment ℝ labOrigin labApex ∧
      (∀ n : ℕ, ∀ {i j : Fin 4}, i ≠ j →
        labMinDihedralBound ≤ edgeDihedralAngle (labBranchTetrahedron n) i j ∧
          edgeDihedralAngle (labBranchTetrahedron n) i j ≤ labMaxAngleBound) ∧
      (∀ n : ℕ, maxAngle (labBranchTetrahedron n) ≤ labMaxAngleBound) ∧
      labMaxAngleBound < Real.pi ∧
      (∀ n : ℕ,
        ∃ 𝒯 : Finset (Affine.Simplex ℝ ℝ³ 3),
          IsConformingTetraPartition labSeedTetrahedron.closedSimplex 𝒯 ∧
            IsLABCutPartition labSeedTetrahedron n 𝒯 ∧
            labBranchTetrahedron n ∈ 𝒯 ∧
            𝒯.card = n + 1) :=
  ⟨labSeedTetrahedron_closedSimplex, volume_labSeedTetrahedron, labSeedTetrahedron_def.symm,
    labBranchTetrahedron_closedSimplex, closedSimplex_labBranchTetrahedron_succ_subset,
    isTieFreeLABBisection_labBranchTetrahedron, isUniqueLargestDihedralEdge_labBranchTetrahedron,
    angle_OPA_labBranchTetrahedron_le, diam_div_inradius_labBranchTetrahedron_ge,
    tendsto_diam_labBranchTetrahedron_one, iInter_labBranchTetrahedron_closedSimplex,
    fun n ↦ @edgeDihedralAngle_labBranchTetrahedron_bounds n,
    maxAngle_labBranchTetrahedron_le, labMaxAngleBound_lt_pi, exists_conforming_labCutPartition⟩

end Papers.arxiv_2609_18788
