module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Tak Shing Au Yeung, Eric T.
   Chung, Simon See, "Graph-Based Meshfree Multi-scale Coarse Space Approximation for Two-Level
   Schwarz Methods", arXiv:2603.26149, https://arxiv.org/abs/2603.26149. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSchwarz
public import PaperLib.NumericalAnalysis.LinearAlgebra.SchurMultigrid

/-!
# Graph-Based Overlapping Domain Decomposition and Algebraic Two-Level Schwarz Preconditioners

Formalization under standard Lean axioms of the algebraic graph-partitioned overlapping domain
decomposition, partition of unity, boundary-corrected local operators, and two-level additive
Schwarz preconditioners from Section 2 (`\label{pre}`) of Yucheng Liu, Tak Shing Au Yeung,
Eric T. Chung, and Simon See, *"Graph-Based Meshfree Multi-scale Coarse Space Approximation for
Two-Level Schwarz Methods"* (`arXiv:2603.26149v1`).

## Main declarations

- **Graph partition, $\delta$-overlap covering, and $3 \times 3$ block sparsity**:
  `IsVertexPartition`, `haloFinset`, `localFinset`, `complFinset`, `localDim`, `localSplitEquiv`,
  `localBlockEquiv`, `apply_eq_zero_of_mem_part_of_mem_complFinset`,
  `apply_eq_zero_of_mem_complFinset_of_mem_part`, `submatrix_localBlockEquiv_eq_fromBlocks`.
- **Cover multiplicity, restriction operators, and algebraic partition of unity**:
  `coverMult`, `maxCoverMult`, `sum_finset_le_maxCoverMult_mul`, `restrictMat`, `pouDiag`,
  `sum_restrictMat_pouDiag_eq_one`, `IsAlgebraicPoU`, `isAlgebraicPoU_pouDiag`.
- **Local overlapping and boundary-corrected operators, diagonal dominance, and overlap bound**:
  `localMatrix`, `haloRowSum`, `boundaryRowSumVec`, `correctedLocalMatrix`,
  `submatrix_localSplitEquiv_correctedLocalMatrix`, `IsSymmDiagDominant`,
  `IsSymmDiagDominant.dotProduct_mulVec_eq`, `IsSymmDiagDominant.posSemidef`,
  `correctedLocalMatrix_diag_excess_eq`, `IsSymmDiagDominant.correctedLocalMatrix`,
  `posSemidef_correctedLocalMatrix`, `sum_correctedLocalMatrix_dotProduct_le_maxCoverMult`.
- **First-level, coarse-level, and two-level Schwarz preconditioners**:
  `coarseRestriction`, `coarseSchwarzInv`, `firstLevelRASInv`, `firstLevelSchwarzInv`,
  `twoLevelRASInv`, `twoLevelSchwarzInv`, `TwoLevelIdx`, `twoLevelRestrict`,
  `twoLevelSchwarzInv_eq_additiveSchwarzPrecondInv`, `posDef_firstLevelSchwarzInv_restrictMat`,
  `posDef_twoLevelSchwarzInv_restrictMat`.
- **Four-cell 1D finite-volume Darcy system and first-level symmetry comparison**:
  `darcy1DFin4`, `darcy1DPart`, `isSymmDiagDominant_darcy1DFin4`, `posDef_darcy1DFin4`,
  `isVertexPartition_darcy1DPart`, `localFinset_darcy1DFin4_zero`, `localFinset_darcy1DFin4_one`,
  `not_isSymm_firstLevelRASInv_add_of_isSymm_darcy1DFin4`,
  `not_isSymm_twoLevelRASInv_darcy1DFin4`, `isSymm_twoLevelSchwarzInv_darcy1DFin4`.

## Source correspondence

- `main.tex`, Section 2.1–2.2 (lines 262–311):
  discrete system matrix $A$, undirected adjacency graph $\mathscr{G}(A)$ via
  `Matrix.symmSupportGraph`, disjoint vertex partition $V_{I,i}$ (`IsVertexPartition`),
  $\delta$-halo $V_{\Gamma,i}^\delta$ (`haloFinset`), overlapping local sets $V_i^\delta$
  (`localFinset`), complements $V_{c,i}^\delta$ (`complFinset`), local dimensions $N_i$
  (`localDim`), cover multiplicity $d_v$ (`coverMult`), maximum overlap $k_m$ (`maxCoverMult`),
  restrictions $R_i$ (`restrictMat`), and partition of unity $D_i$ (`pouDiag`, `IsAlgebraicPoU`).
- `main.tex`, Section 2.3–2.5 (lines 312–385):
  local Galerkin operators $A_i = R_i A R_i^\top$ (`localMatrix`), $(I, \Gamma, c)$ block structure
  (`submatrix_localBlockEquiv_eq_fromBlocks`), row-sum boundary modification $s_i$ and $\tilde{A}_i$
  (`haloRowSum`, `correctedLocalMatrix`, `submatrix_localSplitEquiv_correctedLocalMatrix`),
  coarse restriction $R_0$ (`coarseRestriction`), coarse correction $M_2^{-1}$ (`coarseSchwarzInv`),
  and first-level / two-level preconditioners (`firstLevelRASInv`, `firstLevelSchwarzInv`,
  `twoLevelRASInv`, `twoLevelSchwarzInv`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2603_26149

private lemma dotProduct_mulVec_left {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : q → ℝ) (y : p → ℝ) : (M *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose M,
    Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm]

/-! ### 1. Graph Partition, $\delta$-Overlap Covering, and $3 \times 3$ Block Sparsity -/

section GraphPartition

/-- Pairwise disjoint covering of the global vertex type `V` by subdomain interior sets `part i`. -/
def IsVertexPartition {ι V : Type*} (part : ι → Finset V) : Prop :=
  (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧ ∀ v : V, ∃ i, v ∈ part i
/-- Definitional expansion of `IsVertexPartition`. -/
theorem isVertexPartition_def {ι V : Type*} (part : ι → Finset V) :
    IsVertexPartition part ↔
      (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧ ∀ v : V, ∃ i, v ∈ part i := Iff.rfl
@[simp, grind =] theorem isVertexPartition_iff {ι V : Type*} (part : ι → Finset V) :
    IsVertexPartition part ↔
      (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧ ∀ v : V, ∃ i, v ∈ part i := Iff.rfl
/-- Distinct partition blocks are disjoint. -/
theorem IsVertexPartition.disjoint {ι V : Type*} {part : ι → Finset V}
    (h : IsVertexPartition part) {i j : ι} (hij : i ≠ j) : Disjoint (part i) (part j) :=
  h.1 i j hij
/-- Every global vertex belongs to some partition block. -/
theorem IsVertexPartition.exists_mem {ι V : Type*} {part : ι → Finset V}
    (h : IsVertexPartition part) (v : V) : ∃ i, v ∈ part i := h.2 v
/-- Uniqueness of the partition block containing a vertex `v`. -/
theorem IsVertexPartition.eq_of_mem {ι V : Type*} {part : ι → Finset V}
    (h : IsVertexPartition part) {i j : ι} {v : V} (hi : v ∈ part i) (hj : v ∈ part j) :
    i = j := by
  by_contra hij; exact Finset.disjoint_left.mp (h.disjoint hij) hi hj
/-- Every vertex belongs to a unique partition block. -/
theorem IsVertexPartition.existsUnique_mem {ι V : Type*} {part : ι → Finset V}
    (h : IsVertexPartition part) (v : V) : ∃! i, v ∈ part i :=
  let ⟨i, hi⟩ := h.exists_mem v; ⟨i, hi, fun _ hj ↦ (h.eq_of_mem hi hj).symm⟩

variable {ι V : Type*} [Fintype V] [DecidableEq V]

/-- The $\delta$-halo $V_{\Gamma,i}^\delta$: vertices outside `part i` within graph distance `δ`
of `part i` in `Matrix.symmSupportGraph A`. -/
noncomputable def haloFinset (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    Finset V :=
  @Finset.filter V (fun v ↦ ∃ u ∈ part i, (Matrix.symmSupportGraph A).edist u v ≤ (δ : ℕ∞))
    (fun _ ↦ Classical.propDecidable _) (Finset.univ \ part i)
/-- Definitional expansion of `haloFinset`. -/
theorem haloFinset_def (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    haloFinset A part δ i =
      @Finset.filter V (fun v ↦ ∃ u ∈ part i, (Matrix.symmSupportGraph A).edist u v ≤ (δ : ℕ∞))
        (fun _ ↦ Classical.propDecidable _) (Finset.univ \ part i) := rfl
@[simp, grind =] theorem mem_haloFinset {A : Matrix V V ℝ} {part : ι → Finset V} {δ : ℕ}
    {i : ι} {v : V} :
    v ∈ haloFinset A part δ i ↔
      v ∉ part i ∧ ∃ u ∈ part i, (Matrix.symmSupportGraph A).edist u v ≤ (δ : ℕ∞) := by
  rw [haloFinset_def, @Finset.mem_filter V _ (fun _ ↦ Classical.propDecidable _),
    Finset.mem_sdiff]
  simp only [Finset.mem_univ, true_and]
/-- For zero overlap `δ = 0`, the halo vertex set is empty. -/
@[simp, grind =] theorem haloFinset_zero (A : Matrix V V ℝ) (part : ι → Finset V) (i : ι) :
    haloFinset A part 0 i = ∅ := by
  ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ nomatch hv⟩
  obtain ⟨hnot, u, hu, hed⟩ := mem_haloFinset.mp hv
  rw [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at hed
  exact absurd (hed ▸ hu) hnot
/-- Characterization of `1`-hop halo membership directly in terms of nonzero matrix entries. -/
theorem mem_haloFinset_one {A : Matrix V V ℝ} {part : ι → Finset V} {i : ι} {v : V} :
    v ∈ haloFinset A part 1 i ↔ v ∉ part i ∧ ∃ u ∈ part i, A u v ≠ 0 ∨ A v u ≠ 0 := by
  rw [mem_haloFinset]
  refine and_congr_right fun hv ↦ ⟨?_, ?_⟩
  · rintro ⟨u, hu, hed⟩
    have hne0 : (Matrix.symmSupportGraph A).edist u v ≠ 0 :=
      SimpleGraph.edist_eq_zero_iff.not.mpr fun h ↦ hv (h ▸ hu)
    have hed1 : (Matrix.symmSupportGraph A).edist u v = 1 := by
      cases hed_val : (Matrix.symmSupportGraph A).edist u v with
      | top => rw [hed_val] at hed; exact absurd hed (by simp)
      | coe n =>
        rw [hed_val] at hed hne0
        have hn1 : n ≤ 1 := Nat.cast_le.mp hed
        have hn0 : n ≠ 0 := fun h0 ↦ hne0 (by simp [h0])
        exact congrArg Nat.cast (by omega : n = 1)
    exact ⟨u, hu,
      ((Matrix.symmSupportGraph_adj A u v).mp (SimpleGraph.edist_eq_one_iff_adj.mp hed1)).2⟩
  · rintro ⟨u, hu, hA⟩
    have hadj := (Matrix.symmSupportGraph_adj A u v).mpr ⟨fun h ↦ hv (h ▸ hu), hA⟩
    exact ⟨u, hu, by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj, Nat.cast_one]⟩
/-- The interior block `part i` and the $\delta$-halo `haloFinset A part δ i` are disjoint. -/
theorem disjoint_part_haloFinset (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    Disjoint (part i) (haloFinset A part δ i) :=
  Finset.disjoint_right.mpr fun _ hv ↦ (mem_haloFinset.mp hv).1

/-- The overlapping local vertex set $V_i^\delta = V_{I,i} \cup V_{\Gamma,i}^\delta$. -/
noncomputable def localFinset (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    Finset V := part i ∪ haloFinset A part δ i
/-- Definitional expansion of `localFinset`. -/
theorem localFinset_def (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    localFinset A part δ i = part i ∪ haloFinset A part δ i := rfl
@[simp, grind =] theorem mem_localFinset {A : Matrix V V ℝ} {part : ι → Finset V} {δ : ℕ}
    {i : ι} {v : V} :
    v ∈ localFinset A part δ i ↔ v ∈ part i ∨ v ∈ haloFinset A part δ i := Finset.mem_union
/-- Equivalent metric characterization of `localFinset` via graph distance `≤ δ` to `part i`. -/
theorem mem_localFinset_iff_exists_edist_le {A : Matrix V V ℝ} {part : ι → Finset V} {δ : ℕ}
    {i : ι} {v : V} :
    v ∈ localFinset A part δ i ↔
      ∃ u ∈ part i, (Matrix.symmSupportGraph A).edist u v ≤ (δ : ℕ∞) := by
  rw [mem_localFinset, mem_haloFinset]
  refine ⟨?_, fun ⟨u, hu, hed⟩ ↦ if hv : v ∈ part i then Or.inl hv else Or.inr ⟨hv, u, hu, hed⟩⟩
  rintro (hv | ⟨_, u, hu, hed⟩)
  · exact ⟨v, hv, by simp⟩
  · exact ⟨u, hu, hed⟩
/-- The interior block `part i` is contained in `localFinset A part δ i`. -/
theorem part_subset_localFinset (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    part i ⊆ localFinset A part δ i := Finset.subset_union_left
/-- The $\delta$-halo is contained in `localFinset A part δ i`. -/
theorem haloFinset_subset_localFinset (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    haloFinset A part δ i ⊆ localFinset A part δ i := Finset.subset_union_right
/-- Under `IsVertexPartition`, the overlapping local sets `localFinset A part δ i` cover `V`. -/
theorem IsVertexPartition.exists_mem_localFinset {part : ι → Finset V}
    (hpart : IsVertexPartition part) (A : Matrix V V ℝ) (δ : ℕ) (v : V) :
    ∃ i : ι, v ∈ localFinset A part δ i :=
  let ⟨i, hi⟩ := hpart.exists_mem v; ⟨i, part_subset_localFinset A part δ i hi⟩

/-- Complement vertex set $V_{c,i}^\delta = V \setminus V_i^\delta$ of subdomain `i`. -/
noncomputable def complFinset (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    Finset V := Finset.univ \ localFinset A part δ i
/-- Definitional expansion of `complFinset`. -/
theorem complFinset_def (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    complFinset A part δ i = Finset.univ \ localFinset A part δ i := rfl
@[simp, grind =] theorem mem_complFinset {A : Matrix V V ℝ} {part : ι → Finset V} {δ : ℕ}
    {i : ι} {v : V} : v ∈ complFinset A part δ i ↔ v ∉ localFinset A part δ i := by
  simp [complFinset_def]
/-- `localFinset` and `complFinset` are disjoint. -/
theorem disjoint_localFinset_complFinset (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ)
    (i : ι) : Disjoint (localFinset A part δ i) (complFinset A part δ i) := Finset.disjoint_sdiff
/-- `localFinset` and `complFinset` partition `Finset.univ`. -/
theorem localFinset_union_complFinset (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    localFinset A part δ i ∪ complFinset A part δ i = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- Number of degrees of freedom $N_i = |V_i^\delta|$ of the $i$-th overlapping subdomain. -/
noncomputable def localDim (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) : ℕ :=
  (localFinset A part δ i).card
/-- Definitional expansion of `localDim`. -/
theorem localDim_def (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    localDim A part δ i = (localFinset A part δ i).card := rfl
/-- Additive cardinality splitting $N_i = |V_{I,i}| + |V_{\Gamma,i}^\delta|$. -/
theorem localDim_eq_add (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    localDim A part δ i = (part i).card + (haloFinset A part δ i).card :=
  Finset.card_union_of_disjoint (disjoint_part_haloFinset A part δ i)

/-- **Vanishing $(I, c)$ coupling**: for `1 ≤ δ`, `A u w = 0` whenever `u ∈ part i` and
`w ∈ complFinset A part δ i`. -/
theorem apply_eq_zero_of_mem_part_of_mem_complFinset {A : Matrix V V ℝ} {part : ι → Finset V}
    {δ : ℕ} {i : ι} (hδ : 1 ≤ δ) {u w : V} (hu : u ∈ part i)
    (hw : w ∈ complFinset A part δ i) : A u w = 0 := by
  by_contra hAuw
  have hw_not_loc : w ∉ localFinset A part δ i := mem_complFinset.mp hw
  have hw_not_part : w ∉ part i := fun hwp ↦ hw_not_loc (part_subset_localFinset A part δ i hwp)
  have hadj := (Matrix.symmSupportGraph_adj A u w).mpr ⟨fun h ↦ hw_not_part (h ▸ hu), Or.inl hAuw⟩
  have hed : (Matrix.symmSupportGraph A).edist u w ≤ (δ : ℕ∞) := by
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; exact_mod_cast hδ
  exact hw_not_loc (haloFinset_subset_localFinset A part δ i
    (mem_haloFinset.mpr ⟨hw_not_part, u, hu, hed⟩))
/-- **Vanishing $(c, I)$ coupling**: for `1 ≤ δ`, `A w u = 0` whenever `u ∈ part i` and
`w ∈ complFinset A part δ i`. -/
theorem apply_eq_zero_of_mem_complFinset_of_mem_part {A : Matrix V V ℝ} {part : ι → Finset V}
    {δ : ℕ} {i : ι} (hδ : 1 ≤ δ) {u w : V} (hu : u ∈ part i)
    (hw : w ∈ complFinset A part δ i) : A w u = 0 := by
  by_contra hAwu
  have hw_not_loc : w ∉ localFinset A part δ i := mem_complFinset.mp hw
  have hw_not_part : w ∉ part i := fun hwp ↦ hw_not_loc (part_subset_localFinset A part δ i hwp)
  have hadj := (Matrix.symmSupportGraph_adj A u w).mpr ⟨fun h ↦ hw_not_part (h ▸ hu), Or.inr hAwu⟩
  have hed : (Matrix.symmSupportGraph A).edist u w ≤ (δ : ℕ∞) := by
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; exact_mod_cast hδ
  exact hw_not_loc (haloFinset_subset_localFinset A part δ i
    (mem_haloFinset.mpr ⟨hw_not_part, u, hu, hed⟩))

/-- Canonical equivalence splitting `↥(localFinset A part δ i)` into `↥(part i)` and
`↥(haloFinset A part δ i)`. -/
noncomputable def localSplitEquiv (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    ↥(part i) ⊕ ↥(haloFinset A part δ i) ≃ ↥(localFinset A part δ i) where
  toFun
    | Sum.inl u => ⟨u.1, part_subset_localFinset A part δ i u.2⟩
    | Sum.inr u => ⟨u.1, haloFinset_subset_localFinset A part δ i u.2⟩
  invFun x :=
    if hx : x.1 ∈ part i then Sum.inl ⟨x.1, hx⟩
    else Sum.inr ⟨x.1, (mem_localFinset.mp x.2).resolve_left hx⟩
  left_inv
    | Sum.inl ⟨_, hv⟩ => by simp only [hv, ↓reduceDIte]
    | Sum.inr ⟨_, hv⟩ => by simp only [(mem_haloFinset.mp hv).1, ↓reduceDIte]
  right_inv x := by by_cases hx : x.1 ∈ part i <;> simp only [hx, ↓reduceDIte, Subtype.coe_eta]
@[simp, grind =] theorem localSplitEquiv_coe_inl (A : Matrix V V ℝ) (part : ι → Finset V)
    (δ : ℕ) (i : ι) (u : ↥(part i)) : (localSplitEquiv A part δ i (Sum.inl u) : V) = u.1 := rfl
@[simp, grind =] theorem localSplitEquiv_coe_inr (A : Matrix V V ℝ) (part : ι → Finset V)
    (δ : ℕ) (i : ι) (u : ↥(haloFinset A part δ i)) :
    (localSplitEquiv A part δ i (Sum.inr u) : V) = u.1 := rfl

/-- Global $(I, \Gamma, c)$ permutation equivalence ordering vertices as
`(↥(part i) ⊕ ↥(haloFinset A part δ i)) ⊕ ↥(complFinset A part δ i) ≃ V`. -/
noncomputable def localBlockEquiv (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    (↥(part i) ⊕ ↥(haloFinset A part δ i)) ⊕ ↥(complFinset A part δ i) ≃ V where
  toFun
    | Sum.inl (Sum.inl u) => u.1
    | Sum.inl (Sum.inr u) => u.1
    | Sum.inr u => u.1
  invFun v :=
    if hv : v ∈ localFinset A part δ i then Sum.inl ((localSplitEquiv A part δ i).symm ⟨v, hv⟩)
    else Sum.inr ⟨v, mem_complFinset.mpr hv⟩
  left_inv
    | Sum.inl (Sum.inl ⟨v, hv⟩) => by
      simp only [part_subset_localFinset A part δ i hv, ↓reduceDIte]
      exact congrArg Sum.inl ((localSplitEquiv A part δ i).symm_apply_eq.mpr rfl)
    | Sum.inl (Sum.inr ⟨v, hv⟩) => by
      simp only [haloFinset_subset_localFinset A part δ i hv, ↓reduceDIte]
      exact congrArg Sum.inl ((localSplitEquiv A part δ i).symm_apply_eq.mpr rfl)
    | Sum.inr ⟨_, hv⟩ => by simp only [mem_complFinset.mp hv, ↓reduceDIte]
  right_inv v := by
    by_cases hv : v ∈ localFinset A part δ i
    · simp only [hv, ↓reduceDIte]
      obtain ⟨u | u, hu⟩ := (localSplitEquiv A part δ i).surjective ⟨v, hv⟩
      · rw [← hu, Equiv.symm_apply_apply]; exact congrArg Subtype.val hu
      · rw [← hu, Equiv.symm_apply_apply]; exact congrArg Subtype.val hu
    · simp only [hv, ↓reduceDIte]
@[simp, grind =] theorem localBlockEquiv_inl_inl (A : Matrix V V ℝ) (part : ι → Finset V)
    (δ : ℕ) (i : ι) (u : ↥(part i)) :
    localBlockEquiv A part δ i (Sum.inl (Sum.inl u)) = u.1 := rfl
@[simp, grind =] theorem localBlockEquiv_inl_inr (A : Matrix V V ℝ) (part : ι → Finset V)
    (δ : ℕ) (i : ι) (u : ↥(haloFinset A part δ i)) :
    localBlockEquiv A part δ i (Sum.inl (Sum.inr u)) = u.1 := rfl
@[simp, grind =] theorem localBlockEquiv_inr (A : Matrix V V ℝ) (part : ι → Finset V)
    (δ : ℕ) (i : ι) (u : ↥(complFinset A part δ i)) :
    localBlockEquiv A part δ i (Sum.inr u) = u.1 := rfl

/-- **$3 \times 3$ block decomposition with vanishing $(I, c)$ and $(c, I)$ blocks**: for `1 ≤ δ`,
permuting `A` by `localBlockEquiv A part δ i` yields zero coupling between `part i` and
`complFinset A part δ i`. -/
theorem submatrix_localBlockEquiv_eq_fromBlocks {A : Matrix V V ℝ} {part : ι → Finset V}
    {δ : ℕ} {i : ι} (hδ : 1 ≤ δ) :
    A.submatrix (localBlockEquiv A part δ i) (localBlockEquiv A part δ i) =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (A.submatrix Subtype.val Subtype.val) (A.submatrix Subtype.val Subtype.val)
          (A.submatrix Subtype.val Subtype.val) (A.submatrix Subtype.val Subtype.val))
        (Matrix.fromRows 0 (A.submatrix Subtype.val Subtype.val))
        (Matrix.fromCols 0 (A.submatrix Subtype.val Subtype.val))
        (A.submatrix Subtype.val Subtype.val) := by
  ext (x | w) (y | z)
  · rcases x with u | u <;> rcases y with v | v <;> rfl
  · rcases x with u | u
    · simp only [Matrix.submatrix_apply, localBlockEquiv_inl_inl, localBlockEquiv_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.fromRows_apply_inl, Matrix.zero_apply]
      exact apply_eq_zero_of_mem_part_of_mem_complFinset hδ u.2 z.2
    · rfl
  · rcases y with v | v
    · simp only [Matrix.submatrix_apply, localBlockEquiv_inr, localBlockEquiv_inl_inl,
        Matrix.fromBlocks_apply₂₁, Matrix.fromCols_apply_inl, Matrix.zero_apply]
      exact apply_eq_zero_of_mem_complFinset_of_mem_part hδ v.2 w.2
    · rfl
  · rfl

end GraphPartition

/-! ### 2. Cover Multiplicity, Subdomain Restriction, and Algebraic Partition of Unity -/

section PartitionOfUnity

private lemma posDef_diagonal_of_pos {n : Type*} [Finite n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ u, 0 < d u) : (Matrix.diagonal d).PosDef := by
  have := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)) fun x hx ↦ ?_
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hx
  have hsum : star x ⬝ᵥ (Matrix.diagonal d *ᵥ x) = ∑ u : n, d u * (x u) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  exact lt_of_lt_of_le (mul_pos (hd u₀) (sq_pos_of_ne_zero hu₀)) (Finset.single_le_sum
    (fun u _ ↦ mul_nonneg (hd u).le (sq_nonneg (x u))) (Finset.mem_univ u₀))

/-- Cover multiplicity $d_v = \#\{i : v \in V_i\}$ of vertex `v` across local sets `V_loc`. -/
def coverMult {ι V : Type*} [Fintype ι] [DecidableEq V] (V_loc : ι → Finset V) (v : V) : ℕ :=
  (Finset.univ.filter (fun i ↦ v ∈ V_loc i)).card
/-- Definitional expansion of `coverMult`. -/
theorem coverMult_def {ι V : Type*} [Fintype ι] [DecidableEq V] (V_loc : ι → Finset V) (v : V) :
    coverMult V_loc v = (Finset.univ.filter (fun i ↦ v ∈ V_loc i)).card := rfl
/-- Maximum subdomain overlap multiplicity $k_m = \max_{v \in V} d_v$. -/
def maxCoverMult {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (V_loc : ι → Finset V) : ℕ := Finset.univ.sup (coverMult V_loc)
/-- Definitional expansion of `maxCoverMult`. -/
theorem maxCoverMult_def {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (V_loc : ι → Finset V) : maxCoverMult V_loc = Finset.univ.sup (coverMult V_loc) := rfl
/-- Pointwise lower bound `1 ≤ coverMult V_loc v` when `v` lies in at least one `V_loc i`. -/
theorem one_le_coverMult_of_exists {ι V : Type*} [Fintype ι] [DecidableEq V]
    {V_loc : ι → Finset V} {v : V} (hv : ∃ i : ι, v ∈ V_loc i) : 1 ≤ coverMult V_loc v :=
  let ⟨i, hi⟩ := hv; Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
/-- Global covering implies `1 ≤ coverMult V_loc v` at every vertex `v`. -/
theorem one_le_coverMult {ι V : Type*} [Fintype ι] [DecidableEq V] {V_loc : ι → Finset V}
    (hcov : ∀ v : V, ∃ i : ι, v ∈ V_loc i) (v : V) : 1 ≤ coverMult V_loc v :=
  one_le_coverMult_of_exists (hcov v)
/-- Under `IsVertexPartition`, `1 ≤ coverMult (localFinset A part δ) v` for every vertex `v`. -/
theorem IsVertexPartition.one_le_coverMult_localFinset {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] {part : ι → Finset V} (hpart : IsVertexPartition part) (A : Matrix V V ℝ)
    (δ : ℕ) (v : V) : 1 ≤ coverMult (localFinset A part δ) v :=
  one_le_coverMult (hpart.exists_mem_localFinset A δ) v
/-- Positivity `0 < (coverMult V_loc v : ℝ)` under a global covering. -/
theorem coverMult_cast_pos {ι V : Type*} [Fintype ι] [DecidableEq V] {V_loc : ι → Finset V}
    (hcov : ∀ v : V, ∃ i : ι, v ∈ V_loc i) (v : V) : 0 < (coverMult V_loc v : ℝ) :=
  Nat.cast_pos.mpr (one_le_coverMult hcov v)
/-- Nonvanishing `(coverMult V_loc v : ℝ) ≠ 0` under a global covering. -/
theorem coverMult_cast_ne_zero {ι V : Type*} [Fintype ι] [DecidableEq V] {V_loc : ι → Finset V}
    (hcov : ∀ v : V, ∃ i : ι, v ∈ V_loc i) (v : V) : (coverMult V_loc v : ℝ) ≠ 0 :=
  (coverMult_cast_pos hcov v).ne'
/-- Every vertex multiplicity is bounded by `maxCoverMult V_loc`. -/
theorem coverMult_le_maxCoverMult {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (V_loc : ι → Finset V) (v : V) : coverMult V_loc v ≤ maxCoverMult V_loc :=
  Finset.le_sup (f := coverMult V_loc) (Finset.mem_univ v)
/-- Nonnegative vertex-sum overlap identity and `maxCoverMult` upper bound across `V_loc`. -/
theorem sum_finset_le_maxCoverMult_mul {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (V_loc : ι → Finset V) {g : V → ℝ} (hg : ∀ v, 0 ≤ g v) :
    ∑ i : ι, ∑ v ∈ V_loc i, g v ≤ (maxCoverMult V_loc : ℝ) * ∑ v : V, g v := by
  have hident : ∑ i : ι, ∑ v ∈ V_loc i, g v = ∑ v : V, (coverMult V_loc v : ℝ) * g v := by
    have h1 : ∀ i : ι, ∑ v ∈ V_loc i, g v = ∑ v : V, if v ∈ V_loc i then g v else 0 := fun i ↦ by
      rw [← Finset.sum_filter]; congr 1; ext v; simp
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, coverMult_def]
  rw [hident, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (coverMult_le_maxCoverMult V_loc v)) (hg v)

/-- Boolean restriction matrix $R_S : \mathbb{R}^V \to \mathbb{R}^S$ on `S : Finset V`. -/
def restrictMat {V : Type*} [DecidableEq V] (S : Finset V) : Matrix ↥S V ℝ :=
  Matrix.of fun (u : ↥S) (v : V) ↦ if (u : V) = v then (1 : ℝ) else 0
/-- Definitional expansion of `restrictMat`. -/
theorem restrictMat_def {V : Type*} [DecidableEq V] (S : Finset V) :
    restrictMat S = Matrix.of fun (u : ↥S) (v : V) ↦ if (u : V) = v then (1 : ℝ) else 0 := rfl
@[simp, grind =] theorem restrictMat_apply {V : Type*} [DecidableEq V] (S : Finset V)
    (u : ↥S) (v : V) : restrictMat S u v = if (u : V) = v then 1 else 0 := rfl
@[simp, grind =] theorem restrictMat_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (x : V → ℝ) (u : ↥S) : (restrictMat S *ᵥ x) u = x u.1 := by
  simp [Matrix.mulVec, dotProduct]
/-- Zero-extension action of the prolongation `(restrictMat S)ᵀ` on a local vector `y : ↥S → ℝ`. -/
@[simp, grind =] theorem transpose_restrictMat_mulVec {V : Type*} [DecidableEq V] (S : Finset V)
    (y : ↥S → ℝ) (v : V) : ((restrictMat S)ᵀ *ᵥ y) v = if hv : v ∈ S then y ⟨v, hv⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, restrictMat_apply, ite_mul,
    one_mul, zero_mul]
  split_ifs with hv
  · rw [Finset.sum_eq_single_of_mem (M := ℝ) (⟨v, hv⟩ : ↥S) (Finset.mem_univ _) fun u _ hu ↦ by
      split_ifs with huv
      · exact absurd (Subtype.ext huv) hu
      · rfl]
    simp only [↓reduceIte]
  · refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with huv
    · exact absurd (huv ▸ u.2) hv
    · rfl
/-- Row-orthonormality $R_S R_S^\top = I_S$ of the subdomain restriction operator. -/
@[simp, grind =] theorem restrictMat_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) : restrictMat S * (restrictMat S)ᵀ = 1 := by
  ext u w; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, restrictMat_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single_of_mem (M := ℝ) u.1 (Finset.mem_univ _) fun v _ hvu ↦ by
    split_ifs with h1 h2
    · exact absurd h2.symm hvu
    · rfl
    · rfl]
  simp only [↓reduceIte]
  exact if_congr ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ congrArg Subtype.val h.symm⟩ rfl rfl
/-- Prolongation `(restrictMat S)ᵀ.mulVec` is injective for every `S : Finset V`. -/
theorem restrictMat_transpose_mulVec_injective {V : Type*} [DecidableEq V] (S : Finset V) :
    Function.Injective (restrictMat S)ᵀ.mulVec := by
  intro y₁ y₂ hy; ext ⟨v, hv⟩
  have hv_eq := congr_fun hy v
  simp only [transpose_restrictMat_mulVec, hv, ↓reduceDIte] at hv_eq
  exact hv_eq
/-- Submatrix entry formula `(restrictMat S₁ * B * (restrictMat S₂)ᵀ) u w = B u.1 w.1`. -/
theorem restrictMat_mul_mul_transpose_apply {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (S₁ S₂ : Finset V) (u : ↥S₁) (w : ↥S₂) :
    (restrictMat S₁ * B * (restrictMat S₂)ᵀ) u w = B u.1 w.1 := by simp [Matrix.mul_apply]
/-- Entrywise formula for `(restrictMat S)ᵀ * Matrix.diagonal d * restrictMat S`. -/
theorem transpose_restrictMat_mul_diagonal_mul_restrictMat_apply {V : Type*} [DecidableEq V]
    (S : Finset V) (d : ↥S → ℝ) (v w : V) :
    ((restrictMat S)ᵀ * Matrix.diagonal d * restrictMat S) v w =
      if v = w then (if hv : v ∈ S then d ⟨v, hv⟩ else 0) else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, restrictMat_apply]
  split_ifs with hvw hv
  · subst hvw
    rw [Finset.sum_eq_single_of_mem (M := ℝ) (⟨v, hv⟩ : ↥S) (Finset.mem_univ _) fun u _ hu ↦ by
      split_ifs with huv
      · exact absurd (Subtype.ext huv) hu
      · ring]
    simp only [↓reduceIte, one_mul, mul_one]
  · subst hvw
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with huv
    · exact absurd (huv ▸ u.2) hv
    · ring
  · refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with huv huw
    · exact absurd (huv.symm.trans huw) hvw
    · ring
    · ring
    · ring

/-- Canonical diagonal partition-of-unity matrix $D_i = \mathrm{diag}(d_u^{-1})_{u \in V_i}$. -/
noncomputable def pouDiag {ι V : Type*} [Fintype ι] [DecidableEq V] (V_loc : ι → Finset V)
    (i : ι) : Matrix ↥(V_loc i) ↥(V_loc i) ℝ :=
  Matrix.diagonal (fun u ↦ (coverMult V_loc u.1 : ℝ)⁻¹)
/-- Definitional expansion of `pouDiag`. -/
theorem pouDiag_def {ι V : Type*} [Fintype ι] [DecidableEq V] (V_loc : ι → Finset V) (i : ι) :
    pouDiag V_loc i = Matrix.diagonal (fun u ↦ (coverMult V_loc u.1 : ℝ)⁻¹) := rfl
@[simp, grind =] theorem pouDiag_apply_self {ι V : Type*} [Fintype ι] [DecidableEq V]
    (V_loc : ι → Finset V) (i : ι) (u : ↥(V_loc i)) :
    pouDiag V_loc i u u = (coverMult V_loc u.1 : ℝ)⁻¹ := Matrix.diagonal_apply_eq _ u
theorem pouDiag_apply_of_ne {ι V : Type*} [Fintype ι] [DecidableEq V] (V_loc : ι → Finset V)
    (i : ι) {u w : ↥(V_loc i)} (h : u ≠ w) : pouDiag V_loc i u w = 0 :=
  Matrix.diagonal_apply_ne _ h
@[simp, grind =] theorem pouDiag_mulVec {ι V : Type*} [Fintype ι] [DecidableEq V]
    (V_loc : ι → Finset V) (i : ι) (y : ↥(V_loc i) → ℝ) (u : ↥(V_loc i)) :
    (pouDiag V_loc i *ᵥ y) u = (coverMult V_loc u.1 : ℝ)⁻¹ * y u := by
  rw [pouDiag_def, Matrix.mulVec_diagonal]
/-- Symmetry of the diagonal partition-of-unity matrix `pouDiag V_loc i`. -/
theorem isSymm_pouDiag {ι V : Type*} [Fintype ι] [DecidableEq V] (V_loc : ι → Finset V)
    (i : ι) : (pouDiag V_loc i).IsSymm := Matrix.isSymm_diagonal _
/-- Positive definiteness of `pouDiag V_loc i` when `V_loc` covers `V`. -/
theorem posDef_pouDiag {ι V : Type*} [Fintype ι] [DecidableEq V] {V_loc : ι → Finset V}
    (hcov : ∀ v : V, ∃ j : ι, v ∈ V_loc j) (i : ι) : (pouDiag V_loc i).PosDef :=
  posDef_diagonal_of_pos fun u ↦ inv_pos.mpr (coverMult_cast_pos hcov u.1)
/-- **Exact algebraic partition of unity**: $\sum_{i} R_i^\top D_i R_i = I_V$ whenever `V_loc`
covers `V`. -/
theorem sum_restrictMat_pouDiag_eq_one {ι V : Type*} [Fintype ι] [DecidableEq V]
    {V_loc : ι → Finset V} (hcov : ∀ v : V, ∃ i : ι, v ∈ V_loc i) :
    ∑ i : ι, (restrictMat (V_loc i))ᵀ * pouDiag V_loc i * restrictMat (V_loc i) = 1 := by
  ext v w; rw [Matrix.sum_apply, Matrix.one_apply]
  simp_rw [pouDiag_def, transpose_restrictMat_mul_diagonal_mul_restrictMat_apply]
  split_ifs with hvw
  · subst hvw
    have hcongr : ∀ i : ι,
        (if hv : v ∈ V_loc i then (coverMult V_loc (⟨v, hv⟩ : ↥(V_loc i)).1 : ℝ)⁻¹ else 0) =
          if v ∈ V_loc i then (coverMult V_loc v : ℝ)⁻¹ else 0 := fun _ ↦ by split_ifs <;> rfl
    simp_rw [hcongr]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← coverMult_def,
      mul_inv_cancel₀ (coverMult_cast_ne_zero hcov v)]
  · simp

/-- General predicate for an algebraic partition of unity `(R, D)`: positive diagonal local weight
matrices `D i` satisfying $\sum_i R_i^\top D_i R_i = I_V$. -/
def IsAlgebraicPoU {ι V : Type*} [Fintype ι] [DecidableEq V] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    (D : ∀ i, Matrix (m i) (m i) ℝ) : Prop :=
  (∀ i, ∃ d : m i → ℝ, (∀ u, 0 < d u) ∧ D i = Matrix.diagonal d) ∧ ∑ i, (R i)ᵀ * D i * R i = 1
/-- Definitional expansion of `IsAlgebraicPoU`. -/
theorem isAlgebraicPoU_def {ι V : Type*} [Fintype ι] [DecidableEq V] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    (D : ∀ i, Matrix (m i) (m i) ℝ) :
    IsAlgebraicPoU R D ↔
      (∀ i, ∃ d : m i → ℝ, (∀ u, 0 < d u) ∧ D i = Matrix.diagonal d) ∧
        ∑ i, (R i)ᵀ * D i * R i = 1 := Iff.rfl
@[simp, grind =] theorem isAlgebraicPoU_iff {ι V : Type*} [Fintype ι] [DecidableEq V]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    (D : ∀ i, Matrix (m i) (m i) ℝ) :
    IsAlgebraicPoU R D ↔
      (∀ i, ∃ d : m i → ℝ, (∀ u, 0 < d u) ∧ D i = Matrix.diagonal d) ∧
        ∑ i, (R i)ᵀ * D i * R i = 1 := Iff.rfl
/-- Every weight matrix `D i` in an `IsAlgebraicPoU` is symmetric. -/
theorem IsAlgebraicPoU.isSymm {ι V : Type*} [Fintype ι] [DecidableEq V] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {R : ∀ i, Matrix (m i) V ℝ}
    {D : ∀ i, Matrix (m i) (m i) ℝ} (h : IsAlgebraicPoU R D) (i : ι) : (D i).IsSymm := by
  obtain ⟨d, _, hD⟩ := h.1 i; rw [hD]; exact Matrix.isSymm_diagonal d
/-- Every weight matrix `D i` in an `IsAlgebraicPoU` is positive definite. -/
theorem IsAlgebraicPoU.posDef {ι V : Type*} [Fintype ι] [DecidableEq V] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {R : ∀ i, Matrix (m i) V ℝ}
    {D : ∀ i, Matrix (m i) (m i) ℝ} (h : IsAlgebraicPoU R D) (i : ι) : (D i).PosDef := by
  obtain ⟨d, hd, hD⟩ := h.1 i; rw [hD]; exact posDef_diagonal_of_pos hd
/-- Vector partition-of-unity decomposition `∑ i, (R i)ᵀ *ᵥ (D i *ᵥ (R i *ᵥ u)) = u`. -/
theorem IsAlgebraicPoU.sum_mulVec {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {R : ∀ i, Matrix (m i) V ℝ}
    {D : ∀ i, Matrix (m i) (m i) ℝ} (h : IsAlgebraicPoU R D) (u : V → ℝ) :
    ∑ i, (R i)ᵀ *ᵥ (D i *ᵥ (R i *ᵥ u)) = u := by
  have h1 := congrArg (· *ᵥ u) h.2
  rw [Matrix.one_mulVec, Matrix.sum_mulVec] at h1
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
/-- The multiplicity-inverse weights `pouDiag V_loc` form an `IsAlgebraicPoU` for `restrictMat`. -/
theorem isAlgebraicPoU_pouDiag {ι V : Type*} [Fintype ι] [DecidableEq V] {V_loc : ι → Finset V}
    (hcov : ∀ v : V, ∃ i : ι, v ∈ V_loc i) :
    IsAlgebraicPoU (fun i ↦ restrictMat (V_loc i)) (pouDiag V_loc) :=
  ⟨fun _ ↦ ⟨fun u ↦ (coverMult V_loc u.1 : ℝ)⁻¹,
      fun u ↦ inv_pos.mpr (coverMult_cast_pos hcov u.1), rfl⟩,
    sum_restrictMat_pouDiag_eq_one hcov⟩
/-- `IsVertexPartition` induces an algebraic partition of unity on `localFinset A part δ`. -/
theorem IsVertexPartition.isAlgebraicPoU_localFinset {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] {part : ι → Finset V} (hpart : IsVertexPartition part) (A : Matrix V V ℝ)
    (δ : ℕ) :
    IsAlgebraicPoU (fun i ↦ restrictMat (localFinset A part δ i))
      (pouDiag (localFinset A part δ)) :=
  isAlgebraicPoU_pouDiag (hpart.exists_mem_localFinset A δ)

end PartitionOfUnity

/-! ### 3. Local Overlapping Operators, Corrected Local Matrix, and $k_m$-Overlap Energy Bound -/

section LocalOperators

/-- Local overlapping Galerkin operator $A_S = R_S A R_S^\top$ on a vertex subset `S`. -/
def localMatrix {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (S : Finset V) :
    Matrix ↥S ↥S ℝ := restrictMat S * A * (restrictMat S)ᵀ
/-- Definitional expansion of `localMatrix`. -/
theorem localMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (S : Finset V) : localMatrix A S = restrictMat S * A * (restrictMat S)ᵀ := rfl
@[simp, grind =] theorem localMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (S : Finset V) (u w : ↥S) : localMatrix A S u w = A u.1 w.1 :=
  restrictMat_mul_mul_transpose_apply A S S u w
/-- Identification of `localMatrix A S` with `A.submatrix Subtype.val Subtype.val`. -/
theorem localMatrix_eq_submatrix {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (S : Finset V) : localMatrix A S = A.submatrix Subtype.val Subtype.val := by
  ext u w; exact localMatrix_apply A S u w
/-- Symmetry of `localMatrix A S` when `A` is symmetric. -/
theorem isSymm_localMatrix {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (S : Finset V) : (localMatrix A S).IsSymm := by
  rw [localMatrix_eq_submatrix]; exact hA.submatrix Subtype.val
/-- Positive semidefiniteness of `localMatrix A S` when `A` is positive semidefinite. -/
theorem posSemidef_localMatrix {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) (S : Finset V) : (localMatrix A S).PosSemidef := by
  rw [localMatrix_eq_submatrix]; exact hA.submatrix Subtype.val
/-- Positive definiteness of `localMatrix A S` when `A` is positive definite. -/
theorem posDef_localMatrix {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.PosDef) (S : Finset V) : (localMatrix A S).PosDef := by
  rw [localMatrix_eq_submatrix]; exact hA.submatrix Subtype.val_injective
/-- Positive definiteness of $D_i A_i D_i$ for positive diagonal weights `d` and SPD `A`. -/
theorem posDef_diagonal_mul_localMatrix_mul_diagonal {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.PosDef) (S : Finset V) {d : ↥S → ℝ} (hd : ∀ u, 0 < d u) :
    (Matrix.diagonal d * localMatrix A S * Matrix.diagonal d).PosDef := by
  have hloc := posDef_localMatrix hA S
  have hsym : (Matrix.diagonal d * localMatrix A S * Matrix.diagonal d).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      (Matrix.isSymm_diagonal d).eq, (isSymm_localMatrix hA.isHermitian.isSymm S).eq,
      Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun x hx ↦ ?_
  have hdx : Matrix.diagonal d *ᵥ x ≠ 0 := by
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
    exact fun h0 ↦ (mul_ne_zero (hd u).ne' hu)
      (by simpa [Matrix.mulVec_diagonal] using congr_fun h0 u)
  have hquad : star x ⬝ᵥ ((Matrix.diagonal d * localMatrix A S * Matrix.diagonal d) *ᵥ x) =
      star (Matrix.diagonal d *ᵥ x) ⬝ᵥ (localMatrix A S *ᵥ (Matrix.diagonal d *ᵥ x)) := by
    simp only [star_trivial, ← Matrix.mulVec_mulVec]
    rw [dotProduct_comm, dotProduct_mulVec_left, (Matrix.isSymm_diagonal d).eq, dotProduct_comm]
  rw [hquad]; exact hloc.dotProduct_mulVec_pos hdx
/-- Positive definiteness of `pouDiag V_loc i * localMatrix A (V_loc i) * pouDiag V_loc i` when
`A` is positive definite and `V_loc` covers `V`. -/
theorem posDef_pouDiag_mul_localMatrix_mul_pouDiag {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.PosDef) {V_loc : ι → Finset V}
    (hcov : ∀ v : V, ∃ j : ι, v ∈ V_loc j) (i : ι) :
    (pouDiag V_loc i * localMatrix A (V_loc i) * pouDiag V_loc i).PosDef :=
  posDef_diagonal_mul_localMatrix_mul_diagonal hA (V_loc i)
    fun u ↦ inv_pos.mpr (coverMult_cast_pos hcov u.1)

/-- Exterior coupling row-sum vector $s_i \in \mathbb{R}^{V_{\Gamma,i}^\delta}$ with entries
$(s_i)_j = \sum_{l \in V_{c,i}^\delta} |A_{j l}|$. -/
noncomputable def haloRowSum {ι V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (part : ι → Finset V) (δ : ℕ) (i : ι) (j : ↥(haloFinset A part δ i)) : ℝ :=
  ∑ l ∈ complFinset A part δ i, |A j.1 l|
/-- Definitional expansion of `haloRowSum`. -/
theorem haloRowSum_def {ι V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (part : ι → Finset V) (δ : ℕ) (i : ι) (j : ↥(haloFinset A part δ i)) :
    haloRowSum A part δ i j = ∑ l ∈ complFinset A part δ i, |A j.1 l| := rfl
@[simp, grind =] theorem haloRowSum_apply {ι V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) (j : ↥(haloFinset A part δ i)) :
    haloRowSum A part δ i j = ∑ l ∈ complFinset A part δ i, |A j.1 l| := rfl
/-- Nonnegativity of `haloRowSum`. -/
theorem haloRowSum_nonneg {ι V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (part : ι → Finset V) (δ : ℕ) (i : ι) (j : ↥(haloFinset A part δ i)) :
    0 ≤ haloRowSum A part δ i j := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Boundary row-sum vector on `↥(localFinset A part δ i)`, equal to `haloRowSum` on halo vertices
and `0` on interior vertices. -/
noncomputable def boundaryRowSumVec {ι V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (part : ι → Finset V) (δ : ℕ) (i : ι) (u : ↥(localFinset A part δ i)) : ℝ :=
  if u.1 ∈ haloFinset A part δ i then ∑ l ∈ complFinset A part δ i, |A u.1 l| else 0
/-- Definitional expansion of `boundaryRowSumVec`. -/
theorem boundaryRowSumVec_def {ι V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (part : ι → Finset V) (δ : ℕ) (i : ι) (u : ↥(localFinset A part δ i)) :
    boundaryRowSumVec A part δ i u =
      if u.1 ∈ haloFinset A part δ i then ∑ l ∈ complFinset A part δ i, |A u.1 l| else 0 := rfl
/-- For `1 ≤ δ`, `boundaryRowSumVec` equals `∑ l ∈ complFinset A part δ i, |A u.1 l|` uniformly on
`localFinset A part δ i`. -/
theorem boundaryRowSumVec_eq_sum_of_one_le {ι V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {part : ι → Finset V} {δ : ℕ} {i : ι} (hδ : 1 ≤ δ)
    (u : ↥(localFinset A part δ i)) :
    boundaryRowSumVec A part δ i u = ∑ l ∈ complFinset A part δ i, |A u.1 l| := by
  rw [boundaryRowSumVec_def]; split_ifs with hhalo
  · rfl
  · symm
    have hpart : u.1 ∈ part i := (mem_localFinset.mp u.2).resolve_right hhalo
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [apply_eq_zero_of_mem_part_of_mem_complFinset hδ hpart hl, abs_zero]

/-- Boundary-corrected local Neumann-like operator
$\tilde{A}_i = A_i - \mathrm{diag}(\mathrm{boundaryRowSumVec})$. -/
noncomputable def correctedLocalMatrix {ι V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    Matrix ↥(localFinset A part δ i) ↥(localFinset A part δ i) ℝ :=
  localMatrix A (localFinset A part δ i) - Matrix.diagonal (boundaryRowSumVec A part δ i)
/-- Definitional expansion of `correctedLocalMatrix`. -/
theorem correctedLocalMatrix_def {ι V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (part : ι → Finset V) (δ : ℕ) (i : ι) :
    correctedLocalMatrix A part δ i =
      localMatrix A (localFinset A part δ i) -
        Matrix.diagonal (boundaryRowSumVec A part δ i) := rfl
@[simp, grind =] theorem correctedLocalMatrix_apply_self {ι V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι)
    (u : ↥(localFinset A part δ i)) :
    correctedLocalMatrix A part δ i u u = A u.1 u.1 - boundaryRowSumVec A part δ i u := by
  simp [correctedLocalMatrix_def]
theorem correctedLocalMatrix_apply_of_ne {ι V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι)
    {u w : ↥(localFinset A part δ i)} (h : u ≠ w) :
    correctedLocalMatrix A part δ i u w = A u.1 w.1 := by
  rw [correctedLocalMatrix_def, Matrix.sub_apply, localMatrix_apply,
    Matrix.diagonal_apply_ne _ h, sub_zero]
/-- Symmetry of `correctedLocalMatrix` when `A` is symmetric. -/
theorem isSymm_correctedLocalMatrix {ι V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    (correctedLocalMatrix A part δ i).IsSymm :=
  (isSymm_localMatrix hA _).sub (Matrix.isSymm_diagonal _)

/-- **$2 \times 2$ $(I, \Gamma)$ block decomposition of $\tilde{A}_i$**: permuting
`correctedLocalMatrix A part δ i` by `localSplitEquiv A part δ i` leaves the $(I, I)$,
$(I, \Gamma)$, and $(\Gamma, I)$ blocks untouched and subtracts $\mathrm{diag}(s_i)$ on
$(\Gamma, \Gamma)$. -/
theorem submatrix_localSplitEquiv_correctedLocalMatrix {ι V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (part : ι → Finset V) (δ : ℕ) (i : ι) :
    (correctedLocalMatrix A part δ i).submatrix
        (localSplitEquiv A part δ i) (localSplitEquiv A part δ i) =
      Matrix.fromBlocks
        (localMatrix A (part i))
        (A.submatrix Subtype.val Subtype.val)
        (A.submatrix Subtype.val Subtype.val)
        (localMatrix A (haloFinset A part δ i) - Matrix.diagonal (haloRowSum A part δ i)) := by
  ext (u | u) (w | w)
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, localMatrix_apply]
    by_cases huw : u = w
    · subst huw
      have hnot : u.1 ∉ haloFinset A part δ i :=
        Finset.disjoint_left.mp (disjoint_part_haloFinset A part δ i) u.2
      rw [correctedLocalMatrix_apply_self, boundaryRowSumVec_def, localSplitEquiv_coe_inl]
      simp only [hnot, ↓reduceIte, sub_zero]
    · exact correctedLocalMatrix_apply_of_ne A part δ i
        ((localSplitEquiv A part δ i).injective.ne (Sum.inl_injective.ne huw))
  · exact correctedLocalMatrix_apply_of_ne A part δ i
      ((localSplitEquiv A part δ i).injective.ne Sum.inl_ne_inr)
  · exact correctedLocalMatrix_apply_of_ne A part δ i
      ((localSplitEquiv A part δ i).injective.ne Sum.inr_ne_inl)
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply,
      localMatrix_apply]
    by_cases huw : u = w
    · subst huw
      rw [correctedLocalMatrix_apply_self, Matrix.diagonal_apply_eq, boundaryRowSumVec_def,
        localSplitEquiv_coe_inr, haloRowSum_def]
      simp only [u.2, ↓reduceIte]
    · rw [correctedLocalMatrix_apply_of_ne A part δ i
          ((localSplitEquiv A part δ i).injective.ne (Sum.inr_injective.ne huw)),
        Matrix.diagonal_apply_ne _ huw, sub_zero, localSplitEquiv_coe_inr,
        localSplitEquiv_coe_inr]

/-- Symmetric diagonal dominance: `M.IsSymm` and $\sum_{w \neq v} |M_{v w}| \le M_{v v}$ for all
`v`. -/
def IsSymmDiagDominant {W : Type*} [Fintype W] [DecidableEq W] (M : Matrix W W ℝ) : Prop :=
  M.IsSymm ∧ ∀ v : W, ∑ w ∈ Finset.univ.erase v, |M v w| ≤ M v v
/-- Definitional expansion of `IsSymmDiagDominant`. -/
theorem isSymmDiagDominant_def {W : Type*} [Fintype W] [DecidableEq W] (M : Matrix W W ℝ) :
    IsSymmDiagDominant M ↔ M.IsSymm ∧ ∀ v : W, ∑ w ∈ Finset.univ.erase v, |M v w| ≤ M v v :=
  Iff.rfl
@[simp, grind =] theorem isSymmDiagDominant_iff {W : Type*} [Fintype W] [DecidableEq W]
    (M : Matrix W W ℝ) :
    IsSymmDiagDominant M ↔ M.IsSymm ∧ ∀ v : W, ∑ w ∈ Finset.univ.erase v, |M v w| ≤ M v v :=
  Iff.rfl
/-- Nonnegativity of every diagonal excess $M_{v v} - \sum_{w \neq v} |M_{v w}|$. -/
theorem IsSymmDiagDominant.diag_excess_nonneg {W : Type*} [Fintype W] [DecidableEq W]
    {M : Matrix W W ℝ} (hM : IsSymmDiagDominant M) (v : W) :
    0 ≤ M v v - ∑ w ∈ Finset.univ.erase v, |M v w| := sub_nonneg.mpr (hM.2 v)

private lemma sum_erase_univ_eq_ite {W : Type*} [Fintype W] [DecidableEq W] (v : W)
    (f : W → ℝ) : ∑ w ∈ Finset.univ.erase v, f w = ∑ w : W, if w ≠ v then f w else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext w; simp [Finset.mem_erase]

private lemma abs_mul_sign_ite (a : ℝ) : |a| * (if 0 ≤ a then (1 : ℝ) else -1) = a := by
  split_ifs with ha
  · rw [abs_of_nonneg ha, mul_one]
  · rw [abs_of_neg (not_le.mp ha)]; ring

private lemma sign_ite_sq (a : ℝ) : (if 0 ≤ a then (1 : ℝ) else -1) ^ 2 = 1 := by
  split_ifs <;> norm_num

/-- **Edge-sum-of-squares quadratic identity** for any `IsSymmDiagDominant` matrix `M`:
$x^\top M x = \sum_v (M_{vv} - \sum_{w \neq v} |M_{vw}|) x_v^2 +
\frac{1}{2} \sum_v \sum_{w \neq v} |M_{vw}| (x_v + \mathrm{sgn}(M_{vw}) x_w)^2$. -/
theorem IsSymmDiagDominant.dotProduct_mulVec_eq {W : Type*} [Fintype W] [DecidableEq W]
    {M : Matrix W W ℝ} (hM : IsSymmDiagDominant M) (x : W → ℝ) :
    x ⬝ᵥ (M *ᵥ x) =
      ∑ v : W, (M v v - ∑ w ∈ Finset.univ.erase v, |M v w|) * (x v) ^ 2 +
        (1 / 2 : ℝ) * ∑ v : W, ∑ w ∈ Finset.univ.erase v,
          |M v w| * (x v + (if 0 ≤ M v w then 1 else -1) * x w) ^ 2 := by
  have hexpand : ∀ v w : W,
      |M v w| * (x v + (if 0 ≤ M v w then (1 : ℝ) else -1) * x w) ^ 2 =
        |M v w| * (x v) ^ 2 + 2 * (x v * (M v w * x w)) + |M v w| * (x w) ^ 2 := fun v w ↦ by
    calc |M v w| * (x v + (if 0 ≤ M v w then (1 : ℝ) else -1) * x w) ^ 2
        = |M v w| * (x v) ^ 2 +
            2 * (|M v w| * (if 0 ≤ M v w then (1 : ℝ) else -1)) * x v * x w +
            |M v w| * ((if 0 ≤ M v w then (1 : ℝ) else -1) ^ 2 * (x w) ^ 2) := by ring
      _ = |M v w| * (x v) ^ 2 + 2 * (x v * (M v w * x w)) + |M v w| * (x w) ^ 2 := by
            rw [abs_mul_sign_ite, sign_ite_sq]; ring
  have hswap : ∑ v : W, ∑ w ∈ Finset.univ.erase v, |M v w| * (x w) ^ 2 =
      ∑ v : W, (∑ w ∈ Finset.univ.erase v, |M v w|) * (x v) ^ 2 := by
    simp_rw [sum_erase_univ_eq_ite]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hsym : M w v = M v w := (congr_fun (congr_fun hM.1 w) v).symm
    by_cases hwv : v ≠ w
    · simp [hwv, hwv.symm, hsym]
    · push Not at hwv; simp [hwv]
  have hterm1 : ∑ v : W, ∑ w ∈ Finset.univ.erase v, |M v w| * (x v) ^ 2 =
      ∑ v : W, (∑ w ∈ Finset.univ.erase v, |M v w|) * (x v) ^ 2 :=
    Finset.sum_congr rfl fun v _ ↦ (Finset.sum_mul _ _ _).symm
  have hsum_edges :
      ∑ v : W, ∑ w ∈ Finset.univ.erase v,
          |M v w| * (x v + (if 0 ≤ M v w then (1 : ℝ) else -1) * x w) ^ 2 =
        2 * ∑ v : W, (∑ w ∈ Finset.univ.erase v, |M v w|) * (x v) ^ 2 +
          2 * ∑ v : W, ∑ w ∈ Finset.univ.erase v, x v * (M v w * x w) := by
    simp_rw [hexpand, Finset.sum_add_distrib, hterm1, hswap, ← Finset.mul_sum]; ring
  have hquad : x ⬝ᵥ (M *ᵥ x) =
      ∑ v : W, (M v v * (x v) ^ 2 + ∑ w ∈ Finset.univ.erase v, x v * (M v w * x w)) := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]; ring
  rw [hsum_edges, hquad, Finset.sum_add_distrib]
  simp_rw [sub_mul, Finset.sum_sub_distrib]; ring

/-- Every `IsSymmDiagDominant` real matrix is positive semidefinite. -/
theorem IsSymmDiagDominant.posSemidef {W : Type*} [Fintype W] [DecidableEq W]
    {M : Matrix W W ℝ} (hM : IsSymmDiagDominant M) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hM.1) fun x ↦ ?_
  rw [star_trivial, IsSymmDiagDominant.dotProduct_mulVec_eq hM x]
  exact add_nonneg (Finset.sum_nonneg fun v _ ↦
    mul_nonneg (IsSymmDiagDominant.diag_excess_nonneg hM v) (sq_nonneg (x v)))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))

/-- **Exact preservation of vertex diagonal excess**: for `1 ≤ δ`, the diagonal excess of
`correctedLocalMatrix A part δ i` at every `u ∈ localFinset A part δ i` equals the global diagonal
excess of `A` at `u.1`. -/
theorem correctedLocalMatrix_diag_excess_eq {ι V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {part : ι → Finset V} {δ : ℕ} {i : ι} (hδ : 1 ≤ δ)
    (u : ↥(localFinset A part δ i)) :
    correctedLocalMatrix A part δ i u u -
        ∑ w ∈ Finset.univ.erase u, |correctedLocalMatrix A part δ i u w| =
      A u.1 u.1 - ∑ l ∈ Finset.univ.erase u.1, |A u.1 l| := by
  rw [correctedLocalMatrix_apply_self, boundaryRowSumVec_eq_sum_of_one_le hδ u]
  have hloc_off : ∑ w ∈ Finset.univ.erase u, |correctedLocalMatrix A part δ i u w| =
      ∑ l ∈ (localFinset A part δ i).erase u.1, |A u.1 l| := by
    have hcongr : ∑ w ∈ Finset.univ.erase u, |correctedLocalMatrix A part δ i u w| =
        ∑ w ∈ Finset.univ.erase u, |A u.1 w.1| :=
      Finset.sum_congr rfl fun w hw ↦ by
        rw [correctedLocalMatrix_apply_of_ne A part δ i (Finset.ne_of_mem_erase hw).symm]
    have hite : (∑ w : ↥(localFinset A part δ i), if w ≠ u then |A u.1 w.1| else 0) =
        ∑ w : ↥(localFinset A part δ i), if w.1 ≠ u.1 then |A u.1 w.1| else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ if_congr Subtype.ext_iff.not rfl rfl
    rw [hcongr, sum_erase_univ_eq_ite, hite, Finset.sum_coe_sort (localFinset A part δ i)
      (fun l ↦ if l ≠ u.1 then |A u.1 l| else 0), ← Finset.sum_filter]
    congr 1; ext l; simp [Finset.mem_erase, and_comm]
  rw [hloc_off, sub_sub]; congr 1
  have hdisj : Disjoint (complFinset A part δ i) ((localFinset A part δ i).erase u.1) :=
    (disjoint_localFinset_complFinset A part δ i).symm.mono_right (Finset.erase_subset _ _)
  rw [← Finset.sum_union hdisj]; congr 1; ext l
  simp only [Finset.mem_union, mem_complFinset, Finset.mem_erase, Finset.mem_univ, and_true]
  by_cases hl : l ∈ localFinset A part δ i
  · simp [hl]
  · exact ⟨fun _ hlu ↦ hl (hlu ▸ u.2), fun _ ↦ Or.inl hl⟩

/-- For `1 ≤ δ`, `IsSymmDiagDominant A` implies `IsSymmDiagDominant (correctedLocalMatrix ...)`. -/
theorem IsSymmDiagDominant.correctedLocalMatrix {ι V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsSymmDiagDominant A) {part : ι → Finset V} {δ : ℕ} (hδ : 1 ≤ δ)
    (i : ι) : IsSymmDiagDominant (correctedLocalMatrix A part δ i) :=
  ⟨isSymm_correctedLocalMatrix hA.1 part δ i, fun u ↦ by
    linarith [correctedLocalMatrix_diag_excess_eq (part := part) hδ u,
      IsSymmDiagDominant.diag_excess_nonneg hA u.1]⟩

/-- Positive semidefiniteness of `correctedLocalMatrix A part δ i` when `IsSymmDiagDominant A`
and `1 ≤ δ`. -/
theorem posSemidef_correctedLocalMatrix {ι V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsSymmDiagDominant A) {part : ι → Finset V} {δ : ℕ} (hδ : 1 ≤ δ)
    (i : ι) : (correctedLocalMatrix A part δ i).PosSemidef :=
  (IsSymmDiagDominant.correctedLocalMatrix hA hδ i).posSemidef

/-- **$k_m$-overlap energy bound for $\tilde{A}_i$**: for `IsSymmDiagDominant A` and `1 ≤ δ`,
$\sum_{i} (R_i u)^\top \tilde{A}_i (R_i u) \le k_m \, u^\top A u$ for every global vector `u`. -/
theorem sum_correctedLocalMatrix_dotProduct_le_maxCoverMult {ι V : Type*} [Fintype ι]
    [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : IsSymmDiagDominant A)
    {part : ι → Finset V} {δ : ℕ} (hδ : 1 ≤ δ) (u : V → ℝ) :
    ∑ i : ι, (restrictMat (localFinset A part δ i) *ᵥ u) ⬝ᵥ
        (correctedLocalMatrix A part δ i *ᵥ (restrictMat (localFinset A part δ i) *ᵥ u)) ≤
      (maxCoverMult (localFinset A part δ) : ℝ) * (u ⬝ᵥ (A *ᵥ u)) := by
  let r : V → ℝ := fun v ↦ A v v - ∑ l ∈ Finset.univ.erase v, |A v l|
  let e : V → V → ℝ := fun v w ↦
    |A v w| * (u v + (if 0 ≤ A v w then (1 : ℝ) else -1) * u w) ^ 2
  let g : V → ℝ := fun v ↦ r v * (u v) ^ 2 + (1 / 2 : ℝ) * ∑ w ∈ Finset.univ.erase v, e v w
  have hg_nonneg : ∀ v : V, 0 ≤ g v := fun v ↦
    add_nonneg (mul_nonneg (IsSymmDiagDominant.diag_excess_nonneg hA v) (sq_nonneg (u v)))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  have hsum_g : ∑ v : V, g v = u ⬝ᵥ (A *ᵥ u) := by
    simp only [g, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (IsSymmDiagDominant.dotProduct_mulVec_eq hA u).symm
  have hloc_le : ∀ i : ι,
      (restrictMat (localFinset A part δ i) *ᵥ u) ⬝ᵥ
          (correctedLocalMatrix A part δ i *ᵥ (restrictMat (localFinset A part δ i) *ᵥ u)) ≤
        ∑ v ∈ localFinset A part δ i, g v := fun i ↦ by
    let S := localFinset A part δ i
    rw [IsSymmDiagDominant.dotProduct_mulVec_eq
      (IsSymmDiagDominant.correctedLocalMatrix (part := part) hA hδ i)]
    have hvtx : ∑ x : ↥S,
        (correctedLocalMatrix A part δ i x x -
            ∑ y ∈ Finset.univ.erase x, |correctedLocalMatrix A part δ i x y|) *
          ((restrictMat S *ᵥ u) x) ^ 2 = ∑ v ∈ S, r v * (u v) ^ 2 := by
      have hc : ∀ x : ↥S,
          (correctedLocalMatrix A part δ i x x -
              ∑ y ∈ Finset.univ.erase x, |correctedLocalMatrix A part δ i x y|) *
            ((restrictMat S *ᵥ u) x) ^ 2 = r x.1 * (u x.1) ^ 2 := fun x ↦ by
        rw [correctedLocalMatrix_diag_excess_eq hδ x, restrictMat_mulVec]
      simp_rw [hc]; exact Finset.sum_coe_sort S (fun v ↦ r v * (u v) ^ 2)
    have hedge : ∑ x : ↥S, ∑ y ∈ Finset.univ.erase x,
        |correctedLocalMatrix A part δ i x y| *
          ((restrictMat S *ᵥ u) x +
            (if 0 ≤ correctedLocalMatrix A part δ i x y then (1 : ℝ) else -1) *
              (restrictMat S *ᵥ u) y) ^ 2 ≤
        ∑ v ∈ S, ∑ w ∈ Finset.univ.erase v, e v w := by
      have hx_le : ∀ x : ↥S,
          ∑ y ∈ Finset.univ.erase x,
              |correctedLocalMatrix A part δ i x y| *
                ((restrictMat S *ᵥ u) x +
                  (if 0 ≤ correctedLocalMatrix A part δ i x y then (1 : ℝ) else -1) *
                    (restrictMat S *ᵥ u) y) ^ 2 ≤
            ∑ w ∈ Finset.univ.erase x.1, e x.1 w := fun x ↦ by
        have hcongr : ∑ y ∈ Finset.univ.erase x,
            |correctedLocalMatrix A part δ i x y| *
              ((restrictMat S *ᵥ u) x +
                (if 0 ≤ correctedLocalMatrix A part δ i x y then (1 : ℝ) else -1) *
                  (restrictMat S *ᵥ u) y) ^ 2 =
            ∑ y ∈ Finset.univ.erase x, e x.1 y.1 :=
          Finset.sum_congr rfl fun y hy ↦ by
            rw [correctedLocalMatrix_apply_of_ne A part δ i (Finset.ne_of_mem_erase hy).symm,
              restrictMat_mulVec, restrictMat_mulVec]
        have hite : (∑ y : ↥S, if y ≠ x then e x.1 y.1 else 0) =
            ∑ y : ↥S, if y.1 ≠ x.1 then e x.1 y.1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ if_congr Subtype.ext_iff.not rfl rfl
        rw [hcongr, sum_erase_univ_eq_ite, hite, Finset.sum_coe_sort S
          (fun w ↦ if w ≠ x.1 then e x.1 w else 0), sum_erase_univ_eq_ite]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ ?_
        split_ifs
        · exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
        · exact le_rfl
      exact (Finset.sum_le_sum fun x _ ↦ hx_le x).trans_eq
        (Finset.sum_coe_sort S fun v ↦ ∑ w ∈ Finset.univ.erase v, e v w)
    have hsplit : ∑ v ∈ S, g v =
        ∑ v ∈ S, r v * (u v) ^ 2 + (1 / 2 : ℝ) * ∑ v ∈ S, ∑ w ∈ Finset.univ.erase v, e v w := by
      simp only [g, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hvtx, hsplit]; linarith
  calc ∑ i : ι, (restrictMat (localFinset A part δ i) *ᵥ u) ⬝ᵥ
          (correctedLocalMatrix A part δ i *ᵥ (restrictMat (localFinset A part δ i) *ᵥ u))
      ≤ ∑ i : ι, ∑ v ∈ localFinset A part δ i, g v := Finset.sum_le_sum fun i _ ↦ hloc_le i
    _ ≤ (maxCoverMult (localFinset A part δ) : ℝ) * ∑ v : V, g v :=
        sum_finset_le_maxCoverMult_mul (localFinset A part δ) hg_nonneg
    _ = (maxCoverMult (localFinset A part δ) : ℝ) * (u ⬝ᵥ (A *ᵥ u)) := by rw [hsum_g]

end LocalOperators

/-! ### 4. First-Level, Coarse-Level, and Two-Level Schwarz Preconditioners -/

section Preconditioners

/-- Global coarse restriction matrix $R_0 \in \mathbb{R}^{(\sum_i p_i) \times V}$ whose transpose
assembles $[R_1^\top D_1 Z_1 \cdots R_k^\top D_k Z_k]$. -/
def coarseRestriction {ι V : Type*} {m p : ι → Type*} [∀ i, Fintype (m i)]
    (R : ∀ i, Matrix (m i) V ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (Z : ∀ i, Matrix (m i) (p i) ℝ) : Matrix (Σ i, p i) V ℝ :=
  Matrix.of fun iv v ↦ ((R iv.1)ᵀ * D iv.1 * Z iv.1) v iv.2
/-- Definitional expansion of `coarseRestriction`. -/
theorem coarseRestriction_def {ι V : Type*} {m p : ι → Type*} [∀ i, Fintype (m i)]
    (R : ∀ i, Matrix (m i) V ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (Z : ∀ i, Matrix (m i) (p i) ℝ) :
    coarseRestriction R D Z = Matrix.of fun iv v ↦ ((R iv.1)ᵀ * D iv.1 * Z iv.1) v iv.2 := rfl
@[simp, grind =] theorem coarseRestriction_apply {ι V : Type*} {m p : ι → Type*}
    [∀ i, Fintype (m i)] (R : ∀ i, Matrix (m i) V ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (Z : ∀ i, Matrix (m i) (p i) ℝ) (i : ι) (r : p i) (v : V) :
    coarseRestriction R D Z ⟨i, r⟩ v = ((R i)ᵀ * D i * Z i) v r := rfl
/-- Action of `coarseRestriction R D Z` on a global vector `u : V → ℝ`. -/
theorem coarseRestriction_mulVec {ι V : Type*} [Fintype V] {m p : ι → Type*}
    [∀ i, Fintype (m i)] (R : ∀ i, Matrix (m i) V ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ)
    (Z : ∀ i, Matrix (m i) (p i) ℝ) (u : V → ℝ) (i : ι) (r : p i) :
    (coarseRestriction R D Z *ᵥ u) ⟨i, r⟩ = ((Z i)ᵀ *ᵥ ((D i)ᵀ *ᵥ (R i *ᵥ u))) r := by
  have htr : (((R i)ᵀ * D i * Z i)ᵀ *ᵥ u) r = ((Z i)ᵀ *ᵥ ((D i)ᵀ *ᵥ (R i *ᵥ u))) r := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← htr]; simp [Matrix.mulVec, dotProduct]
/-- Coarse prolongation formula `(coarseRestriction R D Z)ᵀ *ᵥ c =
∑ i, (R i)ᵀ *ᵥ (D i *ᵥ (Z i *ᵥ fun r ↦ c ⟨i, r⟩))`. -/
theorem transpose_coarseRestriction_mulVec {ι V : Type*} [Fintype ι] {m p : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, Fintype (p i)] (R : ∀ i, Matrix (m i) V ℝ)
    (D : ∀ i, Matrix (m i) (m i) ℝ) (Z : ∀ i, Matrix (m i) (p i) ℝ) (c : (Σ i, p i) → ℝ) :
    (coarseRestriction R D Z)ᵀ *ᵥ c =
      ∑ i : ι, (R i)ᵀ *ᵥ (D i *ᵥ (Z i *ᵥ fun r ↦ c ⟨i, r⟩)) := by
  ext v; rw [Finset.sum_apply]
  conv_lhs =>
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sigma,
      coarseRestriction_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (((R i)ᵀ * D i * Z i) *ᵥ fun r ↦ c ⟨i, r⟩) v = _
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Coarse-level additive Schwarz correction $M_2^{-1} = R_0^\top (R_0 A R_0^\top)^{-1} R_0$. -/
noncomputable def coarseSchwarzInv {P₀ V : Type*} [Fintype P₀] [DecidableEq P₀] [Fintype V]
    (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ) : Matrix V V ℝ := R_0ᵀ * (R_0 * A * R_0ᵀ)⁻¹ * R_0
/-- Definitional expansion of `coarseSchwarzInv`. -/
theorem coarseSchwarzInv_def {P₀ V : Type*} [Fintype P₀] [DecidableEq P₀] [Fintype V]
    (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ) :
    coarseSchwarzInv R_0 A = R_0ᵀ * (R_0 * A * R_0ᵀ)⁻¹ * R_0 := rfl
/-- `coarseSchwarzInv R_0 A` is symmetric for every `R_0` whenever `A` is symmetric. -/
theorem isSymm_coarseSchwarzInv {P₀ V : Type*} [Fintype P₀] [DecidableEq P₀] [Fintype V]
    (R_0 : Matrix P₀ V ℝ) {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (coarseSchwarzInv R_0 A).IsSymm := by
  have hgal : (R_0 * A * R_0ᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA.eq, Matrix.mul_assoc]
  rw [Matrix.IsSymm, coarseSchwarzInv_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hgal.eq,
    ← Matrix.mul_assoc R_0ᵀ]
/-- Positive semidefiniteness of `coarseSchwarzInv R_0 A` for SPD `A` and full-row-rank `R_0`. -/
theorem posSemidef_coarseSchwarzInv {P₀ V : Type*} [Fintype P₀] [DecidableEq P₀] [Fintype V]
    {R_0 : Matrix P₀ V ℝ} {A : Matrix V V ℝ} (hA : A.PosDef)
    (hR₀ : Function.Injective R_0ᵀ.mulVec) : (coarseSchwarzInv R_0 A).PosSemidef := by
  have hgal : (R_0 * A * R_0ᵀ).PosDef := Matrix.posDef_galerkinLocalMatrix hA hR₀
  rw [coarseSchwarzInv_def, show R_0ᵀ * (R_0 * A * R_0ᵀ)⁻¹ * R_0 =
    R_0ᵀ * (R_0 * A * R_0ᵀ)⁻¹ * R_0ᵀᴴ by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]]
  exact hgal.inv.posSemidef.mul_mul_conjTranspose_same R_0ᵀ

/-- First-level restricted additive Schwarz preconditioner inverse
$M_{1,\mathrm{RAS}}^{-1} = \sum_i R_i^\top D_i (R_i A R_i^\top)^{-1} R_i$. -/
noncomputable def firstLevelRASInv {ι V : Type*} [Fintype ι] [Fintype V] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    (D : ∀ i, Matrix (m i) (m i) ℝ) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  ∑ i, (R i)ᵀ * D i * (R i * A * (R i)ᵀ)⁻¹ * R i
/-- Definitional expansion of `firstLevelRASInv`. -/
theorem firstLevelRASInv_def {ι V : Type*} [Fintype ι] [Fintype V] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    (D : ∀ i, Matrix (m i) (m i) ℝ) (A : Matrix V V ℝ) :
    firstLevelRASInv R D A = ∑ i, (R i)ᵀ * D i * (R i * A * (R i)ᵀ)⁻¹ * R i := rfl

/-- Symmetric first-level additive Schwarz preconditioner inverse
$M_1^{-1} = \sum_i R_i^\top (R_i A R_i^\top)^{-1} R_i$. -/
noncomputable def firstLevelSchwarzInv {ι V : Type*} [Fintype ι] [Fintype V] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    (A : Matrix V V ℝ) : Matrix V V ℝ := ∑ i, (R i)ᵀ * (R i * A * (R i)ᵀ)⁻¹ * R i
/-- Definitional expansion of `firstLevelSchwarzInv`. -/
theorem firstLevelSchwarzInv_def {ι V : Type*} [Fintype ι] [Fintype V] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    (A : Matrix V V ℝ) :
    firstLevelSchwarzInv R A = ∑ i, (R i)ᵀ * (R i * A * (R i)ᵀ)⁻¹ * R i := rfl
/-- `firstLevelSchwarzInv` coincides with `Matrix.additiveSchwarzPrecondInv` for exact Galerkin
local operators. -/
theorem firstLevelSchwarzInv_eq_additiveSchwarzPrecondInv {ι V : Type*} [Fintype ι] [Fintype V]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    (A : Matrix V V ℝ) :
    firstLevelSchwarzInv R A =
      Matrix.additiveSchwarzPrecondInv R (fun i ↦ R i * A * (R i)ᵀ) := by
  rw [firstLevelSchwarzInv_def, Matrix.additiveSchwarzPrecondInv_def]
/-- With unit weights `D i = 1`, `firstLevelRASInv` reduces to `firstLevelSchwarzInv`. -/
@[simp, grind =] theorem firstLevelRASInv_one_eq {ι V : Type*} [Fintype ι] [Fintype V]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    (A : Matrix V V ℝ) : firstLevelRASInv R (fun _ ↦ 1) A = firstLevelSchwarzInv R A := by
  simp [firstLevelRASInv_def, firstLevelSchwarzInv_def]
/-- Symmetry of `firstLevelSchwarzInv R A` when `A` is symmetric. -/
theorem isSymm_firstLevelSchwarzInv {ι V : Type*} [Fintype ι] [Fintype V] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    {A : Matrix V V ℝ} (hA : A.IsSymm) : (firstLevelSchwarzInv R A).IsSymm := by
  rw [firstLevelSchwarzInv_eq_additiveSchwarzPrecondInv]
  refine Matrix.isSymm_additiveSchwarzPrecondInv fun i ↦ ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA.eq, Matrix.mul_assoc]

/-- Two-level restricted additive Schwarz preconditioner inverse
$M_{\mathrm{RAS},2}^{-1} = M_{1,\mathrm{RAS}}^{-1} + M_2^{-1}$. -/
noncomputable def twoLevelRASInv {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [DecidableEq P₀]
    [Fintype V] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : ∀ i, Matrix (m i) V ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ) (R_0 : Matrix P₀ V ℝ)
    (A : Matrix V V ℝ) : Matrix V V ℝ := firstLevelRASInv R D A + coarseSchwarzInv R_0 A
/-- Definitional expansion of `twoLevelRASInv`. -/
theorem twoLevelRASInv_def {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [DecidableEq P₀]
    [Fintype V] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : ∀ i, Matrix (m i) V ℝ) (D : ∀ i, Matrix (m i) (m i) ℝ) (R_0 : Matrix P₀ V ℝ)
    (A : Matrix V V ℝ) :
    twoLevelRASInv R D R_0 A = firstLevelRASInv R D A + coarseSchwarzInv R_0 A := rfl

/-- Symmetric two-level additive Schwarz preconditioner inverse
$M_{\mathrm{AMS}}^{-1} = M_1^{-1} + M_2^{-1}$. -/
noncomputable def twoLevelSchwarzInv {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [DecidableEq P₀]
    [Fintype V] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : ∀ i, Matrix (m i) V ℝ) (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  firstLevelSchwarzInv R A + coarseSchwarzInv R_0 A
/-- Definitional expansion of `twoLevelSchwarzInv`. -/
theorem twoLevelSchwarzInv_def {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [DecidableEq P₀]
    [Fintype V] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : ∀ i, Matrix (m i) V ℝ) (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ) :
    twoLevelSchwarzInv R R_0 A = firstLevelSchwarzInv R A + coarseSchwarzInv R_0 A := rfl
/-- `twoLevelSchwarzInv R R_0 A` is symmetric for every `R` and `R_0` whenever `A` is symmetric. -/
theorem isSymm_twoLevelSchwarzInv {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [DecidableEq P₀]
    [Fintype V] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : ∀ i, Matrix (m i) V ℝ) (R_0 : Matrix P₀ V ℝ) {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (twoLevelSchwarzInv R R_0 A).IsSymm :=
  (isSymm_firstLevelSchwarzInv R hA).add (isSymm_coarseSchwarzInv R_0 hA)

/-- Two-level subspace index family over `Option ι` (`none ↦ P₀`, `some i ↦ m i`). -/
def TwoLevelIdx.{u, v} {ι : Type v} (P₀ : Type u) (m : ι → Type u) : Option ι → Type u
  | none => P₀
  | some i => m i

instance instFintypeTwoLevelIdx.{u, v} {ι : Type v} {P₀ : Type u} {m : ι → Type u} [Fintype P₀]
    [∀ i, Fintype (m i)] (k : Option ι) : Fintype (TwoLevelIdx P₀ m k) :=
  match k with
  | none => inferInstanceAs (Fintype P₀)
  | some i => inferInstanceAs (Fintype (m i))

instance instDecidableEqTwoLevelIdx.{u, v} {ι : Type v} {P₀ : Type u} {m : ι → Type u}
    [DecidableEq P₀] [∀ i, DecidableEq (m i)] (k : Option ι) :
    DecidableEq (TwoLevelIdx P₀ m k) :=
  match k with
  | none => inferInstanceAs (DecidableEq P₀)
  | some i => inferInstanceAs (DecidableEq (m i))

/-- Combined `Option ι`-indexed restriction family sending `none` to `R_0` and `some i` to `R i`. -/
def twoLevelRestrict.{u, v, w} {ι : Type v} {P₀ : Type u} {V : Type w} {m : ι → Type u}
    (R : ∀ i, Matrix (m i) V ℝ) (R_0 : Matrix P₀ V ℝ) :
    ∀ k : Option ι, Matrix (TwoLevelIdx P₀ m k) V ℝ
  | none => R_0
  | some i => R i
@[simp, grind =] theorem twoLevelRestrict_none.{u, v, w} {ι : Type v} {P₀ : Type u} {V : Type w}
    {m : ι → Type u} (R : ∀ i, Matrix (m i) V ℝ) (R_0 : Matrix P₀ V ℝ) :
    twoLevelRestrict R R_0 none = R_0 := rfl
@[simp, grind =] theorem twoLevelRestrict_some.{u, v, w} {ι : Type v} {P₀ : Type u} {V : Type w}
    {m : ι → Type u} (R : ∀ i, Matrix (m i) V ℝ) (R_0 : Matrix P₀ V ℝ) (i : ι) :
    twoLevelRestrict R R_0 (some i) = R i := rfl

/-- **Bridge to `Matrix.additiveSchwarzPrecondInv` over `Option ι`**: `twoLevelSchwarzInv R R_0 A`
is the exact Galerkin `Matrix.additiveSchwarzPrecondInv` for `twoLevelRestrict R R_0`. -/
theorem twoLevelSchwarzInv_eq_additiveSchwarzPrecondInv.{u, v, w} {ι : Type v} {P₀ : Type u}
    {V : Type w} [Fintype ι] [Fintype P₀] [DecidableEq P₀] [Fintype V] {m : ι → Type u}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ) :
    twoLevelSchwarzInv R R_0 A =
      Matrix.additiveSchwarzPrecondInv (twoLevelRestrict R R_0)
        (fun k ↦ twoLevelRestrict R R_0 k * A * (twoLevelRestrict R R_0 k)ᵀ) := by
  rw [Matrix.additiveSchwarzPrecondInv_def, Fintype.sum_option, twoLevelSchwarzInv_def,
    firstLevelSchwarzInv_def, coarseSchwarzInv_def, add_comm]
  rfl
/-- Bridge identifying `twoLevelSchwarzInv R R_0 A * A` with `Matrix.additiveSchwarzMatrix` over
`Option ι`. -/
theorem twoLevelSchwarzInv_mul_eq_additiveSchwarzMatrix.{u, v, w} {ι : Type v} {P₀ : Type u}
    {V : Type w} [Fintype ι] [Fintype P₀] [DecidableEq P₀] [Fintype V] {m : ι → Type u}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ) :
    twoLevelSchwarzInv R R_0 A * A =
      Matrix.additiveSchwarzMatrix (twoLevelRestrict R R_0)
        (fun k ↦ twoLevelRestrict R R_0 k * A * (twoLevelRestrict R R_0 k)ᵀ) A := by
  rw [Matrix.additiveSchwarzMatrix_def, twoLevelSchwarzInv_eq_additiveSchwarzPrecondInv]

/-- Positive definiteness of `firstLevelSchwarzInv` for covering `Finset` restrictions and SPD
`A`. -/
theorem posDef_firstLevelSchwarzInv_restrictMat {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] {V_loc : ι → Finset V} (hcov : ∀ v : V, ∃ i : ι, v ∈ V_loc i)
    {A : Matrix V V ℝ} (hA : A.PosDef) :
    (firstLevelSchwarzInv (fun i ↦ restrictMat (V_loc i)) A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_firstLevelSchwarzInv _ hA.isHermitian.isSymm))
    fun x hx ↦ ?_
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx
  obtain ⟨i₀, hi₀⟩ := hcov v₀
  let q : ι → ℝ := fun i ↦
    (restrictMat (V_loc i) *ᵥ x) ⬝ᵥ
      ((localMatrix A (V_loc i))⁻¹ *ᵥ (restrictMat (V_loc i) *ᵥ x))
  have hterm : ∀ i : ι,
      x ⬝ᵥ (((restrictMat (V_loc i))ᵀ *
          (restrictMat (V_loc i) * A * (restrictMat (V_loc i))ᵀ)⁻¹ *
          restrictMat (V_loc i)) *ᵥ x) = q i := fun i ↦ by
    dsimp only [q]
    rw [← localMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_comm, dotProduct_mulVec_left, Matrix.transpose_transpose, dotProduct_comm]
  have hsum : star x ⬝ᵥ (firstLevelSchwarzInv (fun i ↦ restrictMat (V_loc i)) A *ᵥ x) =
      ∑ i : ι, q i := by
    simp only [star_trivial, firstLevelSchwarzInv_def, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum]
  have hy₀ : restrictMat (V_loc i₀) *ᵥ x ≠ 0 := fun h0 ↦
    hv₀ (by simpa [restrictMat_mulVec] using congr_fun h0 ⟨v₀, hi₀⟩)
  have hpos₀ : 0 < q i₀ := by
    simpa only [q, star_trivial] using
      (posDef_localMatrix hA (V_loc i₀)).inv.dotProduct_mulVec_pos hy₀
  refine lt_of_lt_of_le hpos₀ (Finset.single_le_sum (f := q) (fun i _ ↦ ?_) (Finset.mem_univ i₀))
  simpa only [q, star_trivial] using
    (posDef_localMatrix hA (V_loc i)).inv.posSemidef.dotProduct_mulVec_nonneg _
/-- Positive definiteness of `twoLevelSchwarzInv` for covering `Finset` restrictions, full-row-rank
coarse restriction `R_0`, and SPD `A`. -/
theorem posDef_twoLevelSchwarzInv_restrictMat {ι P₀ V : Type*} [Fintype ι] [Fintype P₀]
    [DecidableEq P₀] [Fintype V] [DecidableEq V] {V_loc : ι → Finset V}
    (hcov : ∀ v : V, ∃ i : ι, v ∈ V_loc i) {R_0 : Matrix P₀ V ℝ}
    (hR₀ : Function.Injective R_0ᵀ.mulVec) {A : Matrix V V ℝ} (hA : A.PosDef) :
    (twoLevelSchwarzInv (fun i ↦ restrictMat (V_loc i)) R_0 A).PosDef :=
  (posDef_firstLevelSchwarzInv_restrictMat hcov hA).add_posSemidef
    (posSemidef_coarseSchwarzInv hA hR₀)

end Preconditioners

/-! ### 5. Four-Cell 1D Darcy System and First-Level Symmetry Comparison -/

section Darcy1DCounterexample

/-- Four-cell 1D two-point flux approximation (TPFA) Darcy stiffness matrix
$\mathrm{tridiag}(-1, 2, -1) \in \mathbb{R}^{4 \times 4}$ with homogeneous Dirichlet endpoints. -/
def darcy1DFin4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1
    else 0
/-- Two-subdomain partition of `Fin 4` into `{0, 1}` and `{2, 3}`. -/
def darcy1DPart : Fin 2 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {2, 3}
/-- Symmetry and diagonal dominance of `darcy1DFin4`. -/
theorem isSymmDiagDominant_darcy1DFin4 : IsSymmDiagDominant darcy1DFin4 := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [darcy1DFin4]
  · rw [sum_erase_univ_eq_ite]
    fin_cases v <;> simp [darcy1DFin4, Fin.sum_univ_four] <;> norm_num
/-- Positive definiteness of `darcy1DFin4`. -/
theorem posDef_darcy1DFin4 : darcy1DFin4.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr isSymmDiagDominant_darcy1DFin4.1) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (darcy1DFin4 *ᵥ x) =
      (x 0) ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 3) ^ 2 + (x 3) ^ 2 := by
    simp [darcy1DFin4, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
  rw [hquad]
  have hnonneg : 0 ≤ (x 0) ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 +
      (x 2 - x 3) ^ 2 + (x 3) ^ 2 := by positivity
  refine lt_of_le_of_ne hnonneg fun h0 ↦ hx ?_
  have s0 := sq_nonneg (x 0); have s1 := sq_nonneg (x 0 - x 1)
  have s2 := sq_nonneg (x 1 - x 2); have s3 := sq_nonneg (x 2 - x 3); have s4 := sq_nonneg (x 3)
  have hx0 : x 0 = 0 := by nlinarith
  have hx1 : x 1 = 0 := by nlinarith
  have hx2 : x 2 = 0 := by nlinarith
  have hx3 : x 3 = 0 := by nlinarith
  ext i; fin_cases i <;> assumption
/-- `darcy1DPart` is a disjoint vertex partition of `Fin 4`. -/
theorem isVertexPartition_darcy1DPart : IsVertexPartition darcy1DPart := by
  refine ⟨fun i j hij ↦ ?_, fun v ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  · fin_cases v
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
/-- For `δ = 1`, the halo of subdomain `0` (`{0, 1}`) in `darcy1DFin4` is `{2}`. -/
theorem haloFinset_darcy1DFin4_zero : haloFinset darcy1DFin4 darcy1DPart 1 0 = {2} := by
  ext v; rw [mem_haloFinset_one]; fin_cases v <;> simp [darcy1DPart, darcy1DFin4]
/-- For `δ = 1`, the halo of subdomain `1` (`{2, 3}`) in `darcy1DFin4` is `{1}`. -/
theorem haloFinset_darcy1DFin4_one : haloFinset darcy1DFin4 darcy1DPart 1 1 = {1} := by
  ext v; rw [mem_haloFinset_one]; fin_cases v <;> simp [darcy1DPart, darcy1DFin4]
/-- For `δ = 1`, the overlapping local set of subdomain `0` is `{0, 1, 2}`. -/
theorem localFinset_darcy1DFin4_zero : localFinset darcy1DFin4 darcy1DPart 1 0 = {0, 1, 2} := by
  rw [localFinset_def, haloFinset_darcy1DFin4_zero]; decide
/-- For `δ = 1`, the overlapping local set of subdomain `1` is `{1, 2, 3}`. -/
theorem localFinset_darcy1DFin4_one : localFinset darcy1DFin4 darcy1DPart 1 1 = {1, 2, 3} := by
  rw [localFinset_def, haloFinset_darcy1DFin4_one]; decide

private lemma coverMult_darcy1DFin4_zero :
    coverMult (localFinset darcy1DFin4 darcy1DPart 1) 0 = 1 := by
  have hflt : Finset.univ.filter
      (fun i : Fin 2 ↦ (0 : Fin 4) ∈ localFinset darcy1DFin4 darcy1DPart 1 i) = {0} := by
    ext ⟨n, hn⟩; rw [Finset.mem_filter]; interval_cases n
    · change (0 : Fin 2) ∈ Finset.univ ∧ (0 : Fin 4) ∈ localFinset darcy1DFin4 darcy1DPart 1 0 ↔ _
      rw [localFinset_darcy1DFin4_zero]; decide +revert
    · change (1 : Fin 2) ∈ Finset.univ ∧ (0 : Fin 4) ∈ localFinset darcy1DFin4 darcy1DPart 1 1 ↔ _
      rw [localFinset_darcy1DFin4_one]; decide +revert
  rw [coverMult_def, hflt]; rfl

private lemma coverMult_darcy1DFin4_one :
    coverMult (localFinset darcy1DFin4 darcy1DPart 1) 1 = 2 := by
  have hflt : Finset.univ.filter
      (fun i : Fin 2 ↦ (1 : Fin 4) ∈ localFinset darcy1DFin4 darcy1DPart 1 i) = {0, 1} := by
    ext ⟨n, hn⟩; rw [Finset.mem_filter]; interval_cases n
    · change (0 : Fin 2) ∈ Finset.univ ∧ (1 : Fin 4) ∈ localFinset darcy1DFin4 darcy1DPart 1 0 ↔ _
      rw [localFinset_darcy1DFin4_zero]; decide +revert
    · change (1 : Fin 2) ∈ Finset.univ ∧ (1 : Fin 4) ∈ localFinset darcy1DFin4 darcy1DPart 1 1 ↔ _
      rw [localFinset_darcy1DFin4_one]; decide +revert
  rw [coverMult_def, hflt]; decide

private noncomputable def invVal0Darcy1D : ℕ → ℕ → ℝ
  | 0, 0 => 3 / 4 | 0, 1 => 1 / 2 | 0, 2 => 1 / 4
  | 1, 0 => 1 / 2 | 1, 1 => 1     | 1, 2 => 1 / 2
  | 2, 0 => 1 / 4 | 2, 1 => 1 / 2 | 2, 2 => 3 / 4
  | _, _ => 0

private noncomputable def invLocal0Darcy1D :
    Matrix ↥(localFinset darcy1DFin4 darcy1DPart 1 0)
      ↥(localFinset darcy1DFin4 darcy1DPart 1 0) ℝ :=
  Matrix.of fun u w ↦ invVal0Darcy1D (u.1 : ℕ) (w.1 : ℕ)

private lemma localMatrix_darcy1DFin4_zero_inv :
    (localMatrix darcy1DFin4 (localFinset darcy1DFin4 darcy1DPart 1 0))⁻¹ = invLocal0Darcy1D := by
  refine Matrix.inv_eq_right_inv ?_
  have hsum3 : ∀ f : Fin 4 → ℝ, ∑ z ∈ ({0, 1, 2} : Finset (Fin 4)), f z = f 0 + f 1 + f 2 :=
    fun f ↦ by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        add_assoc]
  ext ⟨⟨nu, hnu⟩, hu⟩ ⟨⟨nw, hnw⟩, hw⟩
  have hu' : (⟨nu, hnu⟩ : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) :=
    localFinset_darcy1DFin4_zero ▸ hu
  have hw' : (⟨nw, hnw⟩ : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) :=
    localFinset_darcy1DFin4_zero ▸ hw
  have hnot3 : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) := by decide
  have hnu3 : nu < 3 := by
    by_contra! hge; have h3 : nu = 3 := by omega
    subst h3; exact hnot3 hu'
  have hnw3 : nw < 3 := by
    by_contra! hge; have h3 : nw = 3 := by omega
    subst h3; exact hnot3 hw'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [localMatrix_apply, invLocal0Darcy1D, Matrix.of_apply, Subtype.mk.injEq, Fin.mk.injEq]
  rw [Finset.sum_coe_sort (localFinset darcy1DFin4 darcy1DPart 1 0)
    (fun z ↦ darcy1DFin4 ⟨nu, hnu⟩ z * invVal0Darcy1D (z : ℕ) nw),
    localFinset_darcy1DFin4_zero, hsum3]
  interval_cases nu <;> interval_cases nw <;>
    norm_num [darcy1DFin4, invVal0Darcy1D]

/-- On `darcy1DFin4` with the 2-subdomain partition and `δ = 1`, adding **any** symmetric matrix
`M₂` to `firstLevelRASInv` yields a non-symmetric matrix (since entry `(0, 1)` increases by `1/2`
while entry `(1, 0)` increases by `1/4`). -/
theorem not_isSymm_firstLevelRASInv_add_of_isSymm_darcy1DFin4
    {M₂ : Matrix (Fin 4) (Fin 4) ℝ} (hM₂ : M₂.IsSymm) :
    let V_loc := localFinset darcy1DFin4 darcy1DPart 1
    ¬ (firstLevelRASInv (fun i ↦ restrictMat (V_loc i)) (pouDiag V_loc) darcy1DFin4 +
        M₂).IsSymm := by
  intro V_loc hsym
  let M₁ := firstLevelRASInv (fun i ↦ restrictMat (V_loc i)) (pouDiag V_loc) darcy1DFin4
  have hentry : ∀ (i : Fin 2) (a b : Fin 4),
      ((restrictMat (V_loc i))ᵀ * pouDiag V_loc i *
          (restrictMat (V_loc i) * darcy1DFin4 * (restrictMat (V_loc i))ᵀ)⁻¹ *
          restrictMat (V_loc i)) a b =
        if ha : a ∈ V_loc i then
          if hb : b ∈ V_loc i then
            (coverMult V_loc a : ℝ)⁻¹ *
              (localMatrix darcy1DFin4 (V_loc i))⁻¹ ⟨a, ha⟩ ⟨b, hb⟩
          else 0
        else 0 := fun i a b ↦ by
    rw [← localMatrix_def, Matrix.mul_assoc (restrictMat (V_loc i))ᵀ, Matrix.mul_apply]
    simp only [restrictMat_apply, mul_ite, mul_one, mul_zero]
    split_ifs with ha hb
    · rw [Finset.sum_eq_single_of_mem (⟨b, hb⟩ : ↥(V_loc i)) (Finset.mem_univ _)
        (fun z _ hz ↦ by split_ifs with hzb <;> [exact absurd (Subtype.ext hzb) hz; rfl])]
      simp only [↓reduceIte]
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, restrictMat_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single_of_mem (⟨a, ha⟩ : ↥(V_loc i)) (Finset.mem_univ _)
        (fun z _ hz ↦ by split_ifs with hza <;> [exact absurd (Subtype.ext hza) hz; rfl])]
      simp only [↓reduceIte, pouDiag_def, Matrix.diagonal_mul]
    · refine Finset.sum_eq_zero fun z _ ↦ ?_
      split_ifs with hzb
      · exact absurd (hzb ▸ z.2) hb
      · rfl
    · refine Finset.sum_eq_zero fun z _ ↦ ?_
      split_ifs with hzb
      · rw [Matrix.mul_apply]
        simp only [Matrix.transpose_apply, restrictMat_apply, ite_mul, one_mul, zero_mul]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        split_ifs with hwa
        · exact absurd (hwa ▸ w.2) ha
        · rfl
      · rfl
  have h0_in0 : (0 : Fin 4) ∈ V_loc 0 := by
    change (0 : Fin 4) ∈ localFinset darcy1DFin4 darcy1DPart 1 0
    rw [localFinset_darcy1DFin4_zero]; decide
  have h1_in0 : (1 : Fin 4) ∈ V_loc 0 := by
    change (1 : Fin 4) ∈ localFinset darcy1DFin4 darcy1DPart 1 0
    rw [localFinset_darcy1DFin4_zero]; decide
  have h0_notin1 : (0 : Fin 4) ∉ V_loc 1 := by
    change (0 : Fin 4) ∉ localFinset darcy1DFin4 darcy1DPart 1 1
    rw [localFinset_darcy1DFin4_one]; decide
  have h1_in1 : (1 : Fin 4) ∈ V_loc 1 := by
    change (1 : Fin 4) ∈ localFinset darcy1DFin4 darcy1DPart 1 1
    rw [localFinset_darcy1DFin4_one]; decide
  have hM₁_exp : ∀ a b : Fin 4, M₁ a b =
      ((restrictMat (V_loc 0))ᵀ * pouDiag V_loc 0 *
          (restrictMat (V_loc 0) * darcy1DFin4 * (restrictMat (V_loc 0))ᵀ)⁻¹ *
          restrictMat (V_loc 0)) a b +
      ((restrictMat (V_loc 1))ᵀ * pouDiag V_loc 1 *
          (restrictMat (V_loc 1) * darcy1DFin4 * (restrictMat (V_loc 1))ᵀ)⁻¹ *
          restrictMat (V_loc 1)) a b := fun a b ↦ by
    change (firstLevelRASInv (fun i ↦ restrictMat (V_loc i)) (pouDiag V_loc) darcy1DFin4) a b = _
    rw [firstLevelRASInv_def, Fin.sum_univ_two, Matrix.add_apply]
  have hM₁_01 : M₁ 0 1 = 1 / 2 := by
    rw [hM₁_exp 0 1, hentry 0 0 1, hentry 1 0 1]
    simp only [h0_in0, h1_in0, h0_notin1, ↓reduceDIte, add_zero]
    change (coverMult (localFinset darcy1DFin4 darcy1DPart 1) 0 : ℝ)⁻¹ *
      (localMatrix darcy1DFin4 (localFinset darcy1DFin4 darcy1DPart 1 0))⁻¹
        ⟨0, h0_in0⟩ ⟨1, h1_in0⟩ = 1 / 2
    rw [coverMult_darcy1DFin4_zero, localMatrix_darcy1DFin4_zero_inv]
    simp [invLocal0Darcy1D, invVal0Darcy1D]
  have hM₁_10 : M₁ 1 0 = 1 / 4 := by
    rw [hM₁_exp 1 0, hentry 0 1 0, hentry 1 1 0]
    simp only [h0_in0, h1_in0, h1_in1, h0_notin1, ↓reduceDIte, add_zero]
    change (coverMult (localFinset darcy1DFin4 darcy1DPart 1) 1 : ℝ)⁻¹ *
      (localMatrix darcy1DFin4 (localFinset darcy1DFin4 darcy1DPart 1 0))⁻¹
        ⟨1, h1_in0⟩ ⟨0, h0_in0⟩ = 1 / 4
    rw [coverMult_darcy1DFin4_one, localMatrix_darcy1DFin4_zero_inv]
    simp [invLocal0Darcy1D, invVal0Darcy1D]; norm_num
  have hsym01 : (M₁ + M₂) 1 0 = (M₁ + M₂) 0 1 := congr_fun (congr_fun hsym.eq 0) 1
  have hM₂_01 : M₂ 1 0 = M₂ 0 1 := congr_fun (congr_fun hM₂.eq 0) 1
  simp only [Matrix.add_apply] at hsym01; linarith

/-- For **every** coarse restriction matrix `R_0`, `twoLevelRASInv` on `darcy1DFin4` (`δ = 1`) is
not symmetric. -/
theorem not_isSymm_twoLevelRASInv_darcy1DFin4 {P₀ : Type*} [Fintype P₀] [DecidableEq P₀]
    (R_0 : Matrix P₀ (Fin 4) ℝ) :
    let V_loc := localFinset darcy1DFin4 darcy1DPart 1
    ¬ (twoLevelRASInv (fun i ↦ restrictMat (V_loc i)) (pouDiag V_loc) R_0
        darcy1DFin4).IsSymm :=
  not_isSymm_firstLevelRASInv_add_of_isSymm_darcy1DFin4
    (isSymm_coarseSchwarzInv R_0 isSymmDiagDominant_darcy1DFin4.1)

/-- By contrast, `twoLevelSchwarzInv` on `darcy1DFin4` (`δ = 1`) is symmetric for **every** coarse
restriction matrix `R_0`. -/
theorem isSymm_twoLevelSchwarzInv_darcy1DFin4 {P₀ : Type*} [Fintype P₀] [DecidableEq P₀]
    (R_0 : Matrix P₀ (Fin 4) ℝ) :
    let V_loc := localFinset darcy1DFin4 darcy1DPart 1
    (twoLevelSchwarzInv (fun i ↦ restrictMat (V_loc i)) R_0 darcy1DFin4).IsSymm :=
  isSymm_twoLevelSchwarzInv _ R_0 isSymmDiagDominant_darcy1DFin4.1

end Darcy1DCounterexample

end Papers.arxiv_2603_26149
