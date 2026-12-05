module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udit Raj, Sudeepto Bhattacharya, Prince
   Kanhya, "Nearest Graph Laplacians with Prescribed Connected Components: A Convex Framework
   for Network Reconstruction", arXiv:2608.18128, https://arxiv.org/abs/2608.18128v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2608_18128.Defs

/-!
# Block Indicator Matrices, Partitioned Laplacians, and Centering Projectors

Partition algebra, nullspace-indicator lower bounds, principal-block decompositions, centering
projectors, and orthonormal disagreement-basis equivalences for `arXiv:2608.18128`
(`arXiv:2608.18128v1`):

1. **Block-indicator matrices and the at-least-$k$ component theorem**:
   `blockIndicatorMatrix` $U = [u_1, \dots, u_k]$, partition resolution of $\mathbf{1}$, linear
   independence of block indicators, automatic zero row sums from $M U = 0$, inclusion
   $\mathrm{span}\{u_1, \dots, u_k\} \subseteq \ker(M)$, nullity bound $\dim\ker(M) \ge k$, and
   connected-component lower bound.
2. **Principal submatrices, block assembly, and cross-block vanishing**:
   `principalBlock` $M_j = M[C_j, C_j]$, disjoint-union equivalence `partitionSigmaEquiv`,
   block-diagonal assembly `assembleBlocks` compatible with `Matrix.blockDiagonal'`, vanishing of
   cross-block entries for matrices with nonpositive off-diagonals satisfying $M U = 0$, and
   induced weighted Laplacian structure on each principal block.
3. **Centering projectors and reduced disagreement-basis LMIs**:
   Loewner-order characterizations of $M_j \succeq \varepsilon P_j$ via
   `Matrix.consensusProjMatrix`, orthogonal-complement coercivity, kernel and algebraic-connectivity
   consequences, equivalence between two-condition orthonormal bases of $\mathbf{1}^\perp$ and
   `Matrix.IsDisagreementBasis`, and exact equivalence with the reduced LMI
   $Q_j^\top M_j Q_j \succeq \varepsilon I$.

## Main declarations

* **Block indicators & nullspace lower bounds**: `blockIndicatorMatrix`,
  `sum_blockIndicatorVec_eq_one`, `blockIndicatorMatrix_mulVec_one`,
  `mul_blockIndicatorMatrix_eq_zero_iff`,
  `mulVec_one_eq_zero_of_mul_blockIndicatorMatrix_eq_zero`,
  `isWeightedGraphLaplacian_of_mul_blockIndicatorMatrix_eq_zero`,
  `linearIndependent_blockIndicatorVec`, `finrank_span_blockIndicatorVec`,
  `span_blockIndicatorVec_le_ker`, `card_le_finrank_ker_of_mul_blockIndicatorMatrix_eq_zero`,
  `card_le_ncard_connectedComponent_of_mul_blockIndicatorMatrix_eq_zero`,
  `card_le_card_connectedComponent_of_mul_blockIndicatorMatrix_eq_zero`.
* **Principal blocks & block assembly**: `principalBlock`, `partitionSigmaEquiv`,
  `assembleBlocks`, `submatrix_partitionSigmaEquiv_assembleBlocks`,
  `apply_eq_zero_of_mem_of_notMem`, `eq_assembleBlocks_principalBlock`,
  `submatrix_partitionSigmaEquiv_eq_blockDiagonal'`, `not_laplacianGraph_adj_of_mem_of_notMem`,
  `isWeightedGraphLaplacian_principalBlock`, `sum_sq_sub_assembleBlocks_eq_diag_add_offDiag`.
* **Centering projectors & disagreement bases**:
  `consensusProjMatrix_mulVec_eq_self_of_dotProduct_one_eq_zero`,
  `isWeightedGraphLaplacian_smul_consensusProjMatrix`,
  `loewner_smul_consensusProjMatrix_iff_dotProduct`,
  `dotProduct_ge_smul_of_loewner_smul_consensusProjMatrix`,
  `posSemidef_of_loewner_smul_consensusProjMatrix`,
  `ker_toLin'_eq_span_one_of_loewner_smul_consensusProjMatrix`,
  `le_ascEigenvalues_one_of_loewner_smul_consensusProjMatrix`,
  `isDisagreementBasis_iff_transpose_mulVec_one_and_orthonormal`,
  `loewner_smul_consensusProjMatrix_iff_reduced`.

## Source correspondence

Corresponds to `arXiv:2608.18128v1` (`latest_main_file.tex`):
* `latest_main_file.tex` Section 2 (lines 219–287) and Section 4 (lines 403–490):
  `blockIndicatorMatrix`, `sum_blockIndicatorVec_eq_one`, `principalBlock`,
  `consensusProjMatrix_mulVec_eq_self_of_dotProduct_one_eq_zero`,
  `loewner_smul_consensusProjMatrix_iff_dotProduct`,
  `dotProduct_ge_smul_of_loewner_smul_consensusProjMatrix`,
  `le_ascEigenvalues_one_of_loewner_smul_consensusProjMatrix`,
  `isDisagreementBasis_iff_transpose_mulVec_one_and_orthonormal`.
* `latest_main_file.tex` Section 5 Theorem 5.1 (lines 593–678):
  `mul_blockIndicatorMatrix_eq_zero_iff`, `linearIndependent_blockIndicatorVec`,
  `finrank_span_blockIndicatorVec`, `span_blockIndicatorVec_le_ker`,
  `card_le_finrank_ker_of_mul_blockIndicatorMatrix_eq_zero`,
  `card_le_ncard_connectedComponent_of_mul_blockIndicatorMatrix_eq_zero`,
  `card_le_card_connectedComponent_of_mul_blockIndicatorMatrix_eq_zero`.
* `latest_main_file.tex` Section 6 (lines 774–852), Section 7 (lines 934–945), and Section 10
  (lines 1462–1468): `apply_eq_zero_of_mem_of_notMem`, `eq_assembleBlocks_principalBlock`,
  `submatrix_partitionSigmaEquiv_eq_blockDiagonal'`, `isWeightedGraphLaplacian_principalBlock`,
  `loewner_smul_consensusProjMatrix_iff_reduced`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_18128

open scoped Matrix MatrixOrder

/-! ### 1. Block-Indicator Matrices and Nullspace Lower Bounds -/

section BlockIndicators

variable {V ι : Type*}

/-- Block-indicator matrix $U = [u_1, \dots, u_k] \in \mathbb{R}^{V \times \iota}$ whose $j$-th
column is the indicator vector `blockIndicatorVec (C j)` of block `C j`. -/
noncomputable def blockIndicatorMatrix (C : ι → Set V) : Matrix V ι ℝ :=
  Matrix.of fun i j ↦ blockIndicatorVec (C j) i

theorem blockIndicatorMatrix_def (C : ι → Set V) :
    blockIndicatorMatrix C = Matrix.of fun i j ↦ blockIndicatorVec (C j) i := by rfl

@[simp, grind =] theorem blockIndicatorMatrix_apply (C : ι → Set V) (i : V) (j : ι) :
    blockIndicatorMatrix C i j = blockIndicatorVec (C j) i := by rfl

/-- Every block of an `IndexedPartition` is nonempty as a subtype. -/
theorem nonempty_block_of_indexedPartition {C : ι → Set V} (hC : IndexedPartition C) (j : ι) :
    Nonempty (C j) :=
  ⟨⟨hC.some j, hC.some_mem j⟩⟩

/-- For a partition `C` of `V` indexed by a finite type `ι`, the block-indicator vectors sum to
the all-ones vector `1 : V → ℝ`. -/
theorem sum_blockIndicatorVec_eq_one [Fintype ι] {C : ι → Set V} (hC : IndexedPartition C) :
    ∑ j : ι, blockIndicatorVec (C j) = (1 : V → ℝ) := by
  classical
  ext v
  rw [Finset.sum_apply, Pi.one_apply, Finset.sum_eq_single (hC.index v)]
  · exact blockIndicatorVec_of_mem (hC.mem_index v)
  · intro j _ hj
    exact blockIndicatorVec_of_notMem fun hv ↦ hj (hC.mem_iff_index_eq.mp hv).symm
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- Multiplying `blockIndicatorMatrix C` on the right by the all-ones vector yields `1 : V → ℝ`. -/
theorem blockIndicatorMatrix_mulVec_one [Fintype ι] {C : ι → Set V} (hC : IndexedPartition C) :
    blockIndicatorMatrix C *ᵥ (1 : ι → ℝ) = (1 : V → ℝ) := by
  ext v
  have hv := congr_fun (sum_blockIndicatorVec_eq_one hC) v
  simpa [Matrix.mulVec, dotProduct] using hv

/-- The matrix constraint `M * blockIndicatorMatrix C = 0` holds if and only if every block
indicator vector `blockIndicatorVec (C j)` lies in the kernel of `M *ᵥ ·`. -/
theorem mul_blockIndicatorMatrix_eq_zero_iff [Fintype V] {M : Matrix V V ℝ} {C : ι → Set V} :
    M * blockIndicatorMatrix C = 0 ↔ ∀ j : ι, M *ᵥ blockIndicatorVec (C j) = 0 := by
  refine ⟨fun h j ↦ funext fun i ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (congr_fun h i) j
  · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (h j) i

private lemma finite_of_indexedPartition [Finite V] {C : ι → Set V} (hC : IndexedPartition C) :
    Finite ι :=
  Finite.of_injective hC.some fun a b hab ↦
    hC.eq_of_mem (hC.some_mem a) (hab ▸ hC.some_mem b)

/-- If `C` partitions `V` and `M * blockIndicatorMatrix C = 0`, then `M *ᵥ 1 = 0`. -/
theorem mulVec_one_eq_zero_of_mul_blockIndicatorMatrix_eq_zero [Fintype V]
    {M : Matrix V V ℝ} {C : ι → Set V} (hC : IndexedPartition C)
    (hMU : M * blockIndicatorMatrix C = 0) : M *ᵥ (1 : V → ℝ) = 0 := by
  have := finite_of_indexedPartition hC
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← blockIndicatorMatrix_mulVec_one hC, Matrix.mulVec_mulVec, hMU, Matrix.zero_mulVec]

/-- A symmetric matrix with nonpositive off-diagonal entries satisfying
`M * blockIndicatorMatrix C = 0` for a partition `C` of `V` is automatically a weighted graph
Laplacian. -/
theorem isWeightedGraphLaplacian_of_mul_blockIndicatorMatrix_eq_zero [Fintype V]
    {M : Matrix V V ℝ} {C : ι → Set V} (hC : IndexedPartition C)
    (hMU : M * blockIndicatorMatrix C = 0) (hSymm : M.IsSymm)
    (hOff : ∀ i l : V, i ≠ l → M i l ≤ 0) : IsWeightedGraphLaplacian M :=
  (isWeightedGraphLaplacian_iff M).mpr
    ⟨hSymm, mulVec_one_eq_zero_of_mul_blockIndicatorMatrix_eq_zero hC hMU, hOff⟩

/-- Indicator vectors of the blocks of an `IndexedPartition` are linearly independent over `ℝ`. -/
theorem linearIndependent_blockIndicatorVec {C : ι → Set V} (hC : IndexedPartition C) :
    LinearIndependent ℝ (fun j : ι ↦ blockIndicatorVec (C j)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg j hj
  have eval_at := congr_fun hg (hC.some j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at eval_at
  rw [Finset.sum_eq_single j] at eval_at
  · simpa [blockIndicatorVec_of_mem (hC.some_mem j)] using eval_at
  · intro j' _ hjj'
    have hnot : hC.some j ∉ C j' := by
      rw [hC.mem_iff_index_eq, hC.index_some]; exact hjj'.symm
    simp [blockIndicatorVec_of_notMem hnot]
  · exact fun habs ↦ absurd hj habs

/-- For a finite-index partition `C`, the span of the block-indicator vectors has dimension
`Fintype.card ι`. -/
theorem finrank_span_blockIndicatorVec [Fintype ι] {C : ι → Set V} (hC : IndexedPartition C) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : ι ↦ blockIndicatorVec (C j))) =
      Fintype.card ι :=
  finrank_span_eq_card (linearIndependent_blockIndicatorVec hC)

/-- If `M * blockIndicatorMatrix C = 0`, then the span of the block-indicator vectors is contained
in `LinearMap.ker M.toLin'`. -/
theorem span_blockIndicatorVec_le_ker [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {C : ι → Set V} (hMU : M * blockIndicatorMatrix C = 0) :
    Submodule.span ℝ (Set.range fun j : ι ↦ blockIndicatorVec (C j)) ≤ LinearMap.ker M.toLin' := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply]
  exact mul_blockIndicatorMatrix_eq_zero_iff.mp hMU j

/-- If `C` partitions `V` into `Fintype.card ι` nonempty disjoint blocks and
`M * blockIndicatorMatrix C = 0`, then `Fintype.card ι ≤ Module.finrank ℝ (LinearMap.ker M.toLin')`.
-/
theorem card_le_finrank_ker_of_mul_blockIndicatorMatrix_eq_zero [Fintype V] [DecidableEq V]
    [Fintype ι] {M : Matrix V V ℝ} {C : ι → Set V} (hC : IndexedPartition C)
    (hMU : M * blockIndicatorMatrix C = 0) :
    Fintype.card ι ≤ Module.finrank ℝ (LinearMap.ker M.toLin') := by
  rw [← finrank_span_blockIndicatorVec hC]
  exact Submodule.finrank_mono (span_blockIndicatorVec_le_ker hMU)

/-- If a weighted graph Laplacian `M` satisfies `M * blockIndicatorMatrix C = 0` for a partition
`C`, then `laplacianGraph M` has at least `Fintype.card ι` connected components (`Nat.card`). -/
theorem card_le_ncard_connectedComponent_of_mul_blockIndicatorMatrix_eq_zero [Fintype V]
    [Fintype ι] {M : Matrix V V ℝ} {C : ι → Set V} (hC : IndexedPartition C)
    (hM : IsWeightedGraphLaplacian M) (hMU : M * blockIndicatorMatrix C = 0) :
    Fintype.card ι ≤ Nat.card (laplacianGraph M).ConnectedComponent := by
  classical
  rw [← hM.finrank_ker_toLin'_eq_ncard_connectedComponent]
  exact card_le_finrank_ker_of_mul_blockIndicatorMatrix_eq_zero hC hMU

/-- If a weighted graph Laplacian `M` satisfies `M * blockIndicatorMatrix C = 0` for a partition
`C`, then `laplacianGraph M` has at least `Fintype.card ι` connected components (`Fintype.card`).
-/
theorem card_le_card_connectedComponent_of_mul_blockIndicatorMatrix_eq_zero [Fintype V]
    [DecidableEq V] [Fintype ι] {M : Matrix V V ℝ} {C : ι → Set V} (hC : IndexedPartition C)
    (hM : IsWeightedGraphLaplacian M) (hMU : M * blockIndicatorMatrix C = 0) :
    Fintype.card ι ≤ Fintype.card (laplacianGraph M).ConnectedComponent := by
  rw [← hM.finrank_ker_toLin'_eq_card_connectedComponent]
  exact card_le_finrank_ker_of_mul_blockIndicatorMatrix_eq_zero hC hMU

end BlockIndicators

/-! ### 2. Principal Submatrices, Block Assembly, and Cross-Block Vanishing -/

section PrincipalBlocks

variable {V ι : Type*}

/-- Principal submatrix $M_j = M[C_j, C_j] \in \mathbb{R}^{C_j \times C_j}$ of `M` restricted to
the vertices in block `C j`. -/
def principalBlock (C : ι → Set V) (M : Matrix V V ℝ) (j : ι) : Matrix (C j) (C j) ℝ :=
  M.submatrix Subtype.val Subtype.val

theorem principalBlock_def (C : ι → Set V) (M : Matrix V V ℝ) (j : ι) :
    principalBlock C M j = M.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =] theorem principalBlock_apply (C : ι → Set V) (M : Matrix V V ℝ) (j : ι)
    (u v : C j) : principalBlock C M j u v = M u.1 v.1 := by rfl

@[simp] theorem principalBlock_zero (C : ι → Set V) (j : ι) :
    principalBlock C (0 : Matrix V V ℝ) j = 0 := by ext; rfl

@[simp] theorem principalBlock_add (C : ι → Set V) (M₁ M₂ : Matrix V V ℝ) (j : ι) :
    principalBlock C (M₁ + M₂) j = principalBlock C M₁ j + principalBlock C M₂ j := by ext; rfl

@[simp] theorem principalBlock_sub (C : ι → Set V) (M₁ M₂ : Matrix V V ℝ) (j : ι) :
    principalBlock C (M₁ - M₂) j = principalBlock C M₁ j - principalBlock C M₂ j := by ext; rfl

@[simp] theorem principalBlock_smul (C : ι → Set V) (c : ℝ) (M : Matrix V V ℝ) (j : ι) :
    principalBlock C (c • M) j = c • principalBlock C M j := by ext; rfl

@[simp] theorem principalBlock_transpose (C : ι → Set V) (M : Matrix V V ℝ) (j : ι) :
    principalBlock C Mᵀ j = (principalBlock C M j)ᵀ := by ext; rfl

/-- Symmetry of `M` implies symmetry of every principal block `principalBlock C M j`. -/
theorem isSymm_principalBlock {C : ι → Set V} {M : Matrix V V ℝ} (hM : M.IsSymm) (j : ι) :
    (principalBlock C M j).IsSymm := by
  rw [Matrix.IsSymm, ← principalBlock_transpose, hM.eq]

/-- Canonical bijection `(Σ j : ι, C j) ≃ V` induced by an `IndexedPartition C`. -/
def partitionSigmaEquiv {C : ι → Set V} (hC : IndexedPartition C) : (Σ j : ι, C j) ≃ V where
  toFun p := p.2.1
  invFun v := ⟨hC.index v, ⟨v, hC.mem_index v⟩⟩
  left_inv := fun ⟨j, ⟨v, hv⟩⟩ ↦ by
    have hj : hC.index v = j := hC.mem_iff_index_eq.mp hv
    subst hj; rfl
  right_inv _ := rfl

@[simp] theorem partitionSigmaEquiv_apply {C : ι → Set V} (hC : IndexedPartition C)
    (p : Σ j : ι, C j) : partitionSigmaEquiv hC p = p.2.1 := by rfl

@[simp] theorem partitionSigmaEquiv_symm_fst {C : ι → Set V} (hC : IndexedPartition C) (v : V) :
    ((partitionSigmaEquiv hC).symm v).1 = hC.index v := by rfl

@[simp] theorem partitionSigmaEquiv_symm_snd_coe {C : ι → Set V} (hC : IndexedPartition C)
    (v : V) : (((partitionSigmaEquiv hC).symm v).2 : V) = v := by rfl

/-- Assemble per-block matrices `B : ∀ j, Matrix (C j) (C j) ℝ` into a matrix on `V × V` with zero
cross-block entries by transporting `Matrix.blockDiagonal' B` along `partitionSigmaEquiv hC`. -/
noncomputable def assembleBlocks {C : ι → Set V} (hC : IndexedPartition C)
    (B : ∀ j : ι, Matrix (C j) (C j) ℝ) : Matrix V V ℝ :=
  let _ := Classical.decEq ι
  (Matrix.blockDiagonal' B).submatrix (partitionSigmaEquiv hC).symm (partitionSigmaEquiv hC).symm

/-- Reindexing `assembleBlocks hC B` along `partitionSigmaEquiv hC` recovers
`Matrix.blockDiagonal' B`. -/
theorem submatrix_partitionSigmaEquiv_assembleBlocks [DecidableEq ι] {C : ι → Set V}
    (hC : IndexedPartition C) (B : ∀ j : ι, Matrix (C j) (C j) ℝ) :
    (assembleBlocks hC B).submatrix (partitionSigmaEquiv hC) (partitionSigmaEquiv hC) =
      Matrix.blockDiagonal' B := by
  ext ⟨j₁, u⟩ ⟨j₂, v⟩
  simp only [assembleBlocks, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.blockDiagonal'_apply]

/-- Within block `C j`, `assembleBlocks hC B` agrees with `B j`. -/
@[simp] theorem assembleBlocks_apply_same {C : ι → Set V} (hC : IndexedPartition C)
    (B : ∀ j : ι, Matrix (C j) (C j) ℝ) {j : ι} (u v : C j) :
    assembleBlocks hC B u.1 v.1 = B j u v := by
  classical
  have h := congr_fun (congr_fun (submatrix_partitionSigmaEquiv_assembleBlocks hC B) ⟨j, u⟩) ⟨j, v⟩
  simpa using h

/-- Across distinct blocks (`u ∈ C j`, `v ∉ C j`), `assembleBlocks hC B u v = 0`. -/
theorem assembleBlocks_apply_of_mem_of_notMem {C : ι → Set V} (hC : IndexedPartition C)
    (B : ∀ j : ι, Matrix (C j) (C j) ℝ) {j : ι} {u v : V} (hu : u ∈ C j) (hv : v ∉ C j) :
    assembleBlocks hC B u v = 0 := by
  classical
  have hne : hC.index u ≠ hC.index v := fun heq ↦
    hv (hC.mem_iff_index_eq.mpr (heq.symm.trans (hC.mem_iff_index_eq.mp hu)))
  have h := congr_fun (congr_fun (submatrix_partitionSigmaEquiv_assembleBlocks hC B)
    ((partitionSigmaEquiv hC).symm u)) ((partitionSigmaEquiv hC).symm v)
  rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h.trans (Matrix.blockDiagonal'_apply_ne B _ _ hne)

/-- Extracting the `j`-th principal block of `assembleBlocks hC B` recovers `B j`. -/
@[simp] theorem principalBlock_assembleBlocks {C : ι → Set V} (hC : IndexedPartition C)
    (B : ∀ j : ι, Matrix (C j) (C j) ℝ) (j : ι) :
    principalBlock C (assembleBlocks hC B) j = B j := by
  ext u v; exact assembleBlocks_apply_same hC B u v

/-- `assembleBlocks hC B` is symmetric iff every block `B j` is symmetric. -/
theorem isSymm_assembleBlocks_iff {C : ι → Set V} (hC : IndexedPartition C)
    {B : ∀ j : ι, Matrix (C j) (C j) ℝ} :
    (assembleBlocks hC B).IsSymm ↔ ∀ j : ι, (B j).IsSymm := by
  refine ⟨fun h j ↦ by simpa using isSymm_principalBlock (C := C) h j,
    fun h ↦ funext fun u ↦ funext fun v ↦ ?_⟩
  have hu : u ∈ C (hC.index u) := hC.mem_index u
  by_cases hv : v ∈ C (hC.index u)
  · rw [Matrix.transpose_apply, assembleBlocks_apply_same hC B ⟨v, hv⟩ ⟨u, hu⟩,
      assembleBlocks_apply_same hC B ⟨u, hu⟩ ⟨v, hv⟩, (h (hC.index u)).apply ⟨v, hv⟩ ⟨u, hu⟩]
  · have hu' : u ∉ C (hC.index v) := fun hu' ↦
      hv (hC.mem_iff_index_eq.mpr (hC.mem_iff_index_eq.mp hu').symm)
    rw [Matrix.transpose_apply, assembleBlocks_apply_of_mem_of_notMem hC B (hC.mem_index v) hu',
      assembleBlocks_apply_of_mem_of_notMem hC B hu hv]

/-- Multiplying `assembleBlocks hC B` by `blockIndicatorVec (C j)` acts inside block `C j` as
`B j *ᵥ 1` and vanishes outside `C j`. -/
theorem assembleBlocks_mulVec_blockIndicatorVec [Fintype V] {C : ι → Set V} [∀ j, Fintype (C j)]
    (hC : IndexedPartition C) (B : ∀ j : ι, Matrix (C j) (C j) ℝ) (j : ι)
    [DecidablePred (· ∈ C j)] (u : V) :
    (assembleBlocks hC B *ᵥ blockIndicatorVec (C j)) u =
      if hu : u ∈ C j then (B j *ᵥ 1) ⟨u, hu⟩ else 0 := by
  have := finite_of_indexedPartition hC
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  let e := partitionSigmaEquiv hC
  rw [Matrix.mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sigma]
  split_ifs with hu
  · rw [Finset.sum_eq_single j]
    · simp only [e, partitionSigmaEquiv_apply, blockIndicatorVec_of_mem (Subtype.coe_prop _),
        mul_one, Matrix.mulVec, dotProduct, Pi.one_apply]
      exact Finset.sum_congr rfl fun v _ ↦ assembleBlocks_apply_same hC B ⟨u, hu⟩ v
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hnot : (v : V) ∉ C j := fun hv ↦ hj' ((hC.mem_iff_index_eq.mp v.2).symm.trans
        (hC.mem_iff_index_eq.mp hv))
      simp [e, blockIndicatorVec_of_notMem hnot]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  · refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hjj' : j' = j
    · subst hjj'
      have hv_not : (v : V) ∉ C (hC.index u) := fun hv ↦
        hu (hC.mem_iff_index_eq.mpr ((hC.mem_iff_index_eq.mp hv).symm.trans
          (hC.mem_iff_index_eq.mp v.2)))
      simp [e, assembleBlocks_apply_of_mem_of_notMem hC B (hC.mem_index u) hv_not]
    · have hv_not : (v : V) ∉ C j := fun hv ↦
        hjj' ((hC.mem_iff_index_eq.mp v.2).symm.trans (hC.mem_iff_index_eq.mp hv))
      simp [e, blockIndicatorVec_of_notMem hv_not]

/-- `assembleBlocks hC B * blockIndicatorMatrix C = 0` iff `B j *ᵥ 1 = 0` for every `j`. -/
theorem assembleBlocks_mul_blockIndicatorMatrix_eq_zero_iff [Fintype V] {C : ι → Set V}
    [∀ j, Fintype (C j)] (hC : IndexedPartition C) {B : ∀ j : ι, Matrix (C j) (C j) ℝ} :
    assembleBlocks hC B * blockIndicatorMatrix C = 0 ↔ ∀ j : ι, B j *ᵥ 1 = 0 := by
  classical
  rw [mul_blockIndicatorMatrix_eq_zero_iff]
  refine ⟨fun h j ↦ funext fun u ↦ ?_, fun h j ↦ funext fun u ↦ ?_⟩
  · have hu := congr_fun (h j) u.1
    simpa [assembleBlocks_mulVec_blockIndicatorVec hC B j u.1, u.2] using hu
  · rw [assembleBlocks_mulVec_blockIndicatorVec hC B j u, Pi.zero_apply]
    split_ifs with hu
    · exact congr_fun (h j) ⟨u, hu⟩
    · rfl

/-- `assembleBlocks hC B` is a weighted graph Laplacian iff every block `B j` is a weighted graph
Laplacian. -/
theorem isWeightedGraphLaplacian_assembleBlocks_iff [Fintype V] {C : ι → Set V}
    [∀ j, Fintype (C j)] (hC : IndexedPartition C) {B : ∀ j : ι, Matrix (C j) (C j) ℝ} :
    IsWeightedGraphLaplacian (assembleBlocks hC B) ↔ ∀ j : ι, IsWeightedGraphLaplacian (B j) := by
  have := finite_of_indexedPartition hC
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  refine ⟨fun h j ↦ (isWeightedGraphLaplacian_iff (B j)).mpr
      ⟨(isSymm_assembleBlocks_iff hC).mp h.isSymm j, ?_, fun u v huv ↦ ?_⟩, fun h ↦ ?_⟩
  · ext u
    have hrow := h.sum_row_eq_zero u.1
    let e := partitionSigmaEquiv hC
    rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single j] at hrow
    · simpa [Matrix.mulVec, dotProduct, e] using hrow
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hv : (v : V) ∉ C j := fun hv ↦
        hj' ((hC.mem_iff_index_eq.mp v.2).symm.trans (hC.mem_iff_index_eq.mp hv))
      exact assembleBlocks_apply_of_mem_of_notMem hC B u.2 hv
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  · simpa using h.apply_nonpos_of_ne (Subtype.coe_ne_coe.mpr huv)
  · refine isWeightedGraphLaplacian_of_mul_blockIndicatorMatrix_eq_zero hC
      (assembleBlocks_mul_blockIndicatorMatrix_eq_zero_iff hC |>.mpr fun j ↦ (h j).mulVec_one)
      (isSymm_assembleBlocks_iff hC |>.mpr fun j ↦ (h j).isSymm) fun u v huv ↦ ?_
    by_cases hv : v ∈ C (hC.index u)
    · rw [assembleBlocks_apply_same hC B ⟨u, hC.mem_index u⟩ ⟨v, hv⟩]
      exact (h _).apply_nonpos_of_ne fun heq ↦ huv (congrArg Subtype.val heq)
    · rw [assembleBlocks_apply_of_mem_of_notMem hC B (hC.mem_index u) hv]

/-- **Zero cross-block entries**: if `M` has nonpositive off-diagonal entries and satisfies
`M * blockIndicatorMatrix C = 0` for a partition `C`, then `M i l = 0` whenever `i ∈ C j` and
`l ∉ C j`. -/
theorem apply_eq_zero_of_mem_of_notMem [Fintype V] {M : Matrix V V ℝ}
    {C : ι → Set V} (hC : IndexedPartition C) (hMU : M * blockIndicatorMatrix C = 0)
    (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) {j : ι} {i l : V} (hi : i ∈ C j) (hl : l ∉ C j) :
    M i l = 0 := by
  classical
  have h1 : M *ᵥ (1 : V → ℝ) = 0 := mulVec_one_eq_zero_of_mul_blockIndicatorMatrix_eq_zero hC hMU
  have hrow_all : ∑ v : V, M i v = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun h1 i
  have hrow_in : ∑ v : V, M i v * blockIndicatorVec (C j) v = 0 := by
    simpa [Matrix.mulVec, dotProduct] using
      congr_fun (mul_blockIndicatorMatrix_eq_zero_iff.mp hMU j) i
  let S : Finset V := Finset.univ.filter (· ∈ C j)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ C j)
    (fun v ↦ M i v)
  have hin_eq : ∑ v ∈ S, M i v = 0 := by
    rw [← hrow_in, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ C j)]
    have hzero : ∑ v ∈ Finset.univ.filter (fun x ↦ x ∉ C j),
        M i v * blockIndicatorVec (C j) v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        simp [blockIndicatorVec_of_notMem (Finset.mem_filter.mp hv).2]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun v hv ↦ by
      simp [blockIndicatorVec_of_mem (Finset.mem_filter.mp hv).2]
  have hout_eq : ∑ v ∈ Finset.univ.filter (fun x ↦ x ∉ C j), M i v = 0 := by
    linarith [hsplit, hrow_all, hin_eq]
  have hnonpos : ∀ v ∈ Finset.univ.filter (fun x ↦ x ∉ C j), M i v ≤ 0 := fun v hv ↦
    hOff i v fun heq ↦ (Finset.mem_filter.mp hv).2 (heq ▸ hi)
  exact (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hout_eq l
    (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)

/-- Any matrix `M` with nonpositive off-diagonals satisfying `M * blockIndicatorMatrix C = 0`
coincides with `assembleBlocks hC (principalBlock C M)`. -/
theorem eq_assembleBlocks_principalBlock [Fintype V] {M : Matrix V V ℝ}
    {C : ι → Set V} (hC : IndexedPartition C) (hMU : M * blockIndicatorMatrix C = 0)
    (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) :
    M = assembleBlocks hC (principalBlock C M) := by
  ext u v
  by_cases hv : v ∈ C (hC.index u)
  · exact (assembleBlocks_apply_same hC (principalBlock C M) ⟨u, hC.mem_index u⟩ ⟨v, hv⟩).symm
  · rw [apply_eq_zero_of_mem_of_notMem hC hMU hOff (hC.mem_index u) hv,
      assembleBlocks_apply_of_mem_of_notMem hC (principalBlock C M) (hC.mem_index u) hv]

/-- Reindexing `M` along `partitionSigmaEquiv hC` yields
`Matrix.blockDiagonal' (principalBlock C M)` whenever `M` has nonpositive off-diagonals and
`M * blockIndicatorMatrix C = 0`. -/
theorem submatrix_partitionSigmaEquiv_eq_blockDiagonal' [Fintype V] [DecidableEq ι]
    {M : Matrix V V ℝ} {C : ι → Set V} (hC : IndexedPartition C)
    (hMU : M * blockIndicatorMatrix C = 0) (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) :
    M.submatrix (partitionSigmaEquiv hC) (partitionSigmaEquiv hC) =
      Matrix.blockDiagonal' (principalBlock C M) := by
  conv_lhs => rw [eq_assembleBlocks_principalBlock hC hMU hOff]
  exact submatrix_partitionSigmaEquiv_assembleBlocks hC (principalBlock C M)

/-- If `M` is symmetric with nonpositive off-diagonals and `M * blockIndicatorMatrix C = 0`, then
`laplacianGraph M` has no edges between vertices in distinct blocks of `C`. -/
theorem not_laplacianGraph_adj_of_mem_of_notMem [Fintype V] {M : Matrix V V ℝ}
    {C : ι → Set V} (hC : IndexedPartition C) (hMU : M * blockIndicatorMatrix C = 0)
    (hSymm : M.IsSymm) (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) {j : ι} {u v : V}
    (hu : u ∈ C j) (hv : v ∉ C j) : ¬ (laplacianGraph M).Adj u v := by
  rw [laplacianGraph_adj_of_isSymm hSymm, apply_eq_zero_of_mem_of_notMem hC hMU hOff hu hv]
  simp

/-- Each principal block `principalBlock C M j` of a symmetric matrix `M` with nonpositive
off-diagonals satisfying `M * blockIndicatorMatrix C = 0` is itself a weighted graph Laplacian. -/
theorem isWeightedGraphLaplacian_principalBlock [Fintype V] {M : Matrix V V ℝ}
    {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C)
    (hMU : M * blockIndicatorMatrix C = 0) (hSymm : M.IsSymm)
    (hOff : ∀ a b : V, a ≠ b → M a b ≤ 0) (j : ι) :
    IsWeightedGraphLaplacian (principalBlock C M j) := by
  have hLap : IsWeightedGraphLaplacian (assembleBlocks hC (principalBlock C M)) := by
    rw [← eq_assembleBlocks_principalBlock hC hMU hOff]
    exact isWeightedGraphLaplacian_of_mul_blockIndicatorMatrix_eq_zero hC hMU hSymm hOff
  exact (isWeightedGraphLaplacian_assembleBlocks_iff hC).mp hLap j

/-- Entrywise squared-Frobenius decomposition of `assembleBlocks hC B - L` into within-block
squared Frobenius distances plus constant cross-block entries of `L`. -/
theorem sum_sq_sub_assembleBlocks_eq_diag_add_offDiag [Fintype V] [Fintype ι] [DecidableEq ι]
    {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C)
    (B : ∀ j : ι, Matrix (C j) (C j) ℝ) (L : Matrix V V ℝ) :
    (∑ u : V, ∑ v : V, (assembleBlocks hC B u v - L u v) ^ 2) =
      (∑ j : ι, ∑ u : C j, ∑ v : C j, (B j u v - principalBlock C L j u v) ^ 2) +
        ∑ j₁ : ι, ∑ j₂ ∈ Finset.univ.erase j₁, ∑ u : C j₁, ∑ v : C j₂, (L u.1 v.1) ^ 2 := by
  let e := partitionSigmaEquiv hC
  have hlhs : (∑ u : V, ∑ v : V, (assembleBlocks hC B u v - L u v) ^ 2) =
      ∑ j₁ : ι, ∑ j₂ : ι, ∑ u : C j₁, ∑ v : C j₂,
        (assembleBlocks hC B u.1 v.1 - L u.1 v.1) ^ 2 := by
    rw [← e.sum_comp]
    simp_rw [← e.sum_comp, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm
  rw [hlhs]
  have hsplit : ∀ j₁ : ι,
      (∑ j₂ : ι, ∑ u : C j₁, ∑ v : C j₂, (assembleBlocks hC B u.1 v.1 - L u.1 v.1) ^ 2) =
        (∑ u : C j₁, ∑ v : C j₁, (B j₁ u v - principalBlock C L j₁ u v) ^ 2) +
          ∑ j₂ ∈ Finset.univ.erase j₁, ∑ u : C j₁, ∑ v : C j₂, (L u.1 v.1) ^ 2 := fun j₁ ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [assembleBlocks_apply_same hC B u v, principalBlock_apply]
    · refine Finset.sum_congr rfl fun j₂ hj₂ ↦ Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun v _ ↦ ?_
      have hjne : j₂ ≠ j₁ := Finset.ne_of_mem_erase hj₂
      have hv_not : v.1 ∉ C j₁ := fun hv ↦
        hjne ((hC.mem_iff_index_eq.mp v.2).symm.trans (hC.mem_iff_index_eq.mp hv))
      rw [assembleBlocks_apply_of_mem_of_notMem hC B u.2 hv_not, zero_sub, neg_sq]
  simp_rw [hsplit, Finset.sum_add_distrib]

end PrincipalBlocks

/-! ### 3. Centering Projectors and Reduced Disagreement-Basis LMIs -/

section CenteringAndDisagreement

variable {α κ : Type*} [Fintype α] [DecidableEq α]

/-- On the subspace orthogonal to `1` (`x ⬝ᵥ 1 = 0`), `Matrix.consensusProjMatrix α` acts as the
identity. -/
theorem consensusProjMatrix_mulVec_eq_self_of_dotProduct_one_eq_zero {x : α → ℝ}
    (hx : x ⬝ᵥ (1 : α → ℝ) = 0) : Matrix.consensusProjMatrix α *ᵥ x = x := by
  have hsum : ∑ j : α, x j = 0 := by simpa [dotProduct] using hx
  ext i; simp [Matrix.consensusProjMatrix_mulVec_apply, hsum]

/-- For `0 ≤ ε`, the scaled centering projector `ε • Matrix.consensusProjMatrix α` is a weighted
graph Laplacian. -/
theorem isWeightedGraphLaplacian_smul_consensusProjMatrix {ε : ℝ} (hε : 0 ≤ ε) :
    IsWeightedGraphLaplacian (ε • Matrix.consensusProjMatrix α) := by
  refine (isWeightedGraphLaplacian_iff (ε • Matrix.consensusProjMatrix α)).mpr
    ⟨Matrix.isSymm_consensusProjMatrix.smul ε, ?_, fun i j hij ↦ ?_⟩
  · rw [Matrix.smul_mulVec]
    change ε • (Matrix.consensusProjMatrix α *ᵥ fun _ ↦ (1 : ℝ)) = 0
    rw [Matrix.consensusProjMatrix_mulVec_const, smul_zero]
  · simp only [Matrix.smul_apply, Matrix.consensusProjMatrix_apply, hij, ↓reduceIte, zero_sub,
      smul_eq_mul, mul_neg, Left.neg_nonpos_iff]
    positivity

/-- For symmetric `B`, the Loewner inequality `ε • Matrix.consensusProjMatrix α ≤ B` holds iff
`ε * (x ⬝ᵥ (Matrix.consensusProjMatrix α *ᵥ x)) ≤ x ⬝ᵥ (B *ᵥ x)` for all `x : α → ℝ`. -/
theorem loewner_smul_consensusProjMatrix_iff_dotProduct {B : Matrix α α ℝ} (hB : B.IsSymm)
    {ε : ℝ} :
    ε • Matrix.consensusProjMatrix α ≤ B ↔
      ∀ x : α → ℝ, ε * (x ⬝ᵥ (Matrix.consensusProjMatrix α *ᵥ x)) ≤ x ⬝ᵥ (B *ᵥ x) := by
  rw [Matrix.le_iff]
  have hHerm : (B - ε • Matrix.consensusProjMatrix α).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (hB.sub (Matrix.isSymm_consensusProjMatrix.smul ε))
  refine ⟨fun h x ↦ ?_, fun h ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_⟩
  · have hx := h.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at hx
    linarith
  · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    linarith [h x]

/-- If `ε • Matrix.consensusProjMatrix α ≤ B` and `x ⬝ᵥ 1 = 0`, then `ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)`.
-/
theorem dotProduct_ge_smul_of_loewner_smul_consensusProjMatrix {B : Matrix α α ℝ} {ε : ℝ}
    (hle : ε • Matrix.consensusProjMatrix α ≤ B) {x : α → ℝ} (hx : x ⬝ᵥ (1 : α → ℝ) = 0) :
    ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  rw [Matrix.le_iff] at hle
  have hq := hle.dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, consensusProjMatrix_mulVec_eq_self_of_dotProduct_one_eq_zero hx] at hq
  linarith

/-- For `0 ≤ ε`, `ε • Matrix.consensusProjMatrix α ≤ B` implies `B.PosSemidef`. -/
theorem posSemidef_of_loewner_smul_consensusProjMatrix {B : Matrix α α ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hle : ε • Matrix.consensusProjMatrix α ≤ B) : B.PosSemidef := by
  have h0 : (0 : Matrix α α ℝ) ≤ ε • Matrix.consensusProjMatrix α := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact Matrix.posSemidef_consensusProjMatrix.smul hε
  exact Matrix.nonneg_iff_posSemidef.mp (h0.trans hle)

/-- If `0 < ε`, `B *ᵥ 1 = 0`, and `ε • Matrix.consensusProjMatrix α ≤ B`, then
`LinearMap.ker B.toLin' = ℝ ∙ 1`. -/
theorem ker_toLin'_eq_span_one_of_loewner_smul_consensusProjMatrix
    {B : Matrix α α ℝ} {ε : ℝ} (hε : 0 < ε) (hB1 : B *ᵥ (1 : α → ℝ) = 0)
    (hle : ε • Matrix.consensusProjMatrix α ≤ B) :
    LinearMap.ker B.toLin' = ℝ ∙ (1 : α → ℝ) := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx
    let y : α → ℝ := Matrix.consensusProjMatrix α *ᵥ x
    have hy1 : y ⬝ᵥ (1 : α → ℝ) = 0 := by
      rw [dotProduct_comm]
      exact Matrix.const_dotProduct_consensusProjMatrix (1 : ℝ) x
    have hBy : B *ᵥ y = 0 := by
      have hsub : y = x - ((∑ j, x j) / Fintype.card α) • (1 : α → ℝ) := by
        ext i; simp [y, Matrix.consensusProjMatrix_mulVec_apply]
      rw [hsub, Matrix.mulVec_sub, hx, Matrix.mulVec_smul, hB1, smul_zero, sub_zero]
    have hyy_le : ε * (y ⬝ᵥ y) ≤ 0 := by
      have hge := dotProduct_ge_smul_of_loewner_smul_consensusProjMatrix hle hy1
      rwa [hBy, dotProduct_zero] at hge
    have hyy_eq : y ⬝ᵥ y = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hyy_le hε) (dotProduct_self_star_nonneg y)
    have hy0 : y = 0 := dotProduct_self_eq_zero.mp hyy_eq
    obtain ⟨c, hc⟩ := (Matrix.consensusProjMatrix_mulVec_eq_zero_iff x).mp hy0
    exact Submodule.mem_span_singleton.mpr ⟨c, by ext i; simp [hc]⟩
  · rwa [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.toLin'_apply]

/-- If `0 ≤ ε`, `B *ᵥ 1 = 0`, `ε • Matrix.consensusProjMatrix α ≤ B`, and `2 ≤ Fintype.card α`,
then `ε ≤ ascEigenvalues hB ⟨1, hcard⟩`. -/
theorem le_ascEigenvalues_one_of_loewner_smul_consensusProjMatrix {B : Matrix α α ℝ}
    (hB : B.IsHermitian) {ε : ℝ} (hε : 0 ≤ ε) (hB1 : B *ᵥ (1 : α → ℝ) = 0)
    (hle : ε • Matrix.consensusProjMatrix α ≤ B) (hcard : 2 ≤ Fintype.card α) :
    ε ≤ ascEigenvalues hB ⟨1, hcard⟩ := by
  have hpsd : B.PosSemidef := posSemidef_of_loewner_smul_consensusProjMatrix hε hle
  rcases eq_or_lt_of_le hε with rfl | hεpos
  · exact ascEigenvalues_nonneg hpsd ⟨1, hcard⟩
  · have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    have hker : ∀ x, B *ᵥ x = 0 → ∀ i j, x i = x j := fun x hx i j ↦ by
      have hmem : x ∈ LinearMap.ker B.toLin' := by rwa [LinearMap.mem_ker, Matrix.toLin'_apply]
      rw [ker_toLin'_eq_span_one_of_loewner_smul_consensusProjMatrix hεpos hB1 hle,
        Submodule.mem_span_singleton] at hmem
      obtain ⟨c, rfl⟩ := hmem; rfl
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card α))
    let idx₂ : Fin (Fintype.card α) := ⟨Fintype.card α - 2, by omega⟩
    let idx₁ : Fin (Fintype.card α) := ⟨Fintype.card α - 1, by omega⟩
    let v₂ : α → ℝ := ⇑(hB.eigenvectorBasis (e idx₂))
    let v₁ : α → ℝ := ⇑(hB.eigenvectorBasis (e idx₁))
    have heig (k : Fin (Fintype.card α)) : hB.eigenvalues (e k) = hB.eigenvalues₀ k := by
      simp [e, Matrix.IsHermitian.eigenvalues]
    have h0 : ascEigenvalues hB ⟨0, by omega⟩ = 0 := by
      have hnull : Module.finrank ℝ (LinearMap.ker B.toLin') = 1 := by
        rw [ker_toLin'_eq_span_one_of_loewner_smul_consensusProjMatrix hεpos hB1 hle]
        exact finrank_span_singleton (fun h10 ↦ by
          obtain ⟨a₀⟩ := ‹Nonempty α›; simpa using congr_fun h10 a₀)
      exact ((finrank_ker_toLin'_eq_iff_ascEigenvalues hpsd (show 1 ≤ Fintype.card α by omega)).mp
        hnull).1 ⟨0, by omega⟩ Nat.zero_lt_one
    have hBv₁ : B *ᵥ v₁ = 0 := by
      have hlast : hB.eigenvalues₀ idx₁ = 0 := by
        simpa [ascEigenvalues_apply, idx₁, Fin.rev] using h0
      rw [hB.mulVec_eigenvectorBasis, heig idx₁, hlast, zero_smul]
    obtain ⟨a₀⟩ := ‹Nonempty α›
    have hc₁ : ∀ i, v₁ i = v₁ a₀ := fun i ↦ hker v₁ hBv₁ i a₀
    have hv₁_norm : v₁ ⬝ᵥ v₁ = 1 := by
      have h : ‖hB.eigenvectorBasis (e idx₁)‖ ^ 2 = 1 := by
        rw [hB.eigenvectorBasis.orthonormal.1, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at h; simpa [v₁, dotProduct, sq] using h
    have hv₂_norm : v₂ ⬝ᵥ v₂ = 1 := by
      have h : ‖hB.eigenvectorBasis (e idx₂)‖ ^ 2 = 1 := by
        rw [hB.eigenvectorBasis.orthonormal.1, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at h; simpa [v₂, dotProduct, sq] using h
    have ha₀_ne : v₁ a₀ ≠ 0 := fun hz ↦ by simp [dotProduct, hc₁, hz] at hv₁_norm
    have horth : v₁ ⬝ᵥ v₂ = 0 := by
      simpa [v₁, v₂, PiLp.inner_apply, dotProduct, mul_comm] using
        hB.eigenvectorBasis.orthonormal.2
          (e.injective.ne (show idx₁ ≠ idx₂ from Fin.ne_of_gt (by simp [idx₁, idx₂]; omega)))
    have hv₂_one : v₂ ⬝ᵥ (1 : α → ℝ) = 0 := by
      have hmul : v₁ a₀ * (v₂ ⬝ᵥ (1 : α → ℝ)) = 0 := by
        simpa [dotProduct, hc₁, Finset.mul_sum] using horth
      exact (mul_eq_zero.mp hmul).resolve_left ha₀_ne
    have hray : v₂ ⬝ᵥ (B *ᵥ v₂) = ascEigenvalues hB ⟨1, hcard⟩ := by
      rw [hB.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, hv₂_norm, mul_one, heig idx₂,
        ascEigenvalues_one_eq_secondSmallestEigenvalue hB hcard,
        Matrix.secondSmallestEigenvalue_def]
    have hge := dotProduct_ge_smul_of_loewner_smul_consensusProjMatrix hle hv₂_one
    rwa [hv₂_norm, mul_one, hray] at hge

/-- On a nonempty finite domain `α`, a matrix `Q : Matrix α κ ℝ` with
`Fintype.card κ = Fintype.card α - 1` satisfies `Matrix.IsDisagreementBasis Q` iff its columns are
orthogonal to `1` (`Qᵀ *ᵥ 1 = 0`) and orthonormal (`Qᵀ * Q = 1`). -/
theorem isDisagreementBasis_iff_transpose_mulVec_one_and_orthonormal [Nonempty α]
    [Fintype κ] [DecidableEq κ] {Q : Matrix α κ ℝ} (hcard : Fintype.card κ = Fintype.card α - 1) :
    Matrix.IsDisagreementBasis Q ↔ Qᵀ *ᵥ (1 : α → ℝ) = 0 ∧ Qᵀ * Q = 1 := by
  refine ⟨fun hQ ↦ ⟨hQ.transpose_mulVec_const 1, hQ.transpose_mul_self⟩, fun ⟨hQ1, hQtQ⟩ ↦ ?_⟩
  have hcol : ∀ r : κ, ∑ i : α, Q i r = 0 := fun r ↦ by
    simpa [Matrix.mulVec, dotProduct] using congr_fun hQ1 r
  refine ⟨hcol, hQtQ, ?_⟩
  let P := Matrix.consensusProjMatrix α
  let E := Q * Qᵀ
  have hPQ : P * Q = Q := by
    ext i r
    have h := Matrix.consensusProjMatrix_mulVec_apply (fun m ↦ Q m r) i
    simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, hcol r] using h
  have hEP : E * P = E := by
    calc E * P = Q * (P * Q)ᵀ := by
          simp [E, P, Matrix.mul_assoc, Matrix.transpose_consensusProjMatrix]
      _ = E := by rw [hPQ]
  have hPE : P * E = E := by simp [E, ← Matrix.mul_assoc, hPQ]
  have hEE : E * E = E := by
    calc (Q * Qᵀ) * (Q * Qᵀ) = Q * (Qᵀ * Q) * Qᵀ := by simp [Matrix.mul_assoc]
      _ = E := by rw [hQtQ, Matrix.mul_one]
  let D := P - E
  have hD_symm : Dᵀ = D := by simp [D, P, E, Matrix.transpose_sub]
  have hDD : D * D = D := by
    simp only [D, sub_mul, mul_sub, P, Matrix.consensusProjMatrix_mul_self, hPE, hEP, hEE]
    abel
  have htrE : E.trace = Fintype.card κ := by
    rw [Matrix.trace_mul_comm, hQtQ, Matrix.trace_one]
  have htrD : D.trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_consensusProjMatrix, htrE, hcard,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one, sub_self]
  have hsum_sq : ∑ i : α, ∑ j : α, (D i j) ^ 2 = 0 := by
    have htr_sq : (D * Dᵀ).trace = 0 := by rw [hD_symm, hDD, htrD]
    rw [← htr_sq, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.diag_apply, Matrix.mul_apply, sq]
  have hD0 : D = 0 := by
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (D a b)).mp hsum_sq i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (D i b)).mp hi j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  exact (sub_eq_zero.mp hD0).symm

/-- **Reduced disagreement-basis LMI equivalence**: for any symmetric matrix `B : Matrix α α ℝ`
satisfying `B *ᵥ 1 = 0` and any disagreement basis `Q : Matrix α κ ℝ`,
`ε • Matrix.consensusProjMatrix α ≤ B ↔ ε • (1 : Matrix κ κ ℝ) ≤ Qᵀ * B * Q`. -/
theorem loewner_smul_consensusProjMatrix_iff_reduced [Fintype κ] [DecidableEq κ]
    {Q : Matrix α κ ℝ} (hQ : Matrix.IsDisagreementBasis Q) {B : Matrix α α ℝ} (hB : B.IsSymm)
    (hB1 : B *ᵥ (1 : α → ℝ) = 0) {ε : ℝ} :
    ε • Matrix.consensusProjMatrix α ≤ B ↔ ε • (1 : Matrix κ κ ℝ) ≤ Qᵀ * B * Q := by
  rw [Matrix.le_iff, Matrix.le_iff]
  have hPB : Matrix.consensusProjMatrix α * B = B := by
    rw [Matrix.consensusProjMatrix_def, sub_mul, one_mul, Matrix.smul_mul]
    have h1B : Matrix.of (fun _ _ : α ↦ (1 : ℝ)) * B = 0 := by
      ext i j
      have hj : (B *ᵥ (1 : α → ℝ)) j = 0 := congr_fun hB1 j
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at hj
      simp only [Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.zero_apply]
      rw [← hj]
      exact Finset.sum_congr rfl fun k _ ↦ hB.apply j k
    rw [h1B, smul_zero, sub_zero]
  have hBP : B * Matrix.consensusProjMatrix α = B := by
    calc B * Matrix.consensusProjMatrix α
        = (Matrix.consensusProjMatrix α * B)ᵀ := by
          rw [Matrix.transpose_mul, hB.eq, Matrix.transpose_consensusProjMatrix]
      _ = B := by rw [hPB, hB.eq]
  refine ⟨fun hpsd ↦ ?_, fun hred ↦ ?_⟩
  · have hconj : (Qᵀ * (B - ε • Matrix.consensusProjMatrix α) * Q).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hpsd.conjTranspose_mul_mul_same Q
    have heq : Qᵀ * (B - ε • Matrix.consensusProjMatrix α) * Q =
        Qᵀ * B * Q - ε • (1 : Matrix κ κ ℝ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hQ.mul_transpose]
      have hQQ : Qᵀ * (Q * Qᵀ) * Q = (1 : Matrix κ κ ℝ) := by
        calc Qᵀ * (Q * Qᵀ) * Q = (Qᵀ * Q) * (Qᵀ * Q) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hQ.transpose_mul_self, mul_one]
      rw [hQQ]
    rwa [heq] at hconj
  · have hconj : (Q * (Qᵀ * B * Q - ε • (1 : Matrix κ κ ℝ)) * Qᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hred.mul_mul_conjTranspose_same Q
    have heq : Q * (Qᵀ * B * Q - ε • (1 : Matrix κ κ ℝ)) * Qᵀ =
        B - ε • Matrix.consensusProjMatrix α := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hQ.mul_transpose]
      have hQBQ : Q * (Qᵀ * B * Q) * Qᵀ = B := by
        calc Q * (Qᵀ * B * Q) * Qᵀ = (Q * Qᵀ) * B * (Q * Qᵀ) := by simp [Matrix.mul_assoc]
          _ = Matrix.consensusProjMatrix α * B * Matrix.consensusProjMatrix α := by
            rw [hQ.mul_transpose]
          _ = B := by rw [hPB, hBP]
      rw [hQBQ]
    rwa [heq] at hconj

end CenteringAndDisagreement

end Papers.arxiv_2608_18128
