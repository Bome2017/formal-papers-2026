module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14157.FactorizationAndInvertibility

/-!
# Canonical Permutations and Application Models (`arXiv:2605.14157v2`)

Structural transformations and Section 2 application models from Susanne Bradley and Chen Greif
(`arXiv:2605.14157v2`, Sections 1 and 2), on the canonical `(n₁ ⊕ n₂) ⊕ n₃` indexing using
`Matrix.fromBlocks3`, `Matrix.vec3`, and `Matrix.HasFullRowRank`:

1. **Classical partitionings and $\Pi_{(23)}$ permutations**: $2 \times 2$ block partitionings of
   $\mathcal{A}_{\mathrm{ns}}$, $\mathcal{A}$, and $\mathcal{K}_{\mathrm{ns}}$ (with
   `nsArrowMatrix_reindex_sumAssoc` and `nsKMatrix_eq_fromBlocks` realizing Definition 1
   `classicalSaddlePointMatrix`), conjugation between $\mathcal{T}_{\mathrm{ns}}$ and
   $\mathcal{K}_{\mathrm{ns}}$, and equivalence of $\mathcal{K}$ and $\mathcal{T}$ for
   invertibility and $\mathcal{S}^3$ membership.
2. **Application transformations and $\mathcal{S}^3$ models**: PDE-constrained optimization
   (general and distributed control), constrained weighted least-squares, dual-dual finite
   elements, BETI, poroelasticity scaling and permutation, liquid crystal director modeling,
   regularized interior-point similarity symmetrization, Stokes–Darcy permutation/sign adjustment,
   magma/mantle dynamics, and fractured porous media (`fderiv ℝ` KKT stationarity equivalences
   live in `Papers.«arxiv-2605.14157».OptimizationKKT`).

## Main declarations

- Partitionings & permutations: `nsArrowMatrix_eq_fromBlocks`, `nsArrowMatrix_reindex_sumAssoc`,
  `nsArrowMatrix_reindex_sumAssoc_eq_classical`, `arrowMatrix_eq_fromBlocks`,
  `arrowMatrix_reindex_sumAssoc`, `arrowMatrix_reindex_sumAssoc_eq_classical`,
  `nsTridiagMatrix_conj_blockPerm₂₃`, `nsKMatrix_eq_fromBlocks`, `nsKMatrix_eq_classical`,
  `isClassicalSaddlePoint_of_isS3Arrow_zero`, `isClassicalSaddlePoint_of_isS3Tridiag`,
  `kMatrix_conj_blockPerm₂₃`, `tridiagMatrix_conj_blockPerm₂₃`, `isUnit_kMatrix_iff`,
  `isS3Tridiag_of_kMatrix_iff`.
- Transformations & §2 models: `pdeco_conj_blockPerm₂₃`, `isS3Tridiag_pdeco_general`,
  `pdeco_distributed_eq_tridiagMatrix`, `isS3Tridiag_pdeco_distributed`,
  `pdeco_distributed_negated_eq`, `constrainedWLS_eq_tridiagMatrix`, `isS3Tridiag_constrainedWLS`,
  `dualDualFEM_eq_tridiagMatrix`, `isS3Tridiag_dualDualFEM`, `beti_eq_tridiagMatrix`,
  `isS3Tridiag_beti`, `poroelasticity_mul_diag_eq_kMatrix`, `poroelasticity_perm_mul_diag`,
  `isS3Tridiag_poroelasticity`, `liquidCrystal_eq_arrowMatrix`, `isS3Arrow_liquidCrystal`,
  `ipmMatrix` (`ipmMatrix_def`), `ipmScaleMatrix` (`ipmScaleMatrix_def`), `ipmMatrix_similarity`,
  `isS3Arrow_ipm`, `isUnit_ipmMatrix`, `stokesDarcy_transform`, `isS3Arrow_stokesDarcy`,
  `magmaMantle_eq_arrowMatrix`, `isS3Arrow_magmaMantle`, `fracturedPorousMedia_eq_arrowMatrix`,
  `isS3Arrow_fracturedPorousMedia`.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`): Section 1
  (`\label{defn:sp}`, `\label{eq:K}`, lines 98–196; `nsArrowMatrix_reindex_sumAssoc` and
  `nsKMatrix_eq_fromBlocks` realize Definition 1 `classicalSaddlePointMatrix`), Section 2
  (`\label{sec:applications}`, `\label{eq:pdeco_gen_2sp}`, `\label{eqn:darcystokes}`, lines
  204–579). Multiple saddle-point systems (Section 3.3 & Section 4.1.2) are formalized in
  `Papers.«arxiv-2605.14157».MultipleSaddlePoint`, and Sections 3.1–3.2 KKT stationarity in
  `Papers.«arxiv-2605.14157».OptimizationKKT`.
- Formalization notes (see `Papers/arxiv-2605.14157/README.md`, `## Formalization Notes`):
  - Section 2.1.1 (lines 269–273) prints $-\beta M$ instead of $+\beta M$ in the $(3,3)$ block
    after permuting `(y, u, λ) ↦ (y, λ, u)`; `pdeco_distributed_negated_eq` matches the literal
    printed block matrix while `pdeco_distributed_eq_tridiagMatrix` and
    `isS3Tridiag_pdeco_distributed` give the true positive-semidefinite block-tridiagonal system.
  - Section 2.2.3 (lines 506–511) prints $B_f^T$ in the $(3,1)$ block of the permuted
    Stokes–Darcy system rather than $B_f$ (`stokesDarcy_transform`).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix

/-! ### Classical Saddle-Point Partitionings and Block-(2,3) Permutations -/

/-- Classical $2 \times 2$ block partitioning of $\mathcal{A}_{\mathrm{ns}}$ on `(n₁ ⊕ n₂) ⊕ n₃`.
-/
theorem nsArrowMatrix_eq_fromBlocks {n₁ n₂ n₃ R : Type*} [Zero R] [Neg R] (A₁ : Matrix n₁ n₁ R)
    (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R) (B₁ B₃ : Matrix n₂ n₁ R) (B₂ B₄ : Matrix n₃ n₁ R) :
    nsArrowMatrix A₁ A₂ A₃ B₁ B₂ B₃ B₄ = Matrix.fromBlocks (Matrix.fromBlocks A₁ B₃ᵀ B₁ (-A₂))
      (Matrix.fromRows B₄ᵀ 0) (Matrix.fromCols B₂ 0) (-A₃) := by
  rw [nsArrowMatrix_def, Matrix.fromBlocks3_def]

/-- Reindexing $\mathcal{A}_{\mathrm{ns}}$ along `Equiv.sumAssoc` exposes its $1 + 2$ classical
saddle-point partitioning with leading block $A_1$. -/
theorem nsArrowMatrix_reindex_sumAssoc {n₁ n₂ n₃ R : Type*} [Zero R] [Neg R] (A₁ : Matrix n₁ n₁ R)
    (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R) (B₁ B₃ : Matrix n₂ n₁ R) (B₂ B₄ : Matrix n₃ n₁ R) :
    Matrix.reindex (Equiv.sumAssoc n₁ n₂ n₃) (Equiv.sumAssoc n₁ n₂ n₃)
        (nsArrowMatrix A₁ A₂ A₃ B₁ B₂ B₃ B₄) =
      Matrix.fromBlocks A₁ (Matrix.fromCols B₃ᵀ B₄ᵀ)
        (Matrix.fromRows B₁ B₂) (Matrix.fromBlocks (-A₂) 0 0 (-A₃)) := by
  rw [nsArrowMatrix_def]
  ext (i | j | k) (i' | j' | k') <;> simp

/-- Classical $2 \times 2$ block partitioning of $\mathcal{A}$ on `(n₁ ⊕ n₂) ⊕ n₃`. -/
theorem arrowMatrix_eq_fromBlocks {n₁ n₂ n₃ R : Type*} [Zero R] [Neg R] (A₁ : Matrix n₁ n₁ R)
    (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R) (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₁ R) :
    arrowMatrix A₁ A₂ A₃ B₁ B₂ = Matrix.fromBlocks (Matrix.fromBlocks A₁ B₁ᵀ B₁ (-A₂))
      (Matrix.fromRows B₂ᵀ 0) (Matrix.fromCols B₂ 0) (-A₃) := by
  rw [arrowMatrix_def, Matrix.fromBlocks3_def]

/-- Reindexing $\mathcal{A}$ along `Equiv.sumAssoc` exposes the classical $2 \times 2$
saddle-point partitioning `\label{eq:classical_sp}` with leading block $A_1$. -/
theorem arrowMatrix_reindex_sumAssoc {n₁ n₂ n₃ R : Type*} [Zero R] [Neg R] (A₁ : Matrix n₁ n₁ R)
    (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R) (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₁ R) :
    Matrix.reindex (Equiv.sumAssoc n₁ n₂ n₃) (Equiv.sumAssoc n₁ n₂ n₃)
        (arrowMatrix A₁ A₂ A₃ B₁ B₂) =
      Matrix.fromBlocks A₁ (Matrix.fromCols B₁ᵀ B₂ᵀ)
        (Matrix.fromRows B₁ B₂) (Matrix.fromBlocks (-A₂) 0 0 (-A₃)) := by
  rw [arrowMatrix_def]
  ext (i | j | k) (i' | j' | k') <;> simp

/-- Conjugating $\mathcal{T}_{\mathrm{ns}}$ by $\Pi_{(23)}$ yields $\mathcal{K}_{\mathrm{ns}}$. -/
theorem nsTridiagMatrix_conj_blockPerm₂₃ {n₁ n₂ n₃ R : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [NonAssocRing R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ B₃ : Matrix n₂ n₁ R) (B₂ B₄ : Matrix n₃ n₂ R) :
    (blockPerm₂₃ R n₁ n₂ n₃)ᵀ * nsTridiagMatrix A₁ A₂ A₃ B₁ B₂ B₃ B₄ * blockPerm₂₃ R n₁ n₂ n₃ =
      nsKMatrix A₁ A₂ A₃ B₁ B₂ B₃ B₄ := by
  simp [nsTridiagMatrix_def, nsKMatrix_def, blockPerm₂₃_def, Matrix.fromBlocks3_transpose,
    Matrix.fromBlocks3_mul]

/-- Exposing $\mathcal{K}_{\mathrm{ns}}$ on `(n₁ ⊕ n₃) ⊕ n₂` as a classical $2 \times 2$
saddle-point matrix with $2 \times 2$ block-diagonal leading block $\mathrm{diag}(A_1, A_3)$. -/
theorem nsKMatrix_eq_fromBlocks {n₁ n₂ n₃ R : Type*} [Zero R] [Neg R] (A₁ : Matrix n₁ n₁ R)
    (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R) (B₁ B₃ : Matrix n₂ n₁ R) (B₂ B₄ : Matrix n₃ n₂ R) :
    nsKMatrix A₁ A₂ A₃ B₁ B₂ B₃ B₄ =
      Matrix.fromBlocks (Matrix.fromBlocks A₁ 0 0 A₃) (Matrix.fromRows B₃ᵀ B₂)
        (Matrix.fromCols B₁ B₄ᵀ) (-A₂) := by
  rw [nsKMatrix_def, Matrix.fromBlocks3_def]

/-- Reindexing $\mathcal{A}_{\mathrm{ns}}$ along `Equiv.sumAssoc` realizes Definition 1
(`classicalSaddlePointMatrix`) with leading block $A_1$. -/
theorem nsArrowMatrix_reindex_sumAssoc_eq_classical {n₁ n₂ n₃ R : Type*} [NegZeroClass R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ B₃ : Matrix n₂ n₁ R) (B₂ B₄ : Matrix n₃ n₁ R) :
    Matrix.reindex (Equiv.sumAssoc n₁ n₂ n₃) (Equiv.sumAssoc n₁ n₂ n₃)
        (nsArrowMatrix A₁ A₂ A₃ B₁ B₂ B₃ B₄) =
      classicalSaddlePointMatrix A₁ (Matrix.fromRows B₃ B₄) (Matrix.fromRows B₁ B₂)
        (Matrix.fromBlocks A₂ 0 0 A₃) := by
  rw [nsArrowMatrix_reindex_sumAssoc, classicalSaddlePointMatrix_def, Matrix.transpose_fromRows]
  congr 1
  ext (j | k) (j' | k') <;> simp [Matrix.neg_apply]

/-- Reindexing $\mathcal{A}$ along `Equiv.sumAssoc` realizes Definition 1
(`classicalSaddlePointMatrix`) with leading block $A_1$. -/
theorem arrowMatrix_reindex_sumAssoc_eq_classical {n₁ n₂ n₃ R : Type*} [NegZeroClass R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₁ R) :
    Matrix.reindex (Equiv.sumAssoc n₁ n₂ n₃) (Equiv.sumAssoc n₁ n₂ n₃)
        (arrowMatrix A₁ A₂ A₃ B₁ B₂) =
      classicalSaddlePointMatrix A₁ (Matrix.fromRows B₁ B₂) (Matrix.fromRows B₁ B₂)
        (Matrix.fromBlocks A₂ 0 0 A₃) := by
  rw [arrowMatrix_reindex_sumAssoc, classicalSaddlePointMatrix_def, Matrix.transpose_fromRows]
  congr 1
  ext (j | k) (j' | k') <;> simp [Matrix.neg_apply]

/-- Exposing $\mathcal{K}_{\mathrm{ns}}$ on `(n₁ ⊕ n₃) ⊕ n₂` directly as Definition 1
(`classicalSaddlePointMatrix`) with block-diagonal leading block $\mathrm{diag}(A_1, A_3)$. -/
theorem nsKMatrix_eq_classical {n₁ n₂ n₃ R : Type*} [NegZeroClass R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ B₃ : Matrix n₂ n₁ R) (B₂ B₄ : Matrix n₃ n₂ R) :
    nsKMatrix A₁ A₂ A₃ B₁ B₂ B₃ B₄ =
      classicalSaddlePointMatrix (Matrix.fromBlocks A₁ 0 0 A₃) (Matrix.fromCols B₃ B₂ᵀ)
        (Matrix.fromCols B₁ B₄ᵀ) A₂ := by
  rw [nsKMatrix_eq_fromBlocks, classicalSaddlePointMatrix_def, Matrix.transpose_fromCols,
    Matrix.transpose_transpose]

/-- Dimension condition of Definition 1 (`IsClassicalSaddlePoint`) holds for an unregularized
$\mathcal{S}^3$ block-arrow matrix under its classical $1 \mid (2, 3)$ partitioning. -/
theorem isClassicalSaddlePoint_of_isS3Arrow_zero {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    (h : IsS3Arrow A₁ 0 0 B₁ B₂) :
    IsClassicalSaddlePoint A₁ (Matrix.fromRows B₁ B₂) (Matrix.fromRows B₁ B₂)
      (Matrix.fromBlocks (0 : Matrix n₂ n₂ ℝ) 0 0 0) :=
  ⟨by simpa only [Fintype.card_sum] using card_add_le_of_isS3Arrow_zero h⟩

/-- Dimension condition of Definition 1 (`IsClassicalSaddlePoint`) holds for $\mathcal{K}$
whenever `n₃ ≤ n₁ + n₂` (which follows from `[C1]` $n_3 \le n_1$). -/
theorem isClassicalSaddlePoint_of_isS3Tridiag {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₃ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ} (h : IsS3Tridiag A₁ A₃ A₂ B₁ B₂ᵀ) :
    IsClassicalSaddlePoint (Matrix.fromBlocks A₁ 0 0 A₂) (Matrix.fromCols B₁ B₂)
      (Matrix.fromCols B₁ B₂) A₃ :=
  ⟨by simpa only [Fintype.card_sum] using h.card_le₂.trans (Nat.le_add_right _ _)⟩

/-- Conjugating $\mathcal{K}$ by $\Pi_{(23)}$ yields $\mathcal{T}$ with transposed second
constraint block. -/
theorem kMatrix_conj_blockPerm₂₃ {n₁ n₂ n₃ R : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [NonAssocRing R] (A₁ : Matrix n₁ n₁ R)
    (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R) (B₁ : Matrix n₃ n₁ R) (B₂ : Matrix n₃ n₂ R) :
    (blockPerm₂₃ R n₁ n₂ n₃)ᵀ * kMatrix A₁ A₂ A₃ B₁ B₂ * blockPerm₂₃ R n₁ n₂ n₃ =
      tridiagMatrix A₁ A₃ A₂ B₁ B₂ᵀ := by
  simp [kMatrix_def, tridiagMatrix_def, blockPerm₂₃_def, Matrix.fromBlocks3_transpose,
    Matrix.fromBlocks3_mul]

/-- Inverse conjugation recovering $\mathcal{K}$ from $\mathcal{T}$ via $\Pi_{(23)}$. -/
theorem tridiagMatrix_conj_blockPerm₂₃ {n₁ n₂ n₃ R : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [NonAssocRing R] (A₁ : Matrix n₁ n₁ R)
    (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R) (B₁ : Matrix n₃ n₁ R) (B₂ : Matrix n₃ n₂ R) :
    blockPerm₂₃ R n₁ n₂ n₃ * tridiagMatrix A₁ A₃ A₂ B₁ B₂ᵀ * (blockPerm₂₃ R n₁ n₂ n₃)ᵀ =
      kMatrix A₁ A₂ A₃ B₁ B₂ := by
  simp [kMatrix_def, tridiagMatrix_def, blockPerm₂₃_def, Matrix.fromBlocks3_transpose,
    Matrix.fromBlocks3_mul]

private lemma isUnit_conj_blockPerm₂₃ {n₁ n₂ n₃ R : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Semiring R]
    {M : Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) R} (hM : IsUnit M) :
    IsUnit ((blockPerm₂₃ R n₁ n₂ n₃)ᵀ * M * blockPerm₂₃ R n₁ n₂ n₃) := by
  rcases hM with ⟨u, rfl⟩
  have hmul : ∀ {X Y : Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) R}, X * Y = 1 →
      ((blockPerm₂₃ R n₁ n₂ n₃)ᵀ * X * blockPerm₂₃ R n₁ n₂ n₃) *
        ((blockPerm₂₃ R n₁ n₂ n₃)ᵀ * Y * blockPerm₂₃ R n₁ n₂ n₃) = 1 := fun {X Y} hXY ↦ by
    calc _ = (blockPerm₂₃ R n₁ n₂ n₃)ᵀ *
          (X * (blockPerm₂₃ R n₁ n₂ n₃ * (blockPerm₂₃ R n₁ n₂ n₃)ᵀ) * Y) *
          blockPerm₂₃ R n₁ n₂ n₃ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [blockPerm₂₃_mul_transpose_self, Matrix.mul_one, hXY, Matrix.mul_one,
          blockPerm₂₃_transpose_mul_self]
  exact ⟨⟨_, _, hmul u.val_inv, hmul u.inv_val⟩, rfl⟩

/-- Nonsingularity of $\mathcal{K}$ is equivalent to nonsingularity of $\mathcal{T}$. -/
theorem isUnit_kMatrix_iff {n₁ n₂ n₃ R : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Ring R] (A₁ : Matrix n₁ n₁ R)
    (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R) (B₁ : Matrix n₃ n₁ R) (B₂ : Matrix n₃ n₂ R) :
    IsUnit (kMatrix A₁ A₂ A₃ B₁ B₂) ↔ IsUnit (tridiagMatrix A₁ A₃ A₂ B₁ B₂ᵀ) := by
  refine ⟨fun h ↦ by rw [← kMatrix_conj_blockPerm₂₃]; exact isUnit_conj_blockPerm₂₃ h, fun h ↦ ?_⟩
  have h' := isUnit_conj_blockPerm₂₃ (n₁ := n₁) (n₂ := n₃) (n₃ := n₂) h
  rwa [blockPerm₂₃_transpose, ← blockPerm₂₃_transpose n₁ n₂ n₃, tridiagMatrix_conj_blockPerm₂₃]
    at h'

/-- Characterization of $\mathcal{S}^3$ membership of `tridiagMatrix A₁ A₃ A₂ B₁ B₂ᵀ` in terms of
`kMatrix A₁ A₂ A₃ B₁ B₂`. -/
theorem isS3Tridiag_of_kMatrix_iff {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (A₃ : Matrix n₃ n₃ ℝ) (B₁ : Matrix n₃ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    IsS3Tridiag A₁ A₃ A₂ B₁ B₂ᵀ ↔ 0 < Fintype.card n₁ ∧ Fintype.card n₂ ≤ Fintype.card n₁ ∧
      Fintype.card n₃ ≤ Fintype.card n₁ ∧ A₁.PosDef ∧ A₂.PosSemidef ∧ A₃.PosSemidef ∧
      IsUnit (kMatrix A₁ A₂ A₃ B₁ B₂) := by
  rw [isUnit_kMatrix_iff]
  exact ⟨fun ⟨hpos, h₃, h₂, hpd, hp₃, hp₂, hu⟩ ↦ ⟨hpos, h₂, h₃, hpd, hp₂, hp₃, hu⟩,
    fun ⟨hpos, h₂, h₃, hpd, hp₂, hp₃, hu⟩ ↦ ⟨hpos, h₃, h₂, hpd, hp₃, hp₂, hu⟩⟩

/-! ### Representative Application Transformations, KKT Models, and $\mathcal{S}^3$ Membership -/

/-- Block-(2,3) permutation `(y, u, λ) ↦ (y, λ, u)` transforms the PDE-constrained optimization KKT
matrix into `tridiagMatrix C 0 (β • R_reg) K Lᵀ`. -/
theorem pdeco_conj_blockPerm₂₃ {n₁ n₂ n₃ R : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Ring R] (C : Matrix n₁ n₁ R)
    (R_reg : Matrix n₂ n₂ R) (K : Matrix n₃ n₁ R) (L : Matrix n₃ n₂ R) (β : R) :
    (blockPerm₂₃ R n₁ n₂ n₃)ᵀ * Matrix.fromBlocks3 C 0 Kᵀ 0 (β • R_reg) Lᵀ K L 0 *
        blockPerm₂₃ R n₁ n₂ n₃ = tridiagMatrix C 0 (β • R_reg) K Lᵀ := by
  simp [tridiagMatrix_def, blockPerm₂₃_def, Matrix.fromBlocks3_transpose, Matrix.fromBlocks3_mul]

/-- Under `C ≻ 0`, `R_reg ≻ 0`, `β > 0`, full row rank of `K`, and `card n₂ ≤ card n₁`, the
reordered PDE-constrained optimization system `\label{eq:pdeco_gen_2sp}` lies in $\mathcal{S}^3$
without requiring full row rank of `Lᵀ`. -/
theorem isS3Tridiag_pdeco_general {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₁]
    {C : Matrix n₁ n₁ ℝ} {R_reg : Matrix n₂ n₂ ℝ} {K : Matrix n₃ n₁ ℝ} (L : Matrix n₃ n₂ ℝ)
    {β : ℝ} (h₂₁ : Fintype.card n₂ ≤ Fintype.card n₁) (hC : C.PosDef) (hR : R_reg.PosDef)
    (hβ : 0 < β) (hK : K.HasFullRowRank) :
    IsS3Tridiag C 0 (β • R_reg) K Lᵀ := by
  have hS₁ : (tridiagSchur₁ C (0 : Matrix n₃ n₃ ℝ) K).PosDef :=
    posDef_tridiagSchur₁ hC Matrix.PosSemidef.zero hK
  have hS₂ : (tridiagSchur₂ C (0 : Matrix n₃ n₃ ℝ) (β • R_reg) K Lᵀ).PosDef := by
    rw [tridiagSchur₂_def, transpose_transpose]
    exact (posDef_smul_of_pos hR hβ).add_posSemidef (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
        hS₁.inv.posSemidef.mul_mul_conjTranspose_same Lᵀ)
  have hU := (posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix hC Matrix.PosSemidef.zero
    (posDef_smul_of_pos hR hβ).posSemidef hK).mp hS₂
  exact ⟨Fintype.card_pos, card_le_of_hasFullRowRank hK, h₂₁, hC, Matrix.PosSemidef.zero,
    (posDef_smul_of_pos hR hβ).posSemidef, hU⟩

/-- Distributed-control PDE-constrained optimization (§2.1.1, lines 267–274): block-(2,3)
reordering of the symmetric distributed-control KKT matrix with `C = M`, `R = M`, `L = -M`, and
symmetric `M, K` produces `tridiagMatrix M 0 (β • M) K (-M)`. -/
theorem pdeco_distributed_eq_tridiagMatrix {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {M K : Matrix n n R} (hMs : M.IsSymm) (β : R) :
    (blockPerm₂₃ R n n n)ᵀ * Matrix.fromBlocks3 M 0 Kᵀ 0 (β • M) (-M) K (-M) 0 *
        blockPerm₂₃ R n n n = tridiagMatrix M 0 (β • M) K (-M) := by
  have h1 := pdeco_conj_blockPerm₂₃ M M K (-M) β
  simpa only [transpose_neg, hMs.eq] using h1

/-- Under `M ≻ 0`, invertible `K`, and `β > 0`, the reordered distributed-control matrix belongs
to $\mathcal{S}^3$ (`IsS3Tridiag`). -/
theorem isS3Tridiag_pdeco_distributed {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M K : Matrix n n ℝ} (hM : M.PosDef) {β : ℝ} (hβ : 0 < β) (hK : IsUnit K) :
    IsS3Tridiag M 0 (β • M) K (-M) := by
  have hKt : IsUnit Kᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact hK
  have hKr : K.HasFullRowRank := by
    rw [hasFullRowRank_iff_transpose_mulVec_zero]; intro y hy
    exact mulVec_injective_of_isUnit hKt (hy.trans (mulVec_zero _).symm)
  have hMr : (-M).HasFullRowRank := hasFullRowRank_neg <| by
    rw [hasFullRowRank_iff_transpose_mulVec_zero]; intro y hy
    rw [hM.1.isSymm.eq] at hy
    exact mulVec_injective_of_isUnit hM.isUnit (hy.trans (mulVec_zero _).symm)
  exact isS3Tridiag_of_hasFullRowRank hM Matrix.PosSemidef.zero
    (posDef_smul_of_pos hM hβ).posSemidef hKr hMr

/-- The literal negated distributed-control display in §2.1.1 (lines 269–273) with symmetric `M, K`
equals `tridiagMatrix M 0 (-(β • M)) K (-M)`. -/
theorem pdeco_distributed_negated_eq {n R : Type*} [Ring R]
    {M K : Matrix n n R} (hMs : M.IsSymm) (hKs : K.IsSymm) (β : R) :
    Matrix.fromBlocks3 M K 0 K 0 (-M) 0 (-M) (-(β • M)) =
      tridiagMatrix M 0 (-(β • M)) K (-M) := by
  rw [tridiagMatrix_def, hKs.eq]; simp [hMs.eq]


/-- Constrained weighted least-squares (§2.1.2, lines 278–304): KKT matrix equals
`tridiagMatrix 1 0 0 Gᵀ E`. -/
theorem constrainedWLS_eq_tridiagMatrix {n₁ n₂ n₃ R : Type*} [DecidableEq n₁] [AddGroup R] [One R]
    (G : Matrix n₁ n₂ R) (E : Matrix n₃ n₂ R) :
    Matrix.fromBlocks3 (1 : Matrix n₁ n₁ R) G 0 Gᵀ 0 Eᵀ 0 E 0 =
      tridiagMatrix 1 0 0 Gᵀ E := by
  simp [tridiagMatrix_def]

/-- When `G` has full column rank (`Gᵀ.HasFullRowRank`) and `E` has full row rank, the
constrained WLS system belongs to $\mathcal{S}^3$ (`IsS3Tridiag`). -/
theorem isS3Tridiag_constrainedWLS {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₁]
    {G : Matrix n₁ n₂ ℝ} {E : Matrix n₃ n₂ ℝ}
    (hG : Gᵀ.HasFullRowRank) (hE : E.HasFullRowRank) :
    IsS3Tridiag (1 : Matrix n₁ n₁ ℝ) 0 0 Gᵀ E :=
  isS3Tridiag_of_hasFullRowRank Matrix.PosDef.one Matrix.PosSemidef.zero Matrix.PosSemidef.zero
    hG hE

/-- Dual-dual finite element system (§2.1.3, lines 308–317) equals `tridiagMatrix A 0 0 B₁ B`. -/
theorem dualDualFEM_eq_tridiagMatrix {n₁ n₂ n₃ R : Type*} [AddGroup R]
    (A : Matrix n₁ n₁ R) (B₁ : Matrix n₂ n₁ R) (B : Matrix n₃ n₂ R) :
    Matrix.fromBlocks3 A B₁ᵀ 0 B₁ 0 Bᵀ 0 B 0 = tridiagMatrix A 0 0 B₁ B := by
  simp [tridiagMatrix_def]

/-- Under `A ≻ 0` and full row rank of `B₁, B`, the dual-dual FEM matrix lies in
$\mathcal{S}^3$. -/
theorem isS3Tridiag_dualDualFEM {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₁]
    {A : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₂ n₁ ℝ} {B : Matrix n₃ n₂ ℝ}
    (hA : A.PosDef) (hB₁ : B₁.HasFullRowRank) (hB : B.HasFullRowRank) :
    IsS3Tridiag A 0 0 B₁ B :=
  isS3Tridiag_of_hasFullRowRank hA Matrix.PosSemidef.zero Matrix.PosSemidef.zero hB₁ hB

/-- BETI block system (§2.1.4, lines 348–368) equals `tridiagMatrix V D 0 (-Kᵀ) B`. -/
theorem beti_eq_tridiagMatrix {n₁ n₂ n₃ R : Type*} [AddGroup R]
    (V : Matrix n₁ n₁ R) (D : Matrix n₂ n₂ R) (K : Matrix n₁ n₂ R) (B : Matrix n₃ n₂ R) :
    Matrix.fromBlocks3 V (-K) 0 (-Kᵀ) (-D) Bᵀ 0 B 0 = tridiagMatrix V D 0 (-Kᵀ) B := by
  simp [tridiagMatrix_def]

/-- When `V ≻ 0`, `D ≻= 0`, `n₂, n₃ ≤ n₁`, and the BETI matrix is invertible (allowing
high nullity in `D`), it belongs to $\mathcal{S}^3$. -/
theorem isS3Tridiag_beti {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₁]
    {V : Matrix n₁ n₁ ℝ} {D : Matrix n₂ n₂ ℝ} {K : Matrix n₁ n₂ ℝ} {B : Matrix n₃ n₂ ℝ}
    (h₂₁ : Fintype.card n₂ ≤ Fintype.card n₁) (h₃₁ : Fintype.card n₃ ≤ Fintype.card n₁)
    (hV : V.PosDef) (hD : D.PosSemidef) (hU : IsUnit (tridiagMatrix V D 0 (-Kᵀ) B)) :
    IsS3Tridiag V D 0 (-Kᵀ) B :=
  ⟨Fintype.card_pos, h₂₁, h₃₁, hV, hD, Matrix.PosSemidef.zero, hU⟩

/-- Right-scaling the poroelasticity block Jacobian by $\mathrm{diag}(I, \gamma^{-1} I, -I)$ for
$\gamma \neq 0$ produces `kMatrix K (γ⁻¹ • A) P Qᵀ Bᵀ`. -/
theorem poroelasticity_mul_diag_eq_kMatrix {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] (K : Matrix n₁ n₁ ℝ)
    (A : Matrix n₂ n₂ ℝ) (P : Matrix n₃ n₃ ℝ) (Q : Matrix n₁ n₃ ℝ) (B : Matrix n₂ n₃ ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) :
    Matrix.fromBlocks3 K 0 (-Q) 0 A (-B) Qᵀ (γ • Bᵀ) P * blockDiag₃ 1 (γ⁻¹ • 1) (-1) =
      kMatrix K (γ⁻¹ • A) P Qᵀ Bᵀ := by
  simp [blockDiag₃_def, kMatrix_def, Matrix.fromBlocks3_mul, smul_smul, inv_mul_cancel₀ hγ]

/-- Permuting blocks 2 and 3 of the poroelasticity Jacobian and right-scaling by
$\Lambda = \mathrm{diag}(I, -I, \gamma^{-1} I)$ for $\gamma \neq 0$ yields
`tridiagMatrix K P (γ⁻¹ • A) Qᵀ B`. -/
theorem poroelasticity_perm_mul_diag {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] (K : Matrix n₁ n₁ ℝ) (A : Matrix n₂ n₂ ℝ)
    (P : Matrix n₃ n₃ ℝ) (Q : Matrix n₁ n₃ ℝ) (B : Matrix n₂ n₃ ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    ((blockPerm₂₃ ℝ n₁ n₂ n₃)ᵀ * Matrix.fromBlocks3 K 0 (-Q) 0 A (-B) Qᵀ (γ • Bᵀ) P *
        blockPerm₂₃ ℝ n₁ n₂ n₃) * blockDiag₃ 1 (-1) (γ⁻¹ • 1) =
      tridiagMatrix K P (γ⁻¹ • A) Qᵀ B := by
  simp [blockPerm₂₃_def, blockDiag₃_def, tridiagMatrix_def, Matrix.fromBlocks3_transpose,
    Matrix.fromBlocks3_mul, smul_smul, inv_mul_cancel₀ hγ]

/-- Under `K ≻ 0`, `A ≻ 0`, `P ≻= 0`, `γ > 0`, size dominance of `K`, and either full row rank
of `Qᵀ` or `P ≻ 0`, the permuted and scaled poroelasticity system lies in $\mathcal{S}^3$
(`IsS3Tridiag`). -/
theorem isS3Tridiag_poroelasticity {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₁]
    {K : Matrix n₁ n₁ ℝ} {A : Matrix n₂ n₂ ℝ} {P : Matrix n₃ n₃ ℝ}
    (Q : Matrix n₁ n₃ ℝ) (B : Matrix n₂ n₃ ℝ) {γ : ℝ}
    (h₃₁ : Fintype.card n₃ ≤ Fintype.card n₁) (h₂₁ : Fintype.card n₂ ≤ Fintype.card n₁)
    (hK : K.PosDef) (hA : A.PosDef) (hP : P.PosSemidef) (hγ : 0 < γ)
    (hsuff : Qᵀ.HasFullRowRank ∨ P.PosDef) :
    IsS3Tridiag K P (γ⁻¹ • A) Qᵀ B := by
  have hS₁ : (tridiagSchur₁ K P Qᵀ).PosDef := by
    rcases hsuff with hQt | hPpd
    · exact posDef_tridiagSchur₁ hK hP hQt
    · rw [tridiagSchur₁_def, transpose_transpose]
      exact hPpd.add_posSemidef (by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
          hK.inv.posSemidef.mul_mul_conjTranspose_same Qᵀ)
  have hA₃ : (γ⁻¹ • A).PosDef := posDef_smul_of_pos hA (inv_pos.mpr hγ)
  have hS₂ : (tridiagSchur₂ K P (γ⁻¹ • A) Qᵀ B).PosDef := by
    rw [tridiagSchur₂_def]
    exact hA₃.add_posSemidef (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS₁.inv.posSemidef.mul_mul_conjTranspose_same B)
  have hU := (posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix_of_posDef_tridiagSchur₁ hK hP
    hA₃.posSemidef hS₁).mp hS₂
  exact ⟨Fintype.card_pos, h₃₁, h₂₁, hK, hP, hA₃.posSemidef, hU⟩

/-- Liquid crystal director system (§2.2.1, lines 413–429) equals `arrowMatrix A 0 C Bᵀ Dᵀ`. -/
theorem liquidCrystal_eq_arrowMatrix {n₁ n₂ n₃ R : Type*} [AddGroup R]
    (A : Matrix n₁ n₁ R) (C : Matrix n₃ n₃ R) (B : Matrix n₁ n₂ R) (D : Matrix n₁ n₃ R) :
    Matrix.fromBlocks3 A B D Bᵀ 0 0 Dᵀ 0 (-C) = arrowMatrix A 0 C Bᵀ Dᵀ := by
  simp [arrowMatrix_def]

/-- Even when `Dᵀ` is rank-deficient (e.g. nullity 1 in liquid crystal modeling), `A ≻ 0`,
`C ≻ 0`, full row rank of `Bᵀ`, and `n₃ ≤ n₁` suffice for `IsS3Arrow A 0 C Bᵀ Dᵀ`. -/
theorem isS3Arrow_liquidCrystal {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₁]
    {A : Matrix n₁ n₁ ℝ} {C : Matrix n₃ n₃ ℝ} {B : Matrix n₁ n₂ ℝ} {D : Matrix n₁ n₃ ℝ}
    (h₃₁ : Fintype.card n₃ ≤ Fintype.card n₁) (hA : A.PosDef) (hC : C.PosDef)
    (hB : Bᵀ.HasFullRowRank) :
    IsS3Arrow A 0 C Bᵀ Dᵀ := by
  have hS₁ : (arrowSchur₁ A (0 : Matrix n₂ n₂ ℝ) Bᵀ).PosDef :=
    posDef_arrowSchur₁ hA Matrix.PosSemidef.zero hB
  have hS₂ : (arrowSchur₂ A 0 C Bᵀ Dᵀ).PosDef := by
    simpa only [add_sub_cancel] using
      hC.add_posSemidef (Matrix.le_iff.mp (le_arrowSchur₂ C Dᵀ hA Matrix.PosSemidef.zero hB))
  have hU := (posDef_arrowSchur₂_iff_isUnit_arrowMatrix hA Matrix.PosSemidef.zero
    hC.posSemidef hB).mp hS₂
  exact ⟨Fintype.card_pos, card_le_of_hasFullRowRank hB, h₃₁, hA, Matrix.PosSemidef.zero,
    hC.posSemidef, hU⟩

/-- Nonsymmetric regularized interior-point Newton matrix $\mathcal{A}_{\mathrm{ipm}}$. -/
def ipmMatrix {n₁ n₂ : Type*} [DecidableEq n₁] [DecidableEq n₂] (H : Matrix n₁ n₁ ℝ)
    (J : Matrix n₂ n₁ ℝ) (x z : n₁ → ℝ) (ρ δ : ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₁) ((n₁ ⊕ n₂) ⊕ n₁) ℝ :=
  Matrix.fromBlocks3 (H + ρ • 1) Jᵀ (-1) J (-(δ • 1)) 0 (-diagonal z) 0 (-diagonal x)

theorem ipmMatrix_def {n₁ n₂ : Type*} [DecidableEq n₁] [DecidableEq n₂] (H : Matrix n₁ n₁ ℝ)
    (J : Matrix n₂ n₁ ℝ) (x z : n₁ → ℝ) (ρ δ : ℝ) : ipmMatrix H J x z ρ δ =
      Matrix.fromBlocks3 (H + ρ • 1) Jᵀ (-1) J (-(δ • 1)) 0 (-diagonal z) 0 (-diagonal x) := by
  rfl

/-- Block-diagonal scaling matrix $\mathrm{diag}(I, I, \mathrm{diag}(z)^{1/2})$ symmetrizing
$\mathcal{A}_{\mathrm{ipm}}$. -/
noncomputable def ipmScaleMatrix {n₁ n₂ : Type*} [DecidableEq n₁] [DecidableEq n₂] (z : n₁ → ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₁) ((n₁ ⊕ n₂) ⊕ n₁) ℝ :=
  blockDiag₃ 1 1 (diagonal fun i ↦ Real.sqrt (z i))

theorem ipmScaleMatrix_def {n₁ n₂ : Type*} [DecidableEq n₁] [DecidableEq n₂] (z : n₁ → ℝ) :
    ipmScaleMatrix (n₂ := n₂) z = blockDiag₃ 1 1 (diagonal fun i ↦ Real.sqrt (z i)) := by rfl

/-- Diagonal similarity transformation $D^{-1} \mathcal{A}_{\mathrm{ipm}} D$ for positive dual
iterates $z_i > 0$ symmetrizes $\mathcal{A}_{\mathrm{ipm}}$. -/
theorem ipmMatrix_similarity {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (H : Matrix n₁ n₁ ℝ) (J : Matrix n₂ n₁ ℝ) (x z : n₁ → ℝ)
    (ρ δ : ℝ) (hz : ∀ i, 0 < z i) :
    blockDiag₃ 1 1 (diagonal fun i ↦ (Real.sqrt (z i))⁻¹) *
        ipmMatrix H J x z ρ δ * ipmScaleMatrix z =
      arrowMatrix (H + ρ • 1) (δ • 1) (diagonal x) J (-diagonal fun i ↦ Real.sqrt (z i)) := by
  have hsqrt_ne : ∀ i, Real.sqrt (z i) ≠ 0 := fun i ↦ Real.sqrt_ne_zero'.mpr (hz i)
  have hzz : (fun i ↦ (Real.sqrt (z i))⁻¹ * -z i) = fun i ↦ -Real.sqrt (z i) := by
    ext i; rw [mul_neg, neg_inj]
    exact (inv_mul_eq_iff_eq_mul₀ (hsqrt_ne i)).mpr (Real.mul_self_sqrt (hz i).le).symm
  have hxx : (fun i ↦ (Real.sqrt (z i))⁻¹ * -x i * Real.sqrt (z i)) = fun i ↦ -x i := by
    ext i; rw [mul_neg, neg_mul, neg_inj, mul_right_comm, inv_mul_cancel₀ (hsqrt_ne i), one_mul]
  simp only [ipmMatrix_def, ipmScaleMatrix_def, blockDiag₃_def, arrowMatrix_def,
    Matrix.fromBlocks3_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, add_zero, zero_add, neg_zero, diagonal_neg, diagonal_transpose,
    diagonal_mul_diagonal]
  rw [hzz, hxx]

/-- Under $H \succeq 0$, $\rho, \delta > 0$, strictly positive primal-dual iterates $x_i, z_i > 0$,
and `card n₂ ≤ card n₁`, the symmetrized interior-point matrix lies in $\mathcal{S}^3$
(`IsS3Arrow`) with no rank hypothesis on $J$, and the original nonsymmetric matrix
`ipmMatrix H J x z ρ δ` is invertible. -/
theorem isS3Arrow_ipm {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    [Nonempty n₁] {H : Matrix n₁ n₁ ℝ} (J : Matrix n₂ n₁ ℝ) {x z : n₁ → ℝ} {ρ δ : ℝ}
    (h₂₁ : Fintype.card n₂ ≤ Fintype.card n₁) (hH : H.PosSemidef) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i) :
    IsS3Arrow (H + ρ • 1) (δ • 1) (diagonal x) J (-diagonal fun i ↦ Real.sqrt (z i)) ∧
      IsUnit (ipmMatrix H J x z ρ δ) := by
  have hA₁ : (H + ρ • 1).PosDef :=
    (posDef_smul_of_pos Matrix.PosDef.one hρ).posSemidef_add hH
  have hA₂ : (δ • (1 : Matrix n₂ n₂ ℝ)).PosDef := posDef_smul_of_pos Matrix.PosDef.one hδ
  have hA₃ : (diagonal x).PosDef := Matrix.PosDef.diagonal hx
  have hS₁ : (arrowSchur₁ (H + ρ • 1) (δ • 1) J).PosDef := by
    rw [arrowSchur₁_def]
    exact hA₂.add_posSemidef (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hA₁.inv.posSemidef.mul_mul_conjTranspose_same J)
  have hS₂ : (arrowSchur₂ (H + ρ • 1) (δ • 1) (diagonal x) J
      (-diagonal fun i ↦ Real.sqrt (z i))).PosDef := by
    simpa only [add_sub_cancel] using hA₃.add_posSemidef (Matrix.le_iff.mp
      (le_arrowSchur₂_of_posDef_arrowSchur₁ (diagonal x) (-diagonal fun i ↦ Real.sqrt (z i))
        hA₁ hA₂.posSemidef hS₁))
  have hU := (posDef_arrowSchur₂_iff_isUnit_arrowMatrix_of_posDef_arrowSchur₁ hA₁ hA₂.posSemidef
    hA₃.posSemidef hS₁).mp hS₂
  have hS3 : IsS3Arrow (H + ρ • 1) (δ • 1) (diagonal x) J
      (-diagonal fun i ↦ Real.sqrt (z i)) :=
    ⟨Fintype.card_pos, h₂₁, le_rfl, hA₁, hA₂.posSemidef, hA₃.posSemidef, hU⟩
  let D : Matrix ((n₁ ⊕ n₂) ⊕ n₁) ((n₁ ⊕ n₂) ⊕ n₁) ℝ := ipmScaleMatrix z
  let D_inv : Matrix ((n₁ ⊕ n₂) ⊕ n₁) ((n₁ ⊕ n₂) ⊕ n₁) ℝ :=
    blockDiag₃ 1 1 (diagonal fun i ↦ (Real.sqrt (z i))⁻¹)
  have hsqrt_ne : ∀ i, Real.sqrt (z i) ≠ 0 := fun i ↦ Real.sqrt_ne_zero'.mpr (hz i)
  have hdiag_lr :
      diagonal (fun i ↦ Real.sqrt (z i)) * diagonal (fun i ↦ (Real.sqrt (z i))⁻¹) = 1 := by
    ext i j; rw [diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hsqrt_ne i)]
    · simp [hij]
  have hdiag_rl :
      diagonal (fun i ↦ (Real.sqrt (z i))⁻¹) * diagonal (fun i ↦ Real.sqrt (z i)) = 1 := by
    ext i j; rw [diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hsqrt_ne i)]
    · simp [hij]
  have hDD : D * D_inv = 1 := by
    dsimp only [D, D_inv]
    rw [ipmScaleMatrix_def, blockDiag₃_mul, Matrix.one_mul, Matrix.one_mul, hdiag_lr,
      blockDiag₃_one]
  have hDD' : D_inv * D = 1 := by
    dsimp only [D, D_inv]
    rw [ipmScaleMatrix_def, blockDiag₃_mul, Matrix.one_mul, Matrix.one_mul, hdiag_rl,
      blockDiag₃_one]
  have hsim := ipmMatrix_similarity H J x z ρ δ hz
  have hEq : ipmMatrix H J x z ρ δ = D *
      arrowMatrix (H + ρ • 1) (δ • 1) (diagonal x) J (-diagonal fun i ↦ Real.sqrt (z i)) *
      D_inv := by
    rw [← hsim]
    calc ipmMatrix H J x z ρ δ
        = (D * D_inv) * ipmMatrix H J x z ρ δ * (D * D_inv) := by
          rw [hDD, Matrix.one_mul, Matrix.mul_one]
      _ = D * (blockDiag₃ 1 1 (diagonal fun i ↦ (Real.sqrt (z i))⁻¹) *
            ipmMatrix H J x z ρ δ * ipmScaleMatrix z) * D_inv := by
          simp only [D, D_inv, Matrix.mul_assoc]
  have hU_ipm : IsUnit (ipmMatrix H J x z ρ δ) := by
    rw [hEq]
    exact (Units.isUnit ⟨D, D_inv, hDD, hDD'⟩ |>.mul hU).mul
      (Units.isUnit ⟨D_inv, D, hDD', hDD⟩)
  exact ⟨hS3, hU_ipm⟩

/-- Under $H \succeq 0$, $\rho, \delta > 0$, strictly positive primal-dual iterates $x_i, z_i > 0$,
and `card n₂ ≤ card n₁`, the unscaled regularized interior-point matrix `ipmMatrix H J x z ρ δ`
is nonsingular. -/
theorem isUnit_ipmMatrix {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
    [DecidableEq n₂] [Nonempty n₁] {H : Matrix n₁ n₁ ℝ} (J : Matrix n₂ n₁ ℝ) {x z : n₁ → ℝ}
    {ρ δ : ℝ} (h₂₁ : Fintype.card n₂ ≤ Fintype.card n₁) (hH : H.PosSemidef) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i) :
    IsUnit (ipmMatrix H J x z ρ δ) :=
  (isS3Arrow_ipm J h₂₁ hH hρ hδ hx hz).2

/-- Swapping blocks 1 and 2 and negating the second block-row transforms the discrete Stokes–Darcy
operator into `arrowMatrix A_f A_p 0 (-A_Γᵀ) B_f`. -/
theorem stokesDarcy_transform {n₁ n₂ n₃ R : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Ring R] (A_p : Matrix n₁ n₁ R)
    (A_f : Matrix n₂ n₂ R) (A_Γ : Matrix n₂ n₁ R) (B_f : Matrix n₃ n₂ R) :
    Matrix.fromBlocks3 0 (1 : Matrix n₂ n₂ R) 0 (-1 : Matrix n₁ n₁ R) 0 0 0 0
          (1 : Matrix n₃ n₃ R) *
        Matrix.fromBlocks3 A_p A_Γᵀ 0 (-A_Γ) A_f B_fᵀ 0 B_f 0 *
        Matrix.fromBlocks3 0 (1 : Matrix n₁ n₁ R) 0 (1 : Matrix n₂ n₂ R) 0 0 0 0
          (1 : Matrix n₃ n₃ R) =
      arrowMatrix A_f A_p 0 (-A_Γᵀ) B_f := by
  simp [arrowMatrix_def, Matrix.fromBlocks3_mul]

/-- Under `A_p ≻ 0`, `A_f ≻ 0`, `card n₁ ≤ card n₂`, and full row rank of `B_f`, the
transformed Stokes–Darcy system `arrowMatrix A_f A_p 0 (-A_Γᵀ) B_f` belongs to $\mathcal{S}^3$
without any rank assumption on the interface coupling `A_Γ` (§2.2.3, lines 505–521). -/
theorem isS3Arrow_stokesDarcy {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₂]
    {A_p : Matrix n₁ n₁ ℝ} {A_f : Matrix n₂ n₂ ℝ} (A_Γ : Matrix n₂ n₁ ℝ) {B_f : Matrix n₃ n₂ ℝ}
    (h₁₂ : Fintype.card n₁ ≤ Fintype.card n₂) (hAp : A_p.PosDef) (hAf : A_f.PosDef)
    (hBf : B_f.HasFullRowRank) :
    IsS3Arrow A_f A_p 0 (-A_Γᵀ) B_f := by
  let S₁ := arrowSchur₁ A_f A_p (-A_Γᵀ)
  have hS₁ : S₁.PosDef := by
    rw [show S₁ = A_p + (-A_Γᵀ) * A_f⁻¹ * (-A_Γᵀ)ᵀ from arrowSchur₁_def _ _ _]
    exact hAp.add_posSemidef (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hAf.inv.posSemidef.mul_mul_conjTranspose_same (-A_Γᵀ))
  let W := arrowW A_f A_p (-A_Γᵀ)
  have hW_psd : W.PosSemidef := posSemidef_arrowW_of_posDef_arrowSchur₁ hAf hAp.posSemidef hS₁
  have hW_unit : IsUnit W := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero W.mulVecLin).mpr fun z hz ↦ ?_
    change W *ᵥ z = 0 at hz
    let X : Matrix n₁ n₂ ℝ := (-A_Γᵀ) * hAf.invSqrt
    have hXt : Xᵀ = hAf.invSqrt * (-A_Γᵀ)ᵀ := by
      rw [transpose_mul, hAf.isSymm_invSqrt.eq]
    have hS₁_eq : S₁ = A_p + X * Xᵀ := by
      dsimp only [S₁, X]
      rw [arrowSchur₁_def, hXt, ← hAf.invSqrt_mul_invSqrt]
      simp only [Matrix.mul_assoc]
    have hW_eq : W = 1 - Xᵀ * S₁⁻¹ * X := by
      rw [show W = 1 - arrowQ A_f A_p (-A_Γᵀ) from arrowW_def _ _ _, arrowQ_def,
        ← hAf.invSqrt_def, hXt]
      simp only [X, S₁, Matrix.mul_assoc]
    let u : n₁ → ℝ := S₁⁻¹ *ᵥ (X *ᵥ z)
    have hzu : z = Xᵀ *ᵥ u := by
      rw [hW_eq, sub_mulVec, one_mulVec, sub_eq_zero] at hz
      simpa only [u, mulVec_mulVec, Matrix.mul_assoc] using hz
    have hSu : S₁ *ᵥ u = X *ᵥ z := by
      have _ := hS₁.isUnit.invertible
      rw [show u = S₁⁻¹ *ᵥ (X *ᵥ z) from rfl, mulVec_mulVec, mul_inv_of_invertible, one_mulVec]
    have hXX : X *ᵥ z = (X * Xᵀ) *ᵥ u := by
      calc X *ᵥ z = X *ᵥ (Xᵀ *ᵥ u) := congr_arg (X *ᵥ ·) hzu
        _ = (X * Xᵀ) *ᵥ u := mulVec_mulVec _ _ _
    have hApu : A_p *ᵥ u = 0 := by
      have h1 : A_p *ᵥ u + X *ᵥ z = X *ᵥ z := by
        calc A_p *ᵥ u + X *ᵥ z
            = A_p *ᵥ u + (X * Xᵀ) *ᵥ u := by rw [hXX]
          _ = S₁ *ᵥ u := by rw [← add_mulVec, hS₁_eq]
          _ = X *ᵥ z := hSu
      exact add_right_cancel (by simpa only [zero_add] using h1)
    have hu0 : u = 0 := mulVec_injective_of_isUnit hAp.isUnit (hApu.trans (mulVec_zero _).symm)
    rw [hzu, hu0, mulVec_zero]
  have hW_pd : W.PosDef := hW_psd.posDef_iff_isUnit.mpr hW_unit
  have hS₂ : (arrowSchur₂ A_f A_p 0 (-A_Γᵀ) B_f).PosDef := by
    rw [arrowSchur₂_eq_add_mul_arrowW hAf A_p 0 (-A_Γᵀ) B_f, zero_add, ← hAf.invSqrt_def]
    simpa only [Matrix.mul_assoc, transpose_mul, hAf.isSymm_invSqrt.eq] using
      (hBf.mul_right_of_isUnit hAf.isUnit_invSqrt).posDef_mul_mul_transpose hW_pd
  have hU := (posDef_arrowSchur₂_iff_isUnit_arrowMatrix_of_posDef_arrowSchur₁ hAf hAp.posSemidef
    Matrix.PosSemidef.zero hS₁).mp hS₂
  exact ⟨Fintype.card_pos, h₁₂, card_le_of_hasFullRowRank hBf, hAf, hAp.posSemidef,
    Matrix.PosSemidef.zero, hU⟩

/-- Magma/mantle dynamics block system (§2.2.4, lines 525–551) equals
`arrowMatrix (η • K) (k • C) (ζ⁻¹ • Q) G G`. -/
theorem magmaMantle_eq_arrowMatrix {n₁ n₂ R : Type*} [Field R] (K : Matrix n₁ n₁ R)
    (C Q : Matrix n₂ n₂ R) (G : Matrix n₂ n₁ R) (η k ζ : R) :
    Matrix.fromBlocks3 (η • K) Gᵀ Gᵀ G (-(k • C)) 0 G 0 (-(ζ⁻¹ • Q)) =
      arrowMatrix (η • K) (k • C) (ζ⁻¹ • Q) G G := by
  simp [arrowMatrix_def]

/-- Even though the two off-diagonal blocks `G, G` have identical ranges, `A₃ = ζ⁻¹ • Q ≻ 0`
yields `IsS3Arrow (η • K) (k • C) (ζ⁻¹ • Q) G G` whenever `η, ζ > 0`, `k ≥ 0`, `K, Q ≻ 0`,
`C ≻= 0`, and `G` has full row rank. -/
theorem isS3Arrow_magmaMantle {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [Nonempty n₁]
    {K : Matrix n₁ n₁ ℝ} {C Q : Matrix n₂ n₂ ℝ} {G : Matrix n₂ n₁ ℝ} {η k ζ : ℝ}
    (hη : 0 < η) (hk : 0 ≤ k) (hζ : 0 < ζ) (hK : K.PosDef) (hC : C.PosSemidef)
    (hQ : Q.PosDef) (hG : G.HasFullRowRank) :
    IsS3Arrow (η • K) (k • C) (ζ⁻¹ • Q) G G :=
  isS3Arrow_of_posDef₃_or_disjoint_range (posDef_smul_of_pos hK hη)
    (posSemidef_smul_of_nonneg hC hk) (posDef_smul_of_pos hQ (inv_pos.mpr hζ)).posSemidef hG hG
    (Or.inl (posDef_smul_of_pos hQ (inv_pos.mpr hζ)))

/-- Flow in fractured porous media (§2.2.5, lines 553–574) equals
`arrowMatrix M_c 0 T B C`. -/
theorem fracturedPorousMedia_eq_arrowMatrix {n₁ n₂ n₃ R : Type*} [AddGroup R]
    (M_c : Matrix n₁ n₁ R) (T : Matrix n₃ n₃ R) (B : Matrix n₂ n₁ R) (C : Matrix n₃ n₁ R) :
    Matrix.fromBlocks3 M_c Bᵀ Cᵀ B 0 0 C 0 (-T) = arrowMatrix M_c 0 T B C := by
  simp [arrowMatrix_def]

/-- Under `M_c ≻ 0`, `T ≻= 0`, full row rank of `B, C`, and either `T ≻ 0` or disjoint
row spaces, the fractured porous media matrix belongs to $\mathcal{S}^3$. -/
theorem isS3Arrow_fracturedPorousMedia {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₁]
    {M_c : Matrix n₁ n₁ ℝ} {T : Matrix n₃ n₃ ℝ} {B : Matrix n₂ n₁ ℝ} {C : Matrix n₃ n₁ ℝ}
    (hM : M_c.PosDef) (hT : T.PosSemidef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (hsuff : T.PosDef ∨ LinearMap.range Bᵀ.mulVecLin ⊓ LinearMap.range Cᵀ.mulVecLin = ⊥) :
    IsS3Arrow M_c 0 T B C :=
  isS3Arrow_of_posDef₃_or_disjoint_range hM Matrix.PosSemidef.zero hT hB hC hsuff

end Papers.arxiv_2605_14157
