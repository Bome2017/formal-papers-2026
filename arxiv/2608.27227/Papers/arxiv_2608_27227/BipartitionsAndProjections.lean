module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Fei, Jiangying Luo, "Rank-Three
   Projections and Minimal Multiplicity Bipartitions of Path Complements", arXiv:2608.27227
   (v1), https://arxiv.org/abs/2608.27227v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Projections, Parseval Frames, and Multiplicity Bipartitions

This module formalizes Section 1 and Proposition 2.1 of Section 2 of Jintao Fei and Jiangying Luo,
*"Rank-Three Projections and Minimal Multiplicity Bipartitions of Path Complements"*
(`arXiv:2608.27227v1`):

1. **Parseval frames, orthogonal projection realizations, and achievable multiplicity
   bipartitions**:
   - `IsParsevalFrameMatrix G r U`: `Uᵀ * U = 1` and `U * Uᵀ ∈ G.symmPattern ℝ`, bridged directly
     to `Matrix.IsTightFrameMatrix Uᵀ 1`, `FiniteFrame.IsParseval ℝ (Matrix.frameCol Uᵀ)`, and
     `Matrix.gram ℝ (Matrix.frameCol Uᵀ)`.
   - `IsOrthogonalProjectionRealization G r P`: `P ∈ G.symmPattern ℝ`, `P.IsSymm`, `P * P = P`,
     and `P.rank = r`.
   - `IsAchievableBipartition G k`: `1 ≤ k ≤ Fintype.card V / 2` and `G` admits a real symmetric
     realization `A ∈ G.symmPattern ℝ` with two distinct eigenvalues `lam ≠ mu` whose eigenspaces
     have dimensions `Fintype.card V - k` and `k` (for real symmetric matrices, geometric
     multiplicity equals algebraic multiplicity).
   - `minMultiplicityBipartition G` and `minMultiplicityBipartition? G`: the minimum achievable
     smaller multiplicity `MB(G)` and its partial variant defined strictly when
     `G.minDistinctEigenvalues = 2` (matching the convention of Section 1 and Section 5; note that
     for `G ≠ ⊥`, admitting an achievable bipartition automatically forces
     `G.minDistinctEigenvalues = 2`).
2. **Proposition 2.1 (`\label{prop:projection}`, projection–frame equivalence)**:
   - Equivalence between achievable multiplicity bipartitions `[n - r, r]`, rank-`r` orthogonal
     projections in `G.symmPattern ℝ`, and `n × r` Parseval frame matrices `U` with `Uᵀ * U = 1`
     and `U * Uᵀ ∈ G.symmPattern ℝ`.
   - Exact spectrum `{0, 1}` and eigenspace dimensions `n - r` and `r` for `U * Uᵀ`
     (`parsevalFrameMatrix_projection_spec`), fundamental `sInf` properties of `MB(G)`, and
     invariance under graph isomorphism (`Iso.isAchievableBipartition_iff`,
     `Iso.minMultiplicityBipartition_eq`, `Iso.minMultiplicityBipartition?_eq`).

## Main declarations

- **Definitions and bridges**:
  `IsParsevalFrameMatrix`, `isParsevalFrameMatrix_def`, `isParsevalFrameMatrix_iff`,
  `IsParsevalFrameMatrix.transpose_mul_self`, `IsParsevalFrameMatrix.mul_transpose_mem`,
  `frameCol_transpose_eq_toLp`, `gram_frameCol_transpose`, `gram_toLp_rows_eq_mul_transpose`,
  `transpose_mul_self_eq_one_iff_isTightFrameMatrix`,
  `transpose_mul_self_eq_one_iff_finiteFrame_isParseval`,
  `isParsevalFrameMatrix_iff_isTightFrameMatrix`,
  `isParsevalFrameMatrix_iff_finiteFrame_isParseval`,
  `IsOrthogonalProjectionRealization`, `isOrthogonalProjectionRealization_def`,
  `isOrthogonalProjectionRealization_iff`,
  `IsAchievableBipartition`, `isAchievableBipartition_def`, `isAchievableBipartition_iff`,
  `minMultiplicityBipartition`, `minMultiplicityBipartition_def`,
  `minMultiplicityBipartition?`, `minMultiplicityBipartition?_def`,
  `minMultiplicityBipartition?_eq_some_of_eq_two`, `minMultiplicityBipartition?_eq_none_of_ne_two`,
  `minMultiplicityBipartition?_eq_none_iff`, `minMultiplicityBipartition?_eq_some_iff`.
- **Projection–frame equivalence and `MB(G)` properties**:
  `mul_transpose_self_isSymm`, `mul_transpose_self_mul_self_of_transpose_mul_self_eq_one`,
  `injective_mulVecLin_of_transpose_mul_self_eq_one`,
  `range_mul_transpose_self_mulVecLin_of_transpose_mul_self_eq_one`,
  `rank_mul_transpose_self_of_transpose_mul_self_eq_one`,
  `eigenspace_mulVecLin_one_of_mul_self_eq`, `finrank_eigenspace_mulVecLin_one_of_mul_self_eq`,
  `eigenspace_mulVecLin_zero`, `finrank_eigenspace_mulVecLin_zero`,
  `spectrum_mulVecLin_eq_zero_one_of_mul_self_eq`, `spectrum_eq_zero_one_of_mul_self_eq`,
  `eigenspace_mul_transpose_self_one`, `finrank_eigenspace_mul_transpose_self_one`,
  `eigenspace_mul_transpose_self_zero`, `finrank_eigenspace_mul_transpose_self_zero`,
  `spectrum_mul_transpose_self_mulVecLin`, `spectrum_mul_transpose_self`,
  `isOrthogonalProjectionRealization_of_two_eigenvalues`,
  `exists_transpose_mul_self_eq_one_and_mul_transpose_self_eq`,
  `isAchievableBipartition_iff_exists_orthogonalProjectionRealization`,
  `isAchievableBipartition_iff_orthogonalProjectionRealization`,
  `isAchievableBipartition_iff_exists_parsevalFrameMatrix`,
  `isAchievableBipartition_iff_parsevalFrameMatrix`,
  `parsevalFrameMatrix_projection_spec`,
  `minMultiplicityBipartition_le_of_isAchievableBipartition`,
  `le_minMultiplicityBipartition_iff`, `isAchievableBipartition_minMultiplicityBipartition`,
  `exists_isAchievableBipartition_of_minDistinctEigenvalues_eq_two`,
  `minDistinctEigenvalues_eq_two_of_isAchievableBipartition`,
  `Iso.isAchievableBipartition_iff`, `Iso.minMultiplicityBipartition_eq`,
  `Iso.minMultiplicityBipartition?_eq`.

## Source correspondence

Corresponds to `main.tex` (Section 1 and Proposition 2.1):
- Section 1 (`MB(G)` definition): `IsAchievableBipartition`, `minMultiplicityBipartition`,
  `minMultiplicityBipartition?`.
- Section 2, Proposition 2.1:
  `isAchievableBipartition_iff_exists_parsevalFrameMatrix`,
  `isAchievableBipartition_iff_parsevalFrameMatrix`,
  `isAchievableBipartition_iff_exists_orthogonalProjectionRealization`,
  `parsevalFrameMatrix_projection_spec`,
  `rank_mul_transpose_self_of_transpose_mul_self_eq_one`,
  `spectrum_mul_transpose_self_mulVecLin`,
  `finrank_eigenspace_mul_transpose_self_one`,
  `finrank_eigenspace_mul_transpose_self_zero`.

## Formalization Notes

None.
-/

public section

open Matrix SimpleGraph

namespace Papers.arxiv_2608_27227

/-! ### 1. Parseval Frames, Orthogonal Projections, and Multiplicity Bipartitions -/

section FrameBridges

variable {V : Type*}

/-- The `i`-th column of `Uᵀ` in `EuclideanSpace ℝ (Fin r)` equals `WithLp.toLp 2 (U i)`. -/
theorem frameCol_transpose_eq_toLp {r : ℕ} (U : Matrix V (Fin r) ℝ) (i : V) :
    Matrix.frameCol Uᵀ i = WithLp.toLp 2 (U i) :=
  rfl

/-- The Gram matrix `Matrix.gram ℝ (Matrix.frameCol Uᵀ)` of the rows of `U` equals `U * Uᵀ`. -/
theorem gram_frameCol_transpose {r : ℕ} (U : Matrix V (Fin r) ℝ) :
    Matrix.gram ℝ (Matrix.frameCol Uᵀ) = U * Uᵀ := by
  rw [Matrix.gram_frameCol_eq_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose]

/-- The Gram matrix `Matrix.gram ℝ (fun i ↦ WithLp.toLp 2 (U i))` equals `U * Uᵀ`. -/
theorem gram_toLp_rows_eq_mul_transpose {r : ℕ} (U : Matrix V (Fin r) ℝ) :
    Matrix.gram ℝ (fun i : V ↦ WithLp.toLp 2 (U i)) = U * Uᵀ :=
  gram_frameCol_transpose U

end FrameBridges

section Definitions

variable {V : Type*} [Fintype V]

/-- A real `V × Fin r` matrix `U` is a **Parseval frame matrix** for a simple graph `G` if its
columns are orthonormal (`Uᵀ * U = 1`) and its Gram projection `U * Uᵀ` has the off-diagonal
nonzero pattern of `G` (`U * Uᵀ ∈ G.symmPattern ℝ`). -/
@[expose] def IsParsevalFrameMatrix (G : SimpleGraph V) (r : ℕ) (U : Matrix V (Fin r) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ U * Uᵀ ∈ G.symmPattern ℝ

/-- Definitional expansion of `IsParsevalFrameMatrix`. -/
theorem isParsevalFrameMatrix_def (G : SimpleGraph V) (r : ℕ) (U : Matrix V (Fin r) ℝ) :
    IsParsevalFrameMatrix G r U = (Uᵀ * U = 1 ∧ U * Uᵀ ∈ G.symmPattern ℝ) :=
  rfl

/-- Characterization of `IsParsevalFrameMatrix`. -/
@[simp, grind =]
theorem isParsevalFrameMatrix_iff {G : SimpleGraph V} {r : ℕ} {U : Matrix V (Fin r) ℝ} :
    IsParsevalFrameMatrix G r U ↔ Uᵀ * U = 1 ∧ U * Uᵀ ∈ G.symmPattern ℝ :=
  Iff.rfl

/-- Orthonormal-columns property of a Parseval frame matrix `U`: `Uᵀ * U = 1`. -/
theorem IsParsevalFrameMatrix.transpose_mul_self {G : SimpleGraph V} {r : ℕ}
    {U : Matrix V (Fin r) ℝ} (hU : IsParsevalFrameMatrix G r U) :
    Uᵀ * U = 1 :=
  hU.1

/-- Pattern membership of a Parseval frame matrix `U`: `U * Uᵀ ∈ G.symmPattern ℝ`. -/
theorem IsParsevalFrameMatrix.mul_transpose_mem {G : SimpleGraph V} {r : ℕ}
    {U : Matrix V (Fin r) ℝ} (hU : IsParsevalFrameMatrix G r U) :
    U * Uᵀ ∈ G.symmPattern ℝ :=
  hU.2

/-- Orthonormality `Uᵀ * U = 1` of columns of `U` is equivalent to `Matrix.IsTightFrameMatrix Uᵀ 1`
in the sense of `PaperLib.Analysis.EquiangularTightFrame.Basic`. -/
theorem transpose_mul_self_eq_one_iff_isTightFrameMatrix {r : ℕ} (U : Matrix V (Fin r) ℝ) :
    Uᵀ * U = 1 ↔ Matrix.IsTightFrameMatrix Uᵀ 1 := by
  rw [Matrix.isTightFrameMatrix_iff, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose]
  simp [zero_lt_one]

/-- Orthonormality `Uᵀ * U = 1` of columns of `U` is equivalent to `FiniteFrame.IsParseval` for
the row family `Matrix.frameCol Uᵀ` in `EuclideanSpace ℝ (Fin r)`. -/
theorem transpose_mul_self_eq_one_iff_finiteFrame_isParseval {r : ℕ} (U : Matrix V (Fin r) ℝ) :
    Uᵀ * U = 1 ↔ FiniteFrame.IsParseval ℝ (Matrix.frameCol Uᵀ) := by
  rw [transpose_mul_self_eq_one_iff_isTightFrameMatrix,
    ← Matrix.isTightFrame_frameCol_iff_isTightFrameMatrix,
    ← FiniteFrame.isTight_iff_isTightFrame,
    ← FiniteFrame.isParseval_iff_isTight_one]

/-- Characterization of `IsParsevalFrameMatrix` via canonical `Matrix.IsTightFrameMatrix`. -/
theorem isParsevalFrameMatrix_iff_isTightFrameMatrix {G : SimpleGraph V} {r : ℕ}
    {U : Matrix V (Fin r) ℝ} :
    IsParsevalFrameMatrix G r U ↔
      Matrix.IsTightFrameMatrix Uᵀ 1 ∧ U * Uᵀ ∈ G.symmPattern ℝ := by
  rw [isParsevalFrameMatrix_iff, transpose_mul_self_eq_one_iff_isTightFrameMatrix]

/-- Characterization of `IsParsevalFrameMatrix` via canonical `FiniteFrame.IsParseval` and
`Matrix.gram`. -/
theorem isParsevalFrameMatrix_iff_finiteFrame_isParseval {G : SimpleGraph V} {r : ℕ}
    {U : Matrix V (Fin r) ℝ} :
    IsParsevalFrameMatrix G r U ↔
      FiniteFrame.IsParseval ℝ (Matrix.frameCol Uᵀ) ∧
        Matrix.gram ℝ (Matrix.frameCol Uᵀ) ∈ G.symmPattern ℝ := by
  rw [isParsevalFrameMatrix_iff, transpose_mul_self_eq_one_iff_finiteFrame_isParseval,
    gram_frameCol_transpose]

/-- A matrix `P : Matrix V V ℝ` is a **rank-`r` orthogonal projection realization** of `G` if
`P ∈ G.symmPattern ℝ`, `P` is symmetric and idempotent (`P * P = P`), and `P.rank = r`. -/
@[expose] def IsOrthogonalProjectionRealization (G : SimpleGraph V) (r : ℕ)
    (P : Matrix V V ℝ) : Prop :=
  P ∈ G.symmPattern ℝ ∧ P.IsSymm ∧ P * P = P ∧ P.rank = r

/-- Definitional expansion of `IsOrthogonalProjectionRealization`. -/
theorem isOrthogonalProjectionRealization_def (G : SimpleGraph V) (r : ℕ) (P : Matrix V V ℝ) :
    IsOrthogonalProjectionRealization G r P =
      (P ∈ G.symmPattern ℝ ∧ P.IsSymm ∧ P * P = P ∧ P.rank = r) :=
  rfl

/-- Characterization of `IsOrthogonalProjectionRealization`. -/
@[simp, grind =]
theorem isOrthogonalProjectionRealization_iff {G : SimpleGraph V} {r : ℕ} {P : Matrix V V ℝ} :
    IsOrthogonalProjectionRealization G r P ↔
      P ∈ G.symmPattern ℝ ∧ P.IsSymm ∧ P * P = P ∧ P.rank = r :=
  Iff.rfl

/-- Pattern membership of an orthogonal projection realization. -/
theorem IsOrthogonalProjectionRealization.mem_symmPattern {G : SimpleGraph V} {r : ℕ}
    {P : Matrix V V ℝ} (hP : IsOrthogonalProjectionRealization G r P) :
    P ∈ G.symmPattern ℝ :=
  hP.1

/-- Symmetry of an orthogonal projection realization. -/
theorem IsOrthogonalProjectionRealization.isSymm {G : SimpleGraph V} {r : ℕ}
    {P : Matrix V V ℝ} (hP : IsOrthogonalProjectionRealization G r P) :
    P.IsSymm :=
  hP.2.1

/-- Idempotence of an orthogonal projection realization. -/
theorem IsOrthogonalProjectionRealization.mul_self {G : SimpleGraph V} {r : ℕ}
    {P : Matrix V V ℝ} (hP : IsOrthogonalProjectionRealization G r P) :
    P * P = P :=
  hP.2.2.1

/-- Exact rank of an orthogonal projection realization. -/
theorem IsOrthogonalProjectionRealization.rank_eq {G : SimpleGraph V} {r : ℕ}
    {P : Matrix V V ℝ} (hP : IsOrthogonalProjectionRealization G r P) :
    P.rank = r :=
  hP.2.2.2

/-- An integer `k` represents an **achievable multiplicity bipartition** `[n - k, k]` for a finite
simple graph `G` on `n = Fintype.card V` vertices if `1 ≤ k ≤ n / 2` and `G` admits a real
symmetric realization `A ∈ G.symmPattern ℝ` with two distinct eigenvalues `lam ≠ mu` whose
eigenspaces have dimensions `n - k` and `k` (equivalently, algebraic multiplicities `n - k` and
`k`, since `A` is real symmetric). Note that for `G ≠ ⊥`, existence of an achievable bipartition
automatically implies `G.minDistinctEigenvalues = 2`. -/
@[expose] def IsAchievableBipartition (G : SimpleGraph V) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ Fintype.card V / 2 ∧
    ∃ A ∈ G.symmPattern ℝ, ∃ lam mu : ℝ, lam ≠ mu ∧
      spectrum ℝ A.mulVecLin = {lam, mu} ∧
      Module.finrank ℝ (Module.End.eigenspace A.mulVecLin lam) = Fintype.card V - k ∧
      Module.finrank ℝ (Module.End.eigenspace A.mulVecLin mu) = k

/-- Definitional expansion of `IsAchievableBipartition`. -/
theorem isAchievableBipartition_def (G : SimpleGraph V) (k : ℕ) :
    IsAchievableBipartition G k =
      (1 ≤ k ∧ k ≤ Fintype.card V / 2 ∧
        ∃ A ∈ G.symmPattern ℝ, ∃ lam mu : ℝ, lam ≠ mu ∧
          spectrum ℝ A.mulVecLin = {lam, mu} ∧
          Module.finrank ℝ (Module.End.eigenspace A.mulVecLin lam) = Fintype.card V - k ∧
          Module.finrank ℝ (Module.End.eigenspace A.mulVecLin mu) = k) :=
  rfl

/-- Unfolding equivalence for `IsAchievableBipartition`. -/
@[simp, grind =]
theorem isAchievableBipartition_iff {G : SimpleGraph V} {k : ℕ} :
    IsAchievableBipartition G k ↔
      1 ≤ k ∧ k ≤ Fintype.card V / 2 ∧
        ∃ A ∈ G.symmPattern ℝ, ∃ lam mu : ℝ, lam ≠ mu ∧
          spectrum ℝ A.mulVecLin = {lam, mu} ∧
          Module.finrank ℝ (Module.End.eigenspace A.mulVecLin lam) = Fintype.card V - k ∧
          Module.finrank ℝ (Module.End.eigenspace A.mulVecLin mu) = k :=
  Iff.rfl

/-- Lower bound `1 ≤ k` from an achievable multiplicity bipartition. -/
theorem IsAchievableBipartition.one_le {G : SimpleGraph V} {k : ℕ}
    (hk : IsAchievableBipartition G k) : 1 ≤ k :=
  hk.1

/-- Upper bound `k ≤ Fintype.card V / 2` from an achievable multiplicity bipartition. -/
theorem IsAchievableBipartition.le_card_div_two {G : SimpleGraph V} {k : ℕ}
    (hk : IsAchievableBipartition G k) : k ≤ Fintype.card V / 2 :=
  hk.2.1

/-- Realization matrix witness extracted from an achievable multiplicity bipartition. -/
theorem IsAchievableBipartition.exists_realization {G : SimpleGraph V} {k : ℕ}
    (hk : IsAchievableBipartition G k) :
    ∃ A ∈ G.symmPattern ℝ, ∃ lam mu : ℝ, lam ≠ mu ∧
      spectrum ℝ A.mulVecLin = {lam, mu} ∧
      Module.finrank ℝ (Module.End.eigenspace A.mulVecLin lam) = Fintype.card V - k ∧
      Module.finrank ℝ (Module.End.eigenspace A.mulVecLin mu) = k :=
  hk.2.2

/-- The **minimal multiplicity bipartition** parameter `MB(G)` of a finite simple graph `G`:
the minimum `k` such that `[Fintype.card V - k, k]` is an achievable multiplicity bipartition
for `G`. -/
@[expose] noncomputable def minMultiplicityBipartition (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | IsAchievableBipartition G k }

/-- Definitional expansion of `minMultiplicityBipartition`. -/
theorem minMultiplicityBipartition_def (G : SimpleGraph V) :
    minMultiplicityBipartition G = sInf { k : ℕ | IsAchievableBipartition G k } :=
  rfl

/-- The partial **minimal multiplicity bipartition** parameter `MB(G)` returning
`some (minMultiplicityBipartition G)` when `G.minDistinctEigenvalues = 2` and `none` when
`G.minDistinctEigenvalues ≠ 2` (matching the standard convention that `MB(G)` is defined only when
`q(G) = 2`). -/
@[expose] noncomputable def minMultiplicityBipartition? (G : SimpleGraph V) : Option ℕ :=
  if G.minDistinctEigenvalues = 2 then some (minMultiplicityBipartition G) else none

/-- Definitional expansion of `minMultiplicityBipartition?`. -/
theorem minMultiplicityBipartition?_def (G : SimpleGraph V) :
    minMultiplicityBipartition? G =
      if G.minDistinctEigenvalues = 2 then some (minMultiplicityBipartition G) else none :=
  rfl

/-- When `G.minDistinctEigenvalues = 2`, `minMultiplicityBipartition? G` evaluates to
`some (minMultiplicityBipartition G)`. -/
@[simp]
theorem minMultiplicityBipartition?_eq_some_of_eq_two {G : SimpleGraph V}
    (h : G.minDistinctEigenvalues = 2) :
    minMultiplicityBipartition? G = some (minMultiplicityBipartition G) := by
  simp [minMultiplicityBipartition?_def, h]

/-- When `G.minDistinctEigenvalues ≠ 2`, `minMultiplicityBipartition? G` evaluates to `none`. -/
@[simp]
theorem minMultiplicityBipartition?_eq_none_of_ne_two {G : SimpleGraph V}
    (h : G.minDistinctEigenvalues ≠ 2) :
    minMultiplicityBipartition? G = none := by
  simp [minMultiplicityBipartition?_def, h]

/-- `minMultiplicityBipartition? G = none` holds if and only if `G.minDistinctEigenvalues ≠ 2`. -/
@[simp]
theorem minMultiplicityBipartition?_eq_none_iff {G : SimpleGraph V} :
    minMultiplicityBipartition? G = none ↔ G.minDistinctEigenvalues ≠ 2 := by
  rw [minMultiplicityBipartition?_def]
  split_ifs with h <;> simp [h]

/-- `minMultiplicityBipartition? G = some k` holds if and only if `G.minDistinctEigenvalues = 2`
and `minMultiplicityBipartition G = k`. -/
@[simp]
theorem minMultiplicityBipartition?_eq_some_iff {G : SimpleGraph V} {k : ℕ} :
    minMultiplicityBipartition? G = some k ↔
      G.minDistinctEigenvalues = 2 ∧ minMultiplicityBipartition G = k := by
  rw [minMultiplicityBipartition?_def]
  split_ifs with h <;> simp [h]

end Definitions

/-! ### 2. Projection–Frame Equivalence and Spectral Theory of Orthogonal Projections -/

section ProjectionFrameEquivalence

variable {V W : Type*}

/-- For any real matrix `U : Matrix V (Fin r) ℝ`, the Gram product `U * Uᵀ` is symmetric. -/
theorem mul_transpose_self_isSymm {r : ℕ} (U : Matrix V (Fin r) ℝ) :
    (U * Uᵀ).IsSymm := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

private lemma eigenspace_disjoint_of_ne {f : Module.End ℝ (V → ℝ)} {lam mu : ℝ}
    (hne : lam ≠ mu) :
    Disjoint (Module.End.eigenspace f lam) (Module.End.eigenspace f mu) := by
  rw [Submodule.disjoint_def]
  intro v hlam hmu
  rw [Module.End.mem_eigenspace_iff] at hlam hmu
  have h : (lam - mu) • v = 0 := by rw [sub_smul, ← hlam, ← hmu, sub_self]
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

variable [Fintype V] [Fintype W]

/-- If `Uᵀ * U = 1`, then `U * Uᵀ` is idempotent. -/
theorem mul_transpose_self_mul_self_of_transpose_mul_self_eq_one {r : ℕ}
    {U : Matrix V (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
  calc
    (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    _ = U * Uᵀ := by
      rw [hU, Matrix.mul_one]

/-- If `Uᵀ * U = 1`, then `U.mulVecLin` has left inverse `Uᵀ.mulVecLin` and is injective. -/
theorem injective_mulVecLin_of_transpose_mul_self_eq_one {r : ℕ}
    {U : Matrix V (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    Function.Injective U.mulVecLin := by
  intro x y hxy
  have hleft : Uᵀ *ᵥ (U *ᵥ x) = Uᵀ *ᵥ (U *ᵥ y) := congrArg Uᵀ.mulVecLin hxy
  simpa [Matrix.mulVec_mulVec, hU] using hleft

/-- If `Uᵀ * U = 1`, then the range of `(U * Uᵀ).mulVecLin` equals the range of `U.mulVecLin`. -/
theorem range_mul_transpose_self_mulVecLin_of_transpose_mul_self_eq_one {r : ℕ}
    {U : Matrix V (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    LinearMap.range (U * Uᵀ).mulVecLin = LinearMap.range U.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    refine ⟨Uᵀ *ᵥ v, ?_⟩
    change U *ᵥ (Uᵀ *ᵥ v) = (U * Uᵀ) *ᵥ v
    rw [Matrix.mulVec_mulVec]
  · rintro _ ⟨x, rfl⟩
    refine ⟨U *ᵥ x, ?_⟩
    change (U * Uᵀ) *ᵥ (U *ᵥ x) = U *ᵥ x
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one]

private lemma rank_mul_transpose_self_of_transpose_mul_self_eq_one_card
    {K : Type*} [Fintype K] [DecidableEq K] {U : Matrix V K ℝ} (hU : Uᵀ * U = 1) :
    (U * Uᵀ).rank = Fintype.card K := by
  have hinj : Function.Injective U.mulVecLin := by
    intro x y hxy
    have hleft : Uᵀ *ᵥ (U *ᵥ x) = Uᵀ *ᵥ (U *ᵥ y) := congrArg Uᵀ.mulVecLin hxy
    simpa [Matrix.mulVec_mulVec, hU] using hleft
  have hrange : LinearMap.range (U * Uᵀ).mulVecLin = LinearMap.range U.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      refine ⟨Uᵀ *ᵥ v, ?_⟩
      change U *ᵥ (Uᵀ *ᵥ v) = (U * Uᵀ) *ᵥ v
      rw [Matrix.mulVec_mulVec]
    · rintro _ ⟨x, rfl⟩
      refine ⟨U *ᵥ x, ?_⟩
      change (U * Uᵀ) *ᵥ (U *ᵥ x) = U *ᵥ x
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [Matrix.rank, hrange, LinearEquiv.finrank_eq (LinearEquiv.ofInjective U.mulVecLin hinj).symm,
    Module.finrank_pi]

/-- If `Uᵀ * U = 1`, then `(U * Uᵀ).rank = r`. -/
theorem rank_mul_transpose_self_of_transpose_mul_self_eq_one {r : ℕ}
    {U : Matrix V (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    (U * Uᵀ).rank = r := by
  rw [rank_mul_transpose_self_of_transpose_mul_self_eq_one_card hU, Fintype.card_fin]

/-- If `U : Matrix V (Fin r) ℝ` satisfies `Uᵀ * U = 1`, then `r ≤ Fintype.card V`. -/
theorem card_ge_of_transpose_mul_self_eq_one {r : ℕ}
    {U : Matrix V (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    r ≤ Fintype.card V := by
  rw [← rank_mul_transpose_self_of_transpose_mul_self_eq_one hU]
  exact (U * Uᵀ).rank_le_card_height

/-- For any idempotent matrix `P` (`P * P = P`), the `1`-eigenspace of `P.mulVecLin` coincides
with `LinearMap.range P.mulVecLin`. -/
theorem eigenspace_mulVecLin_one_of_mul_self_eq {P : Matrix V V ℝ} (hP : P * P = P) :
    Module.End.eigenspace P.mulVecLin 1 = LinearMap.range P.mulVecLin := by
  ext v
  rw [Module.End.mem_eigenspace_iff, one_smul, LinearMap.mem_range]
  refine ⟨fun hv ↦ ⟨v, hv⟩, ?_⟩
  rintro ⟨w, rfl⟩
  change P *ᵥ (P *ᵥ w) = P *ᵥ w
  rw [Matrix.mulVec_mulVec, hP]

/-- For any idempotent matrix `P` (`P * P = P`), the dimension of its `1`-eigenspace equals
`P.rank`. -/
theorem finrank_eigenspace_mulVecLin_one_of_mul_self_eq {P : Matrix V V ℝ} (hP : P * P = P) :
    Module.finrank ℝ (Module.End.eigenspace P.mulVecLin 1) = P.rank := by
  rw [eigenspace_mulVecLin_one_of_mul_self_eq hP, Matrix.rank]

/-- For any matrix `P`, the `0`-eigenspace of `P.mulVecLin` is `LinearMap.ker P.mulVecLin`. -/
theorem eigenspace_mulVecLin_zero (P : Matrix V V ℝ) :
    Module.End.eigenspace P.mulVecLin 0 = LinearMap.ker P.mulVecLin :=
  Module.End.eigenspace_zero P.mulVecLin

/-- For any matrix `P : Matrix V V ℝ`, the dimension of its `0`-eigenspace equals
`Fintype.card V - P.rank`. -/
theorem finrank_eigenspace_mulVecLin_zero (P : Matrix V V ℝ) :
    Module.finrank ℝ (Module.End.eigenspace P.mulVecLin 0) = Fintype.card V - P.rank := by
  rw [eigenspace_mulVecLin_zero, Matrix.rank]
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_pi] at hrn
  omega

private lemma mem_spectrum_mulVecLin_iff_eigenspace_ne_bot {P : Matrix V V ℝ} {μ : ℝ} :
    μ ∈ spectrum ℝ P.mulVecLin ↔ Module.End.eigenspace P.mulVecLin μ ≠ ⊥ := by
  rw [spectrum.mem_iff, not_iff_not, LinearMap.isUnit_iff_ker_eq_bot]
  congr! 1
  ext v
  simp [sub_eq_zero, eq_comm]

private lemma matrix_eq_of_mulVec_eq {A B : Matrix V V ℝ}
    (h : ∀ x : V → ℝ, A *ᵥ x = B *ᵥ x) : A = B := by
  classical
  ext i j
  have hij := congrFun (h (Pi.single j 1)) i
  simpa using hij

/-- The operator spectrum of any idempotent matrix `P` (`P * P = P`) is contained in `{0, 1}`. -/
theorem spectrum_mulVecLin_subset_zero_one_of_mul_self_eq {P : Matrix V V ℝ} (hP : P * P = P) :
    spectrum ℝ P.mulVecLin ⊆ ({0, 1} : Set ℝ) := by
  intro μ hμ
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  rcases hnot with ⟨hμ0, hμ1⟩
  rw [mem_spectrum_mulVecLin_iff_eigenspace_ne_bot] at hμ
  apply hμ
  rw [eq_bot_iff]
  intro v hv
  rw [Module.End.mem_eigenspace_iff] at hv
  have hPv : P.mulVecLin (P.mulVecLin v) = P.mulVecLin v := by
    change P *ᵥ (P *ᵥ v) = P *ᵥ v
    rw [Matrix.mulVec_mulVec, hP]
  have hPv2 : P.mulVecLin (P.mulVecLin v) = (μ * μ) • v := by
    rw [hv, map_smul, hv, smul_smul]
  have hsq : (μ * (μ - 1)) • v = 0 := by
    rw [mul_sub, mul_one, sub_smul, ← hPv2, ← hv, sub_eq_zero.mpr hPv]
  have hne : μ * (μ - 1) ≠ 0 := mul_ne_zero hμ0 (sub_ne_zero.mpr hμ1)
  exact (smul_eq_zero.mp hsq).resolve_left hne

/-- If `P.rank < Fintype.card V`, then `0` belongs to `spectrum ℝ P.mulVecLin`. -/
theorem zero_mem_spectrum_mulVecLin_of_rank_lt_card {P : Matrix V V ℝ}
    (hP : P.rank < Fintype.card V) :
    (0 : ℝ) ∈ spectrum ℝ P.mulVecLin := by
  have hpos : 0 < Module.finrank ℝ (Module.End.eigenspace P.mulVecLin 0) := by
    rw [finrank_eigenspace_mulVecLin_zero]
    omega
  rw [mem_spectrum_mulVecLin_iff_eigenspace_ne_bot]
  intro hbot
  rw [hbot, finrank_bot] at hpos
  exact lt_irrefl 0 hpos

/-- If `P * P = P` and `1 ≤ P.rank`, then `1` belongs to `spectrum ℝ P.mulVecLin`. -/
theorem one_mem_spectrum_mulVecLin_of_mul_self_eq_of_one_le_rank {P : Matrix V V ℝ}
    (hP : P * P = P) (hr : 1 ≤ P.rank) :
    (1 : ℝ) ∈ spectrum ℝ P.mulVecLin := by
  have hpos : 0 < Module.finrank ℝ (Module.End.eigenspace P.mulVecLin 1) := by
    rw [finrank_eigenspace_mulVecLin_one_of_mul_self_eq hP]
    omega
  rw [mem_spectrum_mulVecLin_iff_eigenspace_ne_bot]
  intro hbot
  rw [hbot, finrank_bot] at hpos
  exact lt_irrefl 0 hpos

/-- If `P * P = P` and `1 ≤ P.rank < Fintype.card V`, then `spectrum ℝ P.mulVecLin = {0, 1}`. -/
theorem spectrum_mulVecLin_eq_zero_one_of_mul_self_eq {P : Matrix V V ℝ}
    (hP : P * P = P) (hr1 : 1 ≤ P.rank) (hr2 : P.rank < Fintype.card V) :
    spectrum ℝ P.mulVecLin = {0, 1} := by
  refine Set.Subset.antisymm (spectrum_mulVecLin_subset_zero_one_of_mul_self_eq hP) ?_
  intro μ hμ
  rcases hμ with rfl | rfl
  · exact zero_mem_spectrum_mulVecLin_of_rank_lt_card hr2
  · exact one_mem_spectrum_mulVecLin_of_mul_self_eq_of_one_le_rank hP hr1

/-- If `P * P = P` and `1 ≤ P.rank < Fintype.card V`, then `spectrum ℝ P = {0, 1}`. -/
theorem spectrum_eq_zero_one_of_mul_self_eq [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P * P = P) (hr1 : 1 ≤ P.rank) (hr2 : P.rank < Fintype.card V) :
    spectrum ℝ P = {0, 1} := by
  rw [← Matrix.spectrum_real_mulVecLin_eq]
  exact spectrum_mulVecLin_eq_zero_one_of_mul_self_eq hP hr1 hr2

/-- When `Uᵀ * U = 1`, the `1`-eigenspace of `(U * Uᵀ).mulVecLin` is
`LinearMap.range (U * Uᵀ).mulVecLin`. -/
theorem eigenspace_mul_transpose_self_one {r : ℕ} {U : Matrix V (Fin r) ℝ}
    (hU : Uᵀ * U = 1) :
    Module.End.eigenspace (U * Uᵀ).mulVecLin 1 = LinearMap.range (U * Uᵀ).mulVecLin :=
  eigenspace_mulVecLin_one_of_mul_self_eq
    (mul_transpose_self_mul_self_of_transpose_mul_self_eq_one hU)

/-- When `Uᵀ * U = 1`, the `1`-eigenspace of `(U * Uᵀ).mulVecLin` has dimension `r`. -/
theorem finrank_eigenspace_mul_transpose_self_one {r : ℕ} {U : Matrix V (Fin r) ℝ}
    (hU : Uᵀ * U = 1) :
    Module.finrank ℝ (Module.End.eigenspace (U * Uᵀ).mulVecLin 1) = r := by
  rw [finrank_eigenspace_mulVecLin_one_of_mul_self_eq
    (mul_transpose_self_mul_self_of_transpose_mul_self_eq_one hU),
    rank_mul_transpose_self_of_transpose_mul_self_eq_one hU]

/-- The `0`-eigenspace of `(U * Uᵀ).mulVecLin` is `LinearMap.ker (U * Uᵀ).mulVecLin`. -/
theorem eigenspace_mul_transpose_self_zero {r : ℕ} (U : Matrix V (Fin r) ℝ) :
    Module.End.eigenspace (U * Uᵀ).mulVecLin 0 = LinearMap.ker (U * Uᵀ).mulVecLin :=
  eigenspace_mulVecLin_zero (U * Uᵀ)

/-- When `Uᵀ * U = 1`, the `0`-eigenspace of `(U * Uᵀ).mulVecLin` has dimension
`Fintype.card V - r`. -/
theorem finrank_eigenspace_mul_transpose_self_zero {r : ℕ} {U : Matrix V (Fin r) ℝ}
    (hU : Uᵀ * U = 1) :
    Module.finrank ℝ (Module.End.eigenspace (U * Uᵀ).mulVecLin 0) = Fintype.card V - r := by
  rw [finrank_eigenspace_mulVecLin_zero, rank_mul_transpose_self_of_transpose_mul_self_eq_one hU]

/-- When `Uᵀ * U = 1` and `1 ≤ r ≤ Fintype.card V / 2`, the operator spectrum of `U * Uᵀ` is
`{0, 1}`. -/
theorem spectrum_mul_transpose_self_mulVecLin {r : ℕ} {U : Matrix V (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hr1 : 1 ≤ r) (hr2 : r ≤ Fintype.card V / 2) :
    spectrum ℝ (U * Uᵀ).mulVecLin = {0, 1} := by
  have hrank := rank_mul_transpose_self_of_transpose_mul_self_eq_one hU
  apply spectrum_mulVecLin_eq_zero_one_of_mul_self_eq
    (mul_transpose_self_mul_self_of_transpose_mul_self_eq_one hU)
  · omega
  · omega

/-- When `Uᵀ * U = 1` and `1 ≤ r ≤ Fintype.card V / 2`, the matrix spectrum of `U * Uᵀ` is
`{0, 1}`. -/
theorem spectrum_mul_transpose_self [DecidableEq V] {r : ℕ} {U : Matrix V (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hr1 : 1 ≤ r) (hr2 : r ≤ Fintype.card V / 2) :
    spectrum ℝ (U * Uᵀ) = {0, 1} := by
  rw [← Matrix.spectrum_real_mulVecLin_eq]
  exact spectrum_mul_transpose_self_mulVecLin hU hr1 hr2

/-- Every Parseval frame matrix `U` for `G` of width `r` produces a rank-`r` orthogonal
projection realization `U * Uᵀ` of `G`. -/
theorem isOrthogonalProjectionRealization_mul_transpose_self {G : SimpleGraph V} {r : ℕ}
    {U : Matrix V (Fin r) ℝ} (hU : IsParsevalFrameMatrix G r U) :
    IsOrthogonalProjectionRealization G r (U * Uᵀ) :=
  ⟨hU.mul_transpose_mem, mul_transpose_self_isSymm U,
    mul_transpose_self_mul_self_of_transpose_mul_self_eq_one hU.transpose_mul_self,
    rank_mul_transpose_self_of_transpose_mul_self_eq_one hU.transpose_mul_self⟩

/-- Bundled spectral and projection properties of `U * Uᵀ`: when `1 ≤ r ≤ Fintype.card V / 2`
and `IsParsevalFrameMatrix G r U`, `U * Uᵀ` is a rank-`r` orthogonal projection realization of
`G` with spectrum `{0, 1}` of multiplicities `Fintype.card V - r` and `r`. -/
theorem parsevalFrameMatrix_projection_spec {G : SimpleGraph V} {r : ℕ}
    {U : Matrix V (Fin r) ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ Fintype.card V / 2)
    (hU : IsParsevalFrameMatrix G r U) :
    IsOrthogonalProjectionRealization G r (U * Uᵀ) ∧
      spectrum ℝ (U * Uᵀ).mulVecLin = {0, 1} ∧
      Module.finrank ℝ (Module.End.eigenspace (U * Uᵀ).mulVecLin 0) = Fintype.card V - r ∧
      Module.finrank ℝ (Module.End.eigenspace (U * Uᵀ).mulVecLin 1) = r :=
  ⟨isOrthogonalProjectionRealization_mul_transpose_self hU,
    spectrum_mul_transpose_self_mulVecLin hU.transpose_mul_self hr1 hr2,
    finrank_eigenspace_mul_transpose_self_zero hU.transpose_mul_self,
    finrank_eigenspace_mul_transpose_self_one hU.transpose_mul_self⟩

/-- Affine normalization of a two-eigenvalue matrix `A ∈ G.symmPattern ℝ` with distinct
eigenvalues `lam ≠ mu` of multiplicities `Fintype.card V - r` and `r` produces a rank-`r`
orthogonal projection realization `P = (mu - lam)⁻¹ • (A - Matrix.diagonal (fun _ ↦ lam))`. -/
theorem isOrthogonalProjectionRealization_of_two_eigenvalues [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} {A : Matrix V V ℝ} (hA : A ∈ G.symmPattern ℝ)
    {lam mu : ℝ} (hne : lam ≠ mu)
    (hlam : Module.finrank ℝ (Module.End.eigenspace A.mulVecLin lam) = Fintype.card V - r)
    (hmu : Module.finrank ℝ (Module.End.eigenspace A.mulVecLin mu) = r) :
    IsOrthogonalProjectionRealization G r
      ((mu - lam)⁻¹ • (A - Matrix.diagonal (fun _ ↦ lam))) := by
  let P : Matrix V V ℝ := (mu - lam)⁻¹ • (A - Matrix.diagonal (fun _ ↦ lam))
  have hsub_ne : mu - lam ≠ 0 := sub_ne_zero.mpr hne.symm
  have hinv_ne : (mu - lam)⁻¹ ≠ 0 := inv_ne_zero hsub_ne
  have hP_pat : P ∈ G.symmPattern ℝ :=
    SimpleGraph.smul_mem_symmPattern G ℝ hinv_ne
      (SimpleGraph.sub_diagonal_mem_symmPattern G ℝ hA (fun _ ↦ lam))
  have hP_symm : P.IsSymm := ((SimpleGraph.mem_symmPattern_iff G ℝ).mp hP_pat).1
  let Elam := Module.End.eigenspace A.mulVecLin lam
  let Emu := Module.End.eigenspace A.mulVecLin mu
  have hdisj : Disjoint Elam Emu := eigenspace_disjoint_of_ne hne
  have hr_le : r ≤ Fintype.card V := by
    rw [← hmu, ← Module.finrank_pi (R := ℝ)]
    exact Submodule.finrank_le Emu
  have hsup : Elam ⊔ Emu = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq Elam Emu
    rw [hdisj.eq_bot, finrank_bot, add_zero, hlam, hmu] at hadd
    rw [Module.finrank_pi]
    omega
  have hP_apply : ∀ x : V → ℝ, P.mulVecLin x = (mu - lam)⁻¹ • (A.mulVecLin x - lam • x) := by
    intro x
    ext i
    simp [P, Matrix.mulVec, dotProduct]
  have hP_on_lam : ∀ v ∈ Elam, P.mulVecLin v = 0 := by
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [hP_apply, hv, sub_self, smul_zero]
  have hP_on_mu : ∀ w ∈ Emu, P.mulVecLin w = w := by
    intro w hw
    rw [Module.End.mem_eigenspace_iff] at hw
    rw [hP_apply, hw, ← sub_smul, smul_smul, inv_mul_cancel₀ hsub_ne, one_smul]
  have hP_idem_vec : ∀ x : V → ℝ, P.mulVecLin (P.mulVecLin x) = P.mulVecLin x := by
    intro x
    have hx : x ∈ Elam ⊔ Emu := hsup.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨v, hv, w, hw, rfl⟩
    rw [map_add, hP_on_lam v hv, hP_on_mu w hw, zero_add, hP_on_mu w hw]
  have hP_idem : P * P = P := by
    refine matrix_eq_of_mulVec_eq fun x ↦ ?_
    ext i
    have h := congrFun (hP_idem_vec x) i
    simpa [Matrix.mulVec_mulVec] using h
  have hrange : LinearMap.range P.mulVecLin = Emu := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hx : x ∈ Elam ⊔ Emu := hsup.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hx with ⟨v, hv, w, hw, rfl⟩
      rw [map_add, hP_on_lam v hv, hP_on_mu w hw, zero_add]
      exact hw
    · intro w hw
      exact ⟨w, hP_on_mu w hw⟩
  have hP_rank : P.rank = r := by
    rw [Matrix.rank, hrange, hmu]
  exact ⟨hP_pat, hP_symm, hP_idem, hP_rank⟩

/-- Every real symmetric idempotent matrix `P : Matrix V V ℝ` of rank `r` factors as `P = U * Uᵀ`
for a matrix `U : Matrix V (Fin r) ℝ` with orthonormal columns (`Uᵀ * U = 1`). -/
theorem exists_transpose_mul_self_eq_one_and_mul_transpose_self_eq {r : ℕ}
    {P : Matrix V V ℝ} (hSymm : P.IsSymm) (hIdem : P * P = P) (hRank : P.rank = r) :
    ∃ U : Matrix V (Fin r) ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = P := by
  classical
  have hHerm : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hSymm.eq
  have heig : ∀ j : V, hHerm.eigenvalues j = 0 ∨ hHerm.eigenvalues j = 1 := by
    intro j
    have hmem : hHerm.eigenvalues j ∈ ({0, 1} : Set ℝ) := by
      apply spectrum_mulVecLin_subset_zero_one_of_mul_self_eq hIdem
      rw [Matrix.spectrum_real_mulVecLin_eq]
      exact hHerm.eigenvalues_mem_spectrum_real j
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  let Idx := { j : V // hHerm.eigenvalues j = 1 }
  let Q : Matrix V V ℝ := hHerm.eigenvectorUnitary
  have hstarQ : star Q = Qᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQTQ : Qᵀ * Q = 1 := by
    rw [← hstarQ]
    exact Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  let U₀ : Matrix V Idx ℝ := Matrix.of fun i j ↦ Q i j.1
  have hU₀TU₀ : U₀ᵀ * U₀ = 1 := by
    ext j k
    have hjk := congrFun (congrFun hQTQ j.1) k.1
    simpa [U₀, Matrix.mul_apply, Matrix.one_apply, ← Subtype.ext_iff] using hjk
  have hU₀U₀T : U₀ * U₀ᵀ = P := by
    have hst := hHerm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    change P = Q * Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * star Q at hst
    rw [hstarQ] at hst
    ext i₁ i₂
    have hst_apply := congrFun (congrFun hst i₁) i₂
    rw [hst_apply]
    simp only [U₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      RCLike.ofReal_real_eq_id]
    rw [← Finset.sum_subtype (Finset.filter (fun j : V ↦ hHerm.eigenvalues j = 1) Finset.univ)
      (by simp) (fun j : V ↦ Q i₁ j * Q i₂ j), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases heig j with h0 | h1
    · simp [Matrix.diagonal_apply, h0]
    · simp [Matrix.diagonal_apply, h1]
  have hcard : Fintype.card Idx = r := by
    rw [← rank_mul_transpose_self_of_transpose_mul_self_eq_one_card hU₀TU₀, hU₀U₀T, hRank]
  let e : Fin r ≃ Idx := (Fintype.equivFinOfCardEq hcard).symm
  let U : Matrix V (Fin r) ℝ := U₀.submatrix id e
  refine ⟨U, ?_, ?_⟩
  · ext k l
    have hkl := congrFun (congrFun hU₀TU₀ (e k)) (e l)
    simpa [U, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hkl
  · rw [← hU₀U₀T]
    ext i₁ i₂
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp e fun j ↦ U₀ i₁ j * U₀ i₂ j

/-- Every rank-`r` orthogonal projection realization `P` of `G` factors as `P = U * Uᵀ` for a
Parseval frame matrix `U` of `G`. -/
theorem exists_isParsevalFrameMatrix_of_isOrthogonalProjectionRealization
    {G : SimpleGraph V} {r : ℕ} {P : Matrix V V ℝ}
    (hP : IsOrthogonalProjectionRealization G r P) :
    ∃ U : Matrix V (Fin r) ℝ, IsParsevalFrameMatrix G r U ∧ U * Uᵀ = P := by
  obtain ⟨U, hUTU, hUUT⟩ :=
    exists_transpose_mul_self_eq_one_and_mul_transpose_self_eq hP.isSymm hP.mul_self hP.rank_eq
  exact ⟨U, isParsevalFrameMatrix_iff.mpr ⟨hUTU, hUUT.symm ▸ hP.mem_symmPattern⟩, hUUT⟩

/-- Equivalence between achievable multiplicity bipartitions `[n - r, r]` (for `1 ≤ r ≤ n / 2`)
and rank-`r` orthogonal projection realizations in `G.symmPattern ℝ`. -/
theorem isAchievableBipartition_iff_exists_orthogonalProjectionRealization
    (G : SimpleGraph V) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ Fintype.card V / 2) :
    IsAchievableBipartition G r ↔
      ∃ P : Matrix V V ℝ, IsOrthogonalProjectionRealization G r P := by
  classical
  rw [isAchievableBipartition_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, A, hA, lam, mu, hne, _, hlam, hmu⟩
    exact ⟨(mu - lam)⁻¹ • (A - Matrix.diagonal (fun _ ↦ lam)),
      isOrthogonalProjectionRealization_of_two_eigenvalues hA hne hlam hmu⟩
  · rintro ⟨P, hP⟩
    rw [isOrthogonalProjectionRealization_iff] at hP
    rcases hP with ⟨hP_pat, _, hP_idem, hP_rank⟩
    refine ⟨hr1, hr2, P, hP_pat, 0, 1, zero_ne_one, ?_, ?_, ?_⟩
    · exact spectrum_mulVecLin_eq_zero_one_of_mul_self_eq hP_idem (by omega) (by omega)
    · rw [finrank_eigenspace_mulVecLin_zero, hP_rank]
    · rw [finrank_eigenspace_mulVecLin_one_of_mul_self_eq hP_idem, hP_rank]

/-- Bundled equivalence between `IsAchievableBipartition G r` and the existence of a rank-`r`
orthogonal projection realization with `1 ≤ r ≤ Fintype.card V / 2`. -/
theorem isAchievableBipartition_iff_orthogonalProjectionRealization
    (G : SimpleGraph V) (r : ℕ) :
    IsAchievableBipartition G r ↔
      1 ≤ r ∧ r ≤ Fintype.card V / 2 ∧
        ∃ P : Matrix V V ℝ, IsOrthogonalProjectionRealization G r P := by
  refine ⟨fun h ↦ ⟨h.one_le, h.le_card_div_two,
    (isAchievableBipartition_iff_exists_orthogonalProjectionRealization
      G h.one_le h.le_card_div_two).mp h⟩, ?_⟩
  rintro ⟨hr1, hr2, hex⟩
  exact (isAchievableBipartition_iff_exists_orthogonalProjectionRealization G hr1 hr2).mpr hex

/-- **Projection–frame equivalence**: for `1 ≤ r ≤ Fintype.card V / 2`, the multiplicity
bipartition `[Fintype.card V - r, r]` is achievable by `G` if and only if there exists a real
`V × Fin r` matrix `U` such that `Uᵀ * U = 1` and `U * Uᵀ ∈ G.symmPattern ℝ`. -/
theorem isAchievableBipartition_iff_exists_parsevalFrameMatrix
    (G : SimpleGraph V) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ Fintype.card V / 2) :
    IsAchievableBipartition G r ↔
      ∃ U : Matrix V (Fin r) ℝ, Uᵀ * U = 1 ∧ U * Uᵀ ∈ G.symmPattern ℝ := by
  rw [isAchievableBipartition_iff_exists_orthogonalProjectionRealization G hr1 hr2]
  refine ⟨?_, ?_⟩
  · rintro ⟨P, hP⟩
    obtain ⟨U, hU, _⟩ := exists_isParsevalFrameMatrix_of_isOrthogonalProjectionRealization hP
    exact ⟨U, hU.transpose_mul_self, hU.mul_transpose_mem⟩
  · rintro ⟨U, hUTU, hUUT⟩
    exact ⟨U * Uᵀ,
      isOrthogonalProjectionRealization_mul_transpose_self
        (isParsevalFrameMatrix_iff.mpr ⟨hUTU, hUUT⟩)⟩

/-- Bundled projection–frame equivalence without external bounds on `r`:
`IsAchievableBipartition G r` holds if and only if `1 ≤ r ≤ Fintype.card V / 2` and `G` admits a
Parseval frame matrix of width `r`. -/
theorem isAchievableBipartition_iff_parsevalFrameMatrix (G : SimpleGraph V) (r : ℕ) :
    IsAchievableBipartition G r ↔
      1 ≤ r ∧ r ≤ Fintype.card V / 2 ∧
        ∃ U : Matrix V (Fin r) ℝ, IsParsevalFrameMatrix G r U := by
  simp only [isParsevalFrameMatrix_iff]
  refine ⟨fun h ↦ ⟨h.one_le, h.le_card_div_two,
    (isAchievableBipartition_iff_exists_parsevalFrameMatrix
      G h.one_le h.le_card_div_two).mp h⟩, ?_⟩
  rintro ⟨hr1, hr2, hex⟩
  exact (isAchievableBipartition_iff_exists_parsevalFrameMatrix G hr1 hr2).mpr hex

end ProjectionFrameEquivalence

/-! ### 3. Fundamental Properties of `minMultiplicityBipartition` -/

section MinMultiplicityBipartition

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Any achievable multiplicity bipartition `k` for `G` upper-bounds
`minMultiplicityBipartition G`. -/
theorem minMultiplicityBipartition_le_of_isAchievableBipartition {G : SimpleGraph V} {k : ℕ}
    (h : IsAchievableBipartition G k) :
    minMultiplicityBipartition G ≤ k :=
  Nat.sInf_le h

/-- When `G` admits at least one achievable bipartition, `m ≤ minMultiplicityBipartition G` holds
if and only if `m ≤ k` for every achievable bipartition `k` of `G`. -/
theorem le_minMultiplicityBipartition_iff {G : SimpleGraph V} {m : ℕ}
    (hex : ∃ k, IsAchievableBipartition G k) :
    m ≤ minMultiplicityBipartition G ↔ ∀ k, IsAchievableBipartition G k → m ≤ k :=
  ⟨fun hm _ hk ↦ hm.trans (minMultiplicityBipartition_le_of_isAchievableBipartition hk),
    fun hm ↦ le_csInf hex fun _ hk ↦ hm _ hk⟩

/-- When `G` admits at least one achievable bipartition, `minMultiplicityBipartition G` is itself
an achievable bipartition for `G`. -/
theorem isAchievableBipartition_minMultiplicityBipartition {G : SimpleGraph V}
    (hex : ∃ k, IsAchievableBipartition G k) :
    IsAchievableBipartition G (minMultiplicityBipartition G) :=
  Nat.sInf_mem (s := { k : ℕ | IsAchievableBipartition G k }) hex

/-- When `G` admits at least one achievable bipartition, `1 ≤ minMultiplicityBipartition G`. -/
theorem one_le_minMultiplicityBipartition {G : SimpleGraph V}
    (hex : ∃ k, IsAchievableBipartition G k) :
    1 ≤ minMultiplicityBipartition G :=
  (isAchievableBipartition_minMultiplicityBipartition hex).one_le

/-- When `G` admits at least one achievable bipartition,
`minMultiplicityBipartition G ≤ Fintype.card V / 2`. -/
theorem minMultiplicityBipartition_le_card_div_two {G : SimpleGraph V}
    (hex : ∃ k, IsAchievableBipartition G k) :
    minMultiplicityBipartition G ≤ Fintype.card V / 2 :=
  (isAchievableBipartition_minMultiplicityBipartition hex).le_card_div_two

/-- If `G.minDistinctEigenvalues = 2`, then `G` admits an achievable multiplicity bipartition. -/
theorem exists_isAchievableBipartition_of_minDistinctEigenvalues_eq_two {G : SimpleGraph V}
    (hq : G.minDistinctEigenvalues = 2) :
    ∃ k, IsAchievableBipartition G k := by
  classical
  obtain ⟨A, hA, hncard⟩ := G.exists_mem_symmPattern_ncard_spectrum_mulVecLin_eq
  rw [hq, Set.ncard_eq_two] at hncard
  rcases hncard with ⟨lam, mu, hne, hspec⟩
  have hSymm : A.IsSymm := ((SimpleGraph.mem_symmPattern_iff G ℝ).mp hA).1
  have hHerm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hSymm.eq
  let Elam := Module.End.eigenspace A.mulVecLin lam
  let Emu := Module.End.eigenspace A.mulVecLin mu
  have hdisj : Disjoint Elam Emu := eigenspace_disjoint_of_ne hne
  have hsup : Elam ⊔ Emu = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let Q : Matrix V V ℝ := hHerm.eigenvectorUnitary
    have hQ : Q * star Q = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
    let c : V → ℝ := (star Q) *ᵥ x
    have hQc : Q *ᵥ c = x := by
      change Q *ᵥ ((star Q) *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
    have hx : x = ∑ i : V, c i • ⇑(hHerm.eigenvectorBasis i) := by
      ext j
      rw [← hQc]
      simp [Q, Matrix.mulVec, dotProduct, mul_comm]
    rw [hx]
    refine Submodule.sum_mem (Elam ⊔ Emu) fun i _ ↦ Submodule.smul_mem _ _ ?_
    have heig_mem : hHerm.eigenvalues i ∈ ({lam, mu} : Set ℝ) := by
      rw [← hspec, Matrix.spectrum_real_mulVecLin_eq]
      exact hHerm.eigenvalues_mem_spectrum_real i
    have hv : A.mulVecLin ⇑(hHerm.eigenvectorBasis i) =
        (hHerm.eigenvalues i) • ⇑(hHerm.eigenvectorBasis i) :=
      hHerm.mulVec_eigenvectorBasis i
    rcases heig_mem with h_eq | h_eq
    · apply Submodule.mem_sup_left
      rw [Module.End.mem_eigenspace_iff, ← h_eq]
      exact hv
    · rw [Set.mem_singleton_iff] at h_eq
      apply Submodule.mem_sup_right
      rw [Module.End.mem_eigenspace_iff, ← h_eq]
      exact hv
  have hsum_finrank :
      Module.finrank ℝ (Module.End.eigenspace A.mulVecLin lam) +
        Module.finrank ℝ (Module.End.eigenspace A.mulVecLin mu) = Fintype.card V := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq Elam Emu
    rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_pi] at hadd
    exact hadd.symm
  have hlam_pos : 1 ≤ Module.finrank ℝ (Module.End.eigenspace A.mulVecLin lam) := by
    have hmem : lam ∈ spectrum ℝ A.mulVecLin := by simp [hspec]
    have hne_bot : Module.End.eigenspace A.mulVecLin lam ≠ ⊥ :=
      mem_spectrum_mulVecLin_iff_eigenspace_ne_bot.mp hmem
    have hne_zero : Module.finrank ℝ (Module.End.eigenspace A.mulVecLin lam) ≠ 0 :=
      fun h0 ↦ hne_bot (Submodule.finrank_eq_zero.mp h0)
    omega
  have hmu_pos : 1 ≤ Module.finrank ℝ (Module.End.eigenspace A.mulVecLin mu) := by
    have hmem : mu ∈ spectrum ℝ A.mulVecLin := by simp [hspec]
    have hne_bot : Module.End.eigenspace A.mulVecLin mu ≠ ⊥ :=
      mem_spectrum_mulVecLin_iff_eigenspace_ne_bot.mp hmem
    have hne_zero : Module.finrank ℝ (Module.End.eigenspace A.mulVecLin mu) ≠ 0 :=
      fun h0 ↦ hne_bot (Submodule.finrank_eq_zero.mp h0)
    omega
  by_cases hle :
      Module.finrank ℝ (Module.End.eigenspace A.mulVecLin mu) ≤
        Module.finrank ℝ (Module.End.eigenspace A.mulVecLin lam)
  · refine ⟨Module.finrank ℝ (Module.End.eigenspace A.mulVecLin mu),
      isAchievableBipartition_iff.mpr
        ⟨hmu_pos, by omega, A, hA, lam, mu, hne, hspec, by omega, rfl⟩⟩
  · refine ⟨Module.finrank ℝ (Module.End.eigenspace A.mulVecLin lam),
      isAchievableBipartition_iff.mpr
        ⟨hlam_pos, by omega, A, hA, mu, lam, hne.symm, ?_, by omega, rfl⟩⟩
    rw [hspec, Set.pair_comm]

/-- If `G ≠ ⊥` and `G` admits an achievable multiplicity bipartition, then
`G.minDistinctEigenvalues = 2`. -/
theorem minDistinctEigenvalues_eq_two_of_isAchievableBipartition {G : SimpleGraph V}
    (hG : G ≠ ⊥) {k : ℕ} (hk : IsAchievableBipartition G k) :
    G.minDistinctEigenvalues = 2 := by
  classical
  rw [isAchievableBipartition_iff] at hk
  rcases hk with ⟨hk1, hk2, A, hA, lam, mu, hne, hspec, _, _⟩
  have hcard : 2 ≤ Fintype.card V := by omega
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hle : G.minDistinctEigenvalues ≤ 2 := by
    have h1 := G.minDistinctEigenvalues_le_of_mem_symmPattern_mulVecLin hA
    rw [hspec, Set.ncard_pair hne] at h1
    exact h1
  have hge1 : 1 ≤ G.minDistinctEigenvalues := G.one_le_minDistinctEigenvalues
  have hne1 : G.minDistinctEigenvalues ≠ 1 := by
    rwa [ne_eq, SimpleGraph.minDistinctEigenvalues_eq_one_iff_eq_bot]
  omega

/-- Graph isomorphisms preserve `IsAchievableBipartition`. -/
theorem Iso.isAchievableBipartition_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} :
    IsAchievableBipartition G k ↔ IsAchievableBipartition H k := by
  rw [isAchievableBipartition_iff_parsevalFrameMatrix,
    isAchievableBipartition_iff_parsevalFrameMatrix,
    Fintype.card_congr e.toEquiv]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨U, hU⟩
    simp only [isParsevalFrameMatrix_iff] at hU ⊢
    rcases hU with ⟨hUTU, hUUT⟩
    let U' : Matrix W (Fin k) ℝ := U.submatrix e.symm id
    refine ⟨U', ?_, ?_⟩
    · have hmul : U'ᵀ * U' = Uᵀ * U := by
        ext i j
        simp only [U', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
        exact Equiv.sum_comp e.toEquiv.symm fun v ↦ U v i * U v j
      rw [hmul, hUTU]
    · have hprod : U' * U'ᵀ = (U * Uᵀ).reindex e.toEquiv e.toEquiv := by
        ext i j
        simp only [U', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          Matrix.reindex_apply]
        rfl
      rw [hprod]
      exact (SimpleGraph.reindex_mem_symmPattern_iff ℝ e).mpr hUUT
  · rintro ⟨U', hU'⟩
    simp only [isParsevalFrameMatrix_iff] at hU' ⊢
    rcases hU' with ⟨hUTU, hUUT⟩
    let U : Matrix V (Fin k) ℝ := U'.submatrix e id
    refine ⟨U, ?_, ?_⟩
    · have hmul : Uᵀ * U = U'ᵀ * U' := by
        ext i j
        simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
        exact Equiv.sum_comp e.toEquiv fun v ↦ U' v i * U' v j
      rw [hmul, hUTU]
    · have hprod : U * Uᵀ = (U' * U'ᵀ).reindex e.symm.toEquiv e.symm.toEquiv := by
        ext i j
        simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          Matrix.reindex_apply]
        rfl
      rw [hprod]
      exact (SimpleGraph.reindex_mem_symmPattern_iff ℝ e.symm).mpr hUUT

/-- Graph isomorphisms preserve `minMultiplicityBipartition`. -/
theorem Iso.minMultiplicityBipartition_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    minMultiplicityBipartition G = minMultiplicityBipartition H := by
  simp only [minMultiplicityBipartition_def, Iso.isAchievableBipartition_iff e]

/-- Graph isomorphisms preserve `minMultiplicityBipartition?`. -/
theorem Iso.minMultiplicityBipartition?_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    minMultiplicityBipartition? G = minMultiplicityBipartition? H := by
  simp only [minMultiplicityBipartition?_def, e.minDistinctEigenvalues_eq,
    Iso.minMultiplicityBipartition_eq e]

end MinMultiplicityBipartition

end Papers.arxiv_2608_27227
