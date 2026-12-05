module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kubra Aksoy, Adnan Rashid, Osman Hasan,
   Sofiene Tahar, "On the Formalization of Network Topology Matrices in HOL", arXiv:2603.25682
   (v1), https://arxiv.org/abs/2603.25682v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25682.TopologyMatrices
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kron Reduction of the Laplacian Matrix

Formalizes Section 7.1 (`NTM.tex:850–934`) of Aksoy–Rashid–Hasan–Tahar (`arXiv:2603.25682v1`):
block splitting (`splitBlock₁₁..₂₂`), four-block reconstruction (`fourBlockMat`), Schur-complement
Kron reduction (`kronRed`, `PartitionedWdgSys.kronRed`), the partitioned Laplacian predicate
(`KrLapPred`), block expansion and sign/row-sum lemmas (`PartitionedWdgSys.kr_lap_pred_exp`), and
closure of `IsLaplacian` under Kron reduction (`PartitionedWdgSys.Lred_is_Laplacian`).

In addition, we prove entrywise nonnegativity of `D⁻¹` for every invertible real Z-matrix with
nonnegative row sums (`inv_nonneg_of_isZMatrix_rowSum_nonneg`) via an elementary minimum-entry
block-factorization argument using
`Matrix.det_eq_principalMinor_mul_principalMinor_compl_of_block_zero`, deduce
`PartitionedWdgSys.D'_nonneg_of_krLapPred` and `PartitionedWdgSys.Lred_is_Laplacian_of_krLapPred`
unconditionally without assuming `0 ≤ D' i j`, and exhibit an explicit 4-node `PartitionedWdgSys ℕ`
witness clarifying the informal prose at `NTM.tex:897`.

## Main declarations

- `Papers.arxiv_2603_25682.splitBlock₁₁`, `splitBlock₁₂`, `splitBlock₂₁`, `splitBlock₂₂`,
  `fourBlockMat`, `eq_fourBlockMat_splitBlock`, `kronRed`, `PartitionedWdgSys.kronRed`.
- `Papers.arxiv_2603_25682.KrLapPred`, `PartitionedWdgSys.kr_lap_pred_exp`,
  `PartitionedWdgSys.Lred_is_Laplacian`.
- `Papers.arxiv_2603_25682.inv_nonneg_of_isZMatrix_rowSum_nonneg`,
  `PartitionedWdgSys.D'_nonneg_of_krLapPred`, `PartitionedWdgSys.Lred_is_Laplacian_of_krLapPred`,
  `PartitionedWdgSys.Lred_is_Laplacian_of_isUnit`.
- `Papers.arxiv_2603_25682.fourNodeKronSys`, `fourNodeKronSys_krLapPred`,
  `fourNodeKronSys_witness`, `exists_partitionedWdgSys_interior_neg_inv_nonneg`.

## Source correspondence

- `NTM.tex:876–906`: Definition `\label{DEF:KR}` (`(\ref{eq:lblok})`, `(\ref{eq:lred})`),
  `split_block`, `four_block_mat`, and `kron_red`.
- `NTM.tex:907–933`: `kr_lap_pred`, `kr_lap_pred_exp`, and `Lred_is_Laplacian` in locale
  `partitioned_wdg_sys`.

## Formalization Notes

None in the formal Isabelle/HOL lemmas. At `NTM.tex:897`, the informal prose describes the
eliminated diagonal submatrix `L[β, β]` as "an invertible and non-negative submatrix of L",
whereas `L[β, β]` is a Z-matrix with nonnegative row sums (and strictly negative off-diagonal
entries whenever `β` contains an edge) whose *inverse* `L[β, β]⁻¹` is entrywise nonnegative
(`D' $$ (i, j) ≥ 0` in `Lred_is_Laplacian` at `NTM.tex:929`, proved unconditionally by
`inv_nonneg_of_isZMatrix_rowSum_nonneg` and witnessed by `fourNodeKronSys_witness`).
-/

public section

namespace Papers.arxiv_2603_25682

open scoped Matrix

/-! ### 1. Block Splitting, Four-Block Reconstruction, and General Kron Reduction -/

section BlockSplitting

/-- Extract the top-left `a × a` submatrix of an `(a + b) × (a + b)` matrix (`split_block` 1,1). -/
def splitBlock₁₁ {a b : ℕ} {R : Type*} (M : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    Matrix (Fin a) (Fin a) R :=
  M.submatrix (Fin.castAdd b) (Fin.castAdd b)

theorem splitBlock₁₁_def {a b : ℕ} {R : Type*} (M : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    splitBlock₁₁ M = M.submatrix (Fin.castAdd b) (Fin.castAdd b) := (rfl)

@[simp]
theorem splitBlock₁₁_apply {a b : ℕ} {R : Type*} (M : Matrix (Fin (a + b)) (Fin (a + b)) R)
    (i j : Fin a) :
    splitBlock₁₁ M i j = M (Fin.castAdd b i) (Fin.castAdd b j) := by
  simp [splitBlock₁₁_def]

/-- Extract the top-right `a × b` submatrix of an `(a + b) × (a + b)` matrix (`split_block` 1,2). -/
def splitBlock₁₂ {a b : ℕ} {R : Type*} (M : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    Matrix (Fin a) (Fin b) R :=
  M.submatrix (Fin.castAdd b) (Fin.natAdd a)

theorem splitBlock₁₂_def {a b : ℕ} {R : Type*} (M : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    splitBlock₁₂ M = M.submatrix (Fin.castAdd b) (Fin.natAdd a) := (rfl)

@[simp]
theorem splitBlock₁₂_apply {a b : ℕ} {R : Type*} (M : Matrix (Fin (a + b)) (Fin (a + b)) R)
    (i : Fin a) (j : Fin b) :
    splitBlock₁₂ M i j = M (Fin.castAdd b i) (Fin.natAdd a j) := by
  simp [splitBlock₁₂_def]

/-- Extract the bottom-left `b × a` submatrix of an `(a + b) × (a + b)` matrix
(`split_block` 2,1). -/
def splitBlock₂₁ {a b : ℕ} {R : Type*} (M : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    Matrix (Fin b) (Fin a) R :=
  M.submatrix (Fin.natAdd a) (Fin.castAdd b)

theorem splitBlock₂₁_def {a b : ℕ} {R : Type*} (M : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    splitBlock₂₁ M = M.submatrix (Fin.natAdd a) (Fin.castAdd b) := (rfl)

@[simp]
theorem splitBlock₂₁_apply {a b : ℕ} {R : Type*} (M : Matrix (Fin (a + b)) (Fin (a + b)) R)
    (i : Fin b) (j : Fin a) :
    splitBlock₂₁ M i j = M (Fin.natAdd a i) (Fin.castAdd b j) := by
  simp [splitBlock₂₁_def]

/-- Extract the bottom-right `b × b` submatrix of an `(a + b) × (a + b)` matrix
(`split_block` 2,2). -/
def splitBlock₂₂ {a b : ℕ} {R : Type*} (M : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    Matrix (Fin b) (Fin b) R :=
  M.submatrix (Fin.natAdd a) (Fin.natAdd a)

theorem splitBlock₂₂_def {a b : ℕ} {R : Type*} (M : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    splitBlock₂₂ M = M.submatrix (Fin.natAdd a) (Fin.natAdd a) := (rfl)

@[simp]
theorem splitBlock₂₂_apply {a b : ℕ} {R : Type*} (M : Matrix (Fin (a + b)) (Fin (a + b)) R)
    (i j : Fin b) :
    splitBlock₂₂ M i j = M (Fin.natAdd a i) (Fin.natAdd a j) := by
  simp [splitBlock₂₂_def]

/-- Assemble four compatible blocks into an `(a + b) × (a + b)` matrix (`four_block_mat`). -/
def fourBlockMat {a b : ℕ} {R : Type*}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R)
    (C : Matrix (Fin b) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin (a + b)) (Fin (a + b)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)

theorem fourBlockMat_def {a b : ℕ} {R : Type*}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R)
    (C : Matrix (Fin b) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) :
    fourBlockMat A B C D =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D) := (rfl)

@[simp]
theorem fourBlockMat_apply_castAdd_castAdd {a b : ℕ} {R : Type*}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R)
    (C : Matrix (Fin b) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) (i j : Fin a) :
    fourBlockMat A B C D (Fin.castAdd b i) (Fin.castAdd b j) = A i j := by
  simp [fourBlockMat_def]

@[simp]
theorem fourBlockMat_apply_castAdd_natAdd {a b : ℕ} {R : Type*}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R)
    (C : Matrix (Fin b) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) (i : Fin a) (j : Fin b) :
    fourBlockMat A B C D (Fin.castAdd b i) (Fin.natAdd a j) = B i j := by
  simp [fourBlockMat_def]

@[simp]
theorem fourBlockMat_apply_natAdd_castAdd {a b : ℕ} {R : Type*}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R)
    (C : Matrix (Fin b) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) (i : Fin b) (j : Fin a) :
    fourBlockMat A B C D (Fin.natAdd a i) (Fin.castAdd b j) = C i j := by
  simp [fourBlockMat_def]

@[simp]
theorem fourBlockMat_apply_natAdd_natAdd {a b : ℕ} {R : Type*}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R)
    (C : Matrix (Fin b) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) (i j : Fin b) :
    fourBlockMat A B C D (Fin.natAdd a i) (Fin.natAdd a j) = D i j := by
  simp [fourBlockMat_def]

@[simp]
theorem splitBlock₁₁_fourBlockMat {a b : ℕ} {R : Type*}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R)
    (C : Matrix (Fin b) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) :
    splitBlock₁₁ (fourBlockMat A B C D) = A := by
  ext i j; simp

@[simp]
theorem splitBlock₁₂_fourBlockMat {a b : ℕ} {R : Type*}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R)
    (C : Matrix (Fin b) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) :
    splitBlock₁₂ (fourBlockMat A B C D) = B := by
  ext i j; simp

@[simp]
theorem splitBlock₂₁_fourBlockMat {a b : ℕ} {R : Type*}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R)
    (C : Matrix (Fin b) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) :
    splitBlock₂₁ (fourBlockMat A B C D) = C := by
  ext i j; simp

@[simp]
theorem splitBlock₂₂_fourBlockMat {a b : ℕ} {R : Type*}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R)
    (C : Matrix (Fin b) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) :
    splitBlock₂₂ (fourBlockMat A B C D) = D := by
  ext i j; simp

/-- Every `(a + b) × (a + b)` matrix equals `fourBlockMat` of its four split blocks. -/
theorem eq_fourBlockMat_splitBlock {a b : ℕ} {R : Type*}
    (M : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    M = fourBlockMat (splitBlock₁₁ M) (splitBlock₁₂ M) (splitBlock₂₁ M) (splitBlock₂₂ M) := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;> simp

/-- Equality of four-block matrices is equivalent to equality of all four blocks. -/
theorem fourBlockMat_inj {a b : ℕ} {R : Type*}
    {A A' : Matrix (Fin a) (Fin a) R} {B B' : Matrix (Fin a) (Fin b) R}
    {C C' : Matrix (Fin b) (Fin a) R} {D D' : Matrix (Fin b) (Fin b) R} :
    fourBlockMat A B C D = fourBlockMat A' B' C' D' ↔
      A = A' ∧ B = B' ∧ C = C' ∧ D = D' := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa using congrArg splitBlock₁₁ h
  · simpa using congrArg splitBlock₁₂ h
  · simpa using congrArg splitBlock₂₁ h
  · simpa using congrArg splitBlock₂₂ h
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Block characterization of `(fourBlockMat A B C D) *ᵥ 1 = 0`. -/
theorem fourBlockMat_mulVec_one_eq_zero_iff {a b : ℕ} {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin a) (Fin b) R)
    (C : Matrix (Fin b) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) :
    fourBlockMat A B C D *ᵥ (1 : Fin (a + b) → R) = 0 ↔
      A *ᵥ (1 : Fin a → R) + B *ᵥ (1 : Fin b → R) = 0 ∧
        C *ᵥ (1 : Fin a → R) + D *ᵥ (1 : Fin b → R) = 0 := by
  have h1 : ∀ i : Fin a,
      (fourBlockMat A B C D *ᵥ (1 : Fin (a + b) → R)) (Fin.castAdd b i) =
        (A *ᵥ (1 : Fin a → R) + B *ᵥ (1 : Fin b → R)) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.add_apply]
    rw [Fin.sum_univ_add]
    simp
  have h2 : ∀ i : Fin b,
      (fourBlockMat A B C D *ᵥ (1 : Fin (a + b) → R)) (Fin.natAdd a i) =
        (C *ᵥ (1 : Fin a → R) + D *ᵥ (1 : Fin b → R)) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.add_apply]
    rw [Fin.sum_univ_add]
    simp
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simpa [h1 i] using congrFun h (Fin.castAdd b i)
    · simpa [h2 i] using congrFun h (Fin.natAdd a i)
  · rintro ⟨hab, hcd⟩
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · simpa [h1 i] using congrFun hab i
    · simpa [h2 i] using congrFun hcd i

/-- Casting an `m × m` matrix to `(a + b) × (a + b)` via `h : m = a + b` is equivalent to casting
a target `n × n` matrix back via `h`. -/
theorem submatrix_finCast_eq_iff {m n : ℕ} {R : Type*}
    (M : Matrix (Fin m) (Fin m) R) (N : Matrix (Fin n) (Fin n) R) (h : m = n) :
    M.submatrix (Fin.cast h.symm) (Fin.cast h.symm) = N ↔
      M = N.submatrix (Fin.cast h) (Fin.cast h) := by
  subst h
  simp

/-- Generalized Kron reduction (`kron_red`) of an `m × m` matrix over a field `R` along
`m = a + b`, computing the Schur complement `A - B * D⁻¹ * C` of the `(a, b)` block
decomposition. -/
noncomputable def kronRed {m : ℕ} {R : Type*} [Field R] (M : Matrix (Fin m) (Fin m) R)
    (a b : ℕ) (h : m = a + b) : Matrix (Fin a) (Fin a) R :=
  let M' := M.submatrix (Fin.cast h.symm) (Fin.cast h.symm)
  splitBlock₁₁ M' - splitBlock₁₂ M' * (splitBlock₂₂ M')⁻¹ * splitBlock₂₁ M'

theorem kronRed_def {m : ℕ} {R : Type*} [Field R] (M : Matrix (Fin m) (Fin m) R)
    (a b : ℕ) (h : m = a + b) :
    kronRed M a b h =
      splitBlock₁₁ (M.submatrix (Fin.cast h.symm) (Fin.cast h.symm)) -
        splitBlock₁₂ (M.submatrix (Fin.cast h.symm) (Fin.cast h.symm)) *
          (splitBlock₂₂ (M.submatrix (Fin.cast h.symm) (Fin.cast h.symm)))⁻¹ *
          splitBlock₂₁ (M.submatrix (Fin.cast h.symm) (Fin.cast h.symm)) := (rfl)

/-- When the cast matrix equals `fourBlockMat A B C D`, `kronRed` simplifies to
`A - B * D⁻¹ * C`. -/
theorem kronRed_eq_of_eq_fourBlockMat {m a b : ℕ} {R : Type*} [Field R]
    {M : Matrix (Fin m) (Fin m) R} {h : m = a + b}
    {A : Matrix (Fin a) (Fin a) R} {B : Matrix (Fin a) (Fin b) R}
    {C : Matrix (Fin b) (Fin a) R} {D : Matrix (Fin b) (Fin b) R}
    (hM : M.submatrix (Fin.cast h.symm) (Fin.cast h.symm) = fourBlockMat A B C D) :
    kronRed M a b h = A - B * D⁻¹ * C := by
  rw [kronRed_def, hM]
  simp

end BlockSplitting

/-! ### 2. `PartitionedWdgSys` Kron Reduction, `KrLapPred`, and Closure -/

section PartitionedKron

/-- Kron-reduced matrix `\mathcal{L}_{red}` of a `PartitionedWdgSys` eliminating `G.n2`
(`kron_red \mathcal{L} N1 N2`). -/
noncomputable def PartitionedWdgSys.kronRed {α : Type*} [DecidableEq α]
    (G : PartitionedWdgSys α) : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ :=
  Papers.arxiv_2603_25682.kronRed G.lapMat G.n1.length G.n2.length G.nodes_length_eq_add

theorem PartitionedWdgSys.kronRed_def {α : Type*} [DecidableEq α] (G : PartitionedWdgSys α) :
    G.kronRed =
      Papers.arxiv_2603_25682.kronRed G.lapMat G.n1.length G.n2.length G.nodes_length_eq_add :=
  (rfl)

/-- Partitioned Laplacian block-decomposition and invertibility predicate (`kr_lap_pred` in
`NTM.tex:911`): `G.lapMat` reindexes to `fourBlockMat A B C D` and `D'` is a two-sided inverse
of `D`. -/
def KrLapPred {α : Type*} [DecidableEq α] (G : PartitionedWdgSys α)
    (A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ)
    (B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ)
    (C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ)
    (D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ) : Prop :=
  G.lapMat.submatrix (Fin.cast G.nodes_length_eq_add.symm)
      (Fin.cast G.nodes_length_eq_add.symm) = fourBlockMat A B C D ∧
    D * D' = 1 ∧ D' * D = 1

theorem krLapPred_def {α : Type*} [DecidableEq α] (G : PartitionedWdgSys α)
    (A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ)
    (B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ)
    (C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ)
    (D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ) :
    KrLapPred G A B C D D' ↔
      G.lapMat.submatrix (Fin.cast G.nodes_length_eq_add.symm)
          (Fin.cast G.nodes_length_eq_add.symm) = fourBlockMat A B C D ∧
        D * D' = 1 ∧ D' * D = 1 := Iff.rfl

@[simp]
theorem krLapPred_iff {α : Type*} [DecidableEq α] {G : PartitionedWdgSys α}
    {A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ}
    {B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ}
    {C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ}
    {D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ} :
    KrLapPred G A B C D D' ↔
      G.lapMat.submatrix (Fin.cast G.nodes_length_eq_add.symm)
          (Fin.cast G.nodes_length_eq_add.symm) = fourBlockMat A B C D ∧
        D * D' = 1 ∧ D' * D = 1 := Iff.rfl

namespace KrLapPred

variable {α : Type*} [DecidableEq α] {G : PartitionedWdgSys α}
  {A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ}
  {B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ}
  {C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ}
  {D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ}

/-- The cast Laplacian matrix equals `fourBlockMat A B C D`. -/
theorem lapMat_submatrix_eq (hkr : KrLapPred G A B C D D') :
    G.lapMat.submatrix (Fin.cast G.nodes_length_eq_add.symm)
      (Fin.cast G.nodes_length_eq_add.symm) = fourBlockMat A B C D :=
  (krLapPred_iff.mp hkr).1

/-- `G.lapMat` equals `fourBlockMat A B C D` cast back along `G.nodes_length_eq_add`. -/
theorem lapMat_eq (hkr : KrLapPred G A B C D D') :
    G.lapMat =
      (fourBlockMat A B C D).submatrix (Fin.cast G.nodes_length_eq_add)
        (Fin.cast G.nodes_length_eq_add) :=
  (submatrix_finCast_eq_iff _ _ G.nodes_length_eq_add).mp hkr.lapMat_submatrix_eq

/-- Right-inverse equation `D * D' = 1`. -/
theorem mul_inv_eq_one (hkr : KrLapPred G A B C D D') : D * D' = 1 :=
  (krLapPred_iff.mp hkr).2.1

/-- Left-inverse equation `D' * D = 1`. -/
theorem inv_mul_eq_one (hkr : KrLapPred G A B C D D') : D' * D = 1 :=
  (krLapPred_iff.mp hkr).2.2

/-- Invertibility of `D` as a matrix unit from `KrLapPred`. -/
theorem isUnit (hkr : KrLapPred G A B C D D') : IsUnit D :=
  ⟨⟨D, D', hkr.mul_inv_eq_one, hkr.inv_mul_eq_one⟩, rfl⟩

/-- The inverse witness `D'` in `KrLapPred` coincides with `D⁻¹`. -/
theorem inv_eq (hkr : KrLapPred G A B C D D') : D' = D⁻¹ :=
  (Matrix.inv_eq_right_inv hkr.mul_inv_eq_one).symm

/-- `D⁻¹ = D'` under `KrLapPred`. -/
theorem inv_eq' (hkr : KrLapPred G A B C D D') : D⁻¹ = D' :=
  Matrix.inv_eq_right_inv hkr.mul_inv_eq_one

end KrLapPred

/-- Construct `KrLapPred` directly whenever the `(2, 2)` block of `G.lapMat` is a unit. -/
theorem krLapPred_of_isUnit {α : Type*} [DecidableEq α] (G : PartitionedWdgSys α)
    {A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ}
    {B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ}
    {C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ}
    {D : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ}
    (hblock : G.lapMat.submatrix (Fin.cast G.nodes_length_eq_add.symm)
      (Fin.cast G.nodes_length_eq_add.symm) = fourBlockMat A B C D)
    (hunit : IsUnit D) :
    KrLapPred G A B C D D⁻¹ := by
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hunit
  exact krLapPred_iff.mpr
    ⟨hblock, Matrix.mul_nonsing_inv D hdet, Matrix.nonsing_inv_mul D hdet⟩

private lemma isLaplacian_submatrix_finCast {m n : ℕ} {L : Matrix (Fin m) (Fin m) ℝ}
    (hL : IsLaplacian L) (h : m = n) :
    IsLaplacian (L.submatrix (Fin.cast h.symm) (Fin.cast h.symm)) := by
  subst h
  exact hL

private lemma castAdd_ne_natAdd {a b : ℕ} (i : Fin a) (j : Fin b) :
    Fin.castAdd b i ≠ Fin.natAdd a j := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private lemma isZMatrix_block₁₁_of_isLaplacian {a b : ℕ}
    {A : Matrix (Fin a) (Fin a) ℝ} {B : Matrix (Fin a) (Fin b) ℝ}
    {C : Matrix (Fin b) (Fin a) ℝ} {D : Matrix (Fin b) (Fin b) ℝ}
    (hL : IsLaplacian (fourBlockMat A B C D)) : A.IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  have hij' : Fin.castAdd b i ≠ Fin.castAdd b j := fun h ↦
    hij (Fin.ext (by simpa using congrArg Fin.val h))
  simpa using hL.offDiag_nonpos hij'

private lemma block₁₂_nonpos_of_isLaplacian {a b : ℕ}
    {A : Matrix (Fin a) (Fin a) ℝ} {B : Matrix (Fin a) (Fin b) ℝ}
    {C : Matrix (Fin b) (Fin a) ℝ} {D : Matrix (Fin b) (Fin b) ℝ}
    (hL : IsLaplacian (fourBlockMat A B C D)) : ∀ i j, B i j ≤ 0 := by
  intro i j
  simpa using hL.offDiag_nonpos (castAdd_ne_natAdd i j)

private lemma block₂₁_nonpos_of_isLaplacian {a b : ℕ}
    {A : Matrix (Fin a) (Fin a) ℝ} {B : Matrix (Fin a) (Fin b) ℝ}
    {C : Matrix (Fin b) (Fin a) ℝ} {D : Matrix (Fin b) (Fin b) ℝ}
    (hL : IsLaplacian (fourBlockMat A B C D)) : ∀ i j, C i j ≤ 0 := by
  intro i j
  simpa using hL.offDiag_nonpos (castAdd_ne_natAdd j i).symm

private lemma isZMatrix_block₂₂_of_isLaplacian {a b : ℕ}
    {A : Matrix (Fin a) (Fin a) ℝ} {B : Matrix (Fin a) (Fin b) ℝ}
    {C : Matrix (Fin b) (Fin a) ℝ} {D : Matrix (Fin b) (Fin b) ℝ}
    (hL : IsLaplacian (fourBlockMat A B C D)) : D.IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  have hij' : Fin.natAdd a i ≠ Fin.natAdd a j := fun h ↦
    hij (Fin.ext (by simpa using congrArg Fin.val h))
  simpa using hL.offDiag_nonpos hij'

private lemma block_mulVec_one_of_isLaplacian {a b : ℕ}
    {A : Matrix (Fin a) (Fin a) ℝ} {B : Matrix (Fin a) (Fin b) ℝ}
    {C : Matrix (Fin b) (Fin a) ℝ} {D : Matrix (Fin b) (Fin b) ℝ}
    (hL : IsLaplacian (fourBlockMat A B C D)) :
    A *ᵥ (1 : Fin a → ℝ) + B *ᵥ (1 : Fin b → ℝ) = 0 ∧
      C *ᵥ (1 : Fin a → ℝ) + D *ᵥ (1 : Fin b → ℝ) = 0 := by
  refine (fourBlockMat_mulVec_one_eq_zero_iff A B C D).mp ?_
  ext i
  simpa [Matrix.mulVec, dotProduct] using hL.row_sum_eq_zero i

private lemma isLaplacian_schurComplement {a b : ℕ}
    {A : Matrix (Fin a) (Fin a) ℝ} {B : Matrix (Fin a) (Fin b) ℝ}
    {C : Matrix (Fin b) (Fin a) ℝ} {D D' : Matrix (Fin b) (Fin b) ℝ}
    (hL : IsLaplacian (fourBlockMat A B C D))
    (hD'D : D' * D = 1) (hD' : ∀ i j, 0 ≤ D' i j) :
    IsLaplacian (A - B * D' * C) := by
  have hA : A.IsZMatrix := isZMatrix_block₁₁_of_isLaplacian hL
  have hB : ∀ i j, B i j ≤ 0 := block₁₂_nonpos_of_isLaplacian hL
  have hC : ∀ i j, C i j ≤ 0 := block₂₁_nonpos_of_isLaplacian hL
  obtain ⟨hAB, hCD⟩ := block_mulVec_one_of_isLaplacian hL
  have hBD'_nonpos : ∀ i k, (B * D') i k ≤ 0 := fun i k ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonpos_of_nonneg (hB i l) (hD' l k)
  have hBDC_nonneg : ∀ i j, 0 ≤ (B * D' * C) i j := fun i j ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg_of_nonpos_of_nonpos (hBD'_nonpos i k) (hC k j)
  have hoff : ∀ i j : Fin a, i ≠ j → (A - B * D' * C) i j ≤ 0 := fun i j hij ↦ by
    rw [Matrix.sub_apply]
    exact sub_nonpos.mpr (le_trans (hA.offDiag_nonpos hij) (hBDC_nonneg i j))
  have hmulVec : (A - B * D' * C) *ᵥ (1 : Fin a → ℝ) = 0 := by
    have hC1 : C *ᵥ (1 : Fin a → ℝ) = -(D *ᵥ (1 : Fin b → ℝ)) := eq_neg_of_add_eq_zero_left hCD
    calc
      (A - B * D' * C) *ᵥ (1 : Fin a → ℝ)
          = A *ᵥ (1 : Fin a → ℝ) - (B * D') *ᵥ (C *ᵥ (1 : Fin a → ℝ)) := by
              rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec]
      _ = A *ᵥ (1 : Fin a → ℝ) - B *ᵥ (D' *ᵥ (-(D *ᵥ (1 : Fin b → ℝ)))) := by
            rw [hC1, Matrix.mulVec_mulVec]
      _ = A *ᵥ (1 : Fin a → ℝ) + B *ᵥ ((D' * D) *ᵥ (1 : Fin b → ℝ)) := by
            rw [Matrix.mulVec_neg, Matrix.mulVec_neg, sub_neg_eq_add,
              show D' *ᵥ (D *ᵥ (1 : Fin b → ℝ)) = (D' * D) *ᵥ (1 : Fin b → ℝ) from
                Matrix.mulVec_mulVec (1 : Fin b → ℝ) D' D]
      _ = A *ᵥ (1 : Fin a → ℝ) + B *ᵥ (1 : Fin b → ℝ) := by rw [hD'D, Matrix.one_mulVec]
      _ = 0 := hAB
  have hrow : ∀ i : Fin a, ∑ j : Fin a, (A - B * D' * C) i j = 0 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun hmulVec i
  have hdiag : ∀ i : Fin a, 0 ≤ (A - B * D' * C) i i := fun i ↦ by
    have hsum := hrow i
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (A - B * D' * C) i j)
      (Finset.mem_univ i)] at hsum
    have herase : ∑ j ∈ Finset.univ.erase i, (A - B * D' * C) i j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
    linarith
  exact isLaplacian_iff.mpr ⟨hoff, hdiag, hrow⟩

namespace PartitionedWdgSys

variable {α : Type*} [DecidableEq α] (G : PartitionedWdgSys α)

/-- Expansion lemma (`kr_lap_pred_exp` in `NTM.tex:910–919`): from `KrLapPred G A B C D D'`,
`G.lapMat` reindexes to `fourBlockMat A B C D` and `G.kronRed = A - B * D' * C`. -/
theorem kr_lap_pred_exp
    {A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ}
    {B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ}
    {C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ}
    {D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ}
    (hkr : KrLapPred G A B C D D') :
    G.lapMat =
        (fourBlockMat A B C D).submatrix (Fin.cast G.nodes_length_eq_add)
          (Fin.cast G.nodes_length_eq_add) ∧
      G.kronRed = A - B * D' * C := by
  refine ⟨hkr.lapMat_eq, ?_⟩
  rw [PartitionedWdgSys.kronRed_def, kronRed_eq_of_eq_fourBlockMat hkr.lapMat_submatrix_eq,
    hkr.inv_eq']

private lemma isLaplacian_fourBlockMat_of_krLapPred
    {A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ}
    {B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ}
    {C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ}
    {D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ}
    (hkr : KrLapPred G A B C D D') :
    IsLaplacian (fourBlockMat A B C D) := by
  rw [← hkr.lapMat_submatrix_eq]
  exact isLaplacian_submatrix_finCast G.L_laplacian G.nodes_length_eq_add

/-- Under `KrLapPred`, the `(1, 1)` block `A` is a Z-matrix. -/
theorem block₁₁_isZMatrix_of_krLapPred
    {A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ}
    {B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ}
    {C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ}
    {D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ}
    (hkr : KrLapPred G A B C D D') : A.IsZMatrix :=
  isZMatrix_block₁₁_of_isLaplacian (G.isLaplacian_fourBlockMat_of_krLapPred hkr)

/-- Under `KrLapPred`, the `(1, 2)` block `B` is entrywise nonpositive. -/
theorem block₁₂_nonpos_of_krLapPred
    {A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ}
    {B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ}
    {C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ}
    {D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ}
    (hkr : KrLapPred G A B C D D') : ∀ i j, B i j ≤ 0 :=
  block₁₂_nonpos_of_isLaplacian (G.isLaplacian_fourBlockMat_of_krLapPred hkr)

/-- Under `KrLapPred`, the `(2, 1)` block `C` is entrywise nonpositive. -/
theorem block₂₁_nonpos_of_krLapPred
    {A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ}
    {B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ}
    {C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ}
    {D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ}
    (hkr : KrLapPred G A B C D D') : ∀ i j, C i j ≤ 0 :=
  block₂₁_nonpos_of_isLaplacian (G.isLaplacian_fourBlockMat_of_krLapPred hkr)

/-- Under `KrLapPred`, the `(2, 2)` block `D` is a Z-matrix. -/
theorem block₂₂_isZMatrix_of_krLapPred
    {A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ}
    {B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ}
    {C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ}
    {D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ}
    (hkr : KrLapPred G A B C D D') : D.IsZMatrix :=
  isZMatrix_block₂₂_of_isLaplacian (G.isLaplacian_fourBlockMat_of_krLapPred hkr)

/-- Under `KrLapPred`, the top block row satisfies `A *ᵥ 1 + B *ᵥ 1 = 0`. -/
theorem block₁_mulVec_one_of_krLapPred
    {A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ}
    {B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ}
    {C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ}
    {D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ}
    (hkr : KrLapPred G A B C D D') :
    A *ᵥ (1 : Fin G.n1.length → ℝ) + B *ᵥ (1 : Fin G.n2.length → ℝ) = 0 :=
  (block_mulVec_one_of_isLaplacian (G.isLaplacian_fourBlockMat_of_krLapPred hkr)).1

/-- Under `KrLapPred`, the bottom block row satisfies `C *ᵥ 1 + D *ᵥ 1 = 0`. -/
theorem block₂_mulVec_one_of_krLapPred
    {A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ}
    {B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ}
    {C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ}
    {D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ}
    (hkr : KrLapPred G A B C D D') :
    C *ᵥ (1 : Fin G.n1.length → ℝ) + D *ᵥ (1 : Fin G.n2.length → ℝ) = 0 :=
  (block_mulVec_one_of_isLaplacian (G.isLaplacian_fourBlockMat_of_krLapPred hkr)).2

/-- Under `KrLapPred`, every row sum of the eliminated block `D` is nonnegative. -/
theorem block₂₂_rowSum_nonneg_of_krLapPred
    {A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ}
    {B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ}
    {C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ}
    {D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ}
    (hkr : KrLapPred G A B C D D') : ∀ i : Fin G.n2.length, 0 ≤ ∑ j, D i j := by
  intro i
  have hrow := congrFun (G.block₂_mulVec_one_of_krLapPred hkr) i
  simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at hrow
  have hC : ∑ j, C i j ≤ 0 := Finset.sum_nonpos fun j _ ↦ G.block₂₁_nonpos_of_krLapPred hkr i j
  linarith

/-- Closure of `IsLaplacian` under Kron reduction (`Lred_is_Laplacian` in `NTM.tex:927–931`):
assuming `KrLapPred G A B C D D'` and `∀ i j, 0 ≤ D' i j`, `G.kronRed` is a Laplacian matrix. -/
theorem Lred_is_Laplacian
    {A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ}
    {B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ}
    {C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ}
    {D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ}
    (hkr : KrLapPred G A B C D D') (hD' : ∀ i j, 0 ≤ D' i j) :
    IsLaplacian G.kronRed := by
  rw [(G.kr_lap_pred_exp hkr).2]
  exact isLaplacian_schurComplement (G.isLaplacian_fourBlockMat_of_krLapPred hkr)
    hkr.inv_mul_eq_one hD'

end PartitionedWdgSys

end PartitionedKron

/-! ### 3. Entrywise Nonnegativity of `D⁻¹` and Unconditional Closure -/

section AutomaticInverseNonneg

/-- Inverse-monotonicity for invertible real Z-matrices with nonnegative row sums: if `D` is a
unit Z-matrix with `0 ≤ ∑ j, D i j` for every row `i`, and `0 ≤ D *ᵥ x` entrywise, then `0 ≤ x`
entrywise. -/
theorem nonneg_of_isZMatrix_rowSum_nonneg_mulVec_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    {D : Matrix κ κ ℝ} (hZ : D.IsZMatrix) (hrow : ∀ i, 0 ≤ ∑ j, D i j) (hunit : IsUnit D)
    {x : κ → ℝ} (hx : ∀ i, 0 ≤ (D *ᵥ x) i) : ∀ i, 0 ≤ x i := by
  by_contra hneg
  push Not at hneg
  obtain ⟨k, hk⟩ := hneg
  obtain ⟨i₀, _, hi₀_min⟩ :=
    Set.exists_min_image (Set.univ : Set κ) x Set.finite_univ ⟨k, Set.mem_univ k⟩
  let m : ℝ := x i₀
  have hm_le : ∀ j : κ, m ≤ x j := fun j ↦ hi₀_min j (Set.mem_univ j)
  have hm_neg : m < 0 := lt_of_le_of_lt (hm_le k) hk
  let S : Finset κ := Finset.univ.filter fun i ↦ x i = m
  have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
  have hzero_and_row : ∀ i ∈ S, (∑ j, D i j = 0) ∧ ∀ j ∉ S, D i j = 0 := by
    intro i hi
    have hxi : x i = m := (Finset.mem_filter.mp hi).2
    have hdecomp : (D *ᵥ x) i = m * (∑ j, D i j) + ∑ j, D i j * (x j - m) := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hm_row : m * (∑ j, D i j) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm_neg.le (hrow i)
    have hterm_nonpos : ∀ j : κ, D i j * (x j - m) ≤ 0 := fun j ↦ by
      by_cases hj : j ∈ S
      · have hxj : x j = m := (Finset.mem_filter.mp hj).2
        simp [hxj]
      · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hij) (sub_nonneg.mpr (hm_le j))
    have hsum_nonpos : ∑ j, D i j * (x j - m) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ hterm_nonpos j
    have hDxi : 0 ≤ (D *ᵥ x) i := hx i
    rw [hdecomp] at hDxi
    have h1 : m * (∑ j, D i j) = 0 := by linarith
    have h2 : ∑ j, D i j * (x j - m) = 0 := by linarith
    have hrow_i : ∑ j, D i j = 0 := (mul_eq_zero.mp h1).resolve_left hm_neg.ne
    have hneg_sum : ∑ j, -(D i j * (x j - m)) = 0 := by
      rw [Finset.sum_neg_distrib, h2, neg_zero]
    have hterm_zero : ∀ j : κ, D i j * (x j - m) = 0 := fun j ↦ by
      have hpos : -(D i j * (x j - m)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ neg_nonneg.mpr (hterm_nonpos l)).mp
          hneg_sum j (Finset.mem_univ j)
      linarith
    refine ⟨hrow_i, fun j hj ↦ ?_⟩
    have hxj_ne : x j ≠ m := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    have hdiff_ne : x j - m ≠ 0 := sub_ne_zero.mpr hxj_ne
    exact (mul_eq_zero.mp (hterm_zero j)).resolve_right hdiff_ne
  have hzero_block : ∀ i ∉ Sᶜ, ∀ j ∈ Sᶜ, D i j = 0 := fun i hi j hj ↦
    (hzero_and_row i (Finset.notMem_compl.mp hi)).2 j (Finset.mem_compl.mp hj)
  have hdet_fac : D.det = D.principalMinor Sᶜ * D.principalMinor S := by
    simpa [compl_compl] using
      Matrix.det_eq_principalMinor_mul_principalMinor_compl_of_block_zero hzero_block
  let DS : Matrix ↥S ↥S ℝ := D.submatrix (Subtype.val : ↥S → κ) Subtype.val
  have hDS_mulVec : DS *ᵥ (1 : ↥S → ℝ) = 0 := by
    ext ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply, DS,
      Matrix.submatrix_apply]
    rw [Finset.sum_coe_sort S (fun j ↦ D i j)]
    have hsplit := Finset.sum_add_sum_compl S (fun j ↦ D i j)
    have hcompl : ∑ j ∈ Sᶜ, D i j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ (hzero_and_row i hi).2 j (Finset.mem_compl.mp hj)
    have htot := (hzero_and_row i hi).1
    linarith
  obtain ⟨i₁, hi₁⟩ := hS_ne
  have hone_ne : (1 : ↥S → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨⟨i₁, hi₁⟩, by simp⟩
  have hminor_zero : D.principalMinor S = 0 := by
    rw [Matrix.principalMinor_def]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨(1 : ↥S → ℝ), hone_ne, hDS_mulVec⟩
  have hdet_zero : D.det = 0 := by rw [hdet_fac, hminor_zero, mul_zero]
  exact ((Matrix.isUnit_iff_isUnit_det D).mp hunit).ne_zero hdet_zero

/-- For any invertible real Z-matrix `D` with nonnegative row sums (`∀ i, 0 ≤ ∑ j, D i j`), the
inverse matrix `D⁻¹` is entrywise nonnegative (`∀ i j, 0 ≤ D⁻¹ i j`). -/
theorem inv_nonneg_of_isZMatrix_rowSum_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    {D : Matrix κ κ ℝ} (hZ : D.IsZMatrix) (hrow : ∀ i, 0 ≤ ∑ j, D i j) (hunit : IsUnit D) :
    ∀ i j, 0 ≤ D⁻¹ i j := by
  intro i j
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hunit
  let x : κ → ℝ := D⁻¹ *ᵥ Pi.single j (1 : ℝ)
  have hDx : D *ᵥ x = Pi.single j (1 : ℝ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D hdet, Matrix.one_mulVec]
  have hDx_nonneg : ∀ r : κ, 0 ≤ (D *ᵥ x) r := fun r ↦ by
    rw [hDx]
    by_cases hrj : r = j
    · subst hrj; simp
    · simp [Pi.single_eq_of_ne hrj]
  have hx_nonneg := nonneg_of_isZMatrix_rowSum_nonneg_mulVec_nonneg hZ hrow hunit hDx_nonneg i
  simpa [x, Matrix.mulVec_single_one] using hx_nonneg

namespace PartitionedWdgSys

variable {α : Type*} [DecidableEq α] (G : PartitionedWdgSys α)

/-- Under `KrLapPred`, entrywise nonnegativity `0 ≤ D' i j` follows automatically from `D` being
an invertible Z-matrix with nonnegative row sums. -/
theorem D'_nonneg_of_krLapPred
    {A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ}
    {B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ}
    {C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ}
    {D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ}
    (hkr : KrLapPred G A B C D D') : ∀ i j, 0 ≤ D' i j := by
  rw [hkr.inv_eq]
  exact inv_nonneg_of_isZMatrix_rowSum_nonneg (G.block₂₂_isZMatrix_of_krLapPred hkr)
    (G.block₂₂_rowSum_nonneg_of_krLapPred hkr) hkr.isUnit

/-- Unconditional closure of `IsLaplacian` under `KrLapPred`, discharging `0 ≤ D' i j` via
`inv_nonneg_of_isZMatrix_rowSum_nonneg`. -/
theorem Lred_is_Laplacian_of_krLapPred
    {A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ}
    {B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ}
    {C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ}
    {D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ}
    (hkr : KrLapPred G A B C D D') : IsLaplacian G.kronRed :=
  G.Lred_is_Laplacian hkr (G.D'_nonneg_of_krLapPred hkr)

/-- `G.kronRed` is a Laplacian matrix whenever the `(2, 2)` block of `G.lapMat` is a unit. -/
theorem Lred_is_Laplacian_of_isUnit
    (hunit : IsUnit (splitBlock₂₂ (G.lapMat.submatrix
      (Fin.cast G.nodes_length_eq_add.symm) (Fin.cast G.nodes_length_eq_add.symm)))) :
    IsLaplacian G.kronRed := by
  let M' := G.lapMat.submatrix
    (Fin.cast G.nodes_length_eq_add.symm) (Fin.cast G.nodes_length_eq_add.symm)
  exact G.Lred_is_Laplacian_of_krLapPred
    (krLapPred_of_isUnit G (eq_fourBlockMat_splitBlock M') hunit)

end PartitionedWdgSys

end AutomaticInverseNonneg

/-! ### 4. Concrete 4-Node Witness Clarifying `NTM.tex:897` -/

section Witness

/-- Concrete 4-node partitioned weighted directed graph (`n1 = [0, 1]`, `n2 = [2, 3]`) with
interior edge `(2, 3)` and boundary edges `(2, 0)` and `(3, 1)` of unit weight. -/
def fourNodeKronSys : PartitionedWdgSys ℕ where
  nodes := [0, 1, 2, 3]
  edges := [(2, 3), (2, 0), (3, 1)]
  network_wf := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  distincts := by decide
  edges_nempty := by decide
  no_multi_edg := by decide
  wei e := if e = (2, 3) ∨ e = (2, 0) ∨ e = (3, 1) then 1 else 0
  positive := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> norm_num
  zero := by
    intro x y
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    split_ifs with h <;> simp_all
  n1 := [0, 1]
  n2 := [2, 3]
  subnodes := rfl
  sub_ge2 := by decide
  n2_ne := by decide

/-- Length of the retained boundary node list of `fourNodeKronSys`. -/
theorem fourNodeKronSys_n1_length : fourNodeKronSys.n1.length = 2 := by
  simp [fourNodeKronSys]

/-- Length of the eliminated interior node list of `fourNodeKronSys`. -/
theorem fourNodeKronSys_n2_length : fourNodeKronSys.n2.length = 2 := by
  simp [fourNodeKronSys]

/-- Total node count of `fourNodeKronSys`. -/
theorem fourNodeKronSys_nodes_length : fourNodeKronSys.nodes.length = 4 := by
  simp [fourNodeKronSys]

/-- Top-left `2 × 2` block `A = 0` of `fourNodeKronSys.lapMat`. -/
def fourNodeBlockA :
    Matrix (Fin fourNodeKronSys.n1.length) (Fin fourNodeKronSys.n1.length) ℝ := 0

theorem fourNodeBlockA_def : fourNodeBlockA = 0 := (rfl)

@[simp]
theorem fourNodeBlockA_apply (i j : Fin fourNodeKronSys.n1.length) :
    fourNodeBlockA i j = 0 := by
  rw [fourNodeBlockA_def]; rfl

/-- Top-right `2 × 2` block `B = 0` of `fourNodeKronSys.lapMat`. -/
def fourNodeBlockB :
    Matrix (Fin fourNodeKronSys.n1.length) (Fin fourNodeKronSys.n2.length) ℝ := 0

theorem fourNodeBlockB_def : fourNodeBlockB = 0 := (rfl)

@[simp]
theorem fourNodeBlockB_apply (i : Fin fourNodeKronSys.n1.length)
    (j : Fin fourNodeKronSys.n2.length) :
    fourNodeBlockB i j = 0 := by
  rw [fourNodeBlockB_def]; rfl

/-- Bottom-left `2 × 2` block `C = -I₂` of `fourNodeKronSys.lapMat`. -/
def fourNodeBlockC :
    Matrix (Fin fourNodeKronSys.n2.length) (Fin fourNodeKronSys.n1.length) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then -1 else 0

theorem fourNodeBlockC_def :
    fourNodeBlockC =
      Matrix.of fun (i : Fin fourNodeKronSys.n2.length)
          (j : Fin fourNodeKronSys.n1.length) ↦
        if (i : ℕ) = (j : ℕ) then -1 else 0 := (rfl)

@[simp]
theorem fourNodeBlockC_apply (i : Fin fourNodeKronSys.n2.length)
    (j : Fin fourNodeKronSys.n1.length) :
    fourNodeBlockC i j = if (i : ℕ) = (j : ℕ) then -1 else 0 := by
  rw [fourNodeBlockC_def]; rfl

/-- Bottom-right `2 × 2` block `D = [[2, -1], [0, 1]]` of `fourNodeKronSys.lapMat`. -/
def fourNodeBlockD :
    Matrix (Fin fourNodeKronSys.n2.length) (Fin fourNodeKronSys.n2.length) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 2
    else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then -1
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1
    else 0

theorem fourNodeBlockD_def :
    fourNodeBlockD =
      Matrix.of fun (i j : Fin fourNodeKronSys.n2.length) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 2
        else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then -1
        else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1
        else 0 := (rfl)

@[simp]
theorem fourNodeBlockD_apply (i j : Fin fourNodeKronSys.n2.length) :
    fourNodeBlockD i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 2
      else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then -1
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1
      else 0 := by
  rw [fourNodeBlockD_def]; rfl

/-- Explicit inverse `D' = [[1/2, 1/2], [0, 1]]` of `fourNodeBlockD`. -/
noncomputable def fourNodeBlockDInv :
    Matrix (Fin fourNodeKronSys.n2.length) (Fin fourNodeKronSys.n2.length) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = 0 then 1 / 2 else if (j : ℕ) = 1 then 1 else 0

theorem fourNodeBlockDInv_def :
    fourNodeBlockDInv =
      Matrix.of fun (i j : Fin fourNodeKronSys.n2.length) ↦
        if (i : ℕ) = 0 then 1 / 2 else if (j : ℕ) = 1 then 1 else 0 := (rfl)

@[simp]
theorem fourNodeBlockDInv_apply (i j : Fin fourNodeKronSys.n2.length) :
    fourNodeBlockDInv i j =
      if (i : ℕ) = 0 then 1 / 2 else if (j : ℕ) = 1 then 1 else 0 := by
  rw [fourNodeBlockDInv_def]; rfl

private lemma fourNodeKronSys_nodes_get (i : Fin fourNodeKronSys.nodes.length) :
    fourNodeKronSys.nodes[i] = (i : ℕ) := by
  rcases i with ⟨k, hk⟩
  have hk4 : k < 4 := by simpa [fourNodeKronSys] using hk
  interval_cases k <;> rfl

private lemma fourNodeKronSys_nodes_univ :
    let i0 : Fin fourNodeKronSys.nodes.length := ⟨0, by simp [fourNodeKronSys_nodes_length]⟩
    let i1 : Fin fourNodeKronSys.nodes.length := ⟨1, by simp [fourNodeKronSys_nodes_length]⟩
    let i2 : Fin fourNodeKronSys.nodes.length := ⟨2, by simp [fourNodeKronSys_nodes_length]⟩
    let i3 : Fin fourNodeKronSys.nodes.length := ⟨3, by simp [fourNodeKronSys_nodes_length]⟩
    (Finset.univ : Finset (Fin fourNodeKronSys.nodes.length)) = {i0, i1, i2, i3} := by
  ext ⟨k, hk⟩
  have hk4 : k < 4 := by simpa [fourNodeKronSys_nodes_length] using hk
  interval_cases k <;> simp [Fin.ext_iff]

private lemma fourNodeKronSys_n2_univ :
    let j0 : Fin fourNodeKronSys.n2.length := ⟨0, by simp [fourNodeKronSys_n2_length]⟩
    let j1 : Fin fourNodeKronSys.n2.length := ⟨1, by simp [fourNodeKronSys_n2_length]⟩
    (Finset.univ : Finset (Fin fourNodeKronSys.n2.length)) = {j0, j1} := by
  ext ⟨k, hk⟩
  have hk2 : k < 2 := by simpa [fourNodeKronSys_n2_length] using hk
  interval_cases k <;> simp [Fin.ext_iff]

private lemma fourNodeKronSys_lapMat_entry (a b : Fin fourNodeKronSys.nodes.length) :
    fourNodeKronSys.lapMat a b =
      (if a = b then
          ∑ c : Fin fourNodeKronSys.nodes.length, fourNodeKronSys.adjMat a c
        else 0) - fourNodeKronSys.adjMat a b := by
  rw [WdgSys.lapMat_apply, WdgSys.wei_out_adj]

private lemma fourNodeKronSys_adjMat_entry (a b : Fin fourNodeKronSys.nodes.length) :
    fourNodeKronSys.adjMat a b =
      if ((a : ℕ) = 2 ∧ (b : ℕ) = 3) ∨
          ((a : ℕ) = 2 ∧ (b : ℕ) = 0) ∨
          ((a : ℕ) = 3 ∧ (b : ℕ) = 1) then (1 : ℝ) else 0 := by
  rw [WdgSys.adjMat_apply, fourNodeKronSys_nodes_get, fourNodeKronSys_nodes_get]
  simp [fourNodeKronSys]

private lemma fourNodeKronSys_lapMat_val (a b : Fin fourNodeKronSys.nodes.length) :
    fourNodeKronSys.lapMat a b =
      (if (a : ℕ) = (b : ℕ) then
          if (a : ℕ) = 2 then 2 else if (a : ℕ) = 3 then 1 else 0
        else 0) -
        (if ((a : ℕ) = 2 ∧ (b : ℕ) = 3) ∨
            ((a : ℕ) = 2 ∧ (b : ℕ) = 0) ∨
            ((a : ℕ) = 3 ∧ (b : ℕ) = 1) then (1 : ℝ) else 0) := by
  have huniv := fourNodeKronSys_nodes_univ
  dsimp only at huniv
  have hsum :
      ∑ c : Fin fourNodeKronSys.nodes.length, fourNodeKronSys.adjMat a c =
        if (a : ℕ) = 2 then 2 else if (a : ℕ) = 3 then 1 else 0 := by
    rw [huniv]
    let i0 : Fin fourNodeKronSys.nodes.length := ⟨0, by simp [fourNodeKronSys_nodes_length]⟩
    let i1 : Fin fourNodeKronSys.nodes.length := ⟨1, by simp [fourNodeKronSys_nodes_length]⟩
    let i2 : Fin fourNodeKronSys.nodes.length := ⟨2, by simp [fourNodeKronSys_nodes_length]⟩
    let i3 : Fin fourNodeKronSys.nodes.length := ⟨3, by simp [fourNodeKronSys_nodes_length]⟩
    have h0123 : i0 ∉ ({i1, i2, i3} : Finset _) := by simp [Fin.ext_iff, i0, i1, i2, i3]
    have h123 : i1 ∉ ({i2, i3} : Finset _) := by simp [Fin.ext_iff, i1, i2, i3]
    have h23 : i2 ∉ ({i3} : Finset _) := by simp [Fin.ext_iff, i2, i3]
    rw [Finset.sum_insert h0123, Finset.sum_insert h123, Finset.sum_insert h23,
      Finset.sum_singleton]
    rcases a with ⟨ka, hka⟩
    have hka4 : ka < 4 := by simpa [fourNodeKronSys_nodes_length] using hka
    interval_cases ka <;> simp only [fourNodeKronSys_adjMat_entry, i0, i1, i2, i3] <;> norm_num
  rw [fourNodeKronSys_lapMat_entry, hsum, fourNodeKronSys_adjMat_entry]
  simp only [Fin.ext_iff]

private lemma fourNodeKronSys_lapMat_eq :
    fourNodeKronSys.lapMat.submatrix (Fin.cast fourNodeKronSys.nodes_length_eq_add.symm)
        (Fin.cast fourNodeKronSys.nodes_length_eq_add.symm) =
      fourBlockMat fourNodeBlockA fourNodeBlockB fourNodeBlockC fourNodeBlockD := by
  refine (eq_fourBlockMat_splitBlock _).trans (fourBlockMat_inj.mpr ⟨?_, ?_, ?_, ?_⟩)
  · ext ⟨ki, hki⟩ ⟨kj, hkj⟩
    have hki2 : ki < 2 := by simpa [fourNodeKronSys_n1_length] using hki
    have hkj2 : kj < 2 := by simpa [fourNodeKronSys_n1_length] using hkj
    rw [splitBlock₁₁_apply, Matrix.submatrix_apply, fourNodeKronSys_lapMat_val,
      fourNodeBlockA_apply]
    dsimp only [Fin.cast]
    simp only [Fin.val_castAdd]
    interval_cases ki <;> interval_cases kj <;> norm_num
  · ext ⟨ki, hki⟩ ⟨kj, hkj⟩
    have hki2 : ki < 2 := by simpa [fourNodeKronSys_n1_length] using hki
    have hkj2 : kj < 2 := by simpa [fourNodeKronSys_n2_length] using hkj
    rw [splitBlock₁₂_apply, Matrix.submatrix_apply, fourNodeKronSys_lapMat_val,
      fourNodeBlockB_apply]
    dsimp only [Fin.cast]
    simp only [Fin.val_castAdd, Fin.val_natAdd, fourNodeKronSys_n1_length]
    interval_cases ki <;> interval_cases kj <;> norm_num
  · ext ⟨ki, hki⟩ ⟨kj, hkj⟩
    have hki2 : ki < 2 := by simpa [fourNodeKronSys_n2_length] using hki
    have hkj2 : kj < 2 := by simpa [fourNodeKronSys_n1_length] using hkj
    rw [splitBlock₂₁_apply, Matrix.submatrix_apply, fourNodeKronSys_lapMat_val,
      fourNodeBlockC_apply]
    dsimp only [Fin.cast]
    simp only [Fin.val_castAdd, Fin.val_natAdd, fourNodeKronSys_n1_length]
    interval_cases ki <;> interval_cases kj <;> norm_num
  · ext ⟨ki, hki⟩ ⟨kj, hkj⟩
    have hki2 : ki < 2 := by simpa [fourNodeKronSys_n2_length] using hki
    have hkj2 : kj < 2 := by simpa [fourNodeKronSys_n2_length] using hkj
    rw [splitBlock₂₂_apply, Matrix.submatrix_apply, fourNodeKronSys_lapMat_val,
      fourNodeBlockD_apply]
    dsimp only [Fin.cast]
    simp only [Fin.val_natAdd, fourNodeKronSys_n1_length]
    interval_cases ki <;> interval_cases kj <;> norm_num

/-- `fourNodeKronSys` satisfies `KrLapPred` with `D = [[2, -1], [0, 1]]` and
`D' = [[1/2, 1/2], [0, 1]]`. -/
theorem fourNodeKronSys_krLapPred :
    KrLapPred fourNodeKronSys
      fourNodeBlockA fourNodeBlockB fourNodeBlockC fourNodeBlockD fourNodeBlockDInv := by
  rw [krLapPred_iff]
  refine ⟨fourNodeKronSys_lapMat_eq, ?_, ?_⟩
  · have huniv := fourNodeKronSys_n2_univ
    dsimp only at huniv
    have h01 : (⟨0, by simp [fourNodeKronSys_n2_length]⟩ : Fin fourNodeKronSys.n2.length) ∉
        ({⟨1, by simp [fourNodeKronSys_n2_length]⟩} : Finset _) := by simp [Fin.ext_iff]
    ext ⟨ki, hki⟩ ⟨kj, hkj⟩
    have hki2 : ki < 2 := by simpa [fourNodeKronSys_n2_length] using hki
    have hkj2 : kj < 2 := by simpa [fourNodeKronSys_n2_length] using hkj
    rw [Matrix.mul_apply, huniv, Finset.sum_insert h01, Finset.sum_singleton]
    interval_cases ki <;> interval_cases kj <;>
      simp [fourNodeBlockD_apply, fourNodeBlockDInv_apply, Fin.ext_iff]
  · have huniv := fourNodeKronSys_n2_univ
    dsimp only at huniv
    have h01 : (⟨0, by simp [fourNodeKronSys_n2_length]⟩ : Fin fourNodeKronSys.n2.length) ∉
        ({⟨1, by simp [fourNodeKronSys_n2_length]⟩} : Finset _) := by simp [Fin.ext_iff]
    ext ⟨ki, hki⟩ ⟨kj, hkj⟩
    have hki2 : ki < 2 := by simpa [fourNodeKronSys_n2_length] using hki
    have hkj2 : kj < 2 := by simpa [fourNodeKronSys_n2_length] using hkj
    rw [Matrix.mul_apply, huniv, Finset.sum_insert h01, Finset.sum_singleton]
    interval_cases ki <;> interval_cases kj <;>
      simp [fourNodeBlockD_apply, fourNodeBlockDInv_apply, Fin.ext_iff]

/-- Concrete 4-node witness clarifying the `NTM.tex:897` prose: `D = L[β, β]` is invertible
(`IsUnit D`) and has a strictly negative off-diagonal entry (`D 0 1 = -1 < 0`), while `D⁻¹` is
entrywise nonnegative and `fourNodeKronSys.kronRed` satisfies `IsLaplacian`. -/
theorem fourNodeKronSys_witness :
    ∃ (A : Matrix (Fin fourNodeKronSys.n1.length) (Fin fourNodeKronSys.n1.length) ℝ)
      (B : Matrix (Fin fourNodeKronSys.n1.length) (Fin fourNodeKronSys.n2.length) ℝ)
      (C : Matrix (Fin fourNodeKronSys.n2.length) (Fin fourNodeKronSys.n1.length) ℝ)
      (D D' : Matrix (Fin fourNodeKronSys.n2.length) (Fin fourNodeKronSys.n2.length) ℝ),
      KrLapPred fourNodeKronSys A B C D D' ∧
        IsUnit D ∧
        (∀ i j, 0 ≤ D⁻¹ i j) ∧
        D ⟨0, by simp [fourNodeKronSys_n2_length]⟩ ⟨1, by simp [fourNodeKronSys_n2_length]⟩ < 0 ∧
        IsLaplacian fourNodeKronSys.kronRed := by
  refine ⟨_, _, _, _, _, fourNodeKronSys_krLapPred, fourNodeKronSys_krLapPred.isUnit,
    ?_, ?_, fourNodeKronSys.Lred_is_Laplacian_of_krLapPred fourNodeKronSys_krLapPred⟩
  · simpa [fourNodeKronSys_krLapPred.inv_eq] using
      fourNodeKronSys.D'_nonneg_of_krLapPred fourNodeKronSys_krLapPred
  · simp [fourNodeBlockD_apply]

/-- Non-vacuity and `NTM.tex:897` prose-clarification theorem: there exists a
`PartitionedWdgSys ℕ` satisfying `KrLapPred` whose eliminated block `D` is invertible with a
strictly negative entry `D i j < 0`, entrywise nonnegative inverse `D⁻¹`, and Laplacian Kron
reduction `G.kronRed`. -/
theorem exists_partitionedWdgSys_interior_neg_inv_nonneg :
    ∃ (G : PartitionedWdgSys ℕ)
      (A : Matrix (Fin G.n1.length) (Fin G.n1.length) ℝ)
      (B : Matrix (Fin G.n1.length) (Fin G.n2.length) ℝ)
      (C : Matrix (Fin G.n2.length) (Fin G.n1.length) ℝ)
      (D D' : Matrix (Fin G.n2.length) (Fin G.n2.length) ℝ)
      (i j : Fin G.n2.length),
      KrLapPred G A B C D D' ∧
        IsUnit D ∧
        (∀ r c, 0 ≤ D⁻¹ r c) ∧
        D i j < 0 ∧
        IsLaplacian G.kronRed := by
  obtain ⟨A, B, C, D, D', hkr, hunit, hinv, hneg, hlap⟩ := fourNodeKronSys_witness
  exact ⟨fourNodeKronSys, A, B, C, D, D', ⟨0, by simp [fourNodeKronSys_n2_length]⟩,
    ⟨1, by simp [fourNodeKronSys_n2_length]⟩, hkr, hunit, hinv, hneg, hlap⟩

end Witness

end Papers.arxiv_2603_25682
