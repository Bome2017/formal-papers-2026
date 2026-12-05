module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajwal Panth, "Secure and Parallel
   Determinant Computation for Large-Scale Matrices in Edge Environments", arXiv:2605.22039,
   https://arxiv.org/abs/2605.22039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.LinearAlgebra.Matrix.BlockPLU.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.LDU

/-!
# Parallel N-Server Block LU Decomposition and Algorithm Audit

Formalization of Section 2.3 ("LU Factorization", `main.tex:413-415`), Section 4.4.2
("3-Server, 4-Server, and N-Server Parallel LU Decomposition Algorithms", `main.tex:707-937`),
Section 4.6.1 (`main.tex:1002-1006`), and Section 5.1.1–5.1.2 (`main.tex:1034-1052`) of
Prajwal Panth, *Secure and Parallel Determinant Computation for Large-Scale Matrices in Edge
Environments* (`arXiv:2605.22039`).

## Main definitions

- `Papers.arxiv_2605_22039.assembleBlocks`, `splitBlocks`: bijection between an `N × N` grid of
  `b × b` server submatrices and an `(N * b) × (N * b)` matrix via `finProdFinEquiv`.
- `Papers.arxiv_2605_22039.IsParallelBlockLU`: exact algebraic specification of the repaired
  `N`-server block LU factorization (`main.tex:841-937, 1034-1046`).

## Main results

- `Papers.arxiv_2605_22039.det_eq_prod_diag_mul_of_lu`, `det_eq_prod_diag_of_lu`:
  `det (L * U) = (∏ i, L i i) * (∏ i, U i i) = ∏ i, (L i i * U i i)` for triangular `L, U`
  (`main.tex:414, 1005, 1051`).
- `Papers.arxiv_2605_22039.IsParallelBlockLU.mul_eq`, `det_eq_prod_block_det`, `det_eq_prod_diag`,
  `isGeneralBlockLU`: exact matrix reconstruction, global triangularity, bridge to
  `PaperLib`'s `Matrix.IsGeneralBlockLU`, and exact determinant identity for arbitrary `N, b`.
- `Papers.arxiv_2605_22039.isParallelBlockLU_of_inv_formulas`: constructor from explicit
  left/right inverse recurrences (`L_{ii}⁻¹ * (...)` for `U_{ij}` and `(...) * U_{kk}⁻¹` for
  `L_{ik}`).
- `Papers.arxiv_2605_22039.exists_parallelBlockLU_of_leading_minors`: general existence via
  `TauCeti.LinearAlgebra.Matrix.LDU` whenever strict leading principal minors are units.
- `Papers.arxiv_2605_22039.parallelBlockLU_nonvacuity`: unconditional non-degenerate `N = 3,
  b = 2` (`6 × 6`) witness.
- `Papers.arxiv_2605_22039.refute_literal_alg1_3server`, `refute_literal_alg2_4server`,
  `refute_literal_alg3_step8_index`: compiling counterexamples demonstrating that the literal
  inverse-multiplication sides (`main.tex:739, 792, 799, 814, 861, 872, 894`) and diagonal update
  index (`main.tex:876`) fail both `L * U = X` and `det (L * U) = det X` on nonsingular matrices.
-/

public section

namespace Papers.arxiv_2605_22039

section ScalarLU

/-- **LU Factorization Determinant Theorem** (`main.tex:413-415, 1051`): if `X = L * U` with `L`
lower triangular and `U` upper triangular, then `det X = (∏ i, L i i) * (∏ i, U i i)`. -/
theorem det_eq_prod_diag_mul_of_lu {m : Type*} [Fintype m] [DecidableEq m] [LinearOrder m]
    {R : Type*} [CommRing R] {X L U : Matrix m m R}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (hX : X = L * U) :
    X.det = (∏ i : m, L i i) * (∏ i : m, U i i) := by
  rw [hX, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU]

/-- **LU Diagonal Product Formula** (`main.tex:1005, 1051`): if `X = L * U` with `L` lower
triangular and `U` upper triangular, then `det X = ∏ i, (L i i * U i i)`. -/
theorem det_eq_prod_diag_of_lu {m : Type*} [Fintype m] [DecidableEq m] [LinearOrder m]
    {R : Type*} [CommRing R] {X L U : Matrix m m R}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (hX : X = L * U) :
    X.det = ∏ i : m, (L i i * U i i) := by
  rw [det_eq_prod_diag_mul_of_lu hL hU hX, Finset.prod_mul_distrib]

end ScalarLU

section BlockGrid

/-- Assemble an `N × N` grid of `b × b` blocks into an `(N * b) × (N * b)` matrix using
row-major block order `finProdFinEquiv` (`main.tex:663-680, 916-936`). -/
def assembleBlocks {N b : ℕ} {R : Type*}
    (B : Fin N → Fin N → Matrix (Fin b) (Fin b) R) :
    Matrix (Fin (N * b)) (Fin (N * b)) R :=
  Matrix.of fun idx jdx ↦
    B (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm jdx).1
      (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm jdx).2

/-- Partition an `(N * b) × (N * b)` matrix into an `N × N` grid of `b × b` server submatrices
(`main.tex:639, 664`). -/
def splitBlocks {N b : ℕ} {R : Type*}
    (A : Matrix (Fin (N * b)) (Fin (N * b)) R) :
    Fin N → Fin N → Matrix (Fin b) (Fin b) R :=
  fun p q ↦ Matrix.of fun r s ↦ A (finProdFinEquiv (p, r)) (finProdFinEquiv (q, s))

/-- Entry formula for `assembleBlocks` at block coordinates `(p, r)` and `(q, s)`. -/
theorem assembleBlocks_apply_equiv {N b : ℕ} {R : Type*}
    (B : Fin N → Fin N → Matrix (Fin b) (Fin b) R)
    (p q : Fin N) (r s : Fin b) :
    assembleBlocks B (finProdFinEquiv (p, r)) (finProdFinEquiv (q, s)) = B p q r s := by
  simp only [assembleBlocks, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Entry formula for `splitBlocks`. -/
theorem splitBlocks_apply {N b : ℕ} {R : Type*}
    (A : Matrix (Fin (N * b)) (Fin (N * b)) R)
    (p q : Fin N) (r s : Fin b) :
    splitBlocks A p q r s = A (finProdFinEquiv (p, r)) (finProdFinEquiv (q, s)) := by
  rfl

/-- Assembling the blocks of `splitBlocks A` recovers `A`. -/
@[simp]
theorem assembleBlocks_splitBlocks {N b : ℕ} {R : Type*}
    (A : Matrix (Fin (N * b)) (Fin (N * b)) R) :
    assembleBlocks (splitBlocks A) = A := by
  ext idx jdx
  simp only [assembleBlocks, splitBlocks, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Splitting the blocks of `assembleBlocks B` recovers `B`. -/
@[simp]
theorem splitBlocks_assembleBlocks {N b : ℕ} {R : Type*}
    (B : Fin N → Fin N → Matrix (Fin b) (Fin b) R) :
    splitBlocks (assembleBlocks B) = B := by
  funext p q
  ext r s
  rw [splitBlocks_apply, assembleBlocks_apply_equiv]

/-- Block multiplication law: multiplying two assembled `N × N` block grids equals assembling
their block-matrix product. -/
theorem assembleBlocks_mul {N b : ℕ} {R : Type*} [CommRing R]
    (A B : Fin N → Fin N → Matrix (Fin b) (Fin b) R) :
    assembleBlocks A * assembleBlocks B =
      assembleBlocks (fun p q ↦ ∑ k : Fin N, A p k * B k q) := by
  ext idx jdx
  obtain ⟨⟨p, r⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨⟨q, s⟩, rfl⟩ := finProdFinEquiv.surjective jdx
  rw [Matrix.mul_apply, assembleBlocks_apply_equiv, Matrix.sum_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [assembleBlocks_apply_equiv, assembleBlocks_apply_equiv]

private lemma finProdFinEquiv_lt_iff {N b : ℕ} (x y : Fin N × Fin b) :
    finProdFinEquiv x < finProdFinEquiv y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2) := by
  rcases x with ⟨p, r⟩
  rcases y with ⟨q, s⟩
  dsimp only
  have hval : (finProdFinEquiv (p, r)).val = b * p.val + r.val := by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
    omega
  have hval' : (finProdFinEquiv (q, s)).val = b * q.val + s.val := by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
    omega
  rw [Fin.lt_def, hval, hval', Fin.lt_def, Fin.lt_def]
  constructor
  · intro hlt
    by_cases hpq : p = q
    · right
      refine ⟨hpq, ?_⟩
      subst hpq
      omega
    · left
      by_contra hnot
      have hqp : q.val + 1 ≤ p.val := by
        have hne : p.val ≠ q.val := fun heq ↦ hpq (Fin.ext heq)
        omega
      have hmul : b * (q.val + 1) ≤ b * p.val := Nat.mul_le_mul_left b hqp
      have hsucc : b * (q.val + 1) = b * q.val + b := Nat.mul_succ b q.val
      have hs : s.val < b := s.2
      omega
  · rintro (hpq | ⟨rfl, hrs⟩)
    · have hle : p.val + 1 ≤ q.val := hpq
      have hmul : b * (p.val + 1) ≤ b * q.val := Nat.mul_le_mul_left b hle
      have hsucc : b * (p.val + 1) = b * p.val + b := Nat.mul_succ b p.val
      have hr : r.val < b := r.2
      omega
    · omega

/-- If `L` is block lower triangular with lower-triangular diagonal blocks, then `assembleBlocks L`
is lower triangular on `Fin (N * b)`. -/
theorem isLowerTriangular_assembleBlocks {N b : ℕ} {R : Type*} [Zero R]
    (L : Fin N → Fin N → Matrix (Fin b) (Fin b) R)
    (hblock : ∀ p q : Fin N, p < q → L p q = 0)
    (hdiag : ∀ p : Fin N, (L p p).IsLowerTriangular) :
    (assembleBlocks L).IsLowerTriangular := by
  intro idx jdx hij
  change idx < jdx at hij
  obtain ⟨⟨p, r⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨⟨q, s⟩, rfl⟩ := finProdFinEquiv.surjective jdx
  rw [assembleBlocks_apply_equiv]
  rcases (finProdFinEquiv_lt_iff (p, r) (q, s)).mp hij with hpq | ⟨hpq, hrs⟩
  · rw [hblock p q hpq, Matrix.zero_apply]
  · subst hpq
    exact hdiag p hrs

/-- If `U` is block upper triangular with upper-triangular diagonal blocks, then `assembleBlocks U`
is upper triangular on `Fin (N * b)`. -/
theorem isUpperTriangular_assembleBlocks {N b : ℕ} {R : Type*} [Zero R]
    (U : Fin N → Fin N → Matrix (Fin b) (Fin b) R)
    (hblock : ∀ p q : Fin N, q < p → U p q = 0)
    (hdiag : ∀ p : Fin N, (U p p).IsUpperTriangular) :
    (assembleBlocks U).IsUpperTriangular := by
  intro idx jdx hij
  change jdx < idx at hij
  obtain ⟨⟨p, r⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨⟨q, s⟩, rfl⟩ := finProdFinEquiv.surjective jdx
  rw [assembleBlocks_apply_equiv]
  rcases (finProdFinEquiv_lt_iff (q, s) (p, r)).mp hij with hqp | ⟨hqp, hsr⟩
  · rw [hblock p q hqp, Matrix.zero_apply]
  · subst hqp
    exact hdiag q hsr

/-- Block partition map sending flat index `idx : Fin (N * b)` to its server block index
`p : Fin N`. -/
def blockIndex {N b : ℕ} (idx : Fin (N * b)) : Fin N :=
  (finProdFinEquiv.symm idx).1

/-- Assembling a block lower-triangular grid yields a `BlockTriangular (OrderDual.toDual ∘
blockIndex)` matrix. -/
theorem blockTriangular_lower_assembleBlocks {N b : ℕ} {R : Type*} [Zero R]
    (L : Fin N → Fin N → Matrix (Fin b) (Fin b) R)
    (hblock : ∀ p q : Fin N, p < q → L p q = 0) :
    (assembleBlocks L).BlockTriangular (OrderDual.toDual ∘ blockIndex) := by
  intro idx jdx hij
  obtain ⟨⟨p, r⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨⟨q, s⟩, rfl⟩ := finProdFinEquiv.surjective jdx
  have hpq : p < q := by
    simpa only [Function.comp_apply, blockIndex, Equiv.symm_apply_apply, OrderDual.toDual_lt_toDual]
      using hij
  rw [assembleBlocks_apply_equiv, hblock p q hpq, Matrix.zero_apply]

/-- Assembling a block upper-triangular grid yields a `BlockTriangular blockIndex` matrix. -/
theorem blockTriangular_upper_assembleBlocks {N b : ℕ} {R : Type*} [Zero R]
    (U : Fin N → Fin N → Matrix (Fin b) (Fin b) R)
    (hblock : ∀ p q : Fin N, q < p → U p q = 0) :
    (assembleBlocks U).BlockTriangular blockIndex := by
  intro idx jdx hij
  obtain ⟨⟨p, r⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨⟨q, s⟩, rfl⟩ := finProdFinEquiv.surjective jdx
  have hqp : q < p := by
    simpa only [blockIndex, Equiv.symm_apply_apply] using hij
  rw [assembleBlocks_apply_equiv, hblock p q hqp, Matrix.zero_apply]

end BlockGrid

section ParallelBlockLU

/-- Exact algebraic specification of the repaired `N`-server parallel block LU decomposition
(`main.tex:841-937, 1034-1046`):
- `L` is block lower triangular with lower-triangular diagonal blocks `L i i`,
- `U` is block upper triangular with upper-triangular diagonal blocks `U i i`,
- Server `S_i` factors the Schur-complement update `X i i - ∑_{k < i} L i k * U k i = L i i * U i i`
  (`main.tex:1038, 1043`),
- Upper blocks satisfy `L i i * U i j = X i j - ∑_{k < i} L i k * U k j` for `i < j`
  (left-multiplication by `L_{ii}⁻¹`),
- Lower blocks satisfy `L i k * U k k = X i k - ∑_{m < k} L i m * U m k` for `k < i`
  (right-multiplication by `U_{kk}⁻¹`). -/
structure IsParallelBlockLU {N b : ℕ} {R : Type*} [CommRing R]
    (X L U : Fin N → Fin N → Matrix (Fin b) (Fin b) R) : Prop where
  /-- `L` vanishes strictly above the block diagonal (`main.tex:919-926`). -/
  lower_block_zero : ∀ i j : Fin N, i < j → L i j = 0
  /-- `U` vanishes strictly below the block diagonal (`main.tex:929-936`). -/
  upper_block_zero : ∀ i j : Fin N, j < i → U i j = 0
  /-- Each diagonal block `L i i` is lower triangular. -/
  diag_lower_tri : ∀ i : Fin N, (L i i).IsLowerTriangular
  /-- Each diagonal block `U i i` is upper triangular. -/
  diag_upper_tri : ∀ i : Fin N, (U i i).IsUpperTriangular
  /-- Diagonal Schur-complement factorization at server `S_i` (`main.tex:1038, 1043`). -/
  diag_eq : ∀ i : Fin N,
    L i i * U i i = X i i - ∑ k ∈ Finset.univ.filter (· < i), L i k * U k i
  /-- Repaired upper-block equation for `i < j`:
  `L_{ii} U_{ij} = X_{ij} - ∑_{k < i} L_{ik} U_{kj}`. -/
  upper_eq : ∀ i j : Fin N, i < j →
    L i i * U i j = X i j - ∑ k ∈ Finset.univ.filter (· < i), L i k * U k j
  /-- Repaired lower-block equation for `k < i`:
  `L_{ik} U_{kk} = X_{ik} - ∑_{m < k} L_{im} U_{mk}`. -/
  lower_eq : ∀ i k : Fin N, k < i →
    L i k * U k k = X i k - ∑ m ∈ Finset.univ.filter (· < k), L i m * U m k

private lemma sum_block_split_of_zero_gt {N b : ℕ} {R : Type*} [CommRing R]
    (f : Fin N → Matrix (Fin b) (Fin b) R) (c : Fin N)
    (hzero : ∀ k : Fin N, c < k → f k = 0) :
    (∑ k : Fin N, f k) = (∑ k ∈ Finset.univ.filter (· < c), f k) + f c := by
  have hsub :
      (∑ k : Fin N, f k) = ∑ k ∈ insert c (Finset.univ.filter (· < c)), f k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hnot : ¬(k = c ∨ k < c) := by
      simpa only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] using hk
    have hlt : c < k := lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot (Or.inr hlt))
      (fun heq ↦ hnot (Or.inl heq.symm))
    exact hzero k hlt
  rw [hsub, Finset.sum_insert, add_comm]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, not_false_eq_true]

/-- Constructor from explicit block multiplication: any block lower-triangular `L` and block
upper-triangular `U` (with triangular diagonal blocks) whose block product equals `X` satisfies
all server-by-server equations of `IsParallelBlockLU`. -/
theorem isParallelBlockLU_of_blockMul {N b : ℕ} {R : Type*} [CommRing R]
    {X L U : Fin N → Fin N → Matrix (Fin b) (Fin b) R}
    (hL0 : ∀ i j : Fin N, i < j → L i j = 0)
    (hU0 : ∀ i j : Fin N, j < i → U i j = 0)
    (hLtri : ∀ i : Fin N, (L i i).IsLowerTriangular)
    (hUtri : ∀ i : Fin N, (U i i).IsUpperTriangular)
    (hmul : ∀ p q : Fin N, ∑ k : Fin N, L p k * U k q = X p q) :
    IsParallelBlockLU X L U where
  lower_block_zero := hL0
  upper_block_zero := hU0
  diag_lower_tri := hLtri
  diag_upper_tri := hUtri
  diag_eq := fun i ↦ by
    have hi := hmul i i
    rw [sum_block_split_of_zero_gt (fun k ↦ L i k * U k i) i
      (fun k hk ↦ by rw [hL0 i k hk, Matrix.zero_mul])] at hi
    exact eq_sub_of_add_eq' hi
  upper_eq := fun i j _ ↦ by
    have hij := hmul i j
    rw [sum_block_split_of_zero_gt (fun k ↦ L i k * U k j) i
      (fun k hk ↦ by rw [hL0 i k hk, Matrix.zero_mul])] at hij
    exact eq_sub_of_add_eq' hij
  lower_eq := fun i k _ ↦ by
    have hik := hmul i k
    rw [sum_block_split_of_zero_gt (fun m ↦ L i m * U m k) k
      (fun m hm ↦ by rw [hU0 m k hm, Matrix.mul_zero])] at hik
    exact eq_sub_of_add_eq' hik

/-- Constructor from the explicit repaired inverse formulas:
`U i j = (L i i)⁻¹ * (X i j - ∑_{k < i} L i k * U k j)` (`i < j`) and
`L i k = (X i k - ∑_{m < k} L i m * U m k) * (U k k)⁻¹` (`k < i`) whenever diagonal blocks
have unit determinants. -/
theorem isParallelBlockLU_of_inv_formulas {N b : ℕ} {R : Type*} [CommRing R]
    {X L U : Fin N → Fin N → Matrix (Fin b) (Fin b) R}
    (hL0 : ∀ i j : Fin N, i < j → L i j = 0)
    (hU0 : ∀ i j : Fin N, j < i → U i j = 0)
    (hLtri : ∀ i : Fin N, (L i i).IsLowerTriangular)
    (hUtri : ∀ i : Fin N, (U i i).IsUpperTriangular)
    (hLunit : ∀ i : Fin N, IsUnit (L i i).det)
    (hUunit : ∀ i : Fin N, IsUnit (U i i).det)
    (hdiag : ∀ i : Fin N,
      L i i * U i i = X i i - ∑ k ∈ Finset.univ.filter (· < i), L i k * U k i)
    (hupper : ∀ i j : Fin N, i < j →
      U i j = (L i i)⁻¹ * (X i j - ∑ k ∈ Finset.univ.filter (· < i), L i k * U k j))
    (hlower : ∀ i k : Fin N, k < i →
      L i k = (X i k - ∑ m ∈ Finset.univ.filter (· < k), L i m * U m k) * (U k k)⁻¹) :
    IsParallelBlockLU X L U where
  lower_block_zero := hL0
  upper_block_zero := hU0
  diag_lower_tri := hLtri
  diag_upper_tri := hUtri
  diag_eq := hdiag
  upper_eq := fun i j hij ↦ by
    rw [hupper i j hij, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (L i i) (hLunit i),
      Matrix.one_mul]
  lower_eq := fun i k hki ↦ by
    rw [hlower i k hki, Matrix.mul_assoc, Matrix.nonsing_inv_mul (U k k) (hUunit k),
      Matrix.mul_one]

/-- **Exact Reconstruction Theorem for Repaired N-Server Parallel LU** (`main.tex:916-936,
1034-1046`): assembling `L` and `U` satisfies `assembleBlocks L * assembleBlocks U =
assembleBlocks X` identically (zero algebraic discrepancy for every `N` and `b`). -/
theorem IsParallelBlockLU.mul_eq {N b : ℕ} {R : Type*} [CommRing R]
    {X L U : Fin N → Fin N → Matrix (Fin b) (Fin b) R}
    (h : IsParallelBlockLU X L U) :
    assembleBlocks L * assembleBlocks U = assembleBlocks X := by
  rw [assembleBlocks_mul]
  congr 1
  funext p q
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · rw [sum_block_split_of_zero_gt (fun k ↦ L p k * U k q) p
      (fun k hk ↦ by rw [h.lower_block_zero p k hk, Matrix.zero_mul]),
      h.upper_eq p q hpq, add_sub_cancel]
  · rw [sum_block_split_of_zero_gt (fun k ↦ L p k * U k p) p
      (fun k hk ↦ by rw [h.lower_block_zero p k hk, Matrix.zero_mul]),
      h.diag_eq p, add_sub_cancel]
  · rw [sum_block_split_of_zero_gt (fun k ↦ L p k * U k q) q
      (fun k hk ↦ by rw [h.upper_block_zero k q hk, Matrix.mul_zero]),
      h.lower_eq p q hqp, add_sub_cancel]

/-- The assembled `L` of a parallel block LU factorization is globally lower triangular. -/
theorem IsParallelBlockLU.isLowerTriangular {N b : ℕ} {R : Type*} [CommRing R]
    {X L U : Fin N → Fin N → Matrix (Fin b) (Fin b) R}
    (h : IsParallelBlockLU X L U) :
    (assembleBlocks L).IsLowerTriangular :=
  isLowerTriangular_assembleBlocks L h.lower_block_zero h.diag_lower_tri

/-- The assembled `U` of a parallel block LU factorization is globally upper triangular. -/
theorem IsParallelBlockLU.isUpperTriangular {N b : ℕ} {R : Type*} [CommRing R]
    {X L U : Fin N → Fin N → Matrix (Fin b) (Fin b) R}
    (h : IsParallelBlockLU X L U) :
    (assembleBlocks U).IsUpperTriangular :=
  isUpperTriangular_assembleBlocks U h.upper_block_zero h.diag_upper_tri

/-- Bridge to `PaperLib`'s `Matrix.IsGeneralBlockLU`: every `IsParallelBlockLU` yields a general
block LU factorization of `assembleBlocks X` with respect to `blockIndex`. -/
theorem IsParallelBlockLU.isGeneralBlockLU {N b : ℕ} {R : Type*} [CommRing R]
    {X L U : Fin N → Fin N → Matrix (Fin b) (Fin b) R}
    (h : IsParallelBlockLU X L U) :
    (assembleBlocks X).IsGeneralBlockLU blockIndex (assembleBlocks L) (assembleBlocks U) := by
  rw [Matrix.isGeneralBlockLU_iff]
  exact ⟨blockTriangular_lower_assembleBlocks L h.lower_block_zero,
    blockTriangular_upper_assembleBlocks U h.upper_block_zero, h.mul_eq.symm⟩

/-- **Parallel Block LU Determinant Formula (Diagonal Entries)** (`main.tex:1005, 1051`):
`det (assembleBlocks X) = ∏ idx, (assembleBlocks L idx idx * assembleBlocks U idx idx)`. -/
theorem IsParallelBlockLU.det_eq_prod_diag {N b : ℕ} {R : Type*} [CommRing R]
    {X L U : Fin N → Fin N → Matrix (Fin b) (Fin b) R}
    (h : IsParallelBlockLU X L U) :
    (assembleBlocks X).det =
      ∏ idx : Fin (N * b), (assembleBlocks L idx idx * assembleBlocks U idx idx) :=
  det_eq_prod_diag_of_lu h.isLowerTriangular h.isUpperTriangular h.mul_eq.symm

/-- **Parallel Block LU Determinant Formula (Server Diagonal Blocks)**:
`det (assembleBlocks X) = ∏ i : Fin N, ((L i i).det * (U i i).det)`. -/
theorem IsParallelBlockLU.det_eq_prod_block_det {N b : ℕ} {R : Type*} [CommRing R]
    {X L U : Fin N → Fin N → Matrix (Fin b) (Fin b) R}
    (h : IsParallelBlockLU X L U) :
    (assembleBlocks X).det = ∏ i : Fin N, ((L i i).det * (U i i).det) := by
  rw [h.det_eq_prod_diag, ← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Matrix.det_of_isLowerTriangular (L i i) (h.diag_lower_tri i),
    Matrix.det_of_isUpperTriangular (h.diag_upper_tri i), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [assembleBlocks_apply_equiv, assembleBlocks_apply_equiv]

/-- Any global triangular LU factorization `Lfull * Ufull = assembleBlocks X` induces a valid
`N`-server parallel block LU factorization via `splitBlocks`. -/
theorem isParallelBlockLU_of_full_lu {N b : ℕ} {R : Type*} [CommRing R]
    {X : Fin N → Fin N → Matrix (Fin b) (Fin b) R}
    {Lfull Ufull : Matrix (Fin (N * b)) (Fin (N * b)) R}
    (hLtri : Lfull.IsLowerTriangular) (hUtri : Ufull.IsUpperTriangular)
    (hmul : Lfull * Ufull = assembleBlocks X) :
    IsParallelBlockLU X (splitBlocks Lfull) (splitBlocks Ufull) := by
  have hL0 : ∀ p q : Fin N, p < q → splitBlocks Lfull p q = 0 := by
    intro p q hpq
    ext r s
    rw [splitBlocks_apply, Matrix.zero_apply]
    exact hLtri ((finProdFinEquiv_lt_iff (p, r) (q, s)).mpr (Or.inl hpq))
  have hU0 : ∀ p q : Fin N, q < p → splitBlocks Ufull p q = 0 := by
    intro p q hqp
    ext r s
    rw [splitBlocks_apply, Matrix.zero_apply]
    exact hUtri ((finProdFinEquiv_lt_iff (q, s) (p, r)).mpr (Or.inl hqp))
  have hLdiag : ∀ p : Fin N, (splitBlocks Lfull p p).IsLowerTriangular := by
    intro p r s hrs
    change r < s at hrs
    rw [splitBlocks_apply]
    exact hLtri ((finProdFinEquiv_lt_iff (p, r) (p, s)).mpr (Or.inr ⟨rfl, hrs⟩))
  have hUdiag : ∀ p : Fin N, (splitBlocks Ufull p p).IsUpperTriangular := by
    intro p r s hrs
    change s < r at hrs
    rw [splitBlocks_apply]
    exact hUtri ((finProdFinEquiv_lt_iff (p, s) (p, r)).mpr (Or.inr ⟨rfl, hrs⟩))
  have hblock_mul : ∀ p q : Fin N,
      ∑ k : Fin N, splitBlocks Lfull p k * splitBlocks Ufull k q = X p q := by
    have hprod : assembleBlocks (splitBlocks Lfull) * assembleBlocks (splitBlocks Ufull) =
        assembleBlocks X := by
      rw [assembleBlocks_splitBlocks, assembleBlocks_splitBlocks, hmul]
    rw [assembleBlocks_mul] at hprod
    have hsplit := congrArg splitBlocks hprod
    rw [splitBlocks_assembleBlocks, splitBlocks_assembleBlocks] at hsplit
    intro p q
    exact congrFun (congrFun hsplit p) q
  exact isParallelBlockLU_of_blockMul hL0 hU0 hLdiag hUdiag hblock_mul

/-- **General Existence Theorem via `TauCeti.LinearAlgebra.Matrix.LDU`**: if every strict leading
principal minor of `assembleBlocks X` is a unit, then `X` admits a valid `N`-server parallel block
LU factorization `IsParallelBlockLU X L U`. -/
theorem exists_parallelBlockLU_of_leading_minors {N b : ℕ} {R : Type*} [CommRing R]
    (X : Fin N → Fin N → Matrix (Fin b) (Fin b) R)
    (hminors : ∀ idx : Fin (N * b),
      IsUnit ((assembleBlocks X).toSquareBlockProp fun j ↦ j < idx).det) :
    ∃ L U : Fin N → Fin N → Matrix (Fin b) (Fin b) R, IsParallelBlockLU X L U := by
  obtain ⟨L₁, D, U₁, hL₁, hDu, _hDl, hU₁, hmul⟩ :=
    Matrix.exists_blockLDU (b := id) (assembleBlocks X) hminors
  refine ⟨splitBlocks L₁, splitBlocks (D * U₁),
    isParallelBlockLU_of_full_lu hL₁.blockTriangular (hDu.mul hU₁.blockTriangular) ?_⟩
  rw [← Matrix.mul_assoc, ← hmul]

/-- **Non-vacuity Witness for `IsParallelBlockLU`**: concrete non-diagonal `3`-server, `2 × 2`-block
(`6 × 6`) nonsingular matrix satisfying all parallel block LU conditions simultaneously. -/
theorem parallelBlockLU_nonvacuity :
    ∃ (X L U : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      IsParallelBlockLU X L U ∧
      (assembleBlocks X).det = 2 ∧
      L 2 1 ≠ 0 ∧ U 1 2 ≠ 0 := by
  let U22 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  let L32 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1 else 0
  let U23 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 1 ∧ j = 0 then 1 else 0
  let U33 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
  let L : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    if i = j then 1 else if i = 2 ∧ j = 1 then L32 else 0
  let U : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then U22
    else if i = 1 ∧ j = 2 then U23
    else if i = 2 ∧ j = 2 then U33
    else 0
  let X : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun p q ↦ ∑ k : Fin 3, L p k * U k q
  have hL0 : ∀ i j : Fin 3, i < j → L i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [L]
  have hU0 : ∀ i j : Fin 3, j < i → U i j = 0 := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | simp [U]
  have hLtri : ∀ i : Fin 3, (L i i).IsLowerTriangular := by
    intro i r s hrs
    change r < s at hrs
    simp only [L, ↓reduceIte]
    exact Matrix.one_apply_ne (ne_of_lt hrs)
  have hUtri : ∀ i : Fin 3, (U i i).IsUpperTriangular := by
    intro i r s hrs
    change s < r at hrs
    fin_cases i <;> fin_cases r <;> fin_cases s <;>
      first | exact absurd hrs (by decide) | simp [U, U22, U33]
  have hPLU : IsParallelBlockLU X L U :=
    isParallelBlockLU_of_blockMul hL0 hU0 hLtri hUtri (fun _ _ ↦ rfl)
  refine ⟨X, L, U, hPLU, ?_, ?_, ?_⟩
  · rw [hPLU.det_eq_prod_block_det, Fin.prod_univ_three]
    have hLdet : ∀ i : Fin 3, (L i i).det = 1 := fun i ↦ by
      simp only [L, ↓reduceIte, Matrix.det_one]
    have hU0det : (U 0 0).det = 1 := by
      simp only [U, and_self, ↓reduceIte, Matrix.det_one]
    have hU1det : (U 1 1).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular (hUtri 1), Fin.prod_univ_two]
      simp [U, U22]
    have hU2det : (U 2 2).det = 2 := by
      rw [Matrix.det_of_isUpperTriangular (hUtri 2), Fin.prod_univ_two]
      simp [U, U33]
    rw [hLdet 0, hLdet 1, hLdet 2, hU0det, hU1det, hU2det]
    norm_num
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [L, L32] at h00
  · intro h
    have h10 := congrFun (congrFun h 1) 0
    simp [U, U23] at h10

end ParallelBlockLU

section LiteralAlgorithmCounterexamples

private def matE00 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private def matE10 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

private def matE01 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private def matUpperShear : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0

private def matUpperShearInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0

private def matLowerShear : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0

private def matLowerShearInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then -1 else 0

private def matDiag21 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0

private lemma matUpperShear_inv : matUpperShear⁻¹ = matUpperShearInv := by
  have hmul : matUpperShear * matUpperShearInv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, matUpperShear, matUpperShearInv]
  exact Matrix.inv_eq_right_inv hmul

private lemma matLowerShear_inv : matLowerShear⁻¹ = matLowerShearInv := by
  have hmul : matLowerShear * matLowerShearInv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, matLowerShear, matLowerShearInv]
  exact Matrix.inv_eq_right_inv hmul

private lemma matE00_mul_upperShearInv_mul_E10 :
    (matE00 * matUpperShearInv) * matE10 = -matE00 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, matE00, matUpperShearInv, matE10]

private lemma matE00_mul_upperShearInv_mul_upperShear :
    (matE00 * matUpperShearInv) * matUpperShear = matE00 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, matE00, matUpperShearInv, matUpperShear]

private lemma matE01_mul_lowerShearInv_mul_E00 :
    matE01 * (matLowerShearInv * matE00) = -matE00 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, matE01, matLowerShearInv, matE00]

private lemma matLowerShear_mul_lowerShearInv_mul_E00 :
    matLowerShear * (matLowerShearInv * matE00) = matE00 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, matLowerShear, matLowerShearInv, matE00]

private lemma matDiag21_eq_one_add_E00 : matDiag21 = 1 + matE00 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matDiag21, matE00]
  norm_num

private lemma filter_lt_fin4_two :
    (Finset.univ.filter (· < (2 : Fin 4))) = {0, 1} := by
  decide

private lemma filter_lt_fin4_three :
    (Finset.univ.filter (· < (3 : Fin 4))) = {0, 1, 2} := by
  decide

/-- **Counterexample to Literal Algorithm 1 (3-Server Parallel LU, Step 13, `main.tex:739`)**:
Algorithm 1 defines `L₃₂ = U₂₂⁻¹ * (X₃₂ - L₃₁ * U₁₂)` (multiplying by `U₂₂⁻¹` on the left instead
of the right). On a concrete nonsingular `6 × 6` matrix (`N = 3, b = 2`) with invertible
triangular diagonal blocks, the literal algorithm fails both `L * U = X` and
`det (L * U) = det X` (`det (L * U) = 1 ≠ 2 = det X`). -/
theorem refute_literal_alg1_3server :
    ∃ (X L U : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j : Fin 3, i < j → L i j = 0) ∧
      (∀ i j : Fin 3, j < i → U i j = 0) ∧
      (∀ i : Fin 3, (L i i).IsLowerTriangular ∧ (U i i).IsUpperTriangular) ∧
      (assembleBlocks X).det = 2 ∧
      (X 0 0 = L 0 0 * U 0 0) ∧
      (U 0 1 = (L 0 0)⁻¹ * X 0 1) ∧
      (L 1 0 = X 1 0 * (U 0 0)⁻¹) ∧
      (U 0 2 = (L 0 0)⁻¹ * X 0 2) ∧
      (X 1 1 - L 1 0 * U 0 1 = L 1 1 * U 1 1) ∧
      (L 2 0 = X 2 0 * (U 0 0)⁻¹) ∧
      (U 1 2 = (L 1 1)⁻¹ * (X 1 2 - L 1 0 * U 0 2)) ∧
      (L 2 1 = (U 1 1)⁻¹ * (X 2 1 - L 2 0 * U 0 1)) ∧
      (X 2 2 - (L 2 0 * U 0 2 + L 2 1 * U 1 2) = L 2 2 * U 2 2) ∧
      assembleBlocks L * assembleBlocks U ≠ assembleBlocks X ∧
      (assembleBlocks L * assembleBlocks U).det ≠ (assembleBlocks X).det := by
  let X : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then matUpperShear
    else if i = 1 ∧ j = 2 then matE10
    else if i = 2 ∧ j = 1 then matE00
    else if i = 2 ∧ j = 2 then 1
    else 0
  let L : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    if i = j then 1 else if i = 2 ∧ j = 1 then matE00 else 0
  let U : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then matUpperShear
    else if i = 1 ∧ j = 2 then matE10
    else if i = 2 ∧ j = 2 then 1
    else 0
  let Ltrue : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    if i = j then 1 else if i = 2 ∧ j = 1 then matE00 * matUpperShearInv else 0
  let Utrue : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then matUpperShear
    else if i = 1 ∧ j = 2 then matE10
    else if i = 2 ∧ j = 2 then matDiag21
    else 0
  have hXdet : (assembleBlocks X).det = 2 := by
    have hPLU : IsParallelBlockLU X Ltrue Utrue := by
      refine isParallelBlockLU_of_blockMul ?_ ?_ ?_ ?_ ?_
      · intro i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [Ltrue]
      · intro i j hji
        fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | simp [Utrue]
      · intro i r s hrs
        change r < s at hrs
        simp only [Ltrue, ↓reduceIte]
        exact Matrix.one_apply_ne (ne_of_lt hrs)
      · intro i r s hrs
        change s < r at hrs
        fin_cases i <;> fin_cases r <;> fin_cases s <;>
          first | exact absurd hrs (by decide) | simp [Utrue, matUpperShear, matDiag21]
      · intro p q
        fin_cases p <;> fin_cases q <;>
          simp [Fin.sum_univ_three, X, Ltrue, Utrue, matE00_mul_upperShearInv_mul_upperShear,
            matE00_mul_upperShearInv_mul_E10, matDiag21_eq_one_add_E00]
    rw [hPLU.det_eq_prod_block_det, Fin.prod_univ_three]
    have hLdet : ∀ i : Fin 3, (Ltrue i i).det = 1 := fun i ↦ by
      simp only [Ltrue, ↓reduceIte, Matrix.det_one]
    have hU0 : (Utrue 0 0).det = 1 := by simp [Utrue]
    have hU1 : (Utrue 1 1).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular (hPLU.diag_upper_tri 1), Fin.prod_univ_two]
      simp [Utrue, matUpperShear]
    have hU2 : (Utrue 2 2).det = 2 := by
      rw [Matrix.det_of_isUpperTriangular (hPLU.diag_upper_tri 2), Fin.prod_univ_two]
      simp [Utrue, matDiag21]
    rw [hLdet 0, hLdet 1, hLdet 2, hU0, hU1, hU2]
    norm_num
  have hL0 : ∀ i j : Fin 3, i < j → L i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [L]
  have hU0 : ∀ i j : Fin 3, j < i → U i j = 0 := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | simp [U]
  have htri : ∀ i : Fin 3, (L i i).IsLowerTriangular ∧ (U i i).IsUpperTriangular := by
    intro i
    refine ⟨fun r s hrs ↦ by
        change r < s at hrs
        simp only [L, ↓reduceIte]
        exact Matrix.one_apply_ne (ne_of_lt hrs),
      fun r s hrs ↦ by
        change s < r at hrs
        fin_cases i <;> fin_cases r <;> fin_cases s <;>
          first | exact absurd hrs (by decide) | simp [U, matUpperShear]⟩
  have hLU_det : (assembleBlocks L * assembleBlocks U).det = 1 := by
    rw [det_eq_prod_diag_of_lu (isLowerTriangular_assembleBlocks L hL0 (fun i ↦ (htri i).1))
      (isUpperTriangular_assembleBlocks U hU0 (fun i ↦ (htri i).2)) rfl]
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    simp only [assembleBlocks_apply_equiv, Fin.prod_univ_three, Fin.prod_univ_two]
    simp [L, U, matUpperShear]
  refine ⟨X, L, U, hL0, hU0, htri, hXdet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [X, L, U]
  · simp [X, L, U]
  · simp [X, L, U]
  · simp [X, L, U]
  · simp [X, L, U]
  · simp [X, L, U]
  · simp [X, L, U]
  · simp only [X, L, U]
    simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, ↓reduceIte, Matrix.zero_mul,
      sub_zero, matUpperShear_inv]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [matUpperShearInv, matE00, Matrix.mul_apply]
  · simp only [X, L, U]
    simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, ↓reduceIte, Matrix.zero_mul,
      zero_add]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [matE00, matE10, Matrix.mul_apply]
  · intro heq
    have hdet := congrArg Matrix.det heq
    rw [hLU_det, hXdet] at hdet
    norm_num at hdet
  · rw [hLU_det, hXdet]
    norm_num

/-- **Counterexample to Literal Algorithm 2 (4-Server Parallel LU, Step 13, `main.tex:792`)**:
Algorithm 2 defines `U₂₃ = (X₂₃ - L₂₁ * U₁₃) * L₂₂⁻¹` (multiplying by `L₂₂⁻¹` on the right instead
of the left). On a concrete nonsingular `8 × 8` matrix (`N = 4, b = 2`) with invertible
triangular diagonal blocks, the literal algorithm fails both `L * U = X` and
`det (L * U) = det X` (`det (L * U) = 1 ≠ 2 = det X`). -/
theorem refute_literal_alg2_4server :
    ∃ (X L U : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j : Fin 4, i < j → L i j = 0) ∧
      (∀ i j : Fin 4, j < i → U i j = 0) ∧
      (∀ i : Fin 4, (L i i).IsLowerTriangular ∧ (U i i).IsUpperTriangular) ∧
      (assembleBlocks X).det = 2 ∧
      (X 0 0 = L 0 0 * U 0 0) ∧
      (X 1 1 - L 1 0 * U 0 1 = L 1 1 * U 1 1) ∧
      (U 1 2 = (X 1 2 - L 1 0 * U 0 2) * (L 1 1)⁻¹) ∧
      (L 2 1 = (X 2 1 - L 2 0 * U 0 1) * (U 1 1)⁻¹) ∧
      (X 2 2 - (L 2 0 * U 0 2 + L 2 1 * U 1 2) = L 2 2 * U 2 2) ∧
      (X 3 3 - (L 3 0 * U 0 3 + L 3 1 * U 1 3 + L 3 2 * U 2 3) = L 3 3 * U 3 3) ∧
      assembleBlocks L * assembleBlocks U ≠ assembleBlocks X ∧
      (assembleBlocks L * assembleBlocks U).det ≠ (assembleBlocks X).det := by
  let X : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then matLowerShear
    else if i = 1 ∧ j = 2 then matE00
    else if i = 2 ∧ j = 1 then matE01
    else if i = 2 ∧ j = 2 then 1
    else if i = 3 ∧ j = 3 then 1
    else 0
  let L : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then matLowerShear
    else if i = 2 ∧ j = 1 then matE01
    else if i = 2 ∧ j = 2 then 1
    else if i = 3 ∧ j = 3 then 1
    else 0
  let U : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    if i = j then 1 else if i = 1 ∧ j = 2 then matE00 else 0
  let Utrue : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then 1
    else if i = 1 ∧ j = 2 then matLowerShearInv * matE00
    else if i = 2 ∧ j = 2 then matDiag21
    else if i = 3 ∧ j = 3 then 1
    else 0
  have hXdet : (assembleBlocks X).det = 2 := by
    have hPLU : IsParallelBlockLU X L Utrue := by
      refine isParallelBlockLU_of_blockMul ?_ ?_ ?_ ?_ ?_
      · intro i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [L]
      · intro i j hji
        fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | simp [Utrue]
      · intro i r s hrs
        change r < s at hrs
        fin_cases i <;> fin_cases r <;> fin_cases s <;>
          first | exact absurd hrs (by decide) | simp [L, matLowerShear]
      · intro i r s hrs
        change s < r at hrs
        fin_cases i <;> fin_cases r <;> fin_cases s <;>
          first | exact absurd hrs (by decide) | simp [Utrue, matDiag21]
      · intro p q
        fin_cases p <;> fin_cases q <;>
          simp [Fin.sum_univ_four, X, L, Utrue, matLowerShear_mul_lowerShearInv_mul_E00,
            matE01_mul_lowerShearInv_mul_E00, matDiag21_eq_one_add_E00]
    rw [hPLU.det_eq_prod_block_det, Fin.prod_univ_four]
    have hL0 : (L 0 0).det = 1 := by simp [L]
    have hL1 : (L 1 1).det = 1 := by
      rw [Matrix.det_of_isLowerTriangular (L 1 1) (hPLU.diag_lower_tri 1), Fin.prod_univ_two]
      simp [L, matLowerShear]
    have hL2 : (L 2 2).det = 1 := by simp [L]
    have hL3 : (L 3 3).det = 1 := by simp [L]
    have hU0 : (Utrue 0 0).det = 1 := by simp [Utrue]
    have hU1 : (Utrue 1 1).det = 1 := by simp [Utrue]
    have hU2 : (Utrue 2 2).det = 2 := by
      rw [Matrix.det_of_isUpperTriangular (hPLU.diag_upper_tri 2), Fin.prod_univ_two]
      simp [Utrue, matDiag21]
    have hU3 : (Utrue 3 3).det = 1 := by simp [Utrue]
    rw [hL0, hL1, hL2, hL3, hU0, hU1, hU2, hU3]
    norm_num
  have hL0 : ∀ i j : Fin 4, i < j → L i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [L]
  have hU0 : ∀ i j : Fin 4, j < i → U i j = 0 := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | simp [U]
  have htri : ∀ i : Fin 4, (L i i).IsLowerTriangular ∧ (U i i).IsUpperTriangular := by
    intro i
    refine ⟨fun r s hrs ↦ by
        change r < s at hrs
        fin_cases i <;> fin_cases r <;> fin_cases s <;>
          first | exact absurd hrs (by decide) | simp [L, matLowerShear],
      fun r s hrs ↦ by
        change s < r at hrs
        simp only [U, ↓reduceIte]
        exact Matrix.one_apply_ne (ne_of_gt hrs)⟩
  have hLU_det : (assembleBlocks L * assembleBlocks U).det = 1 := by
    rw [det_eq_prod_diag_of_lu (isLowerTriangular_assembleBlocks L hL0 (fun i ↦ (htri i).1))
      (isUpperTriangular_assembleBlocks U hU0 (fun i ↦ (htri i).2)) rfl]
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    simp only [assembleBlocks_apply_equiv, Fin.prod_univ_four, Fin.prod_univ_two]
    simp [L, U, matLowerShear]
  refine ⟨X, L, U, hL0, hU0, htri, hXdet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [X, L, U]
  · simp [X, L, U]
  · simp only [X, L, U]
    simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, ↓reduceIte, matLowerShear_inv]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [matLowerShearInv, matE00, Matrix.mul_apply]
  · simp [X, L, U]
  · simp only [X, L, U]
    simp only [Fin.isValue, Fin.reduceEq, and_false, and_self, ↓reduceIte, Matrix.mul_one]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [matE01, matE00, Matrix.mul_apply]
  · simp [X, L, U]
  · intro heq
    have hdet := congrArg Matrix.det heq
    rw [hLU_det, hXdet] at hdet
    norm_num at hdet
  · rw [hLU_det, hXdet]
    norm_num

/-- **Counterexample to Literal Algorithm 3 Step 8 Index (`main.tex:876`)**:
Step 8 of the `N`-server algorithm updates `X_{ii} ← X_{ii} - ∑_{k=1}^{i-1} L_{ik} U_{ik}` (using
`U_{ik}`, which vanishes for `k < i` because `U` is block upper triangular, instead of `U_{ki}` as
in `main.tex:1038`). Even with `2 × 2` blocks (`b = 2 > 1`, satisfying Section 4.4.1) and all
inverse multiplication orders repaired, on a concrete nonsingular `8 × 8` matrix (`N = 4, b = 2`,
server `S_3` at index `2 : Fin 4`), the Step 8 formula fails both `L * U = X` and
`det (L * U) = det X` (`det (L * U) = 1 ≠ 2 = det X`). -/
theorem refute_literal_alg3_step8_index :
    ∃ (X L U : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j : Fin 4, i < j → L i j = 0) ∧
      (∀ i j : Fin 4, j < i → U i j = 0) ∧
      (∀ i : Fin 4, (L i i).IsLowerTriangular ∧ (U i i).IsUpperTriangular) ∧
      (assembleBlocks X).det = 2 ∧
      (L 2 2 * U 2 2 = X 2 2 - ∑ k ∈ Finset.univ.filter (· < (2 : Fin 4)), L 2 k * U 2 k) ∧
      (L 0 0 * U 0 0 = X 0 0) ∧
      (L 1 1 * U 1 1 = X 1 1 - L 1 0 * U 0 1) ∧
      (L 0 0 * U 0 2 = X 0 2) ∧
      (L 2 0 * U 0 0 = X 2 0) ∧
      (L 3 3 * U 3 3 = X 3 3 - ∑ k ∈ Finset.univ.filter (· < (3 : Fin 4)), L 3 k * U k 3) ∧
      assembleBlocks L * assembleBlocks U ≠ assembleBlocks X ∧
      (assembleBlocks L * assembleBlocks U).det ≠ (assembleBlocks X).det := by
  let X : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    if i = j then 1
    else if i = 0 ∧ j = 2 then -matE00
    else if i = 2 ∧ j = 0 then matE00
    else 0
  let L : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    if i = j then 1 else if i = 2 ∧ j = 0 then matE00 else 0
  let U : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    if i = j then 1 else if i = 0 ∧ j = 2 then -matE00 else 0
  let Utrue : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
    if i = 2 ∧ j = 2 then matDiag21
    else if i = j then 1
    else if i = 0 ∧ j = 2 then -matE00
    else 0
  have hE00_sq : matE00 * matE00 = matE00 := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [matE00, Matrix.mul_apply]
  have hXdet : (assembleBlocks X).det = 2 := by
    have hPLU : IsParallelBlockLU X L Utrue := by
      refine isParallelBlockLU_of_blockMul ?_ ?_ ?_ ?_ ?_
      · intro i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [L]
      · intro i j hji
        fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | simp [Utrue]
      · intro i r s hrs
        change r < s at hrs
        simp only [L, ↓reduceIte]
        exact Matrix.one_apply_ne (ne_of_lt hrs)
      · intro i r s hrs
        change s < r at hrs
        fin_cases i <;> fin_cases r <;> fin_cases s <;>
          first | exact absurd hrs (by decide) | simp [Utrue, matDiag21]
      · intro p q
        fin_cases p <;> fin_cases q <;>
          simp [Fin.sum_univ_four, X, L, Utrue, hE00_sq, matDiag21_eq_one_add_E00]
    rw [hPLU.det_eq_prod_block_det, Fin.prod_univ_four]
    have hLdet : ∀ i : Fin 4, (L i i).det = 1 := fun i ↦ by simp [L]
    have hU0 : (Utrue 0 0).det = 1 := by simp [Utrue]
    have hU1 : (Utrue 1 1).det = 1 := by simp [Utrue]
    have hU2 : (Utrue 2 2).det = 2 := by
      rw [Matrix.det_of_isUpperTriangular (hPLU.diag_upper_tri 2), Fin.prod_univ_two]
      simp [Utrue, matDiag21]
    have hU3 : (Utrue 3 3).det = 1 := by simp [Utrue]
    rw [hLdet 0, hLdet 1, hLdet 2, hLdet 3, hU0, hU1, hU2, hU3]
    norm_num
  have hL0 : ∀ i j : Fin 4, i < j → L i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [L]
  have hU0 : ∀ i j : Fin 4, j < i → U i j = 0 := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | simp [U]
  have htri : ∀ i : Fin 4, (L i i).IsLowerTriangular ∧ (U i i).IsUpperTriangular := by
    intro i
    refine ⟨fun r s hrs ↦ by
        change r < s at hrs
        simp only [L, ↓reduceIte]
        exact Matrix.one_apply_ne (ne_of_lt hrs),
      fun r s hrs ↦ by
        change s < r at hrs
        simp only [U, ↓reduceIte]
        exact Matrix.one_apply_ne (ne_of_gt hrs)⟩
  have hLU_det : (assembleBlocks L * assembleBlocks U).det = 1 := by
    rw [det_eq_prod_diag_of_lu (isLowerTriangular_assembleBlocks L hL0 (fun i ↦ (htri i).1))
      (isUpperTriangular_assembleBlocks U hU0 (fun i ↦ (htri i).2)) rfl]
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    simp only [assembleBlocks_apply_equiv, Fin.prod_univ_four, Fin.prod_univ_two]
    simp [L, U]
  refine ⟨X, L, U, hL0, hU0, htri, hXdet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [filter_lt_fin4_two]
    simp [X, L, U]
  · simp [X, L, U]
  · simp [X, L, U]
  · simp [X, L, U]
  · simp [X, L, U]
  · rw [filter_lt_fin4_three]
    simp [X, L, U]
  · intro heq
    have hdet := congrArg Matrix.det heq
    rw [hLU_det, hXdet] at hdet
    norm_num at hdet
  · rw [hLU_det, hXdet]
    norm_num

end LiteralAlgorithmCounterexamples

end Papers.arxiv_2605_22039
