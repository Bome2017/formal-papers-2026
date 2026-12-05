module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurtulus Kidik and Dietmar Bauer, "On the
   relation between Global VAR Models and Matrix Time Series Models with Multiple Terms",
   arXiv:2602.12710 (v1), https://arxiv.org/abs/2602.12710. Original paper copyright (c) 2026
   Kurtulus Kidik and Dietmar Bauer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.KroneckerRearrangement
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Kronecker Rearrangement, Block Extraction, and Selector Bridges

This module provides paper-specific bridges over
`PaperLib.LinearAlgebra.Matrix.KroneckerRearrangement` (`Matrix.kroneckerRearrange`,
`Matrix.kroneckerRank`) tailored to the block-matrix conventions of `arXiv:2602.12710v1`,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_12710.kroneckerBlock`,
  `Papers.arxiv_2602_12710.eq_sum_single_kronecker_kroneckerBlock`: extraction of `(i, j)`
  regional blocks $C_{i,j}$ from a partitioned matrix and blockwise Kronecker expansion.
* `Papers.arxiv_2602_12710.kroneckerRearrange_sum_kronecker`,
  `Papers.arxiv_2602_12710.kroneckerRearrange_sum_kronecker_eq_mul_transpose`,
  `Papers.arxiv_2602_12710.kroneckerRearrange_col_eq_vec_kroneckerBlock`,
  `Papers.arxiv_2602_12710.reindex_kroneckerRearrange_kronecker_fin_two`: rearrangement
  identities on Kronecker sums, regional blocks, and the explicit $M = N = 2$ display.
* `Papers.arxiv_2602_12710.kroneckerRearrangeSelector`,
  `Papers.arxiv_2602_12710.kroneckerRearrangeSelector_mulVec_vec`: the orthogonal $\{0, 1\}$
  selector matrix linking $\mathrm{vec}(\mathcal{C})$ and $\mathrm{vec}(\mathcal{R}(\mathcal{C}))$.
* `Papers.arxiv_2602_12710.exists_eq_sum_kronecker_iff_rank_kroneckerRearrange_le`,
  `Papers.arxiv_2602_12710.exists_eq_sum_kronecker_min_card`,
  `Papers.arxiv_2602_12710.exists_eq_sum_kronecker_min_sq`,
  `Papers.arxiv_2602_12710.exists_not_eq_sum_kronecker_of_lt_min_sq`: Kronecker-rank
  characterizations and the universal maximal-term representation at $(\min(M, N))^2$.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{sec:MArJP}`,
lines 314–381) and Section 4 (lines 397–399).

## Formalization Notes

None.
-/

public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2602_12710

/-! ### 1. Block Extraction (`kroneckerBlock`) -/

section KroneckerBlock

variable {m₁ m₂ n₁ n₂ R : Type*}

/-- The `(i, j)` block submatrix `C.submatrix (i, ·) (j, ·) : Matrix m₁ m₂ R` of a partitioned
matrix `C : Matrix (n₁ × m₁) (n₂ × m₂) R`. -/
@[expose] def kroneckerBlock (C : Matrix (n₁ × m₁) (n₂ × m₂) R)
    (i : n₁) (j : n₂) : Matrix m₁ m₂ R :=
  C.submatrix (i, ·) (j, ·)

/-- Definitional expansion of `kroneckerBlock`. -/
theorem kroneckerBlock_def (C : Matrix (n₁ × m₁) (n₂ × m₂) R) (i : n₁) (j : n₂) :
    kroneckerBlock C i j = C.submatrix (i, ·) (j, ·) := rfl

/-- Entrywise evaluation of `kroneckerBlock`. -/
@[simp, grind =]
theorem kroneckerBlock_apply (C : Matrix (n₁ × m₁) (n₂ × m₂) R) (i : n₁) (j : n₂)
    (v₁ : m₁) (v₂ : m₂) :
    kroneckerBlock C i j v₁ v₂ = C (i, v₁) (j, v₂) := rfl

/-- Block extraction of the zero matrix vanishes. -/
@[simp, grind =]
theorem kroneckerBlock_zero [Zero R] (i : n₁) (j : n₂) :
    kroneckerBlock (0 : Matrix (n₁ × m₁) (n₂ × m₂) R) i j = 0 := rfl

/-- Block extraction preserves matrix addition. -/
@[simp, grind =]
theorem kroneckerBlock_add [Add R] (C₁ C₂ : Matrix (n₁ × m₁) (n₂ × m₂) R) (i : n₁) (j : n₂) :
    kroneckerBlock (C₁ + C₂) i j = kroneckerBlock C₁ i j + kroneckerBlock C₂ i j := rfl

/-- Block extraction preserves matrix subtraction. -/
@[simp, grind =]
theorem kroneckerBlock_sub [Sub R] (C₁ C₂ : Matrix (n₁ × m₁) (n₂ × m₂) R) (i : n₁) (j : n₂) :
    kroneckerBlock (C₁ - C₂) i j = kroneckerBlock C₁ i j - kroneckerBlock C₂ i j := rfl

/-- Block extraction commutes with scalar multiplication. -/
@[simp, grind =]
theorem kroneckerBlock_smul {α : Type*} [SMul α R] (c : α)
    (C : Matrix (n₁ × m₁) (n₂ × m₂) R) (i : n₁) (j : n₂) :
    kroneckerBlock (c • C) i j = c • kroneckerBlock C i j := rfl

/-- The `(i, j)` block of `B ⊗ₖ A` is `B i j • A`. -/
@[simp, grind =]
theorem kroneckerBlock_kronecker [Mul R] (B : Matrix n₁ n₂ R) (A : Matrix m₁ m₂ R)
    (i : n₁) (j : n₂) :
    kroneckerBlock (B ⊗ₖ A) i j = B i j • A := by
  ext v₁ v₂
  simp [kroneckerBlock_apply]

/-- Every partitioned matrix `C : Matrix (n₁ × m₁) (n₂ × m₂) R` expands as the double sum of
matrix-unit Kronecker products `Matrix.single i j 1 ⊗ₖ kroneckerBlock C i j`. -/
theorem eq_sum_single_kronecker_kroneckerBlock [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [Semiring R] (C : Matrix (n₁ × m₁) (n₂ × m₂) R) :
    C = ∑ i : n₁, ∑ j : n₂, Matrix.single i j (1 : R) ⊗ₖ kroneckerBlock C i j := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply, kroneckerBlock_apply]
  rw [Finset.sum_eq_single a₁ (fun a _ ha ↦ by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single b₁ (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

end KroneckerBlock

/-! ### 2. Rearrangement Bridges on `Matrix.kroneckerRearrange` -/

section RearrangementBridges

/-- `Matrix.kroneckerRearrange` maps a finite sum of Kronecker products `B j ⊗ₖ A j` to the sum
of rank-one outer products `vecMulVec (A j).vec (B j).vec`. -/
theorem kroneckerRearrange_sum_kronecker {ι m₁ m₂ n₁ n₂ R : Type*} [CommSemiring R]
    (s : Finset ι) (B : ι → Matrix n₁ n₂ R) (A : ι → Matrix m₁ m₂ R) :
    Matrix.kroneckerRearrange R n₁ m₁ n₂ m₂ (∑ j ∈ s, B j ⊗ₖ A j) =
      ∑ j ∈ s, Matrix.vecMulVec (A j).vec (B j).vec := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Matrix.kroneckerRearrange_kronecker (B j) (A j)

/-- `Matrix.kroneckerRearrange` maps a `Fin J` sum of Kronecker products `B j ⊗ₖ A j` to the
matrix product of stacked column vectorizations `(of fun p j ↦ (A j).vec p) * (of fun q j ↦
(B j).vec q)ᵀ`. -/
theorem kroneckerRearrange_sum_kronecker_eq_mul_transpose {m₁ m₂ n₁ n₂ R : Type*} {J : ℕ}
    [CommSemiring R] (B : Fin J → Matrix n₁ n₂ R) (A : Fin J → Matrix m₁ m₂ R) :
    Matrix.kroneckerRearrange R n₁ m₁ n₂ m₂ (∑ j : Fin J, B j ⊗ₖ A j) =
      (Matrix.of fun p j ↦ (A j).vec p) * (Matrix.of fun q j ↦ (B j).vec q)ᵀ := by
  rw [kroneckerRearrange_sum_kronecker]
  ext p q
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]

/-- Column `(j, i)` of `Matrix.kroneckerRearrange R n₁ m₁ n₂ m₂ C` equals
`(kroneckerBlock C i j).vec`. -/
theorem kroneckerRearrange_col_eq_vec_kroneckerBlock {m₁ m₂ n₁ n₂ R : Type*} [Semiring R]
    (C : Matrix (n₁ × m₁) (n₂ × m₂) R) (i : n₁) (j : n₂) :
    (fun p : m₂ × m₁ ↦ Matrix.kroneckerRearrange R n₁ m₁ n₂ m₂ C p (j, i)) =
      (kroneckerBlock C i j).vec :=
  rfl

/-- Explicit `4 × 4` index formula for `Matrix.kroneckerRearrange` applied to a `2 × 2` Kronecker
product `B ⊗ₖ A`, reindexed along `finProdFinEquiv`. -/
theorem reindex_kroneckerRearrange_kronecker_fin_two {R : Type*} [CommSemiring R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    (Matrix.kroneckerRearrange R (Fin 2) (Fin 2) (Fin 2) (Fin 2) (B ⊗ₖ A)).reindex
        finProdFinEquiv finProdFinEquiv =
      Matrix.of fun r c : Fin 4 ↦
        let p := finProdFinEquiv.symm r
        let q := finProdFinEquiv.symm c
        A p.2 p.1 * B q.2 q.1 := by
  ext r c
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨q, rfl⟩ := finProdFinEquiv.surjective c
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerRearrange_kronecker, Matrix.vecMulVec_apply, Matrix.of_apply]
  rfl

end RearrangementBridges

/-! ### 3. Orthogonal `{0, 1}` Selector Matrix -/

section SelectorMatrix

variable (R m₁ m₂ n₁ n₂ : Type*)

/-- Permutation `{0, 1}` selector matrix mapping `X.vec : (n₁ × n₂) × (m₁ × m₂) → R` to
`(Matrix.kroneckerRearrange R m₁ m₂ n₁ n₂ X).vec : (n₁ × m₁) × (n₂ × m₂) → R`. -/
@[expose] def kroneckerRearrangeSelector [DecidableEq m₁] [DecidableEq m₂]
    [DecidableEq n₁] [DecidableEq n₂] [Zero R] [One R] :
    Matrix ((n₁ × m₁) × (n₂ × m₂)) ((n₁ × n₂) × (m₁ × m₂)) R :=
  Matrix.of fun p q ↦ if ((p.1.1, p.2.1), (p.1.2, p.2.2)) = q then 1 else 0

variable {R m₁ m₂ n₁ n₂}

/-- Definitional expansion of `kroneckerRearrangeSelector`. -/
theorem kroneckerRearrangeSelector_def [DecidableEq m₁] [DecidableEq m₂]
    [DecidableEq n₁] [DecidableEq n₂] [Zero R] [One R] :
    kroneckerRearrangeSelector R m₁ m₂ n₁ n₂ =
      Matrix.of fun p q ↦ if ((p.1.1, p.2.1), (p.1.2, p.2.2)) = q then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `kroneckerRearrangeSelector`. -/
@[simp, grind =]
theorem kroneckerRearrangeSelector_apply [DecidableEq m₁] [DecidableEq m₂]
    [DecidableEq n₁] [DecidableEq n₂] [Zero R] [One R]
    (p : (n₁ × m₁) × (n₂ × m₂)) (q : (n₁ × n₂) × (m₁ × m₂)) :
    kroneckerRearrangeSelector R m₁ m₂ n₁ n₂ p q =
      if ((p.1.1, p.2.1), (p.1.2, p.2.2)) = q then 1 else 0 :=
  rfl

/-- Every entry of `kroneckerRearrangeSelector` is `0` or `1`. -/
theorem kroneckerRearrangeSelector_entry_zero_or_one [DecidableEq m₁] [DecidableEq m₂]
    [DecidableEq n₁] [DecidableEq n₂] [Zero R] [One R]
    (p : (n₁ × m₁) × (n₂ × m₂)) (q : (n₁ × n₂) × (m₁ × m₂)) :
    kroneckerRearrangeSelector R m₁ m₂ n₁ n₂ p q = 0 ∨
      kroneckerRearrangeSelector R m₁ m₂ n₁ n₂ p q = 1 := by
  rw [kroneckerRearrangeSelector_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `kroneckerRearrangeSelector` has orthonormal rows: `S * Sᵀ = 1`. -/
theorem kroneckerRearrangeSelector_mul_transpose [Fintype m₁] [Fintype m₂]
    [Fintype n₁] [Fintype n₂] [DecidableEq m₁] [DecidableEq m₂]
    [DecidableEq n₁] [DecidableEq n₂] [Semiring R] :
    kroneckerRearrangeSelector R m₁ m₂ n₁ n₂ *
        (kroneckerRearrangeSelector R m₁ m₂ n₁ n₂)ᵀ = 1 := by
  ext ⟨⟨j₁, i₁⟩, ⟨j₂, i₂⟩⟩ ⟨⟨j₁', i₁'⟩, ⟨j₂', i₂'⟩⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ((j₁, j₂), (i₁, i₂))]
  · by_cases h : ((j₁, i₁), (j₂, i₂)) = ((j₁', i₁'), (j₂', i₂'))
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨hj1, hi1⟩ := Prod.mk.inj h1
      obtain ⟨hj2, hi2⟩ := Prod.mk.inj h2
      subst hj1 hi1 hj2 hi2
      simp
    · have hne : ((j₁', j₂'), (i₁', i₂')) ≠ ((j₁, j₂), (i₁, i₂)) := fun heq ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        obtain ⟨hj1, hj2⟩ := Prod.mk.inj h1
        obtain ⟨hi1, hi2⟩ := Prod.mk.inj h2
        exact h (Prod.ext (Prod.ext hj1.symm hi1.symm) (Prod.ext hj2.symm hi2.symm))
      simp [h, hne]
  · intro q _ hq
    simp [Ne.symm hq]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- `kroneckerRearrangeSelector` has orthonormal columns: `Sᵀ * S = 1`. -/
theorem kroneckerRearrangeSelector_transpose_mul [Fintype m₁] [Fintype m₂]
    [Fintype n₁] [Fintype n₂] [DecidableEq m₁] [DecidableEq m₂]
    [DecidableEq n₁] [DecidableEq n₂] [Semiring R] :
    (kroneckerRearrangeSelector R m₁ m₂ n₁ n₂)ᵀ *
        kroneckerRearrangeSelector R m₁ m₂ n₁ n₂ = 1 := by
  ext ⟨⟨j₁, j₂⟩, ⟨i₁, i₂⟩⟩ ⟨⟨j₁', j₂'⟩, ⟨i₁', i₂'⟩⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ((j₁, i₁), (j₂, i₂))]
  · by_cases h : ((j₁, j₂), (i₁, i₂)) = ((j₁', j₂'), (i₁', i₂'))
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨hj1, hj2⟩ := Prod.mk.inj h1
      obtain ⟨hi1, hi2⟩ := Prod.mk.inj h2
      subst hj1 hj2 hi1 hi2
      simp
    · rw [Matrix.one_apply_ne h, kroneckerRearrangeSelector_apply, ite_eq_right h, mul_zero]
  · intro p _ hp
    have hne : ((p.1.1, p.2.1), (p.1.2, p.2.2)) ≠ ((j₁, j₂), (i₁, i₂)) := fun heq ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      obtain ⟨hj1, hj2⟩ := Prod.mk.inj h1
      obtain ⟨hi1, hi2⟩ := Prod.mk.inj h2
      apply hp
      ext <;> simp [hj1, hj2, hi1, hi2]
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Multiplying `X.vec` by `kroneckerRearrangeSelector` yields
`(Matrix.kroneckerRearrange R m₁ m₂ n₁ n₂ X).vec`. -/
@[simp, grind =]
theorem kroneckerRearrangeSelector_mulVec_vec [Fintype m₁] [Fintype m₂]
    [Fintype n₁] [Fintype n₂] [DecidableEq m₁] [DecidableEq m₂]
    [DecidableEq n₁] [DecidableEq n₂] [Semiring R]
    (X : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    kroneckerRearrangeSelector R m₁ m₂ n₁ n₂ *ᵥ X.vec =
      (Matrix.kroneckerRearrange R m₁ m₂ n₁ n₂ X).vec := by
  ext ⟨⟨j₁, i₁⟩, ⟨j₂, i₂⟩⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ((j₁, j₂), (i₁, i₂))]
  · simp [Matrix.kroneckerRearrange_apply]
  · intro q _ hq
    simp [Ne.symm hq]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Multiplying `(Matrix.kroneckerRearrange R m₁ m₂ n₁ n₂ X).vec` by
`(kroneckerRearrangeSelector R m₁ m₂ n₁ n₂)ᵀ` recovers `X.vec`. -/
@[simp, grind =]
theorem kroneckerRearrangeSelector_transpose_mulVec_vec [Fintype m₁] [Fintype m₂]
    [Fintype n₁] [Fintype n₂] [DecidableEq m₁] [DecidableEq m₂]
    [DecidableEq n₁] [DecidableEq n₂] [Semiring R]
    (X : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    (kroneckerRearrangeSelector R m₁ m₂ n₁ n₂)ᵀ *ᵥ
        (Matrix.kroneckerRearrange R m₁ m₂ n₁ n₂ X).vec = X.vec := by
  rw [← kroneckerRearrangeSelector_mulVec_vec, Matrix.mulVec_mulVec,
    kroneckerRearrangeSelector_transpose_mul, Matrix.one_mulVec]

end SelectorMatrix

/-! ### 4. Kronecker Rank and Maximal-Term Bounds -/

section KroneckerRankBounds

/-- Rearranging an `r`-term sum of Kronecker products over a field `K` produces a matrix of rank at
most `r`. -/
theorem rank_kroneckerRearrange_sum_kronecker_le {m₁ m₂ n₁ n₂ K : Type*} {r : ℕ}
    [Field K] [Fintype n₁] [Fintype n₂]
    (B : Fin r → Matrix n₁ n₂ K) (A : Fin r → Matrix m₁ m₂ K) :
    (Matrix.kroneckerRearrange K n₁ m₁ n₂ m₂ (∑ k : Fin r, B k ⊗ₖ A k)).rank ≤ r := by
  rw [kroneckerRearrange_sum_kronecker_eq_mul_transpose]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  simpa [Matrix.rank] using
    LinearMap.finrank_range_le (Matrix.of fun p (j : Fin r) ↦ (A j).vec p).mulVecLin

/-- Exact rank characterization of `r`-term Kronecker decompositions over a field `K`:
`X = ∑ k : Fin r, B k ⊗ₖ A k` iff `(Matrix.kroneckerRearrange K n₁ m₁ n₂ m₂ X).rank ≤ r`. -/
theorem exists_eq_sum_kronecker_iff_rank_kroneckerRearrange_le {m₁ m₂ n₁ n₂ K : Type*} {r : ℕ}
    [Field K] [Fintype n₁] [Fintype n₂] [Finite m₁] [Finite m₂]
    (X : Matrix (n₁ × m₁) (n₂ × m₂) K) :
    (∃ (A : Fin r → Matrix m₁ m₂ K) (B : Fin r → Matrix n₁ n₂ K),
        X = ∑ k : Fin r, B k ⊗ₖ A k) ↔
      (Matrix.kroneckerRearrange K n₁ m₁ n₂ m₂ X).rank ≤ r := by
  rw [← Matrix.kroneckerRank_eq_rank_kroneckerRearrange, Matrix.kroneckerRank_le_iff]
  exact ⟨fun ⟨A, B, h⟩ ↦ ⟨B, A, h⟩, fun ⟨B, A, h⟩ ↦ ⟨A, B, h⟩⟩

/-- Every matrix `X : Matrix (n₁ × m₁) (n₂ × m₂) K` over a field `K` expands as a sum of
`min (|m₁| * |m₂|) (|n₁| * |n₂|)` Kronecker products. -/
theorem exists_eq_sum_kronecker_min_card {m₁ m₂ n₁ n₂ K : Type*}
    [Field K] [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (X : Matrix (n₁ × m₁) (n₂ × m₂) K) :
    ∃ (A : Fin (min (Fintype.card m₁ * Fintype.card m₂)
            (Fintype.card n₁ * Fintype.card n₂)) → Matrix m₁ m₂ K)
      (B : Fin (min (Fintype.card m₁ * Fintype.card m₂)
            (Fintype.card n₁ * Fintype.card n₂)) → Matrix n₁ n₂ K),
      X = ∑ k, B k ⊗ₖ A k := by
  rw [exists_eq_sum_kronecker_iff_rank_kroneckerRearrange_le]
  let Rmat := Matrix.kroneckerRearrange K n₁ m₁ n₂ m₂ X
  have hheight : Rmat.rank ≤ Fintype.card m₁ * Fintype.card m₂ := by
    simpa [Rmat, Matrix.rank, Fintype.card_prod, mul_comm] using
      Submodule.finrank_le (LinearMap.range Rmat.mulVecLin)
  have hwidth : Rmat.rank ≤ Fintype.card n₁ * Fintype.card n₂ := by
    simpa [Rmat, Matrix.rank, Fintype.card_prod, mul_comm] using
      LinearMap.finrank_range_le Rmat.mulVecLin
  exact le_min hheight hwidth

/-- Every square block matrix `X : Matrix (Fin N × Fin M) (Fin N × Fin M) K` over a field `K`
expands as a sum of `(min M N) ^ 2` Kronecker products. -/
theorem exists_eq_sum_kronecker_min_sq {M N : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin N × Fin M) (Fin N × Fin M) K) :
    ∃ (A : Fin ((min M N) ^ 2) → Matrix (Fin M) (Fin M) K)
      (B : Fin ((min M N) ^ 2) → Matrix (Fin N) (Fin N) K),
      X = ∑ k, B k ⊗ₖ A k := by
  have hcard :
      min (Fintype.card (Fin M) * Fintype.card (Fin M))
          (Fintype.card (Fin N) * Fintype.card (Fin N)) = (min M N) ^ 2 := by
    simp only [Fintype.card_fin, ← sq]
    rcases le_total M N with h | h
    · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_left h 2)]
    · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_left h 2)]
  obtain ⟨A, B, hX⟩ := exists_eq_sum_kronecker_min_card X
  let e : Fin ((min M N) ^ 2) ≃
      Fin (min (Fintype.card (Fin M) * Fintype.card (Fin M))
        (Fintype.card (Fin N) * Fintype.card (Fin N))) :=
    finCongr hcard.symm
  exact ⟨A ∘ e, B ∘ e, hX.trans (e.sum_comp fun k ↦ B k ⊗ₖ A k).symm⟩

/-- Whenever `J < (min M N) ^ 2`, there exists a matrix `C : Matrix (Fin N × Fin M) (Fin N × Fin M)
K` that cannot be represented as a sum of `J` Kronecker products. -/
theorem exists_not_eq_sum_kronecker_of_lt_min_sq {M N J : ℕ} {K : Type*} [Field K]
    (hJ : J < (min M N) ^ 2) :
    ∃ C : Matrix (Fin N × Fin M) (Fin N × Fin M) K,
      ¬ ∃ (A : Fin J → Matrix (Fin M) (Fin M) K) (B : Fin J → Matrix (Fin N) (Fin N) K),
        C = ∑ k : Fin J, B k ⊗ₖ A k := by
  let k : ℕ := (min M N) ^ 2
  have hkM : k ≤ M * M := by
    simpa [k, sq] using Nat.pow_le_pow_left (min_le_left M N) 2
  have hkN : k ≤ N * N := by
    simpa [k, sq] using Nat.pow_le_pow_left (min_le_right M N) 2
  let M₀ : Matrix (Fin (M * M)) (Fin (N * N)) K :=
    Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let Rmat : Matrix (Fin M × Fin M) (Fin N × Fin N) K :=
    M₀.reindex finProdFinEquiv.symm finProdFinEquiv.symm
  let C : Matrix (Fin N × Fin M) (Fin N × Fin M) K :=
    (Matrix.kroneckerRearrange K (Fin N) (Fin M) (Fin N) (Fin M)).symm Rmat
  have hsub :
      (Matrix.kroneckerRearrange K (Fin N) (Fin M) (Fin N) (Fin M) C).submatrix
          (finProdFinEquiv.symm ∘ Fin.castLE hkM)
          (finProdFinEquiv.symm ∘ Fin.castLE hkN) = (1 : Matrix (Fin k) (Fin k) K) := by
    ext a b
    have hre : Matrix.kroneckerRearrange K (Fin N) (Fin M) (Fin N) (Fin M) C = Rmat :=
      (Matrix.kroneckerRearrange K (Fin N) (Fin M) (Fin N) (Fin M)).apply_symm_apply Rmat
    rw [Matrix.submatrix_apply, hre]
    simp only [Rmat, M₀, Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, Matrix.of_apply, Fin.val_castLE, Fin.val_eq_val,
      Matrix.one_apply]
  have hrank_ge : k ≤ (Matrix.kroneckerRearrange K (Fin N) (Fin M) (Fin N) (Fin M) C).rank := by
    calc
      k = (1 : Matrix (Fin k) (Fin k) K).rank := by simp
      _ = ((Matrix.kroneckerRearrange K (Fin N) (Fin M) (Fin N) (Fin M) C).submatrix
            (finProdFinEquiv.symm ∘ Fin.castLE hkM)
            (finProdFinEquiv.symm ∘ Fin.castLE hkN)).rank := by rw [hsub]
      _ ≤ (Matrix.kroneckerRearrange K (Fin N) (Fin M) (Fin N) (Fin M) C).rank :=
            Matrix.rank_submatrix_le _ _ _
  refine ⟨C, ?_⟩
  rw [exists_eq_sum_kronecker_iff_rank_kroneckerRearrange_le]
  omega

end KroneckerRankBounds

end Papers.arxiv_2602_12710
