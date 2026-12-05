module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Štefan Gyürki, "An infinite family of
   intransitive directed strongly regular graphs with rank 6 Weisfeiler--Leman closure",
   arXiv:2609.25282, https://arxiv.org/abs/2609.25282v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.CoherentConfig
public import Papers.arxiv_2609_25282.DoublyRegular

/-!
# Rank-Six Weisfeiler--Leman Closure of the Doubling Digraph

Formalizes Section 3.2 of Štefan Gyürki, *"An infinite family of intransitive directed strongly
regular graphs with rank 6 Weisfeiler--Leman closure"* (`arXiv:2609.25282`):

1. **Six-class basis matrices**: transpose identities, partition of `allOnes`, and
   `schemeMatrix T R 2 + schemeMatrix T R 4 = (paperDoublingDigraph T).adjMatrix R`
   (reusing `schemeMatrix` and `paperDoublingDigraph` from `Defs.lean`).
2. **Noncommutative rank-six association scheme (`prop:rank`)**:
   `isAssociationScheme_schemeMatrix` and `not_isCommAssociationScheme_schemeMatrix`.
3. **Weisfeiler--Leman closure and rank (`thm:wl`)**:
   `coherentClosure_paperDoublingDigraph_eq` and `wlRank_paperDoublingDigraph_eq_six`, proved under
   standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25282.schemeMatrix_zero_eq_one`, `schemeMatrix_transpose_0`..`5`
- `Papers.arxiv_2609_25282.sum_schemeMatrix_eq_allOnes`, `schemeMatrix_two_add_four`
- `Papers.arxiv_2609_25282.schemeMatrix_one_mul_four`, `schemeMatrix_four_mul_one`,
  `schemeMatrix_two_mul_four`
- `Papers.arxiv_2609_25282.isAssociationScheme_schemeMatrix`,
  `Papers.arxiv_2609_25282.not_isCommAssociationScheme_schemeMatrix`
- `Papers.arxiv_2609_25282.coherentClosure_paperDoublingDigraph_eq`,
  `Papers.arxiv_2609_25282.wlRank_paperDoublingDigraph_eq_six`

## Source correspondence

- `MScript35.tex` (`arXiv:2609.25282`), Section 3.2:
  - Partition `R₀ + ... + R₅ = J` (lines 375--376): `sum_schemeMatrix_eq_allOnes`.
  - Proposition `\label{prop:rank}` (lines 378--397): `schemeMatrix_transpose_0`..`5`,
    `schemeMatrix_one_mul_four`, `schemeMatrix_four_mul_one`,
    `isAssociationScheme_schemeMatrix`, `not_isCommAssociationScheme_schemeMatrix`.
  - Merging `A = R₂ + R₄` (line 399): `schemeMatrix_two_add_four`.
  - Theorem `\label{thm:wl}` (lines 404--426): `schemeMatrix_two_mul_four`,
    `coherentClosure_paperDoublingDigraph_eq`, `wlRank_paperDoublingDigraph_eq_six`.

## Formalization Notes

None.
-/

public section

open AssociationScheme Digraph Finset Function
open scoped Matrix

namespace Papers.arxiv_2609_25282

/-! ### 1. Six-Class Basis Matrix Identities on `V × Fin 2` -/

section SchemeMatrices

private lemma adjMatrix_paperDoublingDigraph_eq {V : Type*} (T : Digraph V) (R : Type*)
    [Zero R] [One R] :
    (paperDoublingDigraph T).adjMatrix R =
      twoLayerBlock (T.adjMatrix R) (T.adjMatrix R)ᵀ (T.adjMatrix R) (T.adjMatrix R)ᵀ := by
  classical
  apply twoLayerBlock_ext
  · intro x y; by_cases h : T.Adj x y <;> simp [h]
  · intro x y; by_cases h : T.Adj y x <;> simp [h]
  · intro x y; by_cases h : T.Adj x y <;> simp [h]
  · intro x y; by_cases h : T.Adj y x <;> simp [h]

/-- The `0`-th basis matrix `schemeMatrix T R 0` equals the identity matrix on `V × Fin 2`. -/
theorem schemeMatrix_zero_eq_one {V : Type*} (T : Digraph V) (R : Type*) [Zero R] [One R]
    [DecidableEq V] : schemeMatrix T R 0 = 1 := by
  rw [schemeMatrix_zero, twoLayerBlock_one]

/-- `schemeMatrix T R 0` is symmetric (`R₀ᵀ = R₀`). -/
theorem schemeMatrix_transpose_0 {V : Type*} (T : Digraph V) (R : Type*) [Zero R] [One R]
    [DecidableEq V] : (schemeMatrix T R 0)ᵀ = schemeMatrix T R 0 := by
  rw [schemeMatrix_zero, twoLayerBlock_transpose, Matrix.transpose_one, Matrix.transpose_zero]

/-- `schemeMatrix T R 1` is symmetric (`R₁ᵀ = R₁`). -/
theorem schemeMatrix_transpose_1 {V : Type*} (T : Digraph V) (R : Type*) [Zero R] [One R]
    [DecidableEq V] : (schemeMatrix T R 1)ᵀ = schemeMatrix T R 1 := by
  rw [schemeMatrix_one, twoLayerBlock_transpose, Matrix.transpose_one, Matrix.transpose_zero]

/-- `schemeMatrix T R 2` is symmetric (`R₂ᵀ = R₂`). -/
theorem schemeMatrix_transpose_2 {V : Type*} (T : Digraph V) (R : Type*) [Zero R] [One R]
    [DecidableEq V] : (schemeMatrix T R 2)ᵀ = schemeMatrix T R 2 := by
  rw [schemeMatrix_two, twoLayerBlock_transpose, Matrix.transpose_zero, Matrix.transpose_transpose]

/-- `schemeMatrix T R 3` is symmetric (`R₃ᵀ = R₃`). -/
theorem schemeMatrix_transpose_3 {V : Type*} (T : Digraph V) (R : Type*) [Zero R] [One R]
    [DecidableEq V] : (schemeMatrix T R 3)ᵀ = schemeMatrix T R 3 := by
  rw [schemeMatrix_three, twoLayerBlock_transpose, Matrix.transpose_zero,
    Matrix.transpose_transpose]

/-- The transpose of `schemeMatrix T R 4` is `schemeMatrix T R 5` (`R₄ᵀ = R₅`). -/
theorem schemeMatrix_transpose_4 {V : Type*} (T : Digraph V) (R : Type*) [Zero R] [One R]
    [DecidableEq V] : (schemeMatrix T R 4)ᵀ = schemeMatrix T R 5 := by
  rw [schemeMatrix_four, schemeMatrix_five, twoLayerBlock_transpose, Matrix.transpose_zero,
    Matrix.transpose_transpose]

/-- The transpose of `schemeMatrix T R 5` is `schemeMatrix T R 4` (`R₅ᵀ = R₄`). -/
theorem schemeMatrix_transpose_5 {V : Type*} (T : Digraph V) (R : Type*) [Zero R] [One R]
    [DecidableEq V] : (schemeMatrix T R 5)ᵀ = schemeMatrix T R 4 := by
  rw [schemeMatrix_five, schemeMatrix_four, twoLayerBlock_transpose, Matrix.transpose_zero,
    Matrix.transpose_transpose]

private lemma one_add_adjMatrix_add_transpose {V : Type*} {T : Digraph V} (h : T.IsTournament)
    (R : Type*) [AddCommMonoidWithOne R] [DecidableEq V] :
    (1 : Matrix V V R) + T.adjMatrix R + (T.adjMatrix R)ᵀ = allOnes V R := by
  classical
  ext x y
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply, allOnes_apply]
  by_cases hxy : x = y
  · subst hxy; simp [h.isLoopless.not_adj_self x]
  · simp only [hxy, ↓reduceIte, zero_add]
    rcases h.adj_or_adj hxy with h1 | h2
    · simp [h1, h.isOriented.not_adj_symm h1]
    · simp [h2, h.isOriented.not_adj_symm h2]

/-- For every tournament `T`, the six matrices `schemeMatrix T R i` sum to
`allOnes (V × Fin 2) R`. -/
theorem sum_schemeMatrix_eq_allOnes {V : Type*} {T : Digraph V} (h : T.IsTournament)
    (R : Type*) [AddCommMonoidWithOne R] [DecidableEq V] :
    ∑ i : Fin 6, schemeMatrix T R i = allOnes (V × Fin 2) R := by
  have hblock := one_add_adjMatrix_add_transpose h R
  rw [Fin.sum_univ_six]
  simp only [schemeMatrix_zero, schemeMatrix_one, schemeMatrix_two, schemeMatrix_three,
    schemeMatrix_four, schemeMatrix_five, twoLayerBlock_add, add_zero, zero_add]
  rw [← twoLayerBlock_allOnes]
  congr 1 <;> ext x y <;>
    have hxy := congr_fun (congr_fun hblock x) y <;>
    simp only [Matrix.add_apply, allOnes_apply] at hxy ⊢ <;>
    abel_nf at hxy ⊢ <;>
    exact hxy

/-- The adjacency matrix of `paperDoublingDigraph T` is the merging
`schemeMatrix T R 2 + schemeMatrix T R 4`. -/
theorem schemeMatrix_two_add_four {V : Type*} (T : Digraph V) (R : Type*)
    [AddZeroClass R] [One R] [DecidableEq V] :
    schemeMatrix T R 2 + schemeMatrix T R 4 = (paperDoublingDigraph T).adjMatrix R := by
  rw [schemeMatrix_two, schemeMatrix_four, twoLayerBlock_add, zero_add, add_zero, add_zero,
    zero_add, adjMatrix_paperDoublingDigraph_eq]

end SchemeMatrices

/-! ### 2. Noncommutative Rank-Six Association Scheme (Proposition `prop:rank`) -/

section RankSixScheme

private lemma isZeroOneMatrix_adjMatrix {V : Type*} (T : Digraph V) (R : Type*)
    [Zero R] [One R] : IsZeroOneMatrix (T.adjMatrix R) := by
  intro x y
  by_cases hadj : T.Adj x y
  · exact Or.inr (Digraph.adjMatrix_apply_of_adj hadj)
  · exact Or.inl (Digraph.adjMatrix_apply_of_not_adj hadj)

private lemma allOnes_mul_allOnes_of_drt {V : Type*} [Fintype V] {T : Digraph V} {q : ℕ}
    (h : T.IsDoublyRegularTournament q) :
    allOnes V ℂ * allOnes V ℂ = ((4 * q + 3 : ℕ) : ℂ) • allOnes V ℂ := by
  ext x y; simp [Matrix.mul_apply, allOnes_apply, h.card_eq]

private lemma adjMatrix_transpose_mul_allOnes_of_drt {V : Type*} [Fintype V]
    {T : Digraph V} {q : ℕ} (h : T.IsDoublyRegularTournament q) :
    (T.adjMatrix ℂ)ᵀ * allOnes V ℂ = ((2 * q + 1 : ℕ) : ℂ) • allOnes V ℂ := by
  have ht := congrArg Matrix.transpose (h.allOnes_mul_adjMatrix ℂ)
  simpa [Matrix.transpose_mul, Matrix.transpose_smul] using ht

private lemma allOnes_mul_adjMatrix_transpose_of_drt {V : Type*} [Fintype V]
    {T : Digraph V} {q : ℕ} (h : T.IsDoublyRegularTournament q) :
    allOnes V ℂ * (T.adjMatrix ℂ)ᵀ = ((2 * q + 1 : ℕ) : ℂ) • allOnes V ℂ := by
  have ht := congrArg Matrix.transpose (h.adjMatrix_mul_allOnes ℂ)
  simpa [Matrix.transpose_mul, Matrix.transpose_smul] using ht

private lemma adjMatrix_transpose_sq_of_drt {V : Type*} [Fintype V]
    {T : Digraph V} {q : ℕ} (h : T.IsDoublyRegularTournament q) :
    (T.adjMatrix ℂ)ᵀ * (T.adjMatrix ℂ)ᵀ =
      ((q + 1 : ℕ) : ℂ) • T.adjMatrix ℂ + (q : ℂ) • (T.adjMatrix ℂ)ᵀ := by
  have ht := congrArg Matrix.transpose (h.adjMatrix_sq ℂ)
  simpa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul, add_comm] using ht

private noncomputable def blockComb {V : Type*} (T : Digraph V) [DecidableEq V]
    (a b c d : ℂ) : Matrix V V ℂ :=
  a • (1 : Matrix V V ℂ) + b • allOnes V ℂ + c • T.adjMatrix ℂ + d • (T.adjMatrix ℂ)ᵀ

private lemma blockComb_mul {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} {q : ℕ} (h : T.IsDoublyRegularTournament q)
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    blockComb T a₁ b₁ c₁ d₁ * blockComb T a₂ b₂ c₂ d₂ =
      blockComb T
        (a₁ * a₂ + (c₁ * d₂ + d₁ * c₂) * ((q + 1 : ℕ) : ℂ))
        (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * ((4 * q + 3 : ℕ) : ℂ) +
          (b₁ * (c₂ + d₂) + (c₁ + d₁) * b₂) * ((2 * q + 1 : ℕ) : ℂ) +
          (c₁ * d₂ + d₁ * c₂) * (q : ℂ))
        (a₁ * c₂ + c₁ * a₂ + c₁ * c₂ * (q : ℂ) + d₁ * d₂ * ((q + 1 : ℕ) : ℂ))
        (a₁ * d₂ + d₁ * a₂ + c₁ * c₂ * ((q + 1 : ℕ) : ℂ) + d₁ * d₂ * (q : ℂ)) := by
  simp only [blockComb, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    allOnes_mul_allOnes_of_drt h, h.allOnes_mul_adjMatrix ℂ,
    allOnes_mul_adjMatrix_transpose_of_drt h, h.adjMatrix_mul_allOnes ℂ, h.adjMatrix_sq ℂ,
    h.adjMatrix_mul_transpose ℂ, adjMatrix_transpose_mul_allOnes_of_drt h,
    h.transpose_mul_adjMatrix ℂ, adjMatrix_transpose_sq_of_drt h]
  ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma blockComb_mul_comm_swap {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} {q : ℕ} (h : T.IsDoublyRegularTournament q)
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    ∃ a₃ b₃ c₃ d₃ : ℂ,
      blockComb T a₁ b₁ c₁ d₁ * blockComb T a₂ b₂ c₂ d₂ = blockComb T a₃ b₃ c₃ d₃ ∧
      blockComb T a₁ b₁ d₁ c₁ * blockComb T a₂ b₂ d₂ c₂ = blockComb T a₃ b₃ d₃ c₃ := by
  refine ⟨_, _, _, _, blockComb_mul h a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂, ?_⟩
  rw [blockComb_mul h]; congr 1 <;> ring

private def diagBlock {V R : Type*} [Zero R] (M N : Matrix V V R) :
    Matrix (V × Fin 2) (V × Fin 2) R := twoLayerBlock M 0 0 N

private def offBlock {V R : Type*} [Zero R] (M N : Matrix V V R) :
    Matrix (V × Fin 2) (V × Fin 2) R := twoLayerBlock 0 M N 0

private lemma diagBlock_mem_span {V : Type*} [DecidableEq V] {T : Digraph V} (hT : T.IsTournament)
    (a b c d : ℂ) :
    diagBlock (blockComb T a b c d) (blockComb T a b d c) ∈
      Submodule.span ℂ (Set.range (schemeMatrix T ℂ)) := by
  have hall := one_add_adjMatrix_add_transpose hT ℂ
  have heq : diagBlock (blockComb T a b c d) (blockComb T a b d c) =
      a • schemeMatrix T ℂ 0 +
        b • (schemeMatrix T ℂ 0 + schemeMatrix T ℂ 4 + schemeMatrix T ℂ 5) +
        c • schemeMatrix T ℂ 4 + d • schemeMatrix T ℂ 5 := by
    simp only [blockComb, ← hall]
    apply twoLayerBlock_ext <;> intro x y <;>
      simp only [diagBlock, schemeMatrix_zero, schemeMatrix_four, schemeMatrix_five,
        Matrix.add_apply, Matrix.smul_apply, twoLayerBlock_apply_zero_zero,
        twoLayerBlock_apply_zero_one, twoLayerBlock_apply_one_zero, twoLayerBlock_apply_one_one,
        Matrix.zero_apply, smul_eq_mul] <;> ring
  rw [heq]
  have hS : ∀ k : Fin 6, schemeMatrix T ℂ k ∈ Submodule.span ℂ (Set.range (schemeMatrix T ℂ)) :=
    fun k ↦ Submodule.subset_span ⟨k, rfl⟩
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (hS 0))
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _ (hS 0) (hS 4)) (hS 5))))
    (Submodule.smul_mem _ _ (hS 4))) (Submodule.smul_mem _ _ (hS 5))

private lemma offBlock_mem_span {V : Type*} [DecidableEq V] {T : Digraph V} (hT : T.IsTournament)
    (a b c d : ℂ) :
    offBlock (blockComb T a b d c) (blockComb T a b c d) ∈
      Submodule.span ℂ (Set.range (schemeMatrix T ℂ)) := by
  have hall := one_add_adjMatrix_add_transpose hT ℂ
  have heq : offBlock (blockComb T a b d c) (blockComb T a b c d) =
      a • schemeMatrix T ℂ 1 +
        b • (schemeMatrix T ℂ 1 + schemeMatrix T ℂ 2 + schemeMatrix T ℂ 3) +
        c • schemeMatrix T ℂ 2 + d • schemeMatrix T ℂ 3 := by
    simp only [blockComb, ← hall]
    apply twoLayerBlock_ext <;> intro x y <;>
      simp only [offBlock, schemeMatrix_one, schemeMatrix_two, schemeMatrix_three,
        Matrix.add_apply, Matrix.smul_apply, twoLayerBlock_apply_zero_zero,
        twoLayerBlock_apply_zero_one, twoLayerBlock_apply_one_zero, twoLayerBlock_apply_one_one,
        Matrix.zero_apply, smul_eq_mul] <;> ring
  rw [heq]
  have hS : ∀ k : Fin 6, schemeMatrix T ℂ k ∈ Submodule.span ℂ (Set.range (schemeMatrix T ℂ)) :=
    fun k ↦ Submodule.subset_span ⟨k, rfl⟩
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (hS 1))
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _ (hS 1) (hS 2)) (hS 3))))
    (Submodule.smul_mem _ _ (hS 2))) (Submodule.smul_mem _ _ (hS 3))

private lemma schemeMatrix_eq_diagOrOff {V : Type*} [DecidableEq V] (T : Digraph V) (i : Fin 6) :
    ∃ a b c d : ℂ,
      schemeMatrix T ℂ i = diagBlock (blockComb T a b c d) (blockComb T a b d c) ∨
      schemeMatrix T ℂ i = offBlock (blockComb T a b d c) (blockComb T a b c d) := by
  fin_cases i
  · exact ⟨1, 0, 0, 0, .inl (by apply twoLayerBlock_ext <;> simp [diagBlock, blockComb])⟩
  · exact ⟨1, 0, 0, 0, .inr (by apply twoLayerBlock_ext <;> simp [offBlock, blockComb])⟩
  · exact ⟨0, 0, 1, 0, .inr (by apply twoLayerBlock_ext <;> simp [offBlock, blockComb])⟩
  · exact ⟨0, 0, 0, 1, .inr (by apply twoLayerBlock_ext <;> simp [offBlock, blockComb])⟩
  · exact ⟨0, 0, 1, 0, .inl (by apply twoLayerBlock_ext <;> simp [diagBlock, blockComb])⟩
  · exact ⟨0, 0, 0, 1, .inl (by apply twoLayerBlock_ext <;> simp [diagBlock, blockComb])⟩

private lemma schemeMatrix_mul_mem_span {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} {q : ℕ} (h : T.IsDoublyRegularTournament q) (i j : Fin 6) :
    schemeMatrix T ℂ i * schemeMatrix T ℂ j ∈
      Submodule.span ℂ (Set.range (schemeMatrix T ℂ)) := by
  rcases schemeMatrix_eq_diagOrOff T i with ⟨a₁, b₁, c₁, d₁, hi | hi⟩ <;>
    rcases schemeMatrix_eq_diagOrOff T j with ⟨a₂, b₂, c₂, d₂, hj | hj⟩ <;> rw [hi, hj]
  · obtain ⟨a₃, b₃, c₃, d₃, h1, h2⟩ := blockComb_mul_comm_swap h a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
    rw [diagBlock, diagBlock, twoLayerBlock_mul]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    change diagBlock (blockComb T a₁ b₁ c₁ d₁ * blockComb T a₂ b₂ c₂ d₂)
      (blockComb T a₁ b₁ d₁ c₁ * blockComb T a₂ b₂ d₂ c₂) ∈ _
    rw [h1, h2]; exact diagBlock_mem_span h.isTournament a₃ b₃ c₃ d₃
  · obtain ⟨a₃, b₃, c₃, d₃, h1, h2⟩ := blockComb_mul_comm_swap h a₁ b₁ c₁ d₁ a₂ b₂ d₂ c₂
    rw [diagBlock, offBlock, twoLayerBlock_mul]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    change offBlock (blockComb T a₁ b₁ c₁ d₁ * blockComb T a₂ b₂ d₂ c₂)
      (blockComb T a₁ b₁ d₁ c₁ * blockComb T a₂ b₂ c₂ d₂) ∈ _
    rw [h1, h2]; exact offBlock_mem_span h.isTournament a₃ b₃ d₃ c₃
  · obtain ⟨a₃, b₃, c₃, d₃, h1, h2⟩ := blockComb_mul_comm_swap h a₁ b₁ d₁ c₁ a₂ b₂ d₂ c₂
    rw [offBlock, diagBlock, twoLayerBlock_mul]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    change offBlock (blockComb T a₁ b₁ d₁ c₁ * blockComb T a₂ b₂ d₂ c₂)
      (blockComb T a₁ b₁ c₁ d₁ * blockComb T a₂ b₂ c₂ d₂) ∈ _
    rw [h1, h2]; exact offBlock_mem_span h.isTournament a₃ b₃ d₃ c₃
  · obtain ⟨a₃, b₃, c₃, d₃, h1, h2⟩ := blockComb_mul_comm_swap h a₁ b₁ d₁ c₁ a₂ b₂ c₂ d₂
    rw [offBlock, offBlock, twoLayerBlock_mul]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    change diagBlock (blockComb T a₁ b₁ d₁ c₁ * blockComb T a₂ b₂ c₂ d₂)
      (blockComb T a₁ b₁ c₁ d₁ * blockComb T a₂ b₂ d₂ c₂) ∈ _
    rw [h1, h2]; exact diagBlock_mem_span h.isTournament a₃ b₃ c₃ d₃

/-- Product identity `R₁ * R₄ = R₂` for the six-class scheme basis matrices. -/
theorem schemeMatrix_one_mul_four {V : Type*} (T : Digraph V) (R : Type*)
    [Fintype V] [Semiring R] [DecidableEq V] :
    schemeMatrix T R 1 * schemeMatrix T R 4 = schemeMatrix T R 2 := by
  rw [schemeMatrix_one, schemeMatrix_four, schemeMatrix_two, twoLayerBlock_mul]; simp

/-- Product identity `R₄ * R₁ = R₃` for the six-class scheme basis matrices. -/
theorem schemeMatrix_four_mul_one {V : Type*} (T : Digraph V) (R : Type*)
    [Fintype V] [Semiring R] [DecidableEq V] :
    schemeMatrix T R 4 * schemeMatrix T R 1 = schemeMatrix T R 3 := by
  rw [schemeMatrix_four, schemeMatrix_one, schemeMatrix_three, twoLayerBlock_mul]; simp

/-- Product identity `R₂ * R₄ = q • R₂ + (q + 1) • R₃` for a doubly regular tournament `T` with
parameter `q`. -/
theorem schemeMatrix_two_mul_four {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} {q : ℕ} (h : T.IsDoublyRegularTournament q) (R : Type*) [CommRing R] :
    schemeMatrix T R 2 * schemeMatrix T R 4 =
      (q : R) • schemeMatrix T R 2 + ((q + 1 : ℕ) : R) • schemeMatrix T R 3 := by
  have hBt2 : (T.adjMatrix R)ᵀ * (T.adjMatrix R)ᵀ =
      (q : R) • (T.adjMatrix R)ᵀ + ((q + 1 : ℕ) : R) • T.adjMatrix R := by
    have ht := congrArg Matrix.transpose (h.adjMatrix_sq R)
    simpa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul] using ht
  rw [schemeMatrix_two, schemeMatrix_four, schemeMatrix_three, twoLayerBlock_mul]
  simp only [mul_zero, zero_mul, add_zero, zero_add, h.adjMatrix_sq R, hBt2]
  apply twoLayerBlock_ext <;> simp

/-- **Proposition `prop:rank` (association scheme)**: for any doubly regular tournament `T` with
parameter `q`, the six matrices `schemeMatrix T ℂ` form a rank-six association scheme with
diagonal index `0`. -/
theorem isAssociationScheme_schemeMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} {q : ℕ} (h : T.IsDoublyRegularTournament q) :
    IsAssociationScheme (0 : Fin 6) (schemeMatrix T ℂ) := by
  rw [isAssociationScheme_iff_isCoherentConfig]
  refine ⟨⟨?_, ?_, ⟨{0}, ?_⟩, sum_schemeMatrix_eq_allOnes h.isTournament ℂ, ?_, ?_⟩,
    schemeMatrix_zero_eq_one T ℂ⟩
  · intro i; have hB : IsZeroOneMatrix (T.adjMatrix ℂ) := isZeroOneMatrix_adjMatrix T ℂ
    fin_cases i <;> dsimp <;> rw [isZeroOneMatrix_twoLayerBlock]
    · exact ⟨.one, .zero, .zero, .one⟩
    · exact ⟨.zero, .one, .one, .zero⟩
    · exact ⟨.zero, hB.transpose, hB, .zero⟩
    · exact ⟨.zero, hB, hB.transpose, .zero⟩
    · exact ⟨hB, .zero, .zero, hB.transpose⟩
    · exact ⟨hB.transpose, .zero, .zero, hB⟩
  · intro i; obtain ⟨x₀⟩ := h.nonempty
    obtain ⟨y₀, hadj⟩ := T.outDegree_pos_iff.mp (by rw [h.outDegree_eq x₀]; omega)
    have hB : T.adjMatrix ℂ x₀ y₀ = 1 := Digraph.adjMatrix_apply_of_adj hadj
    fin_cases i <;> intro hzero
    · simpa using congr_fun (congr_fun hzero (x₀, 0)) (x₀, 0)
    · simpa using congr_fun (congr_fun hzero (x₀, 0)) (x₀, 1)
    · simpa [hB] using congr_fun (congr_fun hzero (x₀, 1)) (y₀, 0)
    · simpa [hB] using congr_fun (congr_fun hzero (x₀, 0)) (y₀, 1)
    · simpa [hB] using congr_fun (congr_fun hzero (x₀, 0)) (y₀, 0)
    · simpa [hB] using congr_fun (congr_fun hzero (x₀, 1)) (y₀, 1)
  · rw [Finset.sum_singleton, schemeMatrix_zero_eq_one]
  · intro i; fin_cases i
    · exact ⟨0, schemeMatrix_transpose_0 T ℂ⟩
    · exact ⟨1, schemeMatrix_transpose_1 T ℂ⟩
    · exact ⟨2, schemeMatrix_transpose_2 T ℂ⟩
    · exact ⟨3, schemeMatrix_transpose_3 T ℂ⟩
    · exact ⟨5, schemeMatrix_transpose_4 T ℂ⟩
    · exact ⟨4, schemeMatrix_transpose_5 T ℂ⟩
  · intro i j
    have hmem := schemeMatrix_mul_mem_span h i j
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨p, hp⟩ := hmem
    exact ⟨p, hp.symm⟩

/-- **Proposition `prop:rank` (noncommutativity)**: the rank-six association scheme
`schemeMatrix T ℂ` of a doubly regular tournament `T` is noncommutative, since
`R₁ * R₄ = R₂ ≠ R₃ = R₄ * R₁`. -/
theorem not_isCommAssociationScheme_schemeMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} {q : ℕ} (h : T.IsDoublyRegularTournament q) :
    ¬ IsCommAssociationScheme (0 : Fin 6) (schemeMatrix T ℂ) := by
  intro hcomm
  have h14 := hcomm.mul_comm 1 4
  rw [schemeMatrix_one_mul_four, schemeMatrix_four_mul_one] at h14
  obtain ⟨x₀⟩ := h.nonempty
  obtain ⟨y₀, hadj⟩ := T.outDegree_pos_iff.mp (by rw [h.outDegree_eq x₀]; omega)
  have heval := congr_fun (congr_fun h14 (x₀, 1)) (y₀, 0)
  simp only [schemeMatrix_two, schemeMatrix_three, twoLayerBlock_apply_one_zero,
    Matrix.transpose_apply] at heval
  rw [Digraph.adjMatrix_apply_of_adj hadj,
    Digraph.adjMatrix_apply_of_not_adj (h.isOriented.not_adj_symm hadj)] at heval
  exact one_ne_zero heval

end RankSixScheme

/-! ### 3. Weisfeiler--Leman Closure and Rank (Theorem `thm:wl`) -/

section WLClosure

/-- For an oriented digraph `T`, the entrywise Hadamard product `B ∘ Bᵀ` vanishes. -/
theorem hadamard_adjMatrix_transpose_eq_zero {V : Type*} {T : Digraph V} (h : T.IsOriented)
    (R : Type*) [MulZeroClass R] [One R] :
    Matrix.hadamard (T.adjMatrix R) (T.adjMatrix R)ᵀ = 0 := by
  ext x y; simp only [Matrix.hadamard_apply, Matrix.transpose_apply, Matrix.zero_apply]
  by_cases hadj : T.Adj x y
  · rw [Digraph.adjMatrix_apply_of_not_adj (h.not_adj_symm hadj), mul_zero]
  · rw [Digraph.adjMatrix_apply_of_not_adj hadj, zero_mul]

/-- For an oriented digraph `T`, the entrywise Hadamard product `Bᵀ ∘ B` vanishes. -/
theorem hadamard_transpose_adjMatrix_eq_zero {V : Type*} {T : Digraph V} (h : T.IsOriented)
    (R : Type*) [MulZeroClass R] [One R] :
    Matrix.hadamard (T.adjMatrix R)ᵀ (T.adjMatrix R) = 0 := by
  ext x y; simp only [Matrix.hadamard_apply, Matrix.transpose_apply, Matrix.zero_apply]
  by_cases hadj : T.Adj x y
  · rw [Digraph.adjMatrix_apply_of_not_adj (h.not_adj_symm hadj), zero_mul]
  · rw [Digraph.adjMatrix_apply_of_not_adj hadj, mul_zero]

/-- For any digraph `T`, the entrywise Hadamard product `B ∘ B` equals `B`. -/
theorem hadamard_adjMatrix_self {V : Type*} (T : Digraph V) (R : Type*) [MulZeroOneClass R] :
    Matrix.hadamard (T.adjMatrix R) (T.adjMatrix R) = T.adjMatrix R := by
  ext x y; simp only [Matrix.hadamard_apply]
  exact (isZeroOneMatrix_adjMatrix T R).mul_self_entry x y

/-- For any oriented digraph `T`, `A ∘ Aᵀ = R₂` where `A = (paperDoublingDigraph T).adjMatrix R`.
-/
theorem hadamard_paperDoublingDigraph_adjMatrix_transpose {V : Type*} {T : Digraph V}
    (h : T.IsOriented) (R : Type*) [MulZeroOneClass R] [DecidableEq V] :
    Matrix.hadamard ((paperDoublingDigraph T).adjMatrix R)
        ((paperDoublingDigraph T).adjMatrix R)ᵀ = schemeMatrix T R 2 := by
  have hBt : Matrix.hadamard (T.adjMatrix R)ᵀ (T.adjMatrix R)ᵀ = (T.adjMatrix R)ᵀ := by
    ext x y; simp only [Matrix.hadamard_apply]
    exact (isZeroOneMatrix_adjMatrix T R).transpose.mul_self_entry x y
  rw [adjMatrix_paperDoublingDigraph_eq, twoLayerBlock_transpose, Matrix.transpose_transpose,
    twoLayerBlock_hadamard, hadamard_adjMatrix_transpose_eq_zero h R,
    hadamard_transpose_adjMatrix_eq_zero h R, hadamard_adjMatrix_self T R, hBt, schemeMatrix_two]

/-- **Theorem `thm:wl` (coherent closure equality)**: for every doubly regular tournament `T`, the
coherent closure of `{(paperDoublingDigraph T).adjMatrix ℂ}` equals the Bose--Mesner coherent
algebra of `schemeMatrix T ℂ`. -/
theorem coherentClosure_paperDoublingDigraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} {q : ℕ} (h : T.IsDoublyRegularTournament q) :
    coherentClosure {(paperDoublingDigraph T).adjMatrix ℂ} =
      (isAssociationScheme_schemeMatrix h).boseMesnerCoherentAlgebra := by
  refine le_antisymm ?_ ?_
  · rw [coherentClosure_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      (isAssociationScheme_schemeMatrix h).mem_boseMesnerCoherentAlgebra_iff,
      ← schemeMatrix_two_add_four T ℂ]
    exact Submodule.add_mem _
      ((isAssociationScheme_schemeMatrix h).apply_mem_boseMesnerSubmodule 2)
      ((isAssociationScheme_schemeMatrix h).apply_mem_boseMesnerSubmodule 4)
  · rw [CoherentAlgebra.le_iff]; intro M hM
    rw [(isAssociationScheme_schemeMatrix h).mem_boseMesnerCoherentAlgebra_iff,
      (isAssociationScheme_schemeMatrix h).mem_boseMesnerSubmodule_iff] at hM
    obtain ⟨c, rfl⟩ := hM
    let W := coherentClosure {(paperDoublingDigraph T).adjMatrix ℂ}
    change ∑ i : Fin 6, c i • schemeMatrix T ℂ i ∈ W
    refine Submodule.sum_mem W.toSubmodule fun i _ ↦ W.smul_mem (c i) ?_
    have hA : (paperDoublingDigraph T).adjMatrix ℂ ∈ W := subset_coherentClosure _ rfl
    have hAt : ((paperDoublingDigraph T).adjMatrix ℂ)ᵀ ∈ W := W.transpose_mem hA
    have hR0 : schemeMatrix T ℂ 0 ∈ W := schemeMatrix_zero_eq_one T ℂ ▸ W.one_mem
    have hR2 : schemeMatrix T ℂ 2 ∈ W :=
      hadamard_paperDoublingDigraph_adjMatrix_transpose h.isOriented ℂ ▸ W.hadamard_mem hA hAt
    have hR4 : schemeMatrix T ℂ 4 ∈ W :=
      eq_sub_of_add_eq' (schemeMatrix_two_add_four T ℂ) ▸ W.sub_mem hA hR2
    have hR5 : schemeMatrix T ℂ 5 ∈ W := schemeMatrix_transpose_4 T ℂ ▸ W.transpose_mem hR4
    have hR3 : schemeMatrix T ℂ 3 ∈ W := by
      have hne : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
      have hsub : schemeMatrix T ℂ 2 * schemeMatrix T ℂ 4 - (q : ℂ) • schemeMatrix T ℂ 2 =
          ((q + 1 : ℕ) : ℂ) • schemeMatrix T ℂ 3 :=
        (eq_sub_of_add_eq' (schemeMatrix_two_mul_four h ℂ).symm).symm
      have heq : schemeMatrix T ℂ 3 = (((q + 1 : ℕ) : ℂ)⁻¹) •
          (schemeMatrix T ℂ 2 * schemeMatrix T ℂ 4 - (q : ℂ) • schemeMatrix T ℂ 2) := by
        rw [hsub, smul_smul, inv_mul_cancel₀ hne, one_smul]
      exact heq ▸ W.smul_mem _ (W.sub_mem (W.mul_mem hR2 hR4) (W.smul_mem _ hR2))
    have hR1 : schemeMatrix T ℂ 1 ∈ W := by
      have hsum := sum_schemeMatrix_eq_allOnes h.isTournament ℂ
      rw [Fin.sum_univ_six] at hsum
      have heq : schemeMatrix T ℂ 1 =
          allOnes (V × Fin 2) ℂ - schemeMatrix T ℂ 0 - schemeMatrix T ℂ 2 -
            schemeMatrix T ℂ 3 - schemeMatrix T ℂ 4 - schemeMatrix T ℂ 5 := by
        ext p q'
        have hpq := congr_fun (congr_fun hsum p) q'
        simp only [Matrix.add_apply, Matrix.sub_apply] at hpq ⊢
        rw [← hpq]; ring
      exact heq ▸ W.sub_mem (W.sub_mem (W.sub_mem (W.sub_mem (W.sub_mem W.allOnes_mem hR0)
        hR2) hR3) hR4) hR5
    fin_cases i <;> assumption

/-- **Theorem `thm:wl` (Weisfeiler--Leman rank)**: for every doubly regular tournament `T`, the
Weisfeiler--Leman rank of `paperDoublingDigraph T` equals `6`. -/
theorem wlRank_paperDoublingDigraph_eq_six {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} {q : ℕ} (h : T.IsDoublyRegularTournament q) :
    (paperDoublingDigraph T).wlRank = 6 := by
  rw [Digraph.wlRank_def, coherentClosure_paperDoublingDigraph_eq h,
    IsAssociationScheme.boseMesnerCoherentAlgebra_def,
    CoherentAlgebra.finrank_ofIsCoherentConfig
      (isAssociationScheme_schemeMatrix h).isCoherentConfig,
    Fintype.card_fin]

end WLClosure

end Papers.arxiv_2609_25282
