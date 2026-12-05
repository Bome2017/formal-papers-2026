module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, "On the Tension Between
   Full-Rankness and Self-Reducibility for Set-Multilinear Polynomials", lipics-mfcs-2026-69, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2026.69. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.RelativeRank
public import CslibFrontier.Computability.Circuit.Arithmetic.Word
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set-Multilinear Polynomials, Relative Rank, and S-Decompositions

This module formalizes the core definitions and foundational properties from Sections 1.3 and 2:

* **Definition 2** (`HasSDecomposition`, `minSDecompWidth`): `S`-decompositions of width `w` and
  minimum `S`-decomposition width for set-multilinear polynomials.
* **Definition 7** (`wordSum`, `IsBalancedWord`, `IsUniformWord`, `signWordOfSubset`,
  `balancedUniformWords`): words, positive/negative blocks (reusing
  `Cslib.Circuits.Arithmetic.wordPos` and `wordNeg`), sub-word sums, and balanced `{+k, -k}`-words.
* **Definition 8** (`coeffMatrix`, `relrk`): coefficient matrix and relative rank directly via
  `Cslib.Circuits.Arithmetic.relMatrix` and `relRank`.
* **Definition 9** (`IsFullRank`, `IsApproxFullRank`): exact and approximate full-rankness.
* **Claim 10** (`card_blockChoice_uniform`, `relrk_le_imbalance`, `relrk_add_le`, `relrk_prod`):
  monomial counting on uniform blocks, imbalance, sub-additivity, and exact multiplicativity
  (including exact equality `(A ⊗ₖ B).rank = A.rank * B.rank` over any field).
* **Proposition 11** (`minSDecompWidth_eq_rank_relMatrix`, `minSDecompWidth_eq_rank_coeffMatrix`):
  minimum `S`-decomposition width equals the rank of the bipartite flattening `M_{u_S^+}(g)`.
-/

public section

open scoped Kronecker Matrix
open MvPolynomial Cslib.Circuits.Arithmetic

namespace Papers.lipics_mfcs_2026_69

/-! ### Exact rank of Kronecker products and relative-rank multiplicativity -/

section KroneckerRank

variable {K : Type*} [Field K] {l m n p : Type*}

/-- **Exact rank of a Kronecker product** over a field: `(A ⊗ₖ B).rank = A.rank * B.rank`. -/
public theorem rank_kronecker [Finite l] [Fintype m] [Finite n] [Fintype p]
    (A : Matrix l m K) (B : Matrix n p K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  have := Fintype.ofFinite l
  have := Fintype.ofFinite n
  refine le_antisymm (Matrix.rank_kronecker_le A B) ?_
  obtain ⟨CA, DA, hA⟩ := A.exists_eq_mul_rank
  obtain ⟨CB, DB, hB⟩ := B.exists_eq_mul_rank
  have hDA : DA.rank = Fintype.card (Fin A.rank) :=
    le_antisymm DA.rank_le_card_height <| by
      calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
        _ = (CA * DA).rank := congrArg Matrix.rank hA
        _ ≤ DA.rank := Matrix.rank_mul_le_right CA DA
  have hCA : CAᵀ.rank = Fintype.card (Fin A.rank) := by
    rw [Matrix.rank_transpose]
    refine le_antisymm CA.rank_le_card_width ?_
    calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
      _ = (CA * DA).rank := congrArg Matrix.rank hA
      _ ≤ CA.rank := Matrix.rank_mul_le_left CA DA
  have hDB : DB.rank = Fintype.card (Fin B.rank) :=
    le_antisymm DB.rank_le_card_height <| by
      calc Fintype.card (Fin B.rank) = B.rank := Fintype.card_fin B.rank
        _ = (CB * DB).rank := congrArg Matrix.rank hB
        _ ≤ DB.rank := Matrix.rank_mul_le_right CB DB
  have hCB : CBᵀ.rank = Fintype.card (Fin B.rank) := by
    rw [Matrix.rank_transpose]
    refine le_antisymm CB.rank_le_card_width ?_
    calc Fintype.card (Fin B.rank) = B.rank := Fintype.card_fin B.rank
      _ = (CB * DB).rank := congrArg Matrix.rank hB
      _ ≤ CB.rank := Matrix.rank_mul_le_left CB DB
  obtain ⟨DA', hDA'⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hDA
  obtain ⟨EA, hEA⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hCA
  obtain ⟨DB', hDB'⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hDB
  obtain ⟨EB, hEB⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hCB
  have hEA' : EAᵀ * CA = 1 := by
    rw [← Matrix.transpose_transpose CA, ← Matrix.transpose_mul, hEA, Matrix.transpose_one]
  have hEB' : EBᵀ * CB = 1 := by
    rw [← Matrix.transpose_transpose CB, ← Matrix.transpose_mul, hEB, Matrix.transpose_one]
  have hA1 : EAᵀ * A * DA' = 1 := by
    calc EAᵀ * A * DA' = EAᵀ * (CA * DA) * DA' := congrArg (fun M => EAᵀ * M * DA') hA
      _ = (EAᵀ * CA) * (DA * DA') := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hEA', hDA', Matrix.one_mul]
  have hB1 : EBᵀ * B * DB' = 1 := by
    calc EBᵀ * B * DB' = EBᵀ * (CB * DB) * DB' := congrArg (fun M => EBᵀ * M * DB') hB
      _ = (EBᵀ * CB) * (DB * DB') := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hEB', hDB', Matrix.one_mul]
  have hone : (EAᵀ ⊗ₖ EBᵀ) * (A ⊗ₖ B) * (DA' ⊗ₖ DB') =
      (1 : Matrix (Fin A.rank × Fin B.rank) (Fin A.rank × Fin B.rank) K) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA1, hB1,
      Matrix.one_kronecker_one]
  calc A.rank * B.rank = Fintype.card (Fin A.rank × Fin B.rank) := by simp
    _ = (1 : Matrix (Fin A.rank × Fin B.rank) (Fin A.rank × Fin B.rank) K).rank := by
        rw [Matrix.rank_one]
    _ = ((EAᵀ ⊗ₖ EBᵀ) * (A ⊗ₖ B) * (DA' ⊗ₖ DB')).rank := by rw [hone]
    _ ≤ ((EAᵀ ⊗ₖ EBᵀ) * (A ⊗ₖ B)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (A ⊗ₖ B).rank := Matrix.rank_mul_le_right _ _

/-- Splitting a `BlockChoice` on `A ⊆ S ∪ T` (with `S`, `T` disjoint) into choices on `A ∩ S` and
`A ∩ T` is a bijection. -/
private def blockChoiceSplitEquiv {σ : Type*} {d : ℕ} (blk : σ → Fin d)
    {A S T : Finset (Fin d)} (hST : Disjoint S T) (hA : A ⊆ S ∪ T) :
    BlockChoice blk A ≃ BlockChoice blk (A ∩ S) × BlockChoice blk (A ∩ T) where
  toFun r :=
    (BlockChoice.restrict Finset.inter_subset_left r,
      BlockChoice.restrict Finset.inter_subset_left r)
  invFun p i :=
    if hS : (i : Fin d) ∈ S then p.1 ⟨i, Finset.mem_inter.mpr ⟨i.2, hS⟩⟩
    else p.2 ⟨i, Finset.mem_inter.mpr ⟨i.2, (Finset.mem_union.mp (hA i.2)).resolve_left hS⟩⟩
  left_inv r := by
    funext i
    by_cases hS : (i : Fin d) ∈ S <;> simp [hS, BlockChoice.restrict]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    ext i
    · have hS : (i : Fin d) ∈ S := (Finset.mem_inter.mp i.2).2
      simp [hS, BlockChoice.restrict]
    · have hT : (i : Fin d) ∈ T := (Finset.mem_inter.mp i.2).2
      have hS : (i : Fin d) ∉ S := Finset.disjoint_right.mp hST hT
      simp [hS, BlockChoice.restrict]

/-- **Exact rank multiplicativity** for relative-rank matrices of products on disjoint blocks. -/
public theorem rank_relMatrix_mul {σ : Type*} [Fintype σ] {d : ℕ} {blk : σ → Fin d}
    {A B S T : Finset (Fin d)} {f g : MvPolynomial σ K}
    (hf : IsSetMultilinear blk S f) (hg : IsSetMultilinear blk T g) (hST : Disjoint S T)
    (hA : A ⊆ S ∪ T) (hB : B ⊆ S ∪ T) :
    (relMatrix blk A B (f * g)).rank =
      (relMatrix blk (A ∩ S) (B ∩ S) f).rank * (relMatrix blk (A ∩ T) (B ∩ T) g).rank := by
  classical
  have hmat : relMatrix blk A B (f * g) =
      (relMatrix blk (A ∩ S) (B ∩ S) f ⊗ₖ relMatrix blk (A ∩ T) (B ∩ T) g).submatrix
        (blockChoiceSplitEquiv blk hST hA) (blockChoiceSplitEquiv blk hST hB) :=
    relMatrix_mul hf hg hST hA hB
  rw [hmat, Matrix.rank_submatrix, rank_kronecker]

/-- **Exact multiplicativity of relative rank (binary case)**: for set-multilinear factors on
disjoint block sets covering `A` and `B`, `relRank` is strictly multiplicative. -/
public theorem relRank_mul {σ : Type*} [Fintype σ] {d : ℕ} {blk : σ → Fin d}
    {A B S T : Finset (Fin d)} {f g : MvPolynomial σ K}
    (hf : IsSetMultilinear blk S f) (hg : IsSetMultilinear blk T g) (hST : Disjoint S T)
    (hA : A ⊆ S ∪ T) (hB : B ⊆ S ∪ T) :
    relRank blk A B (f * g) =
      relRank blk (A ∩ S) (B ∩ S) f * relRank blk (A ∩ T) (B ∩ T) g := by
  rw [relRank, relRank, relRank, div_mul_div_comm, ← Real.sqrt_mul (Nat.cast_nonneg _),
    rank_relMatrix_mul hf hg hST hA hB, Nat.cast_mul]
  congr 2
  rw [card_blockChoice_inter_mul blk hST hA, card_blockChoice_inter_mul blk hST hB]
  push_cast
  ring

/-- **Exact multiplicativity of relative rank (finite product)**: Claim 10(3) in general form. -/
public theorem relRank_prod {σ : Type*} [Fintype σ] {d : ℕ} {blk : σ → Fin d}
    {A B : Finset (Fin d)} {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ K}
    {T : ι → Finset (Fin d)} (hT : (s : Set ι).PairwiseDisjoint T)
    (hf : ∀ i ∈ s, IsSetMultilinear blk (T i) (f i)) (hA : A ⊆ s.biUnion T)
    (hB : B ⊆ s.biUnion T) :
    relRank blk A B (∏ i ∈ s, f i) = ∏ i ∈ s, relRank blk (A ∩ T i) (B ∩ T i) (f i) := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.subset_empty] at hA hB
    subst hA; subst hB
    have hcard : Fintype.card (BlockChoice blk (∅ : Finset (Fin d))) = 1 := by
      rw [card_blockChoice, Finset.prod_empty]
    have h1 : (relMatrix blk ∅ ∅ (1 : MvPolynomial σ K)) = 1 := by
      ext r c
      have hrc : r = c := funext fun i => absurd i.2 (Finset.notMem_empty _)
      subst hrc
      simp [relMatrix, blockMonomial]
    rw [Finset.prod_empty, Finset.prod_empty, relRank, h1, Matrix.rank_one, hcard]
    simp
  | insert a s ha ih =>
    have hT' : (s : Set ι).PairwiseDisjoint T :=
      hT.subset (Finset.coe_subset.2 (Finset.subset_insert a s))
    have hf' : ∀ i ∈ s, IsSetMultilinear blk (T i) (f i) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hdisj : Disjoint (T a) (s.biUnion T) := by
      refine (Finset.disjoint_biUnion_right _ _ _).2 fun i hi => hT
        (Finset.mem_coe.2 (Finset.mem_insert_self a s))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi)) ?_
      rintro rfl
      exact ha hi
    rw [Finset.biUnion_insert] at hA hB
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      relRank_mul (hf a (Finset.mem_insert_self a s)) (IsSetMultilinear.prod s hT' hf')
        hdisj hA hB,
      ih hT' hf' Finset.inter_subset_right Finset.inter_subset_right]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hsub : T i ⊆ s.biUnion T := Finset.subset_biUnion_of_mem T hi
    rw [Finset.inter_assoc, Finset.inter_eq_right.2 hsub, Finset.inter_assoc,
      Finset.inter_eq_right.2 hsub]

end KroneckerRank

/-! ### Definition 7: Words, sub-word sums, and balanced `{+k, -k}`-words -/

section Words

variable {d : ℕ}

/-- The sum `w_S := ∑_{i ∈ S} w_i` of a word `w` over a subset `S ⊆ [d]` (Definition 7). -/
@[expose] public def wordSum (w : Fin d → ℤ) (S : Finset (Fin d)) : ℤ :=
  ∑ i ∈ S, w i

/-- A word `w : Fin d → ℤ` is **balanced** if its total imbalance `w_{[d]} = 0` (Definition 7). -/
@[expose] public def IsBalancedWord (w : Fin d → ℤ) : Prop :=
  wordSum w Finset.univ = 0

/-- A word `w : Fin d → ℤ` is **`k`-uniform** if every coordinate lies in `{+k, -k}`. -/
@[expose] public def IsUniformWord (k : ℕ) (w : Fin d → ℤ) : Prop :=
  ∀ i : Fin d, w i = (k : ℤ) ∨ w i = -(k : ℤ)

/-- The `{+k, -k}`-word `u_S^+` assigning `+k` to `i ∈ S` and `-k` to `i ∉ S`. -/
@[expose] public def signWordOfSubset (k : ℕ) (S : Finset (Fin d)) : Fin d → ℤ :=
  fun i => if i ∈ S then (k : ℤ) else -(k : ℤ)

/-- The finite set of all balanced `{+k, -k}`-words of length `d`. -/
@[expose] public noncomputable def balancedUniformWords (d k : ℕ) : Finset (Fin d → ℤ) :=
  by
    classical
    exact if Even d then
      (Finset.univ.powersetCard (d / 2)).image (signWordOfSubset k)
    else ∅

theorem signWordOfSubset_isUniform (k : ℕ) (S : Finset (Fin d)) :
    IsUniformWord k (signWordOfSubset k S) := fun i => by
  unfold signWordOfSubset
  split_ifs <;> simp

theorem wordPos_signWordOfSubset {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin d)) :
    wordPos (signWordOfSubset k S) = S := by
  ext i
  simp only [mem_wordBlocks, signWordOfSubset]
  by_cases h : i ∈ S
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => by omega⟩
  · rw [ite_eq_right h]
    exact ⟨fun h0 => by omega, fun hi => absurd hi h⟩

theorem wordNeg_signWordOfSubset {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin d)) :
    wordNeg (signWordOfSubset k S) = Sᶜ := by
  rw [← compl_wordPos, wordPos_signWordOfSubset hk]

theorem signWordOfSubset_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (signWordOfSubset (d := d) k) := by
  intro S T h
  have := congrArg wordPos h
  rwa [wordPos_signWordOfSubset hk, wordPos_signWordOfSubset hk] at this

theorem signWordOfSubset_wordPos {k : ℕ} {w : Fin d → ℤ} (hw : IsUniformWord k w) :
    signWordOfSubset k (wordPos w) = w := by
  funext i
  simp only [signWordOfSubset, mem_wordBlocks]
  rcases hw i with hi | hi
  · rw [ite_eq_left (by omega), hi]
  · by_cases h0 : 0 ≤ w i
    · rw [ite_eq_left h0]; omega
    · rw [ite_eq_right h0, hi]

/-- For a `k`-uniform word `w` (`k ≥ 1`), the sub-word sum `w_S` equals
`k * (|P_w ∩ S| - |N_w ∩ S|) = k * (2 |P_w ∩ S| - |S|)`. -/
theorem wordSum_eq_mul_sub {k : ℕ} {w : Fin d → ℤ} (hk : 1 ≤ k) (hw : IsUniformWord k w)
    (S : Finset (Fin d)) :
    wordSum w S = (k : ℤ) * (((wordPos w ∩ S).card : ℤ) - ((wordNeg w ∩ S).card : ℤ)) := by
  classical
  have hpart : S = (wordPos w ∩ S) ∪ (wordNeg w ∩ S) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_inter, mem_wordBlocks]
    constructor
    · intro hi
      by_cases h0 : 0 ≤ w i
      · exact Or.inl ⟨h0, hi⟩
      · exact Or.inr ⟨not_le.mp h0, hi⟩
    · rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi
  have hdisj : Disjoint (wordPos w ∩ S) (wordNeg w ∩ S) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_inter, mem_wordBlocks] at h1 h2
    omega
  have hpos : ∑ i ∈ wordPos w ∩ S, w i = ((wordPos w ∩ S).card : ℤ) * (k : ℤ) := by
    calc ∑ i ∈ wordPos w ∩ S, w i
        = ∑ _i ∈ wordPos w ∩ S, (k : ℤ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have h0 : 0 ≤ w i := (mem_wordBlocks (w := w)).mp (Finset.mem_inter.mp hi).1
          rcases hw i with h | h <;> omega
      _ = ((wordPos w ∩ S).card : ℤ) * (k : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hneg : ∑ i ∈ wordNeg w ∩ S, w i = ((wordNeg w ∩ S).card : ℤ) * (-(k : ℤ)) := by
    calc ∑ i ∈ wordNeg w ∩ S, w i
        = ∑ _i ∈ wordNeg w ∩ S, (-(k : ℤ)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have h0 : w i < 0 := (mem_wordBlocks (w := w)).mp (Finset.mem_inter.mp hi).1
          rcases hw i with h | h <;> omega
      _ = ((wordNeg w ∩ S).card : ℤ) * (-(k : ℤ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  unfold wordSum
  conv_lhs => rw [hpart, Finset.sum_union hdisj]
  rw [hpos, hneg]
  ring

/-- Alternative form of `wordSum` in terms of `|P_w ∩ S|` and `|S|`:
`w_S = k * (2 |P_w ∩ S| - |S|)`. -/
theorem wordSum_eq_two_mul_inter_sub {k : ℕ} {w : Fin d → ℤ} (hk : 1 ≤ k)
    (hw : IsUniformWord k w) (S : Finset (Fin d)) :
    wordSum w S = (k : ℤ) * (2 * ((wordPos w ∩ S).card : ℤ) - (S.card : ℤ)) := by
  classical
  have hdisj : Disjoint (wordPos w ∩ S) (wordNeg w ∩ S) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_inter, mem_wordBlocks] at h1 h2
    omega
  have hpart : (wordPos w ∩ S) ∪ (wordNeg w ∩ S) = S := by
    ext i
    simp only [Finset.mem_union, Finset.mem_inter, mem_wordBlocks]
    constructor
    · rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi
    · intro hi
      by_cases h0 : 0 ≤ w i
      · exact Or.inl ⟨h0, hi⟩
      · exact Or.inr ⟨not_le.mp h0, hi⟩
  have hsum : (wordPos w ∩ S).card + (wordNeg w ∩ S).card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart]
  rw [wordSum_eq_mul_sub hk hw S]
  have hdiff : ((wordPos w ∩ S).card : ℤ) - ((wordNeg w ∩ S).card : ℤ) =
      2 * ((wordPos w ∩ S).card : ℤ) - (S.card : ℤ) := by omega
  rw [hdiff]

/-- A `k`-uniform word (`k ≥ 1`) is balanced iff `|P_w| = |N_w|`. -/
theorem isBalancedWord_iff_card_pos_eq_neg {k : ℕ} {w : Fin d → ℤ} (hk : 1 ≤ k)
    (hw : IsUniformWord k w) :
    IsBalancedWord w ↔ (wordPos w).card = (wordNeg w).card := by
  unfold IsBalancedWord
  rw [wordSum_eq_mul_sub hk hw Finset.univ]
  simp only [Finset.inter_univ]
  have hk0 : (k : ℤ) ≠ 0 := by omega
  rw [mul_eq_zero]
  constructor
  · intro h
    rcases h with h | h
    · exact absurd h hk0
    · omega
  · intro h
    right
    omega

/-- A `k`-uniform word (`k ≥ 1`) is balanced iff `d` is even and `|P_w| = d / 2`. -/
theorem isBalancedWord_iff_even_and_card_pos {k : ℕ} {w : Fin d → ℤ} (hk : 1 ≤ k)
    (hw : IsUniformWord k w) :
    IsBalancedWord w ↔ Even d ∧ (wordPos w).card = d / 2 := by
  rw [isBalancedWord_iff_card_pos_eq_neg hk hw]
  have htot : (wordPos w).card + (wordNeg w).card = d := by
    rw [← compl_wordPos, Finset.card_add_card_compl, Fintype.card_fin]
  constructor
  · intro h
    refine ⟨⟨(wordPos w).card, ?_⟩, ?_⟩ <;> omega
  · rintro ⟨⟨m, hm⟩, hc⟩
    omega

/-- For a balanced word `w`, `w_S + w_{Sᶜ} = 0`, so `|w_S| = |w_{Sᶜ}|`. -/
theorem wordSum_compl_of_balanced {w : Fin d → ℤ} (hw : IsBalancedWord w) (S : Finset (Fin d)) :
    wordSum w Sᶜ = -wordSum w S := by
  have hadd : wordSum w S + wordSum w Sᶜ = wordSum w Finset.univ := by
    unfold wordSum
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hw] at hadd
  omega

/-- Membership in `balancedUniformWords d k` characterizes balanced `k`-uniform words. -/
theorem mem_balancedUniformWords {k : ℕ} (hk : 1 ≤ k) {w : Fin d → ℤ} :
    w ∈ balancedUniformWords d k ↔ IsUniformWord k w ∧ IsBalancedWord w := by
  classical
  unfold balancedUniformWords
  split_ifs with heven
  · simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨S, hS, rfl⟩
      refine ⟨signWordOfSubset_isUniform k S, ?_⟩
      rw [isBalancedWord_iff_even_and_card_pos hk (signWordOfSubset_isUniform k S),
        wordPos_signWordOfSubset hk]
      exact ⟨heven, hS⟩
    · rintro ⟨hu, hb⟩
      rw [isBalancedWord_iff_even_and_card_pos hk hu] at hb
      exact ⟨wordPos w, hb.2, signWordOfSubset_wordPos hu⟩
  · simp only [Finset.notMem_empty, false_iff, not_and]
    intro hu hb
    exact heven ((isBalancedWord_iff_even_and_card_pos hk hu).mp hb).1

/-- There are `d.choose (d / 2)` balanced `{+k, -k}`-words when `d` is even and `k ≥ 1`. -/
theorem card_balancedUniformWords {k : ℕ} (hk : 1 ≤ k) (hd : Even d) :
    (balancedUniformWords d k).card = d.choose (d / 2) := by
  classical
  unfold balancedUniformWords
  rw [ite_eq_left hd, Finset.card_image_of_injective _ (signWordOfSubset_injective hk),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end Words

/-! ### Definition 8 & Definition 9: Coefficient matrix, relative rank, and full-rankness -/

section RelRankDefs

variable {σ K : Type*} {d : ℕ}

/-- The coefficient matrix `M_w(f)` of a polynomial `f` at a word `w` (Definition 8), directly
wrapping `Cslib.Circuits.Arithmetic.relMatrix`. -/
public noncomputable abbrev coeffMatrix [CommSemiring K] (blk : σ → Fin d)
    (w : Fin d → ℤ) (f : MvPolynomial σ K) :
    Matrix (BlockChoice blk (wordPos w)) (BlockChoice blk (wordNeg w)) K :=
  relMatrix blk (wordPos w) (wordNeg w) f

/-- The relative rank `relrk_w(f)` of a polynomial `f` at a word `w` (Definition 8), directly
wrapping `Cslib.Circuits.Arithmetic.relRank`. -/
public noncomputable abbrev relrk [Fintype σ] [Field K] (blk : σ → Fin d)
    (w : Fin d → ℤ) (f : MvPolynomial σ K) : ℝ :=
  relRank blk (wordPos w) (wordNeg w) f

/-- A polynomial `g` is **full-rank** (Definition 9) if `relrk_w(g) = 1` for every balanced
`{+k, -k}`-word `w`. -/
@[expose] public def IsFullRank [Fintype σ] [Field K] (blk : σ → Fin d) (k : ℕ)
    (g : MvPolynomial σ K) : Prop :=
  ∀ w ∈ balancedUniformWords d k, relrk blk w g = 1

/-- A polynomial `g` is **`(α, ρ)`-approximately full-rank** if at least a `ρ`-fraction of balanced
`{+k, -k}`-words satisfy `relrk_w(g) ≥ α`. -/
@[expose] public def IsApproxFullRank [Fintype σ] [Field K] (blk : σ → Fin d) (k : ℕ)
    (α ρ : ℝ) (g : MvPolynomial σ K) : Prop :=
  ρ * ((balancedUniformWords d k).card : ℝ) ≤
    (((balancedUniformWords d k).filter (fun w => α ≤ relrk blk w g)).card : ℝ)

/-- Characterization of `coeffMatrix` in terms of `relMatrix`. -/
public theorem coeffMatrix_eq_relMatrix [CommSemiring K] (blk : σ → Fin d) (w : Fin d → ℤ)
    (f : MvPolynomial σ K) :
    coeffMatrix blk w f = relMatrix blk (wordPos w) (wordNeg w) f := rfl

/-- Characterization of `relrk` in terms of `relRank`. -/
public theorem relrk_eq_relRank [Fintype σ] [Field K] (blk : σ → Fin d) (w : Fin d → ℤ)
    (f : MvPolynomial σ K) :
    relrk blk w f = relRank blk (wordPos w) (wordNeg w) f := rfl

/-- Characterization of `IsApproxFullRank` as a filter-cardinality inequality. -/
public theorem isApproxFullRank_iff [Fintype σ] [Field K] (blk : σ → Fin d) (k : ℕ)
    (α ρ : ℝ) (g : MvPolynomial σ K) :
    IsApproxFullRank blk k α ρ g ↔
      ρ * ((balancedUniformWords d k).card : ℝ) ≤
        (((balancedUniformWords d k).filter (fun w => α ≤ relrk blk w g)).card : ℝ) := Iff.rfl

end RelRankDefs

/-! ### Claim 10: Standard properties of relative rank -/

section Claim10

variable {σ K : Type*} [Fintype σ] [Field K] {d : ℕ}

/-- When every block has size `n`, there are `n ^ S.card` set-multilinear monomials on `S`. -/
public theorem card_blockChoice_uniform {blk : σ → Fin d} {n : ℕ}
    (hblk : ∀ i : Fin d, Fintype.card {x : σ // blk x = i} = n) (S : Finset (Fin d)) :
    Fintype.card (BlockChoice blk S) = n ^ S.card := by
  rw [card_blockChoice, Finset.prod_congr rfl fun i _ => hblk i, Finset.prod_const]

/-- **Claim 10(1) (Imbalance)** for a subset `S` of blocks, with uniform block size `n = 2 ^ k`:
`relRank blk (P_w ∩ S) (N_w ∩ S) f ≤ 2 ^ (-|w_S| / 2)`. -/
public theorem relRank_le_imbalance_subset {blk : σ → Fin d} {k : ℕ}
    (hk : 1 ≤ k) (hblk : ∀ i : Fin d, Fintype.card {x : σ // blk x = i} = 2 ^ k)
    {w : Fin d → ℤ} (hw : IsUniformWord k w) (S : Finset (Fin d)) (f : MvPolynomial σ K) :
    relRank blk (wordPos w ∩ S) (wordNeg w ∩ S) f ≤
      (2 : ℝ) ^ (-((wordSum w S).natAbs : ℝ) / 2) := by
  set a := (wordPos w ∩ S).card
  set b := (wordNeg w ∩ S).card
  have hsum : wordSum w S = (k : ℤ) * ((a : ℤ) - (b : ℤ)) := wordSum_eq_mul_sub hk hw S
  have habs : ((wordSum w S).natAbs : ℝ) = (k : ℝ) * (|(a : ℝ) - (b : ℝ)|) := by
    have h1 : ((wordSum w S).natAbs : ℝ) = |(wordSum w S : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [h1, hsum]
    push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  have hcardA : (Fintype.card (BlockChoice blk (wordPos w ∩ S)) : ℝ) =
      (2 : ℝ) ^ ((k * a : ℕ) : ℝ) := by
    rw [card_blockChoice_uniform hblk, ← pow_mul]
    norm_cast
  have hcardB : (Fintype.card (BlockChoice blk (wordNeg w ∩ S)) : ℝ) =
      (2 : ℝ) ^ ((k * b : ℕ) : ℝ) := by
    rw [card_blockChoice_uniform hblk, ← pow_mul]
    norm_cast
  by_cases hab : a ≤ b
  · refine (relRank_le_sqrt_rows_div_cols blk _ _ f).trans_eq ?_
    rw [hcardA, hcardB, ← Real.rpow_sub two_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]
    congr 1
    rw [habs, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hab))]
    push_cast
    ring
  · refine (relRank_le_sqrt_cols_div_rows blk _ _ f).trans_eq ?_
    rw [hcardA, hcardB, ← Real.rpow_sub two_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]
    congr 1
    have hba : b ≤ a := Nat.le_of_not_le hab
    rw [habs, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hba))]
    push_cast
    ring

/-- **Claim 10(1) (Imbalance)**: `relrk_w(f) ≤ 2 ^ (-|w_{[d]}| / 2)`. -/
public theorem relrk_le_imbalance {blk : σ → Fin d} {k : ℕ}
    (hk : 1 ≤ k) (hblk : ∀ i : Fin d, Fintype.card {x : σ // blk x = i} = 2 ^ k)
    {w : Fin d → ℤ} (hw : IsUniformWord k w) (f : MvPolynomial σ K) :
    relrk blk w f ≤ (2 : ℝ) ^ (-((wordSum w Finset.univ).natAbs : ℝ) / 2) := by
  simpa [relrk] using relRank_le_imbalance_subset hk hblk hw Finset.univ f

/-- **Claim 10(2) (Sub-additivity)**: `relrk_w(f + g) ≤ relrk_w(f) + relrk_w(g)`. -/
public theorem relrk_add_le (blk : σ → Fin d) (w : Fin d → ℤ) (f g : MvPolynomial σ K) :
    relrk blk w (f + g) ≤ relrk blk w f + relrk blk w g :=
  relRank_add_le blk (wordPos w) (wordNeg w) f g

/-- Sub-additivity of `relrk` over any finite sum. -/
public theorem relrk_sum_le (blk : σ → Fin d) (w : Fin d → ℤ) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ K) :
    relrk blk w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, relrk blk w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [relrk]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (relrk_add_le blk w (f a) (∑ i ∈ s, f i)).trans (add_le_add le_rfl ih)

/-- **Claim 10(3) (Multiplicativity)**: if `f = ∏ i ∈ s, f i` with `f i` set-multilinear on
pairwise disjoint `S i` partitioning `[d]`, then `relrk_w(f) = ∏ i ∈ s, relrk_{w|_{S_i}}(f i)`. -/
public theorem relrk_prod {blk : σ → Fin d} (w : Fin d → ℤ) {ι : Type*} (s : Finset ι)
    {f : ι → MvPolynomial σ K} {S : ι → Finset (Fin d)}
    (hS : (s : Set ι).PairwiseDisjoint S)
    (hf : ∀ i ∈ s, IsSetMultilinear blk (S i) (f i))
    (hcover : s.biUnion S = Finset.univ) :
    relrk blk w (∏ i ∈ s, f i) =
      ∏ i ∈ s, relRank blk (wordPos w ∩ S i) (wordNeg w ∩ S i) (f i) := by
  refine relRank_prod s hS hf ?_ ?_ <;> rw [hcover] <;> exact Finset.subset_univ _

end Claim10

/-! ### Definition 2 & Proposition 11: `S`-decompositions and bipartite flattening rank -/

section SDecomposition

variable {σ K : Type*} {d : ℕ}

/-- **Definition 2 (`S`-decomposition)**: `g` admits an `S`-decomposition of width `w` if
`g = ∑ j : Fin w, L j * R j` with `L j` set-multilinear on `S` and `R j` set-multilinear on `Sᶜ`.
-/
@[expose] public def HasSDecomposition [CommSemiring K] (blk : σ → Fin d) (S : Finset (Fin d))
    (g : MvPolynomial σ K) (w : ℕ) : Prop :=
  ∃ (L R : Fin w → MvPolynomial σ K),
    (∀ j, IsSetMultilinear blk S (L j)) ∧
    (∀ j, IsSetMultilinear blk Sᶜ (R j)) ∧
    g = ∑ j : Fin w, L j * R j

/-- The **minimum width** of an `S`-decomposition of `g` (Definition 2). -/
@[expose] public noncomputable def minSDecompWidth [CommSemiring K] (blk : σ → Fin d)
    (S : Finset (Fin d)) (g : MvPolynomial σ K) : ℕ :=
  sInf {w : ℕ | HasSDecomposition blk S g w}

/-- Swapping `S` and `Sᶜ` preserves `S`-decomposition width. -/
public theorem HasSDecomposition.compl [CommSemiring K] {blk : σ → Fin d} {S : Finset (Fin d)}
    {g : MvPolynomial σ K} {w : ℕ} (h : HasSDecomposition blk S g w) :
    HasSDecomposition blk Sᶜ g w := by
  rcases h with ⟨L, R, hL, hR, hg⟩
  refine ⟨R, L, hR, by simpa only [compl_compl] using hL, ?_⟩
  simpa only [mul_comm] using hg

/-- If `g` admits an `S`-decomposition of width `w`, then `rank (relMatrix blk S Sᶜ g) ≤ w`. -/
public theorem rank_relMatrix_le_of_hasSDecomposition [Fintype σ] [Field K]
    {blk : σ → Fin d} {S : Finset (Fin d)} {g : MvPolynomial σ K} {w : ℕ}
    (h : HasSDecomposition blk S g w) :
    (relMatrix blk S Sᶜ g).rank ≤ w := by
  classical
  rcases h with ⟨L, R, hL, hR, rfl⟩
  have hsum : relMatrix blk S Sᶜ (∑ j : Fin w, L j * R j) =
      ∑ j : Fin w, relMatrix blk S Sᶜ (L j * R j) := by
    ext r c
    simp [relMatrix]
  rw [hsum]
  have hrank_sum : ∀ (t : Finset (Fin w)),
      (∑ j ∈ t, relMatrix blk S Sᶜ (L j * R j)).rank ≤
        ∑ j ∈ t, (relMatrix blk S Sᶜ (L j * R j)).rank := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)
  refine (hrank_sum Finset.univ).trans ?_
  calc ∑ j : Fin w, (relMatrix blk S Sᶜ (L j * R j)).rank
      ≤ ∑ _j : Fin w, 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hdisj : Disjoint S Sᶜ := disjoint_compl_right
        have hcov : S ⊆ S ∪ Sᶜ := Finset.subset_union_left
        have hcov' : Sᶜ ⊆ S ∪ Sᶜ := Finset.subset_union_right
        have hmul := rank_relMatrix_mul (hL j) (hR j) hdisj hcov hcov'
        rw [hmul, Finset.inter_self, Finset.inter_self,
          Finset.disjoint_iff_inter_eq_empty.mp hdisj,
          Finset.disjoint_iff_inter_eq_empty.mp hdisj.symm]
        have h1 : (relMatrix blk S ∅ (L j)).rank ≤ 1 := by
          refine (Matrix.rank_le_card_width _).trans_eq ?_
          rw [card_blockChoice, Finset.prod_empty]
        have h2 : (relMatrix blk ∅ Sᶜ (R j)).rank ≤ 1 := by
          refine (Matrix.rank_le_card_height _).trans_eq ?_
          rw [card_blockChoice, Finset.prod_empty]
        exact Nat.mul_le_mul h1 h2
    _ = w := by simp

/-- Every set-multilinear polynomial `g` on `Finset.univ` admits an `S`-decomposition of width
equal to `rank (relMatrix blk S Sᶜ g)`. -/
public theorem hasSDecomposition_rank_relMatrix [Fintype σ] [Field K]
    {blk : σ → Fin d} (S : Finset (Fin d)) {g : MvPolynomial σ K}
    (hg : IsSetMultilinear blk Finset.univ g) :
    HasSDecomposition blk S g (relMatrix blk S Sᶜ g).rank := by
  classical
  set r := (relMatrix blk S Sᶜ g).rank
  obtain ⟨C, D, hCD⟩ := (relMatrix blk S Sᶜ g).exists_eq_mul_rank
  let L : Fin r → MvPolynomial σ K := fun j =>
    ∑ x : BlockChoice blk S, monomial (blockMonomial blk S x) (C x j)
  let R : Fin r → MvPolynomial σ K := fun j =>
    ∑ y : BlockChoice blk Sᶜ, monomial (blockMonomial blk Sᶜ y) (D j y)
  have hL : ∀ j, IsSetMultilinear blk S (L j) := by
    intro j
    refine IsSetMultilinear.sum Finset.univ fun x _ => ?_
    intro m hm
    rw [mem_support_iff, coeff_monomial] at hm
    have heq : blockMonomial blk S x = m := by
      by_contra hne
      exact hm (ite_eq_right hne)
    exact ⟨x, heq⟩
  have hR : ∀ j, IsSetMultilinear blk Sᶜ (R j) := by
    intro j
    refine IsSetMultilinear.sum Finset.univ fun y _ => ?_
    intro m hm
    rw [mem_support_iff, coeff_monomial] at hm
    have heq : blockMonomial blk Sᶜ y = m := by
      by_contra hne
      exact hm (ite_eq_right hne)
    exact ⟨y, heq⟩
  refine ⟨L, R, hL, hR, ?_⟩
  have hsum_sm : IsSetMultilinear blk Finset.univ (∑ j : Fin r, L j * R j) := by
    refine IsSetMultilinear.sum Finset.univ fun j _ => ?_
    have hmul := (hL j).mul (hR j) disjoint_compl_right
    rwa [Finset.union_compl] at hmul
  ext m
  by_cases hm : ∃ z : BlockChoice blk Finset.univ, blockMonomial blk Finset.univ z = m
  · obtain ⟨z, rfl⟩ := hm
    set x : BlockChoice blk S := BlockChoice.restrict (Finset.subset_univ S) z
    set y : BlockChoice blk Sᶜ := BlockChoice.restrict (Finset.subset_univ Sᶜ) z
    have hmono : blockMonomial blk Finset.univ z =
        blockMonomial blk S x + blockMonomial blk Sᶜ y := by
      ext v
      rw [Finsupp.add_apply, blockMonomial_restrict_apply, blockMonomial_restrict_apply]
      by_cases hv : blk v ∈ S
      · simp [hv]
      · simp [hv]
    rw [hmono, coeff_sum]
    have hLcoeff : ∀ j, (L j).coeff (blockMonomial blk S x) = C x j := by
      intro j
      simp only [L, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'
        exact ite_eq_right fun heq => hx' (blockMonomial_injective blk S heq)
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have hRcoeff : ∀ j, (R j).coeff (blockMonomial blk Sᶜ y) = D j y := by
      intro j
      simp only [R, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'
        exact ite_eq_right fun heq => hy' (blockMonomial_injective blk Sᶜ heq)
      · intro hy; exact absurd (Finset.mem_univ y) hy
    have hdisj : Disjoint S Sᶜ := disjoint_compl_right
    have hcov : S ⊆ S ∪ Sᶜ := Finset.subset_union_left
    have hcov' : Sᶜ ⊆ S ∪ Sᶜ := Finset.subset_union_right
    have hentry : g.coeff (blockMonomial blk S x + blockMonomial blk Sᶜ y) =
        ∑ j : Fin r, C x j * D j y := by
      have h1 := congrFun (congrFun hCD x) y
      rw [relMatrix_apply, Matrix.mul_apply] at h1
      exact h1
    rw [hentry]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprod := coeff_mul_blockMonomial (hL j) (hR j) hdisj hcov hcov' x y
    have hmul_c : (L j * R j).coeff (blockMonomial blk S x + blockMonomial blk Sᶜ y) =
        (L j).coeff (blockMonomial blk S x) * (R j).coeff (blockMonomial blk Sᶜ y) := by
      have h1 : blockMonomial blk (S ∩ S) (BlockChoice.restrict Finset.inter_subset_left x) =
          blockMonomial blk S x := by
        ext v
        rw [blockMonomial_restrict_apply]
        by_cases hv : blk v ∈ S <;> simp [hv, blockMonomial_apply_of_notMem]
      have h2 : blockMonomial blk (Sᶜ ∩ S)
          (BlockChoice.restrict Finset.inter_subset_left y) = 0 := by
        ext v
        rw [blockMonomial_restrict_apply]
        simp
      have h3 : blockMonomial blk (S ∩ Sᶜ)
          (BlockChoice.restrict Finset.inter_subset_left x) = 0 := by
        ext v
        rw [blockMonomial_restrict_apply]
        simp
      have h4 : blockMonomial blk (Sᶜ ∩ Sᶜ) (BlockChoice.restrict Finset.inter_subset_left y) =
          blockMonomial blk Sᶜ y := by
        ext v
        rw [blockMonomial_restrict_apply]
        by_cases hv : blk v ∈ Sᶜ <;> simp [hv, blockMonomial_apply_of_notMem]
      rw [hprod, h1, h2, h3, h4, add_zero, zero_add]
    rw [hmul_c, hLcoeff j, hRcoeff j]
  · have h1 : g.coeff m = 0 := by
      by_contra hne
      exact hm (hg m (mem_support_iff.mpr hne))
    have h2 : (∑ j : Fin r, L j * R j).coeff m = 0 := by
      by_contra hne
      exact hm (hsum_sm m (mem_support_iff.mpr hne))
    rw [h1, h2]

/-- **Proposition 11 (Width equals flattening rank)**: for any set-multilinear polynomial `g`,
the minimum width of an `S`-decomposition of `g` equals `rank (relMatrix blk S Sᶜ g)`. -/
public theorem minSDecompWidth_eq_rank_relMatrix [Fintype σ] [Field K]
    {blk : σ → Fin d} (S : Finset (Fin d)) {g : MvPolynomial σ K}
    (hg : IsSetMultilinear blk Finset.univ g) :
    minSDecompWidth blk S g = (relMatrix blk S Sᶜ g).rank := by
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le (hasSDecomposition_rank_relMatrix S hg)
  · exact le_csInf ⟨_, hasSDecomposition_rank_relMatrix S hg⟩
      fun w hw => rank_relMatrix_le_of_hasSDecomposition hw

/-- **Proposition 11** stated directly in terms of the coefficient matrix `M_{u_S^+}(g)` at the
word `u_S^+ = signWordOfSubset k S` (`k ≥ 1`). -/
public theorem minSDecompWidth_eq_rank_coeffMatrix [Fintype σ] [Field K]
    {blk : σ → Fin d} {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin d)) {g : MvPolynomial σ K}
    (hg : IsSetMultilinear blk Finset.univ g) :
    minSDecompWidth blk S g = (coeffMatrix blk (signWordOfSubset k S) g).rank := by
  rw [minSDecompWidth_eq_rank_relMatrix S hg, coeffMatrix,
    wordPos_signWordOfSubset hk, wordNeg_signWordOfSubset hk]

end SDecomposition

end Papers.lipics_mfcs_2026_69
