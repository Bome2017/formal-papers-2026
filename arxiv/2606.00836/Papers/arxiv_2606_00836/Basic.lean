module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung Nguyen, Tung T. Nguyen, "On gcd-graphs
   over matrix rings", arXiv:2606.00836, https://arxiv.org/abs/2606.00836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.RankEnumeration
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Cayley Graphs, Matrix Rank Subsets, and Matrix Gcd-Graphs

Formalization of Sections 1–3.2 of Dung Nguyen and Tung T. Nguyen,
*On gcd-graphs over matrix rings* (`involve-final.tex`),
developing Cayley generating sets and gcd-graphs over arbitrary rings, rank subsets and matrix
gcd-graphs over arbitrary fields, the classification of two-sided $\mathrm{GL}_n(F)$-stable
subsets and matrix gcd-graphs (together with a counterexample in $M_2(\mathbb{Z}/2\mathbb{Z})$),
regularity and exact degree formulas over finite fields, and translation and left/right dilation
automorphisms. All declarations live in `namespace Papers.arxiv_2606_00836`.

## Main declarations

* **Cayley graphs and gcd-graphs over rings**: `Ring.IsCayleyGeneratingSet`,
  `Ring.isCayleyGeneratingSet_def`, `Ring.isCayleyGeneratingSet_iff`,
  `SimpleGraph.addCayley_adj_iff_sub_mem`, `Ring.IsTwoSidedUnitStable`,
  `Ring.isTwoSidedUnitStable_def`, `Ring.isTwoSidedUnitStable_iff`,
  `Ring.isTwoSidedUnitStable_iff_forall_image_eq`, `Ring.IsGcdGraph`, `Ring.isGcdGraph_def`,
  `Ring.isGcdGraph_iff`, `Ring.isGcdGraph_iff_zero_notMem_and_isTwoSidedUnitStable`.
* **Rank subsets and matrix gcd-graphs**: `Matrix.rankSet`, `Matrix.rankSet_def`,
  `Matrix.mem_rankSet`, `Matrix.pairwise_disjoint_rankSet`, `Matrix.rankSet_isTwoSidedUnitStable`,
  `Matrix.neg_rankSet`, `Matrix.zero_notMem_rankSet`, `Matrix.coe_rankFinset_eq_rankSet`,
  `Matrix.rankSet_nonempty_iff`, `Matrix.rankSet_eq_empty_iff`, `Matrix.gcdGenSet`,
  `Matrix.gcdGenSet_def`, `Matrix.mem_gcdGenSet`, `Matrix.gcdGenSet_range`,
  `Matrix.gcdGenSet_isTwoSidedUnitStable`, `Matrix.neg_gcdGenSet`, `Matrix.zero_notMem_gcdGenSet`,
  `Matrix.gcdGenSet_isGcdGraph`, `Matrix.gcdGraph`, `Matrix.gcdGraph_def`, `Matrix.gcdGraph_adj`,
  `Matrix.gcdGraph_adj_iff_sub_rank_mem`.
* **Classification of two-sided unit-stable subsets and gcd-graphs**:
  `Matrix.isTwoSidedUnitStable_iff_exists_finset_subset_range`,
  `Matrix.isTwoSidedUnitStable_iff_exists_finset_Icc`,
  `Matrix.isTwoSidedUnitStable_iff_exists_strictMono`,
  `Matrix.zero_singleton_isTwoSidedUnitStable_fin_two_zmod_two`,
  `Matrix.not_exists_pos_rankSet_union_zero_singleton_fin_two_zmod_two`,
  `Matrix.isGcdGraph_iff_exists_finset_Icc`, `Matrix.isGcdGraph_iff_exists_strictMono`.
* **Regularity and degree formula**: `Matrix.instFintypeNeighborSetGcdGraph`,
  `Matrix.natCard_gcdGenSet_finset`, `Matrix.degree_gcdGraph_eq_natCard`,
  `Matrix.isRegularOfDegree_gcdGraph`, `Matrix.card_gcdGenFinset_eq_sum_prod_rat`,
  `Matrix.isRegularOfDegree_gcdGraph_strictMono`, `Matrix.card_sum_rankFinset_eq_sum_prod_rat`,
  `Matrix.isRegularOfDegree_gcdGraph_fin_two_zmod_two_two`.
* **Automorphisms**: `Matrix.addCayleyTranslationAut`, `Matrix.gcdGraphTranslationAut`,
  `Matrix.leftDilationAut`, `Matrix.gcdGraphLeftDilationAut`, `Matrix.rightDilationAut`,
  `Matrix.gcdGraphRightDilationAut` (with `@[simp]` `_apply` and `_symm_apply` APIs).

## Source correspondence

* `involve-final.tex`:
  - Definition 1.1: `Ring.IsCayleyGeneratingSet`, `SimpleGraph.addCayley_adj_iff_sub_mem`.
  - Section 1: `Ring.IsTwoSidedUnitStable`,
    `Ring.isTwoSidedUnitStable_iff_forall_image_eq`, `Ring.IsGcdGraph`.
  - Section 3: `Matrix.rankSet`, `Matrix.gcdGenSet`, `Matrix.gcdGraph`.
  - Theorem 3.1: `Matrix.isTwoSidedUnitStable_iff_exists_finset_subset_range`,
    `Matrix.isTwoSidedUnitStable_iff_exists_finset_Icc`,
    `Matrix.isTwoSidedUnitStable_iff_exists_strictMono`.
  - Corollary 3.2:
    `Matrix.isGcdGraph_iff_exists_finset_Icc`, `Matrix.isGcdGraph_iff_exists_strictMono`.
  - Corollary 3.3: `Matrix.isRegularOfDegree_gcdGraph`,
    `Matrix.card_gcdGenFinset_eq_sum_prod_rat`, `Matrix.isRegularOfDegree_gcdGraph_strictMono`.
  - Proposition 3.4:
    `Matrix.addCayleyTranslationAut`, `Matrix.gcdGraphTranslationAut`, `Matrix.leftDilationAut`,
    `Matrix.gcdGraphLeftDilationAut`, `Matrix.rightDilationAut`, `Matrix.gcdGraphRightDilationAut`.
-/

@[expose] public section

namespace Papers.arxiv_2606_00836

open scoped Pointwise

/-! ### Section 1: Cayley Generating Sets and Gcd-Graphs over Rings -/

namespace Ring

section RingPredicates

variable {R : Type*} [Ring R]

/-- A subset `S` of a ring `R` is a Cayley generating set for the additive Cayley graph if `0 ∉ S`
and `S` is symmetric (`-S = S`). -/
def IsCayleyGeneratingSet (S : Set R) : Prop :=
  (0 : R) ∉ S ∧ -S = S

/-- Definitional equality for `Ring.IsCayleyGeneratingSet`. -/
theorem isCayleyGeneratingSet_def (S : Set R) :
    IsCayleyGeneratingSet S = ((0 : R) ∉ S ∧ -S = S) :=
  rfl

/-- Characterization of `Ring.IsCayleyGeneratingSet`. -/
@[simp, grind =]
theorem isCayleyGeneratingSet_iff (S : Set R) :
    IsCayleyGeneratingSet S ↔ (0 : R) ∉ S ∧ -S = S :=
  Iff.rfl

theorem IsCayleyGeneratingSet.zero_notMem {S : Set R} (hS : IsCayleyGeneratingSet S) :
    (0 : R) ∉ S :=
  hS.1

theorem IsCayleyGeneratingSet.neg_eq {S : Set R} (hS : IsCayleyGeneratingSet S) : -S = S :=
  hS.2

theorem IsCayleyGeneratingSet.neg_mem_iff {S : Set R} (hS : IsCayleyGeneratingSet S) {x : R} :
    -x ∈ S ↔ x ∈ S := by
  conv_lhs => rw [← hS.neg_eq]
  exact Set.neg_mem_neg

/-- A subset `S` of a ring `R` is two-sided unit-stable if `(u : R) * s * (v : R) ∈ S` for all
`u, v : Rˣ` and `s ∈ S`. -/
def IsTwoSidedUnitStable (S : Set R) : Prop :=
  ∀ u v : Rˣ, ∀ s ∈ S, (u : R) * s * (v : R) ∈ S

/-- Definitional equality for `Ring.IsTwoSidedUnitStable`. -/
theorem isTwoSidedUnitStable_def (S : Set R) :
    IsTwoSidedUnitStable S = ∀ u v : Rˣ, ∀ s ∈ S, (u : R) * s * (v : R) ∈ S :=
  rfl

/-- Characterization of `Ring.IsTwoSidedUnitStable`. -/
@[simp, grind =]
theorem isTwoSidedUnitStable_iff (S : Set R) :
    IsTwoSidedUnitStable S ↔ ∀ u v : Rˣ, ∀ s ∈ S, (u : R) * s * (v : R) ∈ S :=
  Iff.rfl

theorem IsTwoSidedUnitStable.unit_mul_unit_mem {S : Set R} (hS : IsTwoSidedUnitStable S)
    (u v : Rˣ) {s : R} (hs : s ∈ S) : (u : R) * s * (v : R) ∈ S :=
  hS u v s hs

/-- Any two-sided unit-stable subset of a ring is symmetric (`-S = S`), using left multiplication by
the unit `-1 : Rˣ`. -/
theorem IsTwoSidedUnitStable.neg_eq {S : Set R} (hS : IsTwoSidedUnitStable S) : -S = S := by
  ext x
  constructor
  · intro hx
    have hmem : ((-1 : Rˣ) : R) * (-x) * ((1 : Rˣ) : R) ∈ S := hS (-1) 1 (-x) hx
    simpa using hmem
  · intro hx
    rw [Set.mem_neg]
    have hmem : ((-1 : Rˣ) : R) * x * ((1 : Rˣ) : R) ∈ S := hS (-1) 1 x hx
    simpa using hmem

/-- Any two-sided unit-stable subset not containing `0` is a Cayley generating set. -/
theorem IsTwoSidedUnitStable.isCayleyGeneratingSet_of_zero_notMem {S : Set R}
    (hS : IsTwoSidedUnitStable S) (h0 : (0 : R) ∉ S) : IsCayleyGeneratingSet S :=
  ⟨h0, hS.neg_eq⟩

/-- Two-sided unit-stability of `S` in `R` is equivalent to `u • S • v = S` for all `u, v : Rˣ`. -/
theorem isTwoSidedUnitStable_iff_forall_image_eq (S : Set R) :
    IsTwoSidedUnitStable S ↔ ∀ u v : Rˣ, (fun s ↦ (u : R) * s * (v : R)) '' S = S := by
  constructor
  · intro hS u v
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hS u v s hs
    · intro hy
      refine ⟨(u⁻¹ : Rˣ) * y * (v⁻¹ : Rˣ), hS u⁻¹ v⁻¹ y hy, ?_⟩
      simp [← mul_assoc]
  · intro h u v s hs
    rw [← h u v]
    exact ⟨s, hs, rfl⟩

/-- A subset `S` of a ring `R` generates a gcd-graph if it is a Cayley generating set (`0 ∉ S` and
`-S = S`) and is stable under left and right multiplication by units of `R`. -/
def IsGcdGraph (S : Set R) : Prop :=
  IsCayleyGeneratingSet S ∧ IsTwoSidedUnitStable S

/-- Definitional equality for `Ring.IsGcdGraph`. -/
theorem isGcdGraph_def (S : Set R) :
    IsGcdGraph S = (IsCayleyGeneratingSet S ∧ IsTwoSidedUnitStable S) :=
  rfl

/-- Characterization of `Ring.IsGcdGraph`. -/
@[simp, grind =]
theorem isGcdGraph_iff (S : Set R) :
    IsGcdGraph S ↔ IsCayleyGeneratingSet S ∧ IsTwoSidedUnitStable S :=
  Iff.rfl

/-- Since two-sided unit-stability implies symmetry, `Ring.IsGcdGraph S` is equivalent to `0 ∉ S`
together with two-sided unit-stability. -/
theorem isGcdGraph_iff_zero_notMem_and_isTwoSidedUnitStable (S : Set R) :
    IsGcdGraph S ↔ (0 : R) ∉ S ∧ IsTwoSidedUnitStable S :=
  ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨h0, hS⟩ ↦ ⟨hS.isCayleyGeneratingSet_of_zero_notMem h0, hS⟩⟩

end RingPredicates

end Ring

namespace SimpleGraph

/-- Over a ring `R`, two vertices `x` and `y` are adjacent in `SimpleGraph.addCayley S` if and
only if `x - y ∈ S`, provided `S` is a Cayley generating set (`0 ∉ S` and `-S = S`). -/
theorem addCayley_adj_iff_sub_mem {R : Type*} [Ring R] {S : Set R}
    (hS : Ring.IsCayleyGeneratingSet S) (x y : R) :
    (SimpleGraph.addCayley S).Adj x y ↔ x - y ∈ S := by
  rw [SimpleGraph.addCayley_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · rw [show x - y = -(-x + y) by abel]
      exact hS.neg_mem_iff.mpr h
    · simpa [sub_eq_add_neg, add_comm] using h
  · intro hxy
    refine ⟨fun hEq ↦ hS.zero_notMem (by simpa [hEq] using hxy), Or.inr ?_⟩
    simpa [sub_eq_add_neg, add_comm] using hxy

end SimpleGraph

/-! ### Section 2: Rank Subsets and Matrix Gcd-Graphs -/

namespace Matrix

open _root_.Matrix

section RankSet

/-- The subset of `n × n` matrices over a field `F` having rank equal to `k`. -/
def rankSet (n : ℕ) (F : Type*) [Field F] (k : ℕ) : Set (Matrix (Fin n) (Fin n) F) :=
  {A | A.rank = k}

/-- Definitional equality for `Matrix.rankSet`. -/
theorem rankSet_def (n : ℕ) (F : Type*) [Field F] (k : ℕ) :
    rankSet n F k = {A : Matrix (Fin n) (Fin n) F | A.rank = k} :=
  rfl

/-- Membership in `Matrix.rankSet n F k` holds if and only if `A.rank = k`. -/
@[simp, grind =]
theorem mem_rankSet {n : ℕ} {F : Type*} [Field F] (k : ℕ) (A : Matrix (Fin n) (Fin n) F) :
    A ∈ rankSet n F k ↔ A.rank = k :=
  Iff.rfl

/-- Rank subsets for distinct ranks are pairwise disjoint. -/
theorem pairwise_disjoint_rankSet (n : ℕ) (F : Type*) [Field F] :
    Pairwise (Function.onFun Disjoint (rankSet n F)) := by
  intro i j hij
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro A hi hj
  rw [mem_rankSet] at hi hj
  exact hij (hi.symm.trans hj)

/-- Every rank subset `Matrix.rankSet n F k` is stable under left and right multiplication by
invertible `n × n` matrices. -/
theorem rankSet_isTwoSidedUnitStable (n : ℕ) (F : Type*) [Field F] (k : ℕ) :
    Ring.IsTwoSidedUnitStable (rankSet n F k) := by
  intro P Q A hA
  rw [mem_rankSet] at hA ⊢
  rw [rank_mul_right_of_isUnit _ Q.isUnit, rank_mul_left_of_isUnit P.isUnit, hA]

/-- Every rank subset `Matrix.rankSet n F k` is symmetric under negation. -/
theorem neg_rankSet (n : ℕ) (F : Type*) [Field F] (k : ℕ) :
    -rankSet n F k = rankSet n F k := by
  ext A
  simp [Matrix.rank_neg]

/-- The zero matrix does not belong to `Matrix.rankSet n F k` when `1 ≤ k`. -/
theorem zero_notMem_rankSet {n k : ℕ} {F : Type*} [Field F] (hk : 1 ≤ k) :
    (0 : Matrix (Fin n) (Fin n) F) ∉ rankSet n F k := by
  rw [mem_rankSet, Matrix.rank_zero]
  omega

/-- Over a finite field `F`, the coercion of `Matrix.rankFinset (Fin n) (Fin n) F k` to a set
equals `Matrix.rankSet n F k`. -/
theorem coe_rankFinset_eq_rankSet (n : ℕ) (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    (rankFinset (Fin n) (Fin n) F k : Set (Matrix (Fin n) (Fin n) F)) = rankSet n F k := by
  ext A
  simp [mem_rankSet]

/-- The rank subset `Matrix.rankSet n F k` is nonempty if and only if `k ≤ n`. -/
theorem rankSet_nonempty_iff {n k : ℕ} {F : Type*} [Field F] :
    (rankSet n F k).Nonempty ↔ k ≤ n := by
  constructor
  · rintro ⟨A, hA⟩
    rw [mem_rankSet] at hA
    rw [← hA]
    exact A.rank_le_height
  · intro hk
    exact ⟨rankNormalForm F n n k, by rw [mem_rankSet, rankNormalForm_rank (by simp [hk])]⟩

/-- The rank subset `Matrix.rankSet n F k` is empty if and only if `n < k`. -/
theorem rankSet_eq_empty_iff {n k : ℕ} {F : Type*} [Field F] :
    rankSet n F k = ∅ ↔ n < k := by
  rw [← Set.not_nonempty_iff_eq_empty, rankSet_nonempty_iff, not_le]

end RankSet

section GcdGenSetAndGraph

/-- The union of `Matrix.rankSet n F k` over `k ∈ I`, forming the generating set of a matrix
gcd-graph. -/
def gcdGenSet (n : ℕ) (F : Type*) [Field F] (I : Set ℕ) : Set (Matrix (Fin n) (Fin n) F) :=
  ⋃ k ∈ I, rankSet n F k

/-- Definitional equality for `Matrix.gcdGenSet`. -/
theorem gcdGenSet_def (n : ℕ) (F : Type*) [Field F] (I : Set ℕ) :
    gcdGenSet n F I = ⋃ k ∈ I, rankSet n F k :=
  rfl

/-- Membership in `Matrix.gcdGenSet n F I` holds if and only if `A.rank ∈ I`. -/
@[simp, grind =]
theorem mem_gcdGenSet {n : ℕ} {F : Type*} [Field F] (I : Set ℕ) (A : Matrix (Fin n) (Fin n) F) :
    A ∈ gcdGenSet n F I ↔ A.rank ∈ I := by
  simp [gcdGenSet]

/-- Expressing `Matrix.gcdGenSet n F (Set.range k)` as an indexed union of rank subsets. -/
theorem gcdGenSet_range {n : ℕ} {F : Type*} [Field F] {ι : Type*} (k : ι → ℕ) :
    gcdGenSet n F (Set.range k) = ⋃ i, rankSet n F (k i) := by
  ext A
  simp [eq_comm]

/-- Every `Matrix.gcdGenSet n F I` is stable under left and right multiplication by invertible
`n × n` matrices. -/
theorem gcdGenSet_isTwoSidedUnitStable (n : ℕ) (F : Type*) [Field F] (I : Set ℕ) :
    Ring.IsTwoSidedUnitStable (gcdGenSet n F I) := by
  intro P Q A hA
  rw [mem_gcdGenSet] at hA ⊢
  rw [rank_mul_right_of_isUnit _ Q.isUnit, rank_mul_left_of_isUnit P.isUnit]
  exact hA

/-- Every `Matrix.gcdGenSet n F I` is symmetric under negation. -/
theorem neg_gcdGenSet (n : ℕ) (F : Type*) [Field F] (I : Set ℕ) :
    -gcdGenSet n F I = gcdGenSet n F I := by
  ext A
  simp [Matrix.rank_neg]

/-- When all elements of `I` are at least `1`, the zero matrix is not in `Matrix.gcdGenSet`. -/
theorem zero_notMem_gcdGenSet {n : ℕ} {F : Type*} [Field F] {I : Set ℕ}
    (hI : ∀ k ∈ I, 1 ≤ k) : (0 : Matrix (Fin n) (Fin n) F) ∉ gcdGenSet n F I := by
  intro h0
  rw [mem_gcdGenSet, Matrix.rank_zero] at h0
  have h1 := hI 0 h0
  omega

/-- When all elements of `I` are at least `1`, `Matrix.gcdGenSet n F I` satisfies
`Ring.IsGcdGraph`. -/
theorem gcdGenSet_isGcdGraph {n : ℕ} {F : Type*} [Field F] {I : Set ℕ}
    (hI : ∀ k ∈ I, 1 ≤ k) : Ring.IsGcdGraph (gcdGenSet n F I) :=
  ⟨⟨zero_notMem_gcdGenSet hI, neg_gcdGenSet n F I⟩, gcdGenSet_isTwoSidedUnitStable n F I⟩

/-- The matrix gcd-graph on `Matrix (Fin n) (Fin n) F` with rank set `I : Set ℕ`, defined as the
additive Cayley graph of `Matrix.gcdGenSet n F I`. -/
def gcdGraph (n : ℕ) (F : Type*) [Field F] (I : Set ℕ) :
    SimpleGraph (Matrix (Fin n) (Fin n) F) :=
  SimpleGraph.addCayley (gcdGenSet n F I)

/-- Definitional equality for `Matrix.gcdGraph`. -/
theorem gcdGraph_def (n : ℕ) (F : Type*) [Field F] (I : Set ℕ) :
    gcdGraph n F I = SimpleGraph.addCayley (gcdGenSet n F I) :=
  rfl

/-- Two matrices `A` and `B` are adjacent in `Matrix.gcdGraph n F I` if and only if `A ≠ B` and
`(A - B).rank ∈ I`. -/
@[simp, grind =]
theorem gcdGraph_adj {n : ℕ} {F : Type*} [Field F] (I : Set ℕ)
    (A B : Matrix (Fin n) (Fin n) F) :
    (gcdGraph n F I).Adj A B ↔ A ≠ B ∧ (A - B).rank ∈ I := by
  rw [gcdGraph_def, SimpleGraph.addCayley_adj]
  have h1 : (-A + B).rank = (A - B).rank := by
    rw [show -A + B = -(A - B) by abel, Matrix.rank_neg]
  have h2 : (-B + A).rank = (A - B).rank := by
    rw [show -B + A = A - B by abel]
  simp [mem_gcdGenSet, h1, h2]

/-- When all elements of `I` are at least `1`, adjacency in `Matrix.gcdGraph n F I` simplifies to
`(A - B).rank ∈ I`. -/
theorem gcdGraph_adj_iff_sub_rank_mem {n : ℕ} {F : Type*} [Field F] {I : Set ℕ}
    (hI : ∀ k ∈ I, 1 ≤ k) (A B : Matrix (Fin n) (Fin n) F) :
    (gcdGraph n F I).Adj A B ↔ (A - B).rank ∈ I := by
  rw [gcdGraph_adj]
  refine ⟨And.right, fun h ↦ ⟨fun hEq ↦ ?_, h⟩⟩
  rw [hEq, sub_self, Matrix.rank_zero] at h
  have h1 := hI 0 h
  omega

end GcdGenSetAndGraph

/-! ### Section 3: Classification of Unit-Stable Subsets and Gcd-Graphs -/

section Classification

private lemma exists_finset_Icc_iff_exists_strictMono {n : ℕ} {F : Type*} [Field F]
    (S : Set (Matrix (Fin n) (Fin n) F)) :
    (∃ I : Finset ℕ, (∀ k ∈ I, 1 ≤ k ∧ k ≤ n) ∧ S = gcdGenSet n F (I : Set ℕ)) ↔
      ∃ (r : ℕ) (k : Fin r → ℕ), StrictMono k ∧ (∀ i, 1 ≤ k i ∧ k i ≤ n) ∧
        S = ⋃ i, rankSet n F (k i) := by
  classical
  constructor
  · rintro ⟨I, hI, rfl⟩
    refine ⟨I.card, I.orderEmbOfFin rfl, (I.orderEmbOfFin rfl).strictMono,
      fun i ↦ hI _ (Finset.orderEmbOfFin_mem I rfl i), ?_⟩
    rw [← gcdGenSet_range, Finset.range_orderEmbOfFin]
  · rintro ⟨r, k, -, hk, rfl⟩
    refine ⟨Finset.univ.image k, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨i, -, rfl⟩
      exact hk i
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, gcdGenSet_range]

/-- Unrestricted characterization of two-sided `GL_n(F)`-stability: a subset
`S ⊆ Matrix (Fin n) (Fin n) F` is two-sided unit-stable if and only if it is a union of rank
subsets `Matrix.rankSet n F k` for some finset `I` of ranks `k ≤ n`. -/
theorem isTwoSidedUnitStable_iff_exists_finset_subset_range {n : ℕ} {F : Type*} [Field F]
    (S : Set (Matrix (Fin n) (Fin n) F)) :
    Ring.IsTwoSidedUnitStable S ↔
      ∃ I : Finset ℕ, (∀ k ∈ I, k ≤ n) ∧ S = gcdGenSet n F (I : Set ℕ) := by
  classical
  constructor
  · intro hS
    refine ⟨(Finset.range (n + 1)).filter (fun k ↦ rankNormalForm F n n k ∈ S), ?_, ?_⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      omega
    · ext A
      simp only [mem_gcdGenSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      obtain ⟨X, Y, ⟨uX, rfl⟩, ⟨uY, rfl⟩, hXY⟩ := exists_isUnit_mul_mul_eq_rankNormalForm A
      have hAn : A.rank ≤ n := A.rank_le_height
      constructor
      · intro hA
        exact ⟨Nat.lt_succ_of_le hAn, hXY ▸ hS uX uY A hA⟩
      · rintro ⟨-, hNF⟩
        have hAeq :
            A = ((uX⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F) *
              rankNormalForm F n n A.rank *
              ((uY⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F) := by
          rw [← hXY]
          simp [← Matrix.mul_assoc]
        exact hAeq ▸ hS uX⁻¹ uY⁻¹ _ hNF
  · rintro ⟨I, -, rfl⟩
    exact gcdGenSet_isTwoSidedUnitStable n F (I : Set ℕ)

/-- Zero-avoiding finset characterization of two-sided `GL_n(F)`-stability: assuming `0 ∉ S`, a
subset `S ⊆ Matrix (Fin n) (Fin n) F` is two-sided unit-stable if and only if it is a union of
rank subsets `Matrix.rankSet n F k` for some finset `I` with `1 ≤ k ≤ n` for all `k ∈ I`. -/
theorem isTwoSidedUnitStable_iff_exists_finset_Icc {n : ℕ} {F : Type*} [Field F]
    {S : Set (Matrix (Fin n) (Fin n) F)} (h0 : (0 : Matrix (Fin n) (Fin n) F) ∉ S) :
    Ring.IsTwoSidedUnitStable S ↔
      ∃ I : Finset ℕ, (∀ k ∈ I, 1 ≤ k ∧ k ≤ n) ∧ S = gcdGenSet n F (I : Set ℕ) := by
  constructor
  · intro hS
    obtain ⟨I, hI, rfl⟩ := (isTwoSidedUnitStable_iff_exists_finset_subset_range S).mp hS
    refine ⟨I, fun k hk ↦ ⟨?_, hI k hk⟩, rfl⟩
    by_contra hk0
    have hkeq : k = 0 := by omega
    subst hkeq
    exact h0 (by simp [hk])
  · rintro ⟨I, -, rfl⟩
    exact gcdGenSet_isTwoSidedUnitStable n F (I : Set ℕ)

/-- Strictly increasing sequence characterization of two-sided `GL_n(F)`-stability when `0 ∉ S`:
`S` is two-sided unit-stable if and only if `S = ⋃ i, Matrix.rankSet n F (k i)` for a strictly
increasing tuple `1 ≤ k 0 < ⋯ < k (r - 1) ≤ n`. -/
theorem isTwoSidedUnitStable_iff_exists_strictMono {n : ℕ} {F : Type*} [Field F]
    {S : Set (Matrix (Fin n) (Fin n) F)} (h0 : (0 : Matrix (Fin n) (Fin n) F) ∉ S) :
    Ring.IsTwoSidedUnitStable S ↔
      ∃ (r : ℕ) (k : Fin r → ℕ), StrictMono k ∧ (∀ i, 1 ≤ k i ∧ k i ≤ n) ∧
        S = ⋃ i, rankSet n F (k i) :=
  (isTwoSidedUnitStable_iff_exists_finset_Icc h0).trans (exists_finset_Icc_iff_exists_strictMono S)

/-- Over `M_2(ZMod 2)`, the singleton `{0}` is two-sided `GL_2(ZMod 2)`-stable. -/
theorem zero_singleton_isTwoSidedUnitStable_fin_two_zmod_two :
    Ring.IsTwoSidedUnitStable ({0} : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  intro P Q A hA
  simp only [Set.mem_singleton_iff] at hA ⊢
  subst hA
  simp

/-- Over `M_2(ZMod 2)`, the two-sided unit-stable singleton `{0}` cannot be written as a union of
positive-rank subsets `Matrix.rankSet 2 (ZMod 2) (k i)` with `1 ≤ k i`, showing that `0 ∉ S` is
necessary for the positive-rank classification. -/
theorem not_exists_pos_rankSet_union_zero_singleton_fin_two_zmod_two :
    ¬ ∃ (r : ℕ) (k : Fin r → ℕ), (∀ i, 1 ≤ k i) ∧
      ({0} : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) = ⋃ i, rankSet 2 (ZMod 2) (k i) := by
  rintro ⟨r, k, hk, hEq⟩
  have h0 : (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈ ⋃ i, rankSet 2 (ZMod 2) (k i) :=
    hEq ▸ Set.mem_singleton 0
  rcases Set.mem_iUnion.mp h0 with ⟨i, hi⟩
  exact zero_notMem_rankSet (hk i) hi

/-- Finset characterization of matrix gcd-graph generating sets: `Ring.IsGcdGraph S` holds for
`S ⊆ Matrix (Fin n) (Fin n) F` if and only if `S = Matrix.gcdGenSet n F I` for a finset `I`
with `1 ≤ k ≤ n` for all `k ∈ I`. -/
theorem isGcdGraph_iff_exists_finset_Icc {n : ℕ} {F : Type*} [Field F]
    (S : Set (Matrix (Fin n) (Fin n) F)) :
    Ring.IsGcdGraph S ↔
      ∃ I : Finset ℕ, (∀ k ∈ I, 1 ≤ k ∧ k ≤ n) ∧ S = gcdGenSet n F (I : Set ℕ) := by
  constructor
  · intro hS
    exact (isTwoSidedUnitStable_iff_exists_finset_Icc hS.1.1).mp hS.2
  · rintro ⟨I, hI, rfl⟩
    exact gcdGenSet_isGcdGraph fun k hk ↦ (hI k hk).1

/-- Strictly increasing sequence characterization of matrix gcd-graph generating sets:
`Ring.IsGcdGraph S` holds for `S ⊆ Matrix (Fin n) (Fin n) F` if and only if
`S = ⋃ i, Matrix.rankSet n F (k i)` for a strictly increasing tuple `1 ≤ k 0 < ⋯ < k (r - 1) ≤ n`.
-/
theorem isGcdGraph_iff_exists_strictMono {n : ℕ} {F : Type*} [Field F]
    (S : Set (Matrix (Fin n) (Fin n) F)) :
    Ring.IsGcdGraph S ↔
      ∃ (r : ℕ) (k : Fin r → ℕ), StrictMono k ∧ (∀ i, 1 ≤ k i ∧ k i ≤ n) ∧
        S = ⋃ i, rankSet n F (k i) :=
  (isGcdGraph_iff_exists_finset_Icc S).trans (exists_finset_Icc_iff_exists_strictMono S)

end Classification

/-! ### Section 4: Regularity and Degree Formula -/

section Degree

/-- Neighbor sets in `Matrix.gcdGraph n F I` are finite whenever the field `F` is finite. -/
noncomputable instance instFintypeNeighborSetGcdGraph {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (I : Set ℕ) (A : Matrix (Fin n) (Fin n) F) :
    Fintype ((gcdGraph n F I).neighborSet A) :=
  Fintype.ofFinite _

/-- The cardinality of `Matrix.gcdGenSet n F (I : Set ℕ)` over a finite field `F` equals the sum of
the cardinalities of `Matrix.rankFinset (Fin n) (Fin n) F k` for `k ∈ I`. -/
theorem natCard_gcdGenSet_finset {n : ℕ} {F : Type*} [Field F] [Fintype F] (I : Finset ℕ) :
    Nat.card (gcdGenSet n F (I : Set ℕ)) = ∑ k ∈ I, (rankFinset (Fin n) (Fin n) F k).card := by
  classical
  let U : Finset (Matrix (Fin n) (Fin n) F) := I.biUnion (fun k ↦ rankFinset (Fin n) (Fin n) F k)
  have hU : (U : Set (Matrix (Fin n) (Fin n) F)) = gcdGenSet n F (I : Set ℕ) := by
    ext A
    simp [U]
  rw [← hU, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  refine Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ ?_
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro A hk₁ hk₂
  rw [mem_rankFinset] at hk₁ hk₂
  exact hne (hk₁.symm.trans hk₂)

/-- Every vertex `A` in `Matrix.gcdGraph n F I` (with `∀ k ∈ I, 1 ≤ k`) has degree equal to
`Nat.card (Matrix.gcdGenSet n F I)`. -/
theorem degree_gcdGraph_eq_natCard {n : ℕ} {F : Type*} [Field F]
    {I : Set ℕ} (hI : ∀ k ∈ I, 1 ≤ k) [(gcdGraph n F I).LocallyFinite]
    (A : Matrix (Fin n) (Fin n) F) :
    (gcdGraph n F I).degree A = Nat.card (gcdGenSet n F I) := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  let e : (gcdGraph n F I).neighborSet A ≃ gcdGenSet n F I :=
    { toFun := fun B ↦ ⟨B.1 - A, by
        have hB := B.2
        rw [SimpleGraph.mem_neighborSet, gcdGraph_adj_iff_sub_rank_mem hI] at hB
        rw [mem_gcdGenSet, show B.1 - A = -(A - B.1) by abel, Matrix.rank_neg]
        exact hB⟩
      invFun := fun X ↦ ⟨A + X.1, by
        rw [SimpleGraph.mem_neighborSet, gcdGraph_adj_iff_sub_rank_mem hI,
          show A - (A + X.1) = -X.1 by abel, Matrix.rank_neg]
        exact (mem_gcdGenSet I X.1).mp X.2⟩
      left_inv := fun B ↦ Subtype.ext (add_sub_cancel A B.1)
      right_inv := fun X ↦ Subtype.ext (add_sub_cancel_left A X.1) }
  exact Nat.card_congr e

/-- Over a finite field `F`, `Matrix.gcdGraph n F (I : Set ℕ)` (with `∀ k ∈ I, 1 ≤ k`) is regular
of degree `∑ k ∈ I, (Matrix.rankFinset (Fin n) (Fin n) F k).card`. -/
theorem isRegularOfDegree_gcdGraph {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (I : Finset ℕ) (hI : ∀ k ∈ I, 1 ≤ k) [(gcdGraph n F (I : Set ℕ)).LocallyFinite] :
    (gcdGraph n F (I : Set ℕ)).IsRegularOfDegree
      (∑ k ∈ I, (rankFinset (Fin n) (Fin n) F k).card) := by
  intro A
  rw [degree_gcdGraph_eq_natCard (fun k hk ↦ hI k hk), natCard_gcdGenSet_finset]

/-- Rational degree formula for `∑ k ∈ I, (Matrix.rankFinset (Fin n) (Fin n) F k).card` over a
finite field `F`. -/
theorem card_gcdGenFinset_eq_sum_prod_rat {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (I : Finset ℕ) :
    ((∑ k ∈ I, (rankFinset (Fin n) (Fin n) F k).card : ℕ) : ℚ) =
      ∑ k ∈ I, ∏ j ∈ Finset.range k,
        ((Fintype.card F : ℚ) ^ n - (Fintype.card F : ℚ) ^ j) ^ 2 /
          ((Fintype.card F : ℚ) ^ k - (Fintype.card F : ℚ) ^ j) := by
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ card_rankFinset_fin_eq_prod_rat (F := F) n k

/-- Strictly increasing tuple form of regularity for `Matrix.gcdGraph n F (Set.range k)`. -/
theorem isRegularOfDegree_gcdGraph_strictMono {n r : ℕ} {F : Type*} [Field F] [Fintype F]
    (k : Fin r → ℕ) (hk : StrictMono k) (hpos : ∀ i, 1 ≤ k i)
    [(gcdGraph n F (Set.range k)).LocallyFinite] :
    (gcdGraph n F (Set.range k)).IsRegularOfDegree
      (∑ i : Fin r, (rankFinset (Fin n) (Fin n) F (k i)).card) := by
  classical
  intro A
  have hrange : (Set.range k : Set ℕ) = ((Finset.univ.image k : Finset ℕ) : Set ℕ) := by
    simp
  rw [degree_gcdGraph_eq_natCard (fun m hm ↦ by
      rcases hm with ⟨i, rfl⟩
      exact hpos i),
    hrange, natCard_gcdGenSet_finset, Finset.sum_image (fun i _ j _ hij ↦ hk.injective hij)]

/-- Rational product expansion of the indexed sum of rank-finset cardinalities over a finite field
`F`. -/
theorem card_sum_rankFinset_eq_sum_prod_rat {n r : ℕ} {F : Type*} [Field F] [Fintype F]
    (k : Fin r → ℕ) :
    ((∑ i : Fin r, (rankFinset (Fin n) (Fin n) F (k i)).card : ℕ) : ℚ) =
      ∑ i : Fin r, ∏ j ∈ Finset.range (k i),
        ((Fintype.card F : ℚ) ^ n - (Fintype.card F : ℚ) ^ j) ^ 2 /
          ((Fintype.card F : ℚ) ^ k i - (Fintype.card F : ℚ) ^ j) := by
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ card_rankFinset_fin_eq_prod_rat (F := F) n (k i)

/-- Concrete regularity witness on `M_2(ZMod 2)`: `Matrix.gcdGraph 2 (ZMod 2) {2}` is
`6`-regular. -/
theorem isRegularOfDegree_gcdGraph_fin_two_zmod_two_two :
    (gcdGraph 2 (ZMod 2) ({2} : Set ℕ)).IsRegularOfDegree 6 := by
  intro A
  rw [degree_gcdGraph_eq_natCard (fun k hk ↦ by simp only [Set.mem_singleton_iff] at hk; omega),
    ← Finset.coe_singleton (2 : ℕ), natCard_gcdGenSet_finset, Finset.sum_singleton,
    card_rankFinset_fin_two_zmod_two_two]

end Degree

/-! ### Section 5: Automorphisms of Matrix Gcd-Graphs -/

section Automorphisms

/-- Left additive translation `X ↦ A + X` as a graph automorphism of `SimpleGraph.addCayley S`
over any additive group `R`. -/
def addCayleyTranslationAut {R : Type*} [AddGroup R] (S : Set R) (A : R) :
    SimpleGraph.addCayley S ≃g SimpleGraph.addCayley S where
  toEquiv := Equiv.addLeft A
  map_rel_iff' := SimpleGraph.addCayley_adj_add_iff_right

@[simp]
theorem addCayleyTranslationAut_apply {R : Type*} [AddGroup R] (S : Set R) (A X : R) :
    addCayleyTranslationAut S A X = A + X :=
  rfl

@[simp]
theorem addCayleyTranslationAut_symm_apply {R : Type*} [AddGroup R] (S : Set R) (A X : R) :
    (addCayleyTranslationAut S A).symm X = -A + X :=
  rfl

@[simp]
theorem addCayleyTranslationAut_zero {R : Type*} [AddGroup R] (S : Set R) :
    addCayleyTranslationAut S (0 : R) = SimpleGraph.Iso.refl := by
  ext X
  simp

theorem addCayleyTranslationAut_comp {R : Type*} [AddGroup R] (S : Set R) (A B : R) :
    (addCayleyTranslationAut S A).comp (addCayleyTranslationAut S B) =
      addCayleyTranslationAut S (A + B) := by
  ext X
  simp [add_assoc]

@[simp]
theorem addCayleyTranslationAut_symm {R : Type*} [AddGroup R] (S : Set R) (A : R) :
    (addCayleyTranslationAut S A).symm = addCayleyTranslationAut S (-A) := by
  ext X
  simp

/-- Left additive translation `X ↦ A + X` as a graph automorphism of `Matrix.gcdGraph n F I`. -/
def gcdGraphTranslationAut {n : ℕ} {F : Type*} [Field F] (I : Set ℕ)
    (A : Matrix (Fin n) (Fin n) F) :
    gcdGraph n F I ≃g gcdGraph n F I :=
  addCayleyTranslationAut (gcdGenSet n F I) A

@[simp]
theorem gcdGraphTranslationAut_apply {n : ℕ} {F : Type*} [Field F] (I : Set ℕ)
    (A X : Matrix (Fin n) (Fin n) F) :
    gcdGraphTranslationAut I A X = A + X :=
  rfl

@[simp]
theorem gcdGraphTranslationAut_symm_apply {n : ℕ} {F : Type*} [Field F] (I : Set ℕ)
    (A X : Matrix (Fin n) (Fin n) F) :
    (gcdGraphTranslationAut I A).symm X = -A + X :=
  rfl

@[simp]
theorem gcdGraphTranslationAut_zero {n : ℕ} {F : Type*} [Field F] (I : Set ℕ) :
    gcdGraphTranslationAut (n := n) (F := F) I 0 = SimpleGraph.Iso.refl := by
  ext X
  simp

theorem gcdGraphTranslationAut_comp {n : ℕ} {F : Type*} [Field F] (I : Set ℕ)
    (A B : Matrix (Fin n) (Fin n) F) :
    (gcdGraphTranslationAut I A).comp (gcdGraphTranslationAut I B) =
      gcdGraphTranslationAut I (A + B) := by
  ext X
  simp [add_assoc]

@[simp]
theorem gcdGraphTranslationAut_symm {n : ℕ} {F : Type*} [Field F] (I : Set ℕ)
    (A : Matrix (Fin n) (Fin n) F) :
    (gcdGraphTranslationAut I A).symm = gcdGraphTranslationAut I (-A) := by
  ext X
  simp

/-- Left dilation `X ↦ (P : Matrix (Fin n) (Fin n) F) * X` by `P : GL (Fin n) F` as a graph
automorphism of `SimpleGraph.addCayley S` when `S` is two-sided unit-stable. -/
def leftDilationAut {n : ℕ} {F : Type*} [Field F] {S : Set (Matrix (Fin n) (Fin n) F)}
    (hS : Ring.IsTwoSidedUnitStable S) (P : GL (Fin n) F) :
    SimpleGraph.addCayley S ≃g SimpleGraph.addCayley S where
  toEquiv := Units.mulLeft P
  map_rel_iff' {X Y} := by
    simp only [Units.mulLeft_apply, SimpleGraph.addCayley_adj, ne_eq]
    have hinj :
        ((P : Matrix (Fin n) (Fin n) F) * X = (P : Matrix (Fin n) (Fin n) F) * Y) ↔ (X = Y) :=
      (Units.mulLeft P).injective.eq_iff
    have hmul : ∀ A B : Matrix (Fin n) (Fin n) F,
        -((P : Matrix (Fin n) (Fin n) F) * A) + (P : Matrix (Fin n) (Fin n) F) * B =
          (P : Matrix (Fin n) (Fin n) F) * (-A + B) := fun A B ↦ by
      rw [← Matrix.mul_neg, ← Matrix.mul_add]
    have hmem : ∀ Z : Matrix (Fin n) (Fin n) F,
        (P : Matrix (Fin n) (Fin n) F) * Z ∈ S ↔ Z ∈ S := fun Z ↦ by
      refine ⟨fun hZ ↦ ?_, fun hZ ↦ by simpa using hS P 1 Z hZ⟩
      simpa [← Matrix.mul_assoc] using hS P⁻¹ 1 _ hZ
    rw [hinj, hmul X Y, hmul Y X, hmem (-X + Y), hmem (-Y + X)]

@[simp]
theorem leftDilationAut_apply {n : ℕ} {F : Type*} [Field F]
    {S : Set (Matrix (Fin n) (Fin n) F)} (hS : Ring.IsTwoSidedUnitStable S)
    (P : GL (Fin n) F) (X : Matrix (Fin n) (Fin n) F) :
    leftDilationAut hS P X = (P : Matrix (Fin n) (Fin n) F) * X :=
  rfl

@[simp]
theorem leftDilationAut_symm_apply {n : ℕ} {F : Type*} [Field F]
    {S : Set (Matrix (Fin n) (Fin n) F)} (hS : Ring.IsTwoSidedUnitStable S)
    (P : GL (Fin n) F) (X : Matrix (Fin n) (Fin n) F) :
    (leftDilationAut hS P).symm X =
      ((P⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * X :=
  rfl

@[simp]
theorem leftDilationAut_one {n : ℕ} {F : Type*} [Field F]
    {S : Set (Matrix (Fin n) (Fin n) F)} (hS : Ring.IsTwoSidedUnitStable S) :
    leftDilationAut hS (1 : GL (Fin n) F) = SimpleGraph.Iso.refl := by
  ext X
  simp

theorem leftDilationAut_comp {n : ℕ} {F : Type*} [Field F]
    {S : Set (Matrix (Fin n) (Fin n) F)} (hS : Ring.IsTwoSidedUnitStable S)
    (P Q : GL (Fin n) F) :
    (leftDilationAut hS P).comp (leftDilationAut hS Q) = leftDilationAut hS (P * Q) := by
  ext X
  simp [Matrix.mul_assoc]

@[simp]
theorem leftDilationAut_symm {n : ℕ} {F : Type*} [Field F]
    {S : Set (Matrix (Fin n) (Fin n) F)} (hS : Ring.IsTwoSidedUnitStable S)
    (P : GL (Fin n) F) :
    (leftDilationAut hS P).symm = leftDilationAut hS P⁻¹ := by
  ext X
  simp

/-- Left dilation `X ↦ (P : Matrix (Fin n) (Fin n) F) * X` by `P : GL (Fin n) F` as a graph
automorphism of `Matrix.gcdGraph n F I`. -/
def gcdGraphLeftDilationAut {n : ℕ} {F : Type*} [Field F] (I : Set ℕ) (P : GL (Fin n) F) :
    gcdGraph n F I ≃g gcdGraph n F I :=
  leftDilationAut (gcdGenSet_isTwoSidedUnitStable n F I) P

@[simp]
theorem gcdGraphLeftDilationAut_apply {n : ℕ} {F : Type*} [Field F] (I : Set ℕ)
    (P : GL (Fin n) F) (X : Matrix (Fin n) (Fin n) F) :
    gcdGraphLeftDilationAut I P X = (P : Matrix (Fin n) (Fin n) F) * X :=
  rfl

@[simp]
theorem gcdGraphLeftDilationAut_symm_apply {n : ℕ} {F : Type*} [Field F] (I : Set ℕ)
    (P : GL (Fin n) F) (X : Matrix (Fin n) (Fin n) F) :
    (gcdGraphLeftDilationAut I P).symm X =
      ((P⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * X :=
  rfl

@[simp]
theorem gcdGraphLeftDilationAut_one {n : ℕ} {F : Type*} [Field F] (I : Set ℕ) :
    gcdGraphLeftDilationAut (n := n) (F := F) I 1 = SimpleGraph.Iso.refl := by
  ext X
  simp

theorem gcdGraphLeftDilationAut_comp {n : ℕ} {F : Type*} [Field F] (I : Set ℕ)
    (P Q : GL (Fin n) F) :
    (gcdGraphLeftDilationAut I P).comp (gcdGraphLeftDilationAut I Q) =
      gcdGraphLeftDilationAut I (P * Q) := by
  ext X
  simp [Matrix.mul_assoc]

@[simp]
theorem gcdGraphLeftDilationAut_symm {n : ℕ} {F : Type*} [Field F] (I : Set ℕ)
    (P : GL (Fin n) F) :
    (gcdGraphLeftDilationAut I P).symm = gcdGraphLeftDilationAut I P⁻¹ := by
  ext X
  simp

/-- Right dilation `X ↦ X * (P : Matrix (Fin n) (Fin n) F)` by `P : GL (Fin n) F` as a graph
automorphism of `SimpleGraph.addCayley S` when `S` is two-sided unit-stable. -/
def rightDilationAut {n : ℕ} {F : Type*} [Field F] {S : Set (Matrix (Fin n) (Fin n) F)}
    (hS : Ring.IsTwoSidedUnitStable S) (P : GL (Fin n) F) :
    SimpleGraph.addCayley S ≃g SimpleGraph.addCayley S where
  toEquiv := Units.mulRight P
  map_rel_iff' {X Y} := by
    simp only [Units.mulRight_apply, SimpleGraph.addCayley_adj, ne_eq]
    have hinj :
        (X * (P : Matrix (Fin n) (Fin n) F) = Y * (P : Matrix (Fin n) (Fin n) F)) ↔ (X = Y) :=
      (Units.mulRight P).injective.eq_iff
    have hmul : ∀ A B : Matrix (Fin n) (Fin n) F,
        -(A * (P : Matrix (Fin n) (Fin n) F)) + B * (P : Matrix (Fin n) (Fin n) F) =
          (-A + B) * (P : Matrix (Fin n) (Fin n) F) := fun A B ↦ by
      rw [← Matrix.neg_mul, ← Matrix.add_mul]
    have hmem : ∀ Z : Matrix (Fin n) (Fin n) F,
        Z * (P : Matrix (Fin n) (Fin n) F) ∈ S ↔ Z ∈ S := fun Z ↦ by
      refine ⟨fun hZ ↦ ?_, fun hZ ↦ by simpa using hS 1 P Z hZ⟩
      simpa [Matrix.mul_assoc] using hS 1 P⁻¹ _ hZ
    rw [hinj, hmul X Y, hmul Y X, hmem (-X + Y), hmem (-Y + X)]

@[simp]
theorem rightDilationAut_apply {n : ℕ} {F : Type*} [Field F]
    {S : Set (Matrix (Fin n) (Fin n) F)} (hS : Ring.IsTwoSidedUnitStable S)
    (P : GL (Fin n) F) (X : Matrix (Fin n) (Fin n) F) :
    rightDilationAut hS P X = X * (P : Matrix (Fin n) (Fin n) F) :=
  rfl

@[simp]
theorem rightDilationAut_symm_apply {n : ℕ} {F : Type*} [Field F]
    {S : Set (Matrix (Fin n) (Fin n) F)} (hS : Ring.IsTwoSidedUnitStable S)
    (P : GL (Fin n) F) (X : Matrix (Fin n) (Fin n) F) :
    (rightDilationAut hS P).symm X =
      X * ((P⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) :=
  rfl

@[simp]
theorem rightDilationAut_one {n : ℕ} {F : Type*} [Field F]
    {S : Set (Matrix (Fin n) (Fin n) F)} (hS : Ring.IsTwoSidedUnitStable S) :
    rightDilationAut hS (1 : GL (Fin n) F) = SimpleGraph.Iso.refl := by
  ext X
  simp

theorem rightDilationAut_comp {n : ℕ} {F : Type*} [Field F]
    {S : Set (Matrix (Fin n) (Fin n) F)} (hS : Ring.IsTwoSidedUnitStable S)
    (P Q : GL (Fin n) F) :
    (rightDilationAut hS P).comp (rightDilationAut hS Q) = rightDilationAut hS (Q * P) := by
  ext X
  simp [Matrix.mul_assoc]

@[simp]
theorem rightDilationAut_symm {n : ℕ} {F : Type*} [Field F]
    {S : Set (Matrix (Fin n) (Fin n) F)} (hS : Ring.IsTwoSidedUnitStable S)
    (P : GL (Fin n) F) :
    (rightDilationAut hS P).symm = rightDilationAut hS P⁻¹ := by
  ext X
  simp

/-- Right dilation `X ↦ X * (P : Matrix (Fin n) (Fin n) F)` by `P : GL (Fin n) F` as a graph
automorphism of `Matrix.gcdGraph n F I`. -/
def gcdGraphRightDilationAut {n : ℕ} {F : Type*} [Field F] (I : Set ℕ) (P : GL (Fin n) F) :
    gcdGraph n F I ≃g gcdGraph n F I :=
  rightDilationAut (gcdGenSet_isTwoSidedUnitStable n F I) P

@[simp]
theorem gcdGraphRightDilationAut_apply {n : ℕ} {F : Type*} [Field F] (I : Set ℕ)
    (P : GL (Fin n) F) (X : Matrix (Fin n) (Fin n) F) :
    gcdGraphRightDilationAut I P X = X * (P : Matrix (Fin n) (Fin n) F) :=
  rfl

@[simp]
theorem gcdGraphRightDilationAut_symm_apply {n : ℕ} {F : Type*} [Field F] (I : Set ℕ)
    (P : GL (Fin n) F) (X : Matrix (Fin n) (Fin n) F) :
    (gcdGraphRightDilationAut I P).symm X =
      X * ((P⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) :=
  rfl

@[simp]
theorem gcdGraphRightDilationAut_one {n : ℕ} {F : Type*} [Field F] (I : Set ℕ) :
    gcdGraphRightDilationAut (n := n) (F := F) I 1 = SimpleGraph.Iso.refl := by
  ext X
  simp

theorem gcdGraphRightDilationAut_comp {n : ℕ} {F : Type*} [Field F] (I : Set ℕ)
    (P Q : GL (Fin n) F) :
    (gcdGraphRightDilationAut I P).comp (gcdGraphRightDilationAut I Q) =
      gcdGraphRightDilationAut I (Q * P) := by
  ext X
  simp [Matrix.mul_assoc]

@[simp]
theorem gcdGraphRightDilationAut_symm {n : ℕ} {F : Type*} [Field F] (I : Set ℕ)
    (P : GL (Fin n) F) :
    (gcdGraphRightDilationAut I P).symm = gcdGraphRightDilationAut I P⁻¹ := by
  ext X
  simp

end Automorphisms

end Matrix

end Papers.arxiv_2606_00836
