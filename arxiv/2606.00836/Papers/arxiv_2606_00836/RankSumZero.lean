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

public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Papers.arxiv_2606_00836.Basic

import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Sums of Fixed-Rank Matrices and Closed Walks in Matrix Gcd-Graphs

Formalization of Section 3.6 of Dung Nguyen and
Tung T. Nguyen, *On gcd-graphs over matrix rings*
(`involve-final.tex`), establishing that the sum of all
$n \times n$ matrices over a finite field $F$ of fixed rank $k$ vanishes whenever $|F| > 2$
(for all $n, k \in \mathbb{N}$) or whenever $n \ge 2$ (for all finite fields $F$ and all $k$),
together with the sharpness counterexample $(n, |F|, k) = (1, 2, 1)$ and the closed-walk
corollary for arbitrary orderings of the finite generating set of a matrix gcd-graph.

## Main declarations

* **Vanishing sums of fixed-rank matrices**: `Matrix.sum_rankFinset_eq_zero_of_two_lt_card`,
  `Matrix.sum_rankFinset_eq_zero`, `Matrix.sum_rankFinset_fin_one_zmod_two_ne_zero`.
* **Generating finsets of matrix gcd-graphs**: `Matrix.gcdGenFinset`,
  `Matrix.gcdGenFinset_def`, `Matrix.mem_gcdGenFinset`, `Matrix.coe_gcdGenFinset`,
  `Matrix.card_gcdGenFinset`, `Matrix.sum_gcdGenFinset_eq_zero`,
  `Matrix.sum_gcdGenFinset_eq_zero_of_two_lt_card`.
* **Walks from generator lists and closed walks**:
  `Matrix.gcdGraph_adj_add_of_mem_gcdGenFinset`, `Matrix.gcdGraphWalkOfList`,
  `Matrix.gcdGraphWalkOfList_length`, `Matrix.gcdGraphWalkOfList_support`,
  `Matrix.gcdGraphWalkOfList_darts_sub`, `Matrix.sum_list_eq_zero_of_perm_gcdGenFinset`,
  `Matrix.gcdGraphWalkOfList_closed`, `Matrix.gcdGraphWalkOfList_closed_of_nodup`,
  `Matrix.gcdGraph_exists_closed_walk_fin_two_zmod_two`.

## Source correspondence

* `involve-final.tex`:
  - Theorem 3.19:
    `Matrix.sum_rankFinset_eq_zero_of_two_lt_card` (first proof, `|F| > 2`),
    `Matrix.sum_rankFinset_eq_zero` (second proof via transvections under the standing
    assumption `2 ≤ n`), and `Matrix.sum_rankFinset_fin_one_zmod_two_ne_zero`
    (sharpness at `n = 1`, `|F| = 2`).
  - Remark 3.20: `Matrix.gcdGenFinset`, `Matrix.sum_gcdGenFinset_eq_zero`,
    `Matrix.gcdGraphWalkOfList`, `Matrix.gcdGraphWalkOfList_closed`,
    `Matrix.gcdGraphWalkOfList_closed_of_nodup`.
-/

@[expose] public section

namespace Papers.arxiv_2606_00836

namespace Matrix

open _root_.Matrix

/-! ### Section 1: Sums of Matrices of Fixed Rank -/

section RankSum

/-- Over a finite field `F` with `2 < Fintype.card F`, the sum of all `n × n` matrices over `F`
of any fixed rank `k` equals `0`, proved by scaling invariance under `c ∈ F \ {0, 1}`. -/
theorem sum_rankFinset_eq_zero_of_two_lt_card {F : Type*} [Field F] [Fintype F]
    (hF : 2 < Fintype.card F) (n k : ℕ) :
    ∑ A ∈ rankFinset (Fin n) (Fin n) F k, A = 0 := by
  classical
  have hlt : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
    refine lt_of_le_of_lt ?_ (by simpa using hF)
    exact (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨c, -, hc⟩ := Finset.not_subset.mp fun hsub ↦ absurd (Finset.card_le_card hsub) hlt.not_ge
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  rcases hc with ⟨hc0, hc1⟩
  have hc0' : c⁻¹ ≠ 0 := inv_ne_zero hc0
  let s : Finset (Matrix (Fin n) (Fin n) F) := rankFinset (Fin n) (Fin n) F k
  have hsmul : c • ∑ A ∈ s, A = ∑ A ∈ s, A := by
    rw [Finset.smul_sum]
    refine Finset.sum_bij' (fun A _ ↦ c • A) (fun A _ ↦ c⁻¹ • A) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      simp only [s, mem_rankFinset] at hA ⊢
      rw [rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc0), hA]
    · intro A hA
      simp only [s, mem_rankFinset] at hA ⊢
      rw [rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc0'), hA]
    · intro A _
      exact inv_smul_smul₀ hc0 A
    · intro A _
      exact smul_inv_smul₀ hc0 A
    · intro A _
      rfl
  calc
    ∑ A ∈ s, A = (1 - c)⁻¹ • ((1 - c) • ∑ A ∈ s, A) :=
      (inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hc1)) _).symm
    _ = (1 - c)⁻¹ • (0 : Matrix (Fin n) (Fin n) F) := by
      rw [sub_smul, one_smul, hsmul, sub_self]
    _ = 0 := smul_zero _

/-- Over any finite field `F`, for `2 ≤ n` and any `k : ℕ`, the sum of all `n × n` matrices over
`F` of rank `k` equals `0`, proved by invariance under left multiplication by transvections. -/
theorem sum_rankFinset_eq_zero {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hn : 2 ≤ n) (k : ℕ) :
    ∑ A ∈ rankFinset (Fin n) (Fin n) F k, A = 0 := by
  let s : Finset (Matrix (Fin n) (Fin n) F) := rankFinset (Fin n) (Fin n) F k
  let M : Matrix (Fin n) (Fin n) F := ∑ A ∈ s, A
  change M = 0
  ext j c
  simp only [Matrix.zero_apply]
  let i : Fin n := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hval := congrArg Fin.val h
    by_cases hj : j.1 = 0
    · simp [i, hj] at hval
    · simp only [i, hj, ↓reduceIte] at hval
      exact hj hval.symm
  let P : Matrix (Fin n) (Fin n) F := transvection i j 1
  let Q : Matrix (Fin n) (Fin n) F := transvection i j (-1)
  have hPdet : IsUnit P.det := by
    rw [det_transvection_of_ne i j hij 1]
    exact isUnit_one
  have hQdet : IsUnit Q.det := by
    rw [det_transvection_of_ne i j hij (-1)]
    exact isUnit_one
  have hQP : Q * P = 1 := by
    simp [Q, P, transvection_mul_transvection_same i j hij]
  have hPQ : P * Q = 1 := by
    simp [P, Q, transvection_mul_transvection_same i j hij]
  have hPM : P * M = M := by
    dsimp [M]
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun A _ ↦ P * A) (fun A _ ↦ Q * A) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      simp only [s, mem_rankFinset] at hA ⊢
      rw [rank_mul_eq_right_of_isUnit_det P A hPdet, hA]
    · intro A hA
      simp only [s, mem_rankFinset] at hA ⊢
      rw [rank_mul_eq_right_of_isUnit_det Q A hQdet, hA]
    · intro A _
      rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
    · intro A _
      rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
    · intro A _
      rfl
  have hrow : M i c = M i c + 1 * M j c := by
    calc
      M i c = (P * M) i c := by rw [hPM]
      _ = M i c + 1 * M j c := transvection_mul_apply_same i j c 1 M
  have hMjc : 1 * M j c = 0 := add_eq_left.mp hrow.symm
  rwa [one_mul] at hMjc

/-- Sharpness witness for `2 ≤ n` and `2 < Fintype.card F`: over `ZMod 2`, the unique `1 × 1`
matrix of rank `1` is the identity matrix, so the sum of all `1 × 1` matrices of rank `1` over
`ZMod 2` is nonzero. -/
theorem sum_rankFinset_fin_one_zmod_two_ne_zero :
    ∑ A ∈ rankFinset (Fin 1) (Fin 1) (ZMod 2) 1, A ≠ 0 := by
  have hset : rankFinset (Fin 1) (Fin 1) (ZMod 2) 1 = {1} := by
    ext A
    simp only [mem_rankFinset, Finset.mem_singleton]
    constructor
    · intro hA
      have hzmod : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hzmod (A 0 0) with h0 | h1
      · have hzero : A = 0 := by
          ext i j
          fin_cases i
          fin_cases j
          exact h0
        rw [hzero, Matrix.rank_zero] at hA
        omega
      · ext i j
        fin_cases i
        fin_cases j
        exact h1
    · rintro rfl
      rw [Matrix.rank_one, Fintype.card_fin]
  rw [hset, Finset.sum_singleton]
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) (ZMod 2) ↦ M 0 0) h
  simp at h00

end RankSum

/-! ### Section 2: Generating Finsets and Closed Walks in Matrix Gcd-Graphs -/

section GcdGenFinset

/-- The finset of `n × n` matrices over a finite field `F` whose rank belongs to `I`, forming the
finite generating set of `Matrix.gcdGraph n F (I : Set ℕ)`. -/
noncomputable def gcdGenFinset (n : ℕ) (F : Type*) [Field F] [Fintype F] (I : Finset ℕ) :
    Finset (Matrix (Fin n) (Fin n) F) := by
  classical
  exact I.biUnion (fun k ↦ rankFinset (Fin n) (Fin n) F k)

/-- Definitional characterization of `Matrix.gcdGenFinset` as a disjoint union of
`Matrix.rankFinset`. -/
theorem gcdGenFinset_def (n : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (I : Finset ℕ) :
    gcdGenFinset n F I = I.biUnion (fun k ↦ rankFinset (Fin n) (Fin n) F k) := by
  ext A
  simp [gcdGenFinset]

/-- Membership in `Matrix.gcdGenFinset n F I` holds if and only if `A.rank ∈ I`. -/
@[simp, grind =]
theorem mem_gcdGenFinset {n : ℕ} {F : Type*} [Field F] [Fintype F] (I : Finset ℕ)
    (A : Matrix (Fin n) (Fin n) F) :
    A ∈ gcdGenFinset n F I ↔ A.rank ∈ I := by
  classical
  simp [gcdGenFinset]

/-- Coercion of `Matrix.gcdGenFinset n F I` to `Set (Matrix (Fin n) (Fin n) F)` equals
`Matrix.gcdGenSet n F (I : Set ℕ)`. -/
@[simp]
theorem coe_gcdGenFinset (n : ℕ) (F : Type*) [Field F] [Fintype F] (I : Finset ℕ) :
    (gcdGenFinset n F I : Set (Matrix (Fin n) (Fin n) F)) = gcdGenSet n F (I : Set ℕ) := by
  ext A
  simp

private lemma disjoint_rankFinset {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (rankFinset (Fin n) (Fin n) F k₁) (rankFinset (Fin n) (Fin n) F k₂) := by
  rw [Finset.disjoint_left]
  intro A hk₁ hk₂
  rw [mem_rankFinset] at hk₁ hk₂
  exact hne (hk₁.symm.trans hk₂)

/-- The cardinality of `Matrix.gcdGenFinset n F I` equals the sum of the cardinalities of
`Matrix.rankFinset (Fin n) (Fin n) F k` over `k ∈ I`. -/
theorem card_gcdGenFinset (n : ℕ) (F : Type*) [Field F] [Fintype F] (I : Finset ℕ) :
    (gcdGenFinset n F I).card = ∑ k ∈ I, (rankFinset (Fin n) (Fin n) F k).card := by
  classical
  rw [gcdGenFinset_def]
  exact Finset.card_biUnion fun _ _ _ _ hne ↦ disjoint_rankFinset hne

/-- Over any finite field `F`, for `2 ≤ n` and any finset `I : Finset ℕ`, the sum of all
matrices in `Matrix.gcdGenFinset n F I` equals `0`. -/
theorem sum_gcdGenFinset_eq_zero {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hn : 2 ≤ n) (I : Finset ℕ) :
    ∑ A ∈ gcdGenFinset n F I, A = 0 := by
  classical
  rw [gcdGenFinset_def, Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_rankFinset hne]
  exact Finset.sum_eq_zero fun k _ ↦ sum_rankFinset_eq_zero hn k

/-- Over a finite field `F` with `2 < Fintype.card F`, for any `n : ℕ` and `I : Finset ℕ`,
the sum of all matrices in `Matrix.gcdGenFinset n F I` equals `0`. -/
theorem sum_gcdGenFinset_eq_zero_of_two_lt_card {F : Type*} [Field F] [Fintype F]
    (hF : 2 < Fintype.card F) (n : ℕ) (I : Finset ℕ) :
    ∑ A ∈ gcdGenFinset n F I, A = 0 := by
  classical
  rw [gcdGenFinset_def, Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_rankFinset hne]
  exact Finset.sum_eq_zero fun k _ ↦ sum_rankFinset_eq_zero_of_two_lt_card hF n k

end GcdGenFinset

section ClosedWalks

/-- Adding any generator `S ∈ Matrix.gcdGenFinset n F I` moves to an adjacent vertex in
`Matrix.gcdGraph n F (I : Set ℕ)`, provided `∀ k ∈ I, 1 ≤ k`. -/
theorem gcdGraph_adj_add_of_mem_gcdGenFinset {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {I : Finset ℕ} (hI : ∀ k ∈ I, 1 ≤ k) (X S : Matrix (Fin n) (Fin n) F)
    (hS : S ∈ gcdGenFinset n F I) :
    (gcdGraph n F (I : Set ℕ)).Adj X (X + S) := by
  rw [gcdGraph_adj_iff_sub_rank_mem (fun k hk ↦ hI k hk),
    show X - (X + S) = -S by abel, Matrix.rank_neg]
  exact (mem_gcdGenFinset I S).mp hS

/-- The walk in `Matrix.gcdGraph n F (I : Set ℕ)` starting at `X₀` obtained by successively
adding the elements of a list `L` of matrices in `Matrix.gcdGenFinset n F I`. -/
def gcdGraphWalkOfList {n : ℕ} {F : Type*} [Field F] [Fintype F] {I : Finset ℕ}
    (hI : ∀ k ∈ I, 1 ≤ k) (X₀ : Matrix (Fin n) (Fin n) F) :
    (L : List (Matrix (Fin n) (Fin n) F)) → (∀ S ∈ L, S ∈ gcdGenFinset n F I) →
      (gcdGraph n F (I : Set ℕ)).Walk X₀ (X₀ + L.sum)
  | [], _ => SimpleGraph.Walk.nil.copy rfl
      (show X₀ = X₀ + ([] : List (Matrix (Fin n) (Fin n) F)).sum by simp)
  | S :: L', hL =>
      (SimpleGraph.Walk.cons
        (gcdGraph_adj_add_of_mem_gcdGenFinset hI X₀ S (hL S (by simp)))
        (gcdGraphWalkOfList hI (X₀ + S) L' (fun T hT ↦ hL T (by simp [hT])))).copy
        rfl (show (X₀ + S) + L'.sum = X₀ + (S :: L').sum by simp [add_assoc])

/-- The length of `Matrix.gcdGraphWalkOfList` equals the length of the generator list `L`. -/
@[simp]
theorem gcdGraphWalkOfList_length {n : ℕ} {F : Type*} [Field F] [Fintype F] {I : Finset ℕ}
    (hI : ∀ k ∈ I, 1 ≤ k) (X₀ : Matrix (Fin n) (Fin n) F)
    (L : List (Matrix (Fin n) (Fin n) F)) (hL : ∀ S ∈ L, S ∈ gcdGenFinset n F I) :
    (gcdGraphWalkOfList hI X₀ L hL).length = L.length := by
  induction L generalizing X₀ with
  | nil =>
      rw [gcdGraphWalkOfList, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil,
        List.length_nil]
  | cons S L' ih =>
      rw [gcdGraphWalkOfList, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons, ih,
        List.length_cons]

/-- The vertex sequence (`support`) of `Matrix.gcdGraphWalkOfList` is the cumulative-sum scan
`L.scanl (· + ·) X₀`. -/
@[simp]
theorem gcdGraphWalkOfList_support {n : ℕ} {F : Type*} [Field F] [Fintype F] {I : Finset ℕ}
    (hI : ∀ k ∈ I, 1 ≤ k) (X₀ : Matrix (Fin n) (Fin n) F)
    (L : List (Matrix (Fin n) (Fin n) F)) (hL : ∀ S ∈ L, S ∈ gcdGenFinset n F I) :
    (gcdGraphWalkOfList hI X₀ L hL).support = L.scanl (· + ·) X₀ := by
  induction L generalizing X₀ with
  | nil =>
      rw [gcdGraphWalkOfList, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
        List.scanl_nil]
  | cons S L' ih =>
      rw [gcdGraphWalkOfList, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, ih,
        List.scanl_cons]

/-- Taking endpoint differences along the darts of `Matrix.gcdGraphWalkOfList` recovers the
generator list `L`. -/
@[simp]
theorem gcdGraphWalkOfList_darts_sub {n : ℕ} {F : Type*} [Field F] [Fintype F] {I : Finset ℕ}
    (hI : ∀ k ∈ I, 1 ≤ k) (X₀ : Matrix (Fin n) (Fin n) F)
    (L : List (Matrix (Fin n) (Fin n) F)) (hL : ∀ S ∈ L, S ∈ gcdGenFinset n F I) :
    (gcdGraphWalkOfList hI X₀ L hL).darts.map (fun d ↦ d.snd - d.fst) = L := by
  induction L generalizing X₀ with
  | nil =>
      rw [gcdGraphWalkOfList, SimpleGraph.Walk.darts_copy]
      simp
  | cons S L' ih =>
      rw [gcdGraphWalkOfList, SimpleGraph.Walk.darts_copy]
      simp [ih]

/-- Any list `L` that is a permutation of `(Matrix.gcdGenFinset n F I).toList` sums to `0`
whenever `2 ≤ n`. -/
theorem sum_list_eq_zero_of_perm_gcdGenFinset {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hn : 2 ≤ n) {I : Finset ℕ} {L : List (Matrix (Fin n) (Fin n) F)}
    (hL : L.Perm (gcdGenFinset n F I).toList) :
    L.sum = 0 := by
  rw [hL.sum_eq, Finset.sum_toList]
  exact sum_gcdGenFinset_eq_zero hn I

/-- For `2 ≤ n`, `∀ k ∈ I, 1 ≤ k`, any starting vertex `X₀`, and any list `L` visiting each
element of `Matrix.gcdGenFinset n F I` exactly once, `L.sum = 0` and successively applying the
elements of `L` yields a closed walk in `Matrix.gcdGraph n F (I : Set ℕ)` from `X₀` to `X₀` of
length `(Matrix.gcdGenFinset n F I).card`. -/
theorem gcdGraphWalkOfList_closed {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hn : 2 ≤ n) {I : Finset ℕ} (hI : ∀ k ∈ I, 1 ≤ k)
    (X₀ : Matrix (Fin n) (Fin n) F) (L : List (Matrix (Fin n) (Fin n) F))
    (hL : L.Perm (gcdGenFinset n F I).toList) :
    L.sum = 0 ∧
      ∃ w : (gcdGraph n F (I : Set ℕ)).Walk X₀ X₀,
        w.length = (gcdGenFinset n F I).card ∧
        w.support = L.scanl (· + ·) X₀ ∧
        w.darts.map (fun d ↦ d.snd - d.fst) = L := by
  have hsum : L.sum = 0 := sum_list_eq_zero_of_perm_gcdGenFinset hn hL
  have hmem : ∀ S ∈ L, S ∈ gcdGenFinset n F I :=
    fun _ hS ↦ Finset.mem_toList.mp (hL.mem_iff.mp hS)
  refine ⟨hsum,
    (gcdGraphWalkOfList hI X₀ L hmem).copy rfl (by rw [hsum, add_zero]), ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_copy, gcdGraphWalkOfList_length, hL.length_eq,
      Finset.length_toList]
  · rw [SimpleGraph.Walk.support_copy, gcdGraphWalkOfList_support]
  · rw [SimpleGraph.Walk.darts_copy, gcdGraphWalkOfList_darts_sub]

/-- Nodup-and-membership variant of `Matrix.gcdGraphWalkOfList_closed`: any duplicate-free list
`L` containing precisely the elements of `Matrix.gcdGenFinset n F I` sums to `0` and yields a
closed walk from `X₀` to `X₀` of length `(Matrix.gcdGenFinset n F I).card`. -/
theorem gcdGraphWalkOfList_closed_of_nodup {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hn : 2 ≤ n) {I : Finset ℕ} (hI : ∀ k ∈ I, 1 ≤ k)
    (X₀ : Matrix (Fin n) (Fin n) F) (L : List (Matrix (Fin n) (Fin n) F))
    (hL_nodup : L.Nodup) (hL_mem : ∀ S, S ∈ L ↔ S ∈ gcdGenFinset n F I) :
    L.sum = 0 ∧
      ∃ w : (gcdGraph n F (I : Set ℕ)).Walk X₀ X₀,
        w.length = (gcdGenFinset n F I).card ∧
        w.support = L.scanl (· + ·) X₀ ∧
        w.darts.map (fun d ↦ d.snd - d.fst) = L := by
  have hperm : L.Perm (gcdGenFinset n F I).toList :=
    (List.perm_ext_iff_of_nodup hL_nodup (Finset.nodup_toList _)).mpr fun S ↦ by
      rw [hL_mem, Finset.mem_toList]
  exact gcdGraphWalkOfList_closed hn hI X₀ L hperm

/-- Concrete closed-walk witness over `M_2(ZMod 2)`: starting at `0`, visiting all `6`
invertible matrices in `(Matrix.gcdGenFinset 2 (ZMod 2) {2}).toList` returns to `0` in `6`
steps. -/
theorem gcdGraph_exists_closed_walk_fin_two_zmod_two :
    ∃ w : (gcdGraph 2 (ZMod 2) ({2} : Set ℕ)).Walk 0 0, w.length = 6 := by
  have hclosed := gcdGraphWalkOfList_closed (n := 2) (F := ZMod 2) (by omega)
    (I := {2}) (fun k hk ↦ by simp only [Finset.mem_singleton] at hk; omega)
    0 (gcdGenFinset 2 (ZMod 2) {2}).toList (List.Perm.refl _)
  rw [Finset.coe_singleton] at hclosed
  rcases hclosed with ⟨-, w, hlen, -, -⟩
  refine ⟨w, ?_⟩
  rw [hlen, card_gcdGenFinset, Finset.sum_singleton, card_rankFinset_fin_two_zmod_two_two]

end ClosedWalks

end Matrix

end Papers.arxiv_2606_00836
