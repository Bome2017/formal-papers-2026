module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Puthawala, "Maximal Equidistant
   Spacings", arXiv:2602.18440v1, https://arxiv.org/abs/2602.18440v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Combinatorics of Equidistant Spacing Signatures

This module develops the combinatorial theory of signatures of maximal equidistant spacings under
standard Lean axioms, covering signature pairs and bundled spacing signatures, valid and maximal
coinciding/non-coinciding signature sets, overlap and disjointness properties across class counts
and ambient dimensions, computable enumeration algorithms by target sum and by ambient dimension,
low-dimensional signature tables in $\mathbb{R}^0$ through $\mathbb{R}^4$, and exact counting
formulas in terms of integer partitions `Nat.Partition`.

## Main declarations

* `Papers.arxiv_2602_18440.IsSignaturePair`: unbundled validity predicate on `(m, d)` requiring
  positive dimensions `1 ≤ x` for `x ∈ d` and nonincreasing tail `d.drop 1`.
* `Papers.arxiv_2602_18440.SpacingSignature`: bundled signature `(m, (d_1, ..., d_k))` with
  accessors `posCount`, `classCount`, `dimSum`, `totalSum`, `innerTerm?`, `innerTerm`, and
  `IsFullySorted`.
* `Papers.arxiv_2602_18440.validSignatures`, `Papers.arxiv_2602_18440.maxValidSignaturesEq`,
  `Papers.arxiv_2602_18440.maxValidSignaturesNeq`: sets of valid signatures and maximal
  coinciding-center / non-coinciding-center signatures for `(I, n)`.
* `Papers.arxiv_2602_18440.sig0_211`,
  `Papers.arxiv_2602_18440.nonempty_inter_iUnion_maxValidSignatures`: witness `(0, [2, 1, 1])`
  lying in both `maxValidSignaturesEq 3 4` and `maxValidSignaturesNeq 3 5`.
* `Papers.arxiv_2602_18440.genMaxSignaturesEqWithSum`,
  `Papers.arxiv_2602_18440.genMaxSignaturesNeqWithSum`: computable `Finset` generators for all
  maximal coinciding and non-coinciding signatures of target sum `N`, with soundness and
  completeness theorems.
* `Papers.arxiv_2602_18440.finsetMaxValidSignaturesEq`,
  `Papers.arxiv_2602_18440.finsetMaxValidSignaturesNeq`,
  `Papers.arxiv_2602_18440.finsetAllMaxSignaturesEqInDim`,
  `Papers.arxiv_2602_18440.finsetAllMaxSignaturesNeqInDim`,
  `Papers.arxiv_2602_18440.finsetAllMaxSignaturesInDim`: computable finite enumerations at fixed
  `(I, n)` and fixed ambient dimension `n`, together with explicit evaluations for `n ≤ 4`.
* `Papers.arxiv_2602_18440.sortedPosListEquivPartition`,
  `Papers.arxiv_2602_18440.card_finsetAllMaxSignaturesEqInDim`,
  `Papers.arxiv_2602_18440.card_finsetAllMaxSignaturesNeqInDim`,
  `Papers.arxiv_2602_18440.card_finsetAllMaxSignaturesNeqInDim_of_le_three`,
  `Papers.arxiv_2602_18440.card_finsetAllMaxSignaturesInDim_of_le_three`: partition bijection and
  exact counting formulas, together with explicit `n = 0` and `n = 4` counterexamples to the
  unrestricted partition-sum formulas.

## Source correspondence

* `\label{def:signagure-of-equidistant-spacing}` — `SpacingSignature`, `IsSignaturePair`,
  `SpacingSignature.equivSignaturePair`, `SpacingSignature.totalSum`.
* `\label{def:valid-signatures}` — `validSignatures`, `maxValidSignaturesEq`,
  `maxValidSignaturesNeq`, `maxValidSignaturesEq_subset_validSignatures`,
  `maxValidSignaturesNeq_subset_validSignatures`, `disjoint_maxValidSignaturesEq_neq`,
  `eq_of_mem_maxValidSignaturesEq`, `eq_of_mem_maxValidSignaturesNeq`.
* `\label{rmk:hat-s-neq-and-hat-s-eq-overlap}` — `sig0_211`, `sig0_211_mem_eq_and_neq`,
  `nonempty_inter_iUnion_maxValidSignatures`.
* `\label{examp:enumeration-of-equidistant-spacings-in-r-3}`,
  `\label{tab:cs-neq}` — `finsetAllMaxSignaturesEqInDim_zero` through
  `finsetAllMaxSignaturesNeqInDim_three`, `table1SignaturesEqLeFour`, `table2SignaturesNeqLeFour`.
* `\label{alg:generation-of-all-hat-sc-eq}`, `\label{alg:generation-of-all-hat-sc-neq}` —
  `genMaxSignaturesEqWithSum`, `mem_genMaxSignaturesEqWithSum_iff`, `genMaxSignaturesNeqWithSum`,
  `mem_genMaxSignaturesNeqWithSum_iff`.
* `\label{prop:counting-maximal-equidistant-spacings}` — `card_finsetAllMaxSignaturesEqInDim`,
  `card_allMaxSignaturesEqInDim_zero_ne_one_add_partition`, `card_finsetAllMaxSignaturesNeqInDim`,
  `card_finsetAllMaxSignaturesNeqInDim_of_le_three`,
  `card_finsetAllMaxSignaturesInDim_of_le_three`,
  `card_finsetAllMaxSignaturesNeqInDim_four_ne_sum_partition`,
  `card_finsetAllMaxSignaturesInDim_four_ne_sum_partition`.

## Formalization Notes

In `arXiv:2602.18440v1`:
1. In `\label{def:valid-signatures}`, defining `\hat\cS_=(I, n)` as a subset of a set requiring
   `m + k + ∑ d_i - 2 ≤ n` would exclude coinciding-center maximal signatures with `I ≥ 3` (where
   `∑ d_i = n` gives `I + n - 2 > n`), such as `(0, [2, 1, 1])` at `(I, n) = (3, 4)`
   (`not_naiveIneq_example_0_211`) and `(0, [1, 1, 1])` at `(I, n) = (3, 3)`. Moreover,
   coinciding-center signatures have fully nonincreasing positive dimensions `d_1 ≥ ... ≥ d_k` and
   `1 ≤ I`, while non-coinciding maximal signatures have `1 ≤ k` (`1 ≤ posCount`).
2. In `\label{alg:generation-of-all-hat-sc-neq}`, `\set{0, N - 1}` and `\set{1, N - m}` denote the
   integer intervals `0, ..., N - 1` and `1, ..., N - m` (`Finset.Icc`); in
   `\label{alg:generation-of-all-hat-sc-eq}`, target sum `N = 0` yields the empty set.
3. In `\label{prop:counting-maximal-equidistant-spacings}`, the coinciding-center formula `1 + p(n)`
   holds for `1 ≤ n`, whereas at `n = 0` the unique coinciding signature is `(1, [])` of count `1`
   rather than `1 + p(0) = 2` (`card_allMaxSignaturesEqInDim_zero_ne_one_add_partition`, since
   `(0, [])` has `0` classes). For non-coinciding centers, because the inner dimension `d_1` need
   not satisfy `d_1 ≥ d_2` and the total class count constrains `m`, the exact count for all `n` is
   `∑ t ∈ Finset.range n, ∑ p : Nat.Partition t, ((n + 1 - t) - max 2 p.parts.card)`
   (`card_finsetAllMaxSignaturesNeqInDim`); this agrees with `∑_{i=1}^{n-1} p(i)` (and total count
   `∑_{i=0}^n p(i)`) for `n ≤ 3`, whereas at `n = 4` there are `7` non-coinciding signatures
   (`(1, [2, 1])` and `(1, [1, 2])` are distinct in `maxValidSignaturesNeq 3 4`) rather than
   `p(1) + p(2) + p(3) = 6`, giving `13` total signatures rather than `∑_{i=0}^4 p(i) = 12`.
-/

public section

namespace Papers.arxiv_2602_18440

/-! ### Core `SpacingSignature` Type and Accessors -/

/-- Unbundled validity predicate for a spacing signature pair `(m, d)`: every positive-radius class
dimension in `d` is at least `1`, and the non-inner tail `d.drop 1` is sorted in nonincreasing
order. -/
@[expose]
def IsSignaturePair : ℕ → List ℕ → Prop
  | _, d => (∀ x ∈ d, 1 ≤ x) ∧ (d.drop 1).Pairwise (· ≥ ·)

/-- Unfolding equation for `IsSignaturePair`. -/
theorem isSignaturePair_def (m : ℕ) (d : List ℕ) :
    IsSignaturePair m d = ((∀ x ∈ d, 1 ≤ x) ∧ (d.drop 1).Pairwise (· ≥ ·)) :=
  rfl

@[simp, grind =]
theorem isSignaturePair_iff (m : ℕ) (d : List ℕ) :
    IsSignaturePair m d ↔ (∀ x ∈ d, 1 ≤ x) ∧ (d.drop 1).Pairwise (· ≥ ·) :=
  Iff.rfl

/-- Decidability of `IsSignaturePair m d`. -/
instance instDecidableIsSignaturePair (m : ℕ) (d : List ℕ) : Decidable (IsSignaturePair m d) := by
  rw [isSignaturePair_def]
  infer_instance

/-- Combinatorial signature `(m, (d_1, ..., d_k))` of an equidistant spacing: `zeroCount` records
the number `m` of zero-radius classes, and `posDims` records the positive-radius class dimensions
`(d_1, ..., d_k)` with `1 ≤ d_i` and `d_2 ≥ ... ≥ d_k`. -/
@[ext]
structure SpacingSignature where
  /-- Number `m` of zero-radius classes. -/
  zeroCount : ℕ
  /-- Ordered list `(d_1, ..., d_k)` of positive-radius class dimensions (`1 ≤ d_i`), with
  `d_2 ≥ ... ≥ d_k`. -/
  posDims : List ℕ
  /-- Every positive-radius class dimension is at least `1`. -/
  pos_of_mem : ∀ d ∈ posDims, 1 ≤ d
  /-- Non-inner positive-radius terms `d_2, ..., d_k` are sorted in nonincreasing order. -/
  tail_sorted : (posDims.drop 1).Pairwise (· ≥ ·)
  deriving DecidableEq

/-- The empty signature `(0, [])` witnesses inhabitation of `SpacingSignature`. -/
instance instInhabitedSpacingSignature : Inhabited SpacingSignature :=
  ⟨⟨0, [], by simp, by simp⟩⟩

/-- Equivalence between bundled `SpacingSignature` values and subtype pairs satisfying
`IsSignaturePair`. -/
@[expose]
def SpacingSignature.equivSignaturePair :
    SpacingSignature ≃ { p : ℕ × List ℕ // IsSignaturePair p.1 p.2 } where
  toFun s := ⟨(s.zeroCount, s.posDims), ⟨s.pos_of_mem, s.tail_sorted⟩⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨⟨m, d⟩, hp⟩; rfl

@[simp] theorem SpacingSignature.equivSignaturePair_apply_fst (s : SpacingSignature) :
    (s.equivSignaturePair : ℕ × List ℕ).1 = s.zeroCount := rfl

@[simp] theorem SpacingSignature.equivSignaturePair_apply_snd (s : SpacingSignature) :
    (s.equivSignaturePair : ℕ × List ℕ).2 = s.posDims := rfl

@[simp] theorem SpacingSignature.equivSignaturePair_symm_zeroCount
    (p : { p : ℕ × List ℕ // IsSignaturePair p.1 p.2 }) :
    (SpacingSignature.equivSignaturePair.symm p).zeroCount = p.1.1 := rfl

@[simp] theorem SpacingSignature.equivSignaturePair_symm_posDims
    (p : { p : ℕ × List ℕ // IsSignaturePair p.1 p.2 }) :
    (SpacingSignature.equivSignaturePair.symm p).posDims = p.1.2 := rfl

namespace SpacingSignature

/-- Number `k` of positive-radius classes in `s`. -/
@[expose] def posCount (s : SpacingSignature) : ℕ := s.posDims.length

/-- Total number `m + k` of classes in `s`. -/
@[expose] def classCount (s : SpacingSignature) : ℕ := s.zeroCount + s.posDims.length

/-- Sum `∑ d_i` of the positive-radius class dimensions in `s`. -/
@[expose] def dimSum (s : SpacingSignature) : ℕ := s.posDims.sum

/-- Total sum `m + ∑ d_i` of the signature `s`. -/
@[expose] def totalSum (s : SpacingSignature) : ℕ := s.zeroCount + s.posDims.sum

/-- Optional inner-class dimension `d_1` (the head of `s.posDims`). -/
@[expose] def innerTerm? (s : SpacingSignature) : Option ℕ := s.posDims.head?

/-- Totalized inner-class dimension `d_1`, defaulting to `0` when `s.posDims` is empty. -/
@[expose] def innerTerm (s : SpacingSignature) : ℕ := s.posDims.headD 0

/-- Predicate stating that all positive-radius dimensions `(d_1, ..., d_k)` (including `d_1`) are
sorted in nonincreasing order `d_1 ≥ d_2 ≥ ... ≥ d_k`. -/
@[expose] def IsFullySorted (s : SpacingSignature) : Prop := s.posDims.Pairwise (· ≥ ·)

/-- Decidability of `s.IsFullySorted`. -/
instance instDecidableIsFullySorted (s : SpacingSignature) : Decidable s.IsFullySorted := by
  change Decidable (s.posDims.Pairwise (· ≥ ·)); infer_instance

/-- Unfolding equation for `SpacingSignature.posCount`. -/
theorem posCount_def (s : SpacingSignature) : s.posCount = s.posDims.length := rfl

/-- Unfolding equation for `SpacingSignature.classCount`. -/
theorem classCount_def (s : SpacingSignature) : s.classCount = s.zeroCount + s.posDims.length := rfl

/-- Unfolding equation for `SpacingSignature.dimSum`. -/
theorem dimSum_def (s : SpacingSignature) : s.dimSum = s.posDims.sum := rfl

/-- Unfolding equation for `SpacingSignature.totalSum`. -/
theorem totalSum_def (s : SpacingSignature) : s.totalSum = s.zeroCount + s.posDims.sum := rfl

/-- Unfolding equation for `SpacingSignature.innerTerm?`. -/
theorem innerTerm?_def (s : SpacingSignature) : s.innerTerm? = s.posDims.head? := rfl

/-- Unfolding equation for `SpacingSignature.innerTerm`. -/
theorem innerTerm_def (s : SpacingSignature) : s.innerTerm = s.posDims.headD 0 := rfl

/-- Unfolding equation for `SpacingSignature.IsFullySorted`. -/
theorem isFullySorted_def (s : SpacingSignature) :
    s.IsFullySorted = s.posDims.Pairwise (· ≥ ·) := rfl

@[simp, grind =] theorem isFullySorted_iff (s : SpacingSignature) :
    s.IsFullySorted ↔ s.posDims.Pairwise (· ≥ ·) := Iff.rfl

@[simp] theorem posCount_mk (m : ℕ) (d : List ℕ) (hp : ∀ x ∈ d, 1 ≤ x)
    (hs : (d.drop 1).Pairwise (· ≥ ·)) : (SpacingSignature.mk m d hp hs).posCount = d.length := rfl

@[simp] theorem classCount_mk (m : ℕ) (d : List ℕ) (hp : ∀ x ∈ d, 1 ≤ x)
    (hs : (d.drop 1).Pairwise (· ≥ ·)) :
    (SpacingSignature.mk m d hp hs).classCount = m + d.length := rfl

@[simp] theorem dimSum_mk (m : ℕ) (d : List ℕ) (hp : ∀ x ∈ d, 1 ≤ x)
    (hs : (d.drop 1).Pairwise (· ≥ ·)) : (SpacingSignature.mk m d hp hs).dimSum = d.sum := rfl

@[simp] theorem totalSum_mk (m : ℕ) (d : List ℕ) (hp : ∀ x ∈ d, 1 ≤ x)
    (hs : (d.drop 1).Pairwise (· ≥ ·)) :
    (SpacingSignature.mk m d hp hs).totalSum = m + d.sum := rfl

@[simp] theorem innerTerm?_mk (m : ℕ) (d : List ℕ) (hp : ∀ x ∈ d, 1 ≤ x)
    (hs : (d.drop 1).Pairwise (· ≥ ·)) :
    (SpacingSignature.mk m d hp hs).innerTerm? = d.head? := rfl

@[simp] theorem innerTerm_mk (m : ℕ) (d : List ℕ) (hp : ∀ x ∈ d, 1 ≤ x)
    (hs : (d.drop 1).Pairwise (· ≥ ·)) :
    (SpacingSignature.mk m d hp hs).innerTerm = d.headD 0 := rfl

/-- `classCount` equals `zeroCount + posCount`. -/
theorem classCount_eq_zeroCount_add_posCount (s : SpacingSignature) :
    s.classCount = s.zeroCount + s.posCount := rfl

/-- `totalSum` equals `zeroCount + dimSum`. -/
theorem totalSum_eq_zeroCount_add_dimSum (s : SpacingSignature) :
    s.totalSum = s.zeroCount + s.dimSum := rfl

private lemma list_length_le_sum_of_one_le : ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      have hx : 1 ≤ x := h x List.mem_cons_self
      have hxs : xs.length ≤ xs.sum :=
        list_length_le_sum_of_one_le fun y hy ↦ h y (List.mem_cons_of_mem x hy)
      simp only [List.length_cons, List.sum_cons]; lia

/-- Every signature has `posCount ≤ dimSum` because each positive-radius dimension is at least
`1`. -/
theorem posCount_le_dimSum (s : SpacingSignature) : s.posCount ≤ s.dimSum :=
  list_length_le_sum_of_one_le s.pos_of_mem

/-- Every signature has `classCount ≤ totalSum`. -/
theorem classCount_le_totalSum (s : SpacingSignature) : s.classCount ≤ s.totalSum := by
  have h := s.posCount_le_dimSum
  rw [classCount_eq_zeroCount_add_posCount, totalSum_eq_zeroCount_add_dimSum]; lia

/-- `dimSum = 0` holds if and only if `posDims = []`. -/
@[simp] theorem dimSum_eq_zero_iff (s : SpacingSignature) : s.dimSum = 0 ↔ s.posDims = [] := by
  constructor
  · intro h
    have hlen : s.posDims.length = 0 := by
      have hle := s.posCount_le_dimSum; rw [posCount_def, h] at hle; lia
    exact List.eq_nil_of_length_eq_zero hlen
  · intro h; simp [dimSum_def, h]

/-- `posCount = 0` holds if and only if `posDims = []`. -/
@[simp] theorem posCount_eq_zero_iff (s : SpacingSignature) : s.posCount = 0 ↔ s.posDims = [] :=
  List.length_eq_zero_iff

end SpacingSignature

/-! ### Valid and Maximal Signature Sets -/

/-- Maximal valid signatures in `(I, n)` corresponding to maximal equidistant spacings whose class
centers do not coincide: `1 ≤ posCount`, `classCount = I`, `2 < I`, and
`classCount + dimSum = n + 2`. -/
@[expose]
def maxValidSignaturesNeq (I n : ℕ) : Set SpacingSignature :=
  { s | 1 ≤ s.posCount ∧ s.classCount = I ∧ 2 < I ∧ s.classCount + s.dimSum = n + 2 }

/-- Maximal valid signatures in `(I, n)` corresponding to maximal equidistant spacings whose class
centers coincide: `posDims` is fully nonincreasing, `classCount = I`, `1 ≤ I`, `dimSum = n`, and
either `zeroCount = 0` or `zeroCount = 1 ∧ I ≤ 2`. -/
@[expose]
def maxValidSignaturesEq (I n : ℕ) : Set SpacingSignature :=
  { s | s.IsFullySorted ∧ s.classCount = I ∧ 1 ≤ I ∧ s.dimSum = n ∧
      (s.zeroCount = 0 ∨ (s.zeroCount = 1 ∧ I ≤ 2)) }

/-- Valid signatures in `(I, n)`, encompassing both coinciding-center and non-coinciding-center
dimension constraints up to `I` classes in ambient dimension `n`. -/
@[expose]
def validSignatures (I n : ℕ) : Set SpacingSignature :=
  { s | s.classCount ≤ I ∧
      ((s.dimSum ≤ n ∧ (s.zeroCount = 0 ∨ (s.zeroCount = 1 ∧ s.classCount ≤ 2))) ∨
        (1 ≤ s.posCount ∧ s.classCount + s.dimSum ≤ n + 2)) }

/-- Unfolding equation for `maxValidSignaturesNeq`. -/
theorem maxValidSignaturesNeq_def (I n : ℕ) :
    maxValidSignaturesNeq I n =
      { s | 1 ≤ s.posCount ∧ s.classCount = I ∧ 2 < I ∧ s.classCount + s.dimSum = n + 2 } := rfl

/-- Unfolding equation for `maxValidSignaturesEq`. -/
theorem maxValidSignaturesEq_def (I n : ℕ) :
    maxValidSignaturesEq I n =
      { s | s.IsFullySorted ∧ s.classCount = I ∧ 1 ≤ I ∧ s.dimSum = n ∧
          (s.zeroCount = 0 ∨ (s.zeroCount = 1 ∧ I ≤ 2)) } := rfl

/-- Unfolding equation for `validSignatures`. -/
theorem validSignatures_def (I n : ℕ) :
    validSignatures I n =
      { s | s.classCount ≤ I ∧
          ((s.dimSum ≤ n ∧ (s.zeroCount = 0 ∨ (s.zeroCount = 1 ∧ s.classCount ≤ 2))) ∨
            (1 ≤ s.posCount ∧ s.classCount + s.dimSum ≤ n + 2)) } := rfl

@[simp, grind =] theorem mem_maxValidSignaturesNeq_iff {I n : ℕ} {s : SpacingSignature} :
    s ∈ maxValidSignaturesNeq I n ↔
      1 ≤ s.posCount ∧ s.classCount = I ∧ 2 < I ∧ s.classCount + s.dimSum = n + 2 := Iff.rfl

@[simp, grind =] theorem mem_maxValidSignaturesEq_iff {I n : ℕ} {s : SpacingSignature} :
    s ∈ maxValidSignaturesEq I n ↔
      s.IsFullySorted ∧ s.classCount = I ∧ 1 ≤ I ∧ s.dimSum = n ∧
        (s.zeroCount = 0 ∨ (s.zeroCount = 1 ∧ I ≤ 2)) := Iff.rfl

@[simp, grind =] theorem mem_validSignatures_iff {I n : ℕ} {s : SpacingSignature} :
    s ∈ validSignatures I n ↔
      s.classCount ≤ I ∧
        ((s.dimSum ≤ n ∧ (s.zeroCount = 0 ∨ (s.zeroCount = 1 ∧ s.classCount ≤ 2))) ∨
          (1 ≤ s.posCount ∧ s.classCount + s.dimSum ≤ n + 2)) := Iff.rfl

/-- Decidable membership in `maxValidSignaturesNeq I n`. -/
instance instDecidableMemMaxValidSignaturesNeq (I n : ℕ) (s : SpacingSignature) :
    Decidable (s ∈ maxValidSignaturesNeq I n) := by
  rw [mem_maxValidSignaturesNeq_iff]; infer_instance

/-- Decidable membership in `maxValidSignaturesEq I n`. -/
instance instDecidableMemMaxValidSignaturesEq (I n : ℕ) (s : SpacingSignature) :
    Decidable (s ∈ maxValidSignaturesEq I n) := by rw [mem_maxValidSignaturesEq_iff]; infer_instance

/-- Decidable membership in `validSignatures I n`. -/
instance instDecidableMemValidSignatures (I n : ℕ) (s : SpacingSignature) :
    Decidable (s ∈ validSignatures I n) := by rw [mem_validSignatures_iff]; infer_instance

/-- Every maximal non-coinciding signature in `(I, n)` is a valid signature in `(I, n)`. -/
theorem maxValidSignaturesNeq_subset_validSignatures (I n : ℕ) :
    maxValidSignaturesNeq I n ⊆ validSignatures I n := by
  rintro s ⟨hpos, hcls, _, hsum⟩; exact ⟨hcls.le, Or.inr ⟨hpos, hsum.le⟩⟩

/-- Every maximal coinciding signature in `(I, n)` is a valid signature in `(I, n)`. -/
theorem maxValidSignaturesEq_subset_validSignatures (I n : ℕ) :
    maxValidSignaturesEq I n ⊆ validSignatures I n := by
  rintro s ⟨_, hcls, _, hdim, hzero⟩
  refine ⟨hcls.le, Or.inl ⟨hdim.le, ?_⟩⟩
  rcases hzero with h0 | ⟨h1, hI⟩
  · exact Or.inl h0
  · exact Or.inr ⟨h1, hcls.trans_le hI⟩

/-- At any fixed `(I, n)`, the coinciding and non-coinciding maximal signature sets are disjoint. -/
theorem disjoint_maxValidSignaturesEq_neq (I n : ℕ) :
    Disjoint (maxValidSignaturesEq I n) (maxValidSignaturesNeq I n) := by
  rw [Set.disjoint_iff]
  rintro s ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _⟩⟩; lia

/-- Membership in `maxValidSignaturesEq I n` uniquely determines both `I` and `n`. -/
theorem eq_of_mem_maxValidSignaturesEq {I n I' n' : ℕ} {s : SpacingSignature}
    (h : s ∈ maxValidSignaturesEq I n) (h' : s ∈ maxValidSignaturesEq I' n') :
    I = I' ∧ n = n' := by
  rcases h with ⟨_, hI, _, hn, _⟩; rcases h' with ⟨_, hI', _, hn', _⟩
  exact ⟨hI.symm.trans hI', hn.symm.trans hn'⟩

/-- Distinct parameter pairs `(I, n) ≠ (I', n')` have disjoint `maxValidSignaturesEq` sets. -/
theorem disjoint_maxValidSignaturesEq_of_ne {I n I' n' : ℕ} (hne : (I, n) ≠ (I', n')) :
    Disjoint (maxValidSignaturesEq I n) (maxValidSignaturesEq I' n') := by
  rw [Set.disjoint_iff]; rintro s ⟨h, h'⟩
  obtain ⟨rfl, rfl⟩ := eq_of_mem_maxValidSignaturesEq h h'; exact hne rfl

/-- Membership in `maxValidSignaturesNeq I n` uniquely determines both `I` and `n`. -/
theorem eq_of_mem_maxValidSignaturesNeq {I n I' n' : ℕ} {s : SpacingSignature}
    (h : s ∈ maxValidSignaturesNeq I n) (h' : s ∈ maxValidSignaturesNeq I' n') :
    I = I' ∧ n = n' := by
  rcases h with ⟨_, hI, _, hn⟩; rcases h' with ⟨_, hI', _, hn'⟩
  exact ⟨hI.symm.trans hI', by lia⟩

/-- Distinct parameter pairs `(I, n) ≠ (I', n')` have disjoint `maxValidSignaturesNeq` sets. -/
theorem disjoint_maxValidSignaturesNeq_of_ne {I n I' n' : ℕ} (hne : (I, n) ≠ (I', n')) :
    Disjoint (maxValidSignaturesNeq I n) (maxValidSignaturesNeq I' n') := by
  rw [Set.disjoint_iff]; rintro s ⟨h, h'⟩
  obtain ⟨rfl, rfl⟩ := eq_of_mem_maxValidSignaturesNeq h h'; exact hne rfl

/-! ### Overlap Witness `(0, [2, 1, 1])` and Naive Inequality Counterexample -/

/-- Concrete signature `(0, [2, 1, 1])`, which realizes both a coinciding maximal spacing in
`(I, n) = (3, 4)` and a non-coinciding maximal spacing in `(I, n) = (3, 5)`. -/
@[expose]
def sig0_211 : SpacingSignature where
  zeroCount := 0
  posDims := [2, 1, 1]
  pos_of_mem := by decide
  tail_sorted := by decide

@[simp] theorem sig0_211_zeroCount : sig0_211.zeroCount = 0 := rfl
@[simp] theorem sig0_211_posDims : sig0_211.posDims = [2, 1, 1] := rfl

/-- `sig0_211` belongs to both `maxValidSignaturesEq 3 4` and `maxValidSignaturesNeq 3 5`. -/
theorem sig0_211_mem_eq_and_neq :
    sig0_211 ∈ maxValidSignaturesEq 3 4 ∧ sig0_211 ∈ maxValidSignaturesNeq 3 5 := by decide

/-- For `sig0_211 ∈ maxValidSignaturesEq 3 4`, the non-coinciding inequality
`classCount + dimSum ≤ 4 + 2` is false (`3 + 4 = 7 > 6`), demonstrating why coinciding-center
maximal signatures with `I ≥ 3` do not satisfy `m + k + ∑ d_i ≤ n + 2`. -/
theorem not_naiveIneq_example_0_211 :
    sig0_211 ∈ maxValidSignaturesEq 3 4 ∧ ¬ (sig0_211.classCount + sig0_211.dimSum ≤ 4 + 2) := by
  decide

/-- Across all `(I, n)`, the union of coinciding maximal signatures and the union of non-coinciding
maximal signatures have nonempty intersection, witnessed by `sig0_211`. -/
theorem nonempty_inter_iUnion_maxValidSignatures :
    ((⋃ (I : ℕ) (n : ℕ), maxValidSignaturesEq I n) ∩
      (⋃ (I : ℕ) (n : ℕ), maxValidSignaturesNeq I n)).Nonempty := by
  refine ⟨sig0_211, ?_⟩; obtain ⟨heq, hneq⟩ := sig0_211_mem_eq_and_neq
  exact ⟨Set.mem_iUnion₂.mpr ⟨3, 4, heq⟩, Set.mem_iUnion₂.mpr ⟨3, 5, hneq⟩⟩

/-! ### Bijection Between Sorted Positive Lists and `Nat.Partition` -/

private lemma pos_of_mem_sort_parts {n : ℕ} (p : Nat.Partition n) :
    ∀ x ∈ p.parts.sort (· ≥ ·), 1 ≤ x := fun _ hx ↦
  p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)

private lemma sum_sort_parts {n : ℕ} (p : Nat.Partition n) :
    (p.parts.sort (· ≥ ·)).sum = n := by
  rw [← Multiset.sum_coe, Multiset.sort_eq p.parts (· ≥ ·), p.parts_sum]

private lemma sort_coe_eq_self {d : List ℕ} (hsort : d.Pairwise (· ≥ ·)) :
    (d : Multiset ℕ).sort (· ≥ ·) = d := by
  rw [Multiset.coe_sort]; exact List.mergeSort_eq_self (· ≥ ·) hsort

/-- Exact bijection between nonincreasing lists of positive integers summing to `n` and integer
partitions `Nat.Partition n`. -/
@[expose]
def sortedPosListEquivPartition (n : ℕ) :
    { d : List ℕ // (∀ x ∈ d, 1 ≤ x) ∧ d.Pairwise (· ≥ ·) ∧ d.sum = n } ≃ Nat.Partition n where
  toFun d :=
    { parts := (d.1 : Multiset ℕ)
      parts_pos := fun hx ↦ d.2.1 _ (Multiset.mem_coe.mp hx)
      parts_sum := by simpa using d.2.2.2 }
  invFun p :=
    ⟨p.parts.sort (· ≥ ·), fun _ hx ↦ p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx),
      Multiset.pairwise_sort p.parts (· ≥ ·),
      by rw [← Multiset.sum_coe, Multiset.sort_eq p.parts (· ≥ ·), p.parts_sum]⟩
  left_inv d := by ext1; exact sort_coe_eq_self d.2.2.1
  right_inv p := by ext1; exact Multiset.sort_eq p.parts (· ≥ ·)

@[simp] theorem sortedPosListEquivPartition_apply_parts (n : ℕ)
    (d : { d : List ℕ // (∀ x ∈ d, 1 ≤ x) ∧ d.Pairwise (· ≥ ·) ∧ d.sum = n }) :
    (sortedPosListEquivPartition n d).parts = (d.1 : Multiset ℕ) := rfl

@[simp] theorem sortedPosListEquivPartition_symm_apply_coe (n : ℕ) (p : Nat.Partition n) :
    ((sortedPosListEquivPartition n).symm p : List ℕ) = p.parts.sort (· ≥ ·) := rfl

/-! ### Computable Target-Sum Generators (Algorithms 1 & 2) -/

/-- Signature `(0, p.parts.sort (· ≥ ·))` associated to an integer partition `p : Nat.Partition N`.
-/
@[expose]
def sigOfPartition {N : ℕ} (p : Nat.Partition N) : SpacingSignature where
  zeroCount := 0
  posDims := p.parts.sort (· ≥ ·)
  pos_of_mem := fun _ hx ↦ p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
  tail_sorted := List.Pairwise.drop (Multiset.pairwise_sort p.parts (· ≥ ·))

@[simp] theorem sigOfPartition_zeroCount {N : ℕ} (p : Nat.Partition N) :
    (sigOfPartition p).zeroCount = 0 := rfl

@[simp] theorem sigOfPartition_posDims {N : ℕ} (p : Nat.Partition N) :
    (sigOfPartition p).posDims = p.parts.sort (· ≥ ·) := rfl

/-- Embedding of `Nat.Partition N` into `SpacingSignature` via `sigOfPartition`. -/
@[expose]
def sigOfPartitionEmb (N : ℕ) : Nat.Partition N ↪ SpacingSignature where
  toFun := sigOfPartition
  inj' p q h := by
    have hsort : p.parts.sort (· ≥ ·) = q.parts.sort (· ≥ ·) := congrArg SpacingSignature.posDims h
    apply Nat.Partition.ext
    rw [← Multiset.sort_eq p.parts (· ≥ ·), ← Multiset.sort_eq q.parts (· ≥ ·), hsort]

@[simp] theorem sigOfPartitionEmb_apply {N : ℕ} (p : Nat.Partition N) :
    sigOfPartitionEmb N p = sigOfPartition p := rfl

private lemma one_le_parts_card {n : ℕ} (hn : n ≠ 0) (p : Nat.Partition n) : 1 ≤ p.parts.card := by
  by_contra hlt
  have hemp : p.parts = 0 := Multiset.card_eq_zero.mp (by lia)
  have hsum := p.parts_sum; rw [hemp, Multiset.sum_zero] at hsum; exact hn hsum.symm

private lemma sigOfPartition_mem_maxEq {N : ℕ} (hN : N ≠ 0) (p : Nat.Partition N) :
    sigOfPartition p ∈ maxValidSignaturesEq p.parts.card N := by
  refine ⟨?_, ?_, one_le_parts_card hN p, ?_, Or.inl rfl⟩
  · simp [SpacingSignature.isFullySorted_iff, Multiset.pairwise_sort]
  · simp [SpacingSignature.classCount_def]
  · simp [SpacingSignature.dimSum_def, sum_sort_parts p]

private lemma sigOfPartition_totalSum {N : ℕ} (p : Nat.Partition N) :
    (sigOfPartition p).totalSum = N := by
  simp [SpacingSignature.totalSum_def, sum_sort_parts p]

/-- Computable generator returning the finite set of all coinciding-center maximal signatures
`s ∈ ⋃ I n, maxValidSignaturesEq I n` whose total sum `s.totalSum` equals `N`. -/
def genMaxSignaturesEqWithSum (N : ℕ) : Finset SpacingSignature :=
  if h0 : N = 0 then ∅ else
    let mOneSig : SpacingSignature :=
      if h1 : N = 1 then ⟨1, [], by simp, by simp⟩
      else ⟨1, [N - 1], fun x hx ↦ by simp only [List.mem_singleton] at hx; lia, by simp⟩
    insert mOneSig ((Finset.univ : Finset (Nat.Partition N)).map (sigOfPartitionEmb N))

/-- Soundness and completeness of `genMaxSignaturesEqWithSum`: a signature belongs to
`genMaxSignaturesEqWithSum N` if and only if it belongs to `maxValidSignaturesEq I n` for some
`(I, n)` and has `totalSum = N`. -/
theorem mem_genMaxSignaturesEqWithSum_iff (N : ℕ) (s : SpacingSignature) :
    s ∈ genMaxSignaturesEqWithSum N ↔
      (∃ I n, s ∈ maxValidSignaturesEq I n) ∧ s.totalSum = N := by
  unfold genMaxSignaturesEqWithSum
  split_ifs with h0 h1
  · subst h0; simp only [Finset.notMem_empty, false_iff, not_and]
    rintro ⟨I, n, _, _, _, _, _⟩ _; have := s.classCount_le_totalSum; lia
  · subst h1; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨p, rfl⟩)
      · refine ⟨⟨1, 0, ⟨?_, ?_, le_refl 1, ?_, Or.inr ⟨rfl, by decide⟩⟩⟩, by simp⟩ <;>
          simp [SpacingSignature.isFullySorted_iff, SpacingSignature.classCount_def,
            SpacingSignature.dimSum_def]
      · exact ⟨⟨p.parts.card, 1, sigOfPartition_mem_maxEq (by decide) p⟩, sigOfPartition_totalSum p⟩
    · rintro ⟨⟨I, n, hsort, hcls, hI, hdim, hzero⟩, htot⟩
      rw [SpacingSignature.totalSum_eq_zeroCount_add_dimSum, hdim] at htot
      rcases hzero with hz0 | ⟨hz1, _⟩
      · right
        have hdim' : s.dimSum = 1 := hdim.trans (by lia)
        refine ⟨sortedPosListEquivPartition 1 ⟨s.posDims, s.pos_of_mem, hsort, hdim'⟩, ?_⟩
        apply SpacingSignature.ext
        · simp [hz0]
        · rw [sigOfPartitionEmb_apply, sigOfPartition_posDims,
            sortedPosListEquivPartition_apply_parts]; exact sort_coe_eq_self hsort
      · left; have hnil : s.posDims = [] := (s.dimSum_eq_zero_iff).mp (hdim.trans (by lia))
        apply SpacingSignature.ext <;> simp [hz1, hnil]
  · simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨p, rfl⟩)
      · refine ⟨⟨2, N - 1, ⟨?_, ?_, by decide, ?_, Or.inr ⟨rfl, le_refl 2⟩⟩⟩, ?_⟩
        · simp [SpacingSignature.isFullySorted_iff]
        · simp [SpacingSignature.classCount_def]
        · simp [SpacingSignature.dimSum_def]
        · simp only [SpacingSignature.totalSum_mk, List.sum_singleton]; lia
      · exact ⟨⟨p.parts.card, N, sigOfPartition_mem_maxEq h0 p⟩, sigOfPartition_totalSum p⟩
    · rintro ⟨⟨I, n, hsort, hcls, _, hdim, hzero⟩, htot⟩
      rw [SpacingSignature.totalSum_eq_zeroCount_add_dimSum, hdim] at htot
      rcases hzero with hz0 | ⟨hz1, _⟩
      · right
        have hdim' : s.dimSum = N := hdim.trans (by lia)
        refine ⟨sortedPosListEquivPartition N ⟨s.posDims, s.pos_of_mem, hsort, hdim'⟩, ?_⟩
        apply SpacingSignature.ext
        · simp [hz0]
        · rw [sigOfPartitionEmb_apply, sigOfPartition_posDims,
            sortedPosListEquivPartition_apply_parts]; exact sort_coe_eq_self hsort
      · left
        have hlen1 : s.posDims.length = 1 := by
          have hne : s.posDims ≠ [] := fun hnil ↦ by
            have : s.dimSum = 0 := (s.dimSum_eq_zero_iff).mpr hnil; lia
          have hge1 : 1 ≤ s.posDims.length := List.length_pos_iff.mpr hne
          rw [SpacingSignature.classCount_def, hz1] at hcls; lia
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
        have hxn : x = N - 1 := by
          rw [SpacingSignature.dimSum_def, hx, List.sum_singleton] at hdim; lia
        apply SpacingSignature.ext <;> simp [hz1, hx, hxn]

private def mkNeqGenSig (m d₁ : ℕ) (hd₁ : 1 ≤ d₁) {r : ℕ} (p : Nat.Partition r) :
    SpacingSignature where
  zeroCount := m
  posDims := d₁ :: p.parts.sort (· ≥ ·)
  pos_of_mem := fun x hx ↦ by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hd₁
    · exact pos_of_mem_sort_parts p x hx
  tail_sorted := by simp [Multiset.pairwise_sort]

/-- Computable generator returning the finite set of all non-coinciding-center maximal signatures
`s ∈ ⋃ I n, maxValidSignaturesNeq I n` whose total sum `s.totalSum` equals `N`. -/
def genMaxSignaturesNeqWithSum (N : ℕ) : Finset SpacingSignature :=
  (Finset.Icc 0 (N - 1)).biUnion fun m ↦
    (Finset.Icc 1 (N - m)).attach.biUnion fun d₁ ↦
      ((Finset.univ : Finset (Nat.Partition (N - m - d₁.1))).filter
        fun p ↦ 2 ≤ m + p.parts.card).image
        fun p ↦ mkNeqGenSig m d₁.1 (Finset.mem_Icc.mp d₁.2).1 p

/-- Soundness and completeness of `genMaxSignaturesNeqWithSum`: a signature belongs to
`genMaxSignaturesNeqWithSum N` if and only if it belongs to `maxValidSignaturesNeq I n` for some
`(I, n)` and has `totalSum = N`. -/
theorem mem_genMaxSignaturesNeqWithSum_iff (N : ℕ) (s : SpacingSignature) :
    s ∈ genMaxSignaturesNeqWithSum N ↔
      (∃ I n, s ∈ maxValidSignaturesNeq I n) ∧ s.totalSum = N := by
  unfold genMaxSignaturesNeqWithSum
  simp only [Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and, Finset.mem_attach,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, Subtype.exists]
  constructor
  · rintro ⟨m, _, d₁, ⟨hd₁pos, hd₁le⟩, p, hcard, rfl⟩
    have htot : (mkNeqGenSig m d₁ hd₁pos p).totalSum = N := by
      simp only [mkNeqGenSig, SpacingSignature.totalSum_mk, List.sum_cons, sum_sort_parts]; lia
    refine ⟨⟨m + (1 + p.parts.card), m + p.parts.card + N - m - 1, ?_⟩, htot⟩
    simp only [mem_maxValidSignaturesNeq_iff, mkNeqGenSig, SpacingSignature.posCount_mk,
      List.length_cons, Multiset.length_sort, SpacingSignature.classCount_mk,
      SpacingSignature.dimSum_mk, List.sum_cons, sum_sort_parts]; lia
  · rintro ⟨⟨I, n, hpos, hcls, hIgt, hsum⟩, htot⟩
    cases hdims : s.posDims with
    | nil => rw [SpacingSignature.posCount_def, hdims, List.length_nil] at hpos; lia
    | cons d₁ tail =>
        have hd₁pos : 1 ≤ d₁ := s.pos_of_mem d₁ (by simp [hdims])
        have htp : ∀ x ∈ tail, 1 ≤ x := fun x hx ↦ s.pos_of_mem x (by simp [hdims, hx])
        have hts : tail.Pairwise (· ≥ ·) := by simpa [hdims] using s.tail_sorted
        have htot' : s.zeroCount + (d₁ + tail.sum) = N := by
          simpa [SpacingSignature.totalSum_def, hdims] using htot
        have htailsum : tail.sum = N - s.zeroCount - d₁ := by lia
        let p : Nat.Partition (N - s.zeroCount - d₁) :=
          sortedPosListEquivPartition (N - s.zeroCount - d₁) ⟨tail, htp, hts, htailsum⟩
        have hpcard : p.parts.card = tail.length := by simp [p]
        have hcls' : s.zeroCount + (1 + tail.length) = I := by
          simpa [SpacingSignature.classCount_def, hdims, Nat.add_comm 1 tail.length] using hcls
        refine ⟨s.zeroCount, by lia, d₁, ⟨hd₁pos, by lia⟩, p, by lia, ?_⟩
        apply SpacingSignature.ext
        · rfl
        · simp only [mkNeqGenSig, p, sortedPosListEquivPartition_apply_parts,
            sort_coe_eq_self hts, hdims]

/-! ### Computable Finset Enumerations by `(I, n)` and Ambient Dimension `n` -/

/-- All coinciding-center maximal signatures in ambient dimension `n` across all class counts `I`.
-/
def finsetAllMaxSignaturesEqInDim (n : ℕ) : Finset SpacingSignature :=
  (genMaxSignaturesEqWithSum n ∪ genMaxSignaturesEqWithSum (n + 1)).filter fun s ↦ s.dimSum = n

@[simp, grind =] theorem mem_finsetAllMaxSignaturesEqInDim_iff {n : ℕ} {s : SpacingSignature} :
    s ∈ finsetAllMaxSignaturesEqInDim n ↔ ∃ I, s ∈ maxValidSignaturesEq I n := by
  unfold finsetAllMaxSignaturesEqInDim
  simp only [Finset.mem_filter, Finset.mem_union, mem_genMaxSignaturesEqWithSum_iff]
  constructor
  · rintro ⟨(⟨⟨I, n', hs⟩, _⟩ | ⟨⟨I, n', hs⟩, _⟩), hdim⟩
    · exact ⟨I, (hs.2.2.2.1.symm.trans hdim) ▸ hs⟩
    · exact ⟨I, (hs.2.2.2.1.symm.trans hdim) ▸ hs⟩
  · rintro ⟨I, hs⟩
    have hdim : s.dimSum = n := hs.2.2.2.1
    refine ⟨?_, hdim⟩
    rcases hs.2.2.2.2 with hz0 | ⟨hz1, _⟩
    · exact Or.inl ⟨⟨I, n, hs⟩, by
        simp [SpacingSignature.totalSum_eq_zeroCount_add_dimSum, hz0, hdim]⟩
    · exact Or.inr ⟨⟨I, n, hs⟩, by
        rw [SpacingSignature.totalSum_eq_zeroCount_add_dimSum, hz1, hdim, Nat.add_comm]⟩

/-- Computable finite set of coinciding-center maximal signatures in `(I, n)`. -/
def finsetMaxValidSignaturesEq (I n : ℕ) : Finset SpacingSignature :=
  (finsetAllMaxSignaturesEqInDim n).filter fun s ↦ s.classCount = I

@[simp, grind =] theorem mem_finsetMaxValidSignaturesEq_iff {I n : ℕ} {s : SpacingSignature} :
    s ∈ finsetMaxValidSignaturesEq I n ↔ s ∈ maxValidSignaturesEq I n := by
  unfold finsetMaxValidSignaturesEq
  simp only [Finset.mem_filter, mem_finsetAllMaxSignaturesEqInDim_iff]
  constructor
  · rintro ⟨⟨I', hs⟩, hcls⟩; exact (hs.2.1.symm.trans hcls) ▸ hs
  · intro hs; exact ⟨⟨I, hs⟩, hs.2.1⟩

@[simp] theorem coe_finsetMaxValidSignaturesEq (I n : ℕ) :
    (finsetMaxValidSignaturesEq I n : Set SpacingSignature) = maxValidSignaturesEq I n := by
  ext s; exact mem_finsetMaxValidSignaturesEq_iff

/-- All non-coinciding-center maximal signatures in ambient dimension `n` across all class counts
`I`. -/
def finsetAllMaxSignaturesNeqInDim (n : ℕ) : Finset SpacingSignature :=
  ((Finset.range (n + 2)).biUnion genMaxSignaturesNeqWithSum).filter
    fun s ↦ s.classCount + s.dimSum = n + 2

@[simp, grind =] theorem mem_finsetAllMaxSignaturesNeqInDim_iff {n : ℕ} {s : SpacingSignature} :
    s ∈ finsetAllMaxSignaturesNeqInDim n ↔ ∃ I, s ∈ maxValidSignaturesNeq I n := by
  unfold finsetAllMaxSignaturesNeqInDim
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    mem_genMaxSignaturesNeqWithSum_iff]
  constructor
  · rintro ⟨⟨N, _, ⟨I, n', hs⟩, _⟩, hsum⟩
    have hn' := hs.2.2.2; exact ⟨I, (show n' = n by lia) ▸ hs⟩
  · rintro ⟨I, hs⟩
    have hsum : s.classCount + s.dimSum = n + 2 := hs.2.2.2
    have hpos : 1 ≤ s.posCount := hs.1
    have htotlt : s.totalSum < n + 2 := by
      have := s.classCount_eq_zeroCount_add_posCount
      have := s.totalSum_eq_zeroCount_add_dimSum; lia
    exact ⟨⟨s.totalSum, htotlt, ⟨I, n, hs⟩, rfl⟩, hsum⟩

/-- Computable finite set of non-coinciding-center maximal signatures in `(I, n)`. -/
def finsetMaxValidSignaturesNeq (I n : ℕ) : Finset SpacingSignature :=
  (finsetAllMaxSignaturesNeqInDim n).filter fun s ↦ s.classCount = I

@[simp, grind =] theorem mem_finsetMaxValidSignaturesNeq_iff {I n : ℕ} {s : SpacingSignature} :
    s ∈ finsetMaxValidSignaturesNeq I n ↔ s ∈ maxValidSignaturesNeq I n := by
  unfold finsetMaxValidSignaturesNeq
  simp only [Finset.mem_filter, mem_finsetAllMaxSignaturesNeqInDim_iff]
  constructor
  · rintro ⟨⟨I', hs⟩, hcls⟩; exact (hs.2.1.symm.trans hcls) ▸ hs
  · intro hs; exact ⟨⟨I, hs⟩, hs.2.1⟩

@[simp] theorem coe_finsetMaxValidSignaturesNeq (I n : ℕ) :
    (finsetMaxValidSignaturesNeq I n : Set SpacingSignature) = maxValidSignaturesNeq I n := by
  ext s; exact mem_finsetMaxValidSignaturesNeq_iff

/-- At any fixed ambient dimension `n`, the coinciding and non-coinciding maximal signature finsets
are disjoint across all class counts `I`. -/
theorem disjoint_finsetAllMaxSignaturesEqInDim_neq (n : ℕ) :
    Disjoint (finsetAllMaxSignaturesEqInDim n) (finsetAllMaxSignaturesNeqInDim n) := by
  rw [Finset.disjoint_left]; intro s heq hneq
  obtain ⟨I, heq⟩ := mem_finsetAllMaxSignaturesEqInDim_iff.mp heq
  obtain ⟨I', hneq⟩ := mem_finsetAllMaxSignaturesNeqInDim_iff.mp hneq
  have hII' : I = I' := heq.2.1.symm.trans hneq.2.1; subst hII'
  exact Set.disjoint_left.mp (disjoint_maxValidSignaturesEq_neq I n) heq hneq

/-- All maximal signatures (coinciding or non-coinciding) in ambient dimension `n`. -/
def finsetAllMaxSignaturesInDim (n : ℕ) : Finset SpacingSignature :=
  finsetAllMaxSignaturesEqInDim n ∪ finsetAllMaxSignaturesNeqInDim n

@[simp, grind =] theorem mem_finsetAllMaxSignaturesInDim_iff {n : ℕ} {s : SpacingSignature} :
    s ∈ finsetAllMaxSignaturesInDim n ↔
      (∃ I, s ∈ maxValidSignaturesEq I n) ∨ (∃ I, s ∈ maxValidSignaturesNeq I n) := by
  simp [finsetAllMaxSignaturesInDim]

/-- Total maximal signature count in ambient dimension `n` splits additively into coinciding plus
non-coinciding counts. -/
theorem card_finsetAllMaxSignaturesInDim (n : ℕ) :
    (finsetAllMaxSignaturesInDim n).card =
      (finsetAllMaxSignaturesEqInDim n).card + (finsetAllMaxSignaturesNeqInDim n).card :=
  Finset.card_union_of_disjoint (disjoint_finsetAllMaxSignaturesEqInDim_neq n)

/-! ### Partition-Function Counting Formulas -/

/-- Number of integer partitions $p(n)$, represented canonically as
`Fintype.card (Nat.Partition n)`. -/
abbrev partitionCount (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- For every ambient dimension `1 ≤ n`, the number of coinciding-center maximal signatures in
`ℝ^n` equals `1 + Fintype.card (Nat.Partition n)`. -/
theorem card_finsetAllMaxSignaturesEqInDim {n : ℕ} (hn : 1 ≤ n) :
    (finsetAllMaxSignaturesEqInDim n).card = 1 + Fintype.card (Nat.Partition n) := by
  let mOne : SpacingSignature :=
    ⟨1, [n], fun x hx ↦ by simp only [List.mem_singleton] at hx; lia, by simp⟩
  have hdecomp : finsetAllMaxSignaturesEqInDim n =
      insert mOne ((Finset.univ : Finset (Nat.Partition n)).map (sigOfPartitionEmb n)) := by
    ext s; simp only [mem_finsetAllMaxSignaturesEqInDim_iff, Finset.mem_insert, Finset.mem_map,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨I, hsort, hcls, _, hdim, hzero⟩
      rcases hzero with hz0 | ⟨hz1, _⟩
      · right
        refine ⟨sortedPosListEquivPartition n ⟨s.posDims, s.pos_of_mem, hsort, hdim⟩, ?_⟩
        apply SpacingSignature.ext
        · simp [hz0]
        · rw [sigOfPartitionEmb_apply, sigOfPartition_posDims,
            sortedPosListEquivPartition_apply_parts]; exact sort_coe_eq_self hsort
      · left
        have hlen1 : s.posDims.length = 1 := by
          have hne : s.posDims ≠ [] := fun hnil ↦ by
            have : s.dimSum = 0 := (s.dimSum_eq_zero_iff).mpr hnil; lia
          have hge1 : 1 ≤ s.posDims.length := List.length_pos_iff.mpr hne
          rw [SpacingSignature.classCount_def, hz1] at hcls; lia
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
        have hxn : x = n := by
          rw [SpacingSignature.dimSum_def, hx, List.sum_singleton] at hdim; exact hdim
        apply SpacingSignature.ext <;> simp [mOne, hz1, hx, hxn]
    · rintro (rfl | ⟨p, rfl⟩)
      · exact ⟨2, by simp [mOne]⟩
      · exact ⟨p.parts.card, sigOfPartition_mem_maxEq (Nat.ne_of_gt hn) p⟩
  have hnotMem : mOne ∉ (Finset.univ : Finset (Nat.Partition n)).map (sigOfPartitionEmb n) := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro p hp; have hz := congrArg SpacingSignature.zeroCount hp
    change (sigOfPartition p).zeroCount = mOne.zeroCount at hz; simp [mOne] at hz
  rw [hdecomp, Finset.card_insert_of_notMem hnotMem, Finset.card_map, Finset.card_univ,
    Nat.add_comm]

private def mkNeqDimSig (n t : ℕ) (p : Nat.Partition t) (M : ℕ)
    (hM : M ∈ Finset.Icc (max 2 p.parts.card) (n - t)) : SpacingSignature :=
  have : max 2 p.parts.card ≤ M ∧ M ≤ n - t := Finset.mem_Icc.mp hM
  mkNeqGenSig (M - p.parts.card) (n + 1 - t - M) (by lia) p

private def neqFiberFinset (n t : ℕ) (p : Nat.Partition t) : Finset SpacingSignature :=
  (Finset.Icc (max 2 p.parts.card) (n - t)).attach.image fun M ↦ mkNeqDimSig n t p M.1 M.2

private lemma card_neqFiberFinset {n t : ℕ} (ht : t < n) (p : Nat.Partition t) :
    (neqFiberFinset n t p).card = (n + 1 - t) - max 2 p.parts.card := by
  unfold neqFiberFinset; rw [Finset.card_image_of_injOn]
  · rw [Finset.card_attach, Nat.card_Icc]; lia
  · intro ⟨M₁, hM₁⟩ _ ⟨M₂, hM₂⟩ _ heq
    have hb₁ : p.parts.card ≤ M₁ := (max_le_iff.mp (Finset.mem_Icc.mp hM₁).1).2
    have hb₂ : p.parts.card ≤ M₂ := (max_le_iff.mp (Finset.mem_Icc.mp hM₂).1).2
    have hz : M₁ - p.parts.card = M₂ - p.parts.card := congrArg SpacingSignature.zeroCount heq
    ext; lia

private lemma params_of_mem_neqFiberFinset {n t : ℕ} {p : Nat.Partition t} {s : SpacingSignature}
    (hs : s ∈ neqFiberFinset n t p) :
    (s.posDims.drop 1).sum = t ∧ s.posDims.drop 1 = p.parts.sort (· ≥ ·) := by
  unfold neqFiberFinset at hs
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hs
  rcases hs with ⟨M, hM, rfl⟩; simp [mkNeqDimSig, mkNeqGenSig, sum_sort_parts]

/-- Exact counting formula for non-coinciding-center maximal signatures in `ℝ^n` valid for **every**
`n : ℕ`: choosing the sorted non-inner tail partition `p : Nat.Partition t` (`t < n`) leaves
`(n + 1 - t) - max 2 p.parts.card` valid choices for `(zeroCount, d_1)`. -/
theorem card_finsetAllMaxSignaturesNeqInDim (n : ℕ) :
    (finsetAllMaxSignaturesNeqInDim n).card =
      ∑ t ∈ Finset.range n, ∑ p : Nat.Partition t, ((n + 1 - t) - max 2 p.parts.card) := by
  have hdecomp : finsetAllMaxSignaturesNeqInDim n =
      (Finset.range n).biUnion fun t ↦
        (Finset.univ : Finset (Nat.Partition t)).biUnion fun p ↦ neqFiberFinset n t p := by
    ext s; simp only [mem_finsetAllMaxSignaturesNeqInDim_iff, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨I, hpos, hcls, hIgt, hsum⟩
      cases hdims : s.posDims with
      | nil => rw [SpacingSignature.posCount_def, hdims, List.length_nil] at hpos; lia
      | cons d₁ tail =>
          have hd₁pos : 1 ≤ d₁ := s.pos_of_mem d₁ (by simp [hdims])
          have htp : ∀ x ∈ tail, 1 ≤ x := fun x hx ↦ s.pos_of_mem x (by simp [hdims, hx])
          have hts : tail.Pairwise (· ≥ ·) := by simpa [hdims] using s.tail_sorted
          let t : ℕ := tail.sum
          let p : Nat.Partition t := sortedPosListEquivPartition t ⟨tail, htp, hts, rfl⟩
          have hpcard : p.parts.card = tail.length := by simp [p]
          let M : ℕ := s.zeroCount + p.parts.card
          have hclsM : s.classCount = M + 1 := by
            simp only [SpacingSignature.classCount_def, hdims, List.length_cons, M, hpcard]; lia
          have hdimt : s.dimSum = d₁ + t := by simp [SpacingSignature.dimSum_def, hdims, t]
          have hMmem : M ∈ Finset.Icc (max 2 p.parts.card) (n - t) :=
            Finset.mem_Icc.mpr ⟨max_le (by lia) (Nat.le_add_left _ _), by lia⟩
          refine ⟨t, by lia, p, ?_⟩
          unfold neqFiberFinset
          simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          refine ⟨M, hMmem, ?_⟩
          apply SpacingSignature.ext
          · simp [mkNeqDimSig, mkNeqGenSig, M]
          · have hd₁eq : n + 1 - t - M = d₁ := by lia
            simp only [mkNeqDimSig, mkNeqGenSig, p, sortedPosListEquivPartition_apply_parts,
              sort_coe_eq_self hts, hdims, hd₁eq]
    · rintro ⟨t, htlt, p, hs⟩
      unfold neqFiberFinset at hs
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hs
      rcases hs with ⟨M, hM, rfl⟩
      obtain ⟨hMlo, hMhi⟩ := Finset.mem_Icc.mp hM
      have := (max_le_iff.mp hMlo).1; have := (max_le_iff.mp hMlo).2
      refine ⟨M + 1, ?_⟩
      simp only [mem_maxValidSignaturesNeq_iff, mkNeqDimSig, mkNeqGenSig,
        SpacingSignature.posCount_mk, List.length_cons, Multiset.length_sort,
        SpacingSignature.classCount_mk, SpacingSignature.dimSum_mk, List.sum_cons, sum_sort_parts]
      lia
  rw [hdecomp, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun p _ ↦ card_neqFiberFinset (Finset.mem_range.mp ht) p
    · intro p₁ _ p₂ _ hpne
      change Disjoint (neqFiberFinset n t p₁) (neqFiberFinset n t p₂)
      rw [Finset.disjoint_left]; intro s hs₁ hs₂
      have h₁ := (params_of_mem_neqFiberFinset hs₁).2
      have h₂ := (params_of_mem_neqFiberFinset hs₂).2
      apply hpne; apply Nat.Partition.ext
      rw [← Multiset.sort_eq p₁.parts (· ≥ ·), ← Multiset.sort_eq p₂.parts (· ≥ ·), ← h₁, h₂]
  · intro t₁ _ t₂ _ htne; change Disjoint _ _; rw [Finset.disjoint_left]; intro s hs₁ hs₂
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hs₁ hs₂
    rcases hs₁ with ⟨p₁, hs₁⟩; rcases hs₂ with ⟨p₂, hs₂⟩
    exact htne
      ((params_of_mem_neqFiberFinset hs₁).1.symm.trans (params_of_mem_neqFiberFinset hs₂).1)

/-! ### Low-Dimension Partition Counts, Tables (`Sum ≤ 4`), and `ℝ^0` through `ℝ^4` Enumerations -/

private lemma sorted_pos_list_sum_zero {d : List ℕ} (hp : ∀ x ∈ d, 1 ≤ x) :
    d.sum = 0 ↔ d = [] := by
  cases d with
  | nil => simp
  | cons a t => have := hp a List.mem_cons_self; simp; lia

private lemma sorted_pos_list_sum_one {d : List ℕ} (hp : ∀ x ∈ d, 1 ≤ x) :
    d.sum = 1 ↔ d = [1] := by
  rcases d with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · simp
  · have := hp a (by simp); have := hp b (by simp); simp; lia

private lemma sorted_pos_list_sum_two {d : List ℕ} (hp : ∀ x ∈ d, 1 ≤ x)
    (hs : d.Pairwise (· ≥ ·)) : d.sum = 2 ↔ d = [2] ∨ d = [1, 1] := by
  constructor
  · intro h
    rcases d with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp at h
    · left; simp only [List.sum_cons, List.sum_nil, add_zero] at h; simp [h]
    · have := hp a (by simp); have := hp b (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero] at h
      right; simp only [List.cons.injEq, and_true]; lia
    · have := hp a (by simp); have := hp b (by simp); have := hp c (by simp)
      simp only [List.sum_cons] at h; lia
  · rintro (rfl | rfl) <;> rfl

private lemma sorted_pos_list_sum_three {d : List ℕ} (hp : ∀ x ∈ d, 1 ≤ x)
    (hs : d.Pairwise (· ≥ ·)) :
    d.sum = 3 ↔ d = [3] ∨ d = [2, 1] ∨ d = [1, 1, 1] := by
  constructor
  · intro h
    rcases d with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, t⟩⟩⟩⟩
    · simp at h
    · left; simp only [List.sum_cons, List.sum_nil, add_zero] at h; simp [h]
    · have := hp a (by simp); have := hp b (by simp); have : a ≥ b := by simpa using hs
      simp only [List.sum_cons, List.sum_nil, add_zero] at h
      right; left; simp only [List.cons.injEq, and_true]; lia
    · have := hp a (by simp); have := hp b (by simp); have := hp c (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero] at h
      right; right; simp only [List.cons.injEq, and_true]; lia
    · have := hp a (by simp); have := hp b (by simp); have := hp c (by simp)
      have := hp e (by simp); simp only [List.sum_cons] at h; lia
  · rintro (rfl | rfl | rfl) <;> rfl

private lemma sorted_pos_list_sum_four {d : List ℕ} (hp : ∀ x ∈ d, 1 ≤ x)
    (hs : d.Pairwise (· ≥ ·)) :
    d.sum = 4 ↔
      d = [4] ∨ d = [3, 1] ∨ d = [2, 2] ∨ d = [2, 1, 1] ∨ d = [1, 1, 1, 1] := by
  constructor
  · intro h
    rcases d with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩
    · simp at h
    · left; simp only [List.sum_cons, List.sum_nil, add_zero] at h; simp [h]
    · have := hp a (by simp); have := hp b (by simp); have : a ≥ b := by simpa using hs
      simp only [List.sum_cons, List.sum_nil, add_zero] at h
      rcases (show (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) by lia) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have := hp a (by simp); have := hp b (by simp); have := hp c (by simp)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hs
      simp only [List.sum_cons, List.sum_nil, add_zero] at h
      right; right; right; left; simp only [List.cons.injEq, and_true]; lia
    · have := hp a (by simp); have := hp b (by simp); have := hp c (by simp)
      have := hp e (by simp); simp only [List.sum_cons, List.sum_nil, add_zero] at h
      right; right; right; right; simp only [List.cons.injEq, and_true]; lia
    · have := hp a (by simp); have := hp b (by simp); have := hp c (by simp)
      have := hp e (by simp); have := hp f (by simp)
      simp only [List.sum_cons] at h; lia
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> rfl

private lemma mem_map_sigOfPartitionEmb_iff {N : ℕ} {s : SpacingSignature} :
    s ∈ (Finset.univ : Finset (Nat.Partition N)).map (sigOfPartitionEmb N) ↔
      s.zeroCount = 0 ∧ s.IsFullySorted ∧ s.dimSum = N := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, rfl⟩; simp [SpacingSignature.dimSum_def, sum_sort_parts p, Multiset.pairwise_sort]
  · rintro ⟨hz0, hsort, hdim⟩
    refine ⟨sortedPosListEquivPartition N ⟨s.posDims, s.pos_of_mem, hsort, hdim⟩, ?_⟩
    apply SpacingSignature.ext
    · simp [hz0]
    · rw [sigOfPartitionEmb_apply, sigOfPartition_posDims,
        sortedPosListEquivPartition_apply_parts]
      exact sort_coe_eq_self hsort

private lemma card_partition_zero : Fintype.card (Nat.Partition 0) = 1 := Fintype.card_unique
private lemma card_partition_one : Fintype.card (Nat.Partition 1) = 1 := Fintype.card_unique

private lemma map_sigOfPartitionEmb_two :
    (Finset.univ : Finset (Nat.Partition 2)).map (sigOfPartitionEmb 2) =
      {⟨0, [2], by decide, by decide⟩, ⟨0, [1, 1], by decide, by decide⟩} := by
  ext s; rw [mem_map_sigOfPartitionEmb_iff]
  simp only [SpacingSignature.isFullySorted_iff, SpacingSignature.dimSum_def, Finset.mem_insert,
    Finset.mem_singleton, SpacingSignature.ext_iff]
  constructor
  · rintro ⟨hz0, hsort, hsum⟩
    rcases (sorted_pos_list_sum_two s.pos_of_mem hsort).mp hsum with hd | hd
    · exact Or.inl ⟨hz0, hd⟩
    · exact Or.inr ⟨hz0, hd⟩
  · rintro (⟨hz0, hd⟩ | ⟨hz0, hd⟩) <;> simp [hz0, hd]

private lemma card_partition_two : Fintype.card (Nat.Partition 2) = 2 := by
  rw [← Finset.card_univ, ← Finset.card_map (sigOfPartitionEmb 2), map_sigOfPartitionEmb_two]
  decide

private lemma map_sigOfPartitionEmb_three :
    (Finset.univ : Finset (Nat.Partition 3)).map (sigOfPartitionEmb 3) =
      {⟨0, [3], by decide, by decide⟩, ⟨0, [2, 1], by decide, by decide⟩,
       ⟨0, [1, 1, 1], by decide, by decide⟩} := by
  ext s; rw [mem_map_sigOfPartitionEmb_iff]
  simp only [SpacingSignature.isFullySorted_iff, SpacingSignature.dimSum_def, Finset.mem_insert,
    Finset.mem_singleton, SpacingSignature.ext_iff]
  constructor
  · rintro ⟨hz0, hsort, hsum⟩
    rcases (sorted_pos_list_sum_three s.pos_of_mem hsort).mp hsum with hd | hd | hd
    · exact Or.inl ⟨hz0, hd⟩
    · exact Or.inr (Or.inl ⟨hz0, hd⟩)
    · exact Or.inr (Or.inr ⟨hz0, hd⟩)
  · rintro (⟨hz0, hd⟩ | ⟨hz0, hd⟩ | ⟨hz0, hd⟩) <;> simp [hz0, hd]

private lemma card_partition_three : Fintype.card (Nat.Partition 3) = 3 := by
  rw [← Finset.card_univ, ← Finset.card_map (sigOfPartitionEmb 3), map_sigOfPartitionEmb_three]
  decide

private lemma map_sigOfPartitionEmb_four :
    (Finset.univ : Finset (Nat.Partition 4)).map (sigOfPartitionEmb 4) =
      {⟨0, [4], by decide, by decide⟩, ⟨0, [3, 1], by decide, by decide⟩,
       ⟨0, [2, 2], by decide, by decide⟩, ⟨0, [2, 1, 1], by decide, by decide⟩,
       ⟨0, [1, 1, 1, 1], by decide, by decide⟩} := by
  ext s; rw [mem_map_sigOfPartitionEmb_iff]
  simp only [SpacingSignature.isFullySorted_iff, SpacingSignature.dimSum_def, Finset.mem_insert,
    Finset.mem_singleton, SpacingSignature.ext_iff]
  constructor
  · rintro ⟨hz0, hsort, hsum⟩
    rcases (sorted_pos_list_sum_four s.pos_of_mem hsort).mp hsum with hd | hd | hd | hd | hd
    · exact Or.inl ⟨hz0, hd⟩
    · exact Or.inr (Or.inl ⟨hz0, hd⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hz0, hd⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz0, hd⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hz0, hd⟩)))
  · rintro (⟨hz0, hd⟩ | ⟨hz0, hd⟩ | ⟨hz0, hd⟩ | ⟨hz0, hd⟩ | ⟨hz0, hd⟩) <;> simp [hz0, hd]

private lemma card_partition_four : Fintype.card (Nat.Partition 4) = 5 := by
  rw [← Finset.card_univ, ← Finset.card_map (sigOfPartitionEmb 4), map_sigOfPartitionEmb_four]
  decide

/-- Exact coinciding maximal signatures in `ℝ^0`: `{⟨1, []⟩}`. -/
theorem finsetAllMaxSignaturesEqInDim_zero :
    finsetAllMaxSignaturesEqInDim 0 = {⟨1, [], by decide, by decide⟩} := by
  ext s; simp only [mem_finsetAllMaxSignaturesEqInDim_iff, mem_maxValidSignaturesEq_iff,
    Finset.mem_singleton, SpacingSignature.ext_iff]
  constructor
  · rintro ⟨I, _, hcls, _, hdim, _⟩
    have hd : s.posDims = [] := (s.dimSum_eq_zero_iff).mp hdim
    rw [SpacingSignature.classCount_def, hd, List.length_nil, add_zero] at hcls; exact ⟨by lia, hd⟩
  · rintro ⟨hz, hd⟩; exact ⟨1, by simp [SpacingSignature.isFullySorted_iff,
      SpacingSignature.classCount_def, SpacingSignature.dimSum_def, hz, hd]⟩

/-- There are no non-coinciding maximal signatures in `ℝ^0`. -/
theorem finsetAllMaxSignaturesNeqInDim_zero : finsetAllMaxSignaturesNeqInDim 0 = ∅ := by
  ext s; simp only [mem_finsetAllMaxSignaturesNeqInDim_iff, mem_maxValidSignaturesNeq_iff,
    Finset.notMem_empty, iff_false, not_exists]; intro I ⟨_, _, _, _⟩; lia

/-- Cardinalities `(Eq, Neq, Total) = (1, 0, 1)` in `ℝ^0`. -/
theorem card_maxSignatures_dim_zero :
    (finsetAllMaxSignaturesEqInDim 0).card = 1 ∧
      (finsetAllMaxSignaturesNeqInDim 0).card = 0 ∧
      (finsetAllMaxSignaturesInDim 0).card = 1 := by
  rw [card_finsetAllMaxSignaturesInDim, finsetAllMaxSignaturesEqInDim_zero,
    finsetAllMaxSignaturesNeqInDim_zero]; decide

/-- Exact coinciding maximal signatures in `ℝ^1`: `{⟨1, [1]⟩, ⟨0, [1]⟩}`. -/
theorem finsetAllMaxSignaturesEqInDim_one :
    finsetAllMaxSignaturesEqInDim 1 =
      {⟨1, [1], by decide, by decide⟩, ⟨0, [1], by decide, by decide⟩} := by
  ext s; simp only [mem_finsetAllMaxSignaturesEqInDim_iff, mem_maxValidSignaturesEq_iff,
    Finset.mem_insert, Finset.mem_singleton, SpacingSignature.ext_iff]
  constructor
  · rintro ⟨I, _, _, _, hdim, hzero⟩
    have hd : s.posDims = [1] := (sorted_pos_list_sum_one s.pos_of_mem).mp hdim
    rcases hzero with hz0 | ⟨hz1, _⟩
    · exact Or.inr ⟨hz0, hd⟩
    · exact Or.inl ⟨hz1, hd⟩
  · rintro (⟨hz, hd⟩ | ⟨hz, hd⟩)
    · exact ⟨2, by simp [SpacingSignature.isFullySorted_iff, SpacingSignature.classCount_def,
        SpacingSignature.dimSum_def, hz, hd]⟩
    · exact ⟨1, by simp [SpacingSignature.isFullySorted_iff, SpacingSignature.classCount_def,
        SpacingSignature.dimSum_def, hz, hd]⟩

/-- There are no non-coinciding maximal signatures in `ℝ^1`. -/
theorem finsetAllMaxSignaturesNeqInDim_one : finsetAllMaxSignaturesNeqInDim 1 = ∅ := by
  ext s; simp only [mem_finsetAllMaxSignaturesNeqInDim_iff, mem_maxValidSignaturesNeq_iff,
    Finset.notMem_empty, iff_false, not_exists]
  intro I ⟨_, _, _, _⟩; have := s.posCount_le_dimSum; lia

/-- Cardinalities `(Eq, Neq, Total) = (2, 0, 2)` in `ℝ^1`. -/
theorem card_maxSignatures_dim_one :
    (finsetAllMaxSignaturesEqInDim 1).card = 2 ∧
      (finsetAllMaxSignaturesNeqInDim 1).card = 0 ∧
      (finsetAllMaxSignaturesInDim 1).card = 2 := by
  rw [card_finsetAllMaxSignaturesInDim, finsetAllMaxSignaturesEqInDim_one,
    finsetAllMaxSignaturesNeqInDim_one]; decide

/-- Exact coinciding maximal signatures in `ℝ^2`: `{⟨1, [2]⟩, ⟨0, [2]⟩, ⟨0, [1, 1]⟩}`. -/
theorem finsetAllMaxSignaturesEqInDim_two :
    finsetAllMaxSignaturesEqInDim 2 =
      {⟨1, [2], by decide, by decide⟩, ⟨0, [2], by decide, by decide⟩,
       ⟨0, [1, 1], by decide, by decide⟩} := by
  ext s; simp only [mem_finsetAllMaxSignaturesEqInDim_iff, mem_maxValidSignaturesEq_iff,
    Finset.mem_insert, Finset.mem_singleton, SpacingSignature.ext_iff]
  constructor
  · rintro ⟨I, hsort, hcls, _, hdim, hzero⟩
    rcases (sorted_pos_list_sum_two s.pos_of_mem hsort).mp hdim with hd | hd
    · rcases hzero with hz0 | ⟨hz1, _⟩
      · exact Or.inr (Or.inl ⟨hz0, hd⟩)
      · exact Or.inl ⟨hz1, hd⟩
    · rcases hzero with hz0 | ⟨hz1, _⟩
      · exact Or.inr (Or.inr ⟨hz0, hd⟩)
      · rw [SpacingSignature.classCount_def, hz1, hd, List.length_cons,
          List.length_singleton] at hcls; lia
  · rintro (⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩)
    · exact ⟨2, by simp [SpacingSignature.isFullySorted_iff, SpacingSignature.classCount_def,
        SpacingSignature.dimSum_def, hz, hd]⟩
    · exact ⟨1, by simp [SpacingSignature.isFullySorted_iff, SpacingSignature.classCount_def,
        SpacingSignature.dimSum_def, hz, hd]⟩
    · exact ⟨2, by simp [SpacingSignature.isFullySorted_iff, SpacingSignature.classCount_def,
        SpacingSignature.dimSum_def, hz, hd]⟩

/-- Exact non-coinciding maximal signatures in `ℝ^2`: `{⟨2, [1]⟩}`. -/
theorem finsetAllMaxSignaturesNeqInDim_two :
    finsetAllMaxSignaturesNeqInDim 2 = {⟨2, [1], by decide, by decide⟩} := by
  ext s; simp only [mem_finsetAllMaxSignaturesNeqInDim_iff, mem_maxValidSignaturesNeq_iff,
    Finset.mem_singleton, SpacingSignature.ext_iff]
  constructor
  · rintro ⟨I, _, hcls, _, hsum⟩
    have := s.posCount_le_dimSum; have hdim1 : s.dimSum = 1 := by lia
    have hd : s.posDims = [1] := (sorted_pos_list_sum_one s.pos_of_mem).mp hdim1
    rw [SpacingSignature.classCount_def, SpacingSignature.dimSum_def, hd] at hsum
    exact ⟨by simp at hsum; lia, hd⟩
  · rintro ⟨hz, hd⟩; exact ⟨3, by simp [SpacingSignature.posCount_def,
      SpacingSignature.classCount_def, SpacingSignature.dimSum_def, hz, hd]⟩

/-- Cardinalities `(Eq, Neq, Total) = (3, 1, 4)` in `ℝ^2`. -/
theorem card_maxSignatures_dim_two :
    (finsetAllMaxSignaturesEqInDim 2).card = 3 ∧
      (finsetAllMaxSignaturesNeqInDim 2).card = 1 ∧
      (finsetAllMaxSignaturesInDim 2).card = 4 := by
  rw [card_finsetAllMaxSignaturesInDim, finsetAllMaxSignaturesEqInDim_two,
    finsetAllMaxSignaturesNeqInDim_two]; decide

/-- Exact coinciding maximal signatures in `ℝ^3`:
`{⟨1, [3]⟩, ⟨0, [3]⟩, ⟨0, [2, 1]⟩, ⟨0, [1, 1, 1]⟩}`. -/
theorem finsetAllMaxSignaturesEqInDim_three :
    finsetAllMaxSignaturesEqInDim 3 =
      {⟨1, [3], by decide, by decide⟩, ⟨0, [3], by decide, by decide⟩,
       ⟨0, [2, 1], by decide, by decide⟩, ⟨0, [1, 1, 1], by decide, by decide⟩} := by
  ext s; simp only [mem_finsetAllMaxSignaturesEqInDim_iff, mem_maxValidSignaturesEq_iff,
    Finset.mem_insert, Finset.mem_singleton, SpacingSignature.ext_iff]
  constructor
  · rintro ⟨I, hsort, hcls, _, hdim, hzero⟩
    rcases (sorted_pos_list_sum_three s.pos_of_mem hsort).mp hdim with hd | hd | hd
    · rcases hzero with hz0 | ⟨hz1, _⟩
      · exact Or.inr (Or.inl ⟨hz0, hd⟩)
      · exact Or.inl ⟨hz1, hd⟩
    · rcases hzero with hz0 | ⟨hz1, _⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hz0, hd⟩))
      · rw [SpacingSignature.classCount_def, hz1, hd, List.length_cons,
          List.length_singleton] at hcls; lia
    · rcases hzero with hz0 | ⟨hz1, _⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hz0, hd⟩))
      · rw [SpacingSignature.classCount_def, hz1, hd, List.length_cons, List.length_cons,
          List.length_singleton] at hcls; lia
  · rintro (⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩)
    · exact ⟨2, by simp [SpacingSignature.isFullySorted_iff, SpacingSignature.classCount_def,
        SpacingSignature.dimSum_def, hz, hd]⟩
    · exact ⟨1, by simp [SpacingSignature.isFullySorted_iff, SpacingSignature.classCount_def,
        SpacingSignature.dimSum_def, hz, hd]⟩
    · exact ⟨2, by simp [SpacingSignature.isFullySorted_iff, SpacingSignature.classCount_def,
        SpacingSignature.dimSum_def, hz, hd]⟩
    · exact ⟨3, by simp [SpacingSignature.isFullySorted_iff, SpacingSignature.classCount_def,
        SpacingSignature.dimSum_def, hz, hd]⟩

private lemma neq_cons_tail_bounds {s : SpacingSignature} {I n d₁ : ℕ} {tail : List ℕ}
    (hs : s ∈ maxValidSignaturesNeq I n) (hdims : s.posDims = d₁ :: tail) :
    1 ≤ d₁ ∧ (∀ x ∈ tail, 1 ≤ x) ∧ tail.Pairwise (· ≥ ·) ∧ tail.length ≤ tail.sum ∧
      3 ≤ s.zeroCount + (1 + tail.length) ∧
      s.zeroCount + (1 + tail.length) + (d₁ + tail.sum) = n + 2 := by
  rcases hs with ⟨_, hcls, hI, hsum⟩
  have htailpos : ∀ x ∈ tail, 1 ≤ x := fun x hx ↦ s.pos_of_mem x (by simp [hdims, hx])
  refine ⟨s.pos_of_mem d₁ (by simp [hdims]), htailpos, by simpa [hdims] using s.tail_sorted,
    SpacingSignature.list_length_le_sum_of_one_le htailpos, ?_, ?_⟩
  · simp only [SpacingSignature.classCount_def, hdims, List.length_cons] at hcls; lia
  · simp only [SpacingSignature.classCount_def, SpacingSignature.dimSum_def, hdims,
      List.length_cons, List.sum_cons] at hsum; lia

/-- Exact non-coinciding maximal signatures in `ℝ^3`: `{⟨3, [1]⟩, ⟨2, [2]⟩, ⟨1, [1, 1]⟩}`. -/
theorem finsetAllMaxSignaturesNeqInDim_three :
    finsetAllMaxSignaturesNeqInDim 3 =
      {⟨3, [1], by decide, by decide⟩, ⟨2, [2], by decide, by decide⟩,
       ⟨1, [1, 1], by decide, by decide⟩} := by
  ext s; simp only [mem_finsetAllMaxSignaturesNeqInDim_iff, mem_maxValidSignaturesNeq_iff,
    Finset.mem_insert, Finset.mem_singleton, SpacingSignature.ext_iff]
  constructor
  · rintro ⟨I, hs⟩
    cases hdims : s.posDims with
    | nil => have hpos := hs.1; rw [SpacingSignature.posCount_def, hdims] at hpos; simp at hpos
    | cons d₁ tail =>
        obtain ⟨hd₁, htp, _, hlen, h3, hsum⟩ := neq_cons_tail_bounds hs hdims
        rcases (show tail.sum = 0 ∨ tail.sum = 1 by lia) with ht | ht
        · obtain rfl := (sorted_pos_list_sum_zero htp).mp ht; simp at h3 hsum
          rcases (show (s.zeroCount = 3 ∧ d₁ = 1) ∨ (s.zeroCount = 2 ∧ d₁ = 2) by lia) with
            ⟨hz, hd⟩ | ⟨hz, hd⟩
          · exact Or.inl ⟨hz, by simp [hd]⟩
          · exact Or.inr (Or.inl ⟨hz, by simp [hd]⟩)
        · obtain rfl := (sorted_pos_list_sum_one htp).mp ht; simp at hsum
          exact Or.inr (Or.inr ⟨by lia, by simp [show d₁ = 1 by lia]⟩)
  · rintro (⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩)
    · exact ⟨4, by simp [SpacingSignature.posCount_def, SpacingSignature.classCount_def,
        SpacingSignature.dimSum_def, hz, hd]⟩
    · exact ⟨3, by simp [SpacingSignature.posCount_def, SpacingSignature.classCount_def,
        SpacingSignature.dimSum_def, hz, hd]⟩
    · exact ⟨3, by simp [SpacingSignature.posCount_def, SpacingSignature.classCount_def,
        SpacingSignature.dimSum_def, hz, hd]⟩

/-- Cardinalities `(Eq, Neq, Total) = (4, 3, 7)` in `ℝ^3`. -/
theorem card_maxSignatures_dim_three :
    (finsetAllMaxSignaturesEqInDim 3).card = 4 ∧
      (finsetAllMaxSignaturesNeqInDim 3).card = 3 ∧
      (finsetAllMaxSignaturesInDim 3).card = 7 := by
  rw [card_finsetAllMaxSignaturesInDim, finsetAllMaxSignaturesEqInDim_three,
    finsetAllMaxSignaturesNeqInDim_three]; decide

/-- All coinciding-center maximal signatures with `totalSum ≤ 4` (15 signatures). -/
def table1SignaturesEqLeFour : Finset SpacingSignature :=
  (Finset.Icc 1 4).biUnion genMaxSignaturesEqWithSum

/-- Verification of the 15 coinciding-center maximal signatures of sum at most `4`. -/
theorem card_table1SignaturesEqLeFour : table1SignaturesEqLeFour.card = 15 := by
  have h1 : genMaxSignaturesEqWithSum 1 =
      {⟨1, [], by decide, by decide⟩, ⟨0, [1], by decide, by decide⟩} := by
    ext s; rw [mem_genMaxSignaturesEqWithSum_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, SpacingSignature.ext_iff]
    constructor
    · rintro ⟨⟨I, n, _, hcls, _, hdim, hzero⟩, htot⟩
      rw [SpacingSignature.totalSum_eq_zeroCount_add_dimSum] at htot
      rcases hzero with hz0 | ⟨hz1, _⟩
      · have hdim1 : s.dimSum = 1 := by lia
        exact Or.inr ⟨hz0, (sorted_pos_list_sum_one s.pos_of_mem).mp hdim1⟩
      · have hdim0 : s.dimSum = 0 := by lia
        exact Or.inl ⟨hz1, (s.dimSum_eq_zero_iff).mp hdim0⟩
    · rintro (⟨hz, hd⟩ | ⟨hz, hd⟩)
      · exact ⟨⟨1, 0, by simp [SpacingSignature.isFullySorted_iff, SpacingSignature.classCount_def,
          SpacingSignature.dimSum_def, hz, hd]⟩, by simp [SpacingSignature.totalSum_def, hz, hd]⟩
      · exact ⟨⟨1, 1, by simp [SpacingSignature.isFullySorted_iff, SpacingSignature.classCount_def,
          SpacingSignature.dimSum_def, hz, hd]⟩, by simp [SpacingSignature.totalSum_def, hz, hd]⟩
  have h2 : genMaxSignaturesEqWithSum 2 =
      {⟨1, [1], by decide, by decide⟩, ⟨0, [2], by decide, by decide⟩,
       ⟨0, [1, 1], by decide, by decide⟩} := by
    rw [show genMaxSignaturesEqWithSum 2 = insert ⟨1, [1], by decide, by decide⟩
      ((Finset.univ : Finset (Nat.Partition 2)).map (sigOfPartitionEmb 2)) by
      simp [genMaxSignaturesEqWithSum], map_sigOfPartitionEmb_two]
  have h3 : genMaxSignaturesEqWithSum 3 =
      {⟨1, [2], by decide, by decide⟩, ⟨0, [3], by decide, by decide⟩,
       ⟨0, [2, 1], by decide, by decide⟩, ⟨0, [1, 1, 1], by decide, by decide⟩} := by
    rw [show genMaxSignaturesEqWithSum 3 = insert ⟨1, [2], by decide, by decide⟩
      ((Finset.univ : Finset (Nat.Partition 3)).map (sigOfPartitionEmb 3)) by
      simp [genMaxSignaturesEqWithSum], map_sigOfPartitionEmb_three]
  have h4 : genMaxSignaturesEqWithSum 4 =
      {⟨1, [3], by decide, by decide⟩, ⟨0, [4], by decide, by decide⟩,
       ⟨0, [3, 1], by decide, by decide⟩, ⟨0, [2, 2], by decide, by decide⟩,
       ⟨0, [2, 1, 1], by decide, by decide⟩, ⟨0, [1, 1, 1, 1], by decide, by decide⟩} := by
    rw [show genMaxSignaturesEqWithSum 4 = insert ⟨1, [3], by decide, by decide⟩
      ((Finset.univ : Finset (Nat.Partition 4)).map (sigOfPartitionEmb 4)) by
      simp [genMaxSignaturesEqWithSum], map_sigOfPartitionEmb_four]
  have hunion : table1SignaturesEqLeFour =
      genMaxSignaturesEqWithSum 1 ∪ genMaxSignaturesEqWithSum 2 ∪
        genMaxSignaturesEqWithSum 3 ∪ genMaxSignaturesEqWithSum 4 := by
    ext s
    simp only [table1SignaturesEqLeFour, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨a, ⟨h1a, ha4⟩, hs⟩
      rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 by lia) with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl hs))
      · exact Or.inl (Or.inl (Or.inr hs))
      · exact Or.inl (Or.inr hs)
      · exact Or.inr hs
    · rintro (((hs | hs) | hs) | hs)
      · exact ⟨1, by decide, hs⟩
      · exact ⟨2, by decide, hs⟩
      · exact ⟨3, by decide, hs⟩
      · exact ⟨4, by decide, hs⟩
  rw [hunion, h1, h2, h3, h4]; decide

/-- All non-coinciding-center maximal signatures with `totalSum ≤ 4` (12 signatures). -/
def table2SignaturesNeqLeFour : Finset SpacingSignature :=
  (Finset.Icc 1 4).biUnion genMaxSignaturesNeqWithSum

/-- Verification of the 12 non-coinciding-center maximal signatures of sum at most `4`. -/
theorem card_table2SignaturesNeqLeFour : table2SignaturesNeqLeFour.card = 12 := by
  have heq : table2SignaturesNeqLeFour =
      {⟨3, [1], by decide, by decide⟩, ⟨2, [2], by decide, by decide⟩,
       ⟨2, [1, 1], by decide, by decide⟩, ⟨1, [2, 1], by decide, by decide⟩,
       ⟨1, [1, 2], by decide, by decide⟩, ⟨1, [1, 1, 1], by decide, by decide⟩,
       ⟨0, [2, 1, 1], by decide, by decide⟩, ⟨0, [1, 2, 1], by decide, by decide⟩,
       ⟨0, [1, 1, 1, 1], by decide, by decide⟩, ⟨2, [1], by decide, by decide⟩,
       ⟨1, [1, 1], by decide, by decide⟩, ⟨0, [1, 1, 1], by decide, by decide⟩} := by
    ext s; simp only [table2SignaturesNeqLeFour, Finset.mem_biUnion, Finset.mem_Icc,
      mem_genMaxSignaturesNeqWithSum_iff, mem_maxValidSignaturesNeq_iff,
      Finset.mem_insert, Finset.mem_singleton, SpacingSignature.ext_iff]
    constructor
    · rintro ⟨N, ⟨_, hNle⟩, ⟨I, n, hpos, hcls, hI, _⟩, htot⟩
      cases hdims : s.posDims with
      | nil => rw [SpacingSignature.posCount_def, hdims, List.length_nil] at hpos; lia
      | cons d₁ tail =>
          have hd₁ := s.pos_of_mem d₁ (by simp [hdims])
          have htp : ∀ x ∈ tail, 1 ≤ x := fun x hx ↦ s.pos_of_mem x (by simp [hdims, hx])
          have hts : tail.Pairwise (· ≥ ·) := by simpa [hdims] using s.tail_sorted
          have hlen := SpacingSignature.list_length_le_sum_of_one_le htp
          simp only [SpacingSignature.classCount_def, SpacingSignature.totalSum_def, hdims,
            List.length_cons, List.sum_cons] at hcls htot
          rcases (show tail.sum = 0 ∨ tail.sum = 1 ∨ tail.sum = 2 ∨ tail.sum = 3 by lia) with
            ht0 | ht1 | ht2 | ht3
          · obtain rfl := (sorted_pos_list_sum_zero htp).mp ht0; simp at hcls htot
            rcases (show (s.zeroCount = 3 ∧ d₁ = 1) ∨ (s.zeroCount = 2 ∧ d₁ = 2) ∨
                (s.zeroCount = 2 ∧ d₁ = 1) by lia) with ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩
            · exact Or.inl ⟨hz, by simp [hd]⟩
            · exact Or.inr (Or.inl ⟨hz, by simp [hd]⟩)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl ⟨hz, by simp [hd]⟩)))))))))
          · obtain rfl := (sorted_pos_list_sum_one htp).mp ht1; simp at hcls htot
            rcases (show (s.zeroCount = 2 ∧ d₁ = 1) ∨ (s.zeroCount = 1 ∧ d₁ = 2) ∨
                (s.zeroCount = 1 ∧ d₁ = 1) by lia) with ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩
            · exact Or.inr (Or.inr (Or.inl ⟨hz, by simp [hd]⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz, by simp [hd]⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inl ⟨hz, by simp [hd]⟩))))))))))
          · rcases (sorted_pos_list_sum_two htp hts).mp ht2 with rfl | rfl <;> simp at hcls htot
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨by lia, by simp [show d₁ = 1 by lia]⟩))))
            · rcases (show (s.zeroCount = 1 ∧ d₁ = 1) ∨ (s.zeroCount = 0 ∧ d₁ = 2) ∨
                  (s.zeroCount = 0 ∧ d₁ = 1) by lia) with ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz, by simp [hd]⟩)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨hz, by simp [hd]⟩))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr ⟨hz, by simp [hd]⟩))))))))))
          · rcases (sorted_pos_list_sum_three htp hts).mp ht3 with rfl | rfl | rfl <;>
                simp at hcls htot
            · lia
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨by lia, by simp [show d₁ = 1 by lia]⟩)))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨by lia, by simp [show d₁ = 1 by lia]⟩))))))))
    · have hmk : ∀ (m : ℕ) (d : List ℕ), 1 ≤ d.length → 2 < m + d.length →
          1 ≤ m + d.sum → m + d.sum ≤ 4 → s.zeroCount = m → s.posDims = d →
          ∃ x, (1 ≤ x ∧ x ≤ 4) ∧ (∃ I n, 1 ≤ s.posCount ∧ s.classCount = I ∧ 2 < I ∧
            s.classCount + s.dimSum = n + 2) ∧ s.totalSum = x := by
        intro m d hdl hgt hlo hhi hzm hsd
        refine ⟨m + d.sum, ⟨hlo, hhi⟩, ⟨m + d.length, m + d.length + d.sum - 2, ?_⟩, ?_⟩
        · simp only [SpacingSignature.posCount_def, SpacingSignature.classCount_def,
            SpacingSignature.dimSum_def, hzm, hsd]; lia
        · simp [SpacingSignature.totalSum_def, hzm, hsd]
      rintro (⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩ |
        ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩) <;>
        exact hmk _ _ (by decide) (by decide) (by decide) (by decide) hz hd
  rw [heq]; decide

/-! ### `n = 0` and `n = 4` Sharpness and Discrepancy Theorems -/

/-- At `n = 0`, `#(finsetAllMaxSignaturesEqInDim 0) = 1`, whereas
`1 + Fintype.card (Nat.Partition 0) = 2`, showing that `1 ≤ n` is sharp for the coinciding-center
partition formula. -/
theorem card_allMaxSignaturesEqInDim_zero_ne_one_add_partition :
    (finsetAllMaxSignaturesEqInDim 0).card = 1 ∧
      1 + Fintype.card (Nat.Partition 0) = 2 ∧
      (finsetAllMaxSignaturesEqInDim 0).card ≠ 1 + Fintype.card (Nat.Partition 0) := by
  rw [card_maxSignatures_dim_zero.1, card_partition_zero]; decide

/-- For `n ≤ 3`, the non-coinciding maximal signature count agrees with
`∑ i ∈ Finset.Icc 1 (n - 1), Fintype.card (Nat.Partition i)`. -/
theorem card_finsetAllMaxSignaturesNeqInDim_of_le_three {n : ℕ} (hn : n ≤ 3) :
    (finsetAllMaxSignaturesNeqInDim n).card =
      ∑ i ∈ Finset.Icc 1 (n - 1), Fintype.card (Nat.Partition i) := by
  match n, hn with
  | 0, _ => rw [card_maxSignatures_dim_zero.2.1]; rfl
  | 1, _ => rw [card_maxSignatures_dim_one.2.1]; rfl
  | 2, _ =>
      rw [card_maxSignatures_dim_two.2.1, show (Finset.Icc 1 (2 - 1) : Finset ℕ) = {1} by decide,
        Finset.sum_singleton, card_partition_one]
  | 3, _ =>
      rw [card_maxSignatures_dim_three.2.1,
        show (Finset.Icc 1 (3 - 1) : Finset ℕ) = {1, 2} by decide]
      simp [card_partition_two]

/-- For `n ≤ 3`, the total maximal signature count in `ℝ^n` agrees with
`∑ i ∈ Finset.Icc 0 n, Fintype.card (Nat.Partition i)`. -/
theorem card_finsetAllMaxSignaturesInDim_of_le_three {n : ℕ} (hn : n ≤ 3) :
    (finsetAllMaxSignaturesInDim n).card =
      ∑ i ∈ Finset.Icc 0 n, Fintype.card (Nat.Partition i) := by
  match n, hn with
  | 0, _ =>
      rw [card_maxSignatures_dim_zero.2.2, show (Finset.Icc 0 0 : Finset ℕ) = {0} by decide,
        Finset.sum_singleton, card_partition_zero]
  | 1, _ =>
      rw [card_maxSignatures_dim_one.2.2, show (Finset.Icc 0 1 : Finset ℕ) = {0, 1} by decide]; simp
  | 2, _ =>
      rw [card_maxSignatures_dim_two.2.2, show (Finset.Icc 0 2 : Finset ℕ) = {0, 1, 2} by decide]
      simp [card_partition_two]
  | 3, _ =>
      rw [card_maxSignatures_dim_three.2.2,
        show (Finset.Icc 0 3 : Finset ℕ) = {0, 1, 2, 3} by decide]
      simp [card_partition_two, card_partition_three]

/-- Explicit enumeration of the `7` non-coinciding maximal signatures in `ℝ^4`:
`{⟨4, [1]⟩, ⟨3, [2]⟩, ⟨2, [1, 1]⟩, ⟨2, [3]⟩, ⟨1, [2, 1]⟩, ⟨1, [1, 2]⟩, ⟨0, [1, 1, 1]⟩}`. -/
theorem finsetAllMaxSignaturesNeqInDim_four :
    finsetAllMaxSignaturesNeqInDim 4 =
      {⟨4, [1], by decide, by decide⟩, ⟨3, [2], by decide, by decide⟩,
       ⟨2, [1, 1], by decide, by decide⟩, ⟨2, [3], by decide, by decide⟩,
       ⟨1, [2, 1], by decide, by decide⟩, ⟨1, [1, 2], by decide, by decide⟩,
       ⟨0, [1, 1, 1], by decide, by decide⟩} := by
  ext s; simp only [mem_finsetAllMaxSignaturesNeqInDim_iff, mem_maxValidSignaturesNeq_iff,
    Finset.mem_insert, Finset.mem_singleton, SpacingSignature.ext_iff]
  constructor
  · rintro ⟨I, hs⟩
    cases hdims : s.posDims with
    | nil => have hpos := hs.1; rw [SpacingSignature.posCount_def, hdims] at hpos; simp at hpos
    | cons d₁ tail =>
        obtain ⟨hd₁, htp, hts, hlen, h3, hsum⟩ := neq_cons_tail_bounds hs hdims
        rcases (show tail.sum = 0 ∨ tail.sum = 1 ∨ tail.sum = 2 by lia) with ht0 | ht1 | ht2
        · obtain rfl := (sorted_pos_list_sum_zero htp).mp ht0; simp at h3 hsum
          rcases (show (s.zeroCount = 4 ∧ d₁ = 1) ∨ (s.zeroCount = 3 ∧ d₁ = 2) ∨
              (s.zeroCount = 2 ∧ d₁ = 3) by lia) with ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩
          · exact Or.inl ⟨hz, by simp [hd]⟩
          · exact Or.inr (Or.inl ⟨hz, by simp [hd]⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz, by simp [hd]⟩)))
        · obtain rfl := (sorted_pos_list_sum_one htp).mp ht1; simp at hsum
          rcases (show (s.zeroCount = 2 ∧ d₁ = 1) ∨ (s.zeroCount = 1 ∧ d₁ = 2) by lia) with
            ⟨hz, hd⟩ | ⟨hz, hd⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hz, by simp [hd]⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz, by simp [hd]⟩))))
        · rcases (sorted_pos_list_sum_two htp hts).mp ht2 with rfl | rfl
          · simp only [List.length_singleton, List.sum_singleton] at h3 hsum
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨by lia, by simp [show d₁ = 1 by lia]⟩)))))
          · simp only [List.length_cons, List.sum_cons, List.sum_nil, add_zero] at h3 hsum
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by lia, by simp [show d₁ = 1 by lia]⟩)))))
  · have hmk : ∀ (m : ℕ) (d : List ℕ), 1 ≤ d.length → 2 < m + d.length →
        m + d.length + d.sum = 6 → s.zeroCount = m → s.posDims = d →
        ∃ I, 1 ≤ s.posCount ∧ s.classCount = I ∧ 2 < I ∧ s.classCount + s.dimSum = 4 + 2 := by
      intro m d _ _ _ hzm hsd; refine ⟨m + d.length, ?_⟩
      simp only [SpacingSignature.posCount_def, SpacingSignature.classCount_def,
        SpacingSignature.dimSum_def, hzm, hsd]; lia
    rintro (⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩) <;>
      exact hmk _ _ (by decide) (by decide) (by decide) hz hd

/-- Exact evaluation in `ℝ^4`: there are `6` coinciding maximal signatures (`1 + p(4) = 1 + 5`),
`7` non-coinciding maximal signatures, and `13` total maximal signatures. -/
theorem card_maxSignatures_dim_four :
    (finsetAllMaxSignaturesEqInDim 4).card = 6 ∧
      (finsetAllMaxSignaturesNeqInDim 4).card = 7 ∧
      (finsetAllMaxSignaturesInDim 4).card = 13 := by
  have heq4 : (finsetAllMaxSignaturesEqInDim 4).card = 6 := by
    rw [card_finsetAllMaxSignaturesEqInDim (by decide), card_partition_four]
  have hneq4 : (finsetAllMaxSignaturesNeqInDim 4).card = 7 := by
    rw [finsetAllMaxSignaturesNeqInDim_four]; decide
  exact ⟨heq4, hneq4, by rw [card_finsetAllMaxSignaturesInDim, heq4, hneq4]⟩

/-- Explicit `n = 4` counterexample for non-coinciding maximal signatures:
`#(finsetAllMaxSignaturesNeqInDim 4) = 7`, whereas
`∑ i ∈ Finset.Icc 1 3, Fintype.card (Nat.Partition i) = 6`. -/
theorem card_finsetAllMaxSignaturesNeqInDim_four_ne_sum_partition :
    (finsetAllMaxSignaturesNeqInDim 4).card = 7 ∧
      ∑ i ∈ Finset.Icc 1 (4 - 1), Fintype.card (Nat.Partition i) = 6 ∧
      (finsetAllMaxSignaturesNeqInDim 4).card ≠
        ∑ i ∈ Finset.Icc 1 (4 - 1), Fintype.card (Nat.Partition i) := by
  have hsum : ∑ i ∈ Finset.Icc 1 (4 - 1), Fintype.card (Nat.Partition i) = 6 := by
    rw [show (Finset.Icc 1 (4 - 1) : Finset ℕ) = {1, 2, 3} by decide]
    simp [card_partition_two, card_partition_three]
  rw [card_maxSignatures_dim_four.2.1, hsum]; decide

/-- Explicit `n = 4` counterexample for total maximal signatures:
`#(finsetAllMaxSignaturesInDim 4) = 13`, whereas
`∑ i ∈ Finset.Icc 0 4, Fintype.card (Nat.Partition i) = 12`. -/
theorem card_finsetAllMaxSignaturesInDim_four_ne_sum_partition :
    (finsetAllMaxSignaturesInDim 4).card = 13 ∧
      ∑ i ∈ Finset.Icc 0 4, Fintype.card (Nat.Partition i) = 12 ∧
      (finsetAllMaxSignaturesInDim 4).card ≠
        ∑ i ∈ Finset.Icc 0 4, Fintype.card (Nat.Partition i) := by
  have hsum : ∑ i ∈ Finset.Icc 0 4, Fintype.card (Nat.Partition i) = 12 := by
    rw [show (Finset.Icc 0 4 : Finset ℕ) = {0, 1, 2, 3, 4} by decide]
    simp [card_partition_two, card_partition_three, card_partition_four]
  rw [card_maxSignatures_dim_four.2.2, hsum]; decide

end Papers.arxiv_2602_18440
