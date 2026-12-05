module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azem Adibelli and István Tomon, "Ramsey
   theory of low-degree semialgebraic relations", arXiv:2602.18316 (v1),
   https://arxiv.org/abs/2602.18316v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18316.Defs
public import Papers.arxiv_2602_18316.TupleFunctions

import PaperLib.Order.Monotone.ErdosSzekeres
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Exponential Sequences, Triple Colorings, Exponential Separation, and Simultaneous Extraction

This module formalizes Section 2.2 ("Exponential sequences"), the pair-sign and partial-evaluation
coloring bounds from Sections 4 and 5.2, exponentially separated tuple functions, and the
Jin–Tomon simultaneous shifted-exponential subsequence extraction theorem for Azem Adibelli and
István Tomon, *Ramsey theory of low-degree semialgebraic relations* (`arXiv:2602.18316v1`), under
standard Lean axioms.

## Main declarations

- **Types and palettes**: `SeqType` (`neg`, `rev`, `fromTriple`), `card_seqType`, `TripleColor`,
  `card_tripleColor`.
- **Exponential sequences**: `IsExponentialSeq`, `isExponentialSeq_fin_iff`,
  `isExponentialSeq_fin_succ_iff`, `IsWeaklyExponentialSeq` (`T2`/`T3`/`T4` consecutive-index
  and `Fin.rev` characterizations, `comp_orderEmbedding`, `add`, `finset_sum`, `neg`,
  `four_mul_le_T1`..`T4`, `card_filter_abs_lt_two_mul_le_two`), `IsShiftedExponentialSeq`
  (`comp_orderEmbedding`, `neg`, `const`, `exists_seqType_isShiftedExponentialSeq_of_card_le_two`).
- **Triples, pair colors, and `T0` bounds**: `PairHasColor`, `pairColor`, `pairHasColor_pairColor`,
  `TripleHasType`, `tripleType`, `tripleHasType_tripleType`, `pairHasColor_sub_iff`,
  `isShiftedExponentialSeq_of_forall_tripleHasType`,
  `isShiftedExponentialSeq_fin_of_forall_tripleHasType`, `le_four_of_forall_tripleHasType_T0`,
  `card_le_of_forall_partialEval_pairHasColor_T0`, `le_six_of_forall_pairHasColor_T0`,
  `not_isShiftedExponentialSeq_T1_one_zero`, `not_isShiftedExponentialSeq_T2_zero_two_three`.
- **Exponential separation and simultaneous extraction**: `HasSameSign`, `IsExpSeparated`
  (`comp_embedding`, `restrictTupleFun`, `isExpSeparated_iff_exists_equiv_weaklyExponential`,
  `exists_two_pow_mul_abs_le`, `exists_ne_two_pow_mul_abs_le`),
  `exists_simultaneous_shiftedExponential`.

## Source correspondence

- `semialgebraic.tex`:
  - Section 2.2, Definition 2 (lines 124–137): `SeqType`, `IsExponentialSeq`,
    `IsWeaklyExponentialSeq`, `IsShiftedExponentialSeq`.
  - Section 2.2, Definition 3 and `\label{lemma:cups_caps}` (lines 141–163): `TripleColor`,
    `TripleHasType`, `tripleType`, `isShiftedExponentialSeq_of_forall_tripleHasType`,
    `isShiftedExponentialSeq_fin_of_forall_tripleHasType`, `le_four_of_forall_tripleHasType_T0`.
  - Section 2.2, Definition 4 (lines 167–174): `HasSameSign`, `IsExpSeparated`,
    `isExpSeparated_iff_exists_equiv_weaklyExponential`.
  - Sections 1, 2.2, 3, 4, and 5.3 (lines 83, 139, 210, 317, 635; citing Jin–Tomon, Lemma 12):
    `exists_simultaneous_shiftedExponential`.
  - Sections 4 and 5.2 (lines 245–253, 283, 289, 408–424, 493–498, 536, 618): `PairHasColor`,
    `pairColor`, `card_le_of_forall_partialEval_pairHasColor_T0`,
    `le_six_of_forall_pairHasColor_T0`, `IsWeaklyExponentialSeq.four_mul_le_T1`..`T4`,
    `card_filter_abs_lt_two_mul_le_two`, `IsExpSeparated.exists_two_pow_mul_abs_le`.

## Formalization Notes

- In `arXiv:2602.18316v1`, Section 2.2, Lemma 2.1 (`\label{lemma:cups_caps}`, lines 155–163), two
  statement discrepancies arise:
  1. **Type transposition `T2 ↔ T4` between triples and sequences**: triple type `T2`
     (`b - a ≥ c - b ≥ 0`) describes nondecreasing concave sequences, which shift by `t = a_n` to
     sequence type `T4` (Definition 2, line 133), and symmetrically triple type `T4` shifts to
     sequence type `T2`. On `Fin 3`, `not_isShiftedExponentialSeq_T2_zero_two_three` witnesses this
     for `![0, 2, (3 : ℝ)]`.
  2. **Degenerate length `n = 2`**: the triple condition `1 ≤ i < j < k ≤ 2` is vacuous, whereas
     `![1, (0 : ℝ)]` is not shifted-exponential of type `T1`
     (`not_isShiftedExponentialSeq_T1_one_zero`), though every sequence of length ≤ 2 is
     shifted-exponential of some type (`exists_seqType_isShiftedExponentialSeq_of_card_le_two`).
  The sharp repaired theorem holds for `Fintype.card A ≠ 2` with target type `τ.fromTriple`
  (`isShiftedExponentialSeq_of_forall_tripleHasType`).
-/

public section

namespace Papers.arxiv_2602_18316

/-! ### Sequence types and triple/pair color palettes -/

section TypesAndColors

/-- The four weakly-exponential and shifted-exponential sequence types (`T1`..`T4`). -/
inductive SeqType : Type
  | /-- Nonnegative exponentially nondecreasing (`0 ≤ 2 * f i ≤ f j` for `i < j`). -/ T1
  | /-- Nonnegative exponentially nonincreasing (`0 ≤ 2 * f j ≤ f i` for `i < j`). -/ T2
  | /-- Nonpositive exponentially nonincreasing (`0 ≤ 2 * (-f i) ≤ -f j` for `i < j`). -/ T3
  | /-- Nonpositive exponentially nondecreasing (`0 ≤ 2 * (-f j) ≤ -f i` for `i < j`). -/ T4
  deriving DecidableEq, Repr

namespace SeqType
instance instInhabited : Inhabited SeqType := ⟨.T1⟩
instance instFintype : Fintype SeqType where
  elems := {.T1, .T2, .T3, .T4}; complete τ := by cases τ <;> simp

/-- Sign-negation involution on `SeqType` (`T1 ↔ T3`, `T2 ↔ T4`). -/
def neg : SeqType → SeqType | .T1 => .T3 | .T2 => .T4 | .T3 => .T1 | .T4 => .T2
/-- Definitional characterization of `SeqType.neg`. -/
theorem neg_def (τ : SeqType) :
    τ.neg = match τ with | .T1 => .T3 | .T2 => .T4 | .T3 => .T1 | .T4 => .T2 := by rfl
@[simp, grind =] theorem neg_T1 : SeqType.T1.neg = .T3 := by rfl
@[simp, grind =] theorem neg_T2 : SeqType.T2.neg = .T4 := by rfl
@[simp, grind =] theorem neg_T3 : SeqType.T3.neg = .T1 := by rfl
@[simp, grind =] theorem neg_T4 : SeqType.T4.neg = .T2 := by rfl
@[simp] theorem neg_neg (τ : SeqType) : τ.neg.neg = τ := by cases τ <;> rfl
/-- `SeqType.neg` is an involution. -/
theorem neg_involutive : Function.Involutive neg := neg_neg

/-- Index-reversal involution on `SeqType` (`T1 ↔ T2`, `T3 ↔ T4`). -/
def rev : SeqType → SeqType | .T1 => .T2 | .T2 => .T1 | .T3 => .T4 | .T4 => .T3
/-- Definitional characterization of `SeqType.rev`. -/
theorem rev_def (τ : SeqType) :
    τ.rev = match τ with | .T1 => .T2 | .T2 => .T1 | .T3 => .T4 | .T4 => .T3 := by rfl
@[simp, grind =] theorem rev_T1 : SeqType.T1.rev = .T2 := by rfl
@[simp, grind =] theorem rev_T2 : SeqType.T2.rev = .T1 := by rfl
@[simp, grind =] theorem rev_T3 : SeqType.T3.rev = .T4 := by rfl
@[simp, grind =] theorem rev_T4 : SeqType.T4.rev = .T3 := by rfl
@[simp] theorem rev_rev (τ : SeqType) : τ.rev.rev = τ := by cases τ <;> rfl
/-- `SeqType.rev` is an involution. -/
theorem rev_involutive : Function.Involutive rev := rev_rev
/-- `SeqType.neg` and `SeqType.rev` commute. -/
theorem neg_rev (τ : SeqType) : τ.rev.neg = τ.neg.rev := by cases τ <;> rfl

/-- Involution mapping a monotone triple type `τ : SeqType` to the shifted-exponential sequence
type of a sequence whose triples all have type `τ` (`T1 ↦ T1`, `T2 ↦ T4`, `T3 ↦ T3`, `T4 ↦ T2`). -/
def fromTriple : SeqType → SeqType | .T1 => .T1 | .T2 => .T4 | .T3 => .T3 | .T4 => .T2
/-- Definitional characterization of `SeqType.fromTriple`. -/
theorem fromTriple_def (τ : SeqType) :
    τ.fromTriple = match τ with | .T1 => .T1 | .T2 => .T4 | .T3 => .T3 | .T4 => .T2 := by rfl
@[simp, grind =] theorem fromTriple_T1 : SeqType.T1.fromTriple = .T1 := by rfl
@[simp, grind =] theorem fromTriple_T2 : SeqType.T2.fromTriple = .T4 := by rfl
@[simp, grind =] theorem fromTriple_T3 : SeqType.T3.fromTriple = .T3 := by rfl
@[simp, grind =] theorem fromTriple_T4 : SeqType.T4.fromTriple = .T2 := by rfl
@[simp] theorem fromTriple_fromTriple (τ : SeqType) : τ.fromTriple.fromTriple = τ := by
  cases τ <;> rfl
/-- `SeqType.fromTriple` is an involution. -/
theorem fromTriple_involutive : Function.Involutive fromTriple := fromTriple_fromTriple
/-- `SeqType.fromTriple` commutes with `SeqType.neg`. -/
theorem fromTriple_neg (τ : SeqType) : τ.neg.fromTriple = τ.fromTriple.neg := by cases τ <;> rfl
end SeqType

/-- The type `SeqType` has cardinality `4`. -/
@[simp] theorem card_seqType : Fintype.card SeqType = 4 := by decide

/-- Five-element color palette for triples and consecutive-difference pairs (`T0` plus `T1`..`T4`).
-/
inductive TripleColor : Type
  | /-- Non-monotone triple, or pair of strictly opposite signs. -/ T0
  | /-- Monotone convex/concave type `τ : SeqType`. -/ ofSeqType (τ : SeqType)
  deriving DecidableEq, Repr

namespace TripleColor
instance instInhabited : Inhabited TripleColor := ⟨.T0⟩
instance instFintype : Fintype TripleColor where
  elems := {.T0, .ofSeqType .T1, .ofSeqType .T2, .ofSeqType .T3, .ofSeqType .T4}
  complete c := by rcases c with _ | (_ | _ | _ | _) <;> simp
end TripleColor

/-- The type `TripleColor` has cardinality `5`. -/
@[simp] theorem card_tripleColor : Fintype.card TripleColor = 5 := by decide
end TypesAndColors

/-! ### Exponential, weakly-exponential, and shifted-exponential sequences -/

section ExponentialSequences

/-- A real-valued function `f : A → ℝ` on a linearly ordered type `A` is exponential if all values
are nonnegative and `2 * f i ≤ f j` whenever `i < j`. -/
def IsExponentialSeq {A : Type*} [LinearOrder A] (f : A → ℝ) : Prop :=
  (∀ i : A, 0 ≤ f i) ∧ ∀ ⦃i j : A⦄, i < j → 2 * f i ≤ f j

/-- Definitional unfolding of `IsExponentialSeq`. -/
theorem isExponentialSeq_def {A : Type*} [LinearOrder A] (f : A → ℝ) :
    IsExponentialSeq f = ((∀ i : A, 0 ≤ f i) ∧ ∀ ⦃i j : A⦄, i < j → 2 * f i ≤ f j) := by rfl
@[simp, grind =] theorem isExponentialSeq_iff {A : Type*} [LinearOrder A] {f : A → ℝ} :
    IsExponentialSeq f ↔ (∀ i : A, 0 ≤ f i) ∧ ∀ ⦃i j : A⦄, i < j → 2 * f i ≤ f j := by rfl
/-- Every entry of an exponential sequence is nonnegative. -/
theorem IsExponentialSeq.nonneg {A : Type*} [LinearOrder A] {f : A → ℝ} (hf : IsExponentialSeq f)
    (i : A) : 0 ≤ f i := hf.1 i
/-- Strict index order doubles values along an exponential sequence. -/
theorem IsExponentialSeq.two_mul_le {A : Type*} [LinearOrder A] {f : A → ℝ}
    (hf : IsExponentialSeq f) {i j : A} (hij : i < j) : 2 * f i ≤ f j := hf.2 hij
/-- Every exponential sequence is nondecreasing (`Monotone`). -/
theorem IsExponentialSeq.monotone {A : Type*} [LinearOrder A] {f : A → ℝ}
    (hf : IsExponentialSeq f) : Monotone f := fun i j hij ↦ by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · linarith [hf.1 i, hf.2 hlt]
/-- Precomposing an exponential sequence with an order embedding yields an exponential sequence. -/
theorem IsExponentialSeq.comp_orderEmbedding {A B : Type*} [LinearOrder A] [LinearOrder B]
    {f : A → ℝ} (hf : IsExponentialSeq f) (ι : B ↪o A) : IsExponentialSeq (fun b ↦ f (ι b)) :=
  ⟨fun b ↦ hf.1 (ι b), fun _ _ hlt ↦ hf.2 (ι.strictMono hlt)⟩

/-- Consecutive-index characterization of `IsExponentialSeq` on `Fin n`. -/
theorem isExponentialSeq_fin_iff {n : ℕ} {f : Fin n → ℝ} :
    IsExponentialSeq f ↔
      (∀ i : Fin n, 0 ≤ f i) ∧
        ∀ (i : ℕ) (hi : i + 1 < n), 2 * f ⟨i, by omega⟩ ≤ f ⟨i + 1, hi⟩ := by
  refine ⟨fun hf ↦ ⟨hf.1, fun i hi ↦ hf.2 (by change i < i + 1; omega)⟩,
    fun ⟨h0, hstep⟩ ↦ ⟨h0, fun a b hab ↦ ?_⟩⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + 1 + d := ⟨b.1 - (a.1 + 1), by omega⟩
  have haux : ∀ d : ℕ, (hd' : a.1 + 1 + d < n) → 2 * f a ≤ f ⟨a.1 + 1 + d, hd'⟩ := by
    intro d; induction d with
    | zero => intro hd'; simpa using hstep a.1 hd'
    | succ d ih =>
      intro hd'
      have h1 := ih (by omega); have h2 := hstep (a.1 + 1 + d) (by omega)
      have h3 := h0 ⟨a.1 + 1 + d, by omega⟩
      have heq : (⟨a.1 + 1 + d + 1, by omega⟩ : Fin n) = ⟨a.1 + 1 + (d + 1), hd'⟩ :=
        Fin.ext (show a.1 + 1 + d + 1 = a.1 + 1 + (d + 1) by omega)
      rw [heq] at h2; linarith
  exact (Fin.ext hd.symm : (⟨a.1 + 1 + d, hd ▸ b.isLt⟩ : Fin n) = b) ▸ haux d (hd ▸ b.isLt)

/-- Consecutive `castSucc`/`succ` characterization of `IsExponentialSeq` on `Fin (n + 1)`. -/
theorem isExponentialSeq_fin_succ_iff {n : ℕ} {f : Fin (n + 1) → ℝ} :
    IsExponentialSeq f ↔ 0 ≤ f 0 ∧ ∀ i : Fin n, 2 * f i.castSucc ≤ f i.succ := by
  rw [isExponentialSeq_fin_iff]
  refine ⟨fun ⟨h0, hs⟩ ↦ ⟨h0 0, fun i ↦ hs i.1 (Nat.succ_lt_succ i.isLt)⟩,
    fun ⟨h0, hs⟩ ↦ ⟨fun ⟨k, hk⟩ ↦ ?_, fun i hi ↦ hs ⟨i, Nat.lt_of_succ_lt_succ hi⟩⟩⟩
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hk1 := ih (by omega); have hk2 := hs ⟨k, by omega⟩
    change 2 * f ⟨k, by omega⟩ ≤ f ⟨k + 1, hk⟩ at hk2; linarith

/-- A real-valued function `f : A → ℝ` on a linearly ordered type `A` is weakly-exponential of
type `τ : SeqType` according to its sign and doubling direction. -/
def IsWeaklyExponentialSeq {A : Type*} [LinearOrder A] (τ : SeqType) (f : A → ℝ) : Prop :=
  match τ with
  | .T1 => IsExponentialSeq f
  | .T2 => (∀ i : A, 0 ≤ f i) ∧ ∀ ⦃i j : A⦄, i < j → 2 * f j ≤ f i
  | .T3 => IsExponentialSeq (fun i ↦ -f i)
  | .T4 => (∀ i : A, 0 ≤ -f i) ∧ ∀ ⦃i j : A⦄, i < j → 2 * (-f j) ≤ -f i

/-- Definitional unfolding of `IsWeaklyExponentialSeq`. -/
theorem isWeaklyExponentialSeq_def {A : Type*} [LinearOrder A] (τ : SeqType) (f : A → ℝ) :
    IsWeaklyExponentialSeq τ f =
      match τ with
      | .T1 => IsExponentialSeq f
      | .T2 => (∀ i : A, 0 ≤ f i) ∧ ∀ ⦃i j : A⦄, i < j → 2 * f j ≤ f i
      | .T3 => IsExponentialSeq (fun i ↦ -f i)
      | .T4 => (∀ i : A, 0 ≤ -f i) ∧ ∀ ⦃i j : A⦄, i < j → 2 * (-f j) ≤ -f i := by rfl

@[simp, grind =] theorem isWeaklyExponentialSeq_T1_iff {A : Type*} [LinearOrder A] {f : A → ℝ} :
    IsWeaklyExponentialSeq .T1 f ↔ IsExponentialSeq f := by rfl
@[simp, grind =] theorem isWeaklyExponentialSeq_T2_iff {A : Type*} [LinearOrder A] {f : A → ℝ} :
    IsWeaklyExponentialSeq .T2 f ↔
      (∀ i : A, 0 ≤ f i) ∧ ∀ ⦃i j : A⦄, i < j → 2 * f j ≤ f i := by rfl
@[simp, grind =] theorem isWeaklyExponentialSeq_T3_iff {A : Type*} [LinearOrder A] {f : A → ℝ} :
    IsWeaklyExponentialSeq .T3 f ↔ IsExponentialSeq (fun i ↦ -f i) := by rfl
@[simp, grind =] theorem isWeaklyExponentialSeq_T4_iff {A : Type*} [LinearOrder A] {f : A → ℝ} :
    IsWeaklyExponentialSeq .T4 f ↔
      (∀ i : A, 0 ≤ -f i) ∧ ∀ ⦃i j : A⦄, i < j → 2 * (-f j) ≤ -f i := by rfl

/-- Precomposing along an order embedding preserves `IsWeaklyExponentialSeq τ`. -/
theorem IsWeaklyExponentialSeq.comp_orderEmbedding {A B : Type*} [LinearOrder A] [LinearOrder B]
    {τ : SeqType} {f : A → ℝ} (hf : IsWeaklyExponentialSeq τ f) (ι : B ↪o A) :
    IsWeaklyExponentialSeq τ (fun b ↦ f (ι b)) := by
  cases τ with
  | T1 => exact IsExponentialSeq.comp_orderEmbedding hf ι
  | T2 => exact ⟨fun b ↦ hf.1 (ι b), fun _ _ hlt ↦ hf.2 (ι.strictMono hlt)⟩
  | T3 => exact IsExponentialSeq.comp_orderEmbedding hf ι
  | T4 => exact ⟨fun b ↦ hf.1 (ι b), fun _ _ hlt ↦ hf.2 (ι.strictMono hlt)⟩

/-- Order-dual equivalence: viewing `f` on `Aᵒᵈ` applies `SeqType.rev` to its weakly-exponential
type. -/
theorem isWeaklyExponentialSeq_orderDual_iff {A : Type*} [LinearOrder A] {τ : SeqType}
    {f : A → ℝ} :
    IsWeaklyExponentialSeq τ (fun x : Aᵒᵈ ↦ f (OrderDual.ofDual x)) ↔
      IsWeaklyExponentialSeq τ.rev f := by
  cases τ <;> simp only [SeqType.rev_T1, SeqType.rev_T2, SeqType.rev_T3, SeqType.rev_T4,
    isWeaklyExponentialSeq_T1_iff, isWeaklyExponentialSeq_T2_iff, isWeaklyExponentialSeq_T3_iff,
    isWeaklyExponentialSeq_T4_iff, isExponentialSeq_iff]
  all_goals exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 (OrderDual.toDual i), fun _ _ hij ↦ h2 hij⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun x ↦ h1 (OrderDual.ofDual x), fun _ _ hij ↦ h2 hij⟩⟩

/-- Reversing indices on `Fin n` via `Fin.rev` applies `SeqType.rev` to `IsWeaklyExponentialSeq`. -/
@[simp]
theorem isWeaklyExponentialSeq_comp_finRev_iff {n : ℕ} {τ : SeqType} {f : Fin n → ℝ} :
    IsWeaklyExponentialSeq τ (fun i : Fin n ↦ f i.rev) ↔ IsWeaklyExponentialSeq τ.rev f := by
  have haux : ∀ {σ : SeqType} {g : Fin n → ℝ},
      IsWeaklyExponentialSeq σ g → IsWeaklyExponentialSeq σ.rev (fun i : Fin n ↦ g i.rev) := by
    intro σ g hg
    cases σ <;> simp only [SeqType.rev_T1, SeqType.rev_T2, SeqType.rev_T3, SeqType.rev_T4,
      isWeaklyExponentialSeq_T1_iff, isWeaklyExponentialSeq_T2_iff,
      isWeaklyExponentialSeq_T3_iff, isWeaklyExponentialSeq_T4_iff, isExponentialSeq_iff] at hg ⊢
    all_goals exact ⟨fun i ↦ hg.1 i.rev, fun i j hij ↦ hg.2 (Fin.rev_lt_rev.mpr hij)⟩
  exact ⟨fun h ↦ by simpa using haux h, fun h ↦ by simpa using haux h⟩

/-- Consecutive-index characterization of `IsWeaklyExponentialSeq .T2` on `Fin n`. -/
theorem isWeaklyExponentialSeq_T2_fin_iff {n : ℕ} {f : Fin n → ℝ} :
    IsWeaklyExponentialSeq .T2 f ↔
      (∀ i : Fin n, 0 ≤ f i) ∧
        ∀ (i : ℕ) (hi : i + 1 < n), 2 * f ⟨i + 1, hi⟩ ≤ f ⟨i, by omega⟩ := by
  rw [← SeqType.rev_T1, ← isWeaklyExponentialSeq_comp_finRev_iff, isWeaklyExponentialSeq_T1_iff,
    isExponentialSeq_fin_iff]
  refine and_congr ⟨fun h i ↦ by simpa using h i.rev, fun h i ↦ h i.rev⟩ ⟨fun h i hi ↦ ?_,
    fun h j hj ↦ ?_⟩
  · have hj : n - 2 - i + 1 < n := by omega
    have hstep := h (n - 2 - i) hj
    have hr1 : (⟨n - 2 - i, by omega⟩ : Fin n).rev = ⟨i + 1, hi⟩ := by ext; simp [Fin.rev]; omega
    have hr2 : (⟨n - 2 - i + 1, hj⟩ : Fin n).rev = ⟨i, by omega⟩ := by ext; simp [Fin.rev]; omega
    simpa [hr1, hr2] using hstep
  · have hi : n - 2 - j + 1 < n := by omega
    have hstep := h (n - 2 - j) hi
    have hr1 : (⟨n - 2 - j + 1, hi⟩ : Fin n) = (⟨j, by omega⟩ : Fin n).rev := by
      ext; simp [Fin.rev]; omega
    have hr2 : (⟨n - 2 - j, by omega⟩ : Fin n) = (⟨j + 1, hj⟩ : Fin n).rev := by
      ext; simp [Fin.rev]; omega
    simpa [← hr1, ← hr2] using hstep

/-- Consecutive-index characterization of `IsWeaklyExponentialSeq .T3` on `Fin n`. -/
theorem isWeaklyExponentialSeq_T3_fin_iff {n : ℕ} {f : Fin n → ℝ} :
    IsWeaklyExponentialSeq .T3 f ↔
      (∀ i : Fin n, 0 ≤ -f i) ∧
        ∀ (i : ℕ) (hi : i + 1 < n), 2 * (-f ⟨i, by omega⟩) ≤ -f ⟨i + 1, hi⟩ :=
  isExponentialSeq_fin_iff

/-- Consecutive-index characterization of `IsWeaklyExponentialSeq .T4` on `Fin n`. -/
theorem isWeaklyExponentialSeq_T4_fin_iff {n : ℕ} {f : Fin n → ℝ} :
    IsWeaklyExponentialSeq .T4 f ↔
      (∀ i : Fin n, 0 ≤ -f i) ∧
        ∀ (i : ℕ) (hi : i + 1 < n), 2 * (-f ⟨i + 1, hi⟩) ≤ -f ⟨i, by omega⟩ :=
  isWeaklyExponentialSeq_T2_fin_iff (f := fun i ↦ -f i)

/-- The identically zero function is weakly-exponential of every type `τ : SeqType`. -/
@[simp] theorem isWeaklyExponentialSeq_zero {A : Type*} [LinearOrder A] (τ : SeqType) :
    IsWeaklyExponentialSeq τ (0 : A → ℝ) := by cases τ <;> simp

/-- Pointwise addition preserves `IsWeaklyExponentialSeq τ` for a fixed `τ : SeqType`. -/
theorem IsWeaklyExponentialSeq.add {A : Type*} [LinearOrder A] {τ : SeqType} {f g : A → ℝ}
    (hf : IsWeaklyExponentialSeq τ f) (hg : IsWeaklyExponentialSeq τ g) :
    IsWeaklyExponentialSeq τ (fun i ↦ f i + g i) := by
  cases τ with
  | T1 => exact ⟨fun i ↦ add_nonneg (hf.1 i) (hg.1 i), fun _ _ h ↦ by linarith [hf.2 h, hg.2 h]⟩
  | T2 => exact ⟨fun i ↦ add_nonneg (hf.1 i) (hg.1 i), fun _ _ h ↦ by linarith [hf.2 h, hg.2 h]⟩
  | T3 => exact ⟨fun i ↦ by linarith [hf.1 i, hg.1 i], fun _ _ h ↦ by linarith [hf.2 h, hg.2 h]⟩
  | T4 => exact ⟨fun i ↦ by linarith [hf.1 i, hg.1 i], fun _ _ h ↦ by linarith [hf.2 h, hg.2 h]⟩

/-- Finite sums of weakly-exponential sequences of the same type `τ` are weakly-exponential of
type `τ`. -/
theorem isWeaklyExponentialSeq_finset_sum {A ι : Type*} [LinearOrder A] (τ : SeqType)
    (s : Finset ι) {g : ι → A → ℝ} (hg : ∀ x ∈ s, IsWeaklyExponentialSeq τ (g x)) :
    IsWeaklyExponentialSeq τ (fun i ↦ ∑ x ∈ s, g x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun i : A ↦ ∑ x ∈ (∅ : Finset ι), g x i) = (0 : A → ℝ) := by ext; simp
    rw [h0]; exact isWeaklyExponentialSeq_zero τ
  | @insert a s ha ih =>
    have hsum : (fun i ↦ ∑ x ∈ insert a s, g x i) = fun i ↦ g a i + ∑ x ∈ s, g x i := by
      ext i; exact Finset.sum_insert ha
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))

/-- Pointwise negation sends `IsWeaklyExponentialSeq τ` to `IsWeaklyExponentialSeq τ.neg`. -/
theorem IsWeaklyExponentialSeq.neg {A : Type*} [LinearOrder A] {τ : SeqType} {f : A → ℝ}
    (hf : IsWeaklyExponentialSeq τ f) : IsWeaklyExponentialSeq τ.neg (fun i ↦ -f i) := by
  cases τ <;> simpa using hf

@[simp] theorem isWeaklyExponentialSeq_neg_iff {A : Type*} [LinearOrder A] {τ : SeqType}
    {f : A → ℝ} : IsWeaklyExponentialSeq τ (fun i ↦ -f i) ↔ IsWeaklyExponentialSeq τ.neg f :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ by simpa using h.neg⟩

/-- Gap-`2` factor-of-`4` inequality for `IsWeaklyExponentialSeq .T1`. -/
theorem IsWeaklyExponentialSeq.four_mul_le_T1 {A : Type*} [LinearOrder A] {f : A → ℝ}
    (hf : IsWeaklyExponentialSeq .T1 f) {i j : A} (hk : ∃ k : A, i < k ∧ k < j) :
    4 * f i ≤ f j := by rcases hk with ⟨k, hik, hkj⟩; linarith [hf.2 hik, hf.2 hkj]

/-- Gap-`2` factor-of-`4` inequality for `IsWeaklyExponentialSeq .T2`. -/
theorem IsWeaklyExponentialSeq.four_mul_le_T2 {A : Type*} [LinearOrder A] {f : A → ℝ}
    (hf : IsWeaklyExponentialSeq .T2 f) {i j : A} (hk : ∃ k : A, i < k ∧ k < j) :
    4 * f j ≤ f i := by rcases hk with ⟨k, hik, hkj⟩; linarith [hf.2 hik, hf.2 hkj]

/-- Gap-`2` factor-of-`4` inequality for `IsWeaklyExponentialSeq .T3`. -/
theorem IsWeaklyExponentialSeq.four_mul_le_T3 {A : Type*} [LinearOrder A] {f : A → ℝ}
    (hf : IsWeaklyExponentialSeq .T3 f) {i j : A} (hk : ∃ k : A, i < k ∧ k < j) :
    4 * (-f i) ≤ -f j := by rcases hk with ⟨k, hik, hkj⟩; linarith [hf.2 hik, hf.2 hkj]

/-- Gap-`2` factor-of-`4` inequality for `IsWeaklyExponentialSeq .T4`. -/
theorem IsWeaklyExponentialSeq.four_mul_le_T4 {A : Type*} [LinearOrder A] {f : A → ℝ}
    (hf : IsWeaklyExponentialSeq .T4 f) {i j : A} (hk : ∃ k : A, i < k ∧ k < j) :
    4 * (-f j) ≤ -f i := by rcases hk with ⟨k, hik, hkj⟩; linarith [hf.2 hik, hf.2 hkj]

/-- Along any weakly-exponential sequence `f : A → ℝ` on a finite linear order `A`, at most two
elements `x : A` satisfy `C < 2 * |f x| ∧ |f x| < 2 * C` for a given `C : ℝ`. -/
theorem card_filter_abs_lt_two_mul_le_two {A : Type*} [Fintype A] [LinearOrder A] {τ : SeqType}
    {f : A → ℝ} (hf : IsWeaklyExponentialSeq τ f) (C : ℝ) :
    (Finset.univ.filter fun x : A ↦ C < 2 * |f x| ∧ |f x| < 2 * C).card ≤ 2 := by
  set S := Finset.univ.filter fun x : A ↦ C < 2 * |f x| ∧ |f x| < 2 * C
  by_contra hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (s := S) (by omega : 3 ≤ S.card)
  let e : Fin 3 ↪o A := T.orderEmbOfFin hTcard
  have he0 : C < 2 * |f (e 0)| ∧ |f (e 0)| < 2 * C :=
    (Finset.mem_filter.mp (hTsub (T.orderEmbOfFin_mem hTcard 0))).2
  have he2 : C < 2 * |f (e 2)| ∧ |f (e 2)| < 2 * C :=
    (Finset.mem_filter.mp (hTsub (T.orderEmbOfFin_mem hTcard 2))).2
  have hgap : ∃ k : A, e 0 < k ∧ k < e 2 :=
    ⟨e 1, e.strictMono (by decide), e.strictMono (by decide)⟩
  cases τ with
  | T1 =>
    have h4 := hf.four_mul_le_T1 hgap
    rw [abs_of_nonneg (hf.1 (e 0))] at he0; rw [abs_of_nonneg (hf.1 (e 2))] at he2; linarith
  | T2 =>
    have h4 := hf.four_mul_le_T2 hgap
    rw [abs_of_nonneg (hf.1 (e 0))] at he0; rw [abs_of_nonneg (hf.1 (e 2))] at he2; linarith
  | T3 =>
    have h4 := hf.four_mul_le_T3 hgap
    rw [abs_of_nonpos (neg_nonneg.mp (hf.1 (e 0)))] at he0
    rw [abs_of_nonpos (neg_nonneg.mp (hf.1 (e 2)))] at he2; linarith
  | T4 =>
    have h4 := hf.four_mul_le_T4 hgap
    rw [abs_of_nonpos (neg_nonneg.mp (hf.1 (e 0)))] at he0
    rw [abs_of_nonpos (neg_nonneg.mp (hf.1 (e 2)))] at he2; linarith

/-- A real-valued function `f : A → ℝ` on a linearly ordered type `A` is shifted-exponential of
type `τ : SeqType` if `i ↦ f i - t` is weakly-exponential of type `τ` for some shift `t : ℝ`. -/
def IsShiftedExponentialSeq {A : Type*} [LinearOrder A] (τ : SeqType) (f : A → ℝ) : Prop :=
  ∃ t : ℝ, IsWeaklyExponentialSeq τ (fun i ↦ f i - t)

/-- Definitional unfolding of `IsShiftedExponentialSeq`. -/
theorem isShiftedExponentialSeq_def {A : Type*} [LinearOrder A] (τ : SeqType) (f : A → ℝ) :
    IsShiftedExponentialSeq τ f = ∃ t : ℝ, IsWeaklyExponentialSeq τ (fun i ↦ f i - t) := by rfl

@[simp, grind =] theorem isShiftedExponentialSeq_iff {A : Type*} [LinearOrder A] {τ : SeqType}
    {f : A → ℝ} :
    IsShiftedExponentialSeq τ f ↔ ∃ t : ℝ, IsWeaklyExponentialSeq τ (fun i ↦ f i - t) := by rfl

/-- Every weakly-exponential sequence of type `τ` is shifted-exponential of type `τ`. -/
theorem IsWeaklyExponentialSeq.isShiftedExponentialSeq {A : Type*} [LinearOrder A] {τ : SeqType}
    {f : A → ℝ} (hf : IsWeaklyExponentialSeq τ f) : IsShiftedExponentialSeq τ f :=
  ⟨0, by simpa using hf⟩

/-- Precomposing along an order embedding preserves `IsShiftedExponentialSeq τ`. -/
theorem IsShiftedExponentialSeq.comp_orderEmbedding {A B : Type*} [LinearOrder A] [LinearOrder B]
    {τ : SeqType} {f : A → ℝ} (hf : IsShiftedExponentialSeq τ f) (ι : B ↪o A) :
    IsShiftedExponentialSeq τ (fun b ↦ f (ι b)) :=
  let ⟨t, ht⟩ := hf; ⟨t, ht.comp_orderEmbedding ι⟩

/-- Pointwise negation sends `IsShiftedExponentialSeq τ` to `IsShiftedExponentialSeq τ.neg`. -/
theorem IsShiftedExponentialSeq.neg {A : Type*} [LinearOrder A] {τ : SeqType} {f : A → ℝ}
    (hf : IsShiftedExponentialSeq τ f) : IsShiftedExponentialSeq τ.neg (fun i ↦ -f i) := by
  rcases hf with ⟨t, ht⟩
  refine ⟨-t, ?_⟩
  have hEq : (fun i : A ↦ -f i - -t) = fun i : A ↦ -(f i - t) := by ext i; ring
  rw [hEq]; exact ht.neg

/-- Pointwise negation equivalence for `IsShiftedExponentialSeq`. -/
theorem isShiftedExponentialSeq_neg_iff {A : Type*} [LinearOrder A] {τ : SeqType}
    {f : A → ℝ} :
    IsShiftedExponentialSeq τ (fun i ↦ -f i) ↔ IsShiftedExponentialSeq τ.neg f :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ by simpa using h.neg⟩

/-- Order-dual equivalence for `IsShiftedExponentialSeq`. -/
theorem isShiftedExponentialSeq_orderDual_iff {A : Type*} [LinearOrder A] {τ : SeqType}
    {f : A → ℝ} :
    IsShiftedExponentialSeq τ (fun x : Aᵒᵈ ↦ f (OrderDual.ofDual x)) ↔
      IsShiftedExponentialSeq τ.rev f := by
  rw [isShiftedExponentialSeq_iff, isShiftedExponentialSeq_iff]
  exact exists_congr fun t ↦ isWeaklyExponentialSeq_orderDual_iff (f := fun i ↦ f i - t)

/-- Every constant function is shifted-exponential of every type `τ : SeqType`. -/
theorem isShiftedExponentialSeq_const {A : Type*} [LinearOrder A] (τ : SeqType) (c : ℝ) :
    IsShiftedExponentialSeq τ (fun _ : A ↦ c) := by
  refine ⟨c, ?_⟩; have h0 : (fun _ : A ↦ c - c) = (0 : A → ℝ) := by ext; simp
  rw [h0]; exact isWeaklyExponentialSeq_zero τ

/-- Every function on a subsingleton linear order is shifted-exponential of every type `τ`. -/
theorem isShiftedExponentialSeq_of_subsingleton {A : Type*} [LinearOrder A] [Subsingleton A]
    (τ : SeqType) (f : A → ℝ) : IsShiftedExponentialSeq τ f := by
  by_cases hne : Nonempty A
  · rcases hne with ⟨a₀⟩
    have hEq : f = fun _ : A ↦ f a₀ := funext fun i ↦ congrArg f (Subsingleton.elim i a₀)
    rw [hEq]; exact isShiftedExponentialSeq_const τ (f a₀)
  · refine ⟨0, ?_⟩
    have hempty : IsEmpty A := not_nonempty_iff.mp hne
    cases τ <;> exact ⟨fun i ↦ hempty.elim i, fun i ↦ hempty.elim i⟩

/-- Every sequence on a finite linear order `A` with `Fintype.card A ≤ 2` is shifted-exponential
of some sequence type `τ : SeqType`. -/
theorem exists_seqType_isShiftedExponentialSeq_of_card_le_two {A : Type*} [Fintype A]
    [LinearOrder A] (hA : Fintype.card A ≤ 2) (f : A → ℝ) :
    ∃ τ : SeqType, IsShiftedExponentialSeq τ f := by
  by_cases h1 : Fintype.card A ≤ 1
  · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp h1
    exact ⟨.T1, isShiftedExponentialSeq_of_subsingleton .T1 f⟩
  · have h2 : Fintype.card A = 2 := by omega
    have hcard_univ : (Finset.univ : Finset A).card = 2 := by simp [h2]
    let e : Fin 2 ↪o A := Finset.univ.orderEmbOfFin hcard_univ
    have hsurj : ∀ x : A, x = e 0 ∨ x = e 1 := fun x ↦ by
      have hx : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_univ x)
      rcases hx with ⟨i, rfl⟩; fin_cases i <;> simp
    by_cases hle : f (e 0) ≤ f (e 1)
    · refine ⟨.T1, f (e 0), fun x ↦ ?_, fun x y hxy ↦ ?_⟩
      · rcases hsurj x with rfl | rfl <;> linarith
      · rcases hsurj x with rfl | rfl <;> rcases hsurj y with rfl | rfl
        · exact absurd hxy (lt_irrefl _)
        · linarith
        · exact absurd (e.strictMono (by decide : (0 : Fin 2) < 1)) (not_lt_of_gt hxy)
        · exact absurd hxy (lt_irrefl _)
    · refine ⟨.T2, f (e 1), fun x ↦ ?_, fun x y hxy ↦ ?_⟩
      · rcases hsurj x with rfl | rfl <;> linarith
      · rcases hsurj x with rfl | rfl <;> rcases hsurj y with rfl | rfl
        · exact absurd hxy (lt_irrefl _)
        · linarith
        · exact absurd (e.strictMono (by decide : (0 : Fin 2) < 1)) (not_lt_of_gt hxy)
        · exact absurd hxy (lt_irrefl _)

end ExponentialSequences

/-! ### Triple types, pair colors, cups/caps extraction, and `T0` bounds -/

section TripleAndPairColors

/-- Predicate stating that a pair of real numbers `(X, Y)` has color `c : TripleColor`. -/
def PairHasColor (c : TripleColor) (X Y : ℝ) : Prop :=
  match c with
  | .T0 => (X < 0 ∧ 0 < Y) ∨ (0 < X ∧ Y < 0)
  | .ofSeqType .T1 => 0 ≤ X ∧ X ≤ Y
  | .ofSeqType .T2 => 0 ≤ Y ∧ Y ≤ X
  | .ofSeqType .T3 => 0 ≤ -X ∧ -X ≤ -Y
  | .ofSeqType .T4 => 0 ≤ -Y ∧ -Y ≤ -X

/-- Definitional unfolding of `PairHasColor`. -/
theorem pairHasColor_def (c : TripleColor) (X Y : ℝ) :
    PairHasColor c X Y =
      match c with
      | .T0 => (X < 0 ∧ 0 < Y) ∨ (0 < X ∧ Y < 0)
      | .ofSeqType .T1 => 0 ≤ X ∧ X ≤ Y
      | .ofSeqType .T2 => 0 ≤ Y ∧ Y ≤ X
      | .ofSeqType .T3 => 0 ≤ -X ∧ -X ≤ -Y
      | .ofSeqType .T4 => 0 ≤ -Y ∧ -Y ≤ -X := by rfl

@[simp, grind =] theorem pairHasColor_T0_iff {X Y : ℝ} :
    PairHasColor .T0 X Y ↔ (X < 0 ∧ 0 < Y) ∨ (0 < X ∧ Y < 0) := by rfl
@[simp, grind =] theorem pairHasColor_T1_iff {X Y : ℝ} :
    PairHasColor (.ofSeqType .T1) X Y ↔ 0 ≤ X ∧ X ≤ Y := by rfl
@[simp, grind =] theorem pairHasColor_T2_iff {X Y : ℝ} :
    PairHasColor (.ofSeqType .T2) X Y ↔ 0 ≤ Y ∧ Y ≤ X := by rfl
@[simp, grind =] theorem pairHasColor_T3_iff {X Y : ℝ} :
    PairHasColor (.ofSeqType .T3) X Y ↔ 0 ≤ -X ∧ -X ≤ -Y := by rfl
@[simp, grind =] theorem pairHasColor_T4_iff {X Y : ℝ} :
    PairHasColor (.ofSeqType .T4) X Y ↔ 0 ≤ -Y ∧ -Y ≤ -X := by rfl

/-- Canonical total color assignment `pairColor X Y : TripleColor` for two real numbers `X, Y`. -/
noncomputable def pairColor (X Y : ℝ) : TripleColor :=
  if 0 ≤ X ∧ X ≤ Y then .ofSeqType .T1
  else if 0 ≤ Y ∧ Y ≤ X then .ofSeqType .T2
  else if 0 ≤ -X ∧ -X ≤ -Y then .ofSeqType .T3
  else if 0 ≤ -Y ∧ -Y ≤ -X then .ofSeqType .T4
  else .T0

/-- Definitional unfolding of `pairColor`. -/
theorem pairColor_def (X Y : ℝ) :
    pairColor X Y =
      if 0 ≤ X ∧ X ≤ Y then .ofSeqType .T1
      else if 0 ≤ Y ∧ Y ≤ X then .ofSeqType .T2
      else if 0 ≤ -X ∧ -X ≤ -Y then .ofSeqType .T3
      else if 0 ≤ -Y ∧ -Y ≤ -X then .ofSeqType .T4
      else .T0 := by rfl

/-- Every pair `(X, Y)` satisfies `PairHasColor (pairColor X Y) X Y`. -/
theorem pairHasColor_pairColor (X Y : ℝ) : PairHasColor (pairColor X Y) X Y := by
  rw [pairColor_def]
  split_ifs with h1 h2 h3 h4
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · rw [pairHasColor_T0_iff]
    rcases lt_or_ge X 0 with hX | hX <;> rcases lt_or_ge Y 0 with hY | hY
    · rcases le_total (-X) (-Y) with hle | hle
      · exact False.elim (h3 ⟨by linarith, hle⟩)
      · exact False.elim (h4 ⟨by linarith, hle⟩)
    · rcases eq_or_lt_of_le hY with rfl | hYpos
      · exact False.elim (h4 ⟨by norm_num, by linarith⟩)
      · exact Or.inl ⟨hX, hYpos⟩
    · rcases eq_or_lt_of_le hX with rfl | hXpos
      · exact False.elim (h3 ⟨by norm_num, by linarith⟩)
      · exact Or.inr ⟨hXpos, hY⟩
    · rcases le_total X Y with hle | hle
      · exact False.elim (h1 ⟨hX, hle⟩)
      · exact False.elim (h2 ⟨hY, hle⟩)

@[simp] theorem pairColor_eq_T0_iff {X Y : ℝ} : pairColor X Y = .T0 ↔ PairHasColor .T0 X Y := by
  refine ⟨fun h ↦ h ▸ pairHasColor_pairColor X Y, fun h ↦ ?_⟩
  rw [pairColor_def]; rw [pairHasColor_T0_iff] at h
  split_ifs with h1 h2 h3 h4
  · rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [h1.1, h1.2]
  · rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [h2.1, h2.2]
  · rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [h3.1, h3.2]
  · rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [h4.1, h4.2]
  · rfl

/-- Predicate stating that a triple of real numbers `(a, b, d)` has type `c : TripleColor`. -/
def TripleHasType (c : TripleColor) (a b d : ℝ) : Prop :=
  match c with
  | .T0 => ¬ ((a ≤ b ∧ b ≤ d) ∨ (d ≤ b ∧ b ≤ a))
  | .ofSeqType .T1 => 0 ≤ b - a ∧ b - a ≤ d - b
  | .ofSeqType .T2 => 0 ≤ d - b ∧ d - b ≤ b - a
  | .ofSeqType .T3 => 0 ≤ a - b ∧ a - b ≤ b - d
  | .ofSeqType .T4 => 0 ≤ b - d ∧ b - d ≤ a - b

/-- Definitional unfolding of `TripleHasType`. -/
theorem tripleHasType_def (c : TripleColor) (a b d : ℝ) :
    TripleHasType c a b d =
      match c with
      | .T0 => ¬ ((a ≤ b ∧ b ≤ d) ∨ (d ≤ b ∧ b ≤ a))
      | .ofSeqType .T1 => 0 ≤ b - a ∧ b - a ≤ d - b
      | .ofSeqType .T2 => 0 ≤ d - b ∧ d - b ≤ b - a
      | .ofSeqType .T3 => 0 ≤ a - b ∧ a - b ≤ b - d
      | .ofSeqType .T4 => 0 ≤ b - d ∧ b - d ≤ a - b := by rfl

@[simp, grind =] theorem tripleHasType_T0_iff {a b d : ℝ} :
    TripleHasType .T0 a b d ↔ ¬ ((a ≤ b ∧ b ≤ d) ∨ (d ≤ b ∧ b ≤ a)) := by rfl
@[simp, grind =] theorem tripleHasType_T1_iff {a b d : ℝ} :
    TripleHasType (.ofSeqType .T1) a b d ↔ 0 ≤ b - a ∧ b - a ≤ d - b := by rfl
@[simp, grind =] theorem tripleHasType_T2_iff {a b d : ℝ} :
    TripleHasType (.ofSeqType .T2) a b d ↔ 0 ≤ d - b ∧ d - b ≤ b - a := by rfl
@[simp, grind =] theorem tripleHasType_T3_iff {a b d : ℝ} :
    TripleHasType (.ofSeqType .T3) a b d ↔ 0 ≤ a - b ∧ a - b ≤ b - d := by rfl
@[simp, grind =] theorem tripleHasType_T4_iff {a b d : ℝ} :
    TripleHasType (.ofSeqType .T4) a b d ↔ 0 ≤ b - d ∧ b - d ≤ a - b := by rfl

/-- The consecutive-difference pair `(b - a, d - b)` has color `c` iff `(a, b, d)` has type `c`. -/
@[simp]
theorem pairHasColor_sub_iff {c : TripleColor} {a b d : ℝ} :
    PairHasColor c (b - a) (d - b) ↔ TripleHasType c a b d := by
  rcases c with _ | (_ | _ | _ | _)
  · simp only [pairHasColor_T0_iff, tripleHasType_T0_iff]
    refine ⟨fun h hmono ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hmono with ⟨m1, m2⟩ | ⟨m1, m2⟩ <;> linarith
    · push Not at h
      rcases lt_or_ge a b with hab | hba
      · have hdb : d < b := h.1 hab.le
        exact Or.inr ⟨by linarith, by linarith⟩
      · rcases eq_or_lt_of_le hba with rfl | hlt
        · rcases le_total b d with hbd | hdb
          · exact False.elim ((h.1 le_rfl).not_ge hbd)
          · exact False.elim ((h.2 hdb).false)
        · have hbd : b < d := lt_of_not_ge fun hbd ↦ (h.2 hbd).not_ge hlt.le
          exact Or.inl ⟨by linarith, by linarith⟩
  · rfl
  · rfl
  · simp only [pairHasColor_T3_iff, tripleHasType_T3_iff, neg_sub]
  · simp only [pairHasColor_T4_iff, tripleHasType_T4_iff, neg_sub]

/-- Canonical total triple-type assignment `tripleType a b d : TripleColor`. -/
noncomputable def tripleType (a b d : ℝ) : TripleColor :=
  pairColor (b - a) (d - b)

/-- Definitional unfolding of `tripleType`. -/
theorem tripleType_def (a b d : ℝ) : tripleType a b d = pairColor (b - a) (d - b) := by rfl

/-- Every triple `(a, b, d)` satisfies `TripleHasType (tripleType a b d) a b d`. -/
theorem tripleHasType_tripleType (a b d : ℝ) : TripleHasType (tripleType a b d) a b d :=
  pairHasColor_sub_iff.mp (pairHasColor_pairColor (b - a) (d - b))

@[simp]
theorem tripleType_eq_T0_iff {a b d : ℝ} : tripleType a b d = .T0 ↔ TripleHasType .T0 a b d := by
  rw [tripleType_def, pairColor_eq_T0_iff, pairHasColor_sub_iff]

private lemma isShiftedExponentialSeq_T1_of_forall_tripleHasType {A : Type*} [Fintype A]
    [LinearOrder A] (hA : Fintype.card A ≠ 2) {f : A → ℝ}
    (h : ∀ ⦃i j k : A⦄, i < j → j < k → TripleHasType (.ofSeqType .T1) (f i) (f j) (f k)) :
    IsShiftedExponentialSeq .T1 f := by
  by_cases h1 : Fintype.card A ≤ 1
  · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp h1
    exact isShiftedExponentialSeq_of_subsingleton .T1 f
  · have h3 : 3 ≤ Fintype.card A := by omega
    have hne : (Finset.univ : Finset A).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ]; omega
    set a₀ : A := Finset.univ.min' hne
    set a₁ : A := Finset.univ.max' hne
    have hcard_pair : ({a₀, a₁} : Finset A).card < (Finset.univ : Finset A).card := by
      have hle2 : ({a₀, a₁} : Finset A).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]
      omega
    obtain ⟨m, _, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_pair
    have ha₀_le : ∀ x : A, a₀ ≤ x := fun x ↦ Finset.min'_le _ x (Finset.mem_univ x)
    have hle_a₁ : ∀ x : A, x ≤ a₁ := fun x ↦ Finset.le_max' _ x (Finset.mem_univ x)
    have ha₀m : a₀ < m := lt_of_le_of_ne (ha₀_le m) fun hEq ↦ hm_not (by simp [hEq])
    have hma₁ : m < a₁ := lt_of_le_of_ne (hle_a₁ m) fun hEq ↦ hm_not (by simp [hEq])
    have hnonneg : ∀ i : A, 0 ≤ f i - f a₀ := fun i ↦ by
      rcases eq_or_lt_of_le (ha₀_le i) with hEq | ha₀i
      · rw [← hEq]; simp
      · rcases eq_or_lt_of_le (hle_a₁ i) with hEq1 | hia₁
        · rw [hEq1]; have hm := tripleHasType_T1_iff.mp (h ha₀m hma₁); linarith
        · exact (tripleHasType_T1_iff.mp (h ha₀i hia₁)).1
    refine ⟨f a₀, isWeaklyExponentialSeq_T1_iff.mpr ⟨hnonneg, fun i j hij ↦ ?_⟩⟩
    rcases eq_or_lt_of_le (ha₀_le i) with hEq | ha₀i
    · rw [← hEq]; linarith [hnonneg j]
    · have hij' := tripleHasType_T1_iff.mp (h ha₀i hij); linarith

/-- Monotone triple extraction on a finite linear order `A` with `Fintype.card A ≠ 2`: if every
strictly increasing triple `i < j < k` in `A` satisfies
`TripleHasType (.ofSeqType τ) (f i) (f j) (f k)`, then `f` is shifted-exponential of sequence type
`τ.fromTriple`. -/
theorem isShiftedExponentialSeq_of_forall_tripleHasType {A : Type*} [Fintype A] [LinearOrder A]
    (hA : Fintype.card A ≠ 2) {τ : SeqType} {f : A → ℝ}
    (h : ∀ ⦃i j k : A⦄, i < j → j < k → TripleHasType (.ofSeqType τ) (f i) (f j) (f k)) :
    IsShiftedExponentialSeq τ.fromTriple f := by
  cases τ with
  | T1 => exact isShiftedExponentialSeq_T1_of_forall_tripleHasType hA h
  | T3 =>
    rw [SeqType.fromTriple_T3, ← SeqType.neg_T1, ← isShiftedExponentialSeq_neg_iff]
    refine isShiftedExponentialSeq_T1_of_forall_tripleHasType hA fun i j k hij hjk ↦ ?_
    have ht := tripleHasType_T3_iff.mp (h hij hjk)
    exact tripleHasType_T1_iff.mpr ⟨by linarith, by linarith⟩
  | T4 =>
    have hod : IsShiftedExponentialSeq .T1 (fun x : Aᵒᵈ ↦ f (OrderDual.ofDual x)) :=
      isShiftedExponentialSeq_T1_of_forall_tripleHasType (by simpa using hA) fun x y z hxy hyz ↦ by
        have ht := tripleHasType_T4_iff.mp (h (i := OrderDual.ofDual z)
          (j := OrderDual.ofDual y) (k := OrderDual.ofDual x) hyz hxy)
        exact tripleHasType_T1_iff.mpr ⟨ht.1, ht.2⟩
    simpa using isShiftedExponentialSeq_orderDual_iff.mp hod
  | T2 =>
    rw [SeqType.fromTriple_T2, ← SeqType.neg_T2, ← isShiftedExponentialSeq_neg_iff]
    let g : A → ℝ := fun i ↦ -f i
    have hod : IsShiftedExponentialSeq .T1 (fun x : Aᵒᵈ ↦ g (OrderDual.ofDual x)) :=
      isShiftedExponentialSeq_T1_of_forall_tripleHasType (by simpa using hA) fun x y z hxy hyz ↦ by
        have ht := tripleHasType_T2_iff.mp (h (i := OrderDual.ofDual z)
          (j := OrderDual.ofDual y) (k := OrderDual.ofDual x) hyz hxy)
        dsimp only [g]; exact tripleHasType_T1_iff.mpr ⟨by linarith, by linarith⟩
    simpa [g] using (isShiftedExponentialSeq_orderDual_iff (f := g)).mp hod

/-- Specialization of `isShiftedExponentialSeq_of_forall_tripleHasType` to `Fin n` (`n ≠ 2`). -/
theorem isShiftedExponentialSeq_fin_of_forall_tripleHasType {n : ℕ} (hn : n ≠ 2) {τ : SeqType}
    {f : Fin n → ℝ}
    (h : ∀ ⦃i j k : Fin n⦄, i < j → j < k → TripleHasType (.ofSeqType τ) (f i) (f j) (f k)) :
    IsShiftedExponentialSeq τ.fromTriple f :=
  isShiftedExponentialSeq_of_forall_tripleHasType (by simpa using hn) h

/-- If every strictly increasing triple `i < j < k` in a finite linear order `A` has non-monotone
type `TripleColor.T0` under `f : A → ℝ`, then `Fintype.card A ≤ 4`. -/
theorem le_four_of_forall_tripleHasType_T0 {A : Type*} [Fintype A] [LinearOrder A] {f : A → ℝ}
    (h : ∀ ⦃i j k : A⦄, i < j → j < k → TripleHasType .T0 (f i) (f j) (f k)) :
    Fintype.card A ≤ 4 := by
  by_contra hgt
  have hcard : (3 - 1) * (3 - 1) + 1 ≤ Nat.card A := by rw [Nat.card_eq_fintype_card]; omega
  rcases exists_monotone_or_antitone_of_le_card hcard f with ⟨g, hg⟩ | ⟨g, hg⟩
  · exact tripleHasType_T0_iff.mp (h (g.strictMono (by decide : (0 : Fin 3) < 1))
      (g.strictMono (by decide : (1 : Fin 3) < 2))) (Or.inl ⟨hg (by decide), hg (by decide)⟩)
  · exact tripleHasType_T0_iff.mp (h (g.strictMono (by decide : (0 : Fin 3) < 1))
      (g.strictMono (by decide : (1 : Fin 3) < 2))) (Or.inr ⟨hg (by decide), hg (by decide)⟩)

private def midIdx1Val (l m j : ℕ) : ℕ :=
  if j < l then j else if j = l then l + m else j + 4

private def midIdx1 {D l : ℕ} (hl : l < D) (m : Fin 5) :
    Fin (2 * D - (l + 1)) ↪o Fin (2 * D + 3 - l) :=
  OrderEmbedding.ofStrictMono
    (fun j ↦ ⟨midIdx1Val l m.1 j.1, by
      dsimp only [midIdx1Val]; have := j.isLt; have := m.isLt; split_ifs <;> omega⟩)
    (fun j₁ j₂ hlt ↦ by
      have hj : j₁.1 < j₂.1 := hlt; have hm := m.isLt
      change midIdx1Val l m.1 j₁.1 < midIdx1Val l m.1 j₂.1
      dsimp only [midIdx1Val]; split_ifs <;> omega)

private def midIdx3Val (l m₁ m₂ m₃ j : ℕ) : ℕ :=
  if j < l then j else if j = l then l + m₁ else if j = l + 1 then l + m₂
  else if j = l + 2 then l + m₃ else j + 2

private def midIdx3 {D l : ℕ} (hl : l < D) {m₁ m₂ m₃ : Fin 5} (h12 : m₁ < m₂) (h23 : m₂ < m₃) :
    Fin (2 * D + 1 - l) ↪o Fin (2 * D + 3 - l) :=
  OrderEmbedding.ofStrictMono
    (fun j ↦ ⟨midIdx3Val l m₁.1 m₂.1 m₃.1 j.1, by
      dsimp only [midIdx3Val]; have := j.isLt; have := m₁.isLt; have := m₂.isLt; have := m₃.isLt
      split_ifs <;> omega⟩)
    (fun j₁ j₂ hlt ↦ by
      have hj : j₁.1 < j₂.1 := hlt; have h12' : m₁.1 < m₂.1 := h12; have h23' : m₂.1 < m₃.1 := h23
      have hm3 := m₃.isLt
      change midIdx3Val l m₁.1 m₂.1 m₃.1 j₁.1 < midIdx3Val l m₁.1 m₂.1 m₃.1 j₂.1
      dsimp only [midIdx3Val]; split_ifs <;> omega)

private lemma succAbove_val {n : ℕ} (p : Fin (n + 1)) (j : Fin n) :
    (p.succAbove j : ℕ) = if j.1 < p.1 then j.1 else j.1 + 1 := by
  by_cases h : j.1 < p.1
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h), Fin.val_castSucc]
    simp [h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using not_lt.mp h), Fin.val_succ]
    simp [h]

private lemma subTuple_midIdx3_eq {A : Type*} [LinearOrder A] {D l : ℕ} (hl : l < D)
    (e : Fin (2 * D + 3 - l) ↪o A) {m₁ m₂ m₃ m : Fin 5} (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (p : Fin ((2 * D - l) + 1)) (q : Fin ((2 * D - (l + 1)) + 1))
    (hval : ∀ j : Fin (2 * D - (l + 1)),
      midIdx3Val l m₁.1 m₂.1 m₃.1
        (if (if j.1 < q.1 then j.1 else j.1 + 1) < p.1
          then (if j.1 < q.1 then j.1 else j.1 + 1)
          else (if j.1 < q.1 then j.1 else j.1 + 1) + 1) = midIdx1Val l m.1 j.1) :
    subTuple (subTuple
      (subTuple (subTuple ((midIdx3 hl h12 h23).trans e)
        (Fin.castOrderIso (by omega : (2 * D - l) + 1 = 2 * D + 1 - l)).toOrderEmbedding)
        (Fin.succAboveOrderEmb p))
      (Fin.castOrderIso (by omega : (2 * D - (l + 1)) + 1 = 2 * D - l)).toOrderEmbedding)
      (Fin.succAboveOrderEmb q) = (midIdx1 hl m).trans e := by
  ext j
  simp only [subTuple_apply, RelEmbedding.coe_trans, Function.comp_apply,
    OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply, Fin.succAboveOrderEmb_apply]
  apply congrArg e; apply Fin.ext
  change midIdx3Val l m₁.1 m₂.1 m₃.1 (p.succAbove (Fin.cast _ (q.succAbove j)) : ℕ) =
    midIdx1Val l m.1 j.1
  rw [succAbove_val, Fin.val_cast, succAbove_val]; exact hval j

/-- If `l < D` and every `(2 * D + 1 - l)`-tuple `F` in `A` assigns `PairHasColor .T0` to the two
adjacent `partialEval l` evaluations omitting indices `l + 2` and `l`, then
`Fintype.card A ≤ 2 * D + 2 - l`. -/
theorem card_le_of_forall_partialEval_pairHasColor_T0 {A : Type*} [Fintype A] [LinearOrder A]
    {D l : ℕ} (hl : l < D) {φ : (Fin D ↪o A) → ℝ}
    (h : ∀ F : Fin (2 * D + 1 - l) ↪o A,
      PairHasColor .T0
        (partialEval l hl.le φ
          (subTuple (subTuple F (Fin.castOrderIso
            (by omega : (2 * D - l) + 1 = 2 * D + 1 - l)).toOrderEmbedding)
            (Fin.succAboveOrderEmb ⟨l + 2, by omega⟩)))
        (partialEval l hl.le φ
          (subTuple (subTuple F (Fin.castOrderIso
            (by omega : (2 * D - l) + 1 = 2 * D + 1 - l)).toOrderEmbedding)
            (Fin.succAboveOrderEmb ⟨l, by omega⟩)))) :
    Fintype.card A ≤ 2 * D + 2 - l := by
  by_contra hgt
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset A))
    (by rw [Finset.card_univ]; omega : 2 * D + 3 - l ≤ _)
  let e : Fin (2 * D + 3 - l) ↪o A := S.orderEmbOfFin hScard
  let z : Fin 5 → ℝ := fun m ↦ partialEval (l + 1) hl φ ((midIdx1 hl m).trans e)
  have h5 : Fintype.card (Fin 5) ≤ 4 := le_four_of_forall_tripleHasType_T0 (f := z)
    fun m₁ m₂ m₃ h12 h23 ↦ by
      have hp := h ((midIdx3 hl h12 h23).trans e)
      rw [partialEval_step hl φ, partialEval_step hl φ,
        subTuple_midIdx3_eq hl e h12 h23 ⟨l + 2, by omega⟩ ⟨l, by omega⟩ (m := m₂)
          (fun j ↦ by dsimp only [midIdx3Val, midIdx1Val]; split_ifs <;> omega),
        subTuple_midIdx3_eq hl e h12 h23 ⟨l + 2, by omega⟩ ⟨l + 1, by omega⟩ (m := m₁)
          (fun j ↦ by dsimp only [midIdx3Val, midIdx1Val]; split_ifs <;> omega),
        subTuple_midIdx3_eq hl e h12 h23 ⟨l, by omega⟩ ⟨l, by omega⟩ (m := m₃)
          (fun j ↦ by dsimp only [midIdx3Val, midIdx1Val]; split_ifs <;> omega),
        subTuple_midIdx3_eq hl e h12 h23 ⟨l, by omega⟩ ⟨l + 1, by omega⟩ (m := m₂)
          (fun j ↦ by dsimp only [midIdx3Val, midIdx1Val]; split_ifs <;> omega),
        pairHasColor_sub_iff] at hp
      exact hp
  simp at h5

/-- Specialization of `card_le_of_forall_partialEval_pairHasColor_T0` to `D = 2, l = 0`: if every
`5`-tuple `F = (a, b, c, d, e)` in `A` assigns `PairHasColor .T0` to
`(hypercubicEval φ (a, b, d, e), hypercubicEval φ (b, c, d, e))`, then `Fintype.card A ≤ 6`. -/
theorem le_six_of_forall_pairHasColor_T0 {A : Type*} [Fintype A] [LinearOrder A]
    {φ : (Fin 2 ↪o A) → ℝ}
    (h : ∀ F : Fin 5 ↪o A, PairHasColor .T0
      (hypercubicEval φ (subTuple F (Fin.succAboveOrderEmb 2)))
      (hypercubicEval φ (subTuple F (Fin.succAboveOrderEmb 0)))) : Fintype.card A ≤ 6 := by
  refine card_le_of_forall_partialEval_pairHasColor_T0 (D := 2) (l := 0) (by omega)
    (φ := φ) fun F ↦ ?_
  have hcast : subTuple F (Fin.castOrderIso (rfl : 5 = 5)).toOrderEmbedding = F := by
    ext j; rw [subTuple_apply]; rfl
  rw [hcast, show (⟨0 + 2, by omega⟩ : Fin 5) = 2 from rfl,
    show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, partialEval_zero, partialEval_zero]
  exact h F

/-- Counterexample at `n = 2`: on `Fin 2`, every strictly increasing triple of `![1, (0 : ℝ)]`
vacuously has type `T1`, yet `![1, (0 : ℝ)]` is not shifted-exponential of type `T1`. -/
theorem not_isShiftedExponentialSeq_T1_one_zero :
    (∀ ⦃i j k : Fin 2⦄, i < j → j < k →
      TripleHasType (.ofSeqType .T1) (![1, (0 : ℝ)] i) (![1, (0 : ℝ)] j) (![1, (0 : ℝ)] k)) ∧
    ¬ IsShiftedExponentialSeq .T1 ![1, (0 : ℝ)] := by
  refine ⟨fun i j k hij hjk ↦ by omega, fun ⟨t, ht⟩ ↦ ?_⟩
  rw [isWeaklyExponentialSeq_T1_iff, isExponentialSeq_iff] at ht
  have h0 := ht.1 0; have h01 := ht.2 (by decide : (0 : Fin 2) < 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h01; linarith

/-- Counterexample at `n = 3` for the `T2 ↔ T4` triple-to-sequence transposition: on `Fin 3`,
`![0, 2, (3 : ℝ)]` has all strictly increasing triples of type `T2` and is shifted-exponential of
sequence type `T4`, yet is not shifted-exponential of sequence type `T2`. -/
theorem not_isShiftedExponentialSeq_T2_zero_two_three :
    (∀ ⦃i j k : Fin 3⦄, i < j → j < k →
      TripleHasType (.ofSeqType .T2) (![0, 2, (3 : ℝ)] i) (![0, 2, (3 : ℝ)] j)
        (![0, 2, (3 : ℝ)] k)) ∧
    IsShiftedExponentialSeq .T4 ![0, 2, (3 : ℝ)] ∧
    ¬ IsShiftedExponentialSeq .T2 ![0, 2, (3 : ℝ)] := by
  have htri : ∀ ⦃i j k : Fin 3⦄, i < j → j < k →
      TripleHasType (.ofSeqType .T2) (![0, 2, (3 : ℝ)] i) (![0, 2, (3 : ℝ)] j)
        (![0, 2, (3 : ℝ)] k) := by
    intro i j k hij hjk
    have hi : i = 0 := Fin.ext (by omega); have hj : j = 1 := Fin.ext (by omega)
    have hk : k = 2 := Fin.ext (by omega)
    subst hi hj hk; rw [tripleHasType_T2_iff]; norm_num
  refine ⟨htri, isShiftedExponentialSeq_fin_of_forall_tripleHasType (by decide) htri,
    fun ⟨t, ht⟩ ↦ ?_⟩
  rw [isWeaklyExponentialSeq_T2_iff] at ht
  have h2 := ht.1 2; have h02 := ht.2 (by decide : (0 : Fin 3) < 2)
  have h2eq : ![0, 2, (3 : ℝ)] 2 = 3 := by simp
  have h0eq : ![0, 2, (3 : ℝ)] 0 = 0 := by simp
  rw [h2eq] at h2 h02; rw [h0eq] at h02; linarith

end TripleAndPairColors

/-! ### Exponentially separated functions -/

section ExponentialSeparation

/-- A real-valued function `φ : B → ℝ` has uniform weak sign (`HasSameSign φ`) if either all values
are nonnegative or all values are nonpositive. -/
def HasSameSign {B : Type*} (φ : B → ℝ) : Prop :=
  (∀ b : B, 0 ≤ φ b) ∨ ∀ b : B, φ b ≤ 0

/-- Definitional unfolding of `HasSameSign`. -/
theorem hasSameSign_def {B : Type*} (φ : B → ℝ) :
    HasSameSign φ = ((∀ b : B, 0 ≤ φ b) ∨ ∀ b : B, φ b ≤ 0) := by rfl
@[simp, grind =] theorem hasSameSign_iff {B : Type*} {φ : B → ℝ} :
    HasSameSign φ ↔ (∀ b : B, 0 ≤ φ b) ∨ ∀ b : B, φ b ≤ 0 := by rfl

/-- Precomposing preserves `HasSameSign`. -/
theorem HasSameSign.comp {B C : Type*} {φ : B → ℝ} (hφ : HasSameSign φ) (f : C → B) :
    HasSameSign (fun c ↦ φ (f c)) :=
  hφ.elim (fun h ↦ Or.inl fun c ↦ h (f c)) (fun h ↦ Or.inr fun c ↦ h (f c))

/-- Pointwise negation preserves `HasSameSign`. -/
theorem HasSameSign.neg {B : Type*} {φ : B → ℝ} (hφ : HasSameSign φ) :
    HasSameSign (fun b ↦ -φ b) :=
  hφ.elim (fun h ↦ Or.inr fun b ↦ neg_nonpos.mpr (h b))
    (fun h ↦ Or.inl fun b ↦ neg_nonneg.mpr (h b))

/-- Every function on a subsingleton domain satisfies `HasSameSign`. -/
theorem hasSameSign_of_subsingleton {B : Type*} [Subsingleton B] (φ : B → ℝ) : HasSameSign φ := by
  by_cases hne : Nonempty B
  · rcases hne with ⟨b₀⟩; rcases le_total 0 (φ b₀) with h0 | h0
    · exact Or.inl fun b ↦ Subsingleton.elim b b₀ ▸ h0
    · exact Or.inr fun b ↦ Subsingleton.elim b b₀ ▸ h0
  · exact Or.inl fun b ↦ (not_nonempty_iff.mp hne).elim b

/-- A real-valued function `φ : B → ℝ` is exponentially separated if all values share a weak sign
(`HasSameSign φ`) and any two distinct inputs `b ≠ b'` satisfy `2 * |φ b'| ≤ |φ b|` or
`2 * |φ b| ≤ |φ b'|`. -/
def IsExpSeparated {B : Type*} (φ : B → ℝ) : Prop :=
  HasSameSign φ ∧ ∀ ⦃b b' : B⦄, b ≠ b' → 2 * |φ b'| ≤ |φ b| ∨ 2 * |φ b| ≤ |φ b'|

/-- Definitional unfolding of `IsExpSeparated`. -/
theorem isExpSeparated_def {B : Type*} (φ : B → ℝ) :
    IsExpSeparated φ =
      (HasSameSign φ ∧ ∀ ⦃b b' : B⦄, b ≠ b' → 2 * |φ b'| ≤ |φ b| ∨ 2 * |φ b| ≤ |φ b'|) := by rfl
@[simp, grind =] theorem isExpSeparated_iff {B : Type*} {φ : B → ℝ} :
    IsExpSeparated φ ↔
      HasSameSign φ ∧ ∀ ⦃b b' : B⦄, b ≠ b' → 2 * |φ b'| ≤ |φ b| ∨ 2 * |φ b| ≤ |φ b'| := by rfl

/-- Precomposing an exponentially separated map with an injection preserves `IsExpSeparated`. -/
theorem IsExpSeparated.comp_embedding {B C : Type*} {φ : B → ℝ} (hφ : IsExpSeparated φ)
    (e : C ↪ B) : IsExpSeparated (fun c ↦ φ (e c)) :=
  ⟨hφ.1.comp e, fun _ _ hne ↦ hφ.2 (e.injective.ne hne)⟩

/-- Restricting an exponentially separated tuple function `φ : (Fin D ↪o A) → ℝ` to a subset
`S : Finset A` via `restrictTupleFun` preserves `IsExpSeparated`. -/
theorem IsExpSeparated.restrictTupleFun {A : Type*} [LinearOrder A] {D : ℕ}
    {φ : (Fin D ↪o A) → ℝ} (hφ : IsExpSeparated φ) (S : Finset A) :
    IsExpSeparated (Papers.arxiv_2602_18316.restrictTupleFun φ S) := by
  let emb : (Fin D ↪o S) ↪ (Fin D ↪o A) :=
    { toFun := fun a ↦ a.trans (finsetSubtypeEmb S)
      inj' := fun a₁ a₂ h ↦ by
        ext i; have hi := congrArg (fun g : Fin D ↪o A ↦ g i) h
        simpa only [RelEmbedding.trans_apply, finsetSubtypeEmb_apply] using hi }
  have hEq : Papers.arxiv_2602_18316.restrictTupleFun φ S = fun a ↦ φ (emb a) := by
    ext a; rw [restrictTupleFun_apply]; rfl
  rw [hEq]; exact hφ.comp_embedding emb

/-- The constant zero function on any type is exponentially separated. -/
theorem isExpSeparated_const_zero {B : Type*} : IsExpSeparated (fun _ : B ↦ (0 : ℝ)) :=
  ⟨Or.inl fun _ ↦ le_rfl, fun _ _ _ ↦ Or.inl (by norm_num)⟩

/-- Every function on a subsingleton type is vacuously exponentially separated. -/
theorem isExpSeparated_of_subsingleton {B : Type*} [Subsingleton B] (φ : B → ℝ) :
    IsExpSeparated φ :=
  ⟨hasSameSign_of_subsingleton φ, fun b b' hne ↦ absurd (Subsingleton.elim b b') hne⟩

/-- Every weakly-exponential sequence is exponentially separated. -/
theorem IsWeaklyExponentialSeq.isExpSeparated {A : Type*} [LinearOrder A] {τ : SeqType}
    {f : A → ℝ} (hf : IsWeaklyExponentialSeq τ f) : IsExpSeparated f := by
  cases τ with
  | T1 =>
    refine ⟨Or.inl hf.1, fun i j hne ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr (by rw [abs_of_nonneg (hf.1 i), abs_of_nonneg (hf.1 j)]; exact hf.2 h)
    · exact Or.inl (by rw [abs_of_nonneg (hf.1 i), abs_of_nonneg (hf.1 j)]; exact hf.2 h)
  | T2 =>
    refine ⟨Or.inl hf.1, fun i j hne ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (by rw [abs_of_nonneg (hf.1 i), abs_of_nonneg (hf.1 j)]; exact hf.2 h)
    · exact Or.inr (by rw [abs_of_nonneg (hf.1 i), abs_of_nonneg (hf.1 j)]; exact hf.2 h)
  | T3 =>
    refine ⟨Or.inr fun i ↦ neg_nonneg.mp (hf.1 i), fun i j hne ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr (by rw [abs_of_nonpos (neg_nonneg.mp (hf.1 i)),
        abs_of_nonpos (neg_nonneg.mp (hf.1 j))]; exact hf.2 h)
    · exact Or.inl (by rw [abs_of_nonpos (neg_nonneg.mp (hf.1 i)),
        abs_of_nonpos (neg_nonneg.mp (hf.1 j))]; exact hf.2 h)
  | T4 =>
    refine ⟨Or.inr fun i ↦ neg_nonneg.mp (hf.1 i), fun i j hne ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (by rw [abs_of_nonpos (neg_nonneg.mp (hf.1 i)),
        abs_of_nonpos (neg_nonneg.mp (hf.1 j))]; exact hf.2 h)
    · exact Or.inr (by rw [abs_of_nonpos (neg_nonneg.mp (hf.1 i)),
        abs_of_nonpos (neg_nonneg.mp (hf.1 j))]; exact hf.2 h)

private lemma exists_perm_isExponentialSeq_abs {n : ℕ} {g : Fin n → ℝ}
    (hg : ∀ ⦃i j : Fin n⦄, i ≠ j → 2 * |g j| ≤ |g i| ∨ 2 * |g i| ≤ |g j|) :
    ∃ σ : Equiv.Perm (Fin n), IsExponentialSeq (fun i ↦ |g (σ i)|) := by
  let σ := Tuple.sort (fun i : Fin n ↦ |g i|)
  have hmono : Monotone (fun i : Fin n ↦ |g (σ i)|) := Tuple.monotone_sort (fun i : Fin n ↦ |g i|)
  refine ⟨σ, fun i ↦ abs_nonneg _, fun i j hij ↦ ?_⟩
  rcases hg (σ.injective.ne (ne_of_lt hij)) with hle | hle
  · have hm := hmono hij.le; have h0 : 0 ≤ |g (σ j)| := abs_nonneg _; linarith
  · exact hle

/-- On any finite type `B`, `φ : B → ℝ` is exponentially separated if and only if its values can be
ordered via a bijection `e : Fin (Fintype.card B) ≃ B` into a weakly-exponential sequence. -/
theorem isExpSeparated_iff_exists_equiv_weaklyExponential {B : Type*} [Fintype B] {φ : B → ℝ} :
    IsExpSeparated φ ↔
      ∃ (e : Fin (Fintype.card B) ≃ B) (τ : SeqType),
        IsWeaklyExponentialSeq τ (fun i ↦ φ (e i)) := by
  refine ⟨fun hφ ↦ ?_, fun ⟨e, τ, hτ⟩ ↦ ?_⟩
  · let e₀ := (Fintype.equivFin B).symm
    obtain ⟨σ, hσ⟩ := exists_perm_isExponentialSeq_abs (g := fun i ↦ φ (e₀ i))
      fun _ _ hne ↦ hφ.2 (e₀.injective.ne hne)
    let e := σ.trans e₀
    rcases hφ.1 with hpos | hneg
    · exact ⟨e, .T1, isWeaklyExponentialSeq_T1_iff.mpr ⟨fun i ↦ hpos (e i), fun i j hij ↦ by
        simpa only [e, Equiv.trans_apply, abs_of_nonneg (hpos _)] using hσ.2 hij⟩⟩
    · exact ⟨e, .T3, isWeaklyExponentialSeq_T3_iff.mpr
        ⟨fun i ↦ neg_nonneg.mpr (hneg (e i)), fun i j hij ↦ by
          simpa only [e, Equiv.trans_apply, abs_of_nonpos (hneg _)] using hσ.2 hij⟩⟩
  · simpa only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using
      hτ.isExpSeparated.comp_embedding e.symm.toEmbedding

private lemma two_pow_mul_le_of_isExponentialSeq {u : ℕ} {g : Fin u → ℝ} (hg : IsExponentialSeq g)
    (h0 : 0 < u) : ∀ (m : ℕ) (hm : m < u), (2 : ℝ) ^ m * g ⟨0, h0⟩ ≤ g ⟨m, hm⟩
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := two_pow_mul_le_of_isExponentialSeq hg h0 m (by omega)
    have hstep : 2 * g ⟨m, by omega⟩ ≤ g ⟨m + 1, hm⟩ := hg.2 (by change m < m + 1; omega)
    calc (2 : ℝ) ^ (m + 1) * g ⟨0, h0⟩ = 2 * ((2 : ℝ) ^ m * g ⟨0, h0⟩) := by rw [pow_succ']; ring
      _ ≤ 2 * g ⟨m, by omega⟩ := by linarith
      _ ≤ g ⟨m + 1, hm⟩ := hstep

/-- Along any `u` (`1 ≤ u`) pairwise distinct inputs `b : Fin u ↪ B` of an exponentially separated
function `φ : B → ℝ`, there exist `i, j : Fin u` with `(2 : ℝ) ^ (u - 1) * |φ (b i)| ≤ |φ (b j)|`.
-/
theorem IsExpSeparated.exists_two_pow_mul_abs_le {B : Type*} {φ : B → ℝ} (hφ : IsExpSeparated φ)
    {u : ℕ} (hu : 1 ≤ u) (b : Fin u ↪ B) :
    ∃ i j : Fin u, (2 : ℝ) ^ (u - 1) * |φ (b i)| ≤ |φ (b j)| := by
  obtain ⟨σ, hσ⟩ := exists_perm_isExponentialSeq_abs (g := fun k : Fin u ↦ φ (b k))
    fun _ _ hne ↦ hφ.2 (b.injective.ne hne)
  exact ⟨σ ⟨0, by omega⟩, σ ⟨u - 1, by omega⟩,
    two_pow_mul_le_of_isExponentialSeq hσ (by omega) (u - 1) (by omega)⟩

/-- Distinct-index refinement of `IsExpSeparated.exists_two_pow_mul_abs_le` for `2 ≤ u`. -/
theorem IsExpSeparated.exists_ne_two_pow_mul_abs_le {B : Type*} {φ : B → ℝ}
    (hφ : IsExpSeparated φ) {u : ℕ} (hu : 2 ≤ u) (b : Fin u ↪ B) :
    ∃ i j : Fin u, i ≠ j ∧ (2 : ℝ) ^ (u - 1) * |φ (b i)| ≤ |φ (b j)| := by
  obtain ⟨σ, hσ⟩ := exists_perm_isExponentialSeq_abs (g := fun k : Fin u ↦ φ (b k))
    fun _ _ hne ↦ hφ.2 (b.injective.ne hne)
  exact ⟨σ ⟨0, by omega⟩, σ ⟨u - 1, by omega⟩,
    σ.injective.ne (Fin.ne_of_val_ne (by change 0 ≠ u - 1; omega)),
    two_pow_mul_le_of_isExponentialSeq hσ (by omega) (u - 1) (by omega)⟩

end ExponentialSeparation

/-! ### Simultaneous shifted-exponential subsequence extraction -/

section SimultaneousShiftedExponential

private def finsetInclusionOrderEmb {A : Type*} [LinearOrder A] {S T : Finset A} (hST : S ⊆ T) :
    S ↪o T :=
  OrderEmbedding.ofStrictMono (fun x ↦ ⟨x.1, hST x.2⟩) fun _ _ hlt ↦ hlt

private lemma exists_strict_chain_or_antichain {A : Type*} [LinearOrder A] {R : A → A → Prop}
    (hlt : ∀ ⦃x y : A⦄, R x y → x < y) (htrans : ∀ ⦃x y z : A⦄, R x y → R y z → R x z)
    (a b : ℕ) {U : Finset A} (hU : (a - 1) * (b - 1) + 1 ≤ U.card) :
    (∃ C ⊆ U, C.card = a ∧ ∀ ⦃x y : A⦄, x ∈ C → y ∈ C → x < y → R x y) ∨
      (∃ B ⊆ U, B.card = b ∧ ∀ ⦃x y : A⦄, x ∈ B → y ∈ B → x < y → ¬ R x y) := by
  classical
  induction a generalizing U with
  | zero => exact Or.inl ⟨∅, Finset.empty_subset U, Finset.card_empty, by simp⟩
  | succ a ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      exact Or.inl ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x,
        fun _ _ hu hv huv ↦ by simp_all⟩
    rcases eq_or_ne b 0 with rfl | hb
    · exact Or.inr ⟨∅, Finset.empty_subset U, Finset.card_empty, by simp⟩
    let p : A → Prop := fun x ↦ ∀ y ∈ U, ¬ R x y
    by_cases hM : b ≤ (U.filter p).card
    · obtain ⟨B, hBM, hBc⟩ := Finset.exists_subset_card_eq hM
      exact Or.inr ⟨B, hBM.trans (Finset.filter_subset p U), hBc, fun _ _ hx hy _ ↦
        (Finset.mem_filter.mp (hBM hx)).2 _ (Finset.filter_subset p U (hBM hy))⟩
    · have hcompl : (a - 1) * (b - 1) + 1 ≤ (U.filter fun x ↦ ¬ p x).card := by
        have hsum := Finset.card_filter_add_card_filter_not p (s := U)
        have hmul : (a + 1 - 1) * (b - 1) = (a - 1) * (b - 1) + (b - 1) := by
          simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha)] using
            Nat.add_mul (a - 1) 1 (b - 1)
        omega
      rcases ih hcompl with ⟨C, hCU', hCc, hCch⟩ | ⟨B, hBU', hBc, hBanti⟩
      · have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
        set c₁ := C.max' hCne; have hc₁C : c₁ ∈ C := C.max'_mem hCne
        have hle_c₁ : ∀ w ∈ C, w ≤ c₁ := fun w hw ↦ C.le_max' w hw
        have hc₁_not : ¬ p c₁ := (Finset.mem_filter.mp (hCU' hc₁C)).2
        dsimp only [p] at hc₁_not; push Not at hc₁_not
        rcases hc₁_not with ⟨y, hyU, hRc₁y⟩
        have hc₁y : c₁ < y := hlt hRc₁y
        have hy_not : y ∉ C := fun hyC ↦ (lt_of_le_of_lt (hle_c₁ y hyC) hc₁y).false
        refine Or.inl ⟨insert y C,
          Finset.insert_subset_iff.mpr ⟨hyU, hCU'.trans (Finset.filter_subset _ U)⟩,
          by rw [Finset.card_insert_of_notMem hy_not, hCc], fun u v hu hv huv ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | huC <;>
          rcases Finset.mem_insert.mp hv with rfl | hvC
        · exact huv.false.elim
        · exact absurd (lt_of_le_of_lt (hle_c₁ v hvC) hc₁y) (not_lt_of_gt huv)
        · rcases eq_or_lt_of_le (hle_c₁ u huC) with hEq | huc₁
          · rw [hEq]; exact hRc₁y
          · exact htrans (hCch huC hc₁C huc₁) hRc₁y
        · exact hCch huC hvC huv
      · exact Or.inr ⟨B, hBU'.trans (Finset.filter_subset _ U), hBc, hBanti⟩

private def monoStepThreshold : ℕ → ℕ → ℕ → ℕ
  | 0, k, _ => k
  | _ + 1, _, 0 => 1
  | s + 1, k, m + 1 =>
      (max k (monoStepThreshold s k k)) ^ (s + 1) * monoStepThreshold (s + 1) k m + 1

private lemma one_le_monoStepThreshold (s : ℕ) {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    1 ≤ monoStepThreshold s k m := by
  cases s with
  | zero => simp [monoStepThreshold]; omega
  | succ s => cases m <;> simp [monoStepThreshold]

private def monoExpBound : ℕ → ℕ
  | 0 => 1
  | s + 1 => s + 3 + monoExpBound s

private lemma one_le_monoExpBound (s : ℕ) : 1 ≤ monoExpBound s := by
  cases s <;> simp [monoExpBound]; omega

private lemma monoStepThreshold_le_two_pow (s : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    monoStepThreshold s k k ≤ 2 ^ (k ^ monoExpBound s) := by
  induction s with
  | zero => simp only [monoStepThreshold, monoExpBound, pow_one]; exact Nat.lt_two_pow_self.le
  | succ s ih =>
    set d := monoExpBound s; have hd : 1 ≤ d := one_le_monoExpBound s
    let M := max k (monoStepThreshold s k k)
    have hM_le : M ≤ 2 ^ (k ^ d) := max_le (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow (by omega) k))) ih
    have hm_pow : ∀ m : ℕ, monoStepThreshold (s + 1) k m ≤ (2 * M ^ (s + 1)) ^ m := by
      intro m; induction m with
      | zero => simp [monoStepThreshold]
      | succ m ihm =>
        simp only [monoStepThreshold]
        have hprod_pos : 1 ≤ M ^ (s + 1) * monoStepThreshold (s + 1) k m :=
          Nat.mul_pos (Nat.one_le_pow _ _ (by dsimp [M]; omega))
            (one_le_monoStepThreshold (s + 1) hk m)
        calc M ^ (s + 1) * monoStepThreshold (s + 1) k m + 1
            ≤ 2 * (M ^ (s + 1) * monoStepThreshold (s + 1) k m) := by omega
          _ = 2 * M ^ (s + 1) * monoStepThreshold (s + 1) k m := by ring
          _ ≤ 2 * M ^ (s + 1) * (2 * M ^ (s + 1)) ^ m := Nat.mul_le_mul_left _ ihm
          _ = (2 * M ^ (s + 1)) ^ (m + 1) := by ring
    have hbase : 2 * M ^ (s + 1) ≤ 2 ^ ((s + 2) * k ^ d) := by
      have h1 : M ^ (s + 1) ≤ (2 ^ (k ^ d)) ^ (s + 1) := Nat.pow_le_pow_left hM_le (s + 1)
      rw [← pow_mul, mul_comm (k ^ d)] at h1
      have hkd1 : 1 ≤ k ^ d := Nat.one_le_pow d k (by omega)
      have hexp_add : (s + 2) * k ^ d = (s + 1) * k ^ d + k ^ d := by ring
      calc 2 * M ^ (s + 1) ≤ 2 * 2 ^ ((s + 1) * k ^ d) := Nat.mul_le_mul_left 2 h1
        _ = 2 ^ ((s + 1) * k ^ d + 1) := by rw [pow_succ']
        _ ≤ 2 ^ ((s + 2) * k ^ d) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpowk : (2 * M ^ (s + 1)) ^ k ≤ 2 ^ ((s + 2) * k ^ (d + 1)) := by
      calc (2 * M ^ (s + 1)) ^ k ≤ (2 ^ ((s + 2) * k ^ d)) ^ k := Nat.pow_le_pow_left hbase k
        _ = 2 ^ ((s + 2) * k ^ (d + 1)) := by rw [← pow_mul, pow_succ, mul_assoc]
    have hexp : (s + 2) * k ^ (d + 1) ≤ k ^ monoExpBound (s + 1) := by
      have hs2 : s + 2 ≤ k ^ (s + 2) :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hk (s + 2))
      calc (s + 2) * k ^ (d + 1) ≤ k ^ (s + 2) * k ^ (d + 1) := Nat.mul_le_mul_right _ hs2
        _ = k ^ (s + 3 + d) := by rw [← pow_add, show s + 2 + (d + 1) = s + 3 + d by omega]
        _ = k ^ monoExpBound (s + 1) := rfl
    exact (hm_pow k).trans (hpowk.trans (Nat.pow_le_pow_right (by omega) hexp))

private lemma coord_step_aux {A : Type*} [LinearOrder A] {s M : ℕ} (hM : 2 ≤ M)
    {U₀ : Finset A} {a₀ : A} (ha₀U : a₀ ∈ U₀) (ha₀_le : ∀ x ∈ U₀, a₀ ≤ x)
    {ψ : Fin (s + 1) → A → ℝ} (hmono : ∀ r, MonotoneOn (ψ r) U₀) :
    ∀ (t : ℕ) (ht : t ≤ s + 1) {V : Finset A} (_hVU : V ⊆ U₀.erase a₀) {target : ℕ}
      (_htarget : 1 ≤ target) (_hVcard : M ^ t * target ≤ V.card),
      (∃ (r : Fin (s + 1)) (C' : Finset A), C' ⊆ U₀ ∧ M ≤ C'.card ∧
        IsExponentialSeq (fun x : C' ↦ ψ r x.1 - ψ r a₀)) ∨
      (∃ V' ⊆ V, target ≤ V'.card ∧
        ∀ (j : Fin t), ∀ y ∈ V', ∀ z ∈ V',
          2 * (ψ ⟨j.1, by omega⟩ z - ψ ⟨j.1, by omega⟩ y) ≤
            ψ ⟨j.1, by omega⟩ z - ψ ⟨j.1, by omega⟩ a₀)
  | 0, _, V, _, _, _, hVcard =>
      Or.inr ⟨V, Finset.Subset.rfl, by simpa using hVcard, fun j ↦ j.elim0⟩
  | t + 1, ht, V, hVU, target, htarget, hVcard => by
      classical
      have hcard' : M ^ t * (M * target) ≤ V.card := by
        simpa only [pow_succ, mul_assoc] using hVcard
      rcases coord_step_aux hM ha₀U ha₀_le hmono t (by omega) hVU (Nat.mul_pos (by omega) htarget)
          hcard' with hleft | ⟨V₁, hV₁V, hV₁card, hprev⟩
      · exact Or.inl hleft
      · let r : Fin (s + 1) := ⟨t, ht⟩
        let R : A → A → Prop := fun x y ↦
          x < y ∧ 0 ≤ ψ r x - ψ r a₀ ∧ 2 * (ψ r x - ψ r a₀) ≤ ψ r y - ψ r a₀
        have hVU₀ : V₁ ⊆ U₀ := hV₁V.trans (hVU.trans (Finset.erase_subset a₀ U₀))
        have htrans : ∀ ⦃x y z : A⦄, R x y → R y z → R x z :=
          fun _ _ _ hxy hyz ↦ ⟨hxy.1.trans hyz.1, hxy.2.1, by linarith [hyz.2.1, hxy.2.2, hyz.2.2]⟩
        have hMirsky : (M - 1 - 1) * (target + 1 - 1) + 1 ≤ V₁.card := by
          obtain ⟨m0, hm0⟩ := Nat.exists_eq_add_of_le hM
          rw [hm0] at hV₁card ⊢; have hm0_sub : 2 + m0 - 1 - 1 = m0 := by omega
          rw [hm0_sub, Nat.add_sub_cancel]
          have hm : m0 * target + 2 * target = (2 + m0) * target := by ring
          omega
        rcases exists_strict_chain_or_antichain (R := R) (fun _ _ h ↦ h.1) htrans
            (M - 1) (target + 1) hMirsky with
          ⟨C, hCV₁, hCc, hCch⟩ | ⟨B, hBV₁, hBc, hBanti⟩
        · have ha₀_not : a₀ ∉ C := fun haC ↦
            (Finset.mem_erase.mp (hVU (hV₁V (hCV₁ haC)))).1 rfl
          refine Or.inl ⟨r, insert a₀ C, Finset.insert_subset_iff.mpr ⟨ha₀U, hCV₁.trans hVU₀⟩,
            by rw [Finset.card_insert_of_notMem ha₀_not, hCc]; omega, ?_, ?_⟩
          · rintro ⟨x, hx⟩
            rcases Finset.mem_insert.mp hx with rfl | hxC
            · simp
            · have hxU : x ∈ U₀ := hVU₀ (hCV₁ hxC); linarith [hmono r ha₀U hxU (ha₀_le x hxU)]
          · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
            have hlt_xy : x < y := hxy
            rcases Finset.mem_insert.mp hx with rfl | hxC
            · rcases Finset.mem_insert.mp hy with rfl | hyC
              · exact hlt_xy.false.elim
              · have hyU : y ∈ U₀ := hVU₀ (hCV₁ hyC); linarith [hmono r ha₀U hyU (ha₀_le y hyU)]
            · rcases Finset.mem_insert.mp hy with rfl | hyC
              · exact absurd (ha₀_le x (hVU₀ (hCV₁ hxC))) (not_le_of_gt hlt_xy)
              · exact (hCch hxC hyC hlt_xy).2.2
        · have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
          let b₀ := B.min' hBne; have hb₀B : b₀ ∈ B := B.min'_mem hBne
          have hb₀U : b₀ ∈ U₀ := hVU₀ (hBV₁ hb₀B)
          have hb₀0 : 0 ≤ ψ r b₀ - ψ r a₀ := by linarith [hmono r ha₀U hb₀U (ha₀_le b₀ hb₀U)]
          refine Or.inr ⟨B.erase b₀, (Finset.erase_subset b₀ B).trans (hBV₁.trans hV₁V),
            by rw [Finset.card_erase_of_mem hb₀B, hBc]; omega, fun j y hy z hz ↦ ?_⟩
          by_cases hjt : j.1 < t
          · exact hprev ⟨j.1, hjt⟩ y (hBV₁ (Finset.erase_subset b₀ B hy))
              z (hBV₁ (Finset.erase_subset b₀ B hz))
          · have hjr : (⟨j.1, by omega⟩ : Fin (s + 1)) = r := Fin.ext (by dsimp [r]; omega)
            rw [hjr]
            have hyB : y ∈ B := (Finset.mem_erase.mp hy).2
            have hzB : z ∈ B := (Finset.mem_erase.mp hz).2
            have hb₀z : b₀ < z := lt_of_le_of_ne (B.min'_le z hzB)
              (Ne.symm (Finset.mem_erase.mp hz).1)
            have hz_lt : ψ r z - ψ r a₀ < 2 * (ψ r b₀ - ψ r a₀) := by
              by_contra hge; exact hBanti hb₀B hzB hb₀z ⟨hb₀z, hb₀0, not_lt.mp hge⟩
            have hy_ge : ψ r b₀ ≤ ψ r y := hmono r hb₀U (hVU₀ (hBV₁ hyB)) (B.min'_le y hyB)
            linarith

private lemma exists_monotone_T1_or_T4_subset {A : Type*} [LinearOrder A] (s : ℕ) {k : ℕ}
    (hk : 2 ≤ k) :
    ∀ (m : ℕ) {U₀ : Finset A} {ψ : Fin s → A → ℝ}
      (_hmono : ∀ r, MonotoneOn (ψ r) U₀)
      (_hm : 1 ≤ m) (_hcard : monoStepThreshold s k m ≤ U₀.card),
      (∃ (S : Finset A) (τ : Fin s → SeqType), S ⊆ U₀ ∧ S.card = k ∧
        ∀ r, IsShiftedExponentialSeq (τ r) (fun x : S ↦ ψ r x.1)) ∨
      (∃ (S : Finset A) (hSne : S.Nonempty), S ⊆ U₀ ∧ S.card = m ∧
        ∀ r, IsWeaklyExponentialSeq .T4 (fun x : S ↦ ψ r x.1 - ψ r (S.max' hSne))) := by
  classical
  induction s with
  | zero =>
    intro m U₀ ψ _ _ hcard; simp only [monoStepThreshold] at hcard
    obtain ⟨S, hSU, hSc⟩ := Finset.exists_subset_card_eq hcard
    exact Or.inl ⟨S, Fin.elim0, hSU, hSc, fun r ↦ r.elim0⟩
  | succ s ih_s =>
    intro m; induction m with
    | zero => intro _ _ _ hm _; omega
    | succ m ih_m =>
      intro U₀ ψ hmono _ hcard
      rcases eq_or_ne m 0 with rfl | hm0
      · obtain ⟨z, hz⟩ := Finset.card_pos.mp
          (lt_of_lt_of_le Nat.zero_lt_one (le_trans (one_le_monoStepThreshold (s + 1) hk 1) hcard))
        have hSne : ({z} : Finset A).Nonempty := Finset.singleton_nonempty z
        refine Or.inr ⟨{z}, hSne, Finset.singleton_subset_iff.mpr hz, Finset.card_singleton z,
          fun r ↦ isWeaklyExponentialSeq_T4_iff.mpr ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩⟩
        · have hx : x.1 = z := Finset.mem_singleton.mp x.2
          have hmax : ({z} : Finset A).max' hSne = z := Finset.max'_singleton z
          rw [hx, hmax]; norm_num
        · have hlt_xy : x.1 < y.1 := hxy
          rw [Finset.mem_singleton.mp x.2, Finset.mem_singleton.mp y.2] at hlt_xy
          exact hlt_xy.false.elim
      · have hm_pos : 1 ≤ m := by omega
        simp only [monoStepThreshold] at hcard
        set M := max k (monoStepThreshold s k k)
        have hM2 : 2 ≤ M := le_trans hk (le_max_left _ _)
        have hposM : 1 ≤ M ^ (s + 1) * monoStepThreshold (s + 1) k m :=
          Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (one_le_monoStepThreshold (s + 1) hk m)
        have hUne : U₀.Nonempty := Finset.card_pos.mp (by omega)
        let a₀ := U₀.min' hUne; have ha₀U : a₀ ∈ U₀ := U₀.min'_mem hUne
        have ha₀_le : ∀ x ∈ U₀, a₀ ≤ x := fun x hx ↦ U₀.min'_le x hx
        have hVcard : M ^ (s + 1) * monoStepThreshold (s + 1) k m ≤ (U₀.erase a₀).card := by
          rw [Finset.card_erase_of_mem ha₀U]; omega
        rcases coord_step_aux hM2 ha₀U ha₀_le hmono (s + 1) le_rfl Finset.Subset.rfl
            (one_le_monoStepThreshold (s + 1) hk m) hVcard with
          ⟨r, C', hC'U, hMC', hC'exp⟩ | ⟨V', hV'U, hV'card, hT4step⟩
        · have hex_S : ∃ (S : Finset A) (σ : Fin s → SeqType), S ⊆ C' ∧ S.card = k ∧
              ∀ j : Fin s, IsShiftedExponentialSeq (σ j) (fun x : S ↦ ψ (r.succAbove j) x.1) := by
            rcases ih_s k (fun j ↦ (hmono (r.succAbove j)).mono hC'U) (by omega)
                ((le_max_right _ _).trans hMC') with
              ⟨S, σ, hSC', hSc, hS⟩ | ⟨S, _, hSC', hSc, hS⟩
            · exact ⟨S, σ, hSC', hSc, hS⟩
            · exact ⟨S, fun _ ↦ .T4, hSC', hSc, fun j ↦ ⟨_, hS j⟩⟩
          rcases hex_S with ⟨S, σ, hSC', hSc, hS⟩
          have hex_j : ∀ (i : Fin (s + 1)), i ≠ r → ∃ j : Fin s, r.succAbove j = i :=
            fun _ hir ↦ Fin.exists_succAbove_eq hir
          refine Or.inl ⟨S, fun i ↦ if h : i = r then .T1 else σ (hex_j i h).choose,
            hSC'.trans hC'U, hSc, fun i ↦ ?_⟩
          by_cases hir : i = r
          · subst hir; simp only [↓reduceDIte]
            exact ⟨ψ i a₀, (isWeaklyExponentialSeq_T1_iff.mpr hC'exp).comp_orderEmbedding
              (finsetInclusionOrderEmb hSC')⟩
          · simp only [hir, ↓reduceDIte]
            simpa only [(hex_j i hir).choose_spec] using hS (hex_j i hir).choose
        · have hV'U₀ : V' ⊆ U₀ := hV'U.trans (Finset.erase_subset a₀ U₀)
          rcases ih_m (fun r ↦ (hmono r).mono hV'U₀) hm_pos hV'card with
            ⟨S, τ, hSV', hSc, hS⟩ | ⟨S', hS'ne, hS'V', hS'c, hS'⟩
          · exact Or.inl ⟨S, τ, hSV'.trans hV'U₀, hSc, hS⟩
          · have ha₀_not : a₀ ∉ S' := fun haS' ↦
              (Finset.mem_erase.mp (hV'U (hS'V' haS'))).1 rfl
            let S := insert a₀ S'; have hSne : S.Nonempty := Finset.insert_nonempty a₀ S'
            let z := S'.max' hS'ne; have hzS' : z ∈ S' := S'.max'_mem hS'ne
            have hmax_eq : S.max' hSne = z := by
              refine le_antisymm (Finset.max'_le S _ _ fun x hx ↦ ?_)
                (Finset.le_max' S z (Finset.mem_insert_of_mem hzS'))
              rcases Finset.mem_insert.mp hx with rfl | hxS'
              · exact ha₀_le z (hV'U₀ (hS'V' hzS'))
              · exact S'.le_max' x hxS'
            refine Or.inr ⟨S, hSne, Finset.insert_subset_iff.mpr ⟨ha₀U, hS'V'.trans hV'U₀⟩,
              by rw [Finset.card_insert_of_notMem ha₀_not, hS'c], fun r ↦ ?_⟩
            rw [hmax_eq, isWeaklyExponentialSeq_T4_iff]
            refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ ?_⟩
            · have hxle : x ≤ z := by rw [← hmax_eq]; exact S.le_max' x hx
              have hxU : x ∈ U₀ := (Finset.insert_subset_iff.mpr ⟨ha₀U, hS'V'.trans hV'U₀⟩) hx
              linarith [hmono r hxU (hV'U₀ (hS'V' hzS')) hxle]
            · have hlt_xy : x < y := hxy
              rcases Finset.mem_insert.mp hx with rfl | hxS'
              · rcases Finset.mem_insert.mp hy with rfl | hyS'
                · exact hlt_xy.false.elim
                · have hstep : 2 * (ψ r z - ψ r y) ≤ ψ r z - ψ r a₀ := by
                    simpa only [Fin.eta] using hT4step ⟨r.1, r.isLt⟩ y (hS'V' hyS') z (hS'V' hzS')
                  linarith
              · rcases Finset.mem_insert.mp hy with rfl | hyS'
                · exact absurd (ha₀_le x (hV'U₀ (hS'V' hxS'))) (not_le_of_gt hlt_xy)
                · exact @(isWeaklyExponentialSeq_T4_iff.mp (hS' r)).2 ⟨x, hxS'⟩ ⟨y, hyS'⟩ hlt_xy

private lemma exists_simultaneous_monotoneOn {A : Type*} [LinearOrder A] :
    ∀ (s : ℕ) {M : ℕ} (_hM : 1 ≤ M) {U : Finset A} (_hU : M ^ (2 ^ s) ≤ U.card)
      (φ : Fin s → A → ℝ),
      ∃ (U' : Finset A) (sgn : Fin s → Bool), U' ⊆ U ∧ M ≤ U'.card ∧
        ∀ r : Fin s, MonotoneOn (fun x ↦ if sgn r then φ r x else -φ r x) U'
  | 0, _, _, U, hU, _ => ⟨U, Fin.elim0, Finset.Subset.rfl, by simpa using hU, fun r ↦ r.elim0⟩
  | s + 1, M, hM, U, hU, φ => by
      let P := M ^ (2 ^ s)
      have hP1 : 1 ≤ P := Nat.one_le_pow _ _ hM
      have hES : (P - 1) * (P - 1) + 1 ≤ U.card := by
        have hsq : P * P ≤ U.card := by
          have heq : M ^ (2 ^ (s + 1)) = P * P := by
            dsimp only [P]; rw [pow_succ, pow_mul, Nat.pow_two]
          rwa [heq] at hU
        obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hP1; rw [hp] at hsq ⊢
        have h1 : (1 + p - 1) * (1 + p - 1) + 1 = p * p + 1 := by simp
        have h2 : (1 + p) * (1 + p) = p * p + 2 * p + 1 := by ring
        omega
      rcases Finset.exists_subset_card_eq_monotoneOn_or_strictAntiOn P P hES (φ 0) with
        ⟨U₁, hU₁U, hU₁c, hmono0⟩ | ⟨U₁, hU₁U, hU₁c, hanti0⟩
      · obtain ⟨U', sgn', hU'₁, hMU', hmono'⟩ :=
          exists_simultaneous_monotoneOn s hM (by rw [hU₁c]) (fun j : Fin s ↦ φ j.succ)
        refine ⟨U', fun i ↦ if h : i = 0 then true else sgn' (i.pred h),
          hU'₁.trans hU₁U, hMU', Fin.cases (by simpa using hmono0.mono hU'₁) fun j ↦ ?_⟩
        simpa [Fin.succ_ne_zero] using hmono' j
      · obtain ⟨U', sgn', hU'₁, hMU', hmono'⟩ :=
          exists_simultaneous_monotoneOn s hM (by rw [hU₁c]) (fun j : Fin s ↦ φ j.succ)
        refine ⟨U', fun i ↦ if h : i = 0 then false else sgn' (i.pred h),
          hU'₁.trans hU₁U, hMU', Fin.cases ?_ fun j ↦ by simpa [Fin.succ_ne_zero] using hmono' j⟩
        intro x hx y hy hxy; simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        linarith [hanti0.antitoneOn (hU'₁ hx) (hU'₁ hy) hxy]

private lemma exists_shiftedExponential_subset_of_pow_le {A : Type*} [Fintype A] [LinearOrder A]
    (s : ℕ) {k : ℕ} (hk : 2 ≤ k) (hN : 2 ^ (k ^ (s + monoExpBound s)) ≤ Fintype.card A)
    (φ : Fin s → A → ℝ) :
    ∃ (S : Finset A) (τ : Fin s → SeqType) (w : Fin s → ℝ),
      S.card = k ∧ ∀ r : Fin s, IsWeaklyExponentialSeq (τ r) (fun x : S ↦ φ r x.1 - w r) := by
  let M := monoStepThreshold s k k
  have hM_pow : M ^ (2 ^ s) ≤ Fintype.card A := by
    have h1 : M ^ (2 ^ s) ≤ (2 ^ (k ^ monoExpBound s)) ^ (2 ^ s) :=
      Nat.pow_le_pow_left (monoStepThreshold_le_two_pow s hk) (2 ^ s)
    rw [← pow_mul] at h1
    have h2 : k ^ monoExpBound s * 2 ^ s ≤ k ^ (s + monoExpBound s) := by
      rw [mul_comm, Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk s)
    exact (h1.trans (Nat.pow_le_pow_right (by omega) h2)).trans hN
  obtain ⟨U₀, sgn, _, hMU₀, hmono⟩ := exists_simultaneous_monotoneOn s
    (one_le_monoStepThreshold s hk k) (U := (Finset.univ : Finset A)) (by simpa using hM_pow) φ
  let ψ : Fin s → A → ℝ := fun r x ↦ if sgn r then φ r x else -φ r x
  have hex : ∃ (S : Finset A) (σ : Fin s → SeqType), S ⊆ U₀ ∧ S.card = k ∧
      ∀ r, IsShiftedExponentialSeq (σ r) (fun x : S ↦ ψ r x.1) := by
    rcases exists_monotone_T1_or_T4_subset s hk k (ψ := ψ) hmono (by omega) hMU₀ with
      ⟨S, σ, hSU, hSc, hS⟩ | ⟨S, _, hSU, hSc, hS⟩
    · exact ⟨S, σ, hSU, hSc, hS⟩
    · exact ⟨S, fun _ ↦ .T4, hSU, hSc, fun r ↦ ⟨_, hS r⟩⟩
  rcases hex with ⟨S, σ, _, hSc, hS⟩
  have hφS : ∀ r : Fin s, ∃ (τ_r : SeqType) (w_r : ℝ),
      IsWeaklyExponentialSeq τ_r (fun x : S ↦ φ r x.1 - w_r) := fun r ↦ by
    by_cases hsgn : sgn r = true
    · rcases hS r with ⟨w_r, hw_r⟩; exact ⟨σ r, w_r, by simpa [ψ, hsgn] using hw_r⟩
    · have hneg : IsShiftedExponentialSeq (σ r) (fun x : S ↦ -φ r x.1) := by
        simpa [ψ, Bool.eq_false_iff.mpr hsgn] using hS r
      rcases hneg.neg with ⟨w_r, hw_r⟩
      exact ⟨(σ r).neg, w_r, by simpa only [neg_neg] using hw_r⟩
  exact ⟨S, fun r ↦ (hφS r).choose, fun r ↦ (hφS r).choose_spec.choose,
    hSc, fun r ↦ (hφS r).choose_spec.choose_spec⟩

/-- Simultaneous shifted-exponential subsequence extraction: for every `s : ℕ`, there exists an
exponent `C ≥ 1` such that for every finite linear order `A` and every family `φ : Fin s → A → ℝ`,
there exist `S : Finset A`, sequence types `τ : Fin s → SeqType`, and shifts `w : Fin s → ℝ` with
`Fintype.card A ≤ 2 ^ (S.card ^ C)` (and `1 ≤ S.card` whenever `1 ≤ Fintype.card A`) such that
`x ↦ φ r x.1 - w r` is weakly-exponential of type `τ r` on `S` for every `r : Fin s`. -/
theorem exists_simultaneous_shiftedExponential (s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (A : Type*) [Fintype A] [LinearOrder A] (φ : Fin s → A → ℝ),
        ∃ (S : Finset A) (τ : Fin s → SeqType) (w : Fin s → ℝ),
          Fintype.card A ≤ 2 ^ (S.card ^ C) ∧
          (1 ≤ Fintype.card A → 1 ≤ S.card) ∧
          ∀ r : Fin s, IsWeaklyExponentialSeq (τ r) (fun x : S ↦ φ r x.1 - w r) := by
  let D_exp : ℕ := s + monoExpBound s
  let C : ℕ := 2 * D_exp
  refine ⟨C, by have := one_le_monoExpBound s; dsimp [C, D_exp]; omega, fun A _ _ φ ↦ ?_⟩
  set N := Fintype.card A
  have hsmall : ∀ {m : ℕ}, m ≤ 2 → m ≤ N → N ≤ 2 ^ (m ^ C) →
      ∃ (S : Finset A) (τ : Fin s → SeqType) (w : Fin s → ℝ),
        N ≤ 2 ^ (S.card ^ C) ∧ (1 ≤ m → 1 ≤ S.card) ∧
        ∀ r : Fin s, IsWeaklyExponentialSeq (τ r) (fun x : S ↦ φ r x.1 - w r) := by
    intro m hm hNm hbound
    obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset A)) (by simpa)
    have hcardS : Fintype.card S ≤ 2 := by rw [Fintype.card_coe, hSc]; exact hm
    have hex : ∀ r : Fin s, ∃ (τ_r : SeqType) (w_r : ℝ),
        IsWeaklyExponentialSeq τ_r (fun x : S ↦ φ r x.1 - w_r) := fun r ↦
      exists_seqType_isShiftedExponentialSeq_of_card_le_two hcardS (fun x : S ↦ φ r x.1)
    exact ⟨S, fun r ↦ (hex r).choose, fun r ↦ (hex r).choose_spec.choose,
      by rwa [hSc], fun h1 ↦ by rw [hSc]; exact h1, fun r ↦ (hex r).choose_spec.choose_spec⟩
  by_cases hN0 : N = 0
  · obtain ⟨S, τ, w, h1, _, h3⟩ := hsmall (m := 0) (by omega) (by omega) (by rw [hN0]; simp)
    exact ⟨S, τ, w, h1, fun h ↦ by omega, h3⟩
  by_cases hN1 : N = 1
  · obtain ⟨S, τ, w, h1, h2, h3⟩ := hsmall (m := 1) (by omega) (by omega) (by rw [hN1]; norm_num)
    exact ⟨S, τ, w, h1, fun _ ↦ h2 le_rfl, h3⟩
  have hN2 : 2 ≤ N := by omega
  by_cases hle2 : N ≤ 2 ^ (2 ^ C)
  · obtain ⟨S, τ, w, h1, h2, h3⟩ := hsmall (m := 2) le_rfl hN2 hle2
    exact ⟨S, τ, w, h1, fun _ ↦ h2 (by omega), h3⟩
  let ks : Finset ℕ := (Finset.Icc 2 N).filter fun k ↦ 2 ^ (k ^ C) < N
  have h2mem : 2 ∈ ks := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN2⟩, not_le.mp hle2⟩
  let k := ks.max' ⟨2, h2mem⟩; have hk_mem : k ∈ ks := ks.max'_mem ⟨2, h2mem⟩
  have hk_ge2 : 2 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).1
  have hk_lt_pow : 2 ^ (k ^ C) < N := (Finset.mem_filter.mp hk_mem).2
  have hk_lt_N : k < N := by
    refine lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).2 fun hkN ↦ ?_
    have hCpos : C ≠ 0 := by have := one_le_monoExpBound s; dsimp [C, D_exp]; omega
    have hpowN : N < 2 ^ (N ^ C) := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow hCpos N))
    rw [hkN] at hk_lt_pow; exact absurd hpowN (not_lt.mpr hk_lt_pow.le)
  have hk1_le : N ≤ 2 ^ ((k + 1) ^ C) := by
    by_contra hgt
    have hmem : k + 1 ∈ ks := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hk_lt_N⟩, not_le.mp hgt⟩
    exact absurd (ks.le_max' (k + 1) hmem) (Nat.not_succ_le_self k)
  have hexp_step : (k + 1) ^ D_exp ≤ k ^ C := by
    have hk1_2k : (k + 1) ^ D_exp ≤ (2 * k) ^ D_exp := Nat.pow_le_pow_left (by omega) D_exp
    rw [mul_pow] at hk1_2k
    have h2k : 2 ^ D_exp * k ^ D_exp ≤ k ^ D_exp * k ^ D_exp :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk_ge2 D_exp)
    have hadd : k ^ D_exp * k ^ D_exp = k ^ C := by rw [← pow_add]; congr 1; dsimp [C]; omega
    exact hk1_2k.trans (h2k.trans_eq hadd)
  obtain ⟨S, τ, w, hSc, hS⟩ := exists_shiftedExponential_subset_of_pow_le s
    (by omega : 2 ≤ k + 1) ((Nat.pow_le_pow_right (by omega) hexp_step).trans hk_lt_pow.le) φ
  exact ⟨S, τ, w, by rwa [hSc], fun _ ↦ by rw [hSc]; omega, hS⟩

end SimultaneousShiftedExponential
end Papers.arxiv_2602_18316
