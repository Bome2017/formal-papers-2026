module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronan Egan, Ilias S. Kotsireas, Stephen
   London, Pádraig Ó Catháin, "Recent progress in the construction of Hadamard matrices",
   arXiv:2610.27175 (v1), https://arxiv.org/abs/2610.27175. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complementary Sequences and $T$-Matrices

This module formalizes the complementary sequence and $T$-matrix theory from Section 4 of
Egan, Kotsireas, London, and Ó Catháin (`arXiv:2610.27175v1`), proved entirely under standard
Lean axioms.

## Main declarations

- Autocorrelations & circulants: `naf`, `naf_def`, `naf_int_eq`, `naf_complex_eq`, `naf_zero`,
  `naf_eq_zero_of_ge`, `naf_neg`, `naf_comp_cast`, `naf_intCast`, `naf_append_add_naf_append_neg`,
  `naf_append_zero_right`, `naf_append_zero_left`, `naf_add_add_naf_sub`, `seqPaf`, `seqPaf_def`,
  `seqPaf_zero`, `seqPaf_neg_index`, `seqPaf_neg_index_of_trivialStar`,
  `seqPaf_eq_naf_add_star_naf`, `seqPaf_eq_naf_add_naf`, `circulant_mul_conjTranspose_apply`,
  `circulant_mul_transpose_apply`, `seqPaf_circulant_row`.
- Families: `IsGolayPair`, `isGolayPair_iff`, `IsComplexGolayPair`, `isComplexGolayPair_iff`,
  `IsGolayPair.toComplexGolayPair`, `IsBaseSequences`, `isBaseSequences_iff`,
  `IsTurynTypeSequences`, `isTurynTypeSequences_iff`, `IsTSequences`, `isTSequences_iff`,
  `isTSequences_iff_exactly_one_nonzero`, `IsTMatrices`, `isTMatrices_iff`,
  `IsTMatrices.abs_sum_eq_one`, `isTMatrices_iff_abs_sum_eq_one`,
  `IsTMatrices.seqPaf_sum_eq_zero`, `IsTMatrices.row_seqPaf_sum_eq_zero`,
  `isTMatrices_circulant_iff_seqPaf`.
- Compositions: `IsTurynTypeSequences.toBaseSequences`, `IsBaseSequences.toTSequences`,
  `IsTurynTypeSequences.toTSequences`, `IsGolayPair.toTSequences_self`,
  `IsGolayPair.toBaseSequences_succ`, `IsGolayPair.toTSequences_two_mul_add_one`,
  `IsGolayPair.toTSequences_add`, `IsTSequences.toTMatrices`.
- Witnesses & separation: `isGolayPair_golayTwo`, `isComplexGolayPair_complexGolayThree`,
  `isTurynTypeSequences_ttTwo`, `isBaseSequences_bsThreeTwo`, `isTSequences_tSeqFive`,
  `isTMatrices_tMatFive`, and `exists_isTMatrices_not_isTSequences`.

## Source correspondence

- `surveyV1_Oct2026.tex` (`arXiv:2610.27175v1`), Section
  `\label{sec:sequences}` (lines 528–605): non-periodic autocorrelation, Golay pairs, complex
  Golay pairs, base sequences, Turyn-type sequences, $T$-sequences, $T$-matrices, and recursive
  composition rules.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_27175

open scoped Matrix

section Autocorrelation

variable {R : Type*} [CommRing R] [StarRing R]

/-- Non-periodic autocorrelation of `a : Fin n → R` at shift `s : ℕ`. -/
def naf (n : ℕ) (a : Fin n → R) (s : ℕ) : R :=
  ∑ i : Fin (n - s), a ⟨i.1, by omega⟩ * star (a ⟨i.1 + s, by omega⟩)

/-- Defining formula for `naf`. -/
theorem naf_def (n : ℕ) (a : Fin n → R) (s : ℕ) :
    naf n a s = ∑ i : Fin (n - s), a ⟨i.1, by omega⟩ * star (a ⟨i.1 + s, by omega⟩) := rfl

/-- Over `ℤ`, non-periodic autocorrelation simplifies to `∑ i, a i * a (i + s)`. -/
theorem naf_int_eq (n : ℕ) (a : Fin n → ℤ) (s : ℕ) :
    naf n a s = ∑ i : Fin (n - s), a ⟨i.1, by omega⟩ * a ⟨i.1 + s, by omega⟩ := rfl

/-- Over `ℂ`, non-periodic autocorrelation conjugates the shifted entry. -/
theorem naf_complex_eq (n : ℕ) (a : Fin n → ℂ) (s : ℕ) :
    naf n a s = ∑ i : Fin (n - s), a ⟨i.1, by omega⟩ * starRingEnd ℂ (a ⟨i.1 + s, by omega⟩) :=
  rfl

/-- At shift `0`, `naf` equals `∑ i, a i * star (a i)`. -/
theorem naf_zero (n : ℕ) (a : Fin n → R) : naf n a 0 = ∑ i : Fin n, a i * star (a i) := rfl

/-- At shifts `s ≥ n`, non-periodic autocorrelation vanishes. -/
theorem naf_eq_zero_of_ge {n : ℕ} (a : Fin n → R) {s : ℕ} (hs : n ≤ s) : naf n a s = 0 :=
  Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)

/-- Negating a sequence preserves its non-periodic autocorrelation. -/
@[simp] theorem naf_neg (n : ℕ) (a : Fin n → R) (s : ℕ) : naf n (-a) s = naf n a s := by
  simp only [naf_def, Pi.neg_apply, star_neg, neg_mul_neg]

/-- Reindexing a sequence along a length equality preserves `naf`. -/
@[simp] theorem naf_comp_cast {m n : ℕ} (h : m = n) (a : Fin n → R) (s : ℕ) :
    naf m (a ∘ Fin.cast h) s = naf n a s := by subst h; rfl

/-- Coercing an integer sequence to `ℂ` commutes with `naf`. -/
theorem naf_intCast (n : ℕ) (a : Fin n → ℤ) (s : ℕ) :
    naf n (fun i ↦ (a i : ℂ)) s = ((naf n a s : ℤ) : ℂ) := by
  simp only [naf_def, Complex.star_def, map_intCast, star_trivial, Int.cast_sum, Int.cast_mul]

private def extZero {S : Type*} [Zero S] (n : ℕ) (a : Fin n → S) (k : ℕ) : S :=
  if h : k < n then a ⟨k, h⟩ else 0

private lemma naf_eq_sum_range (n : ℕ) (a : Fin n → R) (s : ℕ) :
    naf n a s = ∑ k ∈ Finset.range n, extZero n a k * star (extZero n a (k + s)) := by
  have h1 : naf n a s =
      ∑ k ∈ Finset.range (n - s), extZero n a k * star (extZero n a (k + s)) := by
    rw [naf_def, ← Fin.sum_univ_eq_sum_range (n := n - s)
      (fun k : ℕ ↦ extZero n a k * star (extZero n a (k + s)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    simp [extZero, show i.1 < n by omega, show i.1 + s < n by omega]
  rw [h1]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
  simp only [Finset.mem_range, not_lt] at hk hnot
  simp [extZero, show ¬ k + s < n by omega]

private lemma extZero_neg {S : Type*} [Ring S] (n : ℕ) (a : Fin n → S) (k : ℕ) :
    extZero n (-a) k = -extZero n a k := by
  by_cases hk : k < n <;> simp [extZero, hk]

private lemma extZero_append_lt {S : Type*} [Zero S] {p q : ℕ} (a : Fin p → S) (b : Fin q → S)
    {k : ℕ} (hk : k < p) : extZero (p + q) (Fin.append a b) k = extZero p a k := by
  have hcast : (⟨k, by omega⟩ : Fin (p + q)) = Fin.castAdd q ⟨k, hk⟩ := rfl
  simp only [extZero, hk, show k < p + q by omega, ↓reduceDIte, hcast, Fin.append_left]

private lemma extZero_append_natAdd {S : Type*} [Zero S] {p q : ℕ}
    (a : Fin p → S) (b : Fin q → S) (j : ℕ) :
    extZero (p + q) (Fin.append a b) (p + j) = extZero q b j := by
  by_cases hj : j < q
  · have hnat : (⟨p + j, by omega⟩ : Fin (p + q)) = Fin.natAdd p ⟨j, hj⟩ := by ext; simp
    simp only [extZero, hj, show p + j < p + q by omega, ↓reduceDIte, hnat, Fin.append_right]
  · simp [extZero, hj, show ¬ p + j < p + q by omega]

omit [StarRing R] in
private lemma extZero_append_add_neg {p q : ℕ} (a : Fin p → R) (b : Fin q → R) (m : ℕ) :
    extZero (p + q) (Fin.append a b) m + extZero (p + q) (Fin.append a (-b)) m =
      2 * extZero p a m := by
  by_cases hm : m < p
  · rw [extZero_append_lt a b hm, extZero_append_lt a (-b) hm, two_mul]
  · obtain ⟨j, rfl⟩ : ∃ j, m = p + j := ⟨m - p, by omega⟩
    rw [extZero_append_natAdd, extZero_append_natAdd, extZero_neg, add_neg_cancel]
    simp [extZero, show ¬ p + j < p by omega]

/-- Sum of `naf` of `(a; b)` and `(a; -b)` equals `2 * naf p a s + 2 * naf q b s`. -/
theorem naf_append_add_naf_append_neg {p q : ℕ} (a : Fin p → R) (b : Fin q → R) (s : ℕ) :
    naf (p + q) (Fin.append a b) s + naf (p + q) (Fin.append a (-b)) s =
      2 * naf p a s + 2 * naf q b s := by
  simp only [naf_eq_sum_range, Finset.sum_range_add]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsum := congrArg star (extZero_append_add_neg a b (k + s))
    rw [star_add, show star (2 * extZero p a (k + s)) = 2 * star (extZero p a (k + s)) by
      rw [two_mul, two_mul, star_add]] at hsum
    rw [extZero_append_lt a b hk, extZero_append_lt a (-b) hk, ← mul_add, hsum, mul_left_comm]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [add_assoc p k s, extZero_append_natAdd, extZero_neg, star_neg, neg_mul_neg, two_mul]

/-- Padding a sequence with zeros on the right preserves `naf`. -/
theorem naf_append_zero_right {p q : ℕ} (a : Fin p → R) (s : ℕ) :
    naf (p + q) (Fin.append a (0 : Fin q → R)) s = naf p a s := by
  have hext : ∀ m, extZero (p + q) (Fin.append a (0 : Fin q → R)) m = extZero p a m := fun m ↦ by
    by_cases hm : m < p
    · exact extZero_append_lt a 0 hm
    · obtain ⟨j, rfl⟩ : ∃ j, m = p + j := ⟨m - p, by omega⟩
      rw [extZero_append_natAdd]; simp [extZero, show ¬ p + j < p by omega]
  simp only [naf_eq_sum_range, hext, Finset.sum_range_add]
  have hz : ∑ k ∈ Finset.range q, extZero p a (p + k) * star (extZero p a (p + k + s)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [extZero, show ¬ p + k < p by omega]
  rw [hz, add_zero]

/-- Padding a sequence with zeros on the left preserves `naf`. -/
theorem naf_append_zero_left {p q : ℕ} (b : Fin q → R) (s : ℕ) :
    naf (p + q) (Fin.append (0 : Fin p → R) b) s = naf q b s := by
  simp only [naf_eq_sum_range, Finset.sum_range_add]
  have hz : ∑ k ∈ Finset.range p, extZero (p + q) (Fin.append (0 : Fin p → R) b) k *
      star (extZero (p + q) (Fin.append (0 : Fin p → R) b) (k + s)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [extZero_append_lt (0 : Fin p → R) b hk]; simp [extZero, hk]
  simp [hz, add_assoc p, extZero_append_natAdd]

/-- Sum of `naf` of `a + b` and `a - b` equals `2 * naf n a s + 2 * naf n b s`. -/
theorem naf_add_add_naf_sub {n : ℕ} (a b : Fin n → R) (s : ℕ) :
    naf n (a + b) s + naf n (a - b) s = 2 * naf n a s + 2 * naf n b s := by
  simp only [naf_def, Pi.add_apply, Pi.sub_apply, star_add, star_sub, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Periodic autocorrelation of `a : Fin n → R` at cyclic shift `s : Fin n`. -/
def seqPaf (n : ℕ) (a : Fin n → R) (s : Fin n) : R :=
  ∑ i : Fin n, a i * star (a (i + s))

/-- Defining formula for `seqPaf`. -/
theorem seqPaf_def (n : ℕ) (a : Fin n → R) (s : Fin n) :
    seqPaf n a s = ∑ i : Fin n, a i * star (a (i + s)) := rfl

/-- At shift `0`, `seqPaf` equals `∑ i, a i * star (a i)`. -/
theorem seqPaf_zero {n : ℕ} [NeZero n] (a : Fin n → R) :
    seqPaf n a 0 = ∑ i : Fin n, a i * star (a i) := by
  simp only [seqPaf_def, _root_.add_zero]

/-- Reversing indices conjugates `seqPaf` over a commutative `*`-ring. -/
theorem seqPaf_neg_index {n : ℕ} (a : Fin n → R) (s : Fin n) :
    seqPaf n (fun i ↦ a (-i)) s = star (seqPaf n a s) := by
  cases n with
  | zero => simp [seqPaf_def]
  | succ m =>
    rw [seqPaf_def, seqPaf_def, star_sum]
    refine Fintype.sum_equiv ((Equiv.addRight s).trans (Equiv.neg _)) _ _ fun i ↦ ?_
    simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.neg_apply, star_mul', star_star,
      mul_comm]
    congr 2; abel

/-- Over a ring with trivial star (such as `ℤ`), reversing indices preserves `seqPaf`. -/
theorem seqPaf_neg_index_of_trivialStar [TrivialStar R] {n : ℕ} (a : Fin n → R) (s : Fin n) :
    seqPaf n (fun i ↦ a (-i)) s = seqPaf n a s := by
  rw [seqPaf_neg_index, star_trivial]

/-- Periodic autocorrelation equals `naf n a s.1 + star (naf n a (n - s.1))`. -/
theorem seqPaf_eq_naf_add_star_naf (n : ℕ) (a : Fin n → R) (s : Fin n) :
    seqPaf n a s = naf n a s.1 + star (naf n a (n - s.1)) := by
  have hs := s.isLt
  have hcast : n = (n - s.1) + s.1 := by omega
  have hsum : seqPaf n a s = ∑ i : Fin ((n - s.1) + s.1),
      a (i.cast hcast.symm) * star (a (i.cast hcast.symm + s)) :=
    Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
  rw [hsum, Fin.sum_univ_add, naf_def, naf_def, star_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := j.isLt
    have hadd : ((Fin.castAdd s.1 j).cast hcast.symm + s : Fin n) = ⟨j.1 + s.1, by omega⟩ := by
      ext; simp [Fin.add_def, Nat.mod_eq_of_lt (show j.1 + s.1 < n by omega)]
    rw [hadd]; rfl
  · refine (Fintype.sum_equiv (finCongr (show n - (n - s.1) = s.1 by omega)) _ _ fun k ↦ ?_).symm
    have hk := k.isLt
    have hadd : ((Fin.natAdd (n - s.1) (finCongr (by omega) k)).cast hcast.symm + s : Fin n) =
        ⟨k.1, by omega⟩ := by
      ext; simp only [Fin.val_add, Fin.val_cast, Fin.val_natAdd, finCongr_apply]
      rw [show n - s.1 + k.1 + s.1 = k.1 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hadd, star_mul', star_star, mul_comm]; congr 2; ext; simp; omega

/-- Over a ring with trivial star (such as `ℤ`), periodic autocorrelation splits as
`naf n a s.1 + naf n a (n - s.1)`. -/
theorem seqPaf_eq_naf_add_naf [TrivialStar R] (n : ℕ) (a : Fin n → R) (s : Fin n) :
    seqPaf n a s = naf n a s.1 + naf n a (n - s.1) := by
  rw [seqPaf_eq_naf_add_star_naf, star_trivial]

/-- The `(i, j)`-entry of `circulant a * (circulant a)ᴴ` equals `seqPaf n a (j - i)`. -/
theorem circulant_mul_conjTranspose_apply (n : ℕ) (a : Fin n → R) (i j : Fin n) :
    (Matrix.circulant a * (Matrix.circulant a)ᴴ) i j = seqPaf n a (j - i) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [Matrix.mul_apply, seqPaf_def]
    refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun k ↦ ?_
    simp only [Equiv.subLeft_apply, Matrix.conjTranspose_apply, Matrix.circulant_apply]
    rw [show (i - k) + (j - i) = j - k by abel]

/-- Over a ring with trivial star (such as `ℤ`), the `(i, j)`-entry of
`circulant a * (circulant a)ᵀ` equals `seqPaf n a (j - i)`. -/
theorem circulant_mul_transpose_apply [TrivialStar R] (n : ℕ) (a : Fin n → R) (i j : Fin n) :
    (Matrix.circulant a * (Matrix.circulant a)ᵀ) i j = seqPaf n a (j - i) := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    circulant_mul_conjTranspose_apply n a i j

/-- Over a ring with trivial star, every row of `Matrix.circulant a` has the same `seqPaf` as
`a`. -/
theorem seqPaf_circulant_row [TrivialStar R] {n : ℕ} (a : Fin n → R) (i s : Fin n) :
    seqPaf n (Matrix.circulant a i) s = seqPaf n a s := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    simp only [seqPaf_def, Matrix.circulant_apply, star_trivial]
    refine Fintype.sum_equiv ((Equiv.addRight s).trans (Equiv.subLeft i)) _ _ fun k ↦ ?_
    simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.subLeft_apply]
    rw [show i - (k + s) + s = i - k by abel, mul_comm]

end Autocorrelation

section Families

/-- A Golay pair of length `g`: two `{±1}`-sequences whose non-periodic autocorrelations sum to
`0` at every shift `s ≥ 1`. -/
def IsGolayPair (g : ℕ) (a b : Fin g → ℤ) : Prop :=
  (∀ i, a i = 1 ∨ a i = -1) ∧ (∀ i, b i = 1 ∨ b i = -1) ∧
    (∀ s : ℕ, 1 ≤ s → naf g a s + naf g b s = 0)

/-- Characterization of `IsGolayPair`. -/
theorem isGolayPair_iff (g : ℕ) (a b : Fin g → ℤ) :
    IsGolayPair g a b ↔ (∀ i, a i = 1 ∨ a i = -1) ∧ (∀ i, b i = 1 ∨ b i = -1) ∧
      (∀ s : ℕ, 1 ≤ s → naf g a s + naf g b s = 0) := Iff.rfl

/-- A complex Golay pair of length `g`: two sequences with entries in `{1, -1, i, -i}` whose
non-periodic autocorrelations sum to `0` at every shift `s ≥ 1`. -/
def IsComplexGolayPair (g : ℕ) (a b : Fin g → ℂ) : Prop :=
  (∀ i, a i = 1 ∨ a i = -1 ∨ a i = Complex.I ∨ a i = -Complex.I) ∧
  (∀ i, b i = 1 ∨ b i = -1 ∨ b i = Complex.I ∨ b i = -Complex.I) ∧
  (∀ s : ℕ, 1 ≤ s → naf g a s + naf g b s = 0)

/-- Characterization of `IsComplexGolayPair`. -/
theorem isComplexGolayPair_iff (g : ℕ) (a b : Fin g → ℂ) :
    IsComplexGolayPair g a b ↔
      (∀ i, a i = 1 ∨ a i = -1 ∨ a i = Complex.I ∨ a i = -Complex.I) ∧
      (∀ i, b i = 1 ∨ b i = -1 ∨ b i = Complex.I ∨ b i = -Complex.I) ∧
      (∀ s : ℕ, 1 ≤ s → naf g a s + naf g b s = 0) := Iff.rfl

/-- Every real Golay pair embeds as a complex Golay pair. -/
theorem IsGolayPair.toComplexGolayPair {g : ℕ} {a b : Fin g → ℤ} (h : IsGolayPair g a b) :
    IsComplexGolayPair g (fun i ↦ (a i : ℂ)) (fun i ↦ (b i : ℂ)) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun s hs ↦ ?_⟩
  · rcases h.1 i with hi | hi <;> simp [hi]
  · rcases h.2.1 i with hi | hi <;> simp [hi]
  · rw [naf_intCast, naf_intCast, ← Int.cast_add, h.2.2 s hs, Int.cast_zero]

/-- Base sequences `BS(m, n)`: four `{±1}`-sequences of lengths `m, m, n, n` whose non-periodic
autocorrelations sum to `0` at every shift `s ≥ 1`. -/
def IsBaseSequences (m n : ℕ) (A B : Fin m → ℤ) (C D : Fin n → ℤ) : Prop :=
  (∀ i, A i = 1 ∨ A i = -1) ∧ (∀ i, B i = 1 ∨ B i = -1) ∧
  (∀ i, C i = 1 ∨ C i = -1) ∧ (∀ i, D i = 1 ∨ D i = -1) ∧
  (∀ s : ℕ, 1 ≤ s → naf m A s + naf m B s + naf n C s + naf n D s = 0)

/-- Characterization of `IsBaseSequences`. -/
theorem isBaseSequences_iff (m n : ℕ) (A B : Fin m → ℤ) (C D : Fin n → ℤ) :
    IsBaseSequences m n A B C D ↔
      (∀ i, A i = 1 ∨ A i = -1) ∧ (∀ i, B i = 1 ∨ B i = -1) ∧
      (∀ i, C i = 1 ∨ C i = -1) ∧ (∀ i, D i = 1 ∨ D i = -1) ∧
      (∀ s : ℕ, 1 ≤ s → naf m A s + naf m B s + naf n C s + naf n D s = 0) := Iff.rfl

/-- Turyn-type sequences `TT(n)` for `1 ≤ n`: four `{±1}`-sequences of lengths `n, n, n, n - 1`
with `naf n A s + naf n B s + 2 * naf n C s + 2 * naf (n - 1) D s = 0` for all `s ≥ 1`. -/
def IsTurynTypeSequences (n : ℕ) (A B C : Fin n → ℤ) (D : Fin (n - 1) → ℤ) : Prop :=
  1 ≤ n ∧ (∀ i, A i = 1 ∨ A i = -1) ∧ (∀ i, B i = 1 ∨ B i = -1) ∧
  (∀ i, C i = 1 ∨ C i = -1) ∧ (∀ i, D i = 1 ∨ D i = -1) ∧
  (∀ s : ℕ, 1 ≤ s → naf n A s + naf n B s + 2 * naf n C s + 2 * naf (n - 1) D s = 0)

/-- Characterization of `IsTurynTypeSequences`. -/
theorem isTurynTypeSequences_iff (n : ℕ) (A B C : Fin n → ℤ) (D : Fin (n - 1) → ℤ) :
    IsTurynTypeSequences n A B C D ↔
      1 ≤ n ∧ (∀ i, A i = 1 ∨ A i = -1) ∧ (∀ i, B i = 1 ∨ B i = -1) ∧
      (∀ i, C i = 1 ∨ C i = -1) ∧ (∀ i, D i = 1 ∨ D i = -1) ∧
      (∀ s : ℕ, 1 ≤ s → naf n A s + naf n B s + 2 * naf n C s + 2 * naf (n - 1) D s = 0) :=
  Iff.rfl

/-- `$T$-sequences` of length `t`: four `{0, ±1}`-sequences with exactly one nonzero entry at
each coordinate whose non-periodic autocorrelations sum to `0` at every shift `s ≥ 1`. -/
def IsTSequences (t : ℕ) (T₁ T₂ T₃ T₄ : Fin t → ℤ) : Prop :=
  (∀ i, T₁ i = 0 ∨ T₁ i = 1 ∨ T₁ i = -1) ∧ (∀ i, T₂ i = 0 ∨ T₂ i = 1 ∨ T₂ i = -1) ∧
  (∀ i, T₃ i = 0 ∨ T₃ i = 1 ∨ T₃ i = -1) ∧ (∀ i, T₄ i = 0 ∨ T₄ i = 1 ∨ T₄ i = -1) ∧
  (∀ i, |T₁ i| + |T₂ i| + |T₃ i| + |T₄ i| = 1) ∧
  (∀ s : ℕ, 1 ≤ s → naf t T₁ s + naf t T₂ s + naf t T₃ s + naf t T₄ s = 0)

/-- Characterization of `IsTSequences`. -/
theorem isTSequences_iff (t : ℕ) (T₁ T₂ T₃ T₄ : Fin t → ℤ) :
    IsTSequences t T₁ T₂ T₃ T₄ ↔
      (∀ i, T₁ i = 0 ∨ T₁ i = 1 ∨ T₁ i = -1) ∧ (∀ i, T₂ i = 0 ∨ T₂ i = 1 ∨ T₂ i = -1) ∧
      (∀ i, T₃ i = 0 ∨ T₃ i = 1 ∨ T₃ i = -1) ∧ (∀ i, T₄ i = 0 ∨ T₄ i = 1 ∨ T₄ i = -1) ∧
      (∀ i, |T₁ i| + |T₂ i| + |T₃ i| + |T₄ i| = 1) ∧
      (∀ s : ℕ, 1 ≤ s → naf t T₁ s + naf t T₂ s + naf t T₃ s + naf t T₄ s = 0) := Iff.rfl

private lemma abs_sum_eq_one_iff_exactly_one_nonzero {x₁ x₂ x₃ x₄ : ℤ}
    (h₁ : x₁ = 0 ∨ x₁ = 1 ∨ x₁ = -1) (h₂ : x₂ = 0 ∨ x₂ = 1 ∨ x₂ = -1)
    (h₃ : x₃ = 0 ∨ x₃ = 1 ∨ x₃ = -1) (h₄ : x₄ = 0 ∨ x₄ = 1 ∨ x₄ = -1) :
    |x₁| + |x₂| + |x₃| + |x₄| = 1 ↔
      (x₁ ≠ 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0) ∨ (x₁ = 0 ∧ x₂ ≠ 0 ∧ x₃ = 0 ∧ x₄ = 0) ∨
      (x₁ = 0 ∧ x₂ = 0 ∧ x₃ ≠ 0 ∧ x₄ = 0) ∨ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ ≠ 0) := by
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
    rcases h₃ with rfl | rfl | rfl <;> rcases h₄ with rfl | rfl | rfl <;> decide

/-- Equivalent formulation of `IsTSequences` stating that at each coordinate exactly one of
the four `{0, ±1}` sequences is nonzero. -/
theorem isTSequences_iff_exactly_one_nonzero (t : ℕ) (T₁ T₂ T₃ T₄ : Fin t → ℤ) :
    IsTSequences t T₁ T₂ T₃ T₄ ↔
      (∀ i, T₁ i = 0 ∨ T₁ i = 1 ∨ T₁ i = -1) ∧ (∀ i, T₂ i = 0 ∨ T₂ i = 1 ∨ T₂ i = -1) ∧
      (∀ i, T₃ i = 0 ∨ T₃ i = 1 ∨ T₃ i = -1) ∧ (∀ i, T₄ i = 0 ∨ T₄ i = 1 ∨ T₄ i = -1) ∧
      (∀ i, (T₁ i ≠ 0 ∧ T₂ i = 0 ∧ T₃ i = 0 ∧ T₄ i = 0) ∨
        (T₁ i = 0 ∧ T₂ i ≠ 0 ∧ T₃ i = 0 ∧ T₄ i = 0) ∨
        (T₁ i = 0 ∧ T₂ i = 0 ∧ T₃ i ≠ 0 ∧ T₄ i = 0) ∨
        (T₁ i = 0 ∧ T₂ i = 0 ∧ T₃ i = 0 ∧ T₄ i ≠ 0)) ∧
      (∀ s : ℕ, 1 ≤ s → naf t T₁ s + naf t T₂ s + naf t T₃ s + naf t T₄ s = 0) :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, habs, hnaf⟩ ↦ ⟨h₁, h₂, h₃, h₄, fun i ↦
      (abs_sum_eq_one_iff_exactly_one_nonzero (h₁ i) (h₂ i) (h₃ i) (h₄ i)).mp (habs i), hnaf⟩,
    fun ⟨h₁, h₂, h₃, h₄, hex, hnaf⟩ ↦ ⟨h₁, h₂, h₃, h₄, fun i ↦
      (abs_sum_eq_one_iff_exactly_one_nonzero (h₁ i) (h₂ i) (h₃ i) (h₄ i)).mpr (hex i), hnaf⟩⟩

/-- `$T$-matrices` of order `t`: four circulant `{0, ±1}`-matrices with pairwise disjoint
supports satisfying `T₁ * T₁ᵀ + T₂ * T₂ᵀ + T₃ * T₃ᵀ + T₄ * T₄ᵀ = t • 1`. -/
def IsTMatrices (t : ℕ) (T₁ T₂ T₃ T₄ : Matrix (Fin t) (Fin t) ℤ) : Prop :=
  (∃ v₁ v₂ v₃ v₄ : Fin t → ℤ,
    T₁ = Matrix.circulant v₁ ∧ T₂ = Matrix.circulant v₂ ∧
    T₃ = Matrix.circulant v₃ ∧ T₄ = Matrix.circulant v₄) ∧
  (∀ i j, T₁ i j = 0 ∨ T₁ i j = 1 ∨ T₁ i j = -1) ∧
  (∀ i j, T₂ i j = 0 ∨ T₂ i j = 1 ∨ T₂ i j = -1) ∧
  (∀ i j, T₃ i j = 0 ∨ T₃ i j = 1 ∨ T₃ i j = -1) ∧
  (∀ i j, T₄ i j = 0 ∨ T₄ i j = 1 ∨ T₄ i j = -1) ∧
  (∀ i j, (T₁ i j = 0 ∨ T₂ i j = 0) ∧ (T₁ i j = 0 ∨ T₃ i j = 0) ∧
    (T₁ i j = 0 ∨ T₄ i j = 0) ∧ (T₂ i j = 0 ∨ T₃ i j = 0) ∧
    (T₂ i j = 0 ∨ T₄ i j = 0) ∧ (T₃ i j = 0 ∨ T₄ i j = 0)) ∧
  T₁ * T₁ᵀ + T₂ * T₂ᵀ + T₃ * T₃ᵀ + T₄ * T₄ᵀ = (t : ℤ) • (1 : Matrix (Fin t) (Fin t) ℤ)

/-- Characterization of `IsTMatrices`. -/
theorem isTMatrices_iff (t : ℕ) (T₁ T₂ T₃ T₄ : Matrix (Fin t) (Fin t) ℤ) :
    IsTMatrices t T₁ T₂ T₃ T₄ ↔
      (∃ v₁ v₂ v₃ v₄ : Fin t → ℤ,
        T₁ = Matrix.circulant v₁ ∧ T₂ = Matrix.circulant v₂ ∧
        T₃ = Matrix.circulant v₃ ∧ T₄ = Matrix.circulant v₄) ∧
      (∀ i j, T₁ i j = 0 ∨ T₁ i j = 1 ∨ T₁ i j = -1) ∧
      (∀ i j, T₂ i j = 0 ∨ T₂ i j = 1 ∨ T₂ i j = -1) ∧
      (∀ i j, T₃ i j = 0 ∨ T₃ i j = 1 ∨ T₃ i j = -1) ∧
      (∀ i j, T₄ i j = 0 ∨ T₄ i j = 1 ∨ T₄ i j = -1) ∧
      (∀ i j, (T₁ i j = 0 ∨ T₂ i j = 0) ∧ (T₁ i j = 0 ∨ T₃ i j = 0) ∧
        (T₁ i j = 0 ∨ T₄ i j = 0) ∧ (T₂ i j = 0 ∨ T₃ i j = 0) ∧
        (T₂ i j = 0 ∨ T₄ i j = 0) ∧ (T₃ i j = 0 ∨ T₄ i j = 0)) ∧
      T₁ * T₁ᵀ + T₂ * T₂ᵀ + T₃ * T₃ᵀ + T₄ * T₄ᵀ = (t : ℤ) • (1 : Matrix (Fin t) (Fin t) ℤ) :=
  Iff.rfl

private lemma sq_sum_eq_abs_sum_le_one {x₁ x₂ x₃ x₄ : ℤ}
    (h₁ : x₁ = 0 ∨ x₁ = 1 ∨ x₁ = -1) (h₂ : x₂ = 0 ∨ x₂ = 1 ∨ x₂ = -1)
    (h₃ : x₃ = 0 ∨ x₃ = 1 ∨ x₃ = -1) (h₄ : x₄ = 0 ∨ x₄ = 1 ∨ x₄ = -1)
    (hdisj : (x₁ = 0 ∨ x₂ = 0) ∧ (x₁ = 0 ∨ x₃ = 0) ∧ (x₁ = 0 ∨ x₄ = 0) ∧
      (x₂ = 0 ∨ x₃ = 0) ∧ (x₂ = 0 ∨ x₄ = 0) ∧ (x₃ = 0 ∨ x₄ = 0)) :
    x₁ * x₁ + x₂ * x₂ + x₃ * x₃ + x₄ * x₄ = |x₁| + |x₂| + |x₃| + |x₄| ∧
      |x₁| + |x₂| + |x₃| + |x₄| ≤ 1 := by
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
    rcases h₃ with rfl | rfl | rfl <;> rcases h₄ with rfl | rfl | rfl <;> simp_all

private lemma abs_sum_eq_one_props {x₁ x₂ x₃ x₄ : ℤ} (h : |x₁| + |x₂| + |x₃| + |x₄| = 1) :
    (x₁ = 0 ∨ x₁ = 1 ∨ x₁ = -1) ∧ (x₂ = 0 ∨ x₂ = 1 ∨ x₂ = -1) ∧
    (x₃ = 0 ∨ x₃ = 1 ∨ x₃ = -1) ∧ (x₄ = 0 ∨ x₄ = 1 ∨ x₄ = -1) ∧
    ((x₁ = 0 ∨ x₂ = 0) ∧ (x₁ = 0 ∨ x₃ = 0) ∧ (x₁ = 0 ∨ x₄ = 0) ∧
     (x₂ = 0 ∨ x₃ = 0) ∧ (x₂ = 0 ∨ x₄ = 0) ∧ (x₃ = 0 ∨ x₄ = 0)) ∧
    x₁ * x₁ + x₂ * x₂ + x₃ * x₃ + x₄ * x₄ = 1 := by
  have hn₁ := abs_nonneg x₁; have hc₁ := abs_choice x₁
  have hn₂ := abs_nonneg x₂; have hc₂ := abs_choice x₂
  have hn₃ := abs_nonneg x₃; have hc₃ := abs_choice x₃
  have hn₄ := abs_nonneg x₄; have hc₄ := abs_choice x₄
  have hmem : (x₁ = 0 ∨ x₁ = 1 ∨ x₁ = -1) ∧ (x₂ = 0 ∨ x₂ = 1 ∨ x₂ = -1) ∧
      (x₃ = 0 ∨ x₃ = 1 ∨ x₃ = -1) ∧ (x₄ = 0 ∨ x₄ = 1 ∨ x₄ = -1) ∧
      ((x₁ = 0 ∨ x₂ = 0) ∧ (x₁ = 0 ∨ x₃ = 0) ∧ (x₁ = 0 ∨ x₄ = 0) ∧
       (x₂ = 0 ∨ x₃ = 0) ∧ (x₂ = 0 ∨ x₄ = 0) ∧ (x₃ = 0 ∨ x₄ = 0)) := by omega
  refine ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2, ?_⟩
  rcases hmem.1 with rfl | rfl | rfl <;> rcases hmem.2.1 with rfl | rfl | rfl <;>
    rcases hmem.2.2.1 with rfl | rfl | rfl <;> rcases hmem.2.2.2.1 with rfl | rfl | rfl <;> omega

/-- For any `$T$-matrices`, every position `(i, j)` has exactly one nonzero entry across the
four matrices (`|T₁ i j| + |T₂ i j| + |T₃ i j| + |T₄ i j| = 1`). -/
theorem IsTMatrices.abs_sum_eq_one {t : ℕ} {T₁ T₂ T₃ T₄ : Matrix (Fin t) (Fin t) ℤ}
    (h : IsTMatrices t T₁ T₂ T₃ T₄) (i j : Fin t) :
    |T₁ i j| + |T₂ i j| + |T₃ i j| + |T₄ i j| = 1 := by
  rcases h with ⟨_, h₁, h₂, h₃, h₄, hdisj, hgram⟩
  have hdiag : (T₁ * T₁ᵀ + T₂ * T₂ᵀ + T₃ * T₃ᵀ + T₄ * T₄ᵀ) i i = (t : ℤ) := by rw [hgram]; simp
  have hsum : ∑ k : Fin t, (|T₁ i k| + |T₂ i k| + |T₃ i k| + |T₄ i k|) =
      ∑ _k : Fin t, (1 : ℤ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← hdiag]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦
      (sq_sum_eq_abs_sum_le_one (h₁ i k) (h₂ i k) (h₃ i k) (h₄ i k) (hdisj i k)).1.symm
  have hzero : ∑ k ∈ (Finset.univ : Finset (Fin t)),
      (1 - (|T₁ i k| + |T₂ i k| + |T₃ i k| + |T₄ i k|)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  linarith [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ by
    linarith [(sq_sum_eq_abs_sum_le_one (h₁ i k) (h₂ i k) (h₃ i k) (h₄ i k) (hdisj i k)).2]) |>.mp
    hzero j (Finset.mem_univ j)]

/-- For circulant matrices satisfying `T₁ * T₁ᵀ + T₂ * T₂ᵀ + T₃ * T₃ᵀ + T₄ * T₄ᵀ = t • 1`,
the `$T$-matrix` entry and disjoint-support conditions are equivalent to the exact partition
`|T₁ i j| + |T₂ i j| + |T₃ i j| + |T₄ i j| = 1`. -/
theorem isTMatrices_iff_abs_sum_eq_one {t : ℕ} {T₁ T₂ T₃ T₄ : Matrix (Fin t) (Fin t) ℤ}
    (hcirc : ∃ v₁ v₂ v₃ v₄ : Fin t → ℤ,
      T₁ = Matrix.circulant v₁ ∧ T₂ = Matrix.circulant v₂ ∧
      T₃ = Matrix.circulant v₃ ∧ T₄ = Matrix.circulant v₄)
    (hgram : T₁ * T₁ᵀ + T₂ * T₂ᵀ + T₃ * T₃ᵀ + T₄ * T₄ᵀ = (t : ℤ) • 1) :
    IsTMatrices t T₁ T₂ T₃ T₄ ↔ ∀ i j : Fin t, |T₁ i j| + |T₂ i j| + |T₃ i j| + |T₄ i j| = 1 :=
  ⟨fun h i j ↦ h.abs_sum_eq_one i j, fun habs ↦
    ⟨hcirc, fun i j ↦ (abs_sum_eq_one_props (habs i j)).1,
      fun i j ↦ (abs_sum_eq_one_props (habs i j)).2.1,
      fun i j ↦ (abs_sum_eq_one_props (habs i j)).2.2.1,
      fun i j ↦ (abs_sum_eq_one_props (habs i j)).2.2.2.1,
      fun i j ↦ (abs_sum_eq_one_props (habs i j)).2.2.2.2.1, hgram⟩⟩

/-- The generating vectors of `$T$-matrices` have periodic autocorrelations summing to `0` at every
nonzero shift `1 ≤ s.1`. -/
theorem IsTMatrices.seqPaf_sum_eq_zero {t : ℕ} {T₁ T₂ T₃ T₄ : Matrix (Fin t) (Fin t) ℤ}
    (h : IsTMatrices t T₁ T₂ T₃ T₄) {v₁ v₂ v₃ v₄ : Fin t → ℤ}
    (h₁ : T₁ = Matrix.circulant v₁) (h₂ : T₂ = Matrix.circulant v₂)
    (h₃ : T₃ = Matrix.circulant v₃) (h₄ : T₄ = Matrix.circulant v₄)
    {s : Fin t} (hs : 1 ≤ s.1) :
    seqPaf t v₁ s + seqPaf t v₂ s + seqPaf t v₃ s + seqPaf t v₄ s = 0 := by
  cases t with
  | zero => exact s.elim0
  | succ m =>
    have hs0 : (0 : Fin (m + 1)) ≠ s := fun h0 ↦ by
      have : s.1 = 0 := congrArg Fin.val h0.symm; omega
    simpa [h₁, h₂, h₃, h₄, circulant_mul_transpose_apply, hs0] using
      congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ ↦ M 0 s) h.2.2.2.2.2.2

/-- Every row of `$T$-matrices` has periodic autocorrelations summing to `0` at every nonzero
shift `1 ≤ s.1`. -/
theorem IsTMatrices.row_seqPaf_sum_eq_zero {t : ℕ} {T₁ T₂ T₃ T₄ : Matrix (Fin t) (Fin t) ℤ}
    (h : IsTMatrices t T₁ T₂ T₃ T₄) (i : Fin t) {s : Fin t} (hs : 1 ≤ s.1) :
    seqPaf t (T₁ i) s + seqPaf t (T₂ i) s + seqPaf t (T₃ i) s + seqPaf t (T₄ i) s = 0 := by
  rcases h.1 with ⟨v₁, v₂, v₃, v₄, rfl, rfl, rfl, rfl⟩
  simp only [seqPaf_circulant_row]
  exact h.seqPaf_sum_eq_zero rfl rfl rfl rfl hs

/-- Characterization of circulant matrices `Matrix.circulant v₁, ..., Matrix.circulant v₄`
forming `$T$-matrices` via coordinatewise `|v_r|` partitioning and vanishing `seqPaf` sums. -/
theorem isTMatrices_circulant_iff_seqPaf {t : ℕ} (v₁ v₂ v₃ v₄ : Fin t → ℤ) :
    IsTMatrices t (Matrix.circulant v₁) (Matrix.circulant v₂)
        (Matrix.circulant v₃) (Matrix.circulant v₄) ↔
      (∀ i : Fin t, |v₁ i| + |v₂ i| + |v₃ i| + |v₄ i| = 1) ∧
      (∀ s : Fin t, 1 ≤ s.1 →
        seqPaf t v₁ s + seqPaf t v₂ s + seqPaf t v₃ s + seqPaf t v₄ s = 0) := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun s hs ↦ h.seqPaf_sum_eq_zero rfl rfl rfl rfl hs⟩,
    fun ⟨hpart, hpaf⟩ ↦ ?_⟩
  · cases t with
    | zero => exact i.elim0
    | succ m => simpa [Matrix.circulant_apply] using h.abs_sum_eq_one i 0
  · refine (isTMatrices_iff_abs_sum_eq_one ⟨v₁, v₂, v₃, v₄, rfl, rfl, rfl, rfl⟩ ?_).mpr
        fun i j ↦ by simpa [Matrix.circulant_apply] using hpart (i - j)
    cases t with
    | zero => ext i; exact i.elim0
    | succ m =>
      ext i j
      simp only [Matrix.add_apply, circulant_mul_transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one, sub_self, seqPaf_zero, star_trivial,
          ← Finset.sum_add_distrib]
        have hsum1 : ∑ k : Fin (m + 1), (v₁ k * v₁ k + v₂ k * v₂ k + v₃ k * v₃ k + v₄ k * v₄ k) =
            ∑ _k : Fin (m + 1), (1 : ℤ) :=
          Finset.sum_congr rfl fun k _ ↦ (abs_sum_eq_one_props (hpart k)).2.2.2.2.2
        simp [hsum1]
      · simp only [hij, ↓reduceIte, mul_zero]
        exact hpaf (j - i) (Nat.pos_of_ne_zero fun h0 ↦ hij (sub_eq_zero.mp (Fin.ext h0)).symm)

end Families

section Compositions

private lemma append_mem_pm {p q : ℕ} {a : Fin p → ℤ} {b : Fin q → ℤ}
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1) (i : Fin (p + q)) :
    Fin.append a b i = 1 ∨ Fin.append a b i = -1 := by
  induction i using Fin.addCases with
  | left l => simpa using ha l
  | right r => simpa using hb r

private lemma fin_append_apply_ite {p q : ℕ} {α : Type*} (u : Fin p → α) (v : Fin q → α)
    (i : Fin (p + q)) :
    Fin.append u v i = if h : i.1 < p then u ⟨i.1, h⟩ else v ⟨i.1 - p, by omega⟩ := by
  induction i using Fin.addCases <;> simp

/-- **Turyn (1974)**: Turyn-type sequences `TT(n)` (`1 ≤ n`) produce base sequences
`BS(2n - 1, n)` via concatenations `(C; D)` and `(C; -D)` together with `A` and `B`. -/
theorem IsTurynTypeSequences.toBaseSequences {n : ℕ} {A B C : Fin n → ℤ} {D : Fin (n - 1) → ℤ}
    (h : IsTurynTypeSequences n A B C D) :
    IsBaseSequences (2 * n - 1) n
      (Fin.append C D ∘ Fin.cast (show 2 * n - 1 = n + (n - 1) by omega))
      (Fin.append C (-D) ∘ Fin.cast (show 2 * n - 1 = n + (n - 1) by omega)) A B := by
  rcases h with ⟨_, hA, hB, hC, hD, hnaf⟩
  refine ⟨fun _ ↦ append_mem_pm hC hD _, fun _ ↦ append_mem_pm hC (fun r ↦ ?_) _, hA, hB,
      fun s hs ↦ ?_⟩
  · rcases hD r with hr | hr <;> simp [hr]
  · rw [naf_comp_cast, naf_comp_cast, naf_append_add_naf_append_neg]; linarith [hnaf s hs]

private lemma pm_half_props {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    ((x + y) / 2 = 0 ∨ (x + y) / 2 = 1 ∨ (x + y) / 2 = -1) ∧
    ((x - y) / 2 = 0 ∨ (x - y) / 2 = 1 ∨ (x - y) / 2 = -1) ∧
    |(x + y) / 2| + |(x - y) / 2| = 1 ∧ 2 * ((x + y) / 2) = x + y ∧ 2 * ((x - y) / 2) = x - y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private lemma naf_half_mul {n : ℕ} (f g : Fin n → ℤ) (s : ℕ) (hf : ∀ i, 2 * g i = f i) :
    4 * naf n g s = naf n f s := by
  simp only [naf_int_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show 4 * (g ⟨i.1, by omega⟩ * g ⟨i.1 + s, by omega⟩) =
    (2 * g ⟨i.1, by omega⟩) * (2 * g ⟨i.1 + s, by omega⟩) by ring, hf, hf]

/-- **Cooper–Wallis (1972) / Turyn (1974)**: base sequences `BS(m, n)` yield `$T$-sequences`
of length `m + n`. -/
theorem IsBaseSequences.toTSequences {m n : ℕ} {A B : Fin m → ℤ} {C D : Fin n → ℤ}
    (h : IsBaseSequences m n A B C D) :
    IsTSequences (m + n)
      (Fin.append (fun i ↦ (A i + B i) / 2) (0 : Fin n → ℤ))
      (Fin.append (fun i ↦ (A i - B i) / 2) (0 : Fin n → ℤ))
      (Fin.append (0 : Fin m → ℤ) (fun i ↦ (C i + D i) / 2))
      (Fin.append (0 : Fin m → ℤ) (fun i ↦ (C i - D i) / 2)) := by
  rcases h with ⟨hA, hB, hC, hD, hnaf⟩
  have hm : ∀ i : Fin m, _ := fun i ↦ pm_half_props (hA i) (hB i)
  have hn : ∀ i : Fin n, _ := fun i ↦ pm_half_props (hC i) (hD i)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun s hs ↦ ?_⟩
  · induction i using Fin.addCases <;> simp [(hm _).1]
  · induction i using Fin.addCases <;> simp [(hm _).2.1]
  · induction i using Fin.addCases <;> simp [(hn _).1]
  · induction i using Fin.addCases <;> simp [(hn _).2.1]
  · induction i using Fin.addCases <;> simp [(hm _).2.2.1, (hn _).2.2.1]
  · rw [naf_append_zero_right, naf_append_zero_right, naf_append_zero_left, naf_append_zero_left]
    have h4 : 4 * (naf m (fun i ↦ (A i + B i) / 2) s + naf m (fun i ↦ (A i - B i) / 2) s +
        naf n (fun i ↦ (C i + D i) / 2) s + naf n (fun i ↦ (C i - D i) / 2) s) = 0 := by
      linarith [naf_half_mul (A + B) (fun i ↦ (A i + B i) / 2) s fun i ↦ (hm i).2.2.2.1,
        naf_half_mul (A - B) (fun i ↦ (A i - B i) / 2) s fun i ↦ (hm i).2.2.2.2,
        naf_half_mul (C + D) (fun i ↦ (C i + D i) / 2) s fun i ↦ (hn i).2.2.2.1,
        naf_half_mul (C - D) (fun i ↦ (C i - D i) / 2) s fun i ↦ (hn i).2.2.2.2,
        naf_add_add_naf_sub A B s, naf_add_add_naf_sub C D s, hnaf s hs]
    omega

private lemma isTSequences_comp_cast {t₁ t₂ : ℕ} (h : t₁ = t₂) {T₁ T₂ T₃ T₄ : Fin t₂ → ℤ}
    (ht : IsTSequences t₂ T₁ T₂ T₃ T₄) :
    IsTSequences t₁ (T₁ ∘ Fin.cast h) (T₂ ∘ Fin.cast h) (T₃ ∘ Fin.cast h) (T₄ ∘ Fin.cast h) := by
  subst h; exact ht

/-- Turyn-type sequences `TT(n)` (`1 ≤ n`) yield `$T$-sequences` of length `3n - 1`. -/
theorem IsTurynTypeSequences.toTSequences {n : ℕ} {A B C : Fin n → ℤ} {D : Fin (n - 1) → ℤ}
    (h : IsTurynTypeSequences n A B C D) :
    IsTSequences (3 * n - 1)
      (Fin.append (fun i : Fin (2 * n - 1) ↦
          (Fin.append C D (i.cast (by omega)) + Fin.append C (-D) (i.cast (by omega))) / 2)
        (0 : Fin n → ℤ) ∘ Fin.cast (show 3 * n - 1 = (2 * n - 1) + n by omega))
      (Fin.append (fun i : Fin (2 * n - 1) ↦
          (Fin.append C D (i.cast (by omega)) - Fin.append C (-D) (i.cast (by omega))) / 2)
        (0 : Fin n → ℤ) ∘ Fin.cast (show 3 * n - 1 = (2 * n - 1) + n by omega))
      (Fin.append (0 : Fin (2 * n - 1) → ℤ) (fun i ↦ (A i + B i) / 2) ∘
        Fin.cast (show 3 * n - 1 = (2 * n - 1) + n by omega))
      (Fin.append (0 : Fin (2 * n - 1) → ℤ) (fun i ↦ (A i - B i) / 2) ∘
        Fin.cast (show 3 * n - 1 = (2 * n - 1) + n by omega)) :=
  isTSequences_comp_cast (show 3 * n - 1 = (2 * n - 1) + n by omega)
    h.toBaseSequences.toTSequences

/-- A Golay pair `(A, B)` of length `g` yields `$T$-sequences` of length `g`. -/
theorem IsGolayPair.toTSequences_self {g : ℕ} {A B : Fin g → ℤ} (h : IsGolayPair g A B) :
    IsTSequences g (fun i ↦ (A i + B i) / 2) (fun i ↦ (A i - B i) / 2) 0 0 := by
  have hb : IsBaseSequences g 0 A B Fin.elim0 Fin.elim0 :=
    ⟨h.1, h.2.1, fun i ↦ i.elim0, fun i ↦ i.elim0, fun s hs ↦ by
      simp [naf_eq_zero_of_ge Fin.elim0 (Nat.zero_le s), h.2.2 s hs]⟩
  have ht := isTSequences_comp_cast (show g = g + 0 by omega) hb.toTSequences
  convert ht using 1 <;> ext i <;> simp [fin_append_apply_ite, i.isLt]

/-- A Golay pair `(A, B)` of length `g` yields base sequences `BS(g + 1, g)` via
`(A; 1), (A; -1), B, B`. -/
theorem IsGolayPair.toBaseSequences_succ {g : ℕ} {A B : Fin g → ℤ} (h : IsGolayPair g A B) :
    IsBaseSequences (g + 1) g (Fin.append A ![1]) (Fin.append A ![-1]) B B := by
  rcases h with ⟨hA, hB, hnaf⟩
  refine ⟨append_mem_pm hA (fun r ↦ by fin_cases r; simp),
    append_mem_pm hA (fun r ↦ by fin_cases r; simp), hB, hB, fun s hs ↦ ?_⟩
  have hneg : (Fin.append A ![-1] : Fin (g + 1) → ℤ) = Fin.append A (-![1]) := by
    ext i; simp only [fin_append_apply_ite]; split_ifs with hi
    · rfl
    · have : (⟨i.1 - g, by omega⟩ : Fin 1) = 0 := Subsingleton.elim _ _; simp [this]
  rw [hneg, naf_append_add_naf_append_neg, naf_eq_zero_of_ge ![1] hs]; linarith [hnaf s hs]

/-- A Golay pair of length `g` yields `$T$-sequences` of length `2g + 1`. -/
theorem IsGolayPair.toTSequences_two_mul_add_one {g : ℕ} {A B : Fin g → ℤ}
    (h : IsGolayPair g A B) :
    IsTSequences (2 * g + 1)
      (Fin.append A (0 : Fin (g + 1) → ℤ) ∘ Fin.cast (show 2 * g + 1 = g + (g + 1) by omega))
      (Fin.append (0 : Fin g → ℤ) (Fin.append ![1] (0 : Fin g → ℤ)) ∘
        Fin.cast (show 2 * g + 1 = g + (1 + g) by omega))
      (Fin.append (0 : Fin (g + 1) → ℤ) B ∘ Fin.cast (show 2 * g + 1 = (g + 1) + g by omega))
      0 := by
  have ht := isTSequences_comp_cast (show 2 * g + 1 = (g + 1) + g by omega)
    h.toBaseSequences_succ.toTSequences
  convert ht using 1
  · ext i; simp only [Function.comp_apply, fin_append_apply_ite, Fin.val_cast]
    by_cases hi : i.1 < g
    · rcases h.1 ⟨i.1, hi⟩ with ha | ha <;> simp [hi, show i.1 < g + 1 by omega, ha]
    · by_cases hig : i.1 = g
      · simp [hig]
      · simp [hi, show ¬ i.1 < g + 1 by omega]
  · ext i; simp only [Function.comp_apply, fin_append_apply_ite, Fin.val_cast]
    by_cases hi : i.1 < g
    · simp [hi, show i.1 < g + 1 by omega]
    · by_cases hig : i.1 = g
      · simp [hig]
      · simp [hi, show ¬ i.1 < g + 1 by omega, show ¬ i.1 - g < 1 by omega]
  · ext i; simp only [Function.comp_apply, fin_append_apply_ite, Fin.val_cast]
    split_ifs with hi
    · rfl
    · rcases h.2.1 ⟨i.1 - (g + 1), by omega⟩ with hb | hb <;> simp [hb]
  · ext i; simp [fin_append_apply_ite]

/-- Golay pairs `(A, B)` of length `g` and `(C, D)` of length `g'` yield `$T$-sequences` of
length `g + g'`. -/
theorem IsGolayPair.toTSequences_add {g g' : ℕ} {A B : Fin g → ℤ} {C D : Fin g' → ℤ}
    (h₁ : IsGolayPair g A B) (h₂ : IsGolayPair g' C D) :
    IsTSequences (g + g')
      (Fin.append (fun i ↦ (A i + B i) / 2) (0 : Fin g' → ℤ))
      (Fin.append (fun i ↦ (A i - B i) / 2) (0 : Fin g' → ℤ))
      (Fin.append (0 : Fin g → ℤ) (fun i ↦ (C i + D i) / 2))
      (Fin.append (0 : Fin g → ℤ) (fun i ↦ (C i - D i) / 2)) :=
  IsBaseSequences.toTSequences (show IsBaseSequences g g' A B C D from
    ⟨h₁.1, h₁.2.1, h₂.1, h₂.2.1, fun s hs ↦ by linarith [h₁.2.2 s hs, h₂.2.2 s hs]⟩)

/-- Circulant matrices generated by `$T$-sequences` of length `t` form `$T$-matrices` of
order `t`. -/
theorem IsTSequences.toTMatrices {t : ℕ} {T₁ T₂ T₃ T₄ : Fin t → ℤ}
    (h : IsTSequences t T₁ T₂ T₃ T₄) :
    IsTMatrices t (Matrix.circulant T₁) (Matrix.circulant T₂)
      (Matrix.circulant T₃) (Matrix.circulant T₄) := by
  refine (isTMatrices_circulant_iff_seqPaf T₁ T₂ T₃ T₄).mpr ⟨h.2.2.2.2.1, fun s hs ↦ ?_⟩
  simp only [seqPaf_eq_naf_add_naf]
  linarith [h.2.2.2.2.2 s.1 hs, h.2.2.2.2.2 (t - s.1) (by omega)]

end Compositions

section Witnesses

/-- `(![1, 1], ![1, -1])` is a Golay pair of length `2`. -/
theorem isGolayPair_golayTwo : IsGolayPair 2 ![1, 1] ![1, -1] := by
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp, fun s hs ↦ ?_⟩
  by_cases hs2 : 2 ≤ s
  · rw [naf_eq_zero_of_ge _ hs2, naf_eq_zero_of_ge _ hs2, add_zero]
  · rcases (by omega : s = 1) with rfl; simp [naf_int_eq]

/-- `(![1, 1, -1], ![1, i, 1])` is a complex Golay pair of length `3`. -/
theorem isComplexGolayPair_complexGolayThree :
    IsComplexGolayPair 3 ![1, 1, -1] ![1, Complex.I, 1] := by
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp, fun s hs ↦ ?_⟩
  by_cases hs3 : 3 ≤ s
  · rw [naf_eq_zero_of_ge _ hs3, naf_eq_zero_of_ge _ hs3, add_zero]
  · rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl
    · simp [naf_def, Fin.sum_univ_two]
    · simp [naf_def]

/-- Explicit `TT(2)` Turyn-type sequences witness. -/
theorem isTurynTypeSequences_ttTwo :
    IsTurynTypeSequences 2 ![1, 1] ![1, 1] ![1, -1] ![1] := by
  refine ⟨by omega, fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp,
    fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i; simp, fun s hs ↦ ?_⟩
  by_cases hs2 : 2 ≤ s
  · rw [naf_eq_zero_of_ge ![1, 1] hs2, naf_eq_zero_of_ge ![1, -1] hs2,
      naf_eq_zero_of_ge ![1] (by omega : 2 - 1 ≤ s)]; ring
  · rcases (by omega : s = 1) with rfl; simp [naf_int_eq]

/-- Induced `BS(3, 2)` base sequences obtained from `TT(2)` via Turyn's construction. -/
theorem isBaseSequences_bsThreeTwo :
    IsBaseSequences 3 2 ![1, -1, 1] ![1, -1, -1] ![1, 1] ![1, 1] := by
  convert isTurynTypeSequences_ttTwo.toBaseSequences using 1 <;>
    ext i <;> fin_cases i <;> decide

/-- Explicit `$T$-sequences` of length `5` induced by `BS(3, 2)`. -/
theorem isTSequences_tSeqFive :
    IsTSequences 5 ![1, -1, 0, 0, 0] ![0, 0, 1, 0, 0] ![0, 0, 0, 1, 1] 0 := by
  convert isBaseSequences_bsThreeTwo.toTSequences using 1 <;>
    ext i <;> fin_cases i <;> decide

/-- Explicit `$T$-matrices` of order `5` induced by `isTSequences_tSeqFive`. -/
theorem isTMatrices_tMatFive :
    IsTMatrices 5 (Matrix.circulant ![1, -1, 0, 0, 0]) (Matrix.circulant ![0, 0, 1, 0, 0])
      (Matrix.circulant ![0, 0, 0, 1, 1]) (Matrix.circulant 0) :=
  isTSequences_tSeqFive.toTMatrices

/-- Order-`8` `$T$-matrices` exist whose generating vectors, generating rows, and all cyclic
shifts/reflections fail to form `$T$-sequences`. -/
theorem exists_isTMatrices_not_isTSequences :
    ∃ v₁ v₂ v₃ v₄ : Fin 8 → ℤ,
      IsTMatrices 8 (Matrix.circulant v₁) (Matrix.circulant v₂)
        (Matrix.circulant v₃) (Matrix.circulant v₄) ∧
      (∀ k : Fin 8,
        ¬ IsTSequences 8 (fun i ↦ v₁ (i + k)) (fun i ↦ v₂ (i + k))
            (fun i ↦ v₃ (i + k)) (fun i ↦ v₄ (i + k)) ∧
        ¬ IsTSequences 8 (fun i ↦ v₁ (k - i)) (fun i ↦ v₂ (k - i))
            (fun i ↦ v₃ (k - i)) (fun i ↦ v₄ (k - i))) := by
  refine ⟨![1, 0, 1, 0, 1, 0, -1, 0], ![0, 1, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, -1], 0, ?_, fun k ↦ ?_⟩
  · rw [isTMatrices_circulant_iff_seqPaf]
    refine ⟨fun i ↦ by fin_cases i <;> simp, fun s hs ↦ ?_⟩
    fin_cases s <;> simp_all [seqPaf_def, Fin.sum_univ_eight]
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      · have h2 := h.2.2.2.2.2 2 (by omega)
        simp only [naf_int_eq, Nat.reduceSub] at h2
        simp only [Fin.sum_univ_six] at h2
        fin_cases k <;> simp at h2

end Witnesses

end Papers.arxiv_2610_27175
