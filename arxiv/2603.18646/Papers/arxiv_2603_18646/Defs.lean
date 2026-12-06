module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Constructing orientable and negative orientable sequences with asymptotically optimal
   period", arXiv:2603.18646, https://arxiv.org/abs/2603.18646. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Necklace
public import PaperLib.Dynamics.Topological.Embedding
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Sequence Definitions, Pseudoweight, and Negasymmetric Tuples

This module formalizes Section 1.3 of Chris J. Mitchell and Peter R. Wild, *"Constructing
orientable and negative orientable sequences with asymptotically optimal period"*
(`arXiv:2603.18646v2`), under standard Lean axioms on canonical shared carriers (`ZMod k`,
`Function.Periodic`, `Dynamics.seqMinimalPeriod`, and `TauCeti.cyclicShiftPerm`).

## Main declarations

- `seqWindow`, `tupleReverse`, `IsWindowSequence`, `IsOrientableSequence`,
  `IsNegativeOrientableSequence`, `maxNOSPeriod`, `maxOSPeriod`:
  sliding `n`-windows of periodic `k`-ary sequences and orientable / negative orientable sequence
  classes with extremal period functions `\ell(n, k)` and `\lambda(n, k)`.
- `parityFactor`, `IsHalfSymbol`, `isHalfSymbol_iff_eq_neg`, `IsNegasymmetricTuple`,
  `IsSymmetricTuple`, `card_negasymmetricTuples`:
  negation-fixed symbols in `ZMod k`, negasymmetric `n`-tuples, and their exact enumeration.
- `symbolPseudoweight`, `pseudoweight`, `pseudoweightCount`:
  `ℚ`-valued pseudoweight `w^*` and tuple count `r_{k, n, s}`.
- `cyclicShift`, `pseudoweight_cyclicShift`, `isNegasymmetricTuple_halfShift_even`,
  `isNegasymmetricTuple_halfShift_odd`:
  left cyclic shifts on `n`-tuples and half-length shift closure of negasymmetric tuples.

## Source correspondence

Corresponds to `Adding_tuples_260814_w_bbl.tex`
(`arXiv:2603.18646v2`):
- Lines 156–162 (Definition 1.1) — `IsWindowSequence`.
- Lines 167–170 (Definition 1.2) — `IsOrientableSequence`.
- Lines 172–175 (Definition 1.3) — `IsNegativeOrientableSequence`.
- Lines 179–199 — `symbolPseudoweight`, `pseudoweight`, `pseudoweightCount`,
  `IsNegasymmetricTuple`.
- Lines 201–209 (Lemma 1.1) — `card_negasymmetricTuples`.
- Lines 217–227 (Lemma 1.2) —
  `isNegasymmetricTuple_halfShift_even`, `isNegasymmetricTuple_halfShift_odd`.
- Lines 1272–1273, 1436–1437 — `maxNOSPeriod`, `maxOSPeriod`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Sections 4.4 and 5.2).
-/

public section

namespace Papers.arxiv_2603_18646

open Finset Function

/-! ### Tuples, windows, and orientable / negative orientable sequences -/

section SequencesAndTuples

/-- Length-`n` contiguous window `(S i, S (i + 1), ..., S (i + n - 1))` starting at index `i`. -/
def seqWindow {α : Type*} (n : ℕ) (S : ℕ → α) (i : ℕ) : Fin n → α :=
  fun j ↦ S (i + j.1)

lemma seqWindow_def {α : Type*} (n : ℕ) (S : ℕ → α) (i : ℕ) :
    seqWindow n S i = fun j ↦ S (i + j.1) := by rfl

@[simp, grind =]
lemma seqWindow_apply {α : Type*} (n : ℕ) (S : ℕ → α) (i : ℕ) (j : Fin n) :
    seqWindow n S i j = S (i + j.1) := by rfl

/-- Reversal `(u_{n - 1}, u_{n - 2}, ..., u_0)` of an `n`-tuple `u : Fin n → α`. -/
def tupleReverse {α : Type*} {n : ℕ} (u : Fin n → α) : Fin n → α :=
  fun i ↦ u i.rev

lemma tupleReverse_def {α : Type*} {n : ℕ} (u : Fin n → α) :
    tupleReverse u = fun i ↦ u i.rev := by rfl

@[simp, grind =]
lemma tupleReverse_apply {α : Type*} {n : ℕ} (u : Fin n → α) (i : Fin n) :
    tupleReverse u i = u i.rev := by rfl

@[simp]
lemma tupleReverse_tupleReverse {α : Type*} {n : ℕ} (u : Fin n → α) :
    tupleReverse (tupleReverse u) = u := by
  ext i
  simp [tupleReverse_apply]

lemma tupleReverse_involutive {α : Type*} {n : ℕ} :
    Involutive (tupleReverse (α := α) (n := n)) :=
  tupleReverse_tupleReverse

@[simp]
lemma tupleReverse_neg {k n : ℕ} (u : Fin n → ZMod k) :
    tupleReverse (-u) = -tupleReverse u := by
  ext i
  simp

/-- A `k`-ary `n`-window sequence (`k > 1`, `n > 1`) is a periodic sequence `S : ℕ → ZMod k`
with positive period `m = Dynamics.seqMinimalPeriod S` in which coinciding `n`-windows occur only
at indices congruent modulo `m`. -/
def IsWindowSequence (k n : ℕ) (S : ℕ → ZMod k) : Prop :=
  1 < k ∧ 1 < n ∧ (∃ m : ℕ, 0 < m ∧ Periodic S m) ∧
    ∀ i j : ℕ, seqWindow n S i = seqWindow n S j → i ≡ j [MOD Dynamics.seqMinimalPeriod S]

lemma isWindowSequence_def (k n : ℕ) (S : ℕ → ZMod k) :
    IsWindowSequence k n S =
      (1 < k ∧ 1 < n ∧ (∃ m : ℕ, 0 < m ∧ Periodic S m) ∧
        ∀ i j : ℕ, seqWindow n S i = seqWindow n S j →
          i ≡ j [MOD Dynamics.seqMinimalPeriod S]) := by rfl

@[simp, grind =]
lemma isWindowSequence_iff {k n : ℕ} {S : ℕ → ZMod k} :
    IsWindowSequence k n S ↔
      1 < k ∧ 1 < n ∧ (∃ m : ℕ, 0 < m ∧ Periodic S m) ∧
        ∀ i j : ℕ, seqWindow n S i = seqWindow n S j →
          i ≡ j [MOD Dynamics.seqMinimalPeriod S] := by rfl

/-- An orientable sequence of order `n` over `ZMod k` (`\mathcal{OS}_k(n)`): a `k`-ary `n`-window
sequence in which no `n`-window equals the reverse of any `n`-window. -/
def IsOrientableSequence (k n : ℕ) (S : ℕ → ZMod k) : Prop :=
  IsWindowSequence k n S ∧ ∀ i j : ℕ, seqWindow n S i ≠ tupleReverse (seqWindow n S j)

lemma isOrientableSequence_def (k n : ℕ) (S : ℕ → ZMod k) :
    IsOrientableSequence k n S =
      (IsWindowSequence k n S ∧ ∀ i j : ℕ, seqWindow n S i ≠ tupleReverse (seqWindow n S j)) := by
  rfl

@[simp, grind =]
lemma isOrientableSequence_iff {k n : ℕ} {S : ℕ → ZMod k} :
    IsOrientableSequence k n S ↔
      IsWindowSequence k n S ∧ ∀ i j : ℕ, seqWindow n S i ≠ tupleReverse (seqWindow n S j) := by
  rfl

/-- A negative orientable sequence of order `n` over `ZMod k` (`\mathcal{NOS}_k(n)`): a `k`-ary
`n`-window sequence in which no `n`-window equals the negated reverse of any `n`-window. -/
def IsNegativeOrientableSequence (k n : ℕ) (S : ℕ → ZMod k) : Prop :=
  IsWindowSequence k n S ∧ ∀ i j : ℕ, seqWindow n S i ≠ -tupleReverse (seqWindow n S j)

lemma isNegativeOrientableSequence_def (k n : ℕ) (S : ℕ → ZMod k) :
    IsNegativeOrientableSequence k n S =
      (IsWindowSequence k n S ∧ ∀ i j : ℕ, seqWindow n S i ≠ -tupleReverse (seqWindow n S j)) := by
  rfl

@[simp, grind =]
lemma isNegativeOrientableSequence_iff {k n : ℕ} {S : ℕ → ZMod k} :
    IsNegativeOrientableSequence k n S ↔
      IsWindowSequence k n S ∧ ∀ i j : ℕ, seqWindow n S i ≠ -tupleReverse (seqWindow n S j) := by
  rfl

/-- Maximum period `\ell(n, k)` of a negative orientable sequence of order `n` over `ZMod k`. -/
noncomputable def maxNOSPeriod (n k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : ℕ → ZMod k,
    IsNegativeOrientableSequence k n S ∧ Dynamics.seqMinimalPeriod S = m}

lemma maxNOSPeriod_def (n k : ℕ) :
    maxNOSPeriod n k = sSup {m : ℕ | ∃ S : ℕ → ZMod k,
      IsNegativeOrientableSequence k n S ∧ Dynamics.seqMinimalPeriod S = m} := by rfl

/-- Maximum period `\lambda(n, k)` of an orientable sequence of order `n` over `ZMod k`. -/
noncomputable def maxOSPeriod (n k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : ℕ → ZMod k,
    IsOrientableSequence k n S ∧ Dynamics.seqMinimalPeriod S = m}

lemma maxOSPeriod_def (n k : ℕ) :
    maxOSPeriod n k = sSup {m : ℕ | ∃ S : ℕ → ZMod k,
      IsOrientableSequence k n S ∧ Dynamics.seqMinimalPeriod S = m} := by rfl

end SequencesAndTuples

/-! ### Negation-fixed symbols, negasymmetry, and pseudoweight -/

section PseudoweightAndNegasymmetry

/-- Parity factor `\delta(k)`: `1` when `k` is odd and `2` when `k` is even. -/
def parityFactor (k : ℕ) : ℕ :=
  if Odd k then 1 else 2

lemma parityFactor_def (k : ℕ) : parityFactor k = if Odd k then 1 else 2 := by rfl

@[simp]
lemma parityFactor_of_odd {k : ℕ} (hk : Odd k) : parityFactor k = 1 := by
  simp [parityFactor, hk]

@[simp]
lemma parityFactor_of_even {k : ℕ} (hk : Even k) : parityFactor k = 2 := by
  rw [parityFactor, ite_eq_right_iff]
  intro hodd
  exact (Nat.not_odd_iff_even.mpr hk hodd).elim

lemma parityFactor_pos (k : ℕ) : 0 < parityFactor k := by
  rw [parityFactor]
  split_ifs <;> omega

lemma parityFactor_le_two (k : ℕ) : parityFactor k ≤ 2 := by
  rw [parityFactor]
  split_ifs <;> omega

/-- A symbol `x : ZMod k` is one of the negation-fixed residues `0` or (when `k` is even)
`k / 2`. -/
def IsHalfSymbol (k : ℕ) (x : ZMod k) : Prop :=
  x = 0 ∨ (Even k ∧ x = ((k / 2 : ℕ) : ZMod k))

lemma isHalfSymbol_def (k : ℕ) (x : ZMod k) :
    IsHalfSymbol k x = (x = 0 ∨ (Even k ∧ x = ((k / 2 : ℕ) : ZMod k))) := by rfl

@[simp, grind =]
lemma isHalfSymbol_iff {k : ℕ} {x : ZMod k} :
    IsHalfSymbol k x ↔ x = 0 ∨ (Even k ∧ x = ((k / 2 : ℕ) : ZMod k)) := by rfl

/-- For `k ≥ 2`, `IsHalfSymbol k x` holds if and only if `x = -x` in `ZMod k`. -/
theorem isHalfSymbol_iff_eq_neg {k : ℕ} (hk : 2 ≤ k) {x : ZMod k} :
    IsHalfSymbol k x ↔ x = -x := by
  have : NeZero k := ⟨by omega⟩
  constructor
  · rintro (rfl | ⟨heven, rfl⟩)
    · simp
    · obtain ⟨m, rfl⟩ := heven
      have hdiv : (m + m) / 2 = m := by omega
      rw [hdiv, eq_neg_iff_add_eq_zero]
      norm_cast
      exact ZMod.natCast_self (m + m)
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hval_pos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 ((ZMod.val_eq_zero x).mp h)
      have hval_lt : x.val < k := x.val_lt
      have hadd : x + x = 0 := eq_neg_iff_add_eq_zero.mp hx
      have hval_add : (x + x).val = 0 := by rw [hadd, ZMod.val_zero]
      rw [ZMod.val_add] at hval_add
      have h2k : x.val + x.val = k := by
        obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hval_add
        have hc1 : c = 1 := by nlinarith
        subst hc1
        omega
      refine ⟨⟨x.val, h2k.symm⟩, ?_⟩
      have hdiv : k / 2 = x.val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]

/-- For even `k ≥ 2`, the residue `(k / 2 : ZMod k)` is nonzero. -/
theorem half_natCast_ne_zero {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    ((k / 2 : ℕ) : ZMod k) ≠ 0 := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨r, rfl⟩ := heven
  have hdiv : (r + r) / 2 = r := by omega
  rw [hdiv]
  intro h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
  omega

/-- For `k ≥ 2`, the number of negation-fixed symbols in `ZMod k` equals `parityFactor k`. -/
theorem ncard_isHalfSymbol {k : ℕ} (hk : 2 ≤ k) :
    {x : ZMod k | IsHalfSymbol k x}.ncard = parityFactor k := by
  have : NeZero k := ⟨by omega⟩
  by_cases heven : Even k
  · have hset : {x : ZMod k | IsHalfSymbol k x} = {0, ((k / 2 : ℕ) : ZMod k)} := by
      ext x
      simp [IsHalfSymbol, heven]
    rw [hset, parityFactor_of_even heven, Set.ncard_pair (half_natCast_ne_zero hk heven).symm]
  · have hodd : Odd k := Nat.not_even_iff_odd.mp heven
    have hset : {x : ZMod k | IsHalfSymbol k x} = {0} := by
      ext x
      simp [IsHalfSymbol, heven]
    rw [hset, parityFactor_of_odd hodd, Set.ncard_singleton]

/-- A `k`-ary `n`-tuple `a` is negasymmetric if `a = -a^R`. -/
def IsNegasymmetricTuple {k n : ℕ} (a : Fin n → ZMod k) : Prop :=
  a = -tupleReverse a

lemma isNegasymmetricTuple_def {k n : ℕ} (a : Fin n → ZMod k) :
    IsNegasymmetricTuple a = (a = -tupleReverse a) := by rfl

@[simp, grind =]
lemma isNegasymmetricTuple_iff {k n : ℕ} {a : Fin n → ZMod k} :
    IsNegasymmetricTuple a ↔ a = -tupleReverse a := by rfl

lemma isNegasymmetricTuple_iff_forall {k n : ℕ} {a : Fin n → ZMod k} :
    IsNegasymmetricTuple a ↔ ∀ i : Fin n, a i = -a i.rev := by
  simp [IsNegasymmetricTuple, funext_iff]

/-- An `n`-tuple `a` is symmetric (palindromic) if `a = a^R`. -/
def IsSymmetricTuple {α : Type*} {n : ℕ} (a : Fin n → α) : Prop :=
  a = tupleReverse a

lemma isSymmetricTuple_def {α : Type*} {n : ℕ} (a : Fin n → α) :
    IsSymmetricTuple a = (a = tupleReverse a) := by rfl

@[simp, grind =]
lemma isSymmetricTuple_iff {α : Type*} {n : ℕ} {a : Fin n → α} :
    IsSymmetricTuple a ↔ a = tupleReverse a := by rfl

/-- Pseudoweight of a single symbol `x : ZMod k`: `k / 2` if `x = 0` and `x.val` otherwise. -/
def symbolPseudoweight (k : ℕ) (x : ZMod k) : ℚ :=
  if x = 0 then (k : ℚ) / 2 else (x.val : ℚ)

lemma symbolPseudoweight_def (k : ℕ) (x : ZMod k) :
    symbolPseudoweight k x = if x = 0 then (k : ℚ) / 2 else (x.val : ℚ) := by rfl

@[simp]
lemma symbolPseudoweight_zero (k : ℕ) : symbolPseudoweight k 0 = (k : ℚ) / 2 := by
  simp [symbolPseudoweight]

lemma symbolPseudoweight_of_ne_zero {k : ℕ} {x : ZMod k} (hx : x ≠ 0) :
    symbolPseudoweight k x = (x.val : ℚ) := by
  simp [symbolPseudoweight, hx]

/-- Pseudoweight `w^*(a)` of a `k`-ary `n`-tuple `a : Fin n → ZMod k`. -/
def pseudoweight {k n : ℕ} (a : Fin n → ZMod k) : ℚ :=
  ∑ i : Fin n, symbolPseudoweight k (a i)

lemma pseudoweight_def {k n : ℕ} (a : Fin n → ZMod k) :
    pseudoweight a = ∑ i : Fin n, symbolPseudoweight k (a i) := by rfl

/-- Number `r_{k, n, s}` of `k`-ary `n`-tuples of pseudoweight exactly `s`. -/
noncomputable def pseudoweightCount (k n : ℕ) (s : ℚ) : ℕ :=
  {a : Fin n → ZMod k | pseudoweight a = s}.ncard

lemma pseudoweightCount_def (k n : ℕ) (s : ℚ) :
    pseudoweightCount k n s = {a : Fin n → ZMod k | pseudoweight a = s}.ncard := by rfl

/-- For `k ≥ 2`, `w^*(x) + w^*(-x) = k` for every `x : ZMod k`. -/
theorem symbolPseudoweight_add_neg {k : ℕ} (hk : 2 ≤ k) (x : ZMod k) :
    symbolPseudoweight k x + symbolPseudoweight k (-x) = (k : ℚ) := by
  have : NeZero k := ⟨by omega⟩
  by_cases hx : x = 0
  · subst hx; rw [neg_zero, symbolPseudoweight_zero]; ring
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [symbolPseudoweight_of_ne_zero hx, symbolPseudoweight_of_ne_zero hnx, ZMod.neg_val,
      ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
    have hle : x.val ≤ k := le_of_lt x.val_lt
    push_cast [hle]
    ring

/-- For `k ≥ 2`, `w^*(1) = 1`. -/
theorem symbolPseudoweight_one {k : ℕ} (hk : 2 ≤ k) :
    symbolPseudoweight k (1 : ZMod k) = 1 := by
  have : Fact (1 < k) := ⟨by omega⟩
  have h1 : (1 : ZMod k) ≠ 0 := one_ne_zero
  rw [symbolPseudoweight_of_ne_zero h1]
  simp [ZMod.val_one]

/-- For `k ≥ 3`, every symbol in `ZMod k` has pseudoweight at least `1`. -/
theorem one_le_symbolPseudoweight {k : ℕ} (hk : 3 ≤ k) (x : ZMod k) :
    (1 : ℚ) ≤ symbolPseudoweight k x := by
  have : NeZero k := ⟨by omega⟩
  by_cases hx : x = 0
  · subst hx
    rw [symbolPseudoweight_zero]
    have hk' : (3 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  · rw [symbolPseudoweight_of_ne_zero hx]
    have hpos : 1 ≤ x.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero x).mpr hx)
    exact_mod_cast hpos

/-- For `k ≥ 3`, `symbolPseudoweight k x = 1` holds if and only if `x = 1`. -/
theorem symbolPseudoweight_eq_one_iff {k : ℕ} (hk : 3 ≤ k) {x : ZMod k} :
    symbolPseudoweight k x = 1 ↔ x = 1 := by
  have : Fact (1 < k) := ⟨by omega⟩
  constructor
  · intro h
    by_cases hx : x = 0
    · subst hx
      rw [symbolPseudoweight_zero] at h
      have hk' : (3 : ℚ) ≤ k := by exact_mod_cast hk
      linarith
    · rw [symbolPseudoweight_of_ne_zero hx] at h
      have hv : x.val = 1 := by exact_mod_cast h
      have h1 : (1 : ZMod k).val = 1 := ZMod.val_one k
      exact ZMod.val_injective k (hv.trans h1.symm)
  · rintro rfl
    exact symbolPseudoweight_one (by omega)

/-- For `k ≥ 2`, `symbolPseudoweight k x = k / 2` iff `IsHalfSymbol k x`. -/
theorem symbolPseudoweight_eq_half_iff {k : ℕ} (hk : 2 ≤ k) (x : ZMod k) :
    symbolPseudoweight k x = (k : ℚ) / 2 ↔ IsHalfSymbol k x := by
  have : NeZero k := ⟨by omega⟩
  by_cases hx : x = 0
  · subst hx; simp [IsHalfSymbol]
  · rw [symbolPseudoweight_of_ne_zero hx]
    constructor
    · intro h
      right
      have h2 : 2 * x.val = k := by
        have hq : (2 : ℚ) * (x.val : ℚ) = (k : ℚ) := by linarith
        exact_mod_cast hq
      refine ⟨⟨x.val, by omega⟩, ?_⟩
      have hdiv : k / 2 = x.val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]
    · rintro (rfl | ⟨heven, hxk⟩)
      · exact (hx rfl).elim
      · obtain ⟨m, rfl⟩ := heven
        have hdiv : (m + m) / 2 = m := by omega
        rw [hdiv] at hxk
        have hm_lt : m < m + m := by omega
        have hval : x.val = m := by
          rw [hxk, ZMod.val_natCast_of_lt hm_lt]
        rw [hval]
        push_cast
        ring

@[simp]
theorem pseudoweight_tupleReverse {k n : ℕ} (a : Fin n → ZMod k) :
    pseudoweight (tupleReverse a) = pseudoweight a := by
  simp only [pseudoweight, tupleReverse_apply]
  exact Equiv.sum_comp Fin.revPerm (fun i ↦ symbolPseudoweight k (a i))

/-- For `k ≥ 2`, `w^*(-a) = k n - w^*(a)`. -/
theorem pseudoweight_neg {k n : ℕ} (hk : 2 ≤ k) (a : Fin n → ZMod k) :
    pseudoweight (-a) = (k : ℚ) * n - pseudoweight a := by
  have hsum : pseudoweight a + pseudoweight (-a) = (k : ℚ) * n := by
    simp only [pseudoweight, Pi.neg_apply, ← Finset.sum_add_distrib,
      symbolPseudoweight_add_neg hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  linarith

/-- Every negasymmetric `n`-tuple (`k ≥ 2`) has pseudoweight `k n / 2`. -/
theorem IsNegasymmetricTuple.pseudoweight_eq {k n : ℕ} (hk : 2 ≤ k)
    {a : Fin n → ZMod k} (ha : IsNegasymmetricTuple a) :
    pseudoweight a = (k : ℚ) * n / 2 := by
  have h1 : pseudoweight a = pseudoweight (-tupleReverse a) := congrArg pseudoweight ha
  rw [pseudoweight_neg hk, pseudoweight_tupleReverse] at h1
  linarith

/-- Enumeration of negasymmetric `n`-tuples:
for `k ≥ 2`, the number of negasymmetric `n`-tuples is `2 * k ^ (n / 2)` when `k` is even and `n`
is odd, and `k ^ (n / 2)` otherwise. -/
theorem card_negasymmetricTuples {k n : ℕ} (hk : 2 ≤ k) :
    {a : Fin n → ZMod k | IsNegasymmetricTuple a}.ncard =
      (if Even k ∧ Odd n then 2 else 1) * k ^ (n / 2) := by
  have : NeZero k := ⟨by omega⟩
  classical
  by_cases hn : Odd n
  · obtain ⟨m, rfl⟩ := hn
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    let H := {x : ZMod k // x = -x}
    let e : {a : Fin (2 * m + 1) → ZMod k // IsNegasymmetricTuple a} ≃
        (Fin m → ZMod k) × H :=
      { toFun := fun ⟨a, ha⟩ ↦
          (fun i ↦ a ⟨i.1, by omega⟩,
            ⟨a ⟨m, by omega⟩, by
              have hm := isNegasymmetricTuple_iff_forall.mp ha ⟨m, by omega⟩
              have hrev : (⟨m, by omega⟩ : Fin (2 * m + 1)).rev = ⟨m, by omega⟩ := by
                ext; simp [Fin.rev]; omega
              simpa [hrev] using hm⟩)
        invFun := fun ⟨f, x, hx⟩ ↦
          ⟨fun i ↦
            if hi : i.1 < m then f ⟨i.1, hi⟩
            else if hi2 : i.1 = m then x
            else -f ⟨2 * m - i.1, by have := i.2; omega⟩, by
            rw [isNegasymmetricTuple_iff_forall]
            intro i
            have hi_lt : i.1 < 2 * m + 1 := i.2
            by_cases hi1 : i.1 < m
            · have hr1 : ¬ i.rev.1 < m := by simp [Fin.val_rev]; omega
              have hr2 : i.rev.1 ≠ m := by simp [Fin.val_rev]; omega
              simp only [hi1, hr1, hr2, ↓reduceDIte, neg_neg]
              exact congrArg f (Fin.ext (by simp [Fin.val_rev]; omega))
            · by_cases hi2 : i.1 = m
              · have hr2 : i.rev.1 = m := by simp [Fin.val_rev]; omega
                simp only [hi2, hr2, lt_irrefl, ↓reduceDIte]
                exact hx
              · have hr1 : i.rev.1 < m := by simp [Fin.val_rev]; omega
                simp only [hi1, hi2, hr1, ↓reduceDIte]
                exact congrArg Neg.neg (congrArg f (Fin.ext (by dsimp; omega)))⟩
        left_inv := fun ⟨a, ha⟩ ↦ by
          ext i
          have hall := isNegasymmetricTuple_iff_forall.mp ha
          have hi_lt : i.1 < 2 * m + 1 := i.2
          dsimp only
          split_ifs with h1 h2
          · rfl
          · exact congrArg a (Fin.ext h2.symm)
          · have hrev := hall ⟨2 * m - i.1, by omega⟩
            have hidx : (⟨2 * m - i.1, by omega⟩ : Fin (2 * m + 1)).rev = i := by
              ext; simp [Fin.rev]; omega
            rw [hidx] at hrev
            rw [hrev, neg_neg]
        right_inv := fun ⟨f, x, hx⟩ ↦ by
          refine Prod.ext (funext fun i ↦ ?_) (Subtype.ext ?_)
          · have hi : i.1 < m := i.2
            simp [hi]
          · simp }
    have hH : Fintype.card H = if Even k then 2 else 1 := by
      have hset : (Finset.univ.filter fun x : ZMod k ↦ x = -x) =
          if Even k then ({0, ((k / 2 : ℕ) : ZMod k)} : Finset (ZMod k)) else {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          ← isHalfSymbol_iff_eq_neg hk, isHalfSymbol_iff]
        split_ifs with he <;> simp [he]
      rw [Fintype.card_subtype, hset]
      split_ifs with he
      · exact Finset.card_pair (half_natCast_ne_zero hk he).symm
      · exact Finset.card_singleton 0
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    change Fintype.card {a : Fin (2 * m + 1) → ZMod k // IsNegasymmetricTuple a} = _
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      hH, mul_comm]
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    simp [hodd]
  · have heven : Even n := Nat.not_odd_iff_even.mp hn
    obtain ⟨m, rfl⟩ := heven
    have hm2 : (m + m) / 2 = m := by omega
    have hite : (if Even k ∧ Odd (m + m) then 2 else 1) = 1 :=
      ite_eq_right_iff.mpr fun h ↦ (hn h.2).elim
    rw [hm2, hite, one_mul]
    let e : {a : Fin (m + m) → ZMod k // IsNegasymmetricTuple a} ≃ (Fin m → ZMod k) :=
      { toFun := fun ⟨a, _⟩ i ↦ a ⟨i.1, by omega⟩
        invFun := fun f ↦
          ⟨fun i ↦ if hi : i.1 < m then f ⟨i.1, hi⟩ else -f ⟨m + m - 1 - i.1, by omega⟩, by
            rw [isNegasymmetricTuple_iff_forall]
            intro i
            have hi_lt : i.1 < m + m := i.2
            simp only [Fin.val_rev]
            split_ifs with h1 h2 <;> try omega
            · rw [neg_neg]
              exact congrArg f (Fin.ext (by dsimp; omega))
            · rw [neg_inj]
              exact congrArg f (Fin.ext (by dsimp; omega))⟩
        left_inv := fun ⟨a, ha⟩ ↦ by
          ext i
          have hall := isNegasymmetricTuple_iff_forall.mp ha
          have hi_lt : i.1 < m + m := i.2
          dsimp only
          split_ifs with h1
          · rfl
          · have hrev := hall ⟨m + m - 1 - i.1, by omega⟩
            have hidx : (⟨m + m - 1 - i.1, by omega⟩ : Fin (m + m)).rev = i := by
              ext; simp [Fin.rev]; omega
            rw [hidx] at hrev
            rw [hrev, neg_neg]
        right_inv := fun f ↦ funext fun i ↦ by
          dsimp only
          split_ifs with h1
          · rfl
          · exact (h1 i.2).elim }
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    change Fintype.card {a : Fin (m + m) → ZMod k // IsNegasymmetricTuple a} = _
    rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]

end PseudoweightAndNegasymmetry

/-! ### Left cyclic shift and half-length shift closure -/

section CyclicShift

/-- `r`-step left cyclic shift on `n`-tuples `Fin n → α`, sending index `i` to `(i + r) mod n`. -/
def cyclicShift {α : Type*} {n : ℕ} (r : ℕ) (a : Fin n → α) : Fin n → α :=
  fun i ↦ a (((TauCeti.cyclicShiftPerm n) ^ r) i)

lemma cyclicShift_def {α : Type*} {n : ℕ} (r : ℕ) (a : Fin n → α) :
    cyclicShift r a = fun i ↦ a (((TauCeti.cyclicShiftPerm n) ^ r) i) := by rfl

@[simp, grind =]
lemma cyclicShift_apply {α : Type*} {n : ℕ} (r : ℕ) (a : Fin n → α) (i : Fin n) :
    cyclicShift r a i = a (((TauCeti.cyclicShiftPerm n) ^ r) i) := by rfl

@[simp]
lemma cyclicShift_zero {α : Type*} {n : ℕ} (a : Fin n → α) : cyclicShift 0 a = a := by rfl

lemma cyclicShift_add {α : Type*} {n : ℕ} (r₁ r₂ : ℕ) (a : Fin n → α) :
    cyclicShift (r₁ + r₂) a = cyclicShift r₁ (cyclicShift r₂ a) := by
  ext i
  simp [cyclicShift_apply, pow_add, Equiv.Perm.mul_apply, add_comm r₁ r₂]

@[simp]
lemma cyclicShift_self {α : Type*} {n : ℕ} (a : Fin n → α) : cyclicShift n a = a := by
  ext i
  rw [cyclicShift_apply, TauCeti.cyclicShiftPerm_pow_self]
  rfl

lemma cyclicShift_mod {α : Type*} {n : ℕ} (r : ℕ) (a : Fin n → α) :
    cyclicShift (r % n) a = cyclicShift r a := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · conv_rhs => rw [← Nat.div_add_mod r n]
    have hmul : ∀ q : ℕ, cyclicShift (n * q) a = a := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, cyclicShift_add, cyclicShift_self, ih]
    rw [Nat.add_comm, cyclicShift_add, hmul]

lemma cyclicShift_injective {α : Type*} {n : ℕ} (r : ℕ) :
    Injective (cyclicShift (α := α) (n := n) r) := by
  intro a b hab
  ext i
  have h := congrFun hab (((TauCeti.cyclicShiftPerm n) ^ r).symm i)
  simpa [cyclicShift_apply] using h

lemma cyclicShift_apply_mod {α : Type*} {n : ℕ} [NeZero n] (r : ℕ) (a : Fin n → α) (i : Fin n) :
    cyclicShift r a i = a ⟨(i.1 + r) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  have hval : ∀ s : ℕ, ∀ j : Fin n,
      (((TauCeti.cyclicShiftPerm n) ^ s) j : ℕ) = (j.1 + s) % n := by
    intro s
    induction s with
    | zero => intro j; simp [Nat.mod_eq_of_lt j.2]
    | succ s ih =>
      intro j
      rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih,
        Nat.mod_add_mod, Nat.add_assoc]
  exact congrArg a (Fin.ext (hval r i))

lemma cyclicShift_iterate_one {α : Type*} {n : ℕ} (r : ℕ) (a : Fin n → α) :
    (cyclicShift (α := α) (n := n) 1)^[r] a = cyclicShift r a := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, ← cyclicShift_add, add_comm]

@[simp]
theorem pseudoweight_cyclicShift {k n : ℕ} (r : ℕ) (a : Fin n → ZMod k) :
    pseudoweight (cyclicShift r a) = pseudoweight a := by
  simp only [pseudoweight, cyclicShift_apply]
  exact Equiv.sum_comp ((TauCeti.cyclicShiftPerm n) ^ r) (fun i ↦ symbolPseudoweight k (a i))

/-- Half-length cyclic shift closure of negasymmetric `n`-tuples for even `n`. -/
theorem isNegasymmetricTuple_halfShift_even {k n : ℕ} (hn : Even n) {a : Fin n → ZMod k}
    (ha : IsNegasymmetricTuple a) :
    IsNegasymmetricTuple (cyclicShift (n / 2) a) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Subsingleton.elim _ _
  have : NeZero n := ⟨hn0⟩
  rw [isNegasymmetricTuple_iff_forall] at ha ⊢
  intro i
  rw [cyclicShift_apply_mod, cyclicShift_apply_mod]
  obtain ⟨m, rfl⟩ := hn
  have hm : (m + m) / 2 = m := by omega
  rw [hm]
  let j : Fin (m + m) := ⟨(i.1 + m) % (m + m), Nat.mod_lt _ (by omega)⟩
  have hj := ha j
  refine hj.trans (congrArg Neg.neg (congrArg a (Fin.ext ?_)))
  simp only [j, Fin.val_rev]
  have hi_lt : i.1 < m + m := i.2
  by_cases hlt : i.1 < m
  · have hmod1 : (i.1 + m) % (m + m) = i.1 + m := Nat.mod_eq_of_lt (by omega)
    have hmod2 : (m + m - (i.1 + 1) + m) % (m + m) = m - 1 - i.1 := by
      have heq : m + m - (i.1 + 1) + m = (m - 1 - i.1) + (m + m) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1, hmod2]; omega
  · have hmod1 : (i.1 + m) % (m + m) = i.1 - m := by
      have heq : i.1 + m = (i.1 - m) + (m + m) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (m + m - (i.1 + 1) + m) % (m + m) = m + m - (i.1 + 1) + m :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod1, hmod2]; omega

/-- Half-length shift with inserted negation-fixed middle symbol `x` for odd `n`. -/
theorem isNegasymmetricTuple_halfShift_odd {k n : ℕ} (hk : 2 ≤ k) (hn : Odd n)
    {a : Fin n → ZMod k} (ha : IsNegasymmetricTuple a) {x : ZMod k} (hx : IsHalfSymbol k x) :
    IsNegasymmetricTuple (fun i : Fin n ↦
      if hi : i.1 < n / 2 then a ⟨(n + 1) / 2 + i.1, by omega⟩
      else if i.1 = n / 2 then x
      else a ⟨i.1 - (n + 1) / 2, by omega⟩) := by
  obtain ⟨m, rfl⟩ := hn
  have hdiv1 : (2 * m + 1) / 2 = m := by omega
  have hdiv2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [isNegasymmetricTuple_iff_forall] at ha ⊢
  intro i
  simp only [hdiv1, hdiv2, Fin.val_rev]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> try omega
  · have hj := ha ⟨m + 1 + i.1, by omega⟩
    refine hj.trans (congrArg Neg.neg (congrArg a (Fin.ext ?_)))
    simp [Fin.rev]; omega
  · exact (isHalfSymbol_iff_eq_neg hk).mp hx
  · have hj := ha ⟨i.1 - (m + 1), by omega⟩
    refine hj.trans (congrArg Neg.neg (congrArg a (Fin.ext ?_)))
    simp [Fin.rev]; omega

end CyclicShift

end Papers.arxiv_2603_18646
