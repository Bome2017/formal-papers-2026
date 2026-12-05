module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jeffrey Shallit, "Ten Squares Force an Overlap",
arXiv:2605.28570v2 (v2), https://arxiv.org/abs/2605.28570.
Original paper copyright (c) 2026 Jeffrey Shallit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.Words.OverlapFree
public import PaperLib.Combinatorics.Words.TernarySquarefree
import all PaperLib.Combinatorics.Words.TernarySquarefree

/-!
# Overlap-Free Infinite Ternary Concatenations of Squares

This module formalizes Section 5 ("Larger alphabets") of Jeffrey Shallit,
*Ten Squares Force an Overlap* (`arXiv:2605.28570v2`). Whereas every concatenation of ten or more
finite binary squares contains an overlap, over a ternary alphabet (`Fin 3`) there are uncountably
many overlap-free right-infinite words that decompose as infinite concatenations of nonempty finite
squares:

1. **Infinite concatenations of finite squares (`List.IsInfSquareConcat`)**: a right-infinite word
   `z : ℕ → α` is an infinite concatenation `S₀ · S₁ · S₂ · ⋯` of nonempty squares `S n` when every
   partial block concatenation `(S 0) ++ ⋯ ++ (S (m - 1))` matches the corresponding prefix of `z`,
   equivalently (`List.isInfSquareConcat_iff_infSlice`) when each contiguous slice of `z` at the
   cumulative block offset equals `S n`.
2. **The letter-doubling morphism `h(a) = aa` (`List.doubleLettersInf`)**: `doubleLettersInf w`
   maps `w : ℕ → α` injectively to an infinite concatenation of length-`2` squares `[w n, w n]`, and
   Shallit's parity case analysis shows that `doubleLettersInf w` is overlap-free whenever `w` is
   squarefree (`List.IsSquarefreeInf.isOverlapFreeInf_doubleLettersInf`).
3. **Uncountably many ternary witnesses**: combining the Bean–Ehrenfeucht–McNulty theorem
   (`List.not_countable_setOf_isSquarefreeInf_fin_three`) with `List.doubleLettersInf` establishes
   `List.not_countable_ternary_overlapFree_infSquareConcat`, together with the explicit constructive
   example `List.doubleLettersInf List.thueTernaryWord`
   (`List.isOverlapFreeInf_and_isInfSquareConcat_doubleLetters_thueTernaryWord`).

## Main declarations

- `List.IsInfSquareConcat`, `List.isInfSquareConcat_def`, `List.isInfSquareConcat_iff`,
  `List.isInfSquareConcat_iff_infSlice`, `List.IsSquarefreeInf.not_isInfSquareConcat`:
  infinite concatenations of finite squares on right-infinite words `ℕ → α`.
- `List.doubleLettersInf`, `List.doubleLettersInf_def`, `List.doubleLettersInf_two_mul`,
  `List.doubleLettersInf_two_mul_add_one`, `List.infSlice_doubleLettersInf_two_mul_two`,
  `List.doubleLettersInf_injective`, `List.isInfSquareConcat_doubleLettersInf`,
  `List.IsSquarefreeInf.isOverlapFreeInf_doubleLettersInf`:
  the `2`-uniform letter-doubling morphism `h(a) = aa` on right-infinite words and preservation of
  avoidance from squarefreeness to overlap-freeness.
- `List.not_countable_setOf_isSquarefreeInf_fin_three`,
  `List.not_countable_ternary_overlapFree_infSquareConcat`,
  `List.isOverlapFreeInf_and_isInfSquareConcat_doubleLetters_thueTernaryWord`,
  `List.not_isInfSquareConcat_thueTernaryWord`:
  uncountability of overlap-free infinite ternary square concatenations and explicit witnesses.

## Source correspondence

Corresponds to `arxiv3.tex` (`arXiv:2605.28570v2`), Section 5
("Larger alphabets"):
- Section 5 Proposition and proof via Bean–Ehrenfeucht–McNulty and the letter-doubling morphism
  `h(a) = aa` — `IsInfSquareConcat`, `isInfSquareConcat_iff_infSlice`,
  `doubleLettersInf`, `doubleLettersInf_injective`,
  `isInfSquareConcat_doubleLettersInf`,
  `IsSquarefreeInf.isOverlapFreeInf_doubleLettersInf`,
  `not_countable_setOf_isSquarefreeInf_fin_three`,
  `not_countable_ternary_overlapFree_infSquareConcat`,
  `isOverlapFreeInf_and_isInfSquareConcat_doubleLetters_thueTernaryWord`.
-/

@[expose] public section

namespace Papers.arxiv_2605_28570

open List

/-! ### 1. Infinite concatenations of finite squares -/

section InfSquareConcat

variable {α : Type*}

/-- A right-infinite word `z : ℕ → α` is the concatenation of an infinite sequence of finite
squares `S₀ · S₁ · S₂ · ⋯` if there exists `S : ℕ → List α` consisting of nonempty squares such
that every partial block concatenation `(S 0) ++ ⋯ ++ (S (m - 1))` agrees with the corresponding
prefix of `z`. -/
def IsInfSquareConcat (z : ℕ → α) : Prop :=
  ∃ S : ℕ → List α, (∀ n : ℕ, IsWordSquare (S n)) ∧
    ∀ m : ℕ, infPrefix z (∑ j ∈ Finset.range m, (S j).length) =
      ((range m).map S).flatten

/-- Explicit existential definition of `List.IsInfSquareConcat`. -/
theorem isInfSquareConcat_def (z : ℕ → α) :
    IsInfSquareConcat z =
      (∃ S : ℕ → List α, (∀ n : ℕ, IsWordSquare (S n)) ∧
        ∀ m : ℕ, infPrefix z (∑ j ∈ Finset.range m, (S j).length) =
          ((range m).map S).flatten) :=
  rfl

@[simp, grind =]
theorem isInfSquareConcat_iff {z : ℕ → α} :
    IsInfSquareConcat z ↔
      ∃ S : ℕ → List α, (∀ n : ℕ, IsWordSquare (S n)) ∧
        ∀ m : ℕ, infPrefix z (∑ j ∈ Finset.range m, (S j).length) =
          ((range m).map S).flatten :=
  Iff.rfl

/-- Contiguous-slice characterization of `List.IsInfSquareConcat`: `z` is an infinite concatenation
of finite squares if and only if there exists `S : ℕ → List α` consisting of nonempty squares such
that for every `n`, the contiguous slice of `z` starting at `∑ j ∈ Finset.range n, (S j).length`
of length `(S n).length` equals `S n`. -/
theorem isInfSquareConcat_iff_infSlice {z : ℕ → α} :
    IsInfSquareConcat z ↔
      ∃ S : ℕ → List α, (∀ n : ℕ, IsWordSquare (S n)) ∧
        ∀ n : ℕ, infSlice z (∑ j ∈ Finset.range n, (S j).length) (S n).length = S n := by
  rw [isInfSquareConcat_iff]
  refine ⟨fun ⟨S, hsq, hpref⟩ ↦ ⟨S, hsq, fun n ↦ ?_⟩,
    fun ⟨S, hsq, hslice⟩ ↦ ⟨S, hsq, fun m ↦ ?_⟩⟩
  · have hsucc := hpref (n + 1)
    rw [Finset.sum_range_succ, infPrefix_add, hpref n, range_succ, map_append, map_cons, map_nil,
      flatten_append, flatten_cons, flatten_nil, append_nil] at hsucc
    exact append_cancel_left hsucc
  · induction m with
    | zero =>
      rw [Finset.sum_range_zero, infPrefix_zero, range_zero, map_nil, flatten_nil]
    | succ n ih =>
      rw [Finset.sum_range_succ, infPrefix_add, ih, hslice n, range_succ, map_append, map_cons,
        map_nil, flatten_append, flatten_cons, flatten_nil, append_nil]

/-- No squarefree right-infinite word is an infinite concatenation of finite squares. -/
theorem IsSquarefreeInf.not_isInfSquareConcat {z : ℕ → α} (hz : IsSquarefreeInf z) :
    ¬ IsInfSquareConcat z := by
  rw [isInfSquareConcat_iff_infSlice]
  rintro ⟨S, hsq, hslice⟩
  have h0 : infSlice z 0 (S 0).length = S 0 := by
    simpa only [Finset.sum_range_zero] using hslice 0
  exact isSquarefreeInf_iff.mp hz (S 0) (isFactorOfInf_iff.mpr ⟨0, h0⟩) (hsq 0)

end InfSquareConcat

/-! ### 2. The letter-doubling morphism `h(a) = aa` on infinite words -/

section DoubleLettersInf

variable {α : Type*}

/-- The right-infinite word obtained from `w : ℕ → α` by applying the `2`-uniform letter-doubling
morphism `h(a) = aa`, sending index `n` to `w (n / 2)`. -/
def doubleLettersInf (w : ℕ → α) (n : ℕ) : α := w (n / 2)

/-- Explicit formula for `List.doubleLettersInf`. -/
theorem doubleLettersInf_def (w : ℕ → α) (n : ℕ) : doubleLettersInf w n = w (n / 2) := rfl

/-- Evaluating `doubleLettersInf w` at an even index `2 * n` yields `w n`. -/
@[simp, grind =]
theorem doubleLettersInf_two_mul (w : ℕ → α) (n : ℕ) : doubleLettersInf w (2 * n) = w n := by
  have hdiv : 2 * n / 2 = n := by omega
  rw [doubleLettersInf_def, hdiv]

/-- Evaluating `doubleLettersInf w` at an odd index `2 * n + 1` yields `w n`. -/
@[simp, grind =]
theorem doubleLettersInf_two_mul_add_one (w : ℕ → α) (n : ℕ) :
    doubleLettersInf w (2 * n + 1) = w n := by
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [doubleLettersInf_def, hdiv]

/-- The `n`-th aligned `2`-letter slice of `doubleLettersInf w` is `[w n, w n]`. -/
theorem infSlice_doubleLettersInf_two_mul_two (w : ℕ → α) (n : ℕ) :
    infSlice (doubleLettersInf w) (2 * n) 2 = [w n, w n] := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, infSlice_succ, infSlice_one,
    doubleLettersInf_two_mul, doubleLettersInf_two_mul_add_one, singleton_append]

/-- The letter-doubling map `doubleLettersInf` on right-infinite words is injective. -/
theorem doubleLettersInf_injective : Function.Injective (doubleLettersInf (α := α)) := by
  intro w₁ w₂ h
  funext n
  have hn := congrFun h (2 * n)
  simpa only [doubleLettersInf_two_mul] using hn

/-- Every letter-doubled infinite word `doubleLettersInf w` is an infinite concatenation of finite
squares `[w n, w n]`. -/
theorem isInfSquareConcat_doubleLettersInf (w : ℕ → α) :
    IsInfSquareConcat (doubleLettersInf w) := by
  rw [isInfSquareConcat_iff_infSlice]
  refine ⟨fun n ↦ [w n, w n], fun n ↦ isWordSquare_iff.mpr ⟨[w n], cons_ne_nil _ _, rfl⟩,
    fun n ↦ ?_⟩
  have hsum : (∑ j ∈ Finset.range n, ([w j, w j] : List α).length) = 2 * n := by
    simp only [length_cons, length_nil, Nat.zero_add, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    omega
  rw [hsum]
  exact infSlice_doubleLettersInf_two_mul_two w n

private lemma not_square_of_isSquarefreeInf {w : ℕ → α} (hw : IsSquarefreeInf w)
    {m : ℕ} (hm : 0 < m) (i : ℕ) :
    ¬ ∀ j < m, w (i + j) = w (i + m + j) :=
  forall_not_isFactorOfInf_append_self_iff.mp
    (isSquarefreeInf_iff_forall_not_isFactorOfInf_append_self.mp hw) hm i

private lemma ne_succ_of_isSquarefreeInf {w : ℕ → α} (hw : IsSquarefreeInf w) (q : ℕ) :
    w q ≠ w (q + 1) := by
  intro heq
  refine not_square_of_isSquarefreeInf hw Nat.one_pos q fun j hj ↦ ?_
  obtain rfl : j = 0 := by omega
  simpa only [Nat.add_zero] using heq

private lemma not_three_consec_doubleLettersInf {w : ℕ → α} (hw : IsSquarefreeInf w) (i : ℕ)
    (h01 : doubleLettersInf w i = doubleLettersInf w (i + 1))
    (h12 : doubleLettersInf w (i + 1) = doubleLettersInf w (i + 2)) : False := by
  rcases Nat.mod_two_eq_zero_or_one i with heven | hodd
  · set q := i / 2
    have hi : i = 2 * q := by omega
    have h0 : doubleLettersInf w i = w q := by
      rw [hi, doubleLettersInf_two_mul]
    have h2 : doubleLettersInf w (i + 2) = w (q + 1) := by
      simpa only [show i + 2 = 2 * (q + 1) by omega] using doubleLettersInf_two_mul w (q + 1)
    exact ne_succ_of_isSquarefreeInf hw q (h0.symm.trans ((h01.trans h12).trans h2))
  · set q := i / 2
    have hi : i = 2 * q + 1 := by omega
    have h0 : doubleLettersInf w i = w q := by
      rw [hi, doubleLettersInf_two_mul_add_one]
    have h1 : doubleLettersInf w (i + 1) = w (q + 1) := by
      simpa only [show i + 1 = 2 * (q + 1) by omega] using doubleLettersInf_two_mul w (q + 1)
    exact ne_succ_of_isSquarefreeInf hw q (h0.symm.trans (h01.trans h1))

/-- If a right-infinite word `w : ℕ → α` is squarefree, then its letter-doubled image
`doubleLettersInf w` is overlap-free. -/
theorem IsSquarefreeInf.isOverlapFreeInf_doubleLettersInf {w : ℕ → α} (hw : IsSquarefreeInf w) :
    IsOverlapFreeInf (doubleLettersInf w) := by
  rw [isOverlapFreeInf_iff]
  intro u hfac hov
  obtain ⟨s, hs⟩ := isFactorOfInf_iff.mp hfac
  rcases isWordOverlap_iff_take_eq_drop.mp hov with ⟨h3, hmod, htd⟩
  set L := u.length / 2
  have hu_len : u.length = 2 * L + 1 := by omega
  have hL : 1 ≤ L := by omega
  have hslice_eq :
      infSlice (doubleLettersInf w) s (L + 1) =
        infSlice (doubleLettersInf w) (s + L) (L + 1) := by
    have htd' := htd
    rw [show (u.length + 1) / 2 = L + 1 by omega, ← hs, hu_len, infSlice_take, infSlice_drop,
      Nat.min_eq_left (by omega), show 2 * L + 1 - L = L + 1 by omega] at htd'
    exact htd'
  have heq : ∀ j ≤ L, doubleLettersInf w (s + j) = doubleLettersInf w (s + L + j) := by
    intro j hj
    have hj_lt : j < L + 1 := by omega
    have hget := congrArg (·[j]?) hslice_eq
    simpa only [getElem?_infSlice, hj_lt, ↓reduceIte, Option.some.injEq] using hget
  rcases Nat.mod_two_eq_zero_or_one L with hLeven | hLodd
  · set k := L / 2
    have hL2k : L = 2 * k := by omega
    have hk : 0 < k := by omega
    rcases Nat.mod_two_eq_zero_or_one s with hseven | hsodd
    · set p := s / 2
      refine not_square_of_isSquarefreeInf hw hk p fun r hr ↦ ?_
      have hstep := heq (2 * r) (by omega)
      have hidx₁ : s + 2 * r = 2 * (p + r) := by omega
      have hidx₂ : s + L + 2 * r = 2 * (p + k + r) := by omega
      rwa [hidx₁, hidx₂, doubleLettersInf_two_mul, doubleLettersInf_two_mul] at hstep
    · set p := s / 2
      refine not_square_of_isSquarefreeInf hw hk (p + 1) fun r hr ↦ ?_
      have hstep := heq (2 * r + 1) (by omega)
      have hidx₁ : s + (2 * r + 1) = 2 * (p + 1 + r) := by omega
      have hidx₂ : s + L + (2 * r + 1) = 2 * (p + 1 + k + r) := by omega
      rwa [hidx₁, hidx₂, doubleLettersInf_two_mul, doubleLettersInf_two_mul] at hstep
  · set k := L / 2
    have hL2k : L = 2 * k + 1 := by omega
    rcases Nat.mod_two_eq_zero_or_one s with hseven | hsodd
    · set p := s / 2
      have hs2p : s = 2 * p := by omega
      have hm01 : doubleLettersInf w (2 * (p + k)) = doubleLettersInf w (2 * (p + k) + 1) := by
        rw [doubleLettersInf_two_mul, doubleLettersInf_two_mul_add_one]
      have hs01 : doubleLettersInf w s = doubleLettersInf w (s + 1) := by
        rw [hs2p, doubleLettersInf_two_mul, doubleLettersInf_two_mul_add_one]
      have heq0 : doubleLettersInf w s = doubleLettersInf w (2 * (p + k) + 1) := by
        simpa only [Nat.add_zero, show s + L = 2 * (p + k) + 1 by omega] using heq 0 (by omega)
      have heq1 : doubleLettersInf w (s + 1) = doubleLettersInf w (2 * (p + k) + 2) := by
        simpa only [show s + L + 1 = 2 * (p + k) + 2 by omega] using heq 1 hL
      exact not_three_consec_doubleLettersInf hw (2 * (p + k)) hm01
        (heq0.symm.trans (hs01.trans heq1))
    · set p := s / 2
      have hs2p : s = 2 * p + 1 := by omega
      have hm01 : doubleLettersInf w (2 * p) = doubleLettersInf w (2 * p + 1) := by
        rw [doubleLettersInf_two_mul, doubleLettersInf_two_mul_add_one]
      have hsL_pair : doubleLettersInf w (s + L) = doubleLettersInf w (s + L + 1) := by
        have hidx₁ : s + L = 2 * (p + k + 1) := by omega
        rw [hidx₁, doubleLettersInf_two_mul, doubleLettersInf_two_mul_add_one]
      have heq0 : doubleLettersInf w (2 * p + 1) = doubleLettersInf w (s + L) := by
        simpa only [Nat.add_zero, hs2p] using heq 0 (by omega)
      have heq1 : doubleLettersInf w (2 * p + 2) = doubleLettersInf w (s + L + 1) := by
        simpa only [show s + 1 = 2 * p + 2 by omega] using heq 1 hL
      exact not_three_consec_doubleLettersInf hw (2 * p) hm01
        (heq0.trans (hsL_pair.trans heq1.symm))

end DoubleLettersInf

/-! ### 3. Uncountably many overlap-free infinite ternary concatenations of squares -/

section TernarySquareConcat

/-- **Bean–Ehrenfeucht–McNulty theorem (`IsSquarefreeInf` form)**: the set of squarefree
right-infinite words over `Fin 3` is uncountable. -/
theorem not_countable_setOf_isSquarefreeInf_fin_three :
    ¬ ({w : ℕ → Fin 3 | IsSquarefreeInf w}).Countable := by
  have heq :
      {w : ℕ → Fin 3 | IsSquarefreeInf w} =
        {w : ℕ → Fin 3 | ∀ u : List (Fin 3), u ≠ [] → ¬ IsFactorOfInf (u ++ u) w} :=
    Set.ext fun _ ↦ isSquarefreeInf_iff_forall_not_isFactorOfInf_append_self
  rw [heq]
  exact not_countable_ternary_squarefree_factors

/-- Over a ternary alphabet (`Fin 3`), there are uncountably many overlap-free right-infinite words
that are infinite concatenations of nonempty finite squares. -/
theorem not_countable_ternary_overlapFree_infSquareConcat :
    ¬ ({z : ℕ → Fin 3 | IsOverlapFreeInf z ∧ IsInfSquareConcat z}).Countable := by
  classical
  intro hcount
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.mp hcount
  refine not_countable_setOf_isSquarefreeInf_fin_three (Set.countable_iff_exists_injOn.mpr
    ⟨fun w ↦ f (doubleLettersInf w), fun w₁ hw₁ w₂ hw₂ hfw ↦ ?_⟩)
  have hz₁ : doubleLettersInf w₁ ∈ {z : ℕ → Fin 3 | IsOverlapFreeInf z ∧ IsInfSquareConcat z} :=
    ⟨IsSquarefreeInf.isOverlapFreeInf_doubleLettersInf hw₁, isInfSquareConcat_doubleLettersInf w₁⟩
  have hz₂ : doubleLettersInf w₂ ∈ {z : ℕ → Fin 3 | IsOverlapFreeInf z ∧ IsInfSquareConcat z} :=
    ⟨IsSquarefreeInf.isOverlapFreeInf_doubleLettersInf hw₂, isInfSquareConcat_doubleLettersInf w₂⟩
  exact doubleLettersInf_injective (hf hz₁ hz₂ hfw)

/-- Doubling Thue's infinite ternary squarefree word yields an explicit overlap-free infinite
ternary word that is an infinite concatenation of finite squares. -/
theorem isOverlapFreeInf_and_isInfSquareConcat_doubleLetters_thueTernaryWord :
    IsOverlapFreeInf (doubleLettersInf thueTernaryWord) ∧
      IsInfSquareConcat (doubleLettersInf thueTernaryWord) := by
  have hw : IsSquarefreeInf thueTernaryWord :=
    isSquarefreeInf_iff_forall_not_isFactorOfInf_append_self.mpr fun _ hu ↦
      not_isFactorOfInf_append_self_thueTernaryWord hu
  exact ⟨IsSquarefreeInf.isOverlapFreeInf_doubleLettersInf hw,
    isInfSquareConcat_doubleLettersInf thueTernaryWord⟩

/-- Thue's infinite ternary squarefree word is not an infinite concatenation of finite squares
(demonstrating non-tautology of `IsInfSquareConcat` on overlap-free ternary infinite words). -/
theorem not_isInfSquareConcat_thueTernaryWord : ¬ IsInfSquareConcat thueTernaryWord := by
  have hw : IsSquarefreeInf thueTernaryWord :=
    isSquarefreeInf_iff_forall_not_isFactorOfInf_append_self.mpr fun _ hu ↦
      not_isFactorOfInf_append_self_thueTernaryWord hu
  exact IsSquarefreeInf.not_isInfSquareConcat hw

end TernarySquareConcat

end Papers.arxiv_2605_28570
