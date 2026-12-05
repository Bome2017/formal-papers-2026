module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Paul Huber, Guillaume
   Lagarde, Akka Zemmari, "The k-bit Sensitivity of LZ77", arXiv:2602.19649,
   https://arxiv.org/abs/2602.19649. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.LempelZiv.LZ77
public import CslibFrontier.Algorithms.Lean.LempelZiv.LZ78
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Preliminaries: Words, Hamming Balls, Non-Overlapping LZ77 Parsing, and Alignment Parameters

This module formalizes Section 2 (`\label{sec:preliminaries}`, `main.tex:352-521`) of
Gabriel Bathie, Paul Huber, Guillaume Lagarde, and Akka Zemmari,
*"The k-bit Sensitivity of LZ77"* (`arXiv:2602.19649`):

- Contiguous subwords (`subword`) and factor (`List.IsInfix`) relations on words `List α`.
- Word Hamming distance (`wordHammingDist`), bridged to Mathlib's `hammingDist`, and Hamming balls
  `hammingBall w k` ($B(w, k)$).
- Non-overlapping greedy Lempel–Ziv 77 factorization (`lz77Parse`) and phrase count
  `lz77Complexity` ($C_{\mathrm{LZ77}}(w)$), greedy optimality
  (`lz77Complexity_le_of_isLZ77History`), uniqueness of exhaustive parses
  (`lz77Parse_eq_of_isLZ77Exhaustive`), comparison with self-referencing
  `Cslib.Algorithms.Lean.LempelZiv.LZ77` and `LZ78`, and parse additivity across disjoint alphabets
  (`lz77Parse_append_of_disjoint`).
- Phrase endpoints (`phraseStart`, `phraseEnd`), phrase-start counts in intervals
  (`phraseStartsIn`), and alignment parameters `p2`, `p3` (`main.tex:510-515`) together with
  `p2AtLeast`, `p3AtLeast` (`main.tex:189`).
-/

public section

namespace Papers.arxiv_2602_19649

/-! ## Subwords and factors -/

section Subwords

variable {α : Type*}

/-- Half-open contiguous subword `w[a .. b-1]` of `w : List α`, defined as `(w.take b).drop a`.
An inclusive 0-indexed slice `w[l : r]` (`l ≤ r`) corresponds to `subword w l (r + 1)`. -/
@[expose] def subword (w : List α) (a b : ℕ) : List α :=
  (w.take b).drop a

@[simp] theorem subword_self (w : List α) (a : ℕ) : subword w a a = [] := by
  simp [subword]

/-- When `b ≤ a`, the half-open subword `subword w a b` is empty. -/
theorem subword_of_ge {w : List α} {a b : ℕ} (h : b ≤ a) : subword w a b = [] := by
  rw [subword, List.drop_eq_nil_of_le]
  exact (List.length_take_le b w).trans h

@[simp] theorem subword_zero (w : List α) (b : ℕ) : subword w 0 b = w.take b := by
  simp [subword]

theorem subword_zero_length (w : List α) : subword w 0 w.length = w := by
  simp [subword]

/-- Taking a prefix `w.take L` does not change `subword w a b` when `b ≤ L`. -/
theorem subword_take_eq {w : List α} {L a b : ℕ} (hb : b ≤ L) :
    subword (w.take L) a b = subword w a b := by
  unfold subword
  rw [List.take_take, Nat.min_eq_left hb]

/-- Appending a suffix `v` does not change `subword u a b` when `b ≤ u.length`. -/
theorem subword_append_left_eq {u v : List α} {a b : ℕ} (hb : b ≤ u.length) :
    subword (u ++ v) a b = subword u a b := by
  unfold subword
  rw [List.take_append_of_le_length hb]

/-- Taking a prefix of a subword shifts its right endpoint. -/
theorem subword_subword_zero {w : List α} {a b len : ℕ} (h : a + len ≤ b) :
    subword (subword w a b) 0 len = subword w a (a + len) := by
  unfold subword
  simp only [List.drop_zero, List.take_drop, List.take_take]
  congr 2
  omega

/-- Monotonicity of `subword` in its right endpoint under prefix order. -/
theorem subword_prefix_subword {w : List α} {a b c : ℕ} (hbc : b ≤ c) :
    subword w a b <+: subword w a c := by
  by_cases hab : b ≤ a
  · rw [subword_of_ge hab]
    exact List.nil_prefix
  · have h1 : subword w a b = (w.drop a).take (b - a) := by
      unfold subword
      rw [List.take_drop, Nat.add_sub_of_le (by omega : a ≤ b)]
    have h2 : subword w a c = (w.drop a).take (c - a) := by
      unfold subword
      rw [List.take_drop, Nat.add_sub_of_le (by omega : a ≤ c)]
    rw [h1, h2]
    exact List.take_prefix_take_left (by omega)

/-- Length of `subword w a b` when `b ≤ w.length`. -/
theorem length_subword {w : List α} {a b : ℕ} (hb : b ≤ w.length) :
    (subword w a b).length = b - a := by
  simp [subword, Nat.min_eq_left hb]

/-- Adjacent half-open subwords concatenate: `w[a..b) ++ w[b..c) = w[a..c)` for `a ≤ b ≤ c`. -/
theorem subword_append_subword {w : List α} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    subword w a b ++ subword w b c = subword w a c := by
  unfold subword
  have h1 : (w.take b).drop a = ((w.take c).drop a).take (b - a) := by
    rw [List.take_drop, Nat.add_sub_cancel' hab, List.take_take, Nat.min_eq_left hbc]
  have h2 : (w.take c).drop b = ((w.take c).drop a).drop (b - a) := by
    rw [List.drop_drop, Nat.add_sub_cancel' hab]
  rw [h1, h2, List.take_append_drop]

/-- Nested index intervals induce the contiguous factor (`<:+:`) relation on subwords. -/
theorem subword_isInfix_subword {w : List α} {a b c d : ℕ} (hca : c ≤ a) (hbd : b ≤ d) :
    subword w a b <:+: subword w c d := by
  by_cases hab : a ≤ b
  · refine ⟨subword w c a, subword w b d, ?_⟩
    rw [subword_append_subword hca hab, subword_append_subword (hca.trans hab) hbd]
  · rw [subword_of_ge (Nat.le_of_not_ge hab)]
    exact List.nil_infix

/-- Every subword of `w` is a contiguous factor of `w`. -/
theorem subword_isInfix (w : List α) (a b : ℕ) : subword w a b <:+: w :=
  ((List.drop_suffix a (w.take b)).isInfix).trans (List.take_prefix b w).isInfix

/-- Every contiguous factor `u <:+: w` is realized as `subword w a b` for `a ≤ b ≤ w.length`. -/
theorem exists_subword_of_isInfix {u w : List α} (h : u <:+: w) :
    ∃ a b, a ≤ b ∧ b ≤ w.length ∧ subword w a b = u := by
  obtain ⟨s, t, rfl⟩ := h
  refine ⟨s.length, s.length + u.length, Nat.le_add_right _ _, ?_, ?_⟩
  · simp [List.length_append]
  · simp [subword, List.take_append]

/-- Indexing into `subword w a b` shifts indices by `a`. -/
theorem getElem_subword {w : List α} {a b i : ℕ} (hb : b ≤ w.length)
    (hi : i < (subword w a b).length) :
    (subword w a b)[i] = w[a + i]'(by rw [length_subword hb] at hi; omega) := by
  simp [subword]

/-- Extending the right endpoint of a subword by `1` appends `w[b]`. -/
theorem subword_cons_right {w : List α} {a b : ℕ} (hab : a ≤ b) (hb : b < w.length) :
    subword w a (b + 1) = subword w a b ++ [w[b]] := by
  rw [← subword_append_subword hab (Nat.le_succ b)]
  congr 1
  apply List.ext_getElem
  · rw [length_subword hb, List.length_singleton]
    omega
  · intro i h1 h2
    rw [List.length_singleton] at h2
    obtain rfl : i = 0 := by omega
    rw [getElem_subword hb h1]
    simp

/-- Dropping the last character of a nonempty `subword w a b` gives `subword w a (b - 1)`. -/
theorem dropLast_subword {w : List α} {a b : ℕ} (hab : a < b) (hb : b ≤ w.length) :
    (subword w a b).dropLast = subword w a (b - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  have ham : a ≤ m := by omega
  have hm : m < w.length := by omega
  rw [subword_cons_right ham hm, List.dropLast_concat]
  simp

/-- Two equal-length words agreeing on `[a, b)` have identical `subword · a b`. -/
theorem subword_eq_of_forall_getElem {w w' : List α} (hlen : w'.length = w.length)
    {a b : ℕ} (hb : b ≤ w.length)
    (heq : ∀ i (hi : i < w.length), a ≤ i → i < b → w'[i]'(hlen ▸ hi) = w[i]) :
    subword w' a b = subword w a b := by
  have hb' : b ≤ w'.length := hlen ▸ hb
  apply List.ext_getElem
  · rw [length_subword hb', length_subword hb]
  · intro i hi' hi
    rw [getElem_subword hb' hi', getElem_subword hb hi]
    rw [length_subword hb] at hi
    exact heq (a + i) (by omega) (by omega) (by omega)

end Subwords

/-! ## Word Hamming distance and Hamming balls -/

section Hamming

variable {α : Type*} [DecidableEq α]

/-- Set of 0-indexed positions `< min w.length w'.length` where `w` and `w'` differ. -/
@[expose] def mismatchPositions (w w' : List α) : Finset ℕ :=
  (Finset.range (min w.length w'.length)).filter (fun i ↦ w[i]? ≠ w'[i]?)

/-- Word Hamming distance $\Delta(w, w') = |\{i : w_i \neq w'_i\}|$ (`main.tex:368-371`). -/
@[expose] def wordHammingDist (w w' : List α) : ℕ :=
  (mismatchPositions w w').card

/-- Word Hamming distance equals the cardinality of `mismatchPositions`. -/
theorem wordHammingDist_eq_card_mismatchPositions (w w' : List α) :
    wordHammingDist w w' = (mismatchPositions w w').card := rfl

/-- Membership characterization of `mismatchPositions` via `getElem?`. -/
theorem mem_mismatchPositions_iff_getElem? {w w' : List α} {i : ℕ} :
    i ∈ mismatchPositions w w' ↔ i < min w.length w'.length ∧ w[i]? ≠ w'[i]? := by
  simp [mismatchPositions]

/-- The Hamming ball $B(w, k) = \{w' \in \Sigma^{|w|} : \Delta(w, w') \le k\}$
(`main.tex:375-379`). -/
@[expose] def hammingBall (w : List α) (k : ℕ) : Set (List α) :=
  { w' | w'.length = w.length ∧ wordHammingDist w w' ≤ k }

/-- Membership in `mismatchPositions w w'` for equal-length words. -/
theorem mem_mismatchPositions_iff {w w' : List α} (hlen : w'.length = w.length) {i : ℕ} :
    i ∈ mismatchPositions w w' ↔ ∃ hi : i < w.length, w[i] ≠ w'[i]'(hlen ▸ hi) := by
  simp only [mismatchPositions, hlen, min_self, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, hne⟩
    refine ⟨hi, ?_⟩
    rwa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi), ne_eq,
      Option.some.injEq] at hne
  · rintro ⟨hi, hne⟩
    refine ⟨hi, ?_⟩
    rwa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi), ne_eq,
      Option.some.injEq]

/-- Equivalence between `wordHammingDist` on equal-length lists and Mathlib's `hammingDist`. -/
theorem wordHammingDist_eq_hammingDist {w w' : List α} (hlen : w'.length = w.length) :
    wordHammingDist w w' =
      hammingDist (fun i : Fin w.length ↦ w[i])
        (fun i : Fin w.length ↦ w'[i.1]'(by omega)) := by
  unfold wordHammingDist hammingDist
  apply Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).1 |> Finset.mem_range.mp |>
    fun h ↦ lt_of_lt_of_le h (min_le_left _ _)⟩)
  · intro i hi
    obtain ⟨hlt, hne⟩ := (mem_mismatchPositions_iff hlen).mp hi
    simp [hne]
  · intro i₁ _ i₂ _ h
    exact Fin.ext_iff.mp h
  · intro ⟨i, hi⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact ⟨i, (mem_mismatchPositions_iff hlen).mpr ⟨hi, hmem⟩, rfl⟩

@[simp] theorem mismatchPositions_self (w : List α) : mismatchPositions w w = ∅ := by
  ext i
  simp [mismatchPositions]

@[simp] theorem wordHammingDist_self (w : List α) : wordHammingDist w w = 0 := by
  simp [wordHammingDist]

/-- Symmetry of `mismatchPositions`. -/
theorem mismatchPositions_comm (w w' : List α) :
    mismatchPositions w w' = mismatchPositions w' w := by
  ext i
  simp [mismatchPositions, min_comm, ne_comm]

/-- Symmetry of `wordHammingDist`. -/
theorem wordHammingDist_comm (w w' : List α) :
    wordHammingDist w w' = wordHammingDist w' w := by
  rw [wordHammingDist, wordHammingDist, mismatchPositions_comm]

/-- Characterization of membership in `hammingBall w k`. -/
theorem mem_hammingBall_iff {w w' : List α} {k : ℕ} :
    w' ∈ hammingBall w k ↔ w'.length = w.length ∧ wordHammingDist w w' ≤ k :=
  Iff.rfl

/-- Every word belongs to its own Hamming ball of any radius `k`. -/
theorem self_mem_hammingBall (w : List α) (k : ℕ) : w ∈ hammingBall w k :=
  ⟨rfl, by simp⟩

/-- Monotonicity of `hammingBall` in the radius `k`. -/
theorem hammingBall_mono {w : List α} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    hammingBall w k₁ ⊆ hammingBall w k₂ :=
  fun _ ⟨hlen, hd⟩ ↦ ⟨hlen, hd.trans hk⟩

/-- Equal-length words have zero Hamming distance iff they are equal. -/
theorem wordHammingDist_eq_zero_iff {w w' : List α} (hlen : w'.length = w.length) :
    wordHammingDist w w' = 0 ↔ w = w' := by
  rw [wordHammingDist, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    apply List.ext_getElem hlen.symm
    intro i hi hi'
    by_contra hne
    exact h i ((mem_mismatchPositions_iff hlen).mpr ⟨hi, hne⟩)
  · rintro rfl i hi
    simp at hi

/-- A subword `[a, b)` disjoint from `mismatchPositions w w'` is identical in `w'` and `w`. -/
theorem subword_eq_of_disjoint_mismatchPositions {w w' : List α} (hlen : w'.length = w.length)
    {a b : ℕ} (hb : b ≤ w.length)
    (hdisj : ∀ i ∈ mismatchPositions w w', i < a ∨ b ≤ i) :
    subword w' a b = subword w a b := by
  refine subword_eq_of_forall_getElem hlen hb fun i hi ha hbi ↦ ?_
  by_contra hne
  have hmem : i ∈ mismatchPositions w w' :=
    (mem_mismatchPositions_iff hlen).mpr ⟨hi, Ne.symm hne⟩
  rcases hdisj i hmem with hlt | hge <;> omega

/-- Additivity of `wordHammingDist` under concatenation of equal-length word pairs. -/
theorem wordHammingDist_append {u u' v v' : List α}
    (hu : u'.length = u.length) (hv : v'.length = v.length) :
    wordHammingDist (u ++ v) (u' ++ v') = wordHammingDist u u' + wordHammingDist v v' := by
  have htot : (u' ++ v').length = (u ++ v).length := by simp [hu, hv]
  unfold wordHammingDist
  have hsplit : mismatchPositions (u ++ v) (u' ++ v') =
      mismatchPositions u u' ∪ (mismatchPositions v v').image (fun j ↦ u.length + j) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_image]
    rw [mem_mismatchPositions_iff htot]
    by_cases hi : i < u.length
    · constructor
      · rintro ⟨_, hne⟩
        left
        rw [List.getElem_append_left hi, List.getElem_append_left (hu ▸ hi)] at hne
        exact (mem_mismatchPositions_iff hu).mpr ⟨hi, hne⟩
      · rintro (hmem | ⟨j, _, rfl⟩)
        · obtain ⟨_, hne⟩ := (mem_mismatchPositions_iff hu).mp hmem
          refine ⟨by simp; omega, ?_⟩
          rwa [List.getElem_append_left hi, List.getElem_append_left (hu ▸ hi)]
        · omega
    · constructor
      · rintro ⟨hlt, hne⟩
        right
        have hlt' : i < u.length + v.length := by simpa [List.length_append] using hlt
        have hj : i - u.length < v.length := by omega
        refine ⟨i - u.length, ?_, by omega⟩
        rw [mem_mismatchPositions_iff hv]
        refine ⟨hj, ?_⟩
        have h1 : (u ++ v)[i]'hlt = v[i - u.length] := List.getElem_append_right (by omega)
        have h2 : (u' ++ v')[i]'(htot ▸ hlt) = v'[i - u.length]'(hv ▸ hj) := by
          rw [List.getElem_append_right (by omega)]
          congr 1
          omega
        rwa [h1, h2] at hne
      · rintro (hmem | ⟨j, hmem, rfl⟩)
        · obtain ⟨hlt, _⟩ := (mem_mismatchPositions_iff hu).mp hmem
          omega
        · obtain ⟨hj, hne⟩ := (mem_mismatchPositions_iff hv).mp hmem
          have hidx : u.length + j < (u ++ v).length := by simp [List.length_append, hj]
          refine ⟨hidx, ?_⟩
          have h1 : (u ++ v)[u.length + j]'hidx = v[j] := by
            rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simp
          have h2 : (u' ++ v')[u.length + j]'(htot ▸ hidx) = v'[j]'(hv ▸ hj) := by
            rw [List.getElem_append_right (by omega)]
            congr 1
            omega
          rwa [h1, h2]
  rw [hsplit, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ Nat.add_left_cancel h)]
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  obtain ⟨hlt, _⟩ := (mem_mismatchPositions_iff hu).mp hi₁
  simp only [Finset.mem_image] at hi₂
  obtain ⟨j, _, rfl⟩ := hi₂
  omega

end Hamming

/-! ## Non-overlapping LZ77 factorization -/

section LZ77

variable {α : Type*}

/-- A *non-overlapping LZ77 history* of `h ++ ws.flatten` starting from parsed prefix `h`:
each phrase `u` is nonempty and `u.dropLast` occurs as a contiguous factor (`<:+:`) entirely
within `h` (`main.tex:382-395, 406-408`). -/
def IsLZ77History : List α → List (List α) → Prop
  | _, [] => True
  | h, u :: ws => u ≠ [] ∧ u.dropLast <:+: h ∧ IsLZ77History (h ++ u) ws

@[simp] theorem isLZ77History_nil (h : List α) : IsLZ77History h [] := trivial

@[simp] theorem isLZ77History_cons (h u : List α) (ws : List (List α)) :
    IsLZ77History h (u :: ws) ↔
      u ≠ [] ∧ u.dropLast <:+: h ∧ IsLZ77History (h ++ u) ws :=
  Iff.rfl

/-- A non-overlapping LZ77 history is *exhaustive* (greedy) if no non-final phrase already occurs
as a contiguous factor of the parsed prefix `h` (`main.tex:388-393`). -/
def IsLZ77Exhaustive : List α → List (List α) → Prop
  | _, [] => True
  | h, u :: ws => (ws ≠ [] → ¬ (u <:+: h)) ∧ IsLZ77Exhaustive (h ++ u) ws

@[simp] theorem isLZ77Exhaustive_nil (h : List α) : IsLZ77Exhaustive h [] := trivial

@[simp] theorem isLZ77Exhaustive_cons (h u : List α) (ws : List (List α)) :
    IsLZ77Exhaustive h (u :: ws) ↔
      (ws ≠ [] → ¬ (u <:+: h)) ∧ IsLZ77Exhaustive (h ++ u) ws :=
  Iff.rfl

/-- Every phrase in a valid `IsLZ77History` is nonempty. -/
theorem ne_nil_of_isLZ77History :
    ∀ {h : List α} {ws : List (List α)}, IsLZ77History h ws → ∀ u ∈ ws, u ≠ []
  | _, [], _, _, hu => nomatch hu
  | _, _ :: _, ⟨hne, _, hws⟩, _, hu =>
    (List.mem_cons.mp hu).elim (· ▸ hne) (ne_nil_of_isLZ77History hws _)

/-- Splitting `IsLZ77History` across concatenated phrase lists. -/
theorem isLZ77History_append :
    ∀ (h : List α) (ws₁ ws₂ : List (List α)),
      IsLZ77History h (ws₁ ++ ws₂) ↔
        IsLZ77History h ws₁ ∧ IsLZ77History (h ++ ws₁.flatten) ws₂
  | h, [], ws₂ => by simp
  | h, u :: ws₁, ws₂ => by
    simp only [List.cons_append, isLZ77History_cons, isLZ77History_append (h ++ u) ws₁ ws₂,
      List.flatten_cons, List.append_assoc]
    tauto

/-- Every non-overlapping LZ77 history is a valid self-referencing LZ77 history in
`Cslib.Algorithms.Lean.LempelZiv.LZ77` whenever the window covers the full word. -/
theorem isHistory_cslib_of_isLZ77History {W : ℕ} :
    ∀ {h : List α} {ws : List (List α)},
      IsLZ77History h ws → (h ++ ws.flatten).length ≤ W →
        Cslib.Algorithms.Lean.LempelZiv.LZ77.IsHistory W h ws
  | h, [], _, _ => Cslib.Algorithms.Lean.LempelZiv.LZ77.isHistory_nil W h
  | h, u :: ws, ⟨hne, hinf, hws⟩, hW => by
    rw [Cslib.Algorithms.Lean.LempelZiv.LZ77.isHistory_cons]
    have hhW : h.length ≤ W := by
      simp only [List.flatten_cons, List.length_append] at hW
      omega
    refine ⟨hne, Cslib.Algorithms.Lean.LempelZiv.LZ77.reproducible_of_infix hhW hinf,
      isHistory_cslib_of_isLZ77History hws ?_⟩
    rwa [List.append_assoc, ← List.flatten_cons]

private theorem isLZ77History_of_isTreeStructured :
    ∀ (dict : List (List α)) (h : List α) (ws : List (List α)),
      Cslib.Algorithms.Lean.LempelZiv.LZ78.IsTreeStructured dict ws →
      (∀ q ∈ dict, q <:+: h) → IsLZ77History h ws
  | _, _, [], _, _ => trivial
  | dict, h, w :: ws, ht, hdict => by
    rw [Cslib.Algorithms.Lean.LempelZiv.LZ78.isTreeStructured_cons] at ht
    obtain ⟨⟨q, hq, a, rfl⟩, ht⟩ := ht
    rw [isLZ77History_cons]
    refine ⟨by simp, ?_, isLZ77History_of_isTreeStructured (dict ++ [q ++ [a]])
      (h ++ (q ++ [a])) ws ht fun p hp ↦ ?_⟩
    · rw [List.dropLast_concat]
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.nil_infix
      · exact hdict q hq
    · rcases List.mem_append.mp hp with hp | hp
      · exact (hdict p hp).trans (List.prefix_append h _).isInfix
      · rw [List.mem_singleton.mp hp]
        exact (List.suffix_append _ _).isInfix

private theorem isLZ77History_mono_infix :
    ∀ {h₁ h₂ : List α} {ws : List (List α)},
      h₁ <:+ h₂ → IsLZ77History h₁ ws → IsLZ77History h₂ ws
  | _, _, [], _, _ => trivial
  | _, _, u :: _, ⟨p, rfl⟩, ⟨hne, hinf, hws⟩ =>
    ⟨hne, hinf.trans (List.suffix_append p _).isInfix,
      isLZ77History_mono_infix ⟨p, (List.append_assoc p _ u).symm⟩ hws⟩

private theorem not_isInfix_append_of_disjoint {u h q : List α} (hq : q ≠ [])
    (hdisj : ∀ a ∈ q, a ∉ u) (hnot : ¬ (q <:+: h)) :
    ¬ (q <:+: u ++ h) := by
  rintro ⟨s, t, heq⟩
  obtain ⟨c, q', rfl⟩ := List.exists_cons_of_ne_nil hq
  have hc_not_u : c ∉ u := hdisj c List.mem_cons_self
  by_cases hs : s.length < u.length
  · have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_cons] at hlen
    have hidx : s.length < (u ++ h).length := by simp [List.length_append]; omega
    have hidx_l : s.length < (s ++ (c :: q') ++ t).length := heq ▸ hidx
    have hmem : (u ++ h)[s.length]'hidx = c := by
      have hlhs : (s ++ (c :: q') ++ t)[s.length]'hidx_l = c := by
        have hassoc : s ++ (c :: q') ++ t = s ++ ((c :: q') ++ t) := List.append_assoc _ _ _
        have hidx_r : s.length < (s ++ ((c :: q') ++ t)).length := hassoc ▸ hidx_l
        have hget : (s ++ ((c :: q') ++ t))[s.length]'hidx_r = ((c :: q') ++ t)[0]'(by simp) := by
          rw [List.getElem_append_right le_rfl]
          simp
        have hcongr : (s ++ (c :: q') ++ t)[s.length]'hidx_l =
            (s ++ ((c :: q') ++ t))[s.length]'hidx_r := by
          congr 1
        rw [hcongr, hget]
        simp
      have hcongr2 : (s ++ (c :: q') ++ t)[s.length]'hidx_l = (u ++ h)[s.length]'hidx := by
        congr 1
      exact hcongr2.symm.trans hlhs
    rw [List.getElem_append_left hs] at hmem
    exact hc_not_u (hmem ▸ List.getElem_mem hs)
  · push Not at hs
    have hs_split : s = u ++ s.drop u.length := by
      have hpre : u <+: u ++ h := List.prefix_append u h
      rw [← heq, List.append_assoc] at hpre
      have hsu : u <+: s := List.prefix_of_prefix_length_le hpre (List.prefix_append s _) hs
      obtain ⟨r, rfl⟩ := hsu
      simp
    have heq' : u ++ ((s.drop u.length ++ (c :: q')) ++ t) = u ++ h := by
      calc u ++ ((s.drop u.length ++ (c :: q')) ++ t)
          = (u ++ s.drop u.length) ++ (c :: q') ++ t := by simp [List.append_assoc]
        _ = s ++ (c :: q') ++ t := by rw [← hs_split]
        _ = u ++ h := heq
    have hh : (s.drop u.length ++ (c :: q')) ++ t = h := List.append_cancel_left heq'
    exact hnot ⟨s.drop u.length, t, hh⟩

private theorem isLZ77Exhaustive_append_disjoint :
    ∀ (h₁ : List α) (ws₁ ws₂ : List (List α)),
      IsLZ77Exhaustive h₁ ws₁ →
      (∀ p_pre p_last, ws₁ = p_pre ++ [p_last] → ¬ (p_last <:+: h₁ ++ p_pre.flatten)) →
      IsLZ77Exhaustive [] ws₂ →
      (∀ q ∈ ws₂, q ≠ [] ∧ ∀ a ∈ q, a ∉ h₁ ++ ws₁.flatten) →
      IsLZ77Exhaustive h₁ (ws₁ ++ ws₂)
  | h₁, [], ws₂, _, _, hex₂, hq => by
    suffices ∀ (h₂ : List α) (ws : List (List α)),
        IsLZ77Exhaustive h₂ ws →
        (∀ q ∈ ws, q ≠ [] ∧ ∀ a ∈ q, a ∉ h₁) →
        IsLZ77Exhaustive (h₁ ++ h₂) ws by
      simpa using this [] ws₂ hex₂ (by simpa using hq)
    intro h₂ ws hex hdisj
    induction ws generalizing h₂ with
    | nil => trivial
    | cons q qs ih =>
      rw [isLZ77Exhaustive_cons] at hex ⊢
      obtain ⟨hqne, hqdisj⟩ := hdisj q List.mem_cons_self
      refine ⟨fun hqs ↦ not_isInfix_append_of_disjoint hqne hqdisj (hex.1 hqs), ?_⟩
      rw [List.append_assoc]
      exact ih (h₂ ++ q) hex.2 fun r hr ↦ hdisj r (List.mem_cons_of_mem _ hr)
  | h₁, [p], ws₂, _, hlast, hex₂, hq => by
    simp only [List.singleton_append, isLZ77Exhaustive_cons]
    refine ⟨fun _ ↦ by simpa using hlast [] p rfl, ?_⟩
    exact isLZ77Exhaustive_append_disjoint (h₁ ++ p) [] ws₂ trivial (by simp) hex₂
      (by simpa [List.append_assoc] using hq)
  | h₁, p :: p' :: ws₁, ws₂, ⟨hnr, hex₁⟩, hlast, hex₂, hq => by
    simp only [List.cons_append, isLZ77Exhaustive_cons]
    refine ⟨fun _ ↦ hnr (by simp), ?_⟩
    have hrec := isLZ77Exhaustive_append_disjoint (h₁ ++ p) (p' :: ws₁) ws₂ hex₁ ?_ hex₂ ?_
    · simpa only [List.cons_append, isLZ77Exhaustive_cons] using hrec
    · intro p_pre p_last heq
      simpa [List.flatten_cons, List.append_assoc] using hlast (p :: p_pre) p_last (by simp [heq])
    · simpa [List.flatten_cons, List.append_assoc] using hq

section Decidable

variable [DecidableEq α]

/-- Length of the longest prefix of `r` that occurs as a contiguous factor in `h`. -/
@[expose] def lz77CopyLen (h r : List α) : ℕ :=
  Nat.findGreatest (fun ℓ ↦ r.take ℓ <:+: h) r.length

/-- Fuel-driven greedy non-overlapping LZ77 parser after parsed prefix `h`. -/
@[expose] def lz77ParseAux : ℕ → List α → List α → List (List α)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, h, a :: r =>
    let step := lz77CopyLen h (a :: r) + 1
    (a :: r).take step :: lz77ParseAux n (h ++ (a :: r).take step) ((a :: r).drop step)

/-- The greedy non-overlapping LZ77 factorization $w = P_1 P_2 \cdots P_z$ (`main.tex:382-395`). -/
@[expose] def lz77Parse (w : List α) : List (List α) :=
  lz77ParseAux w.length [] w

/-- The non-overlapping LZ77 complexity $C_{\mathrm{LZ77}}(w)$, i.e., the number of phrases in
`lz77Parse w` (`main.tex:394-397`). -/
@[expose] def lz77Complexity (w : List α) : ℕ :=
  (lz77Parse w).length

/-- Non-overlapping LZ77 complexity equals the length of `lz77Parse w`. -/
theorem lz77Complexity_eq_length_lz77Parse (w : List α) :
    lz77Complexity w = (lz77Parse w).length := rfl

/-- `lz77CopyLen h r` never exceeds `r.length`. -/
theorem lz77CopyLen_le_length (h r : List α) : lz77CopyLen h r ≤ r.length :=
  Nat.findGreatest_le _

/-- The prefix of length `lz77CopyLen h r` occurs as a contiguous factor of `h`. -/
theorem take_lz77CopyLen_isInfix (h r : List α) :
    r.take (lz77CopyLen h r) <:+: h :=
  Nat.findGreatest_spec (P := fun ℓ ↦ r.take ℓ <:+: h) (Nat.zero_le _) List.nil_infix

/-- Any prefix of `r` occurring in `h` has length at most `lz77CopyLen h r`. -/
theorem le_lz77CopyLen {h r u : List α} (hu : u <:+: h) (hur : u <+: r) :
    u.length ≤ lz77CopyLen h r :=
  Nat.le_findGreatest hur.length_le (List.prefix_iff_eq_take.mp hur ▸ hu)

@[simp] theorem lz77Parse_nil : lz77Parse ([] : List α) = [] := rfl

@[simp] theorem lz77Complexity_nil : lz77Complexity ([] : List α) = 0 := rfl

private theorem lz77ParseAux_nil (n : ℕ) (h : List α) : lz77ParseAux n h [] = [] := by
  cases n <;> rfl

private theorem flatten_lz77ParseAux :
    ∀ (n : ℕ) (h r : List α), r.length ≤ n → (lz77ParseAux n h r).flatten = r
  | 0, _, r, hr => by
    simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hr), lz77ParseAux]
  | _ + 1, _, [], _ => rfl
  | n + 1, h, a :: r, hr => by
    rw [lz77ParseAux, List.flatten_cons, flatten_lz77ParseAux n _ _
      (by simp only [List.length_drop, List.length_cons] at hr ⊢; omega),
      List.take_append_drop]

@[simp] theorem flatten_lz77Parse (w : List α) : (lz77Parse w).flatten = w :=
  flatten_lz77ParseAux _ _ _ le_rfl

private theorem isLZ77History_lz77ParseAux :
    ∀ (n : ℕ) (h r : List α), IsLZ77History h (lz77ParseAux n h r)
  | 0, _, _ => trivial
  | _ + 1, _, [] => trivial
  | n + 1, h, a :: r => by
    rw [lz77ParseAux, isLZ77History_cons]
    refine ⟨by simp, ?_, isLZ77History_lz77ParseAux n _ _⟩
    have hpre : ((a :: r).take (lz77CopyLen h (a :: r) + 1)).dropLast <+:
        (a :: r).take (lz77CopyLen h (a :: r)) := by
      refine List.prefix_of_prefix_length_le ((List.dropLast_prefix _).trans (List.take_prefix _ _))
        (List.take_prefix _ _) ?_
      simp only [List.length_dropLast, List.length_take]
      omega
    exact hpre.isInfix.trans (take_lz77CopyLen_isInfix h (a :: r))

/-- `lz77Parse w` is a valid non-overlapping LZ77 history of `w`. -/
theorem isLZ77History_lz77Parse (w : List α) : IsLZ77History [] (lz77Parse w) :=
  isLZ77History_lz77ParseAux _ _ _

/-- Every phrase in `lz77Parse w` is nonempty. -/
theorem ne_nil_of_mem_lz77Parse {w u : List α} (hu : u ∈ lz77Parse w) : u ≠ [] :=
  ne_nil_of_isLZ77History (isLZ77History_lz77Parse w) u hu

private theorem isLZ77Exhaustive_lz77ParseAux :
    ∀ (n : ℕ) (h r : List α), IsLZ77Exhaustive h (lz77ParseAux n h r)
  | 0, _, _ => trivial
  | _ + 1, _, [] => trivial
  | n + 1, h, a :: r => by
    rw [lz77ParseAux, isLZ77Exhaustive_cons]
    refine ⟨fun hne hinf ↦ ?_, isLZ77Exhaustive_lz77ParseAux n _ _⟩
    have hlt : lz77CopyLen h (a :: r) + 1 < (a :: r).length :=
      lt_of_not_ge fun hge ↦ hne (by rw [List.drop_eq_nil_of_le hge, lz77ParseAux_nil])
    have hle := le_lz77CopyLen hinf (List.take_prefix _ _)
    rw [List.length_take] at hle
    omega

/-- `lz77Parse w` is exhaustive: no non-final phrase already occurs in its preceding prefix. -/
theorem isLZ77Exhaustive_lz77Parse (w : List α) : IsLZ77Exhaustive [] (lz77Parse w) :=
  isLZ77Exhaustive_lz77ParseAux _ _ _

/-- Exchange step for non-overlapping LZ77: any valid history phrase `u` starting no later than
`h` ends no later than the greedy phrase from `h`. -/
theorem length_add_length_le_lz77CopyLen {h h' r u s : List α}
    (heq : h ++ r = h' ++ (u ++ s)) (hh : h'.length ≤ h.length) (hinf : u.dropLast <:+: h') :
    h'.length + u.length ≤ h.length + min (lz77CopyLen h r + 1) r.length := by
  have hlen := congrArg List.length heq
  simp only [List.length_append] at hlen
  obtain hle | hlt := le_or_gt (h'.length + u.length) h.length
  · omega
  generalize hk : h.length - h'.length = k
  have hku : k < u.length := by omega
  obtain ⟨rfl, rfl⟩ : h = h' ++ u.take k ∧ r = u.drop k ++ s := by
    rw [← List.take_append_drop k u, List.append_assoc (u.take k), ← List.append_assoc h'] at heq
    exact List.append_inj heq (by simp only [List.length_append, List.length_take]; omega)
  have hsub : u.dropLast.drop k <:+: h' ++ u.take k :=
    ((List.drop_suffix k u.dropLast).isInfix.trans hinf).trans (List.prefix_append _ _).isInfix
  have hpre : u.dropLast.drop k <+: u.drop k ++ s :=
    ((List.dropLast_prefix u).drop k).trans (List.prefix_append _ _)
  have hle := le_lz77CopyLen hsub hpre
  simp only [List.length_drop, List.length_dropLast, List.length_append,
    List.length_take] at hle ⊢
  omega

private theorem length_lz77ParseAux_le :
    ∀ (ws : List (List α)) (n : ℕ) (h h' r : List α), r.length ≤ n →
      h ++ r = h' ++ ws.flatten → h'.length ≤ h.length → IsLZ77History h' ws →
      (lz77ParseAux n h r).length ≤ ws.length
  | [], n, h, h', r, _, heq, hh, _ => by
    have hlen := congrArg List.length heq
    simp only [List.flatten_nil, List.append_nil, List.length_append] at hlen
    have hr0 : r.length = 0 := by omega
    rw [List.eq_nil_of_length_eq_zero hr0, lz77ParseAux_nil]
  | _ :: _, 0, _, _, _, _, _, _, _ => by simp [lz77ParseAux]
  | _ :: _, _ + 1, _, _, [], _, _, _, _ => by simp [lz77ParseAux]
  | u :: ws, n + 1, h, h', a :: r, hr, heq, hh, ⟨_, hinf, hws⟩ => by
    rw [List.flatten_cons] at heq
    have hstep := length_add_length_le_lz77CopyLen heq hh hinf
    rw [lz77ParseAux, List.length_cons, List.length_cons]
    refine Nat.succ_le_succ (length_lz77ParseAux_le ws n _ (h' ++ u) _
      (by simp only [List.length_drop, List.length_cons] at hr ⊢; omega) ?_ ?_ hws)
    · rw [List.append_assoc, List.take_append_drop, heq, List.append_assoc]
    · simp only [List.length_append, List.length_take] at hstep ⊢
      omega

/-- **Greedy optimality of non-overlapping LZ77**: `lz77Complexity w` is at most the phrase count
of any non-overlapping LZ77 history of `w`. -/
theorem lz77Complexity_le_of_isLZ77History {w : List α} {ws : List (List α)}
    (hw : ws.flatten = w) (hws : IsLZ77History [] ws) :
    lz77Complexity w ≤ ws.length :=
  length_lz77ParseAux_le ws _ [] [] w le_rfl (by simp [hw]) le_rfl hws

private theorem lz77ParseAux_eq_of_isLZ77Exhaustive :
    ∀ (ws : List (List α)) (n : ℕ) (h : List α), ws.flatten.length ≤ n →
      IsLZ77History h ws → IsLZ77Exhaustive h ws → lz77ParseAux n h ws.flatten = ws
  | [], n, h, _, _, _ => lz77ParseAux_nil n h
  | u :: ws, n, h, hn, ⟨hne, hinf, hws⟩, ⟨hnr, hex⟩ => by
    obtain ⟨a, u', rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 :=
      ⟨n - 1, by simp only [List.flatten_cons, List.length_append, List.length_cons] at hn; omega⟩
    rw [List.flatten_cons, List.cons_append, lz77ParseAux, ← List.cons_append]
    have hlow : u'.length ≤ lz77CopyLen h ((a :: u') ++ ws.flatten) := by
      simpa using le_lz77CopyLen hinf ((List.dropLast_prefix _).trans (List.prefix_append _ _))
    have htake : ((a :: u') ++ ws.flatten).take (lz77CopyLen h ((a :: u') ++ ws.flatten) + 1) =
        a :: u' := by
      rcases eq_or_ne ws [] with rfl | hws0
      · rw [List.flatten_nil, List.append_nil] at hlow ⊢
        exact List.take_of_length_le (List.length_cons ▸ Nat.succ_le_succ hlow)
      · have hup : lz77CopyLen h ((a :: u') ++ ws.flatten) < u'.length + 1 := by
          by_contra hge
          refine hnr hws0 ?_
          have hpre : a :: u' <+: ((a :: u') ++ ws.flatten).take
              (lz77CopyLen h ((a :: u') ++ ws.flatten)) :=
            List.prefix_of_prefix_length_le (List.prefix_append _ _) (List.take_prefix _ _)
              (by simp only [List.length_take, List.length_append, List.length_cons] at hge ⊢
                  omega)
          exact hpre.isInfix.trans (take_lz77CopyLen_isInfix h ((a :: u') ++ ws.flatten))
        have heq : lz77CopyLen h ((a :: u') ++ ws.flatten) + 1 = (a :: u').length :=
          List.length_cons ▸ Nat.le_antisymm hup (Nat.succ_le_succ hlow)
        exact heq ▸ List.take_left
    have hdrop : ((a :: u') ++ ws.flatten).drop (lz77CopyLen h ((a :: u') ++ ws.flatten) + 1) =
        ws.flatten :=
      List.append_cancel_left (htake ▸ List.take_append_drop _ ((a :: u') ++ ws.flatten))
    rw [htake, hdrop, lz77ParseAux_eq_of_isLZ77Exhaustive ws n _
      (by simp only [List.flatten_cons, List.length_append, List.length_cons] at hn; omega) hws hex]

/-- **Uniqueness of exhaustive non-overlapping LZ77 factorization**: any exhaustive non-overlapping
LZ77 history of `w` equals `lz77Parse w`. -/
theorem lz77Parse_eq_of_isLZ77Exhaustive {w : List α} {ws : List (List α)}
    (hw : ws.flatten = w) (hws : IsLZ77History [] ws) (hex : IsLZ77Exhaustive [] ws) :
    lz77Parse w = ws :=
  hw ▸ lz77ParseAux_eq_of_isLZ77Exhaustive ws _ [] le_rfl hws hex

/-- Self-referencing LZ77 complexity (`Cslib.Algorithms.Lean.LempelZiv.LZ77.complexity`) is at most
non-overlapping `lz77Complexity`. -/
theorem cslib_complexity_le_lz77Complexity (w : List α) :
    Cslib.Algorithms.Lean.LempelZiv.LZ77.complexity w ≤ lz77Complexity w := by
  refine Cslib.Algorithms.Lean.LempelZiv.LZ77.complexity_le_of_isHistory (flatten_lz77Parse w) ?_
  refine isHistory_cslib_of_isLZ77History (isLZ77History_lz77Parse w) ?_
  simp [flatten_lz77Parse]

/-- Non-overlapping `lz77Complexity w` is at most the number of LZ78 phrases of `w`. -/
theorem lz77Complexity_le_lz78Parse_length (w : List α) :
    lz77Complexity w ≤ (Cslib.Algorithms.Lean.LempelZiv.LZ78.parse w).length := by
  refine lz77Complexity_le_of_isLZ77History
    (Cslib.Algorithms.Lean.LempelZiv.LZ78.flatten_parse w) ?_
  exact isLZ77History_of_isTreeStructured [] [] _
    (Cslib.Algorithms.Lean.LempelZiv.LZ78.isTreeStructured_parse w) (by simp)

@[simp] theorem lz77Parse_eq_nil_iff {w : List α} : lz77Parse w = [] ↔ w = [] := by
  constructor
  · intro h
    have := flatten_lz77Parse w
    rwa [h, List.flatten_nil, eq_comm] at this
  · rintro rfl
    rfl

/-- `lz77Complexity w = 0` iff `w = []`. -/
theorem lz77Complexity_eq_zero_iff {w : List α} : lz77Complexity w = 0 ↔ w = [] := by
  rw [lz77Complexity, List.length_eq_zero_iff, lz77Parse_eq_nil_iff]

/-- `lz77Complexity w > 0` iff `w ≠ []`. -/
theorem lz77Complexity_pos_iff {w : List α} : 0 < lz77Complexity w ↔ w ≠ [] := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, lz77Complexity_eq_zero_iff]

/-- Every word `w` has `lz77Complexity w ≤ w.length`. -/
theorem lz77Complexity_le_length (w : List α) : lz77Complexity w ≤ w.length := by
  have hsingle : IsLZ77History [] (w.map fun c ↦ [c]) := by
    suffices ∀ h (l : List α), IsLZ77History h (l.map fun c ↦ [c]) from this [] w
    intro h l
    induction l generalizing h with
    | nil => trivial
    | cons c cs ih =>
      simp only [List.map_cons, isLZ77History_cons, ne_eq, reduceCtorEq, not_false_eq_true,
        List.dropLast_singleton, List.nil_infix, true_and]
      exact ih (h ++ [c])
  have hflat : ∀ l : List α, (l.map fun c ↦ [c]).flatten = l := by
    intro l
    induction l with
    | nil => rfl
    | cons c cs ih => simp [ih]
  exact (lz77Complexity_le_of_isLZ77History (hflat w) hsingle).trans (by simp)

/-- **Parse independence across disjoint alphabets**: if `u` ends with a symbol occurring nowhere
earlier in `u`, and `u`, `v` have disjoint alphabets, then
`lz77Parse (u ++ v) = lz77Parse u ++ lz77Parse v`. -/
theorem lz77Parse_append_of_disjoint {u v : List α}
    (hlast : ∀ u_init c, u = u_init ++ [c] → c ∉ u_init)
    (hdisj : ∀ a ∈ v, a ∉ u) :
    lz77Parse (u ++ v) = lz77Parse u ++ lz77Parse v := by
  refine lz77Parse_eq_of_isLZ77Exhaustive
    (by rw [List.flatten_append, flatten_lz77Parse, flatten_lz77Parse]) ?_ ?_
  · rw [isLZ77History_append, flatten_lz77Parse, List.nil_append]
    exact ⟨isLZ77History_lz77Parse u,
      isLZ77History_mono_infix ⟨u, List.append_nil u⟩ (isLZ77History_lz77Parse v)⟩
  · refine isLZ77Exhaustive_append_disjoint [] (lz77Parse u) (lz77Parse v)
      (isLZ77Exhaustive_lz77Parse u) ?_ (isLZ77Exhaustive_lz77Parse v) ?_
    · intro p_pre p_last heq hinf
      have hp_ne : p_last ≠ [] :=
        ne_nil_of_mem_lz77Parse (heq ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl))
      let c := p_last.getLast hp_ne
      let p_init := p_last.dropLast
      have hp_split : p_last = p_init ++ [c] := (List.dropLast_append_getLast hp_ne).symm
      have hu_eq : u = (p_pre.flatten ++ p_init) ++ [c] := by
        have hfl := flatten_lz77Parse u
        rw [heq, List.flatten_append, List.flatten_singleton, hp_split, ← List.append_assoc] at hfl
        exact hfl.symm
      have hc_mem : c ∈ p_pre.flatten := by
        rw [List.nil_append, hp_split] at hinf
        exact hinf.subset (by simp)
      exact hlast _ c hu_eq (List.mem_append_left _ hc_mem)
    · intro q hq
      refine ⟨ne_nil_of_mem_lz77Parse hq, fun a ha ↦ ?_⟩
      rw [List.nil_append, flatten_lz77Parse]
      have hav : a ∈ v := flatten_lz77Parse v ▸ List.mem_flatten.mpr ⟨q, hq, ha⟩
      exact hdisj a hav

/-- Complexity additivity across disjoint alphabets when `u` ends with a fresh delimiter. -/
theorem lz77Complexity_append_of_disjoint {u v : List α}
    (hlast : ∀ u_init c, u = u_init ++ [c] → c ∉ u_init)
    (hdisj : ∀ a ∈ v, a ∉ u) :
    lz77Complexity (u ++ v) = lz77Complexity u + lz77Complexity v := by
  simp [lz77Complexity, lz77Parse_append_of_disjoint hlast hdisj]

end Decidable

end LZ77

/-! ## Phrase endpoints and alignment parameters -/

section Alignment

variable {α : Type*}

/-- Starting 0-indexed position $l(P_j)$ of the `j`-th phrase in a phrase list `ws`
(`main.tex:399-402`). -/
@[expose] def phraseStart (ws : List (List α)) (j : ℕ) : ℕ :=
  ((ws.take j).map List.length).sum

/-- Inclusive ending 0-indexed position $r(P_j)$ of the `j`-th phrase in a phrase list `ws`
(`main.tex:399-402`). -/
@[expose] def phraseEnd (ws : List (List α)) (j : ℕ) : ℕ :=
  phraseStart ws (j + 1) - 1

@[simp] theorem phraseStart_zero (ws : List (List α)) : phraseStart ws 0 = 0 := rfl

/-- Stepping `phraseStart` by `1` adds the length of `ws[j]`. -/
theorem phraseStart_succ {ws : List (List α)} {j : ℕ} (hj : j < ws.length) :
    phraseStart ws (j + 1) = phraseStart ws j + ws[j].length := by
  unfold phraseStart
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]

/-- Monotonicity of `phraseStart`. -/
theorem phraseStart_mono {ws : List (List α)} {i j : ℕ} (hij : i ≤ j) :
    phraseStart ws i ≤ phraseStart ws j := by
  unfold phraseStart
  have hpre : (ws.take i).map List.length <+: (ws.take j).map List.length :=
    (List.take_prefix_take_left hij).map List.length
  obtain ⟨t, ht⟩ := hpre
  rw [← ht, List.sum_append]
  exact Nat.le_add_right _ _

/-- Strict monotonicity of `phraseStart` when all phrases are nonempty. -/
theorem phraseStart_strictMono {ws : List (List α)} (hne : ∀ u ∈ ws, u ≠ [])
    {i j : ℕ} (hij : i < j) (hj : j ≤ ws.length) :
    phraseStart ws i < phraseStart ws j := by
  have hi : i < ws.length := lt_of_lt_of_le hij hj
  have hpos : 0 < ws[i].length := List.length_pos_iff.mpr (hne ws[i] (List.getElem_mem hi))
  calc phraseStart ws i
      < phraseStart ws i + ws[i].length := by omega
    _ = phraseStart ws (i + 1) := (phraseStart_succ hi).symm
    _ ≤ phraseStart ws j := phraseStart_mono hij

/-- `phraseStart ws ws.length` equals the total flattened length `ws.flatten.length`. -/
theorem phraseStart_length (ws : List (List α)) :
    phraseStart ws ws.length = ws.flatten.length := by
  simp [phraseStart, List.length_flatten]

/-- The flattened length of the first `j` phrases of `ws` equals `phraseStart ws j`. -/
theorem length_flatten_take_eq_phraseStart (ws : List (List α)) (j : ℕ) :
    (ws.take j).flatten.length = phraseStart ws j := by
  simp [phraseStart, List.length_flatten]

/-- Every nonempty phrase has `phraseStart ws j ≤ phraseEnd ws j`. -/
theorem phraseStart_le_phraseEnd {ws : List (List α)} (hne : ∀ u ∈ ws, u ≠ [])
    {j : ℕ} (hj : j < ws.length) :
    phraseStart ws j ≤ phraseEnd ws j := by
  have hlt : phraseStart ws j < phraseStart ws (j + 1) :=
    phraseStart_strictMono hne (by omega) (by omega)
  unfold phraseEnd
  omega

/-- For nonempty phrases, `phraseEnd ws j + 1 = phraseStart ws (j + 1)`. -/
theorem phraseEnd_add_one {ws : List (List α)} (hne : ∀ u ∈ ws, u ≠ [])
    {j : ℕ} (hj : j < ws.length) :
    phraseEnd ws j + 1 = phraseStart ws (j + 1) := by
  have hlt : phraseStart ws j < phraseStart ws (j + 1) :=
    phraseStart_strictMono hne (by omega) (by omega)
  unfold phraseEnd
  omega

/-- Every phrase end index lies strictly below `ws.flatten.length`. -/
theorem phraseEnd_lt_flatten_length {ws : List (List α)} (hne : ∀ u ∈ ws, u ≠ [])
    {j : ℕ} (hj : j < ws.length) :
    phraseEnd ws j < ws.flatten.length := by
  have h1 := phraseEnd_add_one hne hj
  have h2 : phraseStart ws (j + 1) ≤ phraseStart ws ws.length := phraseStart_mono (by omega)
  rw [phraseStart_length] at h2
  omega

/-- The subword of `ws.flatten` from `phraseStart ws j` to `phraseStart ws (j + 1)` is `ws[j]`. -/
theorem subword_phraseStart_succ {ws : List (List α)} {j : ℕ} (hj : j < ws.length) :
    subword ws.flatten (phraseStart ws j) (phraseStart ws (j + 1)) = ws[j] := by
  have hsplit : ws = ws.take j ++ [ws[j]] ++ ws.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j ws, List.drop_eq_getElem_cons hj]
    simp
  have hflat : ws.flatten = (ws.take j).flatten ++ ws[j] ++ (ws.drop (j + 1)).flatten := by
    conv_lhs => rw [hsplit]
    rw [List.flatten_append, List.flatten_append, List.flatten_singleton]
  have hl1 : (ws.take j).flatten.length = phraseStart ws j := by
    simp [phraseStart, List.length_flatten]
  have hl2 : ((ws.take j).flatten ++ ws[j]).length = phraseStart ws (j + 1) := by
    rw [List.length_append, hl1, phraseStart_succ hj]
  rw [subword, hflat, ← hl2, List.take_left, ← hl1, List.drop_left]

section DecidableAlignment

variable [DecidableEq α]

/-- Number of phrase-starts of `lz77Parse w'` lying in the inclusive interval `[l, r]`:
$|\{i : l \le l(Q_i) \le r\}|$ (`main.tex:511, 515, 610`). -/
@[expose] def phraseStartsIn (w' : List α) (l r : ℕ) : ℕ :=
  ((Finset.range (lz77Complexity w')).filter fun i ↦
    l ≤ phraseStart (lz77Parse w') i ∧ phraseStart (lz77Parse w') i ≤ r).card

/-- Number of phrases of `lz77Parse w` containing *exact* `s` phrase-starts of `lz77Parse w'`. -/
@[expose] def countPhrasesWithStartsEq (w w' : List α) (s : ℕ) : ℕ :=
  ((Finset.range (lz77Complexity w)).filter fun j ↦
    phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) = s).card

/-- Number of phrases of `lz77Parse w` containing *at least* `s` phrase-starts of `lz77Parse w'`. -/
@[expose] def countPhrasesWithStartsAtLeast (w w' : List α) (s : ℕ) : ℕ :=
  ((Finset.range (lz77Complexity w)).filter fun j ↦
    s ≤ phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j)).card

/-- Alignment parameter $p_2(w, w')$ (`main.tex:510-511`): fraction of phrases of `lz77Parse w`
containing exact two phrase-starts of `lz77Parse w'`. -/
@[expose] noncomputable def p2 (w w' : List α) : ℝ :=
  (countPhrasesWithStartsEq w w' 2 : ℝ) / (lz77Complexity w : ℝ)

/-- Alignment parameter $p_3(w, w')$ (`main.tex:514-515`): fraction of phrases of `lz77Parse w`
containing exact three phrase-starts of `lz77Parse w'`. -/
@[expose] noncomputable def p3 (w w' : List α) : ℝ :=
  (countPhrasesWithStartsEq w w' 3 : ℝ) / (lz77Complexity w : ℝ)

/-- Cumulative alignment parameter $p_{\ge 2}(w, w')$ (`main.tex:189`): fraction of phrases of
`lz77Parse w` containing at least two phrase-starts of `lz77Parse w'`. -/
@[expose] noncomputable def p2AtLeast (w w' : List α) : ℝ :=
  (countPhrasesWithStartsAtLeast w w' 2 : ℝ) / (lz77Complexity w : ℝ)

/-- Cumulative alignment parameter $p_{\ge 3}(w, w')$ (`main.tex:189`): fraction of phrases of
`lz77Parse w` containing at least three phrase-starts of `lz77Parse w'`. -/
@[expose] noncomputable def p3AtLeast (w w' : List α) : ℝ :=
  (countPhrasesWithStartsAtLeast w w' 3 : ℝ) / (lz77Complexity w : ℝ)

/-- Filter-cardinality characterization of `phraseStartsIn`. -/
theorem phraseStartsIn_eq_card_filter (w' : List α) (l r : ℕ) :
    phraseStartsIn w' l r =
      ((Finset.range (lz77Complexity w')).filter fun i ↦
        l ≤ phraseStart (lz77Parse w') i ∧ phraseStart (lz77Parse w') i ≤ r).card := rfl

/-- At most one phrase of `lz77Parse w'` starts at any single position `p`. -/
theorem phraseStartsIn_self_le_one (w' : List α) (p : ℕ) :
    phraseStartsIn w' p p ≤ 1 := by
  unfold phraseStartsIn
  refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
  by_contra hne_i
  rcases lt_or_gt_of_ne hne_i with hlt | hgt
  · have := phraseStart_strictMono (fun _ hu ↦ ne_nil_of_mem_lz77Parse hu) hlt hi₂.1.le
    omega
  · have := phraseStart_strictMono (fun _ hu ↦ ne_nil_of_mem_lz77Parse hu) hgt hi₁.1.le
    omega

/-- Filter-cardinality characterization of `countPhrasesWithStartsAtLeast`. -/
theorem countPhrasesWithStartsAtLeast_eq_card_filter (w w' : List α) (s : ℕ) :
    countPhrasesWithStartsAtLeast w w' s =
      ((Finset.range (lz77Complexity w)).filter fun j ↦
        s ≤ phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j)).card :=
  rfl

/-- Ratio formula for `p2`. -/
theorem p2_eq_div (w w' : List α) :
    p2 w w' = (countPhrasesWithStartsEq w w' 2 : ℝ) / (lz77Complexity w : ℝ) := rfl

/-- Ratio formula for `p3`. -/
theorem p3_eq_div (w w' : List α) :
    p3 w w' = (countPhrasesWithStartsEq w w' 3 : ℝ) / (lz77Complexity w : ℝ) := rfl

/-- Ratio formula for `p2AtLeast`. -/
theorem p2AtLeast_eq_div (w w' : List α) :
    p2AtLeast w w' = (countPhrasesWithStartsAtLeast w w' 2 : ℝ) / (lz77Complexity w : ℝ) := rfl

/-- Ratio formula for `p3AtLeast`. -/
theorem p3AtLeast_eq_div (w w' : List α) :
    p3AtLeast w w' = (countPhrasesWithStartsAtLeast w w' 3 : ℝ) / (lz77Complexity w : ℝ) := rfl

/-- Product identity `p2AtLeast w w' * lz77Complexity w = countPhrasesWithStartsAtLeast w w' 2`. -/
theorem p2AtLeast_mul_lz77Complexity (w w' : List α) :
    p2AtLeast w w' * (lz77Complexity w : ℝ) = (countPhrasesWithStartsAtLeast w w' 2 : ℝ) := by
  unfold p2AtLeast countPhrasesWithStartsAtLeast
  by_cases hz : lz77Complexity w = 0
  · simp [hz]
  · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hz)

/-- Product identity `p3AtLeast w w' * lz77Complexity w = countPhrasesWithStartsAtLeast w w' 3`. -/
theorem p3AtLeast_mul_lz77Complexity (w w' : List α) :
    p3AtLeast w w' * (lz77Complexity w : ℝ) = (countPhrasesWithStartsAtLeast w w' 3 : ℝ) := by
  unfold p3AtLeast countPhrasesWithStartsAtLeast
  by_cases hz : lz77Complexity w = 0
  · simp [hz]
  · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hz)

/-- Exact-`s` phrase count is at most at-least-`s` phrase count. -/
theorem countPhrasesWithStartsEq_le_atLeast (w w' : List α) (s : ℕ) :
    countPhrasesWithStartsEq w w' s ≤ countPhrasesWithStartsAtLeast w w' s := by
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.ge⟩

/-- `p2 w w' ≤ p2AtLeast w w'`. -/
theorem p2_le_p2AtLeast (w w' : List α) : p2 w w' ≤ p2AtLeast w w' := by
  unfold p2 p2AtLeast
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (countPhrasesWithStartsEq_le_atLeast w w' 2))
    (Nat.cast_nonneg _)

/-- `p3 w w' ≤ p3AtLeast w w'`. -/
theorem p3_le_p3AtLeast (w w' : List α) : p3 w w' ≤ p3AtLeast w w' := by
  unfold p3 p3AtLeast
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (countPhrasesWithStartsEq_le_atLeast w w' 3))
    (Nat.cast_nonneg _)

/-- Antitonicity of `countPhrasesWithStartsAtLeast` in the threshold `s`. -/
theorem countPhrasesWithStartsAtLeast_anti (w w' : List α) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    countPhrasesWithStartsAtLeast w w' s₂ ≤ countPhrasesWithStartsAtLeast w w' s₁ := by
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hs.trans hj.2⟩

/-- `p3AtLeast w w' ≤ p2AtLeast w w'`. -/
theorem p3AtLeast_le_p2AtLeast (w w' : List α) : p3AtLeast w w' ≤ p2AtLeast w w' := by
  unfold p3AtLeast p2AtLeast
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (countPhrasesWithStartsAtLeast_anti w w' (by omega))) (Nat.cast_nonneg _)

/-- `p2AtLeast w w' ≤ 1`. -/
theorem p2AtLeast_le_one (w w' : List α) : p2AtLeast w w' ≤ 1 := by
  unfold p2AtLeast
  by_cases hz : lz77Complexity w = 0
  · simp [hz]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- Splitting `phraseStartsIn` across adjacent inclusive intervals `[l, m]` and `[m + 1, r]`. -/
theorem phraseStartsIn_split (w' : List α) {l m r : ℕ} (hlm : l ≤ m) (hmr : m + 1 ≤ r) :
    phraseStartsIn w' l r = phraseStartsIn w' l m + phraseStartsIn w' (m + 1) r := by
  unfold phraseStartsIn
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hi, h1, h2⟩
      by_cases hle : phraseStart (lz77Parse w') i ≤ m
      · exact .inl ⟨hi, h1, hle⟩
      · exact .inr ⟨hi, by omega, h2⟩
    · rintro (⟨hi, h1, h2⟩ | ⟨hi, h1, h2⟩) <;> refine ⟨hi, ?_, ?_⟩ <;> omega
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

/-- All phrase-starts of a nonempty word `w'` lie in `[0, w'.length - 1]`. -/
theorem phraseStartsIn_zero_pred_length {w' : List α} :
    phraseStartsIn w' 0 (w'.length - 1) = lz77Complexity w' := by
  unfold phraseStartsIn
  have hall : (Finset.range (lz77Complexity w')).filter (fun i ↦
      0 ≤ phraseStart (lz77Parse w') i ∧ phraseStart (lz77Parse w') i ≤ w'.length - 1) =
      Finset.range (lz77Complexity w') := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_le, true_and, and_iff_left_iff_imp]
    intro hi
    have hlt : phraseStart (lz77Parse w') i < phraseStart (lz77Parse w') (lz77Complexity w') :=
      phraseStart_strictMono (fun _ hu ↦ ne_nil_of_mem_lz77Parse hu) hi le_rfl
    rw [lz77Complexity, phraseStart_length, flatten_lz77Parse] at hlt
    omega
  rw [hall, Finset.card_range]

private theorem sum_phraseStartsIn_aux (w' : List α) (ws : List (List α))
    (hne : ∀ u ∈ ws, u ≠ []) :
    ∀ k ≤ ws.length, k ≠ 0 →
      (∑ j ∈ Finset.range k, phraseStartsIn w' (phraseStart ws j) (phraseEnd ws j)) =
        phraseStartsIn w' 0 (phraseStart ws k - 1)
  | 0, _, hk0 => absurd rfl hk0
  | 1, _, _ => by
    simp [phraseEnd]
  | k + 2, hk, _ => by
    rw [Finset.sum_range_succ, sum_phraseStartsIn_aux w' ws hne (k + 1) (by omega) (by omega)]
    have hpos : 0 < phraseStart ws (k + 1) := by
      simpa using phraseStart_strictMono hne (i := 0) (j := k + 1) (by omega) (by omega)
    have hmr : (phraseStart ws (k + 1) - 1) + 1 ≤ phraseEnd ws (k + 1) := by
      have := phraseStart_le_phraseEnd hne (j := k + 1) (by omega)
      omega
    have hsplit := phraseStartsIn_split w' (l := 0) (m := phraseStart ws (k + 1) - 1)
      (r := phraseEnd ws (k + 1)) (Nat.zero_le _) hmr
    have hsub : phraseStart ws (k + 1) - 1 + 1 = phraseStart ws (k + 1) := by omega
    have hend : phraseEnd ws (k + 1) = phraseStart ws (k + 2) - 1 := rfl
    rw [hsub] at hsplit
    rw [← hsplit, hend]

/-- For equal-length words `w` and `w'`, summing the phrase-starts of `lz77Parse w'` across all
phrases of `lz77Parse w` equals `lz77Complexity w'`. -/
theorem sum_phraseStartsIn_lz77Parse {w w' : List α} (hlen : w'.length = w.length) :
    (∑ j ∈ Finset.range (lz77Complexity w),
      phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j)) =
      lz77Complexity w' := by
  rcases eq_or_ne w [] with rfl | hw
  · obtain rfl : w' = [] := List.eq_nil_of_length_eq_zero hlen
    simp
  · have hc : lz77Complexity w ≠ 0 := (lz77Complexity_pos_iff.mpr hw).ne'
    rw [sum_phraseStartsIn_aux w' (lz77Parse w) (fun _ hu ↦ ne_nil_of_mem_lz77Parse hu)
      (lz77Complexity w) le_rfl hc]
    rw [lz77Complexity, phraseStart_length, flatten_lz77Parse, ← hlen,
      phraseStartsIn_zero_pred_length]

end DecidableAlignment

end Alignment

end Papers.arxiv_2602_19649
