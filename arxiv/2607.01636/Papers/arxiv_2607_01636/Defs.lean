module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Tsuruzono, Hiroki Arimura, Shunsuke
   Inenaga, "Output-Sensitive Construction of CDAWGs from BWT-Runs", arXiv:2607.01636,
   https://arxiv.org/abs/2607.01636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup

/-!
# Preliminaries for Output-Sensitive CDAWG Construction from BWT-Runs

This module formalizes the core combinatorial stringology primitives of Section 2 of
`arXiv:2607.01636` ("Output-Sensitive Construction of CDAWGs from BWT-Runs" by Yuta Tsuruzono,
Hiroki Arimura, and Shunsuke Inenaga):

* Substrings (`IsSubstr`), starting and ending occurrence sets (`startPositions`, `endPositions`),
  and occurrence counts (`occ`).
* Left- and right-extension character sets (`lChar`, `rChar`), left- and right-maximality
  (`IsLeftMaximal`, `IsRightMaximal`), maximal repeats (`IsMaximalRepeat`, `mrepFinset`), and
  extension counts `eL` and `eR`.
* Right closure (`rightClosure`), left closure (`leftClosure`), and bidirectional closure
  (`bothClosure`), together with reversal duality.

All positions are 0-based, matching `CslibFrontier.Algorithms.Lean.SuffixArray` and
`CslibFrontier.Algorithms.Lean.BurrowsWheeler`.
-/

public section

namespace Papers.arxiv_2607_01636

section OrderFree

variable {α : Type*}

/-- `w` is a substring (contiguous factor) of `S`. -/
abbrev IsSubstr (S w : List α) : Prop := w <:+: S

/-- A singleton list `[a]` is a substring of `S` iff `a ∈ S`. -/
theorem singleton_isSubstr_iff {S : List α} {a : α} : IsSubstr S [a] ↔ a ∈ S := by
  constructor
  · rintro ⟨u, v, huv⟩
    rw [← huv]
    simp
  · intro ha
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
    exact ⟨u, v, by simp⟩

/-- Substring relation is preserved by string reversal. -/
theorem isSubstr_reverse_iff {S w : List α} :
    IsSubstr S.reverse w.reverse ↔ IsSubstr S w := by
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨v.reverse, u.reverse, ?_⟩
    have := congrArg List.reverse huv
    simpa [List.append_assoc] using this
  · rintro ⟨u, v, rfl⟩
    exact ⟨v.reverse, u.reverse, by simp [List.append_assoc]⟩

end OrderFree

section BasicStringology

variable {α : Type*} [DecidableEq α]

/-- Starting positions `i ≤ S.length` where `w` occurs in `S` (as a prefix of `S.drop i`).
For `w ≠ []`, every starting position automatically satisfies `i < S.length`. -/
def startPositions (S w : List α) : Finset ℕ :=
  (Finset.range (S.length + 1)).filter fun i ↦ w <+: S.drop i

/-- Ending positions `j ≤ S.length` where `w` occurs in `S` (as a suffix of `S.take j`).
For `w ≠ []`, every ending position automatically satisfies `0 < j`. -/
def endPositions (S w : List α) : Finset ℕ :=
  (Finset.range (S.length + 1)).filter fun j ↦ w <:+ S.take j

/-- Number of occurrences of `w` in `S`, defined as the cardinality of `startPositions S w`. -/
def occ (S w : List α) : ℕ :=
  (startPositions S w).card

/-- Characters occurring immediately to the left of an occurrence of `w` in `S`. -/
def lChar (S w : List α) : Finset α :=
  (startPositions S w).biUnion fun i ↦
    if h : 0 < i ∧ i - 1 < S.length then {S[i - 1]'(h.2)} else ∅

/-- Characters occurring immediately to the right of an occurrence of `w` in `S`. -/
def rChar (S w : List α) : Finset α :=
  (startPositions S w).biUnion fun i ↦
    if h : i + w.length < S.length then {S[i + w.length]'h} else ∅

/-- `w` is left-maximal in `S` if it occurs in `S` and has at least two distinct left-extension
characters. -/
def IsLeftMaximal (S w : List α) : Prop :=
  IsSubstr S w ∧ 2 ≤ (lChar S w).card

/-- `w` is right-maximal in `S` if it occurs in `S` and has at least two distinct right-extension
characters. -/
def IsRightMaximal (S w : List α) : Prop :=
  IsSubstr S w ∧ 2 ≤ (rChar S w).card

/-- `w` is a maximal repeat of `S` if it is both left-maximal and right-maximal in `S`. -/
def IsMaximalRepeat (S w : List α) : Prop :=
  IsLeftMaximal S w ∧ IsRightMaximal S w

/-- Characterization of `IsLeftMaximal`. -/
theorem isLeftMaximal_iff (S w : List α) :
    IsLeftMaximal S w ↔ IsSubstr S w ∧ 2 ≤ (lChar S w).card := Iff.rfl

/-- Characterization of `IsRightMaximal`. -/
theorem isRightMaximal_iff (S w : List α) :
    IsRightMaximal S w ↔ IsSubstr S w ∧ 2 ≤ (rChar S w).card := Iff.rfl

/-- Characterization of `IsMaximalRepeat`. -/
theorem isMaximalRepeat_iff (S w : List α) :
    IsMaximalRepeat S w ↔ IsLeftMaximal S w ∧ IsRightMaximal S w := Iff.rfl

/-- `occ S w` equals `(startPositions S w).card`. -/
theorem occ_eq_card_startPositions (S w : List α) : occ S w = (startPositions S w).card := by rfl

/-- A left-maximal substring is a substring. -/
theorem IsLeftMaximal.isSubstr {S w : List α} (h : IsLeftMaximal S w) : IsSubstr S w := h.1

/-- A left-maximal substring has at least two left-extension characters. -/
theorem IsLeftMaximal.two_le_card {S w : List α} (h : IsLeftMaximal S w) :
    2 ≤ (lChar S w).card := h.2

/-- A right-maximal substring is a substring. -/
theorem IsRightMaximal.isSubstr {S w : List α} (h : IsRightMaximal S w) : IsSubstr S w := h.1

/-- A right-maximal substring has at least two right-extension characters. -/
theorem IsRightMaximal.two_le_card {S w : List α} (h : IsRightMaximal S w) :
    2 ≤ (rChar S w).card := h.2

/-- A maximal repeat is left-maximal. -/
theorem IsMaximalRepeat.leftMaximal {S w : List α} (h : IsMaximalRepeat S w) :
    IsLeftMaximal S w := h.1

/-- A maximal repeat is right-maximal. -/
theorem IsMaximalRepeat.rightMaximal {S w : List α} (h : IsMaximalRepeat S w) :
    IsRightMaximal S w := h.2

/-- A maximal repeat is a substring. -/
theorem IsMaximalRepeat.isSubstr {S w : List α} (h : IsMaximalRepeat S w) : IsSubstr S w := h.1.1

instance instDecidableIsLeftMaximal (S w : List α) :
    Decidable (IsLeftMaximal S w) :=
  decidable_of_iff _ (isLeftMaximal_iff S w).symm

instance instDecidableIsRightMaximal (S w : List α) :
    Decidable (IsRightMaximal S w) :=
  decidable_of_iff _ (isRightMaximal_iff S w).symm

instance instDecidableIsMaximalRepeat (S w : List α) :
    Decidable (IsMaximalRepeat S w) :=
  decidable_of_iff _ (isMaximalRepeat_iff S w).symm

/-- Finite set of all substrings of `S`, obtained as `(S.drop i).take len`. -/
def substrFinset (S : List α) : Finset (List α) :=
  (Finset.range (S.length + 1)).biUnion fun i ↦
    (Finset.range (S.length + 1)).image fun len ↦ (S.drop i).take len

/-- Finite set `MRep(S)` of all maximal repeats of `S`. -/
def mrepFinset (S : List α) : Finset (List α) :=
  (substrFinset S).filter (IsMaximalRepeat S)

/-- Total number `e_L(S) = ∑_{w ∈ MRep(S)} |LChar_S(w)|` of left extensions of maximal repeats. -/
def eL (S : List α) : ℕ :=
  ∑ w ∈ mrepFinset S, (lChar S w).card

/-- Total number `e_R(S) = ∑_{w ∈ MRep(S)} |RChar_S(w)|` of right extensions of maximal repeats. -/
def eR (S : List α) : ℕ :=
  ∑ w ∈ mrepFinset S, (rChar S w).card

/-- `eL S` equals the sum of `(lChar S w).card` over maximal repeats `w`. -/
theorem eL_eq_sum (S : List α) : eL S = ∑ w ∈ mrepFinset S, (lChar S w).card := by rfl

/-- `eR S` equals the sum of `(rChar S w).card` over maximal repeats `w`. -/
theorem eR_eq_sum (S : List α) : eR S = ∑ w ∈ mrepFinset S, (rChar S w).card := by rfl

/-- Characterization of membership in `startPositions S w`. -/
theorem mem_startPositions_iff {S w : List α} {i : ℕ} :
    i ∈ startPositions S w ↔ i ≤ S.length ∧ w <+: S.drop i := by
  simp [startPositions, Nat.lt_succ_iff]

/-- Characterization of membership in `endPositions S w`. -/
theorem mem_endPositions_iff {S w : List α} {j : ℕ} :
    j ∈ endPositions S w ↔ j ≤ S.length ∧ w <:+ S.take j := by
  simp [endPositions, Nat.lt_succ_iff]

/-- Every occurrence starting at `i` satisfies `i + |w| ≤ |S|`. -/
theorem startPositions_le_length {S w : List α} {i : ℕ} (hi : i ∈ startPositions S w) :
    i + w.length ≤ S.length := by
  rw [mem_startPositions_iff] at hi
  have hlen := hi.2.length_le
  simp only [List.length_drop] at hlen
  omega

/-- Every occurrence of a non-empty string starts strictly before `S.length`. -/
theorem startPositions_lt_length_of_ne_nil {S w : List α} {i : ℕ}
    (hi : i ∈ startPositions S w) (hw : w ≠ []) : i < S.length := by
  have hlen := startPositions_le_length hi
  have hpos : 0 < w.length := List.length_pos_iff.mpr hw
  omega

/-- Every ending position of `w` is at least `w.length`. -/
theorem endPositions_ge_length {S w : List α} {j : ℕ} (hj : j ∈ endPositions S w) :
    w.length ≤ j := by
  rw [mem_endPositions_iff] at hj
  have hlen := hj.2.length_le
  simp only [List.length_take] at hlen
  omega

/-- Characterization of `startPositions` via `(S.drop i).take w.length = w`. -/
theorem mem_startPositions_iff_take_drop {S w : List α} {i : ℕ} :
    i ∈ startPositions S w ↔ i + w.length ≤ S.length ∧ (S.drop i).take w.length = w := by
  rw [mem_startPositions_iff, List.prefix_iff_eq_take]
  constructor
  · rintro ⟨hi, h⟩
    have hlen : w.length ≤ (S.drop i).length := by
      have := congrArg List.length h
      rw [List.length_take] at this
      omega
    rw [List.length_drop] at hlen
    exact ⟨by omega, h.symm⟩
  · rintro ⟨hi, h⟩
    exact ⟨by omega, h.symm⟩

/-- Starting at `i` is equivalent to ending at `i + w.length`. -/
theorem mem_startPositions_iff_add_mem_endPositions {S w : List α} {i : ℕ} :
    i ∈ startPositions S w ↔ i + w.length ∈ endPositions S w := by
  rw [mem_startPositions_iff, mem_endPositions_iff]
  constructor
  · rintro ⟨hi, ⟨r, hr⟩⟩
    have hlen : i + w.length ≤ S.length := by
      have := congrArg List.length hr
      simp only [List.length_append, List.length_drop] at this
      omega
    refine ⟨hlen, S.take i, ?_⟩
    have hsplit : S = S.take i ++ w ++ r := by
      calc S = S.take i ++ S.drop i := (List.take_append_drop i S).symm
        _ = S.take i ++ (w ++ r) := by rw [← hr]
        _ = S.take i ++ w ++ r := by rw [List.append_assoc]
    have htake : S.take (i + w.length) = S.take i ++ w := by
      conv_lhs => rw [hsplit]
      rw [List.take_left' (by simp only [List.length_append, List.length_take]; omega)]
    exact htake.symm
  · rintro ⟨hj, ⟨l, hl⟩⟩
    have hlen_l : l.length = i := by
      have := congrArg List.length hl
      simp only [List.length_append, List.length_take] at this
      omega
    refine ⟨by omega, S.drop (i + w.length), ?_⟩
    have hsplit : S = l ++ w ++ S.drop (i + w.length) := by
      calc S = S.take (i + w.length) ++ S.drop (i + w.length) :=
            (List.take_append_drop _ S).symm
        _ = l ++ w ++ S.drop (i + w.length) := by rw [← hl]
    calc w ++ S.drop (i + w.length)
        = (l ++ (w ++ S.drop (i + w.length))).drop l.length := by rw [List.drop_left]
      _ = S.drop i := by rw [hlen_l, ← List.append_assoc, ← hsplit]

/-- `endPositions S w` is the translation of `startPositions S w` by `+ w.length`. -/
theorem endPositions_eq_image_startPositions (S w : List α) :
    endPositions S w = (startPositions S w).image (· + w.length) := by
  ext j
  simp only [Finset.mem_image]
  constructor
  · intro hj
    have hge := endPositions_ge_length hj
    refine ⟨j - w.length, ?_, by omega⟩
    rw [mem_startPositions_iff_add_mem_endPositions, Nat.sub_add_cancel hge]
    exact hj
  · rintro ⟨i, hi, rfl⟩
    exact mem_startPositions_iff_add_mem_endPositions.mp hi

/-- Cardinality of `endPositions S w` equals `occ S w`. -/
theorem card_endPositions_eq_occ (S w : List α) : (endPositions S w).card = occ S w := by
  rw [endPositions_eq_image_startPositions, occ,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]

/-- `w` is a substring of `S` iff `startPositions S w` is nonempty. -/
theorem isSubstr_iff_startPositions_nonempty {S w : List α} :
    IsSubstr S w ↔ (startPositions S w).Nonempty := by
  constructor
  · rintro ⟨u, v, rfl⟩
    refine ⟨u.length, mem_startPositions_iff.mpr ⟨by simp, v, ?_⟩⟩
    rw [List.append_assoc, List.drop_left]
  · rintro ⟨i, hi⟩
    rw [mem_startPositions_iff] at hi
    obtain ⟨r, hr⟩ := hi.2
    refine ⟨S.take i, r, ?_⟩
    calc S.take i ++ w ++ r = S.take i ++ (w ++ r) := List.append_assoc _ _ _
      _ = S.take i ++ S.drop i := by rw [hr]
      _ = S := List.take_append_drop i S

/-- `w` is a substring of `S` iff `0 < occ S w`. -/
theorem isSubstr_iff_occ_pos {S w : List α} : IsSubstr S w ↔ 0 < occ S w := by
  rw [isSubstr_iff_startPositions_nonempty, occ, Finset.card_pos]

/-- `substrFinset S` contains exactly the substrings of `S`. -/
theorem mem_substrFinset_iff {S w : List α} : w ∈ substrFinset S ↔ IsSubstr S w := by
  simp only [substrFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨i, _, len, _, rfl⟩
    exact (List.take_prefix len (S.drop i)).isInfix.trans (List.drop_suffix i S).isInfix
  · intro hw
    obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp hw
    have htake := mem_startPositions_iff_take_drop.mp hi
    exact ⟨i, by omega, w.length, by omega, htake.2⟩

/-- `mrepFinset S` contains exactly the maximal repeats of `S`. -/
theorem mem_mrepFinset_iff {S w : List α} : w ∈ mrepFinset S ↔ IsMaximalRepeat S w := by
  simp only [mrepFinset, Finset.mem_filter, mem_substrFinset_iff, and_iff_right_iff_imp]
  exact fun h ↦ h.1.1

/-- The empty string occurs at every boundary `0, …, S.length`. -/
theorem startPositions_nil (S : List α) : startPositions S [] = Finset.range (S.length + 1) := by
  ext i
  simp [mem_startPositions_iff, Nat.lt_succ_iff]

/-- The empty string has `S.length + 1` occurrences in `S`. -/
theorem occ_nil (S : List α) : occ S [] = S.length + 1 := by
  rw [occ, startPositions_nil, Finset.card_range]

/-- Every non-empty string occurs at most `S.length` times in `S`. -/
theorem occ_le_length_of_ne_nil {S w : List α} (hw : w ≠ []) : occ S w ≤ S.length := by
  have hsub : startPositions S w ⊆ Finset.range S.length := fun i hi ↦
    Finset.mem_range.mpr (startPositions_lt_length_of_ne_nil hi hw)
  rw [occ]
  simpa only [Finset.card_range] using Finset.card_le_card hsub

/-- `a ∈ lChar S w` iff `a :: w` is a substring of `S`. -/
theorem mem_lChar_iff {S w : List α} {a : α} :
    a ∈ lChar S w ↔ IsSubstr S (a :: w) := by
  simp only [lChar, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, ha⟩
    split_ifs at ha with h
    · simp only [Finset.mem_singleton] at ha
      subst ha
      rw [mem_startPositions_iff] at hi
      refine isSubstr_iff_startPositions_nonempty.mpr ⟨i - 1, ?_⟩
      rw [mem_startPositions_iff]
      refine ⟨by omega, ?_⟩
      rw [List.drop_eq_getElem_cons h.2]
      have hsub : i - 1 + 1 = i := by omega
      rw [hsub]
      exact List.cons_prefix_cons.mpr ⟨rfl, hi.2⟩
    · simp at ha
  · intro haw
    obtain ⟨j, hj⟩ := isSubstr_iff_startPositions_nonempty.mp haw
    have hj_lt : j < S.length := startPositions_lt_length_of_ne_nil hj (List.cons_ne_nil a w)
    rw [mem_startPositions_iff] at hj
    rw [List.drop_eq_getElem_cons hj_lt, List.cons_prefix_cons] at hj
    refine ⟨j + 1, mem_startPositions_iff.mpr ⟨by omega, hj.2.2⟩, ?_⟩
    simp only [Nat.zero_lt_succ, Nat.add_sub_cancel, hj_lt, and_self, ↓reduceDIte,
      Finset.mem_singleton, hj.2.1]

/-- `a ∈ rChar S w` iff `w ++ [a]` is a substring of `S`. -/
theorem mem_rChar_iff {S w : List α} {a : α} :
    a ∈ rChar S w ↔ IsSubstr S (w ++ [a]) := by
  simp only [rChar, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, ha⟩
    split_ifs at ha with h
    · simp only [Finset.mem_singleton] at ha
      subst ha
      rw [mem_startPositions_iff] at hi
      obtain ⟨r, hr⟩ := hi.2
      refine isSubstr_iff_startPositions_nonempty.mpr ⟨i, mem_startPositions_iff.mpr ⟨hi.1, ?_⟩⟩
      have hr_ne : r ≠ [] := by
        intro hnil
        subst hnil
        have := congrArg List.length hr
        simp only [List.append_nil, List.length_drop] at this
        omega
      obtain ⟨c, r', rfl⟩ := List.exists_cons_of_ne_nil hr_ne
      have hc : S[i + w.length]'h = c := by
        have hget : (S.drop i)[w.length]'(by simp; omega) =
            (w ++ c :: r')[w.length]'(by simp) := by simp [hr]
        simpa [List.getElem_drop] using hget
      rw [hc]
      refine ⟨r', ?_⟩
      simpa [List.append_assoc] using hr
    · simp at ha
  · intro hwa
    obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp hwa
    have hlen := startPositions_le_length hi
    simp only [List.length_append, List.length_singleton] at hlen
    rw [mem_startPositions_iff] at hi
    obtain ⟨r, hr⟩ := hi.2
    have hwi : i ∈ startPositions S w :=
      mem_startPositions_iff.mpr ⟨by omega, ⟨a :: r, by simpa [List.append_assoc] using hr⟩⟩
    refine ⟨i, hwi, ?_⟩
    have hcond : i + w.length < S.length := by omega
    simp only [hcond, ↓reduceDIte, Finset.mem_singleton]
    have hget : (S.drop i)[w.length]'(by simp; omega) =
        (w ++ [a] ++ r)[w.length]'(by simp) := by simp [hr]
    simpa [List.getElem_drop, List.append_assoc] using hget.symm

/-- Prefix inclusion reverses inclusion of starting-position sets. -/
theorem startPositions_prefix_subset {S x y : List α} (hxy : x <+: y) :
    startPositions S y ⊆ startPositions S x := fun _ hi ↦ by
  rw [mem_startPositions_iff] at hi ⊢
  exact ⟨hi.1, hxy.trans hi.2⟩

/-- Suffix inclusion reverses inclusion of ending-position sets. -/
theorem endPositions_suffix_subset {S x y : List α} (hxy : x <:+ y) :
    endPositions S y ⊆ endPositions S x := fun _ hj ↦ by
  rw [mem_endPositions_iff] at hj ⊢
  exact ⟨hj.1, hxy.trans hj.2⟩

/-- Extending a string on the right cannot increase its occurrence count. -/
theorem occ_le_of_prefix {S x y : List α} (hxy : x <+: y) : occ S y ≤ occ S x :=
  Finset.card_le_card (startPositions_prefix_subset hxy)

/-- Extending a string on the left cannot increase its occurrence count. -/
theorem occ_le_of_suffix {S x y : List α} (hxy : x <:+ y) : occ S y ≤ occ S x := by
  rw [← card_endPositions_eq_occ, ← card_endPositions_eq_occ]
  exact Finset.card_le_card (endPositions_suffix_subset hxy)

/-- Equal occurrence counts force a prefix and its extension to share starting positions. -/
theorem startPositions_eq_of_prefix_of_occ_eq {S x y : List α} (hxy : x <+: y)
    (hocc : occ S y = occ S x) : startPositions S y = startPositions S x :=
  Finset.eq_of_subset_of_card_le (startPositions_prefix_subset hxy) (by rw [← occ, ← occ, hocc])

/-- Equal occurrence counts force a suffix and its extension to share ending positions. -/
theorem endPositions_eq_of_suffix_of_occ_eq {S x y : List α} (hxy : x <:+ y)
    (hocc : occ S y = occ S x) : endPositions S y = endPositions S x :=
  Finset.eq_of_subset_of_card_le (endPositions_suffix_subset hxy)
    (by rw [card_endPositions_eq_occ, card_endPositions_eq_occ, hocc])

/-- Every right-extension character of `y` is also a right-extension character of any suffix `x`. -/
theorem rChar_subset_of_suffix {S x y : List α} (hxy : x <:+ y) : rChar S y ⊆ rChar S x := by
  intro a ha
  rw [mem_rChar_iff] at ha ⊢
  obtain ⟨u, rfl⟩ := hxy
  obtain ⟨p, q, hpq⟩ := ha
  exact ⟨p ++ u, q, by simpa [List.append_assoc] using hpq⟩

/-- Every left-extension character of `y` is also a left-extension character of any prefix `x`. -/
theorem lChar_subset_of_prefix {S x y : List α} (hxy : x <+: y) : lChar S y ⊆ lChar S x := by
  intro a ha
  rw [mem_lChar_iff] at ha ⊢
  obtain ⟨v, rfl⟩ := hxy
  obtain ⟨p, q, hpq⟩ := ha
  exact ⟨p, v ++ q, by simpa [List.append_assoc] using hpq⟩

/-- Strings with identical ending positions have identical right-extension character sets. -/
theorem rChar_eq_of_endPositions_eq {S x y : List α}
    (h : endPositions S x = endPositions S y) : rChar S x = rChar S y := by
  ext a
  rw [mem_rChar_iff, mem_rChar_iff]
  have aux : ∀ w : List α, IsSubstr S (w ++ [a]) ↔
      ∃ j ∈ endPositions S w, ∃ hj : j < S.length, S[j]'hj = a := by
    intro w
    constructor
    · intro hwa
      obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp hwa
      have hlen := startPositions_le_length hi
      simp only [List.length_append, List.length_singleton] at hlen
      rw [mem_startPositions_iff] at hi
      obtain ⟨r, hr⟩ := hi.2
      have hwi : i ∈ startPositions S w :=
        mem_startPositions_iff.mpr ⟨by omega, ⟨a :: r, by simpa [List.append_assoc] using hr⟩⟩
      refine ⟨i + w.length, mem_startPositions_iff_add_mem_endPositions.mp hwi, by omega, ?_⟩
      have hget : (S.drop i)[w.length]'(by simp; omega) =
          (w ++ [a] ++ r)[w.length]'(by simp) := by simp [hr]
      simpa [List.getElem_drop, List.append_assoc] using hget
    · rintro ⟨j, hj, hjlt, hja⟩
      have hge := endPositions_ge_length hj
      have hi : j - w.length ∈ startPositions S w := by
        rw [mem_startPositions_iff_add_mem_endPositions, Nat.sub_add_cancel hge]
        exact hj
      exact mem_rChar_iff.mp (by
        simp only [rChar, Finset.mem_biUnion]
        refine ⟨j - w.length, hi, ?_⟩
        have hsub : j - w.length + w.length = j := Nat.sub_add_cancel hge
        have hcond : j - w.length + w.length < S.length := by omega
        simp only [hcond, ↓reduceDIte, Finset.mem_singleton]
        exact (hja.symm.trans (by congr 1; exact hsub.symm)))
  rw [aux x, aux y, h]

/-- Strings with identical starting positions have identical left-extension character sets. -/
theorem lChar_eq_of_startPositions_eq {S x y : List α}
    (h : startPositions S x = startPositions S y) : lChar S x = lChar S y := by
  simp only [lChar, h]

/-! ## Reversal duality -/

/-- Starting positions in `S.reverse` correspond to reversed ending positions in `S`. -/
theorem mem_startPositions_reverse_iff {S w : List α} {i : ℕ} :
    i ∈ startPositions S.reverse w.reverse ↔
      i ≤ S.length ∧ S.length - i ∈ endPositions S w := by
  rw [mem_startPositions_iff, mem_endPositions_iff, List.length_reverse]
  constructor
  · rintro ⟨hi, hpre⟩
    refine ⟨hi, by omega, ?_⟩
    have hrev : w <:+ (S.reverse.drop i).reverse := List.reverse_prefix.mp (by simpa using hpre)
    simpa only [List.reverse_drop, List.length_reverse, List.reverse_reverse] using hrev
  · rintro ⟨hi, _, hsuf⟩
    refine ⟨hi, ?_⟩
    have hrev : w.reverse <+: (S.take (S.length - i)).reverse :=
      List.reverse_prefix.mpr (by simpa only [List.reverse_reverse] using hsuf)
    have hdrop : (S.take (S.length - i)).reverse = S.reverse.drop i := by
      have h1 := congrArg List.reverse (List.reverse_drop (l := S.reverse) (i := i))
      simpa only [List.length_reverse, List.reverse_reverse] using h1.symm
    rwa [hdrop] at hrev

/-- Occurrence counts are invariant under string reversal. -/
theorem occ_reverse (S w : List α) : occ S.reverse w.reverse = occ S w := by
  rw [occ, ← card_endPositions_eq_occ]
  refine Finset.card_bij (fun i _ ↦ S.length - i) ?_ ?_ ?_
  · intro i hi
    exact (mem_startPositions_reverse_iff.mp hi).2
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (mem_startPositions_reverse_iff.mp hi₁).1
    have h2 := (mem_startPositions_reverse_iff.mp hi₂).1
    omega
  · intro j hj
    have hjle := (mem_endPositions_iff.mp hj).1
    refine ⟨S.length - j, mem_startPositions_reverse_iff.mpr ⟨by omega, ?_⟩, by omega⟩
    rwa [Nat.sub_sub_self hjle]

/-- Left extensions in `S^R` equal right extensions in `S`. -/
theorem lChar_reverse (S w : List α) : lChar S.reverse w.reverse = rChar S w := by
  ext a
  rw [mem_lChar_iff, mem_rChar_iff, ← isSubstr_reverse_iff (S := S) (w := w ++ [a])]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]

/-- Right extensions in `S^R` equal left extensions in `S`. -/
theorem rChar_reverse (S w : List α) : rChar S.reverse w.reverse = lChar S w := by
  have := lChar_reverse S.reverse w.reverse
  simpa only [List.reverse_reverse] using this.symm

/-- Left-maximality in `S^R` is equivalent to right-maximality in `S`. -/
theorem isLeftMaximal_reverse_iff {S w : List α} :
    IsLeftMaximal S.reverse w.reverse ↔ IsRightMaximal S w := by
  simp only [IsLeftMaximal, IsRightMaximal, isSubstr_reverse_iff, lChar_reverse]

/-- Right-maximality in `S^R` is equivalent to left-maximality in `S`. -/
theorem isRightMaximal_reverse_iff {S w : List α} :
    IsRightMaximal S.reverse w.reverse ↔ IsLeftMaximal S w := by
  simp only [IsLeftMaximal, IsRightMaximal, isSubstr_reverse_iff, rChar_reverse]

/-- Maximal repeats of `S^R` are precisely the reversals of maximal repeats of `S`. -/
theorem isMaximalRepeat_reverse_iff {S w : List α} :
    IsMaximalRepeat S.reverse w.reverse ↔ IsMaximalRepeat S w := by
  simp only [IsMaximalRepeat, isLeftMaximal_reverse_iff, isRightMaximal_reverse_iff, and_comm]

/-- `MRep(S^R) = { w^R | w ∈ MRep(S) }`. -/
theorem mrepFinset_reverse (S : List α) :
    mrepFinset S.reverse = (mrepFinset S).image List.reverse := by
  ext w
  simp only [mem_mrepFinset_iff, Finset.mem_image]
  constructor
  · intro hw
    refine ⟨w.reverse, ?_, List.reverse_reverse w⟩
    exact isMaximalRepeat_reverse_iff.mp (by simpa only [List.reverse_reverse] using hw)
  · rintro ⟨u, hu, rfl⟩
    exact isMaximalRepeat_reverse_iff.mpr hu

/-- `e_R(S^R) = e_L(S)` (Section 2, Preliminaries). -/
theorem eR_reverse_eq_eL (S : List α) : eR S.reverse = eL S := by
  rw [eR, eL, mrepFinset_reverse,
    Finset.sum_image (fun _ _ _ _ h ↦ List.reverse_injective h)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [rChar_reverse]

/-- `e_L(S^R) = e_R(S)`. -/
theorem eL_reverse_eq_eR (S : List α) : eL S.reverse = eR S := by
  have := eR_reverse_eq_eL S.reverse
  simpa only [List.reverse_reverse] using this.symm

/-- `2 * |MRep(S)| ≤ e_L(S)` for every string `S`. -/
theorem two_mul_card_mrep_le_eL (S : List α) : 2 * (mrepFinset S).card ≤ eL S := by
  unfold eL
  calc 2 * (mrepFinset S).card
      = ∑ _w ∈ mrepFinset S, 2 := by rw [Finset.sum_const_nat (fun _ _ ↦ rfl), mul_comm]
    _ ≤ ∑ w ∈ mrepFinset S, (lChar S w).card :=
        Finset.sum_le_sum fun w hw ↦ (mem_mrepFinset_iff.mp hw).1.2

/-- Every left-extension character of a substring of `S` occurs in `S`. -/
theorem lChar_subset_toFinset (S w : List α) : lChar S w ⊆ S.toFinset := by
  intro a ha
  rw [mem_lChar_iff] at ha
  have ha_sub : [a] <:+: S :=
    (List.prefix_iff_eq_take.mpr (by simp : [a] = (a :: w).take 1)).isInfix.trans ha
  exact List.mem_toFinset.mpr (singleton_isSubstr_iff.mp ha_sub)

/-- The number of left-extension characters of `w` is at most `S.length`. -/
theorem card_lChar_le_length (S w : List α) : (lChar S w).card ≤ S.length :=
  (Finset.card_le_card (lChar_subset_toFinset S w)).trans (List.toFinset_card_le S)

/-! ## Right, left, and bidirectional closures -/

/-- Candidate right-extensions of `x` in `S` preserving `occ_S(x)`. -/
def rightExtCandidates (S x : List α) : Finset (List α) :=
  (substrFinset S).filter fun y ↦ x <+: y ∧ occ S y = occ S x

/-- Candidate left-extensions of `x` in `S` preserving `occ_S(x)`. -/
def leftExtCandidates (S x : List α) : Finset (List α) :=
  (substrFinset S).filter fun y ↦ x <:+ y ∧ occ S y = occ S x

omit [DecidableEq α] in
/-- Auxiliary: pick a longest string in a finite set (returning fallback `x` if empty). -/
noncomputable def longestIn (x : List α) (fs : Finset (List α)) : List α :=
  (fs.toList.mergeSort (fun u v ↦ decide (v.length ≤ u.length))).headD x

/-- The right-closure `x⃗` of `x` in `S`: the longest extension `y` with `x <+: y` and
`occ_S(y) = occ_S(x)`. -/
noncomputable def rightClosure (S x : List α) : List α :=
  longestIn x (rightExtCandidates S x)

/-- The left-closure `x⃖` of `x` in `S`: the longest extension `y` with `x <:+ y` and
`occ_S(y) = occ_S(x)`. -/
noncomputable def leftClosure (S x : List α) : List α :=
  longestIn x (leftExtCandidates S x)

/-- The bidirectional closure `x⃡ = leftClosure S (rightClosure S x)`. -/
noncomputable def bothClosure (S x : List α) : List α :=
  leftClosure S (rightClosure S x)

/-- Unfolding identity for `bothClosure`. -/
theorem bothClosure_eq (S x : List α) :
    bothClosure S x = leftClosure S (rightClosure S x) := by rfl

omit [DecidableEq α] in
private theorem longestIn_spec {x : List α} {fs : Finset (List α)} (hne : fs.Nonempty) :
    longestIn x fs ∈ fs ∧ ∀ y ∈ fs, y.length ≤ (longestIn x fs).length := by
  classical
  unfold longestIn
  set l := fs.toList.mergeSort (fun u v ↦ decide (v.length ≤ u.length))
  have hperm : l.Perm fs.toList := List.mergeSort_perm _ _
  have hl_ne : l ≠ [] := by
    intro hnil
    have hlen := hperm.length_eq
    rw [hnil, List.length_nil, Finset.length_toList] at hlen
    exact (Finset.card_pos.mpr hne).ne hlen
  obtain ⟨hd, tl, hdt⟩ := List.exists_cons_of_ne_nil hl_ne
  have hpw : l.Pairwise (fun u v ↦ v.length ≤ u.length) := by
    have hpw' := List.pairwise_mergeSort (l := fs.toList)
      (le := fun u v ↦ decide (v.length ≤ u.length))
      (fun _ _ _ hab hbc ↦
        decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
      (fun a b ↦ by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total b.length a.length)
    exact hpw'.imp fun h ↦ of_decide_eq_true h
  rw [hdt, List.headD_cons]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · have hmem : hd ∈ fs.toList := hperm.subset (by simp [hdt])
    exact Finset.mem_toList.mp hmem
  · have hymem : y ∈ hd :: tl := hdt ▸ hperm.symm.subset (Finset.mem_toList.mpr hy)
    rcases List.mem_cons.mp hymem with rfl | hytl
    · exact le_rfl
    · rw [hdt, List.pairwise_cons] at hpw
      exact hpw.1 y hytl

/-- Characterization of membership in `rightExtCandidates S x`. -/
theorem mem_rightExtCandidates_iff {S x y : List α} :
    y ∈ rightExtCandidates S x ↔ IsSubstr S y ∧ x <+: y ∧ occ S y = occ S x := by
  simp [rightExtCandidates, mem_substrFinset_iff]

/-- Characterization of membership in `leftExtCandidates S x`. -/
theorem mem_leftExtCandidates_iff {S x y : List α} :
    y ∈ leftExtCandidates S x ↔ IsSubstr S y ∧ x <:+ y ∧ occ S y = occ S x := by
  simp [leftExtCandidates, mem_substrFinset_iff]

/-- `rightClosure S x` lies in `rightExtCandidates S x` for any substring `x`. -/
theorem rightClosure_mem_candidates {S x : List α} (hx : IsSubstr S x) :
    rightClosure S x ∈ rightExtCandidates S x := by
  have hne : (rightExtCandidates S x).Nonempty :=
    ⟨x, mem_rightExtCandidates_iff.mpr ⟨hx, List.prefix_refl x, rfl⟩⟩
  exact (longestIn_spec hne).1

/-- `x` is a prefix of `rightClosure S x`. -/
theorem prefix_rightClosure {S x : List α} (hx : IsSubstr S x) :
    x <+: rightClosure S x :=
  (mem_rightExtCandidates_iff.mp (rightClosure_mem_candidates hx)).2.1

/-- `rightClosure S x` has the same occurrence count as `x`. -/
theorem occ_rightClosure {S x : List α} (hx : IsSubstr S x) :
    occ S (rightClosure S x) = occ S x :=
  (mem_rightExtCandidates_iff.mp (rightClosure_mem_candidates hx)).2.2

/-- `rightClosure S x` is a substring of `S`. -/
theorem isSubstr_rightClosure {S x : List α} (hx : IsSubstr S x) :
    IsSubstr S (rightClosure S x) :=
  (mem_rightExtCandidates_iff.mp (rightClosure_mem_candidates hx)).1

/-- `rightClosure S x` has the same starting positions as `x`. -/
theorem startPositions_rightClosure {S x : List α} (hx : IsSubstr S x) :
    startPositions S (rightClosure S x) = startPositions S x :=
  startPositions_eq_of_prefix_of_occ_eq (prefix_rightClosure hx) (occ_rightClosure hx)

/-- `rightClosure S x` maximizes length among right-extensions with the same occurrence count. -/
theorem length_le_length_rightClosure {S x y : List α} (hx : IsSubstr S x)
    (hy : IsSubstr S y) (hxy : x <+: y) (hocc : occ S y = occ S x) :
    y.length ≤ (rightClosure S x).length := by
  have hne : (rightExtCandidates S x).Nonempty :=
    ⟨x, mem_rightExtCandidates_iff.mpr ⟨hx, List.prefix_refl x, rfl⟩⟩
  exact (longestIn_spec hne).2 y (mem_rightExtCandidates_iff.mpr ⟨hy, hxy, hocc⟩)

/-- `leftClosure S x` lies in `leftExtCandidates S x` for any substring `x`. -/
theorem leftClosure_mem_candidates {S x : List α} (hx : IsSubstr S x) :
    leftClosure S x ∈ leftExtCandidates S x := by
  have hne : (leftExtCandidates S x).Nonempty :=
    ⟨x, mem_leftExtCandidates_iff.mpr ⟨hx, List.suffix_refl x, rfl⟩⟩
  exact (longestIn_spec hne).1

/-- `x` is a suffix of `leftClosure S x`. -/
theorem suffix_leftClosure {S x : List α} (hx : IsSubstr S x) :
    x <:+ leftClosure S x :=
  (mem_leftExtCandidates_iff.mp (leftClosure_mem_candidates hx)).2.1

/-- `leftClosure S x` has the same occurrence count as `x`. -/
theorem occ_leftClosure {S x : List α} (hx : IsSubstr S x) :
    occ S (leftClosure S x) = occ S x :=
  (mem_leftExtCandidates_iff.mp (leftClosure_mem_candidates hx)).2.2

/-- `leftClosure S x` is a substring of `S`. -/
theorem isSubstr_leftClosure {S x : List α} (hx : IsSubstr S x) :
    IsSubstr S (leftClosure S x) :=
  (mem_leftExtCandidates_iff.mp (leftClosure_mem_candidates hx)).1

/-- `leftClosure S x` has the same ending positions as `x`. -/
theorem endPositions_leftClosure {S x : List α} (hx : IsSubstr S x) :
    endPositions S (leftClosure S x) = endPositions S x :=
  endPositions_eq_of_suffix_of_occ_eq (suffix_leftClosure hx) (occ_leftClosure hx)

/-- `leftClosure S x` maximizes length among left-extensions with the same occurrence count. -/
theorem length_le_length_leftClosure {S x y : List α} (hx : IsSubstr S x)
    (hy : IsSubstr S y) (hxy : x <:+ y) (hocc : occ S y = occ S x) :
    y.length ≤ (leftClosure S x).length := by
  have hne : (leftExtCandidates S x).Nonempty :=
    ⟨x, mem_leftExtCandidates_iff.mpr ⟨hx, List.suffix_refl x, rfl⟩⟩
  exact (longestIn_spec hne).2 y (mem_leftExtCandidates_iff.mpr ⟨hy, hxy, hocc⟩)

/-- Any two strings in `rightExtCandidates S x` are comparable by prefix according to length. -/
theorem rightExtCandidates_prefix_of_length_le {S x y₁ y₂ : List α} (hx : IsSubstr S x)
    (hy₁ : y₁ ∈ rightExtCandidates S x) (hy₂ : y₂ ∈ rightExtCandidates S x)
    (hlen : y₁.length ≤ y₂.length) : y₁ <+: y₂ := by
  obtain ⟨_, hxy₁, hocc₁⟩ := mem_rightExtCandidates_iff.mp hy₁
  obtain ⟨_, hxy₂, hocc₂⟩ := mem_rightExtCandidates_iff.mp hy₂
  have hsp₁ := startPositions_eq_of_prefix_of_occ_eq hxy₁ hocc₁
  have hsp₂ := startPositions_eq_of_prefix_of_occ_eq hxy₂ hocc₂
  obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp hx
  have h1 := (mem_startPositions_iff.mp (hsp₁ ▸ hi)).2
  have h2 := (mem_startPositions_iff.mp (hsp₂ ▸ hi)).2
  rw [List.prefix_iff_eq_take] at h1 h2 ⊢
  rw [h2, List.take_take, Nat.min_eq_left hlen, ← h1]

/-- Any two strings in `leftExtCandidates S x` are comparable by suffix according to length. -/
theorem leftExtCandidates_suffix_of_length_le {S x y₁ y₂ : List α} (hx : IsSubstr S x)
    (hy₁ : y₁ ∈ leftExtCandidates S x) (hy₂ : y₂ ∈ leftExtCandidates S x)
    (hlen : y₁.length ≤ y₂.length) : y₁ <:+ y₂ := by
  obtain ⟨_, hxy₁, hocc₁⟩ := mem_leftExtCandidates_iff.mp hy₁
  obtain ⟨_, hxy₂, hocc₂⟩ := mem_leftExtCandidates_iff.mp hy₂
  have hep₁ := endPositions_eq_of_suffix_of_occ_eq hxy₁ hocc₁
  have hep₂ := endPositions_eq_of_suffix_of_occ_eq hxy₂ hocc₂
  obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp hx
  have hj : i + x.length ∈ endPositions S x := mem_startPositions_iff_add_mem_endPositions.mp hi
  have h1 := (mem_endPositions_iff.mp (hep₁ ▸ hj)).2
  have h2 := (mem_endPositions_iff.mp (hep₂ ▸ hj)).2
  have hr1 : y₁.reverse <+: (S.take (i + x.length)).reverse := List.reverse_prefix.mpr (by simpa)
  have hr2 : y₂.reverse <+: (S.take (i + x.length)).reverse := List.reverse_prefix.mpr (by simpa)
  rw [List.prefix_iff_eq_take] at hr1 hr2
  have hpre : y₁.reverse <+: y₂.reverse := by
    rw [List.prefix_iff_eq_take, hr2, List.take_take, List.length_reverse,
      Nat.min_eq_left (by simpa using hlen), ← List.length_reverse (as := y₁), ← hr1]
  exact List.reverse_prefix.mp (by simpa using hpre)

/-- Every candidate right-extension preserving `occ_S(x)` is a prefix of `rightClosure S x`. -/
theorem prefix_rightClosure_of_mem {S x y : List α} (hx : IsSubstr S x)
    (hy : IsSubstr S y) (hxy : x <+: y) (hocc : occ S y = occ S x) :
    y <+: rightClosure S x :=
  rightExtCandidates_prefix_of_length_le hx
    (mem_rightExtCandidates_iff.mpr ⟨hy, hxy, hocc⟩)
    (rightClosure_mem_candidates hx)
    (length_le_length_rightClosure hx hy hxy hocc)

/-- Every candidate left-extension preserving `occ_S(x)` is a suffix of `leftClosure S x`. -/
theorem suffix_leftClosure_of_mem {S x y : List α} (hx : IsSubstr S x)
    (hy : IsSubstr S y) (hxy : x <:+ y) (hocc : occ S y = occ S x) :
    y <:+ leftClosure S x :=
  leftExtCandidates_suffix_of_length_le hx
    (mem_leftExtCandidates_iff.mpr ⟨hy, hxy, hocc⟩)
    (leftClosure_mem_candidates hx)
    (length_le_length_leftClosure hx hy hxy hocc)

/-- `rightClosure` and `leftClosure` are dual under string reversal. -/
theorem rightClosure_reverse {S x : List α} (hx : IsSubstr S x) :
    rightClosure S.reverse x.reverse = (leftClosure S x).reverse := by
  have hxR : IsSubstr S.reverse x.reverse := isSubstr_reverse_iff.mpr hx
  have h1 : (leftClosure S x).reverse <+: rightClosure S.reverse x.reverse :=
    prefix_rightClosure_of_mem hxR
      (isSubstr_reverse_iff.mpr (isSubstr_leftClosure hx))
      (List.reverse_prefix.mpr (by simpa using suffix_leftClosure hx))
      (by rw [occ_reverse, occ_leftClosure hx, occ_reverse])
  have hsuf_rev : x <:+ (rightClosure S.reverse x.reverse).reverse := by
    have hpre := prefix_rightClosure hxR
    have := List.reverse_suffix.mpr (by simpa only [List.reverse_reverse] using hpre)
    simpa only [List.reverse_reverse] using this
  have h2 : (rightClosure S.reverse x.reverse).reverse <:+ leftClosure S x :=
    suffix_leftClosure_of_mem hx
      (isSubstr_reverse_iff.mp (by simpa using isSubstr_rightClosure hxR))
      hsuf_rev
      (by
        have ho := occ_rightClosure hxR
        rw [occ_reverse] at ho
        rwa [← occ_reverse, List.reverse_reverse])
  have hlen1 := h1.length_le
  have hlen2 := h2.length_le
  simp only [List.length_reverse] at hlen1 hlen2
  exact (List.IsPrefix.eq_of_length h1 (by simp; omega)).symm

/-- `leftClosure` in `S^R` equals the reversal of `rightClosure` in `S`. -/
theorem leftClosure_reverse {S x : List α} (hx : IsSubstr S x) :
    leftClosure S.reverse x.reverse = (rightClosure S x).reverse := by
  have h := rightClosure_reverse (S := S.reverse) (x := x.reverse) (isSubstr_reverse_iff.mpr hx)
  simpa only [List.reverse_reverse] using (congrArg List.reverse h).symm

/-- If `x` is already right-maximal in `S`, then `rightClosure S x = x`. -/
theorem rightClosure_eq_self_of_isRightMaximal {S x : List α} (hx : IsRightMaximal S x) :
    rightClosure S x = x := by
  have hpre := prefix_rightClosure hx.1
  obtain ⟨v, hv⟩ := hpre
  cases v with
  | nil => simp [← hv]
  | cons c v' =>
    exfalso
    have hsp := startPositions_rightClosure hx.1
    have hall : ∀ a ∈ rChar S x, a = c := by
      intro a ha
      rw [mem_rChar_iff] at ha
      obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp ha
      have hxi : i ∈ startPositions S x :=
        startPositions_prefix_subset (List.prefix_append x [a]) hi
      have hri : i ∈ startPositions S (rightClosure S x) := hsp.symm ▸ hxi
      have h1 := (mem_startPositions_iff.mp hi).2
      have h2 := (mem_startPositions_iff.mp hri).2
      rw [← hv] at h2
      obtain ⟨r₁, hr₁⟩ := h1
      obtain ⟨r₂, hr₂⟩ := h2
      have heq : (x ++ [a]) ++ r₁ = (x ++ c :: v') ++ r₂ := hr₁.trans hr₂.symm
      rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at heq
      exact (List.cons.inj heq).1
    have hcard : (rChar S x).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
      (hall a ha).trans (hall b hb).symm
    have := hx.2
    omega

/-- If `x` is already left-maximal in `S`, then `leftClosure S x = x`. -/
theorem leftClosure_eq_self_of_isLeftMaximal {S x : List α} (hx : IsLeftMaximal S x) :
    leftClosure S x = x := by
  have h := rightClosure_eq_self_of_isRightMaximal (isRightMaximal_reverse_iff.mpr hx)
  rw [rightClosure_reverse hx.1] at h
  exact List.reverse_injective h

/-- Right-closure is uniquely characterized among right-maximal extensions with equal `occ`. -/
theorem eq_rightClosure_of_isRightMaximal {S x y : List α} (hx : IsSubstr S x)
    (hy : IsRightMaximal S y) (hxy : x <+: y) (hocc : occ S y = occ S x) :
    y = rightClosure S x := by
  have hpre : y <+: rightClosure S x := prefix_rightClosure_of_mem hx hy.1 hxy hocc
  have hocc' : occ S (rightClosure S x) = occ S y := (occ_rightClosure hx).trans hocc.symm
  have hrc : rightClosure S x <+: rightClosure S y :=
    prefix_rightClosure_of_mem hy.1 (isSubstr_rightClosure hx) hpre hocc'
  rw [rightClosure_eq_self_of_isRightMaximal hy] at hrc
  exact List.IsPrefix.eq_of_length hpre (le_antisymm hpre.length_le hrc.length_le)

/-- Left-closure is uniquely characterized among left-maximal extensions with equal `occ`. -/
theorem eq_leftClosure_of_isLeftMaximal {S x y : List α} (hx : IsSubstr S x)
    (hy : IsLeftMaximal S y) (hxy : x <:+ y) (hocc : occ S y = occ S x) :
    y = leftClosure S x := by
  have h := eq_rightClosure_of_isRightMaximal (S := S.reverse) (x := x.reverse) (y := y.reverse)
    (isSubstr_reverse_iff.mpr hx) (isRightMaximal_reverse_iff.mpr hy)
    (List.reverse_prefix.mpr (by simpa using hxy)) (by rw [occ_reverse, occ_reverse, hocc])
  rw [rightClosure_reverse hx] at h
  exact List.reverse_injective h

end BasicStringology

end Papers.arxiv_2607_01636
