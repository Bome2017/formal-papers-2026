module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiharu Minematsu, Shunsuke Inenaga,
   "Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees",
   arXiv:2607.00389, https://arxiv.org/abs/2607.00389. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import CslibFrontier.Foundations.Data.List.Lex
public import Mathlib.Data.List.Lex

/-!
# Strings, Implicit Suffixes, and Periodic Representatives

Core string definitions and Section 3 results from Minematsu and Inenaga,
*Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees* (`arXiv:2607.00389`).

We use zero-based indexing on a window string `S : List α` of length `d = S.length`, so position
`i < S.length` corresponds to the paper's one-based position `i + 1 ∈ {1, ..., d}` and suffix
`S.drop i` corresponds to `S[i+1..d]` of length `d - i`. In particular, for any implicit suffix
start `a` and descendant leaf `L < a`, the period `π = a - L` and representative formula
`ρ(i) = L + ((i - a) % π)` match the paper verbatim up to the uniform index shift.

## Main definitions

* `lce`: longest common extension of suffixes starting at positions `i` and `j`, reusing
  `List.lcpLen`.
* `kmer`, `IsValidKmerPos`, `kmerEquiv`: length-`k` substrings and the `≡_k` equivalence relation.
* `IsLeftmostMinimizer`, `leftmostMinimizer`: specification and computable finder for the leftmost
  lexicographically smallest `k`-mer in a window.
* `slideWindow`, `winStart`, `currentWindow`, `IsActiveKmerPos`, `leftmostMinimizerAbs`:
  sliding-window stream conventions with absolute stream positions.
* `IsImplicit`, `IsLeafRepresented`, `firstImplicit`: implicit vs. leaf-represented suffixes in a
  no-end-marker suffix tree, and the initial position `a` of the longest implicit suffix.
* `periodicRep`, `repMap`: the periodic representative maps `ρ` and `λ`.

## Main results

* `isImplicit_of_le`, `isImplicit_iff_firstImplicit_le`: the suffix-chain property of implicit
  suffixes (`main.tex`, Section 3).
* `exists_descendant_leaf_of_implicit`: existence of an active descendant leaf `L < a` below the
  longest implicit suffix.
* `induced_period`: Lemma 1 (`lem:period`, `main.tex:212-215`), proving
  `IsPeriod (S.drop L) (a - L)` via `Cslib.Algorithms.Lean.KMP.isProperBorderLen_iff_isPeriod`.
* `representative_leaf`: Lemma 2 (`lem:representative`, `main.tex:235-242`), proving
  `S.drop i <+: S.drop (periodicRep a L i)` for every implicit suffix `i`.
* `repMap_spec`: `repMap a L i` is always a leaf-represented position whose suffix extends
  `S.drop i`.
-/

public section

namespace Papers.arxiv_2607_00389

open Cslib.Algorithms.Lean.KMP

universe u

variable {α : Type u}

/-! ## LCE, k-mers, and lexicographic minimizers -/

/-- Longest common extension `LCE(i, j) = LCP(S[i..], S[j..])` in window `S`
(`main.tex:169-172`). -/
@[expose] def lce [DecidableEq α] (S : List α) (i j : ℕ) : ℕ :=
  List.lcpLen (S.drop i) (S.drop j)

/-- Expressing `lce S i j` as the LCP length of the suffixes `S.drop i` and `S.drop j`. -/
theorem lce_eq_lcpLen [DecidableEq α] (S : List α) (i j : ℕ) :
    lce S i j = List.lcpLen (S.drop i) (S.drop j) := by
  rfl

/-- Symmetry of `lce`. -/
theorem lce_comm [DecidableEq α] (S : List α) (i j : ℕ) : lce S i j = lce S j i :=
  List.lcpLen_comm (S.drop i) (S.drop j)

/-- `lce S i i` equals the length of the suffix `S.drop i`. -/
@[simp] theorem lce_self [DecidableEq α] (S : List α) (i : ℕ) :
    lce S i i = S.length - i := by
  simp only [lce, List.lcpLen_self, List.length_drop]

/-- `lce S i j` is bounded by the length of the first suffix. -/
theorem lce_le_left [DecidableEq α] (S : List α) (i j : ℕ) :
    lce S i j ≤ S.length - i := by
  simpa only [lce, List.length_drop] using List.lcpLen_le_length_left (S.drop i) (S.drop j)

/-- `lce S i j` is bounded by the length of the second suffix. -/
theorem lce_le_right [DecidableEq α] (S : List α) (i j : ℕ) :
    lce S i j ≤ S.length - j := by
  simpa only [lce, List.length_drop] using List.lcpLen_le_length_right (S.drop i) (S.drop j)

/-- Characterization of `m ≤ lce S i j` via length-`m` prefixes of the suffixes. -/
theorem le_lce_iff [DecidableEq α] {S : List α} {i j m : ℕ} :
    m ≤ lce S i j ↔
      m ≤ S.length - i ∧ m ≤ S.length - j ∧ (S.drop i).take m = (S.drop j).take m := by
  simpa only [lce, List.length_drop] using
    (List.le_lcpLen_iff (u := S.drop i) (v := S.drop j) (k := m))

/-- The `k`-mer starting at zero-based position `i` in `S` (`main.tex:193`). -/
@[expose] def kmer (S : List α) (k i : ℕ) : List α :=
  (S.drop i).take k

/-- Expressing `kmer S k i` as the length-`k` prefix of suffix `S.drop i`. -/
theorem kmer_eq_take_drop (S : List α) (k i : ℕ) :
    kmer S k i = (S.drop i).take k := by
  rfl

/-- Position `i` is a valid `k`-mer start position in `S` (`P_k(S)`, `main.tex:193,508`). -/
@[expose] def IsValidKmerPos (S : List α) (k i : ℕ) : Prop :=
  0 < k ∧ i + k ≤ S.length

instance (S : List α) (k i : ℕ) : Decidable (IsValidKmerPos S k i) :=
  inferInstanceAs (Decidable (0 < k ∧ i + k ≤ S.length))

/-- The length of a valid `k`-mer is `k`. -/
theorem length_kmer {S : List α} {k i : ℕ} (hi : IsValidKmerPos S k i) :
    (kmer S k i).length = k := by
  simp only [kmer, List.length_take, List.length_drop]
  have := hi.2
  omega

/-- A `k`-mer is a prefix of its suffix. -/
theorem kmer_prefix_drop (S : List α) (k i : ℕ) : kmer S k i <+: S.drop i :=
  List.take_prefix k (S.drop i)

/-- The `≡_k` equivalence relation on `k`-mer positions (`main.tex:510-515`). -/
@[expose] def kmerEquiv (S : List α) (k i j : ℕ) : Prop :=
  kmer S k i = kmer S k j

/-- Equivalence of `kmerEquiv S k i j` with equality of the `k`-mers at `i` and `j`. -/
theorem kmerEquiv_iff_eq (S : List α) (k i j : ℕ) :
    kmerEquiv S k i j ↔ kmer S k i = kmer S k j := by
  rfl

instance [DecidableEq α] (S : List α) (k i j : ℕ) : Decidable (kmerEquiv S k i j) :=
  inferInstanceAs (Decidable (kmer S k i = kmer S k j))

/-- Position `p` is the leftmost lexicographic `k`-mer minimizer of `S` (`main.tex:194`). -/
@[expose] def IsLeftmostMinimizer [LinearOrder α] (S : List α) (k p : ℕ) : Prop :=
  IsValidKmerPos S k p ∧
    (∀ q, IsValidKmerPos S k q → kmer S k p ≤ kmer S k q) ∧
    (∀ q, IsValidKmerPos S k q → kmer S k q = kmer S k p → p ≤ q)

/-- Uniqueness of the leftmost lexicographic minimizer. -/
theorem IsLeftmostMinimizer.unique [LinearOrder α] {S : List α} {k p q : ℕ}
    (hp : IsLeftmostMinimizer S k p) (hq : IsLeftmostMinimizer S k q) : p = q := by
  have heq : kmer S k p = kmer S k q := le_antisymm (hp.2.1 q hq.1) (hq.2.1 p hp.1)
  exact le_antisymm (hp.2.2 q hq.1 heq.symm) (hq.2.2 p hp.1 heq)

/-- Helper selecting the leftmost lexicographic minimizer from a list of candidate positions. -/
private def minPosLoop [LinearOrder α] (S : List α) (k : ℕ) : List ℕ → Option ℕ
  | [] => none
  | p :: ps =>
    match minPosLoop S k ps with
    | none => some p
    | some q => if kmer S k p ≤ kmer S k q then some p else some q

private theorem minPosLoop_eq_none_iff [LinearOrder α] (S : List α) (k : ℕ) (ps : List ℕ) :
    minPosLoop S k ps = none ↔ ps = [] := by
  cases ps with
  | nil => simp [minPosLoop]
  | cons p ps =>
    simp only [minPosLoop, List.cons_ne_nil, iff_false]
    cases minPosLoop S k ps with
    | none => simp
    | some q => dsimp only; split_ifs <;> simp

private theorem minPosLoop_spec [LinearOrder α] (S : List α) (k : ℕ) :
    ∀ (ps : List ℕ) (p : ℕ), ps.Pairwise (· < ·) → minPosLoop S k ps = some p →
      p ∈ ps ∧ (∀ q ∈ ps, kmer S k p ≤ kmer S k q) ∧
        (∀ q ∈ ps, kmer S k q = kmer S k p → p ≤ q)
  | [], _, _, h => by simp [minPosLoop] at h
  | a :: ps, p, hpair, h => by
    rw [List.pairwise_cons] at hpair
    rcases hpair with ⟨hlt, hpair'⟩
    simp only [minPosLoop] at h
    cases hrec : minPosLoop S k ps with
    | none =>
      rw [hrec] at h
      have hps : ps = [] := (minPosLoop_eq_none_iff S k ps).mp hrec
      subst hps
      injection h with hp
      subst hp
      refine ⟨by simp, ?_, ?_⟩
      · intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact le_rfl
      · intro q hq _; simp only [List.mem_singleton] at hq; subst hq; exact le_rfl
    | some r =>
      rw [hrec] at h
      dsimp only at h
      obtain ⟨hr_mem, hr_min, hr_left⟩ := minPosLoop_spec S k ps r hpair' hrec
      split_ifs at h with hle
      · injection h with hp
        subst hp
        refine ⟨by simp, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact le_rfl
          · exact hle.trans (hr_min q hq')
        · intro q hq _
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact le_rfl
          · exact Nat.le_of_lt (hlt q hq')
      · injection h with hp
        subst hp
        have hlt_ka : kmer S k r < kmer S k a := lt_of_not_ge hle
        refine ⟨List.mem_cons_of_mem a hr_mem, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact le_of_lt hlt_ka
          · exact hr_min q hq'
        · intro q hq heq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact (ne_of_lt hlt_ka heq.symm).elim
          · exact hr_left q hq' heq

/-- Computable leftmost lexicographic `k`-mer minimizer of `S` (`none` iff `P_k(S)` is empty). -/
def leftmostMinimizer [LinearOrder α] (S : List α) (k : ℕ) : Option ℕ :=
  if 0 < k ∧ k ≤ S.length then minPosLoop S k (List.range (S.length - k + 1)) else none

/-- `leftmostMinimizer S k` returns `none` iff `k = 0` or `S.length < k`. -/
theorem leftmostMinimizer_eq_none_iff [LinearOrder α] (S : List α) (k : ℕ) :
    leftmostMinimizer S k = none ↔ ¬ (0 < k ∧ k ≤ S.length) := by
  unfold leftmostMinimizer
  split_ifs with h
  · rw [minPosLoop_eq_none_iff]
    refine ⟨fun hnil => ?_, fun hnot => (hnot h).elim⟩
    have := congrArg List.length hnil
    simp only [List.length_range, List.length_nil] at this
    omega
  · simp [h]

/-- `leftmostMinimizer S k = some p` iff `IsLeftmostMinimizer S k p`. -/
theorem leftmostMinimizer_eq_some_iff [LinearOrder α] {S : List α} {k p : ℕ} :
    leftmostMinimizer S k = some p ↔ IsLeftmostMinimizer S k p := by
  constructor
  · intro h
    unfold leftmostMinimizer at h
    split_ifs at h with hk
    have hpair : (List.range (S.length - k + 1)).Pairwise (· < ·) := List.pairwise_lt_range
    obtain ⟨hmem, hmin, hleft⟩ := minPosLoop_spec S k _ p hpair h
    rw [List.mem_range] at hmem
    refine ⟨⟨hk.1, by omega⟩, ?_, ?_⟩
    · intro q hq
      exact hmin q (List.mem_range.mpr (by have := hq.2; omega))
    · intro q hq heq
      exact hleft q (List.mem_range.mpr (by have := hq.2; omega)) heq
  · intro hp
    have hk : 0 < k ∧ k ≤ S.length := ⟨hp.1.1, by have := hp.1.2; omega⟩
    cases h : leftmostMinimizer S k with
    | none => exact ((leftmostMinimizer_eq_none_iff S k).mp h hk).elim
    | some q =>
      have hq : IsLeftmostMinimizer S k q := by
        simp only [leftmostMinimizer, hk, and_self, ↓reduceIte] at h
        have hpair : (List.range (S.length - k + 1)).Pairwise (· < ·) := List.pairwise_lt_range
        obtain ⟨hmem, hmin, hleft⟩ := minPosLoop_spec S k _ q hpair h
        rw [List.mem_range] at hmem
        refine ⟨⟨hk.1, by omega⟩, ?_, ?_⟩
        · intro r hr; exact hmin r (List.mem_range.mpr (by have := hr.2; omega))
        · intro r hr heq; exact hleft r (List.mem_range.mpr (by have := hr.2; omega)) heq
      rw [hq.unique hp]

/-! ## Sliding-window stream conventions -/

/-- One sliding-window shift appending character `c` to a window of capacity `d`. -/
@[expose] def slideWindow (d : ℕ) (S : List α) (c : α) : List α :=
  (S ++ [c]).drop ((S.length + 1) - d)

/-- Expressing `slideWindow d S c` as a drop of `S ++ [c]`. -/
theorem slideWindow_eq_drop_append (d : ℕ) (S : List α) (c : α) :
    slideWindow d S c = (S ++ [c]).drop ((S.length + 1) - d) := by
  rfl

/-- The length of `slideWindow d S c` is `min (S.length + 1) d`. -/
theorem length_slideWindow (d : ℕ) (S : List α) (c : α) :
    (slideWindow d S c).length = min (S.length + 1) d := by
  simp only [slideWindow, List.length_drop, List.length_append, List.length_singleton]
  omega

/-- Sliding a window of length at most `d` preserves the length bound `≤ d`. -/
theorem length_slideWindow_le (d : ℕ) (S : List α) (c : α) :
    (slideWindow d S c).length ≤ d := by
  rw [length_slideWindow]
  exact Nat.min_le_right _ _

/-- Absolute start index of the current window of size `d` in stream `T` (`main.tex:195-197`). -/
@[expose] def winStart (d : ℕ) (T : List α) : ℕ :=
  T.length - d

/-- Expressing `winStart d T` as `T.length - d`. -/
theorem winStart_eq_sub (d : ℕ) (T : List α) : winStart d T = T.length - d := by
  rfl

/-- Current sliding window of size at most `d` at the end of stream `T`. -/
@[expose] def currentWindow (d : ℕ) (T : List α) : List α :=
  T.drop (winStart d T)

/-- Expressing `currentWindow d T` as `T.drop (winStart d T)`. -/
theorem currentWindow_eq_drop (d : ℕ) (T : List α) :
    currentWindow d T = T.drop (winStart d T) := by
  rfl

/-- The current window of an empty stream is empty. -/
@[simp] theorem currentWindow_nil (d : ℕ) : currentWindow d ([] : List α) = [] := by
  simp [currentWindow]

/-- Length of `currentWindow d T`. -/
@[simp] theorem length_currentWindow (d : ℕ) (T : List α) :
    (currentWindow d T).length = min T.length d := by
  simp only [currentWindow, winStart, List.length_drop]
  omega

/-- Appending `c` to stream `T` advances `currentWindow d T` by `slideWindow d`. -/
theorem currentWindow_append_singleton (d : ℕ) (T : List α) (c : α) :
    currentWindow d (T ++ [c]) = slideWindow d (currentWindow d T) c := by
  by_cases hd : d = 0
  · subst hd
    simp [currentWindow, slideWindow, winStart]
  · simp only [currentWindow, slideWindow, winStart, List.length_append, List.length_singleton,
      List.length_drop]
    by_cases h : T.length < d
    · have h1 : T.length - d = 0 := by omega
      have h2 : T.length + 1 - d = 0 := by omega
      have h3 : T.length - 0 + 1 - d = 0 := by omega
      rw [h1, h2, List.drop_zero, List.drop_zero, h3, List.drop_zero]
    · have h1 : T.length - (T.length - d) + 1 - d = 1 := by omega
      have h2 : T.length + 1 - d = T.length - d + 1 := by omega
      have h3 : 1 ≤ (T.drop (T.length - d)).length := by
        simp only [List.length_drop]; omega
      rw [h1, h2, List.drop_append_of_le_length h3, List.drop_drop,
        List.drop_append_of_le_length (by omega)]

/-- Absolute position `p` is an active valid `k`-mer position in the current window of `T`. -/
@[expose] def IsActiveKmerPos (d k : ℕ) (T : List α) (p : ℕ) : Prop :=
  0 < k ∧ winStart d T ≤ p ∧ p + k ≤ T.length

instance (d k : ℕ) (T : List α) (p : ℕ) : Decidable (IsActiveKmerPos d k T p) :=
  inferInstanceAs (Decidable (0 < k ∧ winStart d T ≤ p ∧ p + k ≤ T.length))

/-- A `k`-mer at absolute position `p ≥ winStart d T` coincides with the window-relative `k`-mer
at `p - winStart d T`. -/
theorem kmer_currentWindow (d k : ℕ) (T : List α) {p : ℕ} (hp : winStart d T ≤ p) :
    kmer (currentWindow d T) k (p - winStart d T) = kmer T k p := by
  simp only [kmer, currentWindow, List.drop_drop]
  rw [Nat.add_sub_cancel' hp]

/-- Window-relative suffix agrees with absolute suffix for `p ≥ winStart d T`. -/
theorem drop_currentWindow (d : ℕ) (T : List α) {p : ℕ} (hp : winStart d T ≤ p) :
    (currentWindow d T).drop (p - winStart d T) = T.drop p := by
  simp only [currentWindow, List.drop_drop]
  rw [Nat.add_sub_cancel' hp]

/-- Correspondence between active absolute `k`-mer positions and window-relative valid positions. -/
theorem isActiveKmerPos_iff_valid (d k : ℕ) (T : List α) {p : ℕ} :
    IsActiveKmerPos d k T p ↔
      winStart d T ≤ p ∧ IsValidKmerPos (currentWindow d T) k (p - winStart d T) := by
  simp only [IsActiveKmerPos, IsValidKmerPos, length_currentWindow, winStart]
  omega

/-- Absolute stream position of the leftmost lexicographic `k`-mer minimizer in the current
window of `T`. -/
def leftmostMinimizerAbs [LinearOrder α] (d k : ℕ) (T : List α) : Option ℕ :=
  (leftmostMinimizer (currentWindow d T) k).map (· + winStart d T)

/-- Specification of `leftmostMinimizerAbs`: `some p` iff `p` is the unique leftmost active
`k`-mer position minimizing `kmer T k p`. -/
theorem leftmostMinimizerAbs_eq_some_iff [LinearOrder α] {d k p : ℕ} {T : List α} :
    leftmostMinimizerAbs d k T = some p ↔
      IsActiveKmerPos d k T p ∧
        (∀ q, IsActiveKmerPos d k T q → kmer T k p ≤ kmer T k q) ∧
        (∀ q, IsActiveKmerPos d k T q → kmer T k q = kmer T k p → p ≤ q) := by
  unfold leftmostMinimizerAbs
  simp only [Option.map_eq_some_iff, leftmostMinimizer_eq_some_iff, IsLeftmostMinimizer]
  constructor
  · rintro ⟨r, ⟨hrv, hmin, hleft⟩, rfl⟩
    have hwp : winStart d T ≤ r + winStart d T := Nat.le_add_left _ _
    have hsub : r + winStart d T - winStart d T = r := Nat.add_sub_cancel _ _
    have hact : IsActiveKmerPos d k T (r + winStart d T) :=
      (isActiveKmerPos_iff_valid d k T).mpr ⟨hwp, hsub.symm ▸ hrv⟩
    have hkp : kmer T k (r + winStart d T) = kmer (currentWindow d T) k r := by
      rw [← kmer_currentWindow d k T hwp, hsub]
    refine ⟨hact, ?_, ?_⟩
    · intro q hq
      obtain ⟨hwq, hqv⟩ := (isActiveKmerPos_iff_valid d k T).mp hq
      rw [hkp, ← kmer_currentWindow d k T hwq]
      exact hmin _ hqv
    · intro q hq heq
      obtain ⟨hwq, hqv⟩ := (isActiveKmerPos_iff_valid d k T).mp hq
      rw [hkp, ← kmer_currentWindow d k T hwq] at heq
      have hle := hleft _ hqv heq
      omega
  · rintro ⟨hp, hmin, hleft⟩
    obtain ⟨hwp, hpv⟩ := (isActiveKmerPos_iff_valid d k T).mp hp
    refine ⟨p - winStart d T, ⟨hpv, ?_, ?_⟩, Nat.sub_add_cancel hwp⟩
    · intro r hr
      have hwr : winStart d T ≤ r + winStart d T := Nat.le_add_left _ _
      have hsub : r + winStart d T - winStart d T = r := Nat.add_sub_cancel _ _
      have hact : IsActiveKmerPos d k T (r + winStart d T) :=
        (isActiveKmerPos_iff_valid d k T).mpr ⟨hwr, hsub.symm ▸ hr⟩
      rw [kmer_currentWindow d k T hwp, ← hsub, kmer_currentWindow d k T hwr]
      exact hmin _ hact
    · intro r hr heq
      have hwr : winStart d T ≤ r + winStart d T := Nat.le_add_left _ _
      have hsub : r + winStart d T - winStart d T = r := Nat.add_sub_cancel _ _
      have hact : IsActiveKmerPos d k T (r + winStart d T) :=
        (isActiveKmerPos_iff_valid d k T).mpr ⟨hwr, hsub.symm ▸ hr⟩
      rw [kmer_currentWindow d k T hwp, ← hsub, kmer_currentWindow d k T hwr] at heq
      have hle := hleft _ hact heq
      omega

/-- `leftmostMinimizerAbs` returns `none` iff no active `k`-mer exists in the current window. -/
theorem leftmostMinimizerAbs_eq_none_iff [LinearOrder α] {d k : ℕ} {T : List α} :
    leftmostMinimizerAbs d k T = none ↔ ¬ ∃ p, IsActiveKmerPos d k T p := by
  unfold leftmostMinimizerAbs
  rw [Option.map_eq_none_iff, leftmostMinimizer_eq_none_iff, length_currentWindow]
  constructor
  · intro h ⟨p, hp⟩
    have := hp.1
    have := hp.2.1
    have := hp.2.2
    simp only [winStart] at *
    omega
  · intro h ⟨hk, hle⟩
    refine h ⟨T.length - k, hk, ?_, by omega⟩
    simp only [winStart]
    omega

/-! ## Implicit vs. leaf-represented suffixes and the suffix-chain property -/

/-- A suffix `S.drop i` is implicit in the no-end-marker suffix tree of `S` iff it is a proper
prefix of some longer suffix `S.drop j` (`j < i`) (`main.tex:174-176`). -/
@[expose] def IsImplicit (S : List α) (i : ℕ) : Prop :=
  i < S.length ∧ ∃ j < i, S.drop i <+: S.drop j

/-- A suffix `S.drop i` is leaf-represented iff it is nonempty (`i < S.length`) and not implicit
(`main.tex:175`). -/
@[expose] def IsLeafRepresented (S : List α) (i : ℕ) : Prop :=
  i < S.length ∧ ¬ IsImplicit S i

instance [DecidableEq α] (S : List α) (i : ℕ) : Decidable (IsImplicit S i) :=
  inferInstanceAs (Decidable (i < S.length ∧ ∃ j < i, S.drop i <+: S.drop j))

instance [DecidableEq α] (S : List α) (i : ℕ) : Decidable (IsLeafRepresented S i) :=
  inferInstanceAs (Decidable (i < S.length ∧ ¬ IsImplicit S i))

/-- The longest suffix `S.drop 0 = S` is always leaf-represented when `S` is nonempty. -/
theorem isLeafRepresented_zero {S : List α} (hS : 0 < S.length) :
    IsLeafRepresented S 0 := by
  refine ⟨hS, ?_⟩
  rintro ⟨_, j, hj, _⟩
  omega

/-- Dropping `t` elements from both sides preserves the prefix relation. -/
private theorem drop_prefix_drop_of_prefix {u v : List α} (h : u <+: v) (t : ℕ) :
    u.drop t <+: v.drop t := by
  rcases h with ⟨w, rfl⟩
  by_cases ht : t ≤ u.length
  · refine ⟨w, ?_⟩
    rw [List.drop_append_of_le_length ht]
  · have hnil : u.drop t = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil]
    exact List.nil_prefix

/-- **Suffix-chain property** (`main.tex:206-207, 263`): every nonempty suffix of an implicit
suffix is also implicit. -/
theorem isImplicit_of_le {S : List α} {i i' : ℕ} (hi : IsImplicit S i) (hle : i ≤ i')
    (hi' : i' < S.length) : IsImplicit S i' := by
  rcases hi with ⟨_, j, hji, hpref⟩
  refine ⟨hi', j + (i' - i), by omega, ?_⟩
  have hd := drop_prefix_drop_of_prefix hpref (i' - i)
  rw [List.drop_drop, List.drop_drop, Nat.add_sub_cancel' hle] at hd
  exact hd

/-- Helper scanning `0, 1, ..., S.length - 1` for the first implicit suffix. -/
private def firstImplicitFrom [DecidableEq α] (S : List α) (i : ℕ) : ℕ :=
  if _ : i < S.length then
    if IsImplicit S i then i else firstImplicitFrom S (i + 1)
  else S.length
termination_by S.length - i

private theorem firstImplicitFrom_spec [DecidableEq α] (S : List α) (i : ℕ) (hi : i ≤ S.length) :
    i ≤ firstImplicitFrom S i ∧
    firstImplicitFrom S i ≤ S.length ∧
    (∀ j, i ≤ j → j < firstImplicitFrom S i → ¬ IsImplicit S j) ∧
    (firstImplicitFrom S i < S.length → IsImplicit S (firstImplicitFrom S i)) := by
  unfold firstImplicitFrom
  split_ifs with hlt himp
  · exact ⟨le_rfl, Nat.le_of_lt hlt, fun j h1 h2 => by omega, fun _ => himp⟩
  · obtain ⟨h1, h2, h3, h4⟩ := firstImplicitFrom_spec S (i + 1) (by omega)
    refine ⟨by omega, h2, ?_, h4⟩
    intro j hj1 hj2
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hgt
    · exact himp
    · exact h3 j (by omega) hj2
  · have heq : i = S.length := by omega
    subst heq
    exact ⟨le_rfl, le_rfl, fun j h1 h2 => by omega, fun h => by omega⟩
termination_by S.length - i

/-- Initial position `a` of the longest implicit suffix of `S` (or `S.length` if all nonempty
suffixes of `S` are leaf-represented) (`main.tex:204, 263`). -/
def firstImplicit [DecidableEq α] (S : List α) : ℕ :=
  firstImplicitFrom S 0

/-- `firstImplicit S ≤ S.length`. -/
theorem firstImplicit_le_length [DecidableEq α] (S : List α) :
    firstImplicit S ≤ S.length :=
  (firstImplicitFrom_spec S 0 (Nat.zero_le _)).2.1

/-- For nonempty `S`, `0 < firstImplicit S` (since position `0` is always leaf-represented). -/
theorem firstImplicit_pos [DecidableEq α] {S : List α} (hS : 0 < S.length) :
    0 < firstImplicit S := by
  have hspec := firstImplicitFrom_spec S 0 (Nat.zero_le _)
  unfold firstImplicit
  by_contra h
  have h0 : firstImplicitFrom S 0 = 0 := by omega
  have himp : IsImplicit S 0 := h0 ▸ hspec.2.2.2 (by rw [h0]; exact hS)
  exact (isLeafRepresented_zero hS).2 himp

/-- Exact characterization of implicit suffixes (`main.tex:263`): a position `i < S.length` is
implicit iff `firstImplicit S ≤ i`. -/
theorem isImplicit_iff_firstImplicit_le [DecidableEq α] {S : List α} {i : ℕ}
    (hi : i < S.length) : IsImplicit S i ↔ firstImplicit S ≤ i := by
  have hspec := firstImplicitFrom_spec S 0 (Nat.zero_le _)
  unfold firstImplicit
  constructor
  · intro himp
    by_contra hlt
    exact hspec.2.2.1 i (Nat.zero_le _) (by omega) himp
  · intro hle
    exact isImplicit_of_le (hspec.2.2.2 (by omega)) hle hi

/-- Exact characterization of leaf-represented suffixes (`main.tex:263`): a position `i < S.length`
is leaf-represented iff `i < firstImplicit S`. -/
theorem isLeafRepresented_iff_lt_firstImplicit [DecidableEq α] {S : List α} {i : ℕ}
    (hi : i < S.length) : IsLeafRepresented S i ↔ i < firstImplicit S := by
  rw [IsLeafRepresented, isImplicit_iff_firstImplicit_le hi]
  omega

/-- Whenever `S` has an implicit suffix (`firstImplicit S < S.length`), there exists an active
descendant leaf `L < firstImplicit S` below the locus of `S.drop (firstImplicit S)`
(`main.tex:208-210`). -/
theorem exists_descendant_leaf_of_implicit [DecidableEq α] {S : List α}
    (ha : firstImplicit S < S.length) :
    ∃ L < firstImplicit S, IsLeafRepresented S L ∧ S.drop (firstImplicit S) <+: S.drop L := by
  have himp : IsImplicit S (firstImplicit S) :=
    (isImplicit_iff_firstImplicit_le ha).mpr le_rfl
  rcases himp with ⟨_, L, hLa, hpref⟩
  have hleaf : IsLeafRepresented S L :=
    (isLeafRepresented_iff_lt_firstImplicit (by omega)).mpr hLa
  exact ⟨L, hLa, hleaf, hpref⟩

/-! ## Section 3: Induced period and periodic representative map -/

/-- **Lemma 1 (Induced period)** (`lem:period`, `main.tex:212-215`):
if `L < a ≤ S.length` and `S.drop a` is a prefix of `S.drop L` (in particular, when `B = S[a..d]`
is the longest implicit suffix and `L` is an active descendant leaf below its locus), then the
suffix `S.drop L` has period `π = a - L`. -/
theorem induced_period {S : List α} {a L : ℕ} (hLa : L < a) (ha : a ≤ S.length)
    (hpref : S.drop a <+: S.drop L) :
    IsPeriod (S.drop L) (a - L) := by
  have hlenB : (S.drop a).length = S.length - a := List.length_drop
  have hlenL : (S.drop L).length = S.length - L := List.length_drop
  have hlt : S.length - a < (S.drop L).length := by omega
  have htake : (S.drop L).take (S.length - a) = S.drop a := by
    have h := List.prefix_iff_eq_take.mp hpref
    rw [hlenB] at h
    exact h.symm
  have hsuf : (S.drop L).take (S.length - a) <:+ S.drop L := by
    rw [htake]
    have hdrop : S.drop a = (S.drop L).drop (a - L) := by
      rw [List.drop_drop, Nat.add_sub_cancel' (Nat.le_of_lt hLa)]
    rw [hdrop]
    exact List.drop_suffix (a - L) (S.drop L)
  have hborder : IsProperBorderLen (S.drop L) (S.length - a) := ⟨hlt, hsuf⟩
  have hper := (isProperBorderLen_iff_isPeriod.mp hborder).2
  have hsub : (S.drop L).length - (S.length - a) = a - L := by omega
  rwa [hsub] at hper

/-- Periodic representative index `ρ(i) = L + ((i - a) % (a - L))` for an implicit suffix `i`
(`main.tex:228-231`). -/
@[expose] def periodicRep (a L i : ℕ) : ℕ :=
  L + (i - a) % (a - L)

/-- Range bounds `L ≤ ρ(i) < a` (`main.tex:232`). -/
theorem periodicRep_bounds {a L : ℕ} (hLa : L < a) (i : ℕ) :
    L ≤ periodicRep a L i ∧ periodicRep a L i < a := by
  have hpos : 0 < a - L := by omega
  have hmod : (i - a) % (a - L) < a - L := Nat.mod_lt _ hpos
  unfold periodicRep
  omega

/-- Iterating a period `q` times preserves characters in a periodic list. -/
private theorem getElem_eq_add_mul_of_isPeriod {w : List α} {π : ℕ} (hper : IsPeriod w π) :
    ∀ (q r : ℕ) (h : r + q * π < w.length),
      w[r]'(by omega) = w[r + q * π]'h
  | 0, r, h => by simp
  | q + 1, r, h => by
    have heq : r + q * π + π = r + (q + 1) * π := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have h1 : r + q * π < w.length := by omega
    have h2 : r + q * π + π < w.length := by omega
    have hstep := hper (r + q * π) h2
    have hih := getElem_eq_add_mul_of_isPeriod hper q r h1
    calc
      w[r]'(by omega) = w[r + q * π]'h1 := hih
      _ = w[r + q * π + π]'h2 := hstep
      _ = w[r + (q + 1) * π]'h := by congr 1

/-- **Lemma 2 (Representative leaf)** (`lem:representative`, `main.tex:235-242`):
for every implicit suffix `S.drop i` (`a ≤ i ≤ S.length`), `S.drop i` is a prefix of
`S.drop (periodicRep a L i)`. -/
theorem representative_leaf {S : List α} {a L i : ℕ} (hLa : L < a) (hai : a ≤ i)
    (hi : i ≤ S.length) (hpref : S.drop a <+: S.drop L) :
    S.drop i <+: S.drop (periodicRep a L i) := by
  have ha : a ≤ S.length := le_trans hai hi
  have hper : IsPeriod (S.drop L) (a - L) := induced_period hLa ha hpref
  have hbounds := periodicRep_bounds hLa i
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_take]
    omega
  · intro t ht1 ht2
    simp only [List.length_drop] at ht1
    simp only [List.getElem_drop, List.getElem_take]
    set π := a - L with hπ
    have hdiv : i - a = π * ((i - a) / π) + (i - a) % π := (Nat.div_add_mod (i - a) π).symm
    set r := (i - a) % π + t with hr
    set q := (i - a) / π + 1 with hq
    have hidx1 : L + r = periodicRep a L i + t := by
      unfold periodicRep
      rw [← hπ]
      omega
    have hidx2 : L + (r + q * π) = i + t := by
      have : q * π = π * ((i - a) / π) + π := by
        rw [hq, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have hlt_w : r + q * π < (S.drop L).length := by
      rw [List.length_drop]
      omega
    have hEq := getElem_eq_add_mul_of_isPeriod hper q r hlt_w
    simp only [List.getElem_drop] at hEq
    have hlhs : S[i + t]'(by omega) = S[L + (r + q * π)]'(by omega) := by congr 1; omega
    have hrhs : S[periodicRep a L i + t]'(by omega) = S[L + r]'(by omega) := by congr 1; omega
    rw [hlhs, hrhs]
    exact hEq.symm

/-- Total representative map `λ(i)` (`main.tex:252-263`): leaves `i < a` unchanged and folds
implicit suffixes `i ≥ a` via `periodicRep a L i`. -/
@[expose] def repMap (a L i : ℕ) : ℕ :=
  if i < a then i else periodicRep a L i

/-- `repMap` on a leaf-represented position `i < a` is the identity. -/
theorem repMap_of_lt {a L i : ℕ} (hi : i < a) : repMap a L i = i := by
  simp only [repMap, hi, ↓reduceIte]

/-- `repMap` on an implicit position `a ≤ i` equals `periodicRep a L i`. -/
theorem repMap_of_ge {a L i : ℕ} (hi : a ≤ i) : repMap a L i = periodicRep a L i := by
  have hnot : ¬ (i < a) := by omega
  simp only [repMap, hnot, ↓reduceIte]

/-- Soundness of the representative map `λ` (`main.tex:260-263`): for every valid position
`i < S.length`, `repMap (firstImplicit S) L i` is a leaf-represented suffix position and
`S.drop i` is a prefix of `S.drop (repMap (firstImplicit S) L i)`. -/
theorem repMap_spec [DecidableEq α] {S : List α} {L i : ℕ}
    (hL : firstImplicit S < S.length → L < firstImplicit S ∧ S.drop (firstImplicit S) <+: S.drop L)
    (hi : i < S.length) :
    IsLeafRepresented S (repMap (firstImplicit S) L i) ∧
      S.drop i <+: S.drop (repMap (firstImplicit S) L i) := by
  by_cases hlt : i < firstImplicit S
  · rw [repMap_of_lt hlt]
    exact ⟨(isLeafRepresented_iff_lt_firstImplicit hi).mpr hlt, List.prefix_rfl⟩
  · have hge : firstImplicit S ≤ i := by omega
    have ha : firstImplicit S < S.length := by omega
    obtain ⟨hLa, hpref⟩ := hL ha
    rw [repMap_of_ge hge]
    have hbounds := periodicRep_bounds hLa i
    have hlt_len : periodicRep (firstImplicit S) L i < S.length := by omega
    exact ⟨(isLeafRepresented_iff_lt_firstImplicit hlt_len).mpr hbounds.2,
      representative_leaf hLa hge (Nat.le_of_lt hi) hpref⟩

end Papers.arxiv_2607_00389
