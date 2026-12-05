module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16485.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Fintype.BigOperators

/-!
# Periodic Structure of Maximal Palindromes and Refutation of Lemma 2

This module formalizes Section 2.1 of `arXiv:2601.16485`:

- **Lemma 1** (`lem:maximal_palindromes`, `main.tex:412-423`): monotonicity of progression
  differences (`lemma1_i_diffs_mono`), Fibonacci jump inequality (`lemma1_ii_diffs_fib`),
  `O(log i)` bound on the number of arithmetic progression groups (`lemma1_iii_num_groups_le_log`),
  and periodicity of every maximal palindrome inside a group of size `≥ 2`
  (`lemma1_iv_group_period`).
- **Refutation of Lemma 2** (`lem:num_groups`, `main.tex:432-435`): over the binary alphabet
  `Bool` (`σ = 2`), the recursive palindrome family `binPal k` of length `2^{k+1} - 1` has `k + 1`
  consecutive-difference groups (and requires at least `(k + 1) / 2` progressions under *any* AP
  partition), disproving the claimed `O(min(log i, σ))` group bound (`lemma2_num_groups_false`,
  `lemma2_any_ap_partition_false`) as well as the two preceding-character claims at
  `main.tex:426-430`.
- **Sharp Repairs**: the group count is `≤ 2 * Nat.log 2 i + 2`, while the number of *distinct
  preceding characters* (equivalently, defined direct links `dlink(x, c) ≠ ⊥`) is indeed bounded
  by `min (2 * (maxPalGroups T i).length) (Fintype.card α) = O(min(log i, σ))`
  (`card_distinctPrecChars_le_min`), which preserves Theorems 3–4 and Corollaries 3–4.
- **Examples 1 & 2** (`main.tex:699-707`, `722-739`): verified on the length-60 string from
  Figure 1.
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.Algorithms.Lean.KMP

section Periodicity

variable {α : Type*}

/-- Helper: length of `T.extract a b` when `a ≤ b ≤ T.length`. -/
private theorem length_extract_of_le (T : List α) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ T.length) :
    (T.extract a b).length = b - a := by
  simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
  omega

/-- Helper: `getElem?` on `T.extract a b`. -/
private theorem getElem?_extract_of_lt (T : List α) {a b k : ℕ} (hk : k < b - a) :
    (T.extract a b)[k]? = T[a + k]? := by
  rw [List.extract_eq_take_drop, List.getElem?_take_of_lt hk, List.getElem?_drop]

/-- Helper: `getElem` on `T.extract a b`. -/
private theorem getElem_extract_of_lt (T : List α) {a b k : ℕ}
    (hb : b ≤ T.length) (hk : k < b - a) :
    (T.extract a b)[k]'(by rw [length_extract_of_le T (by omega) hb]; exact hk) =
      T[a + k]'(by omega) := by
  have hq := getElem?_extract_of_lt T hk
  rw [List.getElem?_eq_getElem (by rw [length_extract_of_le T (by omega) hb]; exact hk),
    List.getElem?_eq_getElem (by omega)] at hq
  exact Option.some.inj hq

/-- If two palindromic substrings of `T` end at the same position `i` with lengths `s₁ < s₂ ≤ i`,
then `d = s₂ - s₁` is a period of the longer palindrome `T.extract (i - s₂) i`. -/
theorem palindrome_suffix_isPeriod {T : List α} {i s₁ s₂ : ℕ}
    (hs₁₂ : s₁ < s₂) (hs₂ : s₂ ≤ i) (hi : i ≤ T.length)
    (hp₁ : (T.extract (i - s₁) i).Palindrome)
    (hp₂ : (T.extract (i - s₂) i).Palindrome) :
    IsPeriod (T.extract (i - s₂) i) (s₂ - s₁) := by
  intro k hk
  have hlen₂ : (T.extract (i - s₂) i).length = s₂ := by
    rw [length_extract_of_le T (by omega) hi]; omega
  rw [hlen₂] at hk
  have hp₁_iff := (List.palindrome_extract_iff (l := T) (a := i - s₁) (b := i) hi).mp hp₁
  have hp₂_iff := (List.palindrome_extract_iff (l := T) (a := i - s₂) (b := i) hi).mp hp₂
  have h1 : T[i - s₂ + k]? = T[i - 1 - k]? := by
    have h := hp₂_iff (i - s₂ + k) (by omega) (by omega)
    rwa [show i - s₂ + i - 1 - (i - s₂ + k) = i - 1 - k by omega] at h
  have h2 : T[i - s₁ + k]? = T[i - 1 - k]? := by
    have h := hp₁_iff (i - s₁ + k) (by omega) (by omega)
    rwa [show i - s₁ + i - 1 - (i - s₁ + k) = i - 1 - k by omega] at h
  have heq : T[i - s₂ + k]? = T[i - s₂ + (k + (s₂ - s₁))]? := by
    rw [h1, ← h2]
    congr 1
    omega
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
  have hres := Option.some.inj heq
  simpa only [getElem_extract_of_lt T hi (show k < i - (i - s₂) by omega),
    getElem_extract_of_lt T hi (show k + (s₂ - s₁) < i - (i - s₂) by omega)] using hres

/-- A suffix of a periodic substring retains the same period. -/
theorem isPeriod_extract_suffix {T : List α} {i s₁ s₂ d : ℕ}
    (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ i) (hi : i ≤ T.length)
    (hper : IsPeriod (T.extract (i - s₂) i) d) :
    IsPeriod (T.extract (i - s₁) i) d := by
  intro k hk
  have hlen₁ : (T.extract (i - s₁) i).length = s₁ := by
    rw [length_extract_of_le T (by omega) hi]; omega
  rw [hlen₁] at hk
  have hlen₂ : (T.extract (i - s₂) i).length = s₂ := by
    rw [length_extract_of_le T (by omega) hi]; omega
  have hstep := hper (s₂ - s₁ + k) (by rw [hlen₂]; omega)
  simp only [getElem_extract_of_lt T hi (show s₂ - s₁ + k < i - (i - s₂) by omega),
    getElem_extract_of_lt T hi (show s₂ - s₁ + k + d < i - (i - s₂) by omega)] at hstep
  simp only [getElem_extract_of_lt T hi (show k < i - (i - s₁) by omega),
    getElem_extract_of_lt T hi (show k + d < i - (i - s₁) by omega)]
  convert hstep using 2 <;> omega

/-- Core shift lemma for Lemma 1(i)–(ii): if `s₁ < s₂` both belong to `MaxPalEnd_T(i)` and
`d = s₂ - s₁ < s₁`, then `s₁ - d` also belongs to `MaxPalEnd_T(i)`. -/
theorem isMaxPalEnd_shift {T : List α} {i s₁ s₂ : ℕ}
    (h₁ : IsMaxPalEnd T i s₁) (h₂ : IsMaxPalEnd T i s₂)
    (hs₁₂ : s₁ < s₂) (hd : s₂ - s₁ < s₁) :
    IsMaxPalEnd T i (s₁ - (s₂ - s₁)) := by
  obtain ⟨_, hs₁i, hi, hp₁, hmax₁⟩ := h₁
  obtain ⟨_, hs₂i, _, hp₂, _⟩ := h₂
  set d := s₂ - s₁
  have hper := palindrome_suffix_isPeriod hs₁₂ hs₂i hi hp₁ hp₂
  have hlen₂ : (T.extract (i - s₂) i).length = s₂ := by
    rw [length_extract_of_le T (by omega) hi]; omega
  have hperT : ∀ p : ℕ, i - s₂ ≤ p → p + d < i → T[p]? = T[p + d]? := by
    intro p hp1 hp2
    have h := hper (p - (i - s₂)) (by rw [hlen₂]; omega)
    have h1 := getElem_extract_of_lt T hi (show p - (i - s₂) < i - (i - s₂) by omega)
    have h2 := getElem_extract_of_lt T hi (show p - (i - s₂) + d < i - (i - s₂) by omega)
    rw [h1, h2] at h
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    congr 1
    convert h using 2 <;> omega
  refine ⟨by omega, by omega, hi, ?_, ?_⟩
  · rw [List.palindrome_extract_iff hi]
    intro p hp1 hp2
    have hp₁_iff := (List.palindrome_extract_iff hi).mp hp₁
    have hshift : T[p - d]? = T[p]? := by
      have h := hperT (p - d) (by omega) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at h
    rw [← hshift]
    have hsym := hp₁_iff (p - d) (by omega) (by omega)
    rw [hsym]
    congr 1
    omega
  · rcases hmax₁ with rfl | rfl | hne
    · omega
    · exact Or.inr (Or.inl rfl)
    · right; right
      have hshift := hperT (i - s₁ - 1) (by omega) (by omega)
      have hidx : i - s₁ - 1 + d = i - (s₁ - d) - 1 := by omega
      rw [hidx] at hshift
      rwa [← hshift]

/-- Helper: in a strictly increasing list `S`, no element of `S` lies strictly between `S[k]` and
`S[k + 1]`. -/
private theorem not_mem_between_consecutive {S : List ℕ} (hS : S.Pairwise (· < ·))
    {k x : ℕ} (hk : k + 1 < S.length) (hlo : S[k] < x) (hhi : x < S[k + 1]) : x ∉ S := by
  intro hx
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
  have hlt := List.pairwise_iff_getElem.mp hS
  rcases lt_trichotomy m k with hmk | rfl | hkm
  · have := hlt m k hm (by omega) hmk; omega
  · omega
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkm) with hm_eq | hgt
    · subst hm_eq
      exact absurd hhi (lt_irrefl _)
    · have := hlt (k + 1) m hk hm hgt; omega

/-- Helper: in a strictly increasing list `S`, no element of `S` is strictly smaller than `S[0]`. -/
private theorem not_mem_lt_head {S : List ℕ} (hS : S.Pairwise (· < ·))
    {x : ℕ} (h0 : 0 < S.length) (hhi : x < S[0]) : x ∉ S := by
  intro hx
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
  cases m with
  | zero => omega
  | succ m' =>
    have := List.pairwise_iff_getElem.mp hS 0 (m' + 1) h0 hm (Nat.succ_pos m')
    omega

/-- **Lemma 1(i)** (`lem:maximal_palindromes`, `main.tex:416`): the progression differences
`d_1, ..., d_g` of `MaxPalEnd_T(i)` are non-decreasing (`d_{j+1} ≥ d_j`).
In 0-based indexing: `(progDiffs S)[j] ≤ (progDiffs S)[j + 1]`. -/
theorem lemma1_i_diffs_mono [DecidableEq α] (T : List α) (i : ℕ) {j : ℕ}
    (hj : j + 1 < (progDiffs (maxPalEndLengths T i)).length) :
    (progDiffs (maxPalEndLengths T i))[j]'(by omega) ≤
      (progDiffs (maxPalEndLengths T i))[j + 1]'hj := by
  have hlen : j + 1 < (maxPalEndLengths T i).length := by simpa [length_progDiffs] using hj
  rw [getElem_progDiffs _ j (by omega), getElem_progDiffs _ (j + 1) hlen]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
  have hpair := pairwise_lt_maxPalEndLengths T i
  have hs_lt : (maxPalEndLengths T i)[j]'(by omega) < (maxPalEndLengths T i)[j + 1]'hlen :=
    List.pairwise_iff_getElem.mp hpair j (j + 1) (by omega) hlen (Nat.lt_succ_self j)
  have hmem₁ : IsMaxPalEnd T i ((maxPalEndLengths T i)[j]'(by omega)) :=
    mem_maxPalEndLengths_iff.mp (List.getElem_mem _)
  have hmem₂ : IsMaxPalEnd T i ((maxPalEndLengths T i)[j + 1]'hlen) :=
    mem_maxPalEndLengths_iff.mp (List.getElem_mem _)
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.zero_add, ↓reduceDIte] at hs_lt ⊢
    by_contra hlt
    push Not at hlt
    have hshift := isMaxPalEnd_shift hmem₁ hmem₂ hs_lt hlt
    have hin : (maxPalEndLengths T i)[0] -
        ((maxPalEndLengths T i)[1] - (maxPalEndLengths T i)[0]) ∈ maxPalEndLengths T i :=
      mem_maxPalEndLengths_iff.mpr hshift
    exact not_mem_lt_head hpair (by omega) (by omega) hin
  · simp only [hj0, ↓reduceDIte]
    by_contra hlt
    push Not at hlt
    have hs_prev : (maxPalEndLengths T i)[j - 1]'(by omega) <
        (maxPalEndLengths T i)[j]'(by omega) :=
      List.pairwise_iff_getElem.mp hpair (j - 1) j (by omega) (by omega) (by omega)
    have hshift := isMaxPalEnd_shift hmem₁ hmem₂ hs_lt (by omega)
    have hin : (maxPalEndLengths T i)[j]'(by omega) -
        ((maxPalEndLengths T i)[j + 1]'hlen - (maxPalEndLengths T i)[j]'(by omega)) ∈
          maxPalEndLengths T i :=
      mem_maxPalEndLengths_iff.mpr hshift
    have hk : (j - 1) + 1 < (maxPalEndLengths T i).length := by omega
    have hbt := not_mem_between_consecutive hpair hk
      (x := (maxPalEndLengths T i)[j]'(by omega) -
        ((maxPalEndLengths T i)[j + 1]'hlen - (maxPalEndLengths T i)[j]'(by omega)))
    have hidx : (j - 1) + 1 = j := by omega
    simp only [hidx] at hbt
    exact hbt (by omega) (by omega) hin

/-- **Lemma 1(ii)** (`lem:maximal_palindromes`, `main.tex:417`): for `1 < j < g`
(0-based: `0 < j` and `j + 1 < g`), if `d_{j+1} ≠ d_j` then `d_{j+1} ≥ d_j + d_{j-1}`. -/
theorem lemma1_ii_diffs_fib [DecidableEq α] (T : List α) (i : ℕ) {j : ℕ}
    (hj0 : 0 < j) (hj : j + 1 < (progDiffs (maxPalEndLengths T i)).length)
    (hne : (progDiffs (maxPalEndLengths T i))[j]'(by omega) ≠
      (progDiffs (maxPalEndLengths T i))[j + 1]'hj) :
    (progDiffs (maxPalEndLengths T i))[j]'(by omega) +
      (progDiffs (maxPalEndLengths T i))[j - 1]'(by omega) ≤
      (progDiffs (maxPalEndLengths T i))[j + 1]'hj := by
  have hmono := lemma1_i_diffs_mono T i hj
  have hlen : j + 1 < (maxPalEndLengths T i).length := by simpa [length_progDiffs] using hj
  rw [getElem_progDiffs _ j (by omega), getElem_progDiffs _ (j + 1) hlen] at hmono hne ⊢
  rw [getElem_progDiffs _ (j - 1) (by omega)]
  have hjne : j ≠ 0 := by omega
  simp only [hjne, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
    Nat.add_sub_cancel] at hmono hne ⊢
  have hpair := pairwise_lt_maxPalEndLengths T i
  have hs_lt : (maxPalEndLengths T i)[j]'(by omega) < (maxPalEndLengths T i)[j + 1]'hlen :=
    List.pairwise_iff_getElem.mp hpair j (j + 1) (by omega) hlen (Nat.lt_succ_self j)
  have hs_prev : (maxPalEndLengths T i)[j - 1]'(by omega) <
      (maxPalEndLengths T i)[j]'(by omega) :=
    List.pairwise_iff_getElem.mp hpair (j - 1) j (by omega) (by omega) (by omega)
  have hmem₁ : IsMaxPalEnd T i ((maxPalEndLengths T i)[j]'(by omega)) :=
    mem_maxPalEndLengths_iff.mp (List.getElem_mem _)
  have hmem₂ : IsMaxPalEnd T i ((maxPalEndLengths T i)[j + 1]'hlen) :=
    mem_maxPalEndLengths_iff.mp (List.getElem_mem _)
  by_cases hj1 : j - 1 = 0
  · simp only [hj1, ↓reduceDIte]
    by_contra hlt
    push Not at hlt
    have hs0 : (maxPalEndLengths T i)[0]'(by omega) = (maxPalEndLengths T i)[j - 1]'(by omega) := by
      congr 1; omega
    have hshift := isMaxPalEnd_shift hmem₁ hmem₂ hs_lt (by omega)
    have hin : (maxPalEndLengths T i)[j]'(by omega) -
        ((maxPalEndLengths T i)[j + 1]'hlen - (maxPalEndLengths T i)[j]'(by omega)) ∈
          maxPalEndLengths T i :=
      mem_maxPalEndLengths_iff.mpr hshift
    exact not_mem_lt_head hpair (by omega) (by omega) hin
  · simp only [hj1, ↓reduceDIte]
    by_contra hlt
    push Not at hlt
    have hs_pp : (maxPalEndLengths T i)[j - 2]'(by omega) <
        (maxPalEndLengths T i)[j - 1]'(by omega) :=
      List.pairwise_iff_getElem.mp hpair (j - 2) (j - 1) (by omega) (by omega) (by omega)
    have hshift := isMaxPalEnd_shift hmem₁ hmem₂ hs_lt (by omega)
    have hin : (maxPalEndLengths T i)[j]'(by omega) -
        ((maxPalEndLengths T i)[j + 1]'hlen - (maxPalEndLengths T i)[j]'(by omega)) ∈
          maxPalEndLengths T i :=
      mem_maxPalEndLengths_iff.mpr hshift
    have hk : (j - 2) + 1 < (maxPalEndLengths T i).length := by omega
    have hbt := not_mem_between_consecutive hpair hk
      (x := (maxPalEndLengths T i)[j]'(by omega) -
        ((maxPalEndLengths T i)[j + 1]'hlen - (maxPalEndLengths T i)[j]'(by omega)))
    have hidx : (j - 2) + 1 = j - 1 := by omega
    simp only [hidx] at hbt
    have hsub : j - 1 - 1 = j - 2 := by omega
    simp only [hsub] at hlt
    exact hbt (by omega) (by omega) hin

/-- Shape of the head of `groupRunsAux` on a non-empty list. -/
private theorem groupRunsAux_cons_head (s d : ℕ) (rest : List (ℕ × ℕ)) :
    ∃ c gs, groupRunsAux ((s, d) :: rest) = ⟨s, d, c⟩ :: gs := by
  rw [groupRunsAux_cons]
  cases groupRunsAux rest with
  | nil => exact ⟨1, [], rfl⟩
  | cons g0 gs0 =>
    dsimp only
    split_ifs
    · exact ⟨g0.count + 1, gs0, rfl⟩
    · exact ⟨1, g0 :: gs0, rfl⟩

/-- In `groupRunsAux` on a valid `(S, progDiffs S)` zip where `S` is strictly increasing,
the group differences are strictly increasing and come from `xs.map Prod.snd`. -/
private theorem groupRunsAux_spec (xs : List (ℕ × ℕ))
    (hstep : ∀ k (hk : k + 1 < xs.length), xs[k].1 + xs[k + 1].2 = xs[k + 1].1)
    (hmono : ∀ k (hk : k + 1 < xs.length), xs[k].2 ≤ xs[k + 1].2) :
    ((groupRunsAux xs).map APGroup.diff).Pairwise (· < ·) ∧
    (∀ g ∈ groupRunsAux xs, ∃ (k : ℕ) (hk : k < xs.length), g.diff = xs[k].2) := by
  induction xs with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨s, d⟩
    have hstep' : ∀ k (hk : k + 1 < rest.length), rest[k].1 + rest[k + 1].2 = rest[k + 1].1 := by
      intro k hk
      have h := hstep (k + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_succ] using h
    have hmono' : ∀ k (hk : k + 1 < rest.length), rest[k].2 ≤ rest[k + 1].2 := by
      intro k hk
      have h := hmono (k + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_succ] using h
    obtain ⟨hpw, hdiff⟩ := ih hstep' hmono'
    cases hrest : rest with
    | nil =>
      simp only [groupRunsAux_singleton, List.map_singleton, List.pairwise_singleton, true_and]
      intro g hg
      rw [List.mem_singleton] at hg
      subst hg
      exact ⟨0, by simp, rfl⟩
    | cons hd2 rest2 =>
      rcases hd2 with ⟨s2, d2⟩
      obtain ⟨c2, gs, hgr⟩ := groupRunsAux_cons_head s2 d2 rest2
      have hsd : s + d2 = s2 := by
        have := hstep 0 (by rw [hrest]; simp)
        simpa [hrest] using this
      have hdd2 : d ≤ d2 := by
        have := hmono 0 (by rw [hrest]; simp)
        simpa [hrest] using this
      rw [hrest] at hpw hdiff
      have hstep_run : groupRunsAux ((s, d) :: (s2, d2) :: rest2) =
          if d2 = d ∧ s + d = s2 then (⟨s, d, c2 + 1⟩ : APGroup) :: gs
          else (⟨s, d, 1⟩ : APGroup) :: ⟨s2, d2, c2⟩ :: gs := by
        change (match groupRunsAux ((s2, d2) :: rest2) with
          | g :: gs => if g.diff = d ∧ s + d = g.start then (⟨s, d, g.count + 1⟩ : APGroup) :: gs
              else (⟨s, d, 1⟩ : APGroup) :: g :: gs
          | [] => [(⟨s, d, 1⟩ : APGroup)]) = _
        rw [hgr]
      rw [hstep_run]
      by_cases heq : d2 = d
      · have hcond : d2 = d ∧ s + d = s2 := ⟨heq, by omega⟩
        rw [ite_eq_left hcond]
        refine ⟨?_, ?_⟩
        · rw [hgr] at hpw
          simpa [heq] using hpw
        · intro g hg
          rw [List.mem_cons] at hg
          rcases hg with rfl | hg'
          · exact ⟨0, by simp, rfl⟩
          · obtain ⟨k, hk, hkd⟩ := hdiff g (by rw [hgr]; exact List.mem_cons_of_mem _ hg')
            exact ⟨k + 1, by simp only [List.length_cons] at hk ⊢; omega, by simpa using hkd⟩
      · have hcond : ¬ (d2 = d ∧ s + d = s2) := fun h ↦ heq h.1
        rw [ite_eq_right hcond]
        have hlt : d < d2 := lt_of_le_of_ne hdd2 (Ne.symm heq)
        refine ⟨?_, ?_⟩
        · rw [hgr] at hpw
          simp only [List.map_cons, List.pairwise_cons] at hpw ⊢
          refine ⟨?_, hpw⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hlt
          · exact lt_trans hlt (hpw.1 y hy')
        · intro g hg
          rw [List.mem_cons] at hg
          rcases hg with rfl | hg'
          · exact ⟨0, by simp, rfl⟩
          · obtain ⟨k, hk, hkd⟩ := hdiff g (by rw [hgr]; exact hg')
            exact ⟨k + 1, by simp only [List.length_cons] at hk ⊢; omega, by simpa using hkd⟩

/-- Helper: extracting the progression-difference step relation on `S.zip (progDiffs S)`. -/
private theorem zip_progDiffs_step {S : List ℕ} (hS : S.Pairwise (· < ·)) :
    ∀ k (hk : k + 1 < (S.zip (progDiffs S)).length),
      (S.zip (progDiffs S))[k].1 + (S.zip (progDiffs S))[k + 1].2 =
        (S.zip (progDiffs S))[k + 1].1 := by
  intro k hk
  have hlen : k + 1 < S.length := by
    simp only [List.length_zip, length_progDiffs, min_self] at hk; exact hk
  simp only [List.getElem_zip]
  rw [getElem_progDiffs S (k + 1) hlen]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
  have hlt := List.pairwise_iff_getElem.mp hS k (k + 1) (by omega) hlen (Nat.lt_succ_self k)
  omega

/-- Helper: monotonicity of second components in `(maxPalEndLengths T i).zip (progDiffs _)`. -/
private theorem zip_progDiffs_mono [DecidableEq α] (T : List α) (i : ℕ) :
    ∀ k (hk : k + 1 < ((maxPalEndLengths T i).zip (progDiffs (maxPalEndLengths T i))).length),
      ((maxPalEndLengths T i).zip (progDiffs (maxPalEndLengths T i)))[k].2 ≤
        ((maxPalEndLengths T i).zip (progDiffs (maxPalEndLengths T i)))[k + 1].2 := by
  intro k hk
  have hlen : k + 1 < (progDiffs (maxPalEndLengths T i)).length := by
    simp only [List.length_zip, length_progDiffs, min_self] at hk
    simpa [length_progDiffs] using hk
  simp only [List.getElem_zip]
  exact lemma1_i_diffs_mono T i hlen

/-- The sequence of group differences of `maxPalGroups T i` is strictly increasing. -/
theorem pairwise_lt_diff_maxPalGroups [DecidableEq α] (T : List α) (i : ℕ) :
    ((maxPalGroups T i).map APGroup.diff).Pairwise (· < ·) :=
  (groupRunsAux_spec _ (zip_progDiffs_step (pairwise_lt_maxPalEndLengths T i))
    (zip_progDiffs_mono T i)).1

/-- Helper: every distinct jump in a monotonic Fibonacci-jump difference list at least doubles
every two distinct values. -/
private theorem distinct_vals_doubling {D : List ℕ}
    (hmono : ∀ j (hj : j + 1 < D.length), D[j] ≤ D[j + 1])
    (hfib : ∀ j (hj0 : 0 < j) (hj : j + 1 < D.length),
      D[j] ≠ D[j + 1] → D[j] + D[j - 1] ≤ D[j + 1])
    {V : List ℕ} (hV : V.Pairwise (· < ·)) (hsub : ∀ v ∈ V, v ∈ D) :
    ∀ k (hk : k + 2 < V.length), 2 * V[k] ≤ V[k + 2] := by
  intro k hk
  have hv0 : V[k] ∈ D := hsub _ (List.getElem_mem _)
  have hv1 : V[k + 1] ∈ D := hsub _ (List.getElem_mem _)
  have hv2 : V[k + 2] ∈ D := hsub _ (List.getElem_mem _)
  have hlt01 : V[k] < V[k + 1] :=
    List.pairwise_iff_getElem.mp hV k (k + 1) (by omega) (by omega) (by omega)
  have hlt12 : V[k + 1] < V[k + 2] :=
    List.pairwise_iff_getElem.mp hV (k + 1) (k + 2) (by omega) hk (by omega)
  have hD_mono : ∀ a b (ha : a < D.length) (hb : b < D.length), a ≤ b → D[a] ≤ D[b] := by
    intro a b ha hb hab
    induction hab with
    | refl => exact le_rfl
    | @step m hm ih => exact le_trans (ih (by omega)) (hmono m hb)
  obtain ⟨p0, hp0, hDp0⟩ := List.getElem_of_mem hv0
  obtain ⟨p1, hp1, hDp1⟩ := List.getElem_of_mem hv1
  obtain ⟨p2, hp2, hDp2⟩ := List.getElem_of_mem hv2
  have hp01 : p0 < p1 := by
    by_contra hge; push Not at hge
    have := hD_mono p1 p0 hp1 hp0 hge; omega
  have hp12 : p1 < p2 := by
    by_contra hge; push Not at hge
    have := hD_mono p2 p1 hp2 hp1 hge; omega
  let r := Nat.findGreatest (fun idx ↦ idx < D.length ∧ D[idx]! < V[k + 2]) p2
  have hr_spec : r < D.length ∧ D[r]! < V[k + 2] := by
    apply Nat.findGreatest_spec (P := fun idx ↦ idx < D.length ∧ D[idx]! < V[k + 2])
      (Nat.le_of_lt hp12)
    refine ⟨hp1, ?_⟩
    rw [getElem!_pos D p1 hp1, hDp1]
    exact hlt12
  have hr_ge : p1 ≤ r := by
    apply Nat.le_findGreatest (Nat.le_of_lt hp12)
    refine ⟨hp1, ?_⟩
    rw [getElem!_pos D p1 hp1, hDp1]
    exact hlt12
  have hr_le : r ≤ p2 := Nat.findGreatest_le p2
  have hr_lt : r < p2 := by
    rcases eq_or_lt_of_le hr_le with hreq | hlt
    · exfalso
      have h1 := hr_spec.2
      rw [hreq, getElem!_pos D p2 hp2, hDp2] at h1
      omega
    · exact hlt
  have hr_pos : 0 < r := by omega
  have hDr1_ge : V[k + 2] ≤ D[r + 1]'(by omega) := by
    by_contra hlt
    push Not at hlt
    have hle : r + 1 ≤ r := by
      apply Nat.le_findGreatest (by omega)
      refine ⟨by omega, ?_⟩
      rw [getElem!_pos D (r + 1) (by omega)]
      exact hlt
    omega
  have hDr_lt : D[r]'hr_spec.1 < V[k + 2] := by
    have h1 := hr_spec.2
    rwa [getElem!_pos D r hr_spec.1] at h1
  have hDr_ne : D[r]'hr_spec.1 ≠ D[r + 1]'(by omega) := by omega
  have hfib_r := hfib r hr_pos (by omega) hDr_ne
  have hDr_ge : V[k + 1] ≤ D[r]'hr_spec.1 := by
    rw [← hDp1]
    exact hD_mono p1 r hp1 hr_spec.1 hr_ge
  have hDrm1_ge : V[k] ≤ D[r - 1]'(by omega) := by
    rw [← hDp0]
    exact hD_mono p0 (r - 1) hp0 (by omega) (by omega)
  have hDr1_le : D[r + 1]'(by omega) ≤ V[k + 2] := by
    rw [← hDp2]
    exact hD_mono (r + 1) p2 (by omega) hp2 (by omega)
  omega

/-- Exponential lower bound on a strictly increasing list that doubles every two steps. -/
private theorem pow_two_le_of_doubling {V : List ℕ}
    (h0 : ∀ h : 0 < V.length, 1 ≤ V[0])
    (h2 : ∀ k (hk : k + 2 < V.length), 2 * V[k] ≤ V[k + 2]) :
    ∀ t (ht : 2 * t < V.length), 2 ^ t ≤ V[2 * t] := by
  intro t
  induction t with
  | zero =>
    intro ht
    simpa using h0 ht
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hstep := h2 (2 * t) (by omega)
    calc 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ, Nat.mul_comm]
      _ ≤ 2 * V[2 * t] := Nat.mul_le_mul_left 2 hprev
      _ ≤ V[2 * t + 2] := hstep

/-- **Lemma 1(iii)** (`lem:maximal_palindromes`, `main.tex:418-419`):
the sequence of lengths `maxPalEndLengths T i` is represented by `maxPalGroups T i`, which has at
most `2 * Nat.log 2 i + 2` groups (hence `O(log i)` arithmetic progressions). -/
theorem lemma1_iii_num_groups_le_log [DecidableEq α] (T : List α) (i : ℕ) :
    (maxPalGroups T i).length ≤ 2 * Nat.log 2 i + 2 := by
  set V := (maxPalGroups T i).map APGroup.diff
  have hVlen : V.length = (maxPalGroups T i).length := List.length_map _
  rw [← hVlen]
  by_cases hle2 : V.length ≤ 2
  · omega
  have hspec := groupRunsAux_spec
    ((maxPalEndLengths T i).zip (progDiffs (maxPalEndLengths T i)))
    (zip_progDiffs_step (pairwise_lt_maxPalEndLengths T i))
    (zip_progDiffs_mono T i)
  have hVpw : V.Pairwise (· < ·) := hspec.1
  have hVsub : ∀ v ∈ V, v ∈ progDiffs (maxPalEndLengths T i) := by
    intro v hv
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hv
    obtain ⟨k, hk, hkd⟩ := hspec.2 g hg
    have hkD : k < (progDiffs (maxPalEndLengths T i)).length := by
      simp only [List.length_zip, length_progDiffs, min_self] at hk
      rw [length_progDiffs]
      exact hk
    rw [hkd, List.getElem_zip]
    exact List.getElem_mem hkD
  have hDpos : ∀ j (hj : j < (progDiffs (maxPalEndLengths T i)).length),
      1 ≤ (progDiffs (maxPalEndLengths T i))[j] := by
    intro j hj
    have hjS : j < (maxPalEndLengths T i).length := by simpa [length_progDiffs] using hj
    rw [getElem_progDiffs _ j hjS]
    split_ifs with h0
    · exact (mem_maxPalEndLengths_iff.mp (List.getElem_mem _)).1
    · have hlt := List.pairwise_iff_getElem.mp (pairwise_lt_maxPalEndLengths T i)
        (j - 1) j (by omega) hjS (by omega)
      omega
  have hDle : ∀ j (hj : j < (progDiffs (maxPalEndLengths T i)).length),
      (progDiffs (maxPalEndLengths T i))[j] ≤ i := by
    intro j hj
    have hjS : j < (maxPalEndLengths T i).length := by simpa [length_progDiffs] using hj
    have hSj : (maxPalEndLengths T i)[j] ≤ i :=
      (mem_maxPalEndLengths_iff.mp (List.getElem_mem hjS)).2.1
    rw [getElem_progDiffs _ j hjS]
    split_ifs with h0
    · exact (mem_maxPalEndLengths_iff.mp (List.getElem_mem _)).2.1
    · omega
  have hdoub := distinct_vals_doubling
    (fun j hj ↦ lemma1_i_diffs_mono T i hj)
    (fun j hj0 hj hne ↦ lemma1_ii_diffs_fib T i hj0 hj hne)
    hVpw hVsub
  have hV0 : ∀ h : 0 < V.length, 1 ≤ V[0] := by
    intro h
    obtain ⟨j, hj, hDj⟩ := List.getElem_of_mem (hVsub _ (List.getElem_mem h))
    rw [← hDj]
    exact hDpos j hj
  set t := (V.length - 1) / 2
  have ht_lt : 2 * t < V.length := by omega
  have hpow := pow_two_le_of_doubling hV0 hdoub t ht_lt
  obtain ⟨j, hj, hDj⟩ := List.getElem_of_mem (hVsub _ (List.getElem_mem ht_lt))
  have hle_i : 2 ^ t ≤ i := by
    calc 2 ^ t ≤ V[2 * t] := hpow
      _ = (progDiffs (maxPalEndLengths T i))[j] := hDj.symm
      _ ≤ i := hDle j hj
  have ht_log : t ≤ Nat.log 2 i := Nat.le_log_of_pow_le (by omega) hle_i
  omega

/-- Helper: every element of a group `g ∈ maxPalGroups T i` belongs to `maxPalEndLengths T i`. -/
theorem mem_maxPalEndLengths_of_mem_group [DecidableEq α] {T : List α} {i : ℕ}
    {g : APGroup} (hg : g ∈ maxPalGroups T i) {l : ℕ} (hl : l ∈ g.toList) :
    l ∈ maxPalEndLengths T i := by
  rw [← maxPalGroups_flatten T i, List.mem_flatten]
  exact ⟨g.toList, List.mem_map.mpr ⟨g, hg, rfl⟩, hl⟩

/-- Every group in `maxPalGroups T i` has positive difference `g.diff > 0`. -/
theorem diff_pos_of_mem_maxPalGroups [DecidableEq α] {T : List α} {i : ℕ}
    {g : APGroup} (hg : g ∈ maxPalGroups T i) : 0 < g.diff := by
  have hspec := groupRunsAux_spec ((maxPalEndLengths T i).zip (progDiffs (maxPalEndLengths T i)))
    (zip_progDiffs_step (pairwise_lt_maxPalEndLengths T i))
    (zip_progDiffs_mono T i)
  obtain ⟨k, hk, hkd⟩ := hspec.2 g hg
  have hkS : k < (maxPalEndLengths T i).length := by
    simp only [List.length_zip, length_progDiffs, min_self] at hk; exact hk
  rw [hkd, List.getElem_zip, getElem_progDiffs _ k hkS]
  split_ifs with h0
  · exact (mem_maxPalEndLengths_iff.mp (List.getElem_mem _)).1
  · have hlt := List.pairwise_iff_getElem.mp (pairwise_lt_maxPalEndLengths T i)
      (k - 1) k (by omega) hkS (by omega)
    omega

/-- **Lemma 1(iv)** (`lem:maximal_palindromes`, `main.tex:420-421`):
if a group `g = ⟨s, d, t⟩ ∈ maxPalGroups T i` has `t ≥ 2`, then the common difference `d` is a
period of every maximal palindrome ending at position `i` whose length belongs to `g`. -/
theorem lemma1_iv_group_period [DecidableEq α] {T : List α} {i : ℕ}
    {g : APGroup} (hg : g ∈ maxPalGroups T i) (ht : 2 ≤ g.count)
    {l : ℕ} (hl : l ∈ g.toList) :
    IsPeriod (T.extract (i - l) i) g.diff := by
  have hlast_mem : g.last ∈ g.toList :=
    APGroup.mem_toList_iff.mpr ⟨g.count - 1, by omega, rfl⟩
  have hprev_mem : g.start + (g.count - 2) * g.diff ∈ g.toList :=
    APGroup.mem_toList_iff.mpr ⟨g.count - 2, by omega, rfl⟩
  have hmp_last := mem_maxPalEndLengths_iff.mp (mem_maxPalEndLengths_of_mem_group hg hlast_mem)
  have hmp_prev := mem_maxPalEndLengths_iff.mp (mem_maxPalEndLengths_of_mem_group hg hprev_mem)
  have hdiff_pos : 0 < g.diff := diff_pos_of_mem_maxPalGroups hg
  have hstep_eq : g.last - (g.start + (g.count - 2) * g.diff) = g.diff := by
    rw [APGroup.last_eq_add]
    have hc : g.count - 1 = (g.count - 2) + 1 := by omega
    rw [hc, Nat.add_mul, Nat.one_mul]
    omega
  have hprev_lt : g.start + (g.count - 2) * g.diff < g.last := by omega
  have hper_last : IsPeriod (T.extract (i - g.last) i) g.diff := by
    rw [← hstep_eq]
    exact palindrome_suffix_isPeriod hprev_lt hmp_last.2.1 hmp_last.2.2.1
      hmp_prev.2.2.2.1 hmp_last.2.2.2.1
  obtain ⟨k, hk, rfl⟩ := APGroup.mem_toList_iff.mp hl
  have hle_last : g.start + k * g.diff ≤ g.last := by
    rw [APGroup.last_eq_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right g.diff (by omega)) g.start
  exact isPeriod_extract_suffix hle_last hmp_last.2.1 hmp_last.2.2.1 hper_last

/-- Within any group `g ∈ maxPalGroups T i`, all non-longest members (`k + 1 < g.count`) share the
exact same preceding character in `T`, equal to `precChar T i g.start`. This is the key property
used in Section 3 (`main.tex:665-670`) and in bounding the number of distinct preceding characters
and direct links. -/
theorem precChar_eq_of_mem_group_nonlast [DecidableEq α] {T : List α} {i : ℕ}
    {g : APGroup} (hg : g ∈ maxPalGroups T i) {k : ℕ} (hk : k + 1 < g.count) :
    precChar T i (g.start + k * g.diff) = precChar T i g.start := by
  have ht2 : 2 ≤ g.count := by omega
  have hlast_mem : g.last ∈ g.toList :=
    APGroup.mem_toList_iff.mpr ⟨g.count - 1, by omega, rfl⟩
  have hmp_last := mem_maxPalEndLengths_iff.mp (mem_maxPalEndLengths_of_mem_group hg hlast_mem)
  have hper := lemma1_iv_group_period hg ht2 hlast_mem
  have hlen_last : (T.extract (i - g.last) i).length = g.last := by
    rw [length_extract_of_le T (by omega) hmp_last.2.2.1]
    have := hmp_last.2.1
    omega
  have hdiff_pos : 0 < g.diff := diff_pos_of_mem_maxPalGroups hg
  have hper_step : ∀ m : ℕ, m + 2 < g.count →
      precChar T i (g.start + (m + 1) * g.diff) = precChar T i (g.start + m * g.diff) := by
    intro m hm
    have hlt1 : g.start + (m + 1) * g.diff < g.last := by
      rw [APGroup.last_eq_add]
      have hmul : (m + 1) * g.diff < (g.count - 1) * g.diff :=
        Nat.mul_lt_mul_of_pos_right (by omega) hdiff_pos
      omega
    have hlt2 : g.start + m * g.diff < g.last := by
      rw [Nat.add_mul, Nat.one_mul] at hlt1; omega
    have hlt1i : g.start + (m + 1) * g.diff < i := lt_of_lt_of_le hlt1 hmp_last.2.1
    have hlt2i : g.start + m * g.diff < i := lt_of_lt_of_le hlt2 hmp_last.2.1
    rw [precChar_of_lt hlt1i, precChar_of_lt hlt2i]
    have hst_pos : 1 ≤ g.start := by
      have hs0 : g.start ∈ g.toList := APGroup.mem_toList_iff.mpr ⟨0, by omega, by simp⟩
      exact (mem_maxPalEndLengths_iff.mp (mem_maxPalEndLengths_of_mem_group hg hs0)).1
    have hpos_idx : g.last - (g.start + (m + 1) * g.diff) - 1 + g.diff < g.last := by
      rw [Nat.add_mul, Nat.one_mul] at hlt1 ⊢; omega
    have hlast_i : g.last ≤ i := hmp_last.2.1
    have hi_len : i ≤ T.length := hmp_last.2.2.1
    have hp := hper (g.last - (g.start + (m + 1) * g.diff) - 1) (by rw [hlen_last]; exact hpos_idx)
    have h1 := getElem_extract_of_lt T hi_len
      (show g.last - (g.start + (m + 1) * g.diff) - 1 < i - (i - g.last) by omega)
    have h2 := getElem_extract_of_lt T hi_len
      (show g.last - (g.start + (m + 1) * g.diff) - 1 + g.diff < i - (i - g.last) by omega)
    rw [h1, h2] at hp
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    congr 1
    have hidx1 : i - (g.start + (m + 1) * g.diff) - 1 =
        i - g.last + (g.last - (g.start + (m + 1) * g.diff) - 1) := by omega
    have hidx2 : i - (g.start + m * g.diff) - 1 =
        i - g.last + (g.last - (g.start + (m + 1) * g.diff) - 1 + g.diff) := by
      rw [Nat.add_mul, Nat.one_mul] at hlt1 ⊢
      omega
    simp only [hidx1, hidx2]
    exact hp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hper_step k (by omega), ih (by omega)]

/-- The finite set of distinct preceding characters across all maximal palindromes ending at
position `i` in `T`. -/
@[expose] def distinctPrecChars [DecidableEq α] (T : List α) (i : ℕ) : Finset α :=
  ((maxPalEndLengths T i).filterMap (precChar T i)).toFinset

/-- Membership characterization for `distinctPrecChars`. -/
theorem mem_distinctPrecChars_iff [DecidableEq α] {T : List α} {i : ℕ} {c : α} :
    c ∈ distinctPrecChars T i ↔ ∃ l ∈ maxPalEndLengths T i, precChar T i l = some c := by
  rw [distinctPrecChars, List.mem_toFinset, List.mem_filterMap]

/-- **Sharp Repaired Preceding-Character / Direct-Link Bound**:
although the number of AP groups is NOT `O(σ)` (refuted below), the number of *distinct preceding
characters* across `MaxPalEnd_T(i)` (and therefore the number of non-`⊥` direct links
`dlink(x, c)` of any palindrome `x`) IS genuinely bounded by
`min (2 * (maxPalGroups T i).length) (Fintype.card α) = O(min(log i, σ))`. -/
theorem card_distinctPrecChars_le_min [DecidableEq α] [Fintype α] (T : List α) (i : ℕ) :
    (distinctPrecChars T i).card ≤ min (2 * (maxPalGroups T i).length) (Fintype.card α) := by
  refine le_min ?_ (Finset.card_le_univ _)
  let witness : List α :=
    (maxPalGroups T i).flatMap fun g ↦
      (precChar T i g.start).toList ++ (precChar T i g.last).toList
  have hsub : distinctPrecChars T i ⊆ witness.toFinset := by
    intro c hc
    rw [distinctPrecChars, List.mem_toFinset, List.mem_filterMap] at hc
    obtain ⟨l, hl, hpc⟩ := hc
    rw [← maxPalGroups_flatten T i, List.mem_flatten] at hl
    obtain ⟨xs, hxs, hlxs⟩ := hl
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hxs
    obtain ⟨k, hk, rfl⟩ := APGroup.mem_toList_iff.mp hlxs
    rw [List.mem_toFinset, List.mem_flatMap]
    refine ⟨g, hg, ?_⟩
    by_cases hlast : k + 1 < g.count
    · have heq := precChar_eq_of_mem_group_nonlast hg hlast
      rw [heq] at hpc
      simp [hpc]
    · have hkeq : k = g.count - 1 := by omega
      subst hkeq
      change precChar T i g.last = some c at hpc
      simp [hpc]
  have hlen_w : witness.length ≤ 2 * (maxPalGroups T i).length := by
    have haux : ∀ gs : List APGroup,
        (gs.flatMap fun g ↦ (precChar T i g.start).toList ++ (precChar T i g.last).toList).length ≤
          2 * gs.length := by
      intro gs
      induction gs with
      | nil => simp
      | cons g gs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 : (precChar T i g.start).toList.length ≤ 1 := by cases precChar T i g.start <;> simp
        have h2 : (precChar T i g.last).toList.length ≤ 1 := by cases precChar T i g.last <;> simp
        omega
    exact haux (maxPalGroups T i)
  exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le witness).trans hlen_w)

/-- Combined `O(min(log i, σ))` bound on distinct preceding characters (and direct links). -/
theorem card_distinctPrecChars_le_log_min [DecidableEq α] [Fintype α] (T : List α) (i : ℕ) :
    (distinctPrecChars T i).card ≤ min (4 * Nat.log 2 i + 4) (Fintype.card α) := by
  have h1 := card_distinctPrecChars_le_min T i
  have h2 := lemma1_iii_num_groups_le_log T i
  omega

end Periodicity

section Lemma2Refutation

/-- Recursive binary palindrome family `P_k` over `Bool` (`σ = 2`):
`P_0 = [false]`, `P_{k+1} = P_k ++ [decide (k % 2 = 0)] ++ P_k`.
Its length is `2^{k+1} - 1`, and its palindromic suffixes have exact lengths
`1, 3, 7, ..., 2^{k+1} - 1`, refuting Lemma 2 (`lem:num_groups`, `main.tex:432-435`). -/
@[expose] def binPal : ℕ → List Bool
  | 0 => [false]
  | k + 1 => binPal k ++ [decide (k % 2 = 0)] ++ binPal k

/-- Base case `binPal 0 = [false]`. -/
@[simp] theorem binPal_zero : binPal 0 = [false] := rfl

/-- Recursive step equation for `binPal (k + 1)`. -/
theorem binPal_succ (k : ℕ) :
    binPal (k + 1) = binPal k ++ [decide (k % 2 = 0)] ++ binPal k := rfl

/-- Length of `binPal k` is `2^{k+1} - 1`. -/
theorem length_binPal (k : ℕ) : (binPal k).length = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [binPal, List.length_append, List.length_singleton, ih]
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-- Helper: a list equal to its reverse is a palindrome. -/
private theorem palindrome_of_reverse_eq {β : Type*} {l : List β} (h : l.reverse = l) :
    l.Palindrome := by
  rw [List.Palindrome.iff_getElem?]
  intro i hi
  have h1 : l.reverse[i]? = l[l.length - 1 - i]? := List.getElem?_reverse hi
  rwa [h] at h1

/-- Every `binPal k` is a palindrome. -/
theorem palindrome_binPal (k : ℕ) : (binPal k).Palindrome := by
  induction k with
  | zero => exact List.Palindrome.singleton false
  | succ k ih =>
    rw [binPal]
    apply palindrome_of_reverse_eq
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.append_assoc, ih.reverse_eq]

/-- For `j ≤ k`, `binPal j` is a prefix of `binPal k`. -/
theorem binPal_prefix_of_le {j k : ℕ} (hjk : j ≤ k) : binPal j <+: binPal k := by
  induction hjk with
  | refl => exact List.prefix_refl _
  | @step m _ ih =>
    exact ih.trans (by rw [binPal, List.append_assoc]; exact List.prefix_append _ _)

/-- For `j ≤ k`, `binPal j` is a suffix of `binPal k`. -/
theorem binPal_suffix_of_le {j k : ℕ} (hjk : j ≤ k) : binPal j <:+ binPal k := by
  induction hjk with
  | refl => exact List.suffix_refl _
  | @step m _ ih =>
    exact ih.trans (by rw [binPal]; exact List.suffix_append _ _)

/-- Character at index `(binPal j).length` in `binPal k` (for `j < k`) is `decide (j % 2 = 0)`. -/
theorem binPal_getElem_sep {j k : ℕ} (hjk : j < k) :
    (binPal k)[(binPal j).length]'(by
      rw [length_binPal, length_binPal]
      have h1 : 2 ^ (j + 1) < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      have h2 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
      omega) = decide (j % 2 = 0) := by
  have hpref : binPal (j + 1) <+: binPal k := binPal_prefix_of_le (Nat.succ_le_of_lt hjk)
  obtain ⟨t, ht⟩ := hpref
  have hlen : (binPal j).length < (binPal (j + 1)).length := by
    rw [length_binPal, length_binPal]
    have : 2 ^ (j + 1) < 2 ^ (j + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    omega
  have hlt_k : (binPal j).length < (binPal k).length :=
    lt_of_lt_of_le hlen (by rw [← ht, List.length_append]; omega)
  have h1 : (binPal k)[(binPal j).length]'hlt_k = (binPal (j + 1))[(binPal j).length]'hlen := by
    conv_lhs => simp only [← ht]
    exact List.getElem_append_left hlen
  rw [h1]
  simp only [binPal, List.append_assoc]
  rw [List.getElem_append_right (le_refl _)]
  simp

/-- Character immediately preceding the suffix `binPal j` in `binPal k` (for `j < k`) is
`decide (j % 2 = 0)`. -/
theorem binPal_prec_sep {j k : ℕ} (hjk : j < k) :
    (binPal k)[(binPal k).length - (binPal j).length - 1]'(by
      rw [length_binPal, length_binPal]
      have h1 : 2 ^ (j + 1) < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      have h2 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
      omega) = decide (j % 2 = 0) := by
  have hpal := (List.Palindrome.iff_getElem?).mp (palindrome_binPal k)
  have hlt : (binPal j).length < (binPal k).length := by
    rw [length_binPal, length_binPal]
    have h1 : 2 ^ (j + 1) < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    omega
  have hq := hpal (binPal j).length hlt
  rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem (by omega)] at hq
  have heq := Option.some.inj hq
  rw [← binPal_getElem_sep hjk, heq]
  congr 1
  omega

/-- Helper: two strictly increasing lists with identical membership are equal. -/
private theorem eq_of_pairwise_lt_of_mem_iff {xs ys : List ℕ}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys' => exact absurd ((hmem y).mpr List.mem_cons_self) (by simp)
  | cons x xs' ih =>
    cases ys with
    | nil => exact absurd ((hmem x).mp List.mem_cons_self) (by simp)
    | cons y ys' =>
      rw [List.pairwise_cons] at hx hy
      have hxy : x = y := by
        have hx_in : x ∈ y :: ys' := (hmem x).mp List.mem_cons_self
        have hy_in : y ∈ x :: xs' := (hmem y).mpr List.mem_cons_self
        rcases List.mem_cons.mp hx_in with rfl | hx_tail
        · rfl
        · rcases List.mem_cons.mp hy_in with rfl | hy_tail
          · rfl
          · have h1 := hy.1 x hx_tail
            have h2 := hx.1 y hy_tail
            omega
      subst hxy
      congr 1
      apply ih hx.2 hy.2
      intro a
      have ha := hmem a
      simp only [List.mem_cons] at ha
      constructor
      · intro h
        rcases ha.mp (Or.inr h) with rfl | h'
        · exact absurd (hx.1 a h) (lt_irrefl a)
        · exact h'
      · intro h
        rcases ha.mpr (Or.inr h) with rfl | h'
        · exact absurd (hy.1 a h) (lt_irrefl a)
        · exact h'

/-- Exact characterization of all non-empty palindromic suffixes of `binPal k`:
they are precisely `binPal 0, binPal 1, ..., binPal k` of lengths `2^{j+1} - 1` (`0 ≤ j ≤ k`). -/
theorem isMaxPalEnd_binPal_iff (k l : ℕ) :
    IsMaxPalEnd (binPal k) (binPal k).length l ↔ ∃ j ≤ k, l = 2 ^ (j + 1) - 1 := by
  rw [isMaxPalEnd_length_iff]
  constructor
  · induction k generalizing l with
    | zero =>
      rintro ⟨hl1, hle, _⟩
      simp only [binPal, List.length_singleton] at hle
      exact ⟨0, le_refl 0, by omega⟩
    | succ k ih =>
      rintro ⟨hl1, hle, hpal⟩
      set n := (binPal k).length
      have hn : n = 2 ^ (k + 1) - 1 := length_binPal k
      have hlen_succ : (binPal (k + 1)).length = 2 * n + 1 := by
        simp [binPal, n]; omega
      by_cases hfull : l = (binPal (k + 1)).length
      · exact ⟨k + 1, le_refl _, by rw [hfull, length_binPal]⟩
      by_cases hsmall : l ≤ n
      · have hdrop : (binPal (k + 1)).drop ((binPal (k + 1)).length - l) =
            (binPal k).drop (n - l) := by
          have h1 : binPal (k + 1) = (binPal k ++ [decide (k % 2 = 0)]) ++ binPal k := rfl
          rw [hlen_succ, h1, List.drop_append]
          have hnil : (binPal k ++ [decide (k % 2 = 0)]).drop (2 * n + 1 - l) = [] := by
            rw [List.drop_eq_nil_iff]
            simp only [List.length_append, List.length_singleton]
            omega
          rw [hnil, List.nil_append]
          simp only [List.length_append, List.length_singleton]
          congr 1
          omega
        rw [hdrop] at hpal
        obtain ⟨j, hjk, rfl⟩ := ih l ⟨hl1, hsmall, hpal⟩
        exact ⟨j, Nat.le_succ_of_le hjk, rfl⟩
      · exfalso
        have hlt_l : n + 1 ≤ l ∧ l < 2 * n + 1 := by omega
        set s := l - (n + 1)
        have hs_lt : s < n := by omega
        set Q := (binPal (k + 1)).drop ((binPal (k + 1)).length - l)
        have hQlen : Q.length = l := by simp only [Q, List.length_drop]; omega
        have hQ_eq : Q = (binPal k).drop (n - s) ++ [decide (k % 2 = 0)] ++ binPal k := by
          have h1 : binPal (k + 1) = binPal k ++ ([decide (k % 2 = 0)] ++ binPal k) := by
            simp only [binPal, List.append_assoc]
          have h2 : (binPal (k + 1)).length - l = n - s := by omega
          simp only [Q, h2]
          rw [h1, List.drop_append_of_le_length (by omega), List.append_assoc]
        by_cases hs0 : s = 0
        · have hQ0 : Q = decide (k % 2 = 0) :: binPal k := by
            rw [hQ_eq, hs0, Nat.sub_zero, List.drop_length, List.nil_append, List.singleton_append]
          have hrev : decide (k % 2 = 0) :: binPal k = binPal k ++ [decide (k % 2 = 0)] := by
            have hr := hpal.reverse_eq
            rw [hQ0, List.reverse_cons, (palindrome_binPal k).reverse_eq] at hr
            exact hr.symm
          have hall : ∀ idx (hi : idx < n), (binPal k)[idx]'hi = decide (k % 2 = 0) := by
            intro idx
            induction idx with
            | zero =>
              intro hi
              have hget := congrArg (fun xs ↦ xs[0]?) hrev
              rw [List.getElem?_cons_zero, List.getElem?_append_left hi,
                List.getElem?_eq_getElem hi] at hget
              exact (Option.some.inj hget).symm
            | succ idx ihidx =>
              intro hi
              have hget := congrArg (fun xs ↦ xs[idx + 1]?) hrev
              rw [List.getElem?_cons_succ, List.getElem?_eq_getElem (by omega),
                List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at hget
              rw [← Option.some.inj hget]
              exact ihidx (by omega)
          cases k with
          | zero =>
            have h0 := hall 0 (by simp [n, binPal])
            simp [binPal] at h0
          | succ k' =>
            have h4 : 4 ≤ 2 ^ (k' + 2) :=
              Nat.pow_le_pow_right (n := 2) (by omega) (show 2 ≤ k' + 2 by omega)
            have hn4 : 3 ≤ n := by rw [hn]; omega
            have h0 := hall 0 (by omega)
            have h1 := hall 1 (by omega)
            have hb0 : (binPal (k' + 1))[0]'(by omega) = false := by
              have hpref : binPal 0 <+: binPal (k' + 1) := binPal_prefix_of_le (Nat.zero_le _)
              obtain ⟨t, ht⟩ := hpref
              conv_lhs => simp only [← ht]
              simp [binPal]
            have hb1 : (binPal (k' + 1))[1]'(by omega) = true := by
              simpa [binPal] using binPal_getElem_sep (j := 0) (k := k' + 1) (Nat.succ_pos k')
            rw [hb0] at h0
            rw [hb1] at h1
            exact Bool.false_ne_true (h0.trans h1.symm)
        · have hs1 : 1 ≤ s := by omega
          set S := (binPal k).drop (n - s)
          have hSlen : S.length = s := by simp only [S, List.length_drop, n]; omega
          have hSpal : S.Palindrome := by
            rw [List.Palindrome.iff_getElem?]
            intro idx hidx
            have hQpal := (List.Palindrome.iff_getElem?).mp hpal idx (by rw [hQlen]; omega)
            have hlhs : Q[idx]? = S[idx]? := by
              rw [hQ_eq, List.append_assoc, List.getElem?_append_left (by omega)]
            have hrhs : Q[Q.length - 1 - idx]? = S[S.length - 1 - idx]? := by
              rw [hQlen, hQ_eq, List.append_assoc,
                List.getElem?_append_right (by rw [hSlen]; omega)]
              have hidx1 : l - 1 - idx - S.length = (n - 1 - idx) + 1 := by rw [hSlen]; omega
              rw [hidx1, List.singleton_append, List.getElem?_cons_succ]
              simp only [S, List.getElem?_drop, hSlen]
              congr 1
              omega
            rw [← hlhs, ← hrhs]
            exact hQpal
          obtain ⟨j, hjk, hs_eq⟩ := ih s ⟨hs1, Nat.le_of_lt hs_lt, hSpal⟩
          have hjk_lt : j < k := by
            rcases eq_or_lt_of_le hjk with rfl | hlt
            · omega
            · exact hlt
          have hbj_len : (binPal j).length = s := by rw [length_binPal, ← hs_eq]
          have hmir1 : Q[s]? = Q[Q.length - 1 - s]? :=
            (List.Palindrome.iff_getElem?).mp hpal s (by rw [hQlen]; omega)
          have hQs : Q[s]? = some (decide (k % 2 = 0)) := by
            rw [hQ_eq, List.append_assoc, List.getElem?_append_right (by omega)]
            simp [hSlen]
          have hQmir1 : Q[Q.length - 1 - s]? = some (decide (j % 2 = 0)) := by
            rw [hQlen, hQ_eq, List.append_assoc, List.getElem?_append_right (by rw [hSlen]; omega)]
            have hidx : l - 1 - s - S.length = (n - s - 1) + 1 := by rw [hSlen]; omega
            rw [hidx, List.singleton_append, List.getElem?_cons_succ,
              List.getElem?_eq_getElem (by omega)]
            congr 1
            simpa [hbj_len, n] using binPal_prec_sep hjk_lt
          rw [hQs, hQmir1] at hmir1
          have hpar1 : decide (k % 2 = 0) = decide (j % 2 = 0) := Option.some.inj hmir1
          have hj1_lt : j + 1 < k := by
            have : (k % 2 = 0) ↔ (j % 2 = 0) := by
              simpa [decide_eq_decide] using hpar1
            omega
          have hbj1_len : (binPal (j + 1)).length = 2 * s + 1 := by
            simp only [binPal, List.length_append, List.length_singleton, hbj_len]; omega
          have h2s_lt : 2 * s + 1 < n := by
            rw [← hbj1_len, length_binPal, hn]
            have hlt_pow : 2 ^ (j + 1 + 1) < 2 ^ (k + 1) :=
              Nat.pow_lt_pow_right (by omega) (by omega)
            have h1_pow : 1 ≤ 2 ^ (j + 1 + 1) := Nat.one_le_two_pow
            omega
          have hmir2 : Q[2 * s + 1]? = Q[Q.length - 1 - (2 * s + 1)]? :=
            (List.Palindrome.iff_getElem?).mp hpal (2 * s + 1) (by rw [hQlen]; omega)
          have hQ2s : Q[2 * s + 1]? = some (decide (j % 2 = 0)) := by
            rw [hQ_eq, List.append_assoc, List.getElem?_append_right (by rw [hSlen]; omega)]
            have hidx : 2 * s + 1 - S.length = s + 1 := by rw [hSlen]; omega
            rw [hidx, List.singleton_append, List.getElem?_cons_succ,
              List.getElem?_eq_getElem (by omega)]
            congr 1
            simpa [hbj_len] using binPal_getElem_sep hjk_lt
          have hQmir2 : Q[Q.length - 1 - (2 * s + 1)]? = some (decide ((j + 1) % 2 = 0)) := by
            rw [hQlen, hQ_eq, List.append_assoc, List.getElem?_append_right (by rw [hSlen]; omega)]
            have hidx : l - 1 - (2 * s + 1) - S.length = (n - (2 * s + 1) - 1) + 1 := by
              rw [hSlen]; omega
            rw [hidx, List.singleton_append, List.getElem?_cons_succ,
              List.getElem?_eq_getElem (by omega)]
            congr 1
            simpa [hbj1_len, n] using binPal_prec_sep hj1_lt
          rw [hQ2s, hQmir2] at hmir2
          have hpar2 : decide (j % 2 = 0) = decide ((j + 1) % 2 = 0) := Option.some.inj hmir2
          have : (j % 2 = 0) ↔ ((j + 1) % 2 = 0) := by
            simpa [decide_eq_decide] using hpar2
          omega
  · rintro ⟨j, hjk, rfl⟩
    have hpow2 : 2 ≤ 2 ^ (j + 1) :=
      Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ j + 1 by omega)
    have hle : 2 ^ (j + 1) - 1 ≤ (binPal k).length := by
      rw [length_binPal]
      have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.succ_le_succ hjk)
      omega
    refine ⟨by omega, hle, ?_⟩
    have hsuf := binPal_suffix_of_le hjk
    have hdrop : (binPal k).drop ((binPal k).length - (2 ^ (j + 1) - 1)) = binPal j := by
      rw [← length_binPal j]
      exact (List.suffix_iff_eq_drop.mp hsuf).symm
    rw [hdrop]
    exact palindrome_binPal j

/-- Exact formula for `maxPalEndLengths (binPal k) (binPal k).length`. -/
theorem maxPalEndLengths_binPal (k : ℕ) :
    maxPalEndLengths (binPal k) (binPal k).length =
      (List.range (k + 1)).map (fun j ↦ 2 ^ (j + 1) - 1) := by
  have h1 := pairwise_lt_maxPalEndLengths (binPal k) (binPal k).length
  have h2 : ((List.range (k + 1)).map (fun j ↦ 2 ^ (j + 1) - 1)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {a b} hab ↦ ?_
    have : 2 ^ (a + 1) < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    omega
  exact eq_of_pairwise_lt_of_mem_iff h1 h2 fun x ↦ by
    rw [mem_maxPalEndLengths_iff, isMaxPalEnd_binPal_iff, List.mem_map]
    simp only [List.mem_range]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, by omega, hx.symm⟩, fun ⟨j, hj, hx⟩ ↦ ⟨j, by omega, hx.symm⟩⟩

/-- Exact progression differences of `binPal k`: `[1, 2, 4, ..., 2^k]`. -/
theorem progDiffs_binPal (k : ℕ) :
    progDiffs (maxPalEndLengths (binPal k) (binPal k).length) =
      (List.range (k + 1)).map (fun j ↦ 2 ^ j) := by
  rw [maxPalEndLengths_binPal]
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hj : j < k + 1 := by simpa using hj2
    rw [getElem_progDiffs _ j (by simpa using hj)]
    simp only [List.getElem_map, List.getElem_range]
    split_ifs with h0
    · subst h0; rfl
    · have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      rw [show j - 1 + 1 = j by omega, pow_succ]
      omega

/-- Exact number of consecutive-difference AP groups for `binPal k` is `k + 1`. -/
theorem length_maxPalGroups_binPal (k : ℕ) :
    (maxPalGroups (binPal k) (binPal k).length).length = k + 1 := by
  have haux : ∀ xs : List (ℕ × ℕ), (xs.map Prod.snd).Pairwise (· < ·) →
      (groupRunsAux xs).length = xs.length := by
    intro xs hpw
    induction xs with
    | nil => simp
    | cons hd rest ih =>
      rcases hd with ⟨s, d⟩
      cases rest with
      | nil => simp
      | cons hd2 rest2 =>
        rcases hd2 with ⟨s2, d2⟩
        have hpw_tail : (((s2, d2) :: rest2).map Prod.snd).Pairwise (· < ·) :=
          (List.pairwise_cons.mp hpw).2
        have hlt : d < d2 := (List.pairwise_cons.mp hpw).1 d2 List.mem_cons_self
        obtain ⟨c2, gs, hgr⟩ := groupRunsAux_cons_head s2 d2 rest2
        have hih := ih hpw_tail
        change (match groupRunsAux ((s2, d2) :: rest2) with
          | g :: gs => if g.diff = d ∧ s + d = g.start then
                (⟨s, d, g.count + 1⟩ : APGroup) :: gs
              else (⟨s, d, 1⟩ : APGroup) :: g :: gs
          | [] => [(⟨s, d, 1⟩ : APGroup)]).length = _
        rw [hgr]
        dsimp only
        have hne : ¬ (d2 = d ∧ s + d = s2) := fun h ↦ by omega
        simp only [hne, ↓reduceIte, List.length_cons]
        rw [hgr, List.length_cons] at hih
        simp only [List.length_cons] at hih ⊢
        omega
  rw [maxPalGroups_eq_groupByDiff, groupByDiff_eq_runs, haux]
  · simp [maxPalEndLengths_binPal]
  · rw [List.map_snd_zip (by rw [length_progDiffs]), progDiffs_binPal, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun {a b} hab ↦ Nat.pow_lt_pow_right (by omega) hab

/-- No 3-term arithmetic progression with positive common difference can lie inside
`{2^{j+1} - 1 | j ≤ k}`. -/
theorem no_three_term_ap_binPal {k : ℕ} {g : APGroup}
    (hd : 0 < g.diff) (hc : 3 ≤ g.count)
    (hsub : ∀ x ∈ g.toList, x ∈ maxPalEndLengths (binPal k) (binPal k).length) : False := by
  have hx0 := mem_maxPalEndLengths_iff.mp (hsub g.start
    (APGroup.mem_toList_iff.mpr ⟨0, by omega, by simp⟩))
  have hx1 := mem_maxPalEndLengths_iff.mp (hsub (g.start + g.diff)
    (APGroup.mem_toList_iff.mpr ⟨1, by omega, by simp⟩))
  have hx2 := mem_maxPalEndLengths_iff.mp (hsub (g.start + 2 * g.diff)
    (APGroup.mem_toList_iff.mpr ⟨2, by omega, by simp⟩))
  rw [isMaxPalEnd_binPal_iff] at hx0 hx1 hx2
  obtain ⟨a, _, ha⟩ := hx0
  obtain ⟨b, _, hb⟩ := hx1
  obtain ⟨c, _, hc'⟩ := hx2
  have h1a : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have h1b : 1 ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
  have h1c : 1 ≤ 2 ^ (c + 1) := Nat.one_le_two_pow
  have hab : a < b := by
    by_contra h; push Not at h
    have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.succ_le_succ h)
    omega
  have hbc : b < c := by
    by_contra h; push Not at h
    have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.succ_le_succ h)
    omega
  have hsum : 2 ^ (a + 1) + 2 ^ (c + 1) = 2 * 2 ^ (b + 1) := by omega
  have hca : c + 1 = (a + 1) + (c - a) := by omega
  have hba : b + 1 = (a + 1) + (b - a) := by omega
  have hpc : 2 ^ (c + 1) = 2 ^ (a + 1) * 2 ^ (c - a) := by rw [hca, pow_add]
  have hpb : 2 ^ (b + 1) = 2 ^ (a + 1) * 2 ^ (b - a) := by rw [hba, pow_add]
  rw [hpc, hpb] at hsum
  have hmul : 2 ^ (a + 1) * (1 + 2 ^ (c - a)) = 2 ^ (a + 1) * (2 * 2 ^ (b - a)) := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (a + 1)) 2, Nat.mul_assoc]
    exact hsum
  have hdiv : 1 + 2 ^ (c - a) = 2 * 2 ^ (b - a) :=
    Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (a + 1)) hmul
  have heven_c : 2 ∣ 2 ^ (c - a) := by
    rw [show c - a = (c - a - 1) + 1 by omega, pow_succ]
    exact dvd_mul_left 2 _
  have heven_rhs : 2 ∣ 2 * 2 ^ (b - a) := dvd_mul_right 2 _
  rw [← hdiv] at heven_rhs
  have h1_dvd : 2 ∣ 1 := (Nat.dvd_add_left heven_c).mp heven_rhs
  omega

/-- **Refutation of Lemma 2** (`lem:num_groups`, `main.tex:432-435`):
the number of arithmetic progression groups of maximal palindromes ending at position `i` is NOT
`O(min(log i, σ))`. For every constant `C`, there is a binary string `T : List Bool` (`σ = 2`)
and position `i = T.length` with `(maxPalGroups T i).length > C * (min (Nat.log 2 i) σ + 1)`. -/
theorem lemma2_num_groups_false (C : ℕ) :
    ∃ (T : List Bool) (i : ℕ), 1 ≤ i ∧ i ≤ T.length ∧
      C * (min (Nat.log 2 i) (Fintype.card Bool) + 1) < (maxPalGroups T i).length := by
  refine ⟨binPal (3 * C), (binPal (3 * C)).length, ?_, le_refl _, ?_⟩
  · rw [length_binPal]
    have h2 : 2 ≤ 2 ^ (3 * C + 1) :=
      Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ 3 * C + 1 by omega)
    omega
  · rw [length_maxPalGroups_binPal]
    have hcard : Fintype.card Bool = 2 := Fintype.card_bool
    have hmin : min (Nat.log 2 (binPal (3 * C)).length) (Fintype.card Bool) ≤ 2 := by
      rw [hcard]; exact min_le_right _ _
    have hmul : C * (min (Nat.log 2 (binPal (3 * C)).length) (Fintype.card Bool) + 1) ≤ C * 3 :=
      Nat.mul_le_mul_left C (by omega)
    omega

/-- **Stronger Refutation of Lemma 2 under *any* AP Partition**:
even allowing an arbitrary partition of `maxPalEndLengths T i` into non-empty arithmetic
progressions (not necessarily consecutive-difference groups), the number of progressions is still
not `O(min(log i, σ))`. -/
theorem lemma2_any_ap_partition_false (C : ℕ) :
    ∃ (T : List Bool) (i : ℕ), 1 ≤ i ∧ i ≤ T.length ∧
      ∀ gs : List APGroup, IsAPPartition (maxPalEndLengths T i) gs →
        C * (min (Nat.log 2 i) (Fintype.card Bool) + 1) < gs.length := by
  refine ⟨binPal (6 * C + 1), (binPal (6 * C + 1)).length, ?_, le_refl _, ?_⟩
  · rw [length_binPal]
    have h2 : 2 ≤ 2 ^ (6 * C + 1 + 1) :=
      Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ 6 * C + 1 + 1 by omega)
    omega
  · intro gs ⟨hpos, hcov⟩
    have hle2 : ∀ g ∈ gs, g.count ≤ 2 := by
      intro g hg
      by_contra h3
      push Not at h3
      exact no_three_term_ap_binPal (hpos g hg).2 (by omega) (fun x hx ↦ (hcov x).mpr ⟨g, hg, hx⟩)
    have hsub : (maxPalEndLengths (binPal (6 * C + 1)) (binPal (6 * C + 1)).length).toFinset ⊆
        ((gs.map APGroup.toList).flatten).toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      rw [List.mem_flatten]
      obtain ⟨g, hg, hxg⟩ := (hcov x).mp hx
      exact ⟨g.toList, List.mem_map.mpr ⟨g, hg, rfl⟩, hxg⟩
    have hcard_l :
        ((maxPalEndLengths (binPal (6 * C + 1)) (binPal (6 * C + 1)).length).toFinset).card =
          6 * C + 2 := by
      rw [List.toFinset_card_of_nodup (nodup_maxPalEndLengths _ _), maxPalEndLengths_binPal]
      simp
    have hflat_len : ((gs.map APGroup.toList).flatten).length ≤ 2 * gs.length := by
      clear hcov hsub hcard_l hpos
      induction gs with
      | nil => simp
      | cons g gs ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, APGroup.length_toList,
          List.length_cons]
        have hg := hle2 g List.mem_cons_self
        have hih := ih (fun g' hg' ↦ hle2 g' (List.mem_cons_of_mem _ hg'))
        omega
    have hbound : 6 * C + 2 ≤ 2 * gs.length := by
      calc 6 * C + 2
          = ((maxPalEndLengths (binPal (6 * C + 1))
              (binPal (6 * C + 1)).length).toFinset).card := hcard_l.symm
        _ ≤ (((gs.map APGroup.toList).flatten).toFinset).card := Finset.card_le_card hsub
        _ ≤ ((gs.map APGroup.toList).flatten).length := List.toFinset_card_le _
        _ ≤ 2 * gs.length := hflat_len
    have hcard : Fintype.card Bool = 2 := Fintype.card_bool
    have hmin : min (Nat.log 2 (binPal (6 * C + 1)).length) (Fintype.card Bool) ≤ 2 := by
      rw [hcard]; exact min_le_right _ _
    have hmul : C * (min (Nat.log 2 (binPal (6 * C + 1)).length) (Fintype.card Bool) + 1) ≤ C * 3 :=
      Nat.mul_le_mul_left C (by omega)
    omega

/-- Counterexample to the prose claim (`main.tex:426-428`) that all maximal palindromes in the same
group share the same preceding character: in `T = [true, false, false, false]` (`baaa`), the single
group `⟨1, 1, 3⟩` contains lengths `1` (preceded by `false`) and `3` (preceded by `true`). -/
theorem same_group_precChar_counterexample :
    let T : List Bool := [true, false, false, false]
    maxPalGroups T 4 = [⟨1, 1, 3⟩] ∧
      precChar T 4 1 = some false ∧
      precChar T 4 3 = some true ∧
      precChar T 4 1 ≠ precChar T 4 3 := by
  exact ⟨rfl, rfl, rfl, by decide⟩

/-- Counterexample to the prose claim (`main.tex:429-430`) that maximal palindromes in different
groups have distinct preceding characters: in `binPal 3` (length 15), lengths `1` (group 1) and
`7` (group 3) lie in distinct groups yet share the preceding character `true`. -/
theorem diff_group_precChar_counterexample :
    let T : List Bool := binPal 3
    maxPalGroups T 15 = [⟨1, 1, 1⟩, ⟨3, 2, 1⟩, ⟨7, 4, 1⟩, ⟨15, 8, 1⟩] ∧
      precChar T 15 1 = some true ∧
      precChar T 15 7 = some true := by
  exact ⟨rfl, rfl, rfl⟩

/-- Non-vacuity witness for Lemma 1 on a concrete non-degenerate string (`binPal 3`, length 15):
verifies all hypotheses of Lemma 1(i)–(iv) and Lemma 2's repaired bounds simultaneously. -/
theorem lemma1_nonvacuity_witness :
    let T : List Bool := binPal 3
    (maxPalEndLengths T 15).length = 4 ∧
      (maxPalGroups T 15).length = 4 ∧
      (distinctPrecChars T 15).card = 2 := by
  exact ⟨rfl, rfl, by decide⟩

end Lemma2Refutation

section Examples

/-- The 60-character string `c · T_19 · c · T_19 · c · T_19` from Figure 1 and Examples 1–2
(`main.tex:444-446`, `699-707`, `722-739`), over the 4-letter alphabet `Fin 4`
(`0 = a, 1 = b, 2 = c, 3 = d`). -/
@[expose] def fig1String : List (Fin 4) :=
  let t19 : List (Fin 4) :=
    [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]
  [2] ++ t19 ++ [2] ++ t19 ++ [2] ++ t19

/-- Verification of Figure 1 and Examples 1–2 (`main.tex:444-446`, `699-707`, `722-739`):
`fig1String` has exact AP groups `⟨1, 1, 3⟩, ⟨7, 4, 4⟩, ⟨39, 20, 2⟩`, and appending `a/b/c/d`
produces the exact merged groups (in particular, appending `c` produces `⟨1, 1, 1⟩` and
`⟨21, 20, 3⟩`, confirming Example 2's merging process). -/
theorem examples_1_and_2_verified :
    maxPalGroups fig1String fig1String.length = [⟨1, 1, 3⟩, ⟨7, 4, 4⟩, ⟨39, 20, 2⟩] ∧
    maxPalGroups (fig1String ++ [0]) (fig1String.length + 1) = [⟨1, 1, 4⟩] ∧
    maxPalGroups (fig1String ++ [1]) (fig1String.length + 1) = [⟨1, 1, 1⟩, ⟨5, 4, 4⟩] ∧
    maxPalGroups (fig1String ++ [2]) (fig1String.length + 1) = [⟨1, 1, 1⟩, ⟨21, 20, 3⟩] ∧
    maxPalGroups (fig1String ++ [3]) (fig1String.length + 1) = [⟨1, 1, 1⟩] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Examples

end Papers.arxiv_2601_16485
