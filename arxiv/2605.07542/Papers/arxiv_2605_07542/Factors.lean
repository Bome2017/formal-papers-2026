module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Brik's sequence: a strange
recursion", arXiv:2605.07542 (v1), https://arxiv.org/abs/2605.07542. Original paper copyright (c)
2026 Jeffrey Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2605_07542/README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2605_07542.Defs

/-!
# Runs of Ones, Tetration Growth, Factor Characterization, and Complexity of Brik's Sequence

This module formalizes the remaining combinatorial factor results for Garo Brik's infinite binary
sequence `InfiniteWord.brikWord`, following Section 2 of Jeffrey Shallit, *Brik's sequence: a
strange recursion* (`arXiv:2605.07542v1`).

Every run `1^n` (`List.replicate n (1 : Fin 2)`) occurs in `brikWord`, which precludes uniform
recurrence (`InfiniteWord.not_isUniformlyRecurrentOneSided_brikWord`). Writing `r_n`
(`InfiniteWord.brikFirstOnesPos n`) for the `1`-based starting position of the first occurrence of
`1^n` in `brikWord`, we prove `r_1 = 1`, `r_2 = 5`, and `r_{n+1} = 2^(r_n - 2) + r_n` for all
`n ≥ 2`, yielding the Knuth tetration lower bound `r_n ≥ (2 ↑↑ (n - 1)) + 3` (`n ≥ 2`, hence in
particular `n ≥ 3`) and the explicit values `r_3 = 13`, `r_4 = 2061`, and `r_5 = 2^2059 + 2061`.

Finally, we prove that a finite binary word occurs as a factor of `brikWord` if and only if it
contains no factor `[0, 0]`, deduce that `brikWord` has `Nat.fib (n + 2)` distinct factors of
length `n` for every `n : ℕ`, and conclude that its factor complexity is not polynomially bounded
and that `brikWord` is not eventually periodic.

## Main declarations

- `InfiniteWord.brikFirstOnesIdx`, `InfiniteWord.brikFirstOnesPos`:
  the `0`-based index and `1`-based starting position `r_n` of the first occurrence of `1^n` in
  `brikWord`, with `InfiniteWord.replicate_one_mem_oneSidedWordFactors_brikWord`,
  `InfiniteWord.nonempty_onesOccurrence_brikWord`, `InfiniteWord.isLeast_brikFirstOnesIdx`,
  `InfiniteWord.isLeast_brikFirstOnesPos`, and `InfiniteWord.brikFirstOnesPos_eq_succ_idx`.
- `InfiniteWord.not_isUniformlyRecurrentOneSided_brikWord`:
  `brikWord` is not uniformly recurrent.
- `InfiniteWord.brikFirstOnesPos_zero`, `InfiniteWord.brikFirstOnesPos_one`,
  `InfiniteWord.brikFirstOnesPos_two`, `InfiniteWord.brikFirstOnesPos_succ`:
  exact initial values and exponential recurrence `r_{n+1} = 2^(r_n - 2) + r_n` for `n ≥ 2`.
- `Nat.knuthTetration`, `InfiniteWord.knuthTetration_two_add_three_le_brikFirstOnesPos_of_two_le`,
  `InfiniteWord.knuthTetration_two_add_three_le_brikFirstOnesPos`,
  `InfiniteWord.brikFirstOnesPos_three`, `InfiniteWord.brikFirstOnesPos_four`,
  `InfiniteWord.brikFirstOnesPos_five`:
  Knuth tetration `a ↑↑ n`, tetration lower bound on `r_n`, and explicit values `r_3, r_4, r_5`.
- `InfiniteWord.mem_oneSidedWordFactors_brikWord_iff_not_zero_zero`,
  `InfiniteWord.isFactorOfInf_brikWord_iff_not_zero_zero`,
  `InfiniteWord.mem_oneSidedLanguageOfLength_brikWord_iff`:
  characterization of the finite factors of `brikWord` as the `[0, 0]`-avoiding binary words.
- `InfiniteWord.oneSidedComplexity_brikWord`,
  `InfiniteWord.not_isPolynomiallyBounded_oneSidedComplexity_brikWord`,
  `InfiniteWord.not_isEventuallyPeriodicOneSided_brikWord`:
  exact Fibonacci factor complexity `p_b(n) = F_{n+2}`, super-polynomial growth, and eventual
  aperiodicity.

## Source correspondence

Corresponds to `brik.tex` (`arXiv:2605.07542v1`, Section 2,
`lines 165–255`):
- Non-uniform recurrence and arbitrary runs of ones (`lines 70, 165–167`):
  `InfiniteWord.replicate_one_mem_oneSidedWordFactors_brikWord`,
  `InfiniteWord.not_isUniformlyRecurrentOneSided_brikWord`.
- Theorem 4 (`lines 169–191`):
  `InfiniteWord.brikFirstOnesIdx`, `InfiniteWord.brikFirstOnesPos`,
  `InfiniteWord.nonempty_onesOccurrence_brikWord`, `InfiniteWord.isLeast_brikFirstOnesIdx`,
  `InfiniteWord.isLeast_brikFirstOnesPos`, `InfiniteWord.brikFirstOnesPos_eq_succ_idx`,
  `InfiniteWord.brikFirstOnesPos_zero`, `InfiniteWord.brikFirstOnesPos_one`,
  `InfiniteWord.brikFirstOnesPos_two`, `InfiniteWord.brikFirstOnesPos_succ`.
- Knuth tetration (`lines 193–195`) and Corollary 5 (`lines 197–209`):
  `Nat.knuthTetration`, `InfiniteWord.knuthTetration_two_add_three_le_brikFirstOnesPos_of_two_le`,
  `InfiniteWord.knuthTetration_two_add_three_le_brikFirstOnesPos`.
- Remark 6 (`lines 212–214`):
  `InfiniteWord.brikFirstOnesPos_three`, `InfiniteWord.brikFirstOnesPos_four`,
  `InfiniteWord.brikFirstOnesPos_five`.
- Theorem 7 (`lines 216–248`):
  `InfiniteWord.mem_oneSidedWordFactors_brikWord_iff_not_zero_zero`,
  `InfiniteWord.isFactorOfInf_brikWord_iff_not_zero_zero`.
- Corollary 8 (`\label{corfac}`, `lines 250–255`):
  `InfiniteWord.oneSidedComplexity_brikWord`,
  `InfiniteWord.not_isPolynomiallyBounded_oneSidedComplexity_brikWord`,
  `InfiniteWord.not_isEventuallyPeriodicOneSided_brikWord`.

-/

@[expose] public section

namespace Papers.arxiv_2605_07542

open InfiniteWord

/-! ### 1. First Occurrence `r_n` of `1^n` in `brikWord` and Non-Uniform Recurrence -/

section FirstOnesOccurrence

private lemma infSlice_eq_replicate_iff {α : Type*} {w : ℕ → α} {k n : ℕ} {a : α} :
    infSlice w k n = List.replicate n a ↔ ∀ t < n, w (k + t) = a := by
  refine ⟨fun h t ht ↦ ?_, fun h ↦ List.ext_getElem (by simp) fun t ht1 _ ↦ ?_⟩
  · have hget := congrArg (·[t]?) h
    rw [List.getElem?_eq_getElem (by rw [length_infSlice]; exact ht),
      List.getElem?_eq_getElem (by rw [List.length_replicate]; exact ht),
      getElem_infSlice, List.getElem_replicate] at hget
    exact Option.some.inj hget
  · rw [getElem_infSlice, List.getElem_replicate]
    exact h t (by rwa [length_infSlice] at ht1)

private lemma self_le_brikLen_sub {i : ℕ} (hi : 1 ≤ i) : i ≤ brikLen i - i := by
  rw [brikLen_eq hi]
  have := Nat.lt_two_pow_self (n := i - 1)
  omega

private lemma infSlice_brikLen_sub_one_replicate_succ {i n : ℕ} (hi : 1 ≤ i)
    (hni : n ≤ brikLen i - i) (hslice : infSlice brikWord i n = List.replicate n 1) :
    infSlice brikWord (brikLen i - 1) (n + 1) = List.replicate (n + 1) 1 := by
  rw [infSlice_eq_replicate_iff] at hslice ⊢
  have hlen : i + 2 ≤ brikLen i := le_brikLen_of_one_le hi
  intro m hm
  cases m with
  | zero =>
    rw [Nat.add_zero]
    exact brikWord_brikLen_sub_one hi
  | succ t =>
    have hidx : brikLen i - 1 + (t + 1) = brikLen i + t := by omega
    rw [hidx, brikWord_brikLen_add hi (by omega)]
    exact hslice t (by omega)

/-- The `0`-based starting index of the first occurrence of `1^n` (`List.replicate n 1`) in
`brikWord`. -/
noncomputable def brikFirstOnesIdx (n : ℕ) : ℕ :=
  sInf {k : ℕ | infSlice brikWord k n = List.replicate n 1}

/-- Definitional unfolding of `brikFirstOnesIdx`. -/
theorem brikFirstOnesIdx_def (n : ℕ) :
    brikFirstOnesIdx n = sInf {k : ℕ | infSlice brikWord k n = List.replicate n 1} := rfl

/-- The `1`-based starting position `r_n` of the first occurrence of `1^n` (`List.replicate n 1`)
in `brikWord`. -/
noncomputable def brikFirstOnesPos (n : ℕ) : ℕ :=
  sInf {p : ℕ | 1 ≤ p ∧ infSlice brikWord (p - 1) n = List.replicate n 1}

/-- Definitional unfolding of `brikFirstOnesPos`. -/
theorem brikFirstOnesPos_def (n : ℕ) :
    brikFirstOnesPos n =
      sInf {p : ℕ | 1 ≤ p ∧ infSlice brikWord (p - 1) n = List.replicate n 1} := rfl

/-- For every `n : ℕ`, the unary run `1^n` (`List.replicate n 1`) occurs as a finite factor of
`brikWord`. -/
theorem replicate_one_mem_oneSidedWordFactors_brikWord (n : ℕ) :
    List.replicate n 1 ∈ oneSidedWordFactors brikWord := by
  induction n with
  | zero =>
    rw [mem_oneSidedWordFactors_iff]
    exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨i, himax, hi⟩ :=
      isRecurrentOneSided_iff.mp isRecurrentOneSided_brikWord _ ih (max 1 n)
    rw [List.length_replicate] at hi
    have hi1 : 1 ≤ i := (le_max_left 1 n).trans himax
    have hni : n ≤ brikLen i - i := ((le_max_right 1 n).trans himax).trans (self_le_brikLen_sub hi1)
    rw [mem_oneSidedWordFactors_iff, List.length_replicate]
    exact ⟨brikLen i - 1, infSlice_brikLen_sub_one_replicate_succ hi1 hni hi⟩

/-- For every `n : ℕ`, the set of `1`-based occurrence positions of `1^n` in `brikWord` is
nonempty. -/
theorem nonempty_onesOccurrence_brikWord (n : ℕ) :
    {p : ℕ | 1 ≤ p ∧ infSlice brikWord (p - 1) n = List.replicate n 1}.Nonempty := by
  obtain ⟨k, hk⟩ :=
    mem_oneSidedWordFactors_iff.mp (replicate_one_mem_oneSidedWordFactors_brikWord n)
  rw [List.length_replicate] at hk
  exact ⟨k + 1, Nat.le_add_left 1 k, by simpa using hk⟩

/-- `brikFirstOnesIdx n` is the least `0`-based starting index at which `1^n` occurs in
`brikWord`. -/
theorem isLeast_brikFirstOnesIdx (n : ℕ) :
    IsLeast {k : ℕ | infSlice brikWord k n = List.replicate n 1} (brikFirstOnesIdx n) := by
  obtain ⟨k, hk⟩ :=
    mem_oneSidedWordFactors_iff.mp (replicate_one_mem_oneSidedWordFactors_brikWord n)
  rw [List.length_replicate] at hk
  have hne : {k : ℕ | infSlice brikWord k n = List.replicate n 1}.Nonempty := ⟨k, hk⟩
  rw [brikFirstOnesIdx_def]
  exact ⟨Nat.sInf_mem hne, fun _ ha ↦ Nat.sInf_le ha⟩

/-- `brikFirstOnesPos n` is the least `1`-based starting position at which `1^n` occurs in
`brikWord`. -/
theorem isLeast_brikFirstOnesPos (n : ℕ) :
    IsLeast {p : ℕ | 1 ≤ p ∧ infSlice brikWord (p - 1) n = List.replicate n 1}
      (brikFirstOnesPos n) := by
  rw [brikFirstOnesPos_def]
  exact ⟨Nat.sInf_mem (nonempty_onesOccurrence_brikWord n), fun _ ha ↦ Nat.sInf_le ha⟩

/-- The `1`-based first occurrence position `brikFirstOnesPos n` equals `brikFirstOnesIdx n + 1`.
-/
theorem brikFirstOnesPos_eq_succ_idx (n : ℕ) :
    brikFirstOnesPos n = brikFirstOnesIdx n + 1 := by
  apply le_antisymm
  · exact (isLeast_brikFirstOnesPos n).2
      ⟨Nat.le_add_left 1 _, by simpa using (isLeast_brikFirstOnesIdx n).1⟩
  · obtain ⟨hp1, hp_slice⟩ := (isLeast_brikFirstOnesPos n).1
    have hidx_le : brikFirstOnesIdx n ≤ brikFirstOnesPos n - 1 :=
      (isLeast_brikFirstOnesIdx n).2 hp_slice
    omega

/-- The infinite binary Brik word `brikWord` is not uniformly recurrent. -/
theorem not_isUniformlyRecurrentOneSided_brikWord :
    ¬ IsUniformlyRecurrentOneSided brikWord := by
  intro hw
  have h0_mem : ([0] : List (Fin 2)) ∈ oneSidedWordFactors brikWord := by
    rw [mem_oneSidedWordFactors_iff]
    exact ⟨1, by rw [List.length_singleton, infSlice_one, brikWord_one]⟩
  obtain ⟨R, hR⟩ := isUniformlyRecurrentOneSided_iff.mp hw [0] h0_mem
  obtain ⟨j, hj⟩ :=
    mem_oneSidedWordFactors_iff.mp (replicate_one_mem_oneSidedWordFactors_brikWord R)
  rw [List.length_replicate] at hj
  obtain ⟨i, hji, hiR, hi0⟩ := hR j
  rw [List.length_singleton, infSlice_one, List.singleton_inj] at hi0
  have hi1 : brikWord i = 1 := by
    rw [List.length_singleton] at hiR
    have h := (infSlice_eq_replicate_iff.mp hj) (i - j) (by omega)
    rwa [show j + (i - j) = i by omega] at h
  rw [hi0] at hi1
  exact absurd hi1 (by decide)

@[simp, grind =]
theorem brikFirstOnesIdx_zero : brikFirstOnesIdx 0 = 0 :=
  Nat.eq_zero_of_le_zero ((isLeast_brikFirstOnesIdx 0).2 (by simp))

@[simp, grind =]
theorem brikFirstOnesIdx_one : brikFirstOnesIdx 1 = 0 :=
  Nat.eq_zero_of_le_zero
    ((isLeast_brikFirstOnesIdx 1).2 (by rw [Set.mem_ofPred_eq, infSlice_one, brikWord_zero]; rfl))

private lemma brikWord_three : brikWord 3 = 0 := by
  have h2 : brikLen 2 = 5 := brikLen_eq (by decide)
  simpa [h2] using brikWord_brikLen_sub_two (i := 2) (by decide)

private lemma brikWord_four : brikWord 4 = 1 := by
  have h2 : brikLen 2 = 5 := brikLen_eq (by decide)
  simpa [h2] using brikWord_brikLen_sub_one (i := 2) (by decide)

private lemma brikWord_five : brikWord 5 = 1 := by
  have h2 : brikLen 2 = 5 := brikLen_eq (by decide)
  have h := brikWord_brikLen_add (i := 2) (t := 0) (by decide) (by omega)
  simpa [h2, brikWord_two] using h

@[simp, grind =]
theorem brikFirstOnesIdx_two : brikFirstOnesIdx 2 = 4 := by
  apply le_antisymm
  · refine (isLeast_brikFirstOnesIdx 2).2 (infSlice_eq_replicate_iff.mpr fun t ht ↦ ?_)
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact brikWord_four
    · exact brikWord_five
  · by_contra hlt
    push Not at hlt
    have hk := infSlice_eq_replicate_iff.mp (isLeast_brikFirstOnesIdx 2).1
    let k := brikFirstOnesIdx 2
    have hk0 : brikWord k = 1 := by simpa using hk 0 (by decide)
    have hk1 : brikWord (k + 1) = 1 := hk 1 (by decide)
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with h | h | h | h
    · rw [h, zero_add, brikWord_one] at hk1; exact absurd hk1 (by decide)
    · rw [h, brikWord_one] at hk0; exact absurd hk0 (by decide)
    · rw [h, brikWord_three] at hk1; exact absurd hk1 (by decide)
    · rw [h, brikWord_three] at hk0; exact absurd hk0 (by decide)

/-- The empty run `1^0` first occurs at `1`-based position `1`. -/
@[simp, grind =]
theorem brikFirstOnesPos_zero : brikFirstOnesPos 0 = 1 := by
  rw [brikFirstOnesPos_eq_succ_idx, brikFirstOnesIdx_zero]

/-- The run `1^1` first occurs at `1`-based position `1`. -/
@[simp, grind =]
theorem brikFirstOnesPos_one : brikFirstOnesPos 1 = 1 := by
  rw [brikFirstOnesPos_eq_succ_idx, brikFirstOnesIdx_one]

/-- The run `1^2` first occurs at `1`-based position `5`. -/
@[simp, grind =]
theorem brikFirstOnesPos_two : brikFirstOnesPos 2 = 5 := by
  rw [brikFirstOnesPos_eq_succ_idx, brikFirstOnesIdx_two]

private lemma brikFirstOnesIdx_succ_eq_of_bounds {n : ℕ} (hn : 2 ≤ n)
    (hz1 : 1 ≤ brikFirstOnesIdx n) (hzn : n ≤ brikFirstOnesIdx n) :
    brikFirstOnesIdx (n + 1) = brikLen (brikFirstOnesIdx n) - 1 := by
  let z := brikFirstOnesIdx n
  let k := brikFirstOnesIdx (n + 1)
  change k = brikLen z - 1
  apply le_antisymm
  · refine (isLeast_brikFirstOnesIdx (n + 1)).2 ?_
    exact infSlice_brikLen_sub_one_replicate_succ hz1
      (hzn.trans (self_le_brikLen_sub hz1)) (isLeast_brikFirstOnesIdx n).1
  · by_contra hk_lt
    push Not at hk_lt
    have hk_ones := infSlice_eq_replicate_iff.mp (isLeast_brikFirstOnesIdx (n + 1)).1
    let M : Set ℕ := {m : ℕ | 1 ≤ m ∧ k + (n + 1) ≤ brikLen m}
    have hM_ne : M.Nonempty :=
      ⟨k + (n + 1), by omega, (lt_brikLen (by omega : 1 ≤ k + (n + 1))).le⟩
    let m := sInf M
    have hm_mem : m ∈ M := Nat.sInf_mem hM_ne
    have hm1 : 1 ≤ m := hm_mem.1
    have hm_le : k + (n + 1) ≤ brikLen m := hm_mem.2
    have hm_gt_one : 2 ≤ m := by
      by_contra hm_le_one
      have hm_eq : m = 1 := by omega
      rw [hm_eq, brikLen_one] at hm_le
      have hk_zero : k = 0 := by omega
      have h1 := hk_ones 1 (by omega)
      rw [show brikFirstOnesIdx (n + 1) + 1 = 1 by omega, brikWord_one] at h1
      exact absurd h1 (by decide)
    let j := m - 1
    have hj1 : 1 ≤ j := by omega
    have hm_eq_succ : m = j + 1 := by omega
    have hj_lt : brikLen j < k + (n + 1) := by
      by_contra hj_ge
      push Not at hj_ge
      have hmin : m ≤ j := Nat.sInf_le ⟨hj1, hj_ge⟩
      omega
    have hj_succ : k + (n + 1) ≤ brikLen j + (brikLen j - j) := by
      rw [← brikLen_succ_eq_add_sub hj1, ← hm_eq_succ]
      exact hm_le
    by_cases hkj : brikLen j ≤ k
    · let d := k - brikLen j
      have hk_decomp : k = brikLen j + d := by omega
      have hslice_jd : infSlice brikWord (j + d) (n + 1) = List.replicate (n + 1) 1 := by
        rw [infSlice_eq_replicate_iff]
        intro t ht
        have hdt : d + t < brikLen j - j := by omega
        rw [Nat.add_assoc, ← brikWord_brikLen_add hj1 hdt, ← Nat.add_assoc, ← hk_decomp]
        exact hk_ones t ht
      have hk_le_jd : k ≤ j + d := (isLeast_brikFirstOnesIdx (n + 1)).2 hslice_jd
      have hj_lt_len : j < brikLen j := lt_brikLen hj1
      omega
    · push Not at hkj
      have hj_len_ge : j + 2 ≤ brikLen j := le_brikLen_of_one_le hj1
      have hk_not_le_sub_two : ¬ k ≤ brikLen j - 2 := by
        intro hle2
        have h1 : brikWord (brikLen j - 2) = 1 := by
          have h := hk_ones (brikLen j - 2 - k) (by omega)
          rwa [show k + (brikLen j - 2 - k) = brikLen j - 2 by omega] at h
        rw [brikWord_brikLen_sub_two hj1] at h1
        exact absurd h1 (by decide)
      have hk_eq : k = brikLen j - 1 := by omega
      have hslice_j : infSlice brikWord j n = List.replicate n 1 := by
        rw [infSlice_eq_replicate_iff]
        intro t ht
        have ht_lt : t < brikLen j - j := by omega
        rw [← brikWord_brikLen_add hj1 ht_lt,
          show brikLen j + t = k + (t + 1) by omega]
        exact hk_ones (t + 1) (by omega)
      have hz_le_j : z ≤ j := (isLeast_brikFirstOnesIdx n).2 hslice_j
      have hlen_mono : brikLen z ≤ brikLen j := brikLen_mono_of_one_le hz1 hz_le_j
      omega

private lemma add_two_le_brikFirstOnesIdx {n : ℕ} (hn : 2 ≤ n) :
    n + 2 ≤ brikFirstOnesIdx n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [brikFirstOnesIdx_two]
  | succ k hk ih =>
    have hz1 : 1 ≤ brikFirstOnesIdx k := by omega
    have hzk : k ≤ brikFirstOnesIdx k := by omega
    rw [brikFirstOnesIdx_succ_eq_of_bounds hk hz1 hzk]
    have hlen := le_brikLen_of_one_le hz1
    omega

/-- Recurrence for `0`-based first occurrence indices of runs of ones: for every `n ≥ 2`,
`brikFirstOnesIdx (n + 1) = brikLen (brikFirstOnesIdx n) - 1`. -/
theorem brikFirstOnesIdx_succ {n : ℕ} (hn : 2 ≤ n) :
    brikFirstOnesIdx (n + 1) = brikLen (brikFirstOnesIdx n) - 1 := by
  have hge := add_two_le_brikFirstOnesIdx hn
  exact brikFirstOnesIdx_succ_eq_of_bounds hn (by omega) (by omega)

/-- Exponential recurrence for `1`-based first occurrence positions of runs of ones in `brikWord`:
for every `n ≥ 2`, `brikFirstOnesPos (n + 1) = 2 ^ (brikFirstOnesPos n - 2) + brikFirstOnesPos n`.
-/
theorem brikFirstOnesPos_succ {n : ℕ} (hn : 2 ≤ n) :
    brikFirstOnesPos (n + 1) = 2 ^ (brikFirstOnesPos n - 2) + brikFirstOnesPos n := by
  have hge := add_two_le_brikFirstOnesIdx hn
  have hz1 : 1 ≤ brikFirstOnesIdx n := by omega
  have hlen := le_brikLen_of_one_le hz1
  rw [brikFirstOnesPos_eq_succ_idx (n + 1), brikFirstOnesPos_eq_succ_idx n,
    brikFirstOnesIdx_succ hn, show brikLen (brikFirstOnesIdx n) - 1 + 1 =
      brikLen (brikFirstOnesIdx n) by omega, brikLen_eq hz1,
    show brikFirstOnesIdx n + 1 - 2 = brikFirstOnesIdx n - 1 by omega]
  omega

end FirstOnesOccurrence

/-! ### 2. Knuth Tetration, Tetration Lower Bound, and Explicit Values `r_3, r_4, r_5` -/

section TetrationAndSmallValues

/-- Knuth's up-arrow tetration `a ↑↑ n` on natural numbers, defined recursively by `a ↑↑ 0 = 1`
and `a ↑↑ (n + 1) = a ^ (a ↑↑ n)`. -/
def knuthTetration (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => a ^ knuthTetration a n

/-- Definitional unfolding of `knuthTetration` by cases on the height. -/
theorem knuthTetration_def (a n : ℕ) :
    knuthTetration a n = match n with
      | 0 => 1
      | k + 1 => a ^ knuthTetration a k := by
  cases n <;> rfl

@[simp, grind =]
theorem knuthTetration_zero (a : ℕ) : knuthTetration a 0 = 1 := rfl

@[simp, grind =]
theorem knuthTetration_succ (a n : ℕ) :
    knuthTetration a (n + 1) = a ^ knuthTetration a n := rfl

/-- For every `n ≥ 2`, the `1`-based first occurrence position `brikFirstOnesPos n` of `1^n` in
`brikWord` is at least `knuthTetration 2 (n - 1) + 3`. -/
theorem knuthTetration_two_add_three_le_brikFirstOnesPos_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    knuthTetration 2 (n - 1) + 3 ≤ brikFirstOnesPos n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [brikFirstOnesPos_two]
    decide
  | succ k hk ih =>
    have htet : knuthTetration 2 k = 2 ^ knuthTetration 2 (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [knuthTetration_succ]
    rw [brikFirstOnesPos_succ hk, Nat.add_sub_cancel, htet]
    have hexp : knuthTetration 2 (k - 1) ≤ brikFirstOnesPos k - 2 := by omega
    have hpow : 2 ^ knuthTetration 2 (k - 1) ≤ 2 ^ (brikFirstOnesPos k - 2) :=
      Nat.pow_le_pow_right (by decide) hexp
    omega

/-- For every `n ≥ 3`, the `1`-based first occurrence position `brikFirstOnesPos n` of `1^n` in
`brikWord` is at least `knuthTetration 2 (n - 1) + 3`. -/
theorem knuthTetration_two_add_three_le_brikFirstOnesPos {n : ℕ} (hn : 3 ≤ n) :
    knuthTetration 2 (n - 1) + 3 ≤ brikFirstOnesPos n :=
  knuthTetration_two_add_three_le_brikFirstOnesPos_of_two_le (by omega)

/-- Explicit evaluation `r_3 = 13`: `1^3` first occurs in `brikWord` at `1`-based position `13`. -/
theorem brikFirstOnesPos_three : brikFirstOnesPos 3 = 13 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, brikFirstOnesPos_succ (by decide), brikFirstOnesPos_two]
  decide

/-- Explicit evaluation `r_4 = 2061`: `1^4` first occurs in `brikWord` at `1`-based position
`2061`. -/
theorem brikFirstOnesPos_four : brikFirstOnesPos 4 = 2061 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, brikFirstOnesPos_succ (by decide), brikFirstOnesPos_three]
  norm_num

/-- Explicit evaluation `r_5 = 2 ^ 2059 + 2061`: `1^5` first occurs in `brikWord` at `1`-based
position `2 ^ 2059 + 2061`. -/
theorem brikFirstOnesPos_five : brikFirstOnesPos 5 = 2 ^ 2059 + 2061 := by
  have hsub : 2061 - 2 = 2059 := by norm_num
  rw [show (5 : ℕ) = 4 + 1 from rfl, brikFirstOnesPos_succ (by decide), brikFirstOnesPos_four,
    hsub]

end TetrationAndSmallValues

/-! ### 3. Factor Characterization and Fibonacci Factor Complexity -/

section FactorCharacterizationAndComplexity

private lemma pair_isInfix_iff_exists_getElem {α : Type*} {a b : α} {w : List α} :
    [a, b] <:+: w ↔ ∃ k, ∃ hk : k + 1 < w.length, w[k] = a ∧ w[k + 1] = b := by
  constructor
  · rintro ⟨s, t, hst⟩
    have hlen := congrArg List.length hst
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    refine ⟨s.length, by omega, ?_, ?_⟩
    · have hget := congrArg (·[s.length]?) hst.symm
      rw [List.getElem?_eq_getElem (by omega), List.append_assoc,
        List.getElem?_append_right le_rfl, Nat.sub_self] at hget
      exact Option.some.inj hget
    · have hget := congrArg (·[s.length + 1]?) hst.symm
      rw [List.getElem?_eq_getElem (by omega), List.append_assoc,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hget
      exact Option.some.inj hget
  · rintro ⟨k, hk, h0, h1⟩
    refine ⟨w.take k, w.drop (k + 2), ?_⟩
    have hd0 : w.drop k = a :: w.drop (k + 1) := by
      rw [← h0]; exact List.drop_eq_getElem_cons (by omega)
    have hd1 : w.drop (k + 1) = b :: w.drop (k + 2) := by
      rw [← h1]; exact List.drop_eq_getElem_cons hk
    rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append, ← hd1, ← hd0,
      List.take_append_drop]

private lemma not_zero_zero_isInfix_brikBlock {i : ℕ} (hi : 1 ≤ i) :
    ¬ ([0, 0] : List (Fin 2)) <:+: brikBlock i := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [brikBlock_one, pair_isInfix_iff_exists_getElem]
    rintro ⟨k, hk, h0, h1⟩
    rcases (show k = 0 ∨ k = 1 by simp at hk; omega) with rfl | rfl
    · simp at h0
    · simp at h1
  | succ m hm ih =>
    rw [pair_isInfix_iff_exists_getElem]
    rintro ⟨k, hk, h0, h1⟩
    rw [getElem_brikBlock_eq_brikWord (by omega)] at h0
    rw [getElem_brikBlock_eq_brikWord hk] at h1
    rw [length_brikBlock, brikLen_succ_eq_add_sub hm] at hk
    have hm_len : m + 2 ≤ brikLen m := le_brikLen_of_one_le hm
    by_cases hk_lt : k + 1 < brikLen m
    · refine ih (pair_isInfix_iff_exists_getElem.mpr ⟨k, by rwa [length_brikBlock], ?_, ?_⟩)
      · rwa [getElem_brikBlock_eq_brikWord]
      · rwa [getElem_brikBlock_eq_brikWord]
    · by_cases hk_eq : k + 1 = brikLen m
      · have hlast : brikWord k = 1 := by
          rw [show k = brikLen m - 1 by omega]
          exact brikWord_brikLen_sub_one hm
        rw [h0] at hlast
        exact absurd hlast (by decide)
      · let d := k - brikLen m
        have hk_decomp : k = brikLen m + d := by omega
        have hd1 : d + 1 < brikLen m - m := by omega
        have h0' : brikWord (m + d) = 0 := by
          rw [← brikWord_brikLen_add hm (by omega), ← hk_decomp]
          exact h0
        have h1' : brikWord (m + d + 1) = 0 := by
          rw [Nat.add_assoc, ← brikWord_brikLen_add hm hd1, ← Nat.add_assoc, ← hk_decomp]
          exact h1
        refine ih (pair_isInfix_iff_exists_getElem.mpr
          ⟨m + d, by rw [length_brikBlock]; omega, ?_, ?_⟩)
        · rwa [getElem_brikBlock_eq_brikWord]
        · rwa [getElem_brikBlock_eq_brikWord]

private lemma fin_two_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma cons_one_mem_oneSidedWordFactors_brikWord {w : List (Fin 2)}
    (hw : w ∈ oneSidedWordFactors brikWord) :
    (1 : Fin 2) :: w ∈ oneSidedWordFactors brikWord := by
  obtain ⟨i, himax, hi⟩ :=
    isRecurrentOneSided_iff.mp isRecurrentOneSided_brikWord w hw (max 1 w.length)
  have hi1 : 1 ≤ i := (le_max_left 1 w.length).trans himax
  have hwi : w.length ≤ brikLen i - i :=
    ((le_max_right 1 w.length).trans himax).trans (self_le_brikLen_sub hi1)
  have hlen : i + 2 ≤ brikLen i := le_brikLen_of_one_le hi1
  rw [mem_oneSidedWordFactors_iff, List.length_cons, Nat.add_comm w.length 1]
  refine ⟨brikLen i - 1, ?_⟩
  rw [infSlice_add, infSlice_one, brikWord_brikLen_sub_one hi1,
    show brikLen i - 1 + 1 = brikLen i by omega, infSlice_brikWord_brikLen hi1 hwi, hi,
    List.singleton_append]

private lemma cons_zero_one_mem_oneSidedWordFactors_brikWord {w : List (Fin 2)}
    (hw : w ∈ oneSidedWordFactors brikWord) :
    (0 : Fin 2) :: 1 :: w ∈ oneSidedWordFactors brikWord := by
  obtain ⟨i, himax, hi⟩ :=
    isRecurrentOneSided_iff.mp isRecurrentOneSided_brikWord w hw (max 1 w.length)
  have hi1 : 1 ≤ i := (le_max_left 1 w.length).trans himax
  have hwi : w.length ≤ brikLen i - i :=
    ((le_max_right 1 w.length).trans himax).trans (self_le_brikLen_sub hi1)
  have hlen : i + 2 ≤ brikLen i := le_brikLen_of_one_le hi1
  rw [mem_oneSidedWordFactors_iff, List.length_cons, List.length_cons,
    show w.length + 1 + 1 = 1 + (1 + w.length) by omega]
  refine ⟨brikLen i - 2, ?_⟩
  rw [infSlice_add, infSlice_one, brikWord_brikLen_sub_two hi1,
    show brikLen i - 2 + 1 = brikLen i - 1 by omega, infSlice_add, infSlice_one,
    brikWord_brikLen_sub_one hi1, show brikLen i - 1 + 1 = brikLen i by omega,
    infSlice_brikWord_brikLen hi1 hwi, hi, List.singleton_append, List.singleton_append]

/-- A finite binary word `u : List (Fin 2)` belongs to `oneSidedWordFactors brikWord` if and only
if it contains no two consecutive `0`s (`¬ ([0, 0] : List (Fin 2)) <:+: u`). -/
theorem mem_oneSidedWordFactors_brikWord_iff_not_zero_zero {u : List (Fin 2)} :
    u ∈ oneSidedWordFactors brikWord ↔ ¬ ([0, 0] : List (Fin 2)) <:+: u := by
  constructor
  · intro hu h00
    obtain ⟨i, hi, hui⟩ := mem_oneSidedWordFactors_brikWord_iff.mp hu
    exact not_zero_zero_isInfix_brikBlock hi (h00.trans hui)
  · generalize hn : u.length = n
    induction n using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      subst hn
      intro hno
      rcases u with _ | ⟨a, tail⟩
      · rw [mem_oneSidedWordFactors_iff]
        exact ⟨0, rfl⟩
      · rcases fin_two_eq_zero_or_one a with rfl | rfl
        · rcases tail with _ | ⟨b, rest⟩
          · rw [mem_oneSidedWordFactors_iff]
            exact ⟨1, by rw [List.length_singleton, infSlice_one, brikWord_one]⟩
          · rcases fin_two_eq_zero_or_one b with rfl | rfl
            · exact (hno ⟨[], rest, rfl⟩).elim
            · refine cons_zero_one_mem_oneSidedWordFactors_brikWord
                (ih rest.length (by simp) rfl fun h ↦ hno ?_)
              exact h.trans ⟨[0, 1], [], by simp⟩
        · refine cons_one_mem_oneSidedWordFactors_brikWord
            (ih tail.length (by simp) rfl fun h ↦ hno ?_)
          exact h.trans ⟨[1], [], by simp⟩

/-- A finite binary word `u : List (Fin 2)` is a factor of `brikWord` (`List.IsFactorOfInf`) if and
only if it contains no two consecutive `0`s (`¬ ([0, 0] : List (Fin 2)) <:+: u`). -/
theorem isFactorOfInf_brikWord_iff_not_zero_zero {u : List (Fin 2)} :
    List.IsFactorOfInf u brikWord ↔ ¬ ([0, 0] : List (Fin 2)) <:+: u := by
  rw [← mem_oneSidedWordFactors_brikWord_iff_isFactorOfInf,
    mem_oneSidedWordFactors_brikWord_iff_not_zero_zero]

/-- The length-`n` language of `brikWord` consists precisely of the binary words of length `n`
containing no `[0, 0]` infix. -/
theorem mem_oneSidedLanguageOfLength_brikWord_iff {n : ℕ} {u : List (Fin 2)} :
    u ∈ oneSidedLanguageOfLength brikWord n ↔
      u.length = n ∧ ¬ ([0, 0] : List (Fin 2)) <:+: u := by
  constructor
  · intro hu
    have hlen : u.length = n := length_eq_of_mem_oneSidedLanguageOfLength hu
    obtain ⟨i, hi⟩ := mem_oneSidedLanguageOfLength_iff.mp hu
    have hmem : u ∈ oneSidedWordFactors brikWord := by
      rw [mem_oneSidedWordFactors_iff, hlen]
      exact ⟨i, hi⟩
    exact ⟨hlen, mem_oneSidedWordFactors_brikWord_iff_not_zero_zero.mp hmem⟩
  · rintro ⟨rfl, hno⟩
    obtain ⟨i, hi⟩ :=
      mem_oneSidedWordFactors_iff.mp (mem_oneSidedWordFactors_brikWord_iff_not_zero_zero.mpr hno)
    exact mem_oneSidedLanguageOfLength_iff.mpr ⟨i, hi⟩

private lemma not_zero_zero_isInfix_cons_one {v : List (Fin 2)}
    (hv : ¬ ([0, 0] : List (Fin 2)) <:+: v) :
    ¬ ([0, 0] : List (Fin 2)) <:+: (1 :: v) := by
  rintro ⟨s, t, hst⟩
  rcases s with _ | ⟨c, s'⟩
  · simp at hst
  · simp only [List.cons_append, List.cons.injEq] at hst
    exact hv ⟨s', t, hst.2⟩

private lemma not_zero_zero_isInfix_cons_zero_one {w : List (Fin 2)}
    (hw : ¬ ([0, 0] : List (Fin 2)) <:+: w) :
    ¬ ([0, 0] : List (Fin 2)) <:+: (0 :: 1 :: w) := by
  rintro ⟨s, t, hst⟩
  rcases s with _ | ⟨c, s'⟩
  · simp at hst
  · simp only [List.cons_append, List.cons.injEq] at hst
    exact not_zero_zero_isInfix_cons_one hw ⟨s', t, hst.2⟩

private lemma oneSidedLanguageOfLength_brikWord_add_two (n : ℕ) :
    oneSidedLanguageOfLength brikWord (n + 2) =
      ((fun v ↦ (1 : Fin 2) :: v) '' oneSidedLanguageOfLength brikWord (n + 1)) ∪
        ((fun w ↦ (0 : Fin 2) :: 1 :: w) '' oneSidedLanguageOfLength brikWord n) := by
  ext u
  simp only [Set.mem_union, Set.mem_image, mem_oneSidedLanguageOfLength_brikWord_iff]
  constructor
  · rintro ⟨hlen, hno⟩
    rcases u with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.length_cons] at hlen
      rcases fin_two_eq_zero_or_one a with rfl | rfl
      · rcases fin_two_eq_zero_or_one b with rfl | rfl
        · exact (hno ⟨[], rest, rfl⟩).elim
        · exact Or.inr ⟨rest, ⟨by omega, fun h ↦ hno (h.trans ⟨[0, 1], [], by simp⟩)⟩, rfl⟩
      · exact Or.inl ⟨b :: rest,
          ⟨by simp; omega, fun h ↦ hno (h.trans ⟨[1], [], by simp⟩)⟩, rfl⟩
  · rintro (⟨v, ⟨hv_len, hv_no⟩, rfl⟩ | ⟨w, ⟨hw_len, hw_no⟩, rfl⟩)
    · exact ⟨by simp [hv_len], not_zero_zero_isInfix_cons_one hv_no⟩
    · exact ⟨by simp [hw_len], not_zero_zero_isInfix_cons_zero_one hw_no⟩

/-- For every `n : ℕ`, `brikWord` has exactly `Nat.fib (n + 2)` distinct factors of length `n`. -/
@[simp, grind =]
theorem oneSidedComplexity_brikWord (n : ℕ) :
    oneSidedComplexity brikWord n = Nat.fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact oneSidedComplexity_zero brikWord
    | 1 =>
      have hset : oneSidedLanguageOfLength brikWord 1 = {([0] : List (Fin 2)), [1]} := by
        ext u
        rw [mem_oneSidedLanguageOfLength_brikWord_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hlen, _⟩
          rcases u with _ | ⟨a, _ | _⟩
          · simp at hlen
          · exact fin_two_eq_zero_or_one a |>.imp (congrArg (· :: [])) (congrArg (· :: []))
          · simp at hlen
        · rintro (rfl | rfl) <;> refine ⟨rfl, ?_⟩ <;>
            · rw [pair_isInfix_iff_exists_getElem]
              rintro ⟨k, hk, _⟩
              simp at hk
      rw [oneSidedComplexity_def, hset, Set.ncard_pair (by decide)]
      rfl
    | k + 2 =>
      let A := (fun v ↦ (1 : Fin 2) :: v) '' oneSidedLanguageOfLength brikWord (k + 1)
      let B := (fun w ↦ (0 : Fin 2) :: 1 :: w) '' oneSidedLanguageOfLength brikWord k
      have hA_fin : A.Finite := (oneSidedLanguageOfLength_finite brikWord (k + 1)).image _
      have hB_fin : B.Finite := (oneSidedLanguageOfLength_finite brikWord k).image _
      have hdisj : Disjoint A B := Set.disjoint_left.mpr fun u huA huB ↦ by
        rcases huA with ⟨v, _, rfl⟩
        rcases huB with ⟨w, _, heq⟩
        simp at heq
      have hA_card : A.ncard = oneSidedComplexity brikWord (k + 1) := by
        rw [oneSidedComplexity_def]
        exact Set.ncard_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
      have hB_card : B.ncard = oneSidedComplexity brikWord k := by
        rw [oneSidedComplexity_def]
        exact Set.ncard_image_of_injective _ fun _ _ h ↦ (List.cons.inj (List.cons.inj h).2).2
      rw [oneSidedComplexity_def, oneSidedLanguageOfLength_brikWord_add_two k,
        Set.ncard_union_eq hdisj hA_fin hB_fin, hA_card, hB_card, ih (k + 1) (by omega),
        ih k (by omega), show k + 1 + 2 = k + 3 from rfl, show k + 2 + 2 = k + 4 from rfl,
        Nat.fib_add_two (n := k + 2), Nat.add_comm]

private lemma two_pow_le_fib_two_mul_add_two (k : ℕ) : 2 ^ k ≤ Nat.fib (2 * k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
    rw [hstep, Nat.fib_add_two, Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add ih (ih.trans (Nat.fib_mono (by omega)))

/-- The factor complexity `oneSidedComplexity brikWord` is not polynomially bounded. -/
theorem not_isPolynomiallyBounded_oneSidedComplexity_brikWord :
    ¬ IsPolynomiallyBounded (oneSidedComplexity brikWord) := by
  intro hpoly
  obtain ⟨C, d, hCd⟩ := isPolynomiallyBounded_iff.mp hpoly
  refine not_isPolynomiallyBounded_two_pow (isPolynomiallyBounded_iff.mpr ⟨C * 2 ^ d, d, ?_⟩)
  intro k hk
  have h1 : 2 ^ k ≤ oneSidedComplexity brikWord (2 * k) := by
    rw [oneSidedComplexity_brikWord]
    exact two_pow_le_fib_two_mul_add_two k
  have h2 : oneSidedComplexity brikWord (2 * k) ≤ C * (2 * k) ^ d := hCd (2 * k) (by omega)
  calc 2 ^ k ≤ C * (2 * k) ^ d := h1.trans h2
    _ = C * 2 ^ d * k ^ d := by rw [Nat.mul_pow, Nat.mul_assoc]

/-- The infinite binary Brik word `brikWord` is not eventually periodic. -/
theorem not_isEventuallyPeriodicOneSided_brikWord :
    ¬ IsEventuallyPeriodicOneSided brikWord := by
  intro hev
  obtain ⟨p, hp, hper⟩ := isPeriodicOneSided_iff.mp
    (isPeriodicOneSided_of_isRecurrent_of_isEventuallyPeriodic isRecurrentOneSided_brikWord hev)
  have hadd_mul : ∀ i q : ℕ, brikWord (i + q * p) = brikWord i := by
    intro i q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  let k := brikFirstOnesIdx p
  let y := 1 + k * p
  let t := (y - k) % p
  let q := (y - k) / p
  have hky : k ≤ y := by
    have hkp : k ≤ k * p := Nat.le_mul_of_pos_right k hp
    omega
  have ht : t < p := Nat.mod_lt _ hp
  have hdm : q * p + t = y - k := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (y - k) p
  have hy_eq : y = (k + t) + q * p := by omega
  have hy0 : brikWord y = 0 := by rw [hadd_mul 1 k, brikWord_one]
  have hy1 : brikWord y = 1 := by
    rw [hy_eq, hadd_mul (k + t) q]
    exact (infSlice_eq_replicate_iff.mp (isLeast_brikFirstOnesIdx p).1) t ht
  rw [hy0] at hy1
  exact absurd hy1 (by decide)

end FactorCharacterizationAndComplexity

end Papers.arxiv_2605_07542
