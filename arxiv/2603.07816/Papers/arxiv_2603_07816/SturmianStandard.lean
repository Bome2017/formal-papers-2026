module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.Combinatorics.Words.InfiniteWord
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2603_07816.ContinuedFractions
public import Papers.arxiv_2603_07816.Defs
public import Papers.arxiv_2603_07816.MorseHedlund
public import Papers.arxiv_2603_07816.SturmianFrequencies
public import Papers.arxiv_2603_07816.SturmianRenorm

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.FinCases

/-!
# Standard Sturmian Words and Directive Sequences

Formalizes the first part of Chapter 1, Section 3.4 ("An efficient construction of Sturmian
words") of Mélodie Andrieu's lecture notes *Infinite Words with very Low Factor Complexity: an
introduction to Combinatorics on Words* (`arXiv:2603.07816`) under standard Lean axioms. See
`Papers.arxiv_2603_07816.SturmianSubshift` for `IsStandardSturmian`, `exo:subshif`,
frequency-ratio parametrization, prefix growth rate bounds, and `exo:sturmian_rotation` (3).

## Main declarations

* Directive sequences and iterated compositions: `dirSubstSeq`, `dirComp`, `commonPrefix`,
  `extendWord`, `standardSturmianWord`, `dirComp_ne_nil`, `dirComp_commonPrefix_le`,
  `dirComp_length_mono`, `dirComp_length_strictMono`, `dirComp_last_eq`,
  `tendsto_extendWord_dirComp`.
* Main construction theorem (`th:standard_sturmian`): `th_standard_sturmian`,
  `IsSturmian_standardSturmianWord`, `sturmianRenorm_standardSturmianWord`,
  `sturmianRenormType_standardSturmianWord`, `posCFQuot_freqRatio_standardSturmianWord`.
* Fibonacci word construction (`ex:def_fibo`, `exo:resubstitute` (1), concatenation exercise):
  `altDirSeq`, `altDirSeq_dirSubstSeq`, `standardSturmian_altDirSeq_eq_fiboWord`,
  `fiboWord_isSturmian`, `exo_resubstitute_part1`, `fiboConcatSeq`,
  `prefixWord_fib_eq_fiboConcatSeq_succ`, `tendsto_extendWord_fiboConcatSeq`.

## Source correspondence

Corresponds to `Valpo_Lecture.tex` (`arXiv:2603.07816`),
Ch. 1 §3.3 (`exo:resubstitute` (1), lines 465–466) and Ch. 1 §3.4 (lines 593–648).

## Formalization Notes

None.
-/

public section

open Filter InfiniteWord Set Topology

namespace Papers.arxiv_2603_07816

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

/-! ### 1. Directive Sequences, Iterated Compositions, and Common Prefixes -/

section DirectiveCompositions

/-- A directive sequence `s : ℕ → Fin 2` contains both `0` (`σ₁`) and `1` (`σ₂`) infinitely
often. -/
def dirSubstSeq (s : ℕ → Fin 2) : Prop :=
  (∀ N : ℕ, ∃ n ≥ N, s n = 0) ∧ (∀ N : ℕ, ∃ n ≥ N, s n = 1)

/-- Definitional expansion of `dirSubstSeq`. -/
theorem dirSubstSeq_def (s : ℕ → Fin 2) :
    dirSubstSeq s = ((∀ N : ℕ, ∃ n ≥ N, s n = 0) ∧ (∀ N : ℕ, ∃ n ≥ N, s n = 1)) := by rfl

@[simp]
theorem dirSubstSeq_iff {s : ℕ → Fin 2} :
    dirSubstSeq s ↔ (∀ N : ℕ, ∃ n ≥ N, s n = 0) ∧ (∀ N : ℕ, ∃ n ≥ N, s n = 1) := Iff.rfl

/-- A directive sequence takes every value `a : Fin 2` infinitely often. -/
theorem dirSubstSeq.frequently {s : ℕ → Fin 2} (hs : dirSubstSeq s) (a : Fin 2) :
    ∀ N : ℕ, ∃ n ≥ N, s n = a := by fin_cases a <;> [exact hs.1; exact hs.2]

/-- Shifting a directive sequence preserves `dirSubstSeq`. -/
theorem dirSubstSeq.shift {s : ℕ → Fin 2} (hs : dirSubstSeq s) (k : ℕ) :
    dirSubstSeq (fun n ↦ s (n + k)) := by
  refine ⟨fun N ↦ ?_, fun N ↦ ?_⟩
  · obtain ⟨n, hn, h0⟩ := hs.1 (N + k)
    exact ⟨n - k, by omega, by dsimp only; rwa [Nat.sub_add_cancel (by omega)]⟩
  · obtain ⟨n, hn, h1⟩ := hs.2 (N + k)
    exact ⟨n - k, by omega, by dsimp only; rwa [Nat.sub_add_cancel (by omega)]⟩

/-- Every directive sequence switches values infinitely often. -/
theorem dirSubstSeq.exists_switch {s : ℕ → Fin 2} (hs : dirSubstSeq s) (N : ℕ) :
    ∃ n ≥ N, s (n + 1) ≠ s n := by
  classical
  obtain ⟨n₀, hn₀_ge, hn₀⟩ := hs.1 N
  have hex : ∃ m, n₀ < m ∧ s m ≠ s n₀ := by
    obtain ⟨m, hm1, hm2⟩ := hs.2 (n₀ + 1); exact ⟨m, by omega, by rw [hn₀, hm2]; decide⟩
  set m := Nat.find hex; have hm := Nat.find_spec hex
  refine ⟨m - 1, by omega, ?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  by_cases hprev : m - 1 = n₀
  · rw [hprev]; exact hm.2
  · have hmin := Nat.find_min hex (show m - 1 < m by omega); push Not at hmin
    rw [hmin (by omega)]; exact hm.2

private lemma dirSubstSeq.exists_zero_ones_zero {s : ℕ → Fin 2} (hs : dirSubstSeq s) (N : ℕ) :
    ∃ n₁ k : ℕ, N ≤ n₁ ∧ 1 ≤ k ∧ s n₁ = 0 ∧ (∀ j, 1 ≤ j → j ≤ k → s (n₁ + j) = 1) ∧
      s (n₁ + k + 1) = 0 := by
  classical
  obtain ⟨n₀, hn₀_ge, hn₀⟩ := hs.1 N
  have hex1 : ∃ m, n₀ < m ∧ s m = 1 :=
    let ⟨m, hm1, hm2⟩ := hs.2 (n₀ + 1); ⟨m, by omega, hm2⟩
  set m := Nat.find hex1; obtain ⟨hm_gt, hm_eq⟩ := Nat.find_spec hex1
  have hm_pred : s (m - 1) = 0 := by
    by_cases h : m - 1 = n₀
    · rwa [h]
    · have hmin := Nat.find_min hex1 (show m - 1 < m by omega); push Not at hmin
      exact (fin2_cases _).resolve_right (hmin (by omega))
  have hex0 : ∃ r, m < r ∧ s r = 0 :=
    let ⟨r, hr1, hr2⟩ := hs.1 (m + 1); ⟨r, by omega, hr2⟩
  set r := Nat.find hex0; obtain ⟨hr_gt, hr_eq⟩ := Nat.find_spec hex0
  refine ⟨m - 1, r - m, by omega, by omega, hm_pred, fun j hj1 hjk ↦ ?_, ?_⟩
  · by_cases hj : j = 1
    · rw [hj, Nat.sub_add_cancel (by omega)]; exact hm_eq
    · have hmin := Nat.find_min hex0 (show m - 1 + j < r by omega); push Not at hmin
      exact (fin2_cases _).resolve_left (hmin (by omega))
  · rw [show m - 1 + (r - m) + 1 = r by omega]; exact hr_eq

/-- Iterated composition `s_0 ∘ s_1 ∘ ... ∘ s_{n-1}` applied to a letter `a : Fin 2`. -/
def dirComp (s : ℕ → Fin 2) : ℕ → Fin 2 → List (Fin 2)
  | 0 => fun a ↦ [a]
  | n + 1 => fun a ↦ substList (dirComp s n) (sigmaBit (s n) a)

@[simp] theorem dirComp_zero (s : ℕ → Fin 2) (a : Fin 2) : dirComp s 0 a = [a] := by rfl

theorem dirComp_succ (s : ℕ → Fin 2) (n : ℕ) (a : Fin 2) :
    dirComp s (n + 1) a = substList (dirComp s n) (sigmaBit (s n) a) := by rfl

theorem dirComp_succ_of_eq_zero {s : ℕ → Fin 2} {n : ℕ} (h : s n = 0) :
    dirComp s (n + 1) 0 = dirComp s n 0 ∧
      dirComp s (n + 1) 1 = dirComp s n 0 ++ dirComp s n 1 := by
  simp [dirComp_succ, h, sigmaBit_zero, substList_cons]

theorem dirComp_succ_of_eq_one {s : ℕ → Fin 2} {n : ℕ} (h : s n = 1) :
    dirComp s (n + 1) 0 = dirComp s n 1 ++ dirComp s n 0 ∧
      dirComp s (n + 1) 1 = dirComp s n 1 := by
  simp [dirComp_succ, h, sigmaBit_one, substList_cons]

theorem dirComp_add (s : ℕ → Fin 2) (n r : ℕ) (a : Fin 2) :
    dirComp s (n + r) a = substList (dirComp s n) (dirComp (fun t ↦ s (n + t)) r a) := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, dirComp_succ, dirComp_succ, substList_comp]; congr 1; exact funext ih

theorem dirComp_succ_left (s : ℕ → Fin 2) (n : ℕ) (a : Fin 2) :
    dirComp s (n + 1) a = substList (sigmaBit (s 0)) (dirComp (fun t ↦ s (t + 1)) n a) := by
  rw [Nat.add_comm n 1, dirComp_add]
  have h1 : dirComp s 1 = sigmaBit (s 0) := funext fun b ↦ by
    rcases fin2_cases (s 0) with h | h <;> rcases fin2_cases b with rfl | rfl <;>
      simp [dirComp_succ, h, sigmaBit_zero, sigmaBit_one, substList_cons]
  have hshift : (fun t ↦ s (1 + t)) = (fun t ↦ s (t + 1)) := funext fun t ↦ by rw [Nat.add_comm]
  rw [h1, hshift]

/-- Every block `dirComp s n a` is nonempty. -/
theorem dirComp_ne_nil (s : ℕ → Fin 2) (n : ℕ) (a : Fin 2) : dirComp s n a ≠ [] := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rcases fin2_cases (s n) with h | h
    · rcases fin2_cases a with rfl | rfl <;> simp [dirComp_succ_of_eq_zero h, ih]
    · rcases fin2_cases a with rfl | rfl <;> simp [dirComp_succ_of_eq_one h, ih]

/-- The last letter of `dirComp s n a` is always `a`. -/
theorem dirComp_last_eq (s : ℕ → Fin 2) (n : ℕ) (a : Fin 2) :
    (dirComp s n a).getLast (dirComp_ne_nil s n a) = a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rcases fin2_cases (s n) with h | h <;> rcases fin2_cases a with rfl | rfl
    · simp only [(dirComp_succ_of_eq_zero h).1]; exact ih 0
    · simp only [(dirComp_succ_of_eq_zero h).2]
      rw [List.getLast_append_of_ne_nil _ (dirComp_ne_nil s n 1)]; exact ih 1
    · simp only [(dirComp_succ_of_eq_one h).1]
      rw [List.getLast_append_of_ne_nil _ (dirComp_ne_nil s n 0)]; exact ih 0
    · simp only [(dirComp_succ_of_eq_one h).2]; exact ih 1

/-- The length of `dirComp s n a` is non-decreasing in `n`. -/
theorem dirComp_length_mono (s : ℕ → Fin 2) (a : Fin 2) :
    Monotone (fun n ↦ (dirComp s n a).length) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases fin2_cases (s n) with h | h <;> rcases fin2_cases a with rfl | rfl
  · rw [(dirComp_succ_of_eq_zero h).1]
  · rw [(dirComp_succ_of_eq_zero h).2, List.length_append]; omega
  · rw [(dirComp_succ_of_eq_one h).1, List.length_append]; omega
  · rw [(dirComp_succ_of_eq_one h).2]

/-- For any directive sequence, `(dirComp s n a).length` increases strictly infinitely often. -/
theorem dirComp_length_strictMono {s : ℕ → Fin 2} (hs : dirSubstSeq s) (a : Fin 2) :
    ∀ N : ℕ, ∃ n ≥ N, (dirComp s n a).length < (dirComp s (n + 1) a).length := fun N ↦ by
  rcases fin2_cases a with rfl | rfl
  · obtain ⟨n, hn, h1⟩ := hs.2 N; refine ⟨n, hn, ?_⟩
    rw [(dirComp_succ_of_eq_one h1).1, List.length_append]
    have := List.length_pos_iff.mpr (dirComp_ne_nil s n 1); omega
  · obtain ⟨n, hn, h0⟩ := hs.1 N; refine ⟨n, hn, ?_⟩
    rw [(dirComp_succ_of_eq_zero h0).2, List.length_append]
    have := List.length_pos_iff.mpr (dirComp_ne_nil s n 0); omega

/-- For any directive sequence, `(dirComp s n a).length → ∞` as `n → ∞`. -/
theorem dirComp_length_tendsto_atTop {s : ℕ → Fin 2} (hs : dirSubstSeq s) (a : Fin 2) :
    Tendsto (fun n ↦ (dirComp s n a).length) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  suffices h : ∀ M : ℕ, ∃ N : ℕ, M ≤ (dirComp s N a).length from
    let ⟨N, hN⟩ := h B; ⟨N, fun n hn ↦ hN.trans (dirComp_length_mono s a hn)⟩
  intro M; induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨N, hN⟩ := ih; obtain ⟨n, hn, hlt⟩ := dirComp_length_strictMono hs a N
    have hmono := hN.trans (dirComp_length_mono s a hn)
    dsimp only at hmono; exact ⟨n + 1, by omega⟩

/-- Common prefix `p_{n+1}` of `dirComp s (n + 1) 0` and `dirComp s (n + 1) 1`. -/
def commonPrefix (s : ℕ → Fin 2) (n : ℕ) : List (Fin 2) :=
  if s n = 0 then dirComp s n 0 else dirComp s n 1

theorem commonPrefix_def (s : ℕ → Fin 2) (n : ℕ) :
    commonPrefix s n = if s n = 0 then dirComp s n 0 else dirComp s n 1 := by rfl

/-- `commonPrefix s n` is a prefix of both `dirComp s (n + 1) 0` and `dirComp s (n + 1) 1`. -/
theorem dirComp_commonPrefix_le (s : ℕ → Fin 2) (n : ℕ) (a : Fin 2) :
    commonPrefix s n <+: dirComp s (n + 1) a := by
  rw [commonPrefix_def]; rcases fin2_cases (s n) with h | h <;> rcases fin2_cases a with rfl | rfl
  · simp [h, (dirComp_succ_of_eq_zero h).1]
  · simp [h, (dirComp_succ_of_eq_zero h).2, List.prefix_append]
  · simp [h, (dirComp_succ_of_eq_one h).1, List.prefix_append]
  · simp [h, (dirComp_succ_of_eq_one h).2]

/-- `commonPrefix s` is monotone under the prefix order. -/
theorem commonPrefix_prefix_of_le {s : ℕ → Fin 2} {m n : ℕ} (hmn : m ≤ n) :
    commonPrefix s m <+: commonPrefix s n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k _ ih =>
    refine ih.trans ?_; rw [commonPrefix_def (n := k + 1)]
    split_ifs <;> exact dirComp_commonPrefix_le s k _

/-- For `m < n`, `commonPrefix s m` is a prefix of `dirComp s n a` for both `a : Fin 2`. -/
theorem commonPrefix_prefix_dirComp_of_lt {s : ℕ → Fin 2} {m n : ℕ} (hmn : m < n) (a : Fin 2) :
    commonPrefix s m <+: dirComp s n a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [show m + 1 + k = (m + k) + 1 by omega]
  exact (commonPrefix_prefix_of_le (Nat.le_add_right m k)).trans (dirComp_commonPrefix_le s _ a)

/-- For any directive sequence, `(commonPrefix s n).length → ∞` as `n → ∞`. -/
theorem commonPrefix_length_tendsto_atTop {s : ℕ → Fin 2} (hs : dirSubstSeq s) :
    Tendsto (fun n ↦ (commonPrefix s n).length) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp (dirComp_length_tendsto_atTop hs 0) B
  obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp (dirComp_length_tendsto_atTop hs 1) B
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  rw [commonPrefix_def]; split_ifs
  · exact hN₀ n ((le_max_left _ _).trans hn)
  · exact hN₁ n ((le_max_right _ _).trans hn)

private lemma exists_lt_length_commonPrefix {s : ℕ → Fin 2} (hs : dirSubstSeq s) (k : ℕ) :
    ∃ n : ℕ, k < (commonPrefix s n).length :=
  let ⟨n, hn⟩ := tendsto_atTop_atTop.mp (commonPrefix_length_tendsto_atTop hs) (k + 1)
  ⟨n, Nat.succ_le_iff.mp (hn n le_rfl)⟩

/-- Extend a finite binary word to `ℕ → Fin 2` by padding with `0` for product-topology limits. -/
def extendWord (u : List (Fin 2)) (k : ℕ) : Fin 2 := u.getD k 0

theorem extendWord_def (u : List (Fin 2)) (k : ℕ) : extendWord u k = u.getD k 0 := by rfl
@[simp] theorem extendWord_apply (u : List (Fin 2)) (k : ℕ) : extendWord u k = u.getD k 0 := by rfl

theorem extendWord_of_lt {u : List (Fin 2)} {k : ℕ} (hk : k < u.length) :
    extendWord u k = u[k] := by
  rw [extendWord_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl

/-- The unique standard Sturmian word `standardSturmianWord s hs : ℕ → Fin 2` obtained as the
common limit of `(dirComp s n 0)`, `(dirComp s n 1)`, and `(commonPrefix s n)`. -/
noncomputable def standardSturmianWord (s : ℕ → Fin 2) (hs : dirSubstSeq s) (k : ℕ) : Fin 2 :=
  (commonPrefix s (exists_lt_length_commonPrefix hs k).choose)[k]'(
    (exists_lt_length_commonPrefix hs k).choose_spec)

/-- Every `commonPrefix s n` agrees entrywise with `standardSturmianWord s hs`. -/
theorem standardSturmianWord_eq_getElem_commonPrefix {s : ℕ → Fin 2} (hs : dirSubstSeq s)
    {n k : ℕ} (hk : k < (commonPrefix s n).length) :
    standardSturmianWord s hs k = (commonPrefix s n)[k] := by
  dsimp only [standardSturmianWord]; set m := (exists_lt_length_commonPrefix hs k).choose
  rcases le_total m n with hmn | hnm
  · exact (commonPrefix_prefix_of_le hmn).getElem _
  · exact ((commonPrefix_prefix_of_le hnm).getElem hk).symm

/-- Every `commonPrefix s n` is a literal prefix of `standardSturmianWord s hs`. -/
theorem prefixWord_commonPrefix_eq {s : ℕ → Fin 2} (hs : dirSubstSeq s) (n : ℕ) :
    prefixWord (standardSturmianWord s hs) (commonPrefix s n).length = commonPrefix s n :=
  List.ext_getElem (by rw [length_prefixWord]) fun k hk _ ↦ by
    rw [getElem_prefixWord]
    exact standardSturmianWord_eq_getElem_commonPrefix hs (by rwa [length_prefixWord] at hk)

private lemma tendsto_extendWord_of_stabilizes {u : ℕ → List (Fin 2)} {w : ℕ → Fin 2}
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ hk : k < (u n).length, (u n)[k]'hk = w k) :
    Tendsto (fun n ↦ extendWord (u n)) atTop (𝓝 w) := by
  rw [tendsto_pi_nhds]; intro k; obtain ⟨N, hN⟩ := h k
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  obtain ⟨hk, heq⟩ := hN n hn; exact (extendWord_of_lt hk |>.trans heq).symm

/-- `(commonPrefix s n)` converges in `ℕ → Fin 2` to `standardSturmianWord s hs`. -/
theorem tendsto_extendWord_commonPrefix (s : ℕ → Fin 2) (hs : dirSubstSeq s) :
    Tendsto (fun n ↦ extendWord (commonPrefix s n)) atTop (𝓝 (standardSturmianWord s hs)) := by
  refine tendsto_extendWord_of_stabilizes fun k ↦ ?_
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (commonPrefix_length_tendsto_atTop hs) (k + 1)
  exact ⟨N, fun n hn ↦ ⟨by have := hN n hn; omega,
    (standardSturmianWord_eq_getElem_commonPrefix hs (by have := hN n hn; omega)).symm⟩⟩

/-- `(dirComp s n a)` converges in `ℕ → Fin 2` to `standardSturmianWord s hs` for both
`a = 0` and `a = 1`. -/
theorem tendsto_extendWord_dirComp (s : ℕ → Fin 2) (hs : dirSubstSeq s) (a : Fin 2) :
    Tendsto (fun n ↦ extendWord (dirComp s n a)) atTop (𝓝 (standardSturmianWord s hs)) := by
  refine tendsto_extendWord_of_stabilizes fun k ↦ ?_
  obtain ⟨m, hm⟩ := exists_lt_length_commonPrefix hs k; refine ⟨m + 1, fun n hn ↦ ?_⟩
  have hlt : k < (dirComp s n a).length :=
    lt_of_lt_of_le hm (commonPrefix_prefix_dirComp_of_lt (by omega) a).length_le
  exact ⟨hlt, ((standardSturmianWord_eq_getElem_commonPrefix hs hm).trans
    ((commonPrefix_prefix_dirComp_of_lt (by omega) a).getElem _)).symm⟩

end DirectiveCompositions

/-! ### 2. Main Construction Theorem (`th:standard_sturmian`) -/

section StandardSturmianTheorem

private lemma substList_sigmaBit_no_adj_std (i : Fin 2) (u : List (Fin 2)) (t : ℕ) :
    ¬ ((substList (sigmaBit i) u)[t]? = some (1 - i) ∧
      (substList (sigmaBit i) u)[t + 1]? = some (1 - i)) := by
  induction u generalizing t with
  | nil => simp
  | cons a u ih =>
    rcases fin2_eq_or_eq_one_sub i a with ha | ha <;> rw [ha]
    · rw [substList_cons, sigmaBit_self, List.singleton_append]
      cases t with
      | zero => rintro ⟨h0, -⟩; exact fin2_ne_one_sub _ (Option.some.inj h0).symm
      | succ s => exact ih s
    · rw [substList_cons, sigmaBit_one_sub, List.cons_append, List.singleton_append]
      rcases t with _ | _ | r
      · rintro ⟨h0, -⟩; exact fin2_ne_one_sub _ (Option.some.inj h0).symm
      · rintro ⟨-, h2⟩; cases u with
        | nil => simp at h2
        | cons b u' =>
          rcases fin2_eq_or_eq_one_sub i b with hb | hb <;>
            (rw [hb] at h2; simp [substList_cons, sigmaBit_self, sigmaBit_one_sub] at h2
             exact fin2_ne_one_sub _ h2.symm)
      · exact ih r

private lemma double_sub_not_mem_substInf (i : Fin 2) (u : ℕ → Fin 2) :
    [1 - i, 1 - i] ∉ oneSidedWordFactors (substInf (sigmaBit i) (sigmaBit_ne_nil i) u) := by
  rintro ⟨k, hk⟩; rw [List.length_cons, List.length_singleton, infSlice_two] at hk
  have hlt1 : k + 1 < (substList (sigmaBit i) (prefixWord u (k + 2))).length := by
    have := le_substPrefixLen_of_nonempty (sigmaBit_ne_nil i) u (k + 2)
    rw [substPrefixLen_def] at this; omega
  exact substList_sigmaBit_no_adj_std i (prefixWord u (k + 2)) k
    ⟨by rw [List.getElem?_eq_getElem (by omega), ← substInf_eq_getElem (sigmaBit_ne_nil i) u
        (by omega), (List.cons.inj hk).1],
      by rw [List.getElem?_eq_getElem hlt1, ← substInf_eq_getElem (sigmaBit_ne_nil i) u hlt1,
        (List.cons.inj (List.cons.inj hk).2).1]⟩

/-- Recursive substitution identity: `standardSturmianWord s hs = σ_{s 0}(w₁)`. -/
theorem standardSturmianWord_eq_substInf (s : ℕ → Fin 2) (hs : dirSubstSeq s) :
    standardSturmianWord s hs = substInf (sigmaBit (s 0)) (sigmaBit_ne_nil (s 0))
      (standardSturmianWord (fun n ↦ s (n + 1)) (hs.shift 1)) := by
  funext k; let s' : ℕ → Fin 2 := fun n ↦ s (n + 1)
  set w₁ := standardSturmianWord s' (hs.shift 1)
  obtain ⟨m, hm⟩ := exists_lt_length_commonPrefix (hs.shift 1) k
  have hu_pref : commonPrefix s' m = prefixWord w₁ (commonPrefix s' m).length :=
    (prefixWord_commonPrefix_eq (hs.shift 1) m).symm
  have hv_eq : substList (sigmaBit (s 0)) (commonPrefix s' m) = commonPrefix s (m + 1) := by
    rw [commonPrefix_def, commonPrefix_def]; dsimp only [s']
    split_ifs <;> exact (dirComp_succ_left s m _).symm
  have hk_v :
      k < (substList (sigmaBit (s 0)) (prefixWord w₁ (commonPrefix s' m).length)).length := by
    rw [← hu_pref]
    have hle := le_substPrefixLen_of_nonempty (sigmaBit_ne_nil (s 0)) w₁ (commonPrefix s' m).length
    rw [substPrefixLen_def, ← hu_pref] at hle
    have hm' : k < (commonPrefix s' m).length := hm; omega
  rw [substInf_eq_getElem (sigmaBit_ne_nil (s 0)) w₁ hk_v]; simp only [← hu_pref, hv_eq]
  exact standardSturmianWord_eq_getElem_commonPrefix hs (by rwa [← hv_eq, hu_pref])

private lemma double_one_sub_not_mem_standardSturmianWord (s : ℕ → Fin 2) (hs : dirSubstSeq s) :
    [1 - s 0, 1 - s 0] ∉ oneSidedWordFactors (standardSturmianWord s hs) := by
  rw [standardSturmianWord_eq_substInf s hs]; exact double_sub_not_mem_substInf (s 0) _

private lemma exists_renormPos_eq_of_kept_std {i : Fin 2} {w : ℕ → Fin 2} {k : ℕ}
    (hk : keptInRenorm i w k = true) : ∃ r : ℕ, renormPos i w r = k := by
  classical
  have hex : ∃ r, k ≤ renormPos i w r := ⟨k, (renormPos_strictMono i w).id_le k⟩
  obtain ⟨r, hr, hmin⟩ :
      ∃ r, k ≤ renormPos i w r ∧ ∀ s < r, ¬ k ≤ renormPos i w s :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ hs ↦ Nat.find_min hex hs⟩
  refine ⟨r, ?_⟩
  cases r with
  | zero =>
    rw [renormPos_zero] at hr ⊢
    cases h0 : keptInRenorm i w 0 <;> simp only [h0, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    · by_cases hk0 : k = 0
      · subst hk0; simp [h0] at hk
      · omega
    · omega
  | succ s =>
    have := hmin s (Nat.lt_succ_self s); rw [renormPos_succ] at hr ⊢
    cases h1 : keptInRenorm i w (renormPos i w s + 1) <;>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    · by_cases hk1 : k = renormPos i w s + 1
      · rw [hk1] at hk; simp [h1] at hk
      · omega
    · omega

private def eraseBefore (i : Fin 2) : List (Fin 2) → List (Fin 2)
  | [] => [] | [a] => [a]
  | a :: b :: rest =>
    if a = i ∧ b = 1 - i then eraseBefore i (b :: rest) else a :: eraseBefore i (b :: rest)

private lemma eraseBefore_length_le (i : Fin 2) :
    ∀ u : List (Fin 2), (eraseBefore i u).length ≤ u.length
  | [] | [_] => by simp [eraseBefore]
  | a :: b :: rest => by
    rw [eraseBefore]; split_ifs
    · exact (eraseBefore_length_le i (b :: rest)).trans (by simp)
    · have := eraseBefore_length_le i (b :: rest); simp only [List.length_cons] at *; omega

private lemma eraseBefore_ne_nil (i : Fin 2) :
    ∀ {u : List (Fin 2)}, u ≠ [] → eraseBefore i u ≠ []
  | [], h => absurd rfl h | [_], _ => by simp [eraseBefore]
  | a :: b :: rest, _ => by
    rw [eraseBefore]; split_ifs
    · exact eraseBefore_ne_nil i (List.cons_ne_nil b rest)
    · exact List.cons_ne_nil a _

private lemma eraseBefore_getLast (i : Fin 2) :
    ∀ {u : List (Fin 2)} (hu : u ≠ []),
      (eraseBefore i u).getLast (eraseBefore_ne_nil i hu) = u.getLast hu
  | [], h => absurd rfl h | [_], _ => by simp [eraseBefore]
  | a :: b :: rest, _ => by
    simp only [eraseBefore]; split_ifs
    · exact eraseBefore_getLast i (List.cons_ne_nil b rest)
    · rw [List.getLast_cons (eraseBefore_ne_nil i (List.cons_ne_nil b rest)),
        List.getLast_cons (List.cons_ne_nil b rest)]
      exact eraseBefore_getLast i (List.cons_ne_nil b rest)

private def NoAdjSub (i : Fin 2) : List (Fin 2) → Prop
  | [] | [_] => True
  | a :: b :: rest => ¬ (a = 1 - i ∧ b = 1 - i) ∧ NoAdjSub i (b :: rest)

private lemma noAdjSub_of_mem_factors {w : ℕ → Fin 2} {i : Fin 2}
    (hno : [1 - i, 1 - i] ∉ oneSidedWordFactors w) :
    ∀ {u : List (Fin 2)}, u ∈ oneSidedWordFactors w → NoAdjSub i u := by
  suffices h : ∀ (n pos : ℕ), NoAdjSub i (infSlice w pos n) from fun u ⟨pos, hu⟩ ↦ hu ▸ h _ pos
  intro n; induction n with
  | zero => intro _; trivial
  | succ n ih =>
    intro pos; cases n with
    | zero => trivial
    | succ m =>
      rw [show m + 1 + 1 = 1 + (m + 1) by omega, infSlice_add, infSlice_one, List.singleton_append]
      have hsub := ih (pos + 1)
      have hhead : infSlice w (pos + 1) (m + 1) = w (pos + 1) :: infSlice w (pos + 2) m := by
        rw [show m + 1 = 1 + m by omega, infSlice_add, infSlice_one, List.singleton_append]
      rw [hhead] at hsub ⊢; exact ⟨no_adj_of_not_mem_factors hno pos, hsub⟩

private lemma substList_eraseBefore (i : Fin 2) :
    ∀ {u : List (Fin 2)}, u ≠ [] → NoAdjSub i u →
      substList (sigmaBit i) (eraseBefore i u) = if u.head? = some (1 - i) then i :: u else u
  | [], h, _ => absurd rfl h
  | [a], _, _ => by
    rcases fin2_eq_or_eq_one_sub i a with ha | ha <;> rw [ha]
    · simp [eraseBefore, sigmaBit_self, (fin2_ne_one_sub i).symm]
    · simp [eraseBefore, sigmaBit_one_sub]
  | a :: b :: r, _, hno => by
    have ih := substList_eraseBefore i (List.cons_ne_nil b r) hno.2
    rcases fin2_eq_or_eq_one_sub i a with ha | ha <;> rw [ha]
    · rcases fin2_eq_or_eq_one_sub i b with hb | hb <;> rw [hb] at ih ⊢
      · simp only [eraseBefore, (fin2_ne_one_sub i).symm, and_false, ↓reduceIte, substList_cons,
          sigmaBit_self, List.singleton_append, List.head?_cons, Option.some.injEq] at ih ⊢; rw [ih]
      · simp only [eraseBefore, ↓reduceIte, List.head?_cons, Option.some.injEq,
          (fin2_ne_one_sub i).symm] at ih ⊢; exact ih
    · have hb : b = i := (fin2_eq_or_eq_one_sub i b).resolve_right fun h ↦ hno.1 ⟨ha, h⟩
      rw [hb] at ih ⊢
      simp only [eraseBefore, fin2_ne_one_sub i, false_and, ↓reduceIte, substList_cons,
        sigmaBit_one_sub, List.cons_append, List.head?_cons, Option.some.injEq,
        (fin2_ne_one_sub i).symm] at ih ⊢
      rw [ih]; simp

private lemma eq_of_eraseBefore_suffix {i : Fin 2} {u v p : List (Fin 2)}
    (hnu : NoAdjSub i u) (hnv : NoAdjSub i v) (hu : u ≠ []) (hv : v ≠ [])
    (hlen : u.length = v.length) (hsuf : eraseBefore i v = p ++ eraseBefore i u) : u = v := by
  have hsub := congrArg (substList (sigmaBit i)) hsuf
  rw [substList_append, substList_eraseBefore i hv hnv, substList_eraseBefore i hu hnu] at hsub
  have hlen_ge : ∀ l : List (Fin 2), l.length ≤ (substList (sigmaBit i) l).length := fun l ↦ by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [substList_cons, List.length_append, List.length_cons]
      have := List.length_pos_iff.mpr (sigmaBit_ne_nil i x); omega
  have hp_len := congrArg List.length hsub; rw [List.length_append] at hp_len
  have hple := hlen_ge p
  split_ifs at hsub hp_len with hv_hd hu_hd
  · simp only [List.length_cons] at hp_len
    obtain rfl : p = [] := List.length_eq_zero_iff.mp (by omega)
    rw [substList_nil, List.nil_append] at hsub; exact (List.cons.inj hsub).2.symm
  · simp only [List.length_cons] at hp_len; rw [← hlen] at hp_len
    have hsub1 : (substList (sigmaBit i) p).length = 1 := by omega
    have hne : p ≠ [] := by rintro rfl; simp at hsub1
    have hlen1 : p.length = 1 := by have := List.length_pos_iff.mpr hne; omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen1
    rw [substList_singleton] at hsub1 hsub
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hsub1
    rw [hy, List.singleton_append] at hsub
    exfalso; exact hu_hd ((List.cons.inj hsub).2 ▸ hv_hd)
  · exfalso; simp only [List.length_cons] at hp_len; omega
  · obtain rfl : p = [] := List.length_eq_zero_iff.mp (by omega)
    rw [substList_nil, List.nil_append] at hsub; exact hsub.symm

private lemma infSlice_renormLetter_eraseBefore (i : Fin 2) (w : ℕ → Fin 2) :
    ∀ (y : List (Fin 2)) (hy : y ≠ []) (_ : y.getLast hy = i) (pos : ℕ) (b : Fin 2) (r : ℕ),
      infSlice w pos (y.length + 1) = y ++ [b] →
      renormPos i w r = (if keptInRenorm i w pos then pos else pos + 1) →
      infSlice (renormLetter i w) r (eraseBefore i y).length =
        (eraseBefore i y).dropLast ++ [b] := by
  intro y; induction y with
  | nil => intro hy; exact absurd rfl hy
  | cons c y' ih =>
    intro _ hylast pos b r hslice hr
    have hwc : w pos = c := by
      have hg := congrArg (·[0]?) hslice
      rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hg
      simpa [getElem_infSlice] using hg
    cases y' with
    | nil =>
      have hci : c = i := by simpa using hylast
      rw [hci] at hwc hslice ⊢
      have hwb : w (pos + 1) = b := by
        have hg := congrArg (·[1]?) hslice
        rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hg
        simpa [getElem_infSlice] using hg
      simp only [eraseBefore, List.length_singleton, infSlice_one, List.dropLast_singleton,
        List.nil_append, List.cons.injEq, and_true, renormLetter_apply]
      rcases fin2_eq_or_eq_one_sub i b with hb | hb
      · have hk : keptInRenorm i w pos = true := (keptInRenorm_eq_true_iff _ _ _).mpr fun ⟨_, h2⟩ ↦
          fin2_ne_one_sub i (h2.symm.trans (hwb.trans hb))
        simp only [hk, ↓reduceIte] at hr; rw [hr, hwc, hb]
      · have hk : keptInRenorm i w pos = false := by
          rw [keptInRenorm_def, decide_eq_false_iff_not, not_not]; exact ⟨hwc, hwb.trans hb⟩
        simp only [hk, Bool.false_eq_true, ↓reduceIte] at hr; rw [hr, hwb]
    | cons d r' =>
      have hy'last : (d :: r').getLast (List.cons_ne_nil d r') = i := by
        simpa [List.getLast_cons (List.cons_ne_nil d r')] using hylast
      have hsub_slice : infSlice w (pos + 1) ((d :: r').length + 1) = (d :: r') ++ [b] := by
        have hdrop := congrArg (List.drop 1) hslice
        rw [infSlice_drop, List.length_cons, Nat.add_sub_cancel, List.cons_append,
          List.drop_succ_cons, List.drop_zero] at hdrop; exact hdrop
      have hwd : w (pos + 1) = d := by
        have hg := congrArg (·[0]?) hsub_slice
        rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hg
        simpa [getElem_infSlice] using hg
      by_cases hcd : c = i ∧ d = 1 - i
      · have hk : keptInRenorm i w pos = false := by
          rw [keptInRenorm_def, decide_eq_false_iff_not, not_not]
          exact ⟨hwc.trans hcd.1, hwd.trans hcd.2⟩
        have hk1 : keptInRenorm i w (pos + 1) = true := keptInRenorm_succ_of_false hk
        rw [eraseBefore, ite_eq_left_iff.mpr fun h ↦ absurd hcd h]
        simp only [hk, Bool.false_eq_true, ↓reduceIte] at hr
        exact ih (List.cons_ne_nil d r') hy'last (pos + 1) b r hsub_slice (by simp [hk1, hr])
      · have hk : keptInRenorm i w pos = true :=
          (keptInRenorm_eq_true_iff _ _ _).mpr fun ⟨h1, h2⟩ ↦ hcd ⟨hwc ▸ h1, hwd ▸ h2⟩
        simp only [hk, ↓reduceIte] at hr
        have htail := ih (List.cons_ne_nil d r') hy'last (pos + 1) b (r + 1) hsub_slice
          (by rw [renormPos_succ, hr])
        rw [eraseBefore, ite_eq_right_iff.mpr fun h ↦ absurd h hcd,
          List.dropLast_cons_of_ne_nil (eraseBefore_ne_nil i (List.cons_ne_nil d r')),
          List.length_cons, List.cons_append,
          show (eraseBefore i (d :: r')).length + 1 = 1 + (eraseBefore i (d :: r')).length by omega,
          infSlice_add, infSlice_one, renormLetter_apply, hr, hwc, List.singleton_append, htail]

private lemma isRightSpecial_desubst {w : ℕ → Fin 2} {i : Fin 2}
    (hno : [1 - i, 1 - i] ∉ oneSidedWordFactors w) {u : List (Fin 2)} (hu2 : 2 ≤ u.length)
    (hru : IsRightSpecial w u) :
    u.getLast (by intro h; simp [h] at hu2) = i ∧
      IsRightSpecial (renormLetter i w) (eraseBefore i u).dropLast := by
  have hu_ne : u ≠ [] := by intro h; simp [h] at hu2
  have hlast : u.getLast hu_ne = i := by
    refine (fin2_eq_or_eq_one_sub i _).resolve_right fun hbad ↦ ?_
    have h11 : u ++ [1 - i] ∈ oneSidedWordFactors w := by
      rcases fin2_cases i with rfl | rfl
      · exact (isRightSpecial_fin2_iff.mp hru).2
      · exact (isRightSpecial_fin2_iff.mp hru).1
    obtain ⟨q, hq⟩ := h11
    have hg1 := congrArg (·[u.length - 1]?) hq; have hg2 := congrArg (·[u.length]?) hq
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hg1 hg2
    rw [getElem_infSlice, List.getElem_append_left (by omega), ← List.getLast_eq_getElem hu_ne,
      hbad, Option.some.injEq] at hg1
    simp only [getElem_infSlice, List.getElem_append_right le_rfl, Nat.sub_self,
      List.getElem_cons_zero, Option.some.injEq] at hg2
    exact no_adj_of_not_mem_factors hno (q + (u.length - 1))
      ⟨hg1, by rwa [show q + (u.length - 1) + 1 = q + u.length by omega]⟩
  have hmem : ∀ b : Fin 2,
      (eraseBefore i u).dropLast ++ [b] ∈ oneSidedWordFactors (renormLetter i w) := fun b ↦ by
    have hfb : u ++ [b] ∈ oneSidedWordFactors w := by
      rcases fin2_cases b with rfl | rfl
      · exact (isRightSpecial_fin2_iff.mp hru).1
      · exact (isRightSpecial_fin2_iff.mp hru).2
    obtain ⟨pos, hpos⟩ := hfb
    rw [List.length_append, List.length_singleton] at hpos
    have hk : keptInRenorm i w (if keptInRenorm i w pos then pos else pos + 1) = true := by
      cases h : keptInRenorm i w pos <;> [exact keptInRenorm_succ_of_false h; exact h]
    obtain ⟨r, hr⟩ := exists_renormPos_eq_of_kept_std hk
    have hres := infSlice_renormLetter_eraseBefore i w u hu_ne hlast pos b r hpos hr
    have hlen : ((eraseBefore i u).dropLast ++ [b]).length = (eraseBefore i u).length := by
      rw [List.length_append, List.length_singleton, List.length_dropLast]
      have := List.length_pos_iff.mpr (eraseBefore_ne_nil i hu_ne); omega
    exact ⟨r, by rwa [hlen]⟩
  exact ⟨hlast, isRightSpecial_fin2_iff.mpr ⟨hmem 0, hmem 1⟩⟩

private lemma isRightSpecial_of_suffix {w : ℕ → Fin 2} {p s : List (Fin 2)}
    (h : IsRightSpecial w (p ++ s)) : IsRightSpecial w s := by
  rw [isRightSpecial_fin2_iff] at h ⊢
  exact ⟨mem_oneSidedWordFactors_of_append_left (by simpa [List.append_assoc] using h.1),
    mem_oneSidedWordFactors_of_append_left (by simpa [List.append_assoc] using h.2)⟩

private lemma standardSturmianWord_at_most_one_rightSpecial :
    ∀ (m : ℕ) (s : ℕ → Fin 2) (hs : dirSubstSeq s) (u v : List (Fin 2)),
      u.length = m → v.length = m →
      IsRightSpecial (standardSturmianWord s hs) u →
      IsRightSpecial (standardSturmianWord s hs) v → u = v := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s hs u v hu_len hv_len hru hrv
    set w₀ := standardSturmianWord s hs; set i := s 0
    have hno := double_one_sub_not_mem_standardSturmianWord s hs
    have hw₁ : renormLetter i w₀ = standardSturmianWord (fun n ↦ s (n + 1)) (hs.shift 1) := by
      change renormLetter i (standardSturmianWord s hs) = _
      rw [standardSturmianWord_eq_substInf s hs, renormLetter_substInf]
    rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
    · obtain rfl : m = 0 := by omega
      exact (List.length_eq_zero_iff.mp hu_len).trans (List.length_eq_zero_iff.mp hv_len).symm
    · have get_last_eq : ∀ x : List (Fin 2), x.length = 1 → IsRightSpecial w₀ x → x = [i] := by
        intro x hx hrx; obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hx
        rcases fin2_eq_or_eq_one_sub i a with rfl | rfl
        · rfl
        · exfalso; apply hno; rcases fin2_cases (s 0) with hi | hi <;> simp only [i, hi] at hrx ⊢
          · exact (isRightSpecial_fin2_iff.mp hrx).2
          · exact (isRightSpecial_fin2_iff.mp hrx).1
      exact (get_last_eq u hu_len hru).trans (get_last_eq v hv_len hrv).symm
    · have hu2 : 2 ≤ u.length := by omega
      have hv2 : 2 ≤ v.length := by omega
      have hu_ne : u ≠ [] := fun h ↦ by simp [h] at hu2
      have hv_ne : v ≠ [] := fun h ↦ by simp [h] at hv2
      have ⟨hu_last, hru'⟩ := isRightSpecial_desubst hno hu2 hru
      have ⟨hv_last, hrv'⟩ := isRightSpecial_desubst hno hv2 hrv
      rw [hw₁] at hru' hrv'
      set u' := (eraseBefore i u).dropLast; set v' := (eraseBefore i v).dropLast
      have hu'_lt : u'.length < m := by
        dsimp only [u']; rw [List.length_dropLast]
        have := eraseBefore_length_le i u
        have := List.length_pos_iff.mpr (eraseBefore_ne_nil i hu_ne); omega
      have hv'_lt : v'.length < m := by
        dsimp only [v']; rw [List.length_dropLast]
        have := eraseBefore_length_le i v
        have := List.length_pos_iff.mpr (eraseBefore_ne_nil i hv_ne); omega
      set k := min u'.length v'.length
      have hru'' := isRightSpecial_of_suffix (p := u'.take (u'.length - k)) (by
        rw [List.take_append_drop]; exact hru')
      have hrv'' := isRightSpecial_of_suffix (p := v'.take (v'.length - k)) (by
        rw [List.take_append_drop]; exact hrv')
      have heq'' := ih k (lt_of_le_of_lt (min_le_left _ _) hu'_lt) (fun n ↦ s (n + 1)) (hs.shift 1)
        (u'.drop (u'.length - k)) (v'.drop (v'.length - k))
        (by simp; omega) (by simp; omega) hru'' hrv''
      have hnu := noAdjSub_of_mem_factors hno (isRightSpecial_iff.mp hru).1
      have hnv := noAdjSub_of_mem_factors hno (isRightSpecial_iff.mp hrv).1
      have hrec : ∀ {x : List (Fin 2)} (hx : x ≠ []), x.getLast hx = i →
          eraseBefore i x = (eraseBefore i x).dropLast ++ [i] := fun {x} hx hl ↦ by
        have hne := eraseBefore_ne_nil i hx
        have heq : [i] = [(eraseBefore i x).getLast hne] := by rw [eraseBefore_getLast i hx, hl]
        rw [heq]; exact (List.dropLast_append_getLast hne).symm
      have hu_rec : eraseBefore i u = u' ++ [i] := hrec hu_ne hu_last
      have hv_rec : eraseBefore i v = v' ++ [i] := hrec hv_ne hv_last
      rcases le_total u'.length v'.length with huv | hvu
      · have hu''_eq : u'.drop (u'.length - k) = u' := by
          dsimp only [k]; rw [min_eq_left huv, Nat.sub_self, List.drop_zero]
        have hv_split : eraseBefore i v = v'.take (v'.length - k) ++ eraseBefore i u := by
          rw [hv_rec]; conv_lhs => rw [← List.take_append_drop (v'.length - k) v']
          rw [← heq'', hu''_eq, List.append_assoc, ← hu_rec]
        exact eq_of_eraseBefore_suffix hnu hnv hu_ne hv_ne (hu_len.trans hv_len.symm) hv_split
      · have hv''_eq : v'.drop (v'.length - k) = v' := by
          dsimp only [k]; rw [min_eq_right hvu, Nat.sub_self, List.drop_zero]
        have hu_split : eraseBefore i u = u'.take (u'.length - k) ++ eraseBefore i v := by
          rw [hu_rec]; conv_lhs => rw [← List.take_append_drop (u'.length - k) u']
          rw [heq'', hv''_eq, List.append_assoc, ← hv_rec]
        exact (eq_of_eraseBefore_suffix hnv hnu hv_ne hu_ne
          (hv_len.trans hu_len.symm) hu_split).symm

private lemma dirComp_factor_of_le {s : ℕ → Fin 2} {n m : ℕ} (hnm : n ≤ m) (a : Fin 2) :
    ∃ l r : List (Fin 2), dirComp s m a = l ++ dirComp s n a ++ r := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨[], [], by simp⟩
  | succ k _ ih =>
    obtain ⟨l, r, hk⟩ := ih
    rcases fin2_cases (s k) with h0 | h1 <;> rcases fin2_cases a with rfl | rfl
    · exact ⟨l, r, by rw [(dirComp_succ_of_eq_zero h0).1, hk]⟩
    · exact ⟨dirComp s k 0 ++ l, r, by rw [(dirComp_succ_of_eq_zero h0).2, hk]; simp⟩
    · exact ⟨dirComp s k 1 ++ l, r, by rw [(dirComp_succ_of_eq_one h1).1, hk]; simp⟩
    · exact ⟨l, r, by rw [(dirComp_succ_of_eq_one h1).2, hk]⟩

private lemma factor_of_sublist_eq {w : ℕ → Fin 2} {x y l r : List (Fin 2)}
    (hy : y ∈ oneSidedWordFactors w) (heq : y = l ++ x ++ r) : x ∈ oneSidedWordFactors w := by
  rw [heq] at hy
  exact mem_oneSidedWordFactors_of_append_left (mem_oneSidedWordFactors_of_append_right hy)

private lemma dirComp_mem_factors_standardSturmianWord {s : ℕ → Fin 2} (hs : dirSubstSeq s)
    (n : ℕ) (a : Fin 2) : dirComp s n a ∈ oneSidedWordFactors (standardSturmianWord s hs) := by
  obtain ⟨m, hm, hsw⟩ := hs.exists_switch n
  have hpref : commonPrefix s (m + 1) ∈ oneSidedWordFactors (standardSturmianWord s hs) := by
    rw [← prefixWord_commonPrefix_eq hs (m + 1), prefixWord_def]; exact ⟨0, by rw [length_infSlice]⟩
  obtain ⟨l, r, hfac⟩ := dirComp_factor_of_le (s := s) hm a
  rcases fin2_cases (s m) with hm0 | hm1
  · have hm1' : s (m + 1) = 1 := (fin2_cases _).resolve_left (by rw [hm0] at hsw; exact hsw)
    have hcp : commonPrefix s (m + 1) = dirComp s m 0 ++ dirComp s m 1 := by
      rw [commonPrefix_def, hm1', ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
        (dirComp_succ_of_eq_zero hm0).2]
    rcases fin2_cases a with rfl | rfl
    · exact factor_of_sublist_eq hpref (by rw [hcp, hfac, ← List.append_assoc])
    · exact factor_of_sublist_eq hpref (by rw [hcp, hfac, ← List.append_assoc, ← List.append_assoc])
  · have hm0' : s (m + 1) = 0 := (fin2_cases _).resolve_right (by rw [hm1] at hsw; exact hsw)
    have hcp : commonPrefix s (m + 1) = dirComp s m 1 ++ dirComp s m 0 := by
      rw [commonPrefix_def, hm0', ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        (dirComp_succ_of_eq_one hm1).1]
    rcases fin2_cases a with rfl | rfl
    · exact factor_of_sublist_eq hpref (by rw [hcp, hfac, ← List.append_assoc, ← List.append_assoc])
    · exact factor_of_sublist_eq hpref (by rw [hcp, hfac, ← List.append_assoc])

private lemma dirComp_sigma1_sigma2_pow_sigma1 {t : ℕ → Fin 2} {k : ℕ} (hk : 1 ≤ k)
    (ht0 : t 0 = 0) (ht1 : ∀ j, 1 ≤ j → j ≤ k → t j = 1) (ht2 : t (k + 1) = 0) :
    ∃ l₀ r₀ l₁ r₁ : List (Fin 2),
      dirComp t (k + 2) 1 = l₀ ++ [0, 0, 1] ++ r₀ ∧
      dirComp t (k + 2) 1 = l₁ ++ [0, 1, 0] ++ r₁ := by
  have hrep : ∀ j, j ≤ k →
      dirComp t (j + 1) 0 = (List.replicate j [(0 : Fin 2), 1]).flatten ++ [0] ∧
      dirComp t (j + 1) 1 = [(0 : Fin 2), 1] := fun j ↦ by
    induction j with
    | zero => intro _; simp [dirComp_succ_of_eq_zero ht0]
    | succ j ih =>
      intro hj; obtain ⟨ih0, ih1⟩ := ih (by omega)
      obtain ⟨h0, h1⟩ := dirComp_succ_of_eq_one (ht1 (j + 1) (by omega) hj)
      refine ⟨?_, by rw [h1, ih1]⟩
      rw [h0, ih0, ih1, List.replicate_succ, List.flatten_cons, List.append_assoc]
  obtain ⟨hk0, hk1⟩ := hrep k le_rfl
  have hfinal : dirComp t (k + 2) 1 = (List.replicate k [(0 : Fin 2), 1]).flatten ++ [0, 0, 1] := by
    rw [show k + 2 = (k + 1) + 1 by omega, (dirComp_succ_of_eq_zero ht2).2, hk0, hk1,
      List.append_assoc]; rfl
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨(List.replicate (k' + 1) [0, 1]).flatten, [], [], ?_, ?_, ?_⟩
  · exact match k' with
      | 0 => [0, 1]
      | k'' + 1 => [1] ++ (List.replicate k'' [0, 1]).flatten ++ [0, 0, 1]
  · rw [hfinal, List.append_nil]
  · rw [hfinal, List.replicate_succ, List.flatten_cons]
    cases k' with
    | zero => simp
    | succ k'' => rw [List.replicate_succ, List.flatten_cons]; simp

private lemma exists_common_prefix_split {α : Type*} :
    ∀ {x y : List α}, x.length = y.length → x ≠ y →
      ∃ (p s₁ s₂ : List α) (a b : α), a ≠ b ∧ x = p ++ [a] ++ s₁ ∧ y = p ++ [b] ++ s₂
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by simp at hlen
  | a :: x, b :: y, hlen, hne => by
    by_cases hab : a = b
    · subst hab
      obtain ⟨p, s₁, s₂, c, d, hcd, hx, hy⟩ :=
        exists_common_prefix_split (by simp at hlen; omega) fun h ↦ hne (congrArg (a :: ·) h)
      exact ⟨a :: p, s₁, s₂, c, d, hcd, by simp [hx], by simp [hy]⟩
    · exact ⟨[], x, y, a, b, hab, rfl, rfl⟩

private lemma standardSturmianWord_exists_rightSpecial {s : ℕ → Fin 2} (hs : dirSubstSeq s)
    (m : ℕ) : ∃ r : List (Fin 2), r.length = m ∧ IsRightSpecial (standardSturmianWord s hs) r := by
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (dirComp_length_tendsto_atTop hs 0) m
  obtain ⟨n₁, k, hn₁, hk, hs0, hs1, hs2⟩ := hs.exists_zero_ones_zero N
  have hm_le : m ≤ (dirComp s n₁ 0).length := hN n₁ hn₁
  obtain ⟨l₀, r₀, l₁, r₁, h001, h010⟩ := dirComp_sigma1_sigma2_pow_sigma1 hk hs0 hs1 hs2
  have hfac := dirComp_mem_factors_standardSturmianWord hs (n₁ + (k + 2)) 1
  rw [dirComp_add] at hfac
  set u := dirComp s n₁ 0; set v := dirComp s n₁ 1
  have hA_eq : substList (dirComp s n₁) [0, 0, 1] = u ++ (u ++ v) := by
    rw [substList_cons, substList_cons, substList_singleton]
  have hB_eq : substList (dirComp s n₁) [0, 1, 0] = u ++ (v ++ u) := by
    rw [substList_cons, substList_cons, substList_singleton]
  have hA_mem : u ++ (u ++ v) ∈ oneSidedWordFactors (standardSturmianWord s hs) := by
    have hfac' := hfac; rw [h001, substList_append, substList_append, hA_eq] at hfac'
    exact factor_of_sublist_eq hfac' rfl
  have hB_mem : u ++ (v ++ u) ∈ oneSidedWordFactors (standardSturmianWord s hs) := by
    have hfac' := hfac; rw [h010, substList_append, substList_append, hB_eq] at hfac'
    exact factor_of_sublist_eq hfac' rfl
  have hX_ne : u ++ v ≠ [] := List.append_ne_nil_of_right_ne_nil _ (dirComp_ne_nil s n₁ 1)
  have hY_ne : v ++ u ≠ [] := List.append_ne_nil_of_right_ne_nil _ (dirComp_ne_nil s n₁ 0)
  have hne : u ++ v ≠ v ++ u := fun h ↦ Fin.zero_ne_one <| by
    have hl := congrArg (fun l : List (Fin 2) ↦ l.getLast?) h
    rw [List.getLast?_eq_some_getLast hX_ne, List.getLast?_eq_some_getLast hY_ne] at hl
    dsimp only [u, v] at hl
    rw [List.getLast_append_of_ne_nil _ (dirComp_ne_nil s n₁ 1), dirComp_last_eq,
      List.getLast_append_of_ne_nil _ (dirComp_ne_nil s n₁ 0), dirComp_last_eq] at hl
    exact (Option.some.inj hl).symm
  obtain ⟨p, s₁, s₂, a, b, hab, hX, hY⟩ :=
    exists_common_prefix_split (by simp [List.length_append]; omega) hne
  have ha_mem : (u ++ p) ++ [a] ∈ oneSidedWordFactors (standardSturmianWord s hs) := by
    rw [hX] at hA_mem
    exact mem_oneSidedWordFactors_of_append_right (by simpa [List.append_assoc] using hA_mem)
  have hb_mem : (u ++ p) ++ [b] ∈ oneSidedWordFactors (standardSturmianWord s hs) := by
    rw [hY] at hB_mem
    exact mem_oneSidedWordFactors_of_append_right (by simpa [List.append_assoc] using hB_mem)
  have hrs : IsRightSpecial (standardSturmianWord s hs) (u ++ p) := by
    rw [isRightSpecial_fin2_iff]
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · exact absurd rfl hab
    · exact ⟨ha_mem, hb_mem⟩
    · exact ⟨hb_mem, ha_mem⟩
    · exact absurd rfl hab
  have hlen_ge : m ≤ (u ++ p).length := by rw [List.length_append]; omega
  refine ⟨(u ++ p).drop ((u ++ p).length - m), by simp; omega,
    isRightSpecial_of_suffix (p := (u ++ p).take ((u ++ p).length - m))
      (by rwa [List.take_append_drop])⟩

/-- Theorem `th:standard_sturmian` (i): every word `standardSturmianWord s hs` constructed from a
directive sequence `s` is Sturmian. -/
theorem IsSturmian_standardSturmianWord (s : ℕ → Fin 2) (hs : dirSubstSeq s) :
    IsSturmian (standardSturmianWord s hs) := by
  set w₀ := standardSturmianWord s hs
  have hinc : ∀ m : ℕ, oneSidedComplexity w₀ (m + 1) = oneSidedComplexity w₀ m + 1 := fun m ↦ by
    obtain ⟨r, hr_len, hr⟩ := standardSturmianWord_exists_rightSpecial hs m
    have hset : {u ∈ oneSidedLanguageOfLength w₀ m | IsRightSpecial w₀ u} = {r} := by
      ext u; simp only [mem_oneSidedLanguageOfLength_iff_factors, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨_, hulen⟩, hru⟩ ↦
          standardSturmianWord_at_most_one_rightSpecial m s hs u r hulen hr_len hru hr,
        fun hu ↦ hu ▸ ⟨⟨(isRightSpecial_iff.mp hr).1, hr_len⟩, hr⟩⟩
    have hsub := oneSidedComplexity_sub_eq_ncard_rightSpecial_fin2 w₀ m
    rw [hset, Set.ncard_singleton] at hsub
    have := oneSidedComplexity_mono w₀ (Nat.le_succ m); omega
  rw [isSturmian_iff]; intro n; induction n with
  | zero => exact oneSidedComplexity_zero w₀
  | succ n ih => rw [hinc n, ih]

/-- Theorem `th:standard_sturmian` (ii): the initial type bit of `standardSturmianWord s hs` is
`s 0`. -/
theorem sturmianTypeBit_standardSturmianWord (s : ℕ → Fin 2) (hs : dirSubstSeq s) :
    sturmianTypeBit (standardSturmianWord s hs) = s 0 := by
  have hw := IsSturmian_standardSturmianWord s hs
  have hno := double_one_sub_not_mem_standardSturmianWord s hs
  rcases fin2_cases (s 0) with h | h
  · rw [h] at hno ⊢
    exact sturmianTypeBit_eq_zero_iff.mpr (hw.sturmianTypeOne_iff_not_one_one.mpr hno)
  · rw [h] at hno ⊢
    rw [show (1 : Fin 2) - 1 = 0 by decide, ← sturmianTypeOne_iff] at hno
    exact sturmianTypeBit_eq_one_iff.mpr hno

/-- Theorem `th:standard_sturmian` (ii): applying `sturmianRenorm` shifts the directive sequence by
`1`. -/
theorem sturmianRenorm_standardSturmianWord (s : ℕ → Fin 2) (hs : dirSubstSeq s) :
    sturmianRenorm (standardSturmianWord s hs) =
      standardSturmianWord (fun n ↦ s (n + 1)) (hs.shift 1) := by
  rw [sturmianRenorm_eq_renormLetter, sturmianTypeBit_standardSturmianWord s hs,
    standardSturmianWord_eq_substInf s hs, renormLetter_substInf]

/-- Iterating `sturmianRenorm` `k` times shifts the directive sequence by `k`. -/
theorem sturmianRenorm_iterate_standardSturmianWord (s : ℕ → Fin 2) (hs : dirSubstSeq s)
    (k : ℕ) :
    sturmianRenorm^[k] (standardSturmianWord s hs) =
      standardSturmianWord (fun n ↦ s (n + k)) (hs.shift k) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, sturmianRenorm_standardSturmianWord]
    exact ih (fun n ↦ s (n + 1)) (hs.shift 1)

/-- Theorem `th:standard_sturmian` (ii): the renormalization-type sequence of
`standardSturmianWord s hs` equals the directive sequence `s`. -/
theorem sturmianRenormType_standardSturmianWord (s : ℕ → Fin 2) (hs : dirSubstSeq s) :
    sturmianRenormType (standardSturmianWord s hs) = s := by
  funext k
  rw [← Nat.zero_add k, ← sturmianRenormType_iterate, ← sturmianTypeBit_def,
    sturmianRenorm_iterate_standardSturmianWord, sturmianTypeBit_standardSturmianWord, Nat.zero_add]

/-- Theorem `th:standard_sturmian` (ii): the continued-fraction partial quotients of the
frequency ratio `f_1 / f_2` of `standardSturmianWord s hs` equal `runLengthSeq s`. -/
theorem posCFQuot_freqRatio_standardSturmianWord (s : ℕ → Fin 2) (hs : dirSubstSeq s) (k : ℕ) :
    posCFQuot (letterFreq (standardSturmianWord s hs) 0 /
        letterFreq (standardSturmianWord s hs) 1) k = runLengthSeq s k := by
  rw [(IsSturmian_standardSturmianWord s hs).posCFQuot_freqRatio_eq_runLengthSeq k,
    sturmianRenormType_standardSturmianWord]

/-- Theorem `th:standard_sturmian` (bundled): for every directive sequence `s`,
`(dirComp s n 0)` and `(dirComp s n 1)` converge in `ℕ → Fin 2` to the Sturmian word
`w₀ = standardSturmianWord s hs`, `sturmianRenormType w₀ = s`, and the continued fraction of
`letterFreq w₀ 0 / letterFreq w₀ 1` coincides with `runLengthSeq s`. -/
theorem th_standard_sturmian (s : ℕ → Fin 2) (hs : dirSubstSeq s) :
    let w₀ := standardSturmianWord s hs
    Tendsto (fun n ↦ extendWord (dirComp s n 0)) atTop (𝓝 w₀) ∧
      Tendsto (fun n ↦ extendWord (dirComp s n 1)) atTop (𝓝 w₀) ∧
      IsSturmian w₀ ∧
      sturmianRenormType w₀ = s ∧
      ∀ k : ℕ, posCFQuot (letterFreq w₀ 0 / letterFreq w₀ 1) k = runLengthSeq s k :=
  ⟨tendsto_extendWord_dirComp s hs 0, tendsto_extendWord_dirComp s hs 1,
    IsSturmian_standardSturmianWord s hs, sturmianRenormType_standardSturmianWord s hs,
    posCFQuot_freqRatio_standardSturmianWord s hs⟩

end StandardSturmianTheorem

/-! ### 3. The Fibonacci Word (`ex:def_fibo` and Concatenation Exercise) -/

section FibonacciStandard

/-- Alternating directive sequence `(σ₁, σ₂, σ₁, σ₂, ...)` generating the Fibonacci word. -/
def altDirSeq (n : ℕ) : Fin 2 := if n % 2 = 0 then 0 else 1

theorem altDirSeq_def (n : ℕ) : altDirSeq n = if n % 2 = 0 then 0 else 1 := by rfl

@[simp] theorem altDirSeq_apply (n : ℕ) : altDirSeq n = if n % 2 = 0 then 0 else 1 := by rfl

/-- `altDirSeq` takes both `0` and `1` infinitely often. -/
theorem altDirSeq_dirSubstSeq : dirSubstSeq altDirSeq :=
  ⟨fun N ↦ ⟨2 * N, by omega, by simp⟩, fun N ↦ ⟨2 * N + 1, by omega, by simp⟩⟩

private lemma lt_fib_add_two_std (t : ℕ) : t < Nat.fib (t + 2) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have := Nat.fib_pos.mpr (show 0 < t + 1 by omega)
    rw [Nat.fib_add_two, show t + 1 + 1 = t + 2 by omega]; omega

private lemma map_fibonacciSubst_std (l : List Bool) :
    (List.fibonacciSubst l).map (fun b : Bool ↦ if b then (1 : Fin 2) else 0) =
      substList (fun a ↦ if a = 0 then [0, 1] else [0])
        (l.map (fun b : Bool ↦ if b then (1 : Fin 2) else 0)) := by
  induction l with
  | nil => simp [substList_nil]
  | cons b l ih => cases b <;> simp [List.fibonacciSubst_cons, substList_cons, ih]

private lemma dirComp_altDirSeq_two_eq :
    dirComp altDirSeq 2 =
      fun a ↦ substList (fun b ↦ if b = 0 then [0, 1] else [0])
        (if a = 0 then [0, 1] else [0]) := by
  funext a; fin_cases a <;>
    simp [dirComp_succ, altDirSeq_apply, sigmaBit_zero, sigmaBit_one, substList_cons]

private lemma dirComp_altDirSeq_even_eq_iter (k : ℕ) :
    dirComp altDirSeq (2 * k) 0 =
      (List.fibonacciWordIter (2 * k)).map (fun b : Bool ↦ if b then (1 : Fin 2) else 0) := by
  induction k with
  | zero => simp [List.fibonacciWordIter_zero]
  | succ k ih =>
    have hshift : (fun t ↦ altDirSeq (2 + t)) = altDirSeq := funext fun t ↦ by
      simp [altDirSeq_apply]
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, dirComp_add, hshift, ih,
      show 2 + 2 * k = 2 * k + 1 + 1 by omega,
      List.fibonacciWordIter_succ, List.fibonacciWordIter_succ, map_fibonacciSubst_std,
      map_fibonacciSubst_std, substList_comp, dirComp_altDirSeq_two_eq]
    congr 1; funext a; fin_cases a <;> simp [substList_cons]

private lemma prefixWord_fiboWord_eq_map (n : ℕ) :
    prefixWord fiboWord (Nat.fib (n + 2)) =
      (List.fibonacciWordIter n).map (fun b : Bool ↦ if b then (1 : Fin 2) else 0) := by
  rw [← List.ofFn_fibonacciWord_eq_iter n, List.map_ofFn]
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [length_prefixWord] at hj; simp [getElem_prefixWord, fiboWord_apply]

/-- Example `ex:def_fibo`: the standard Sturmian word for `altDirSeq` equals `fiboWord`. -/
theorem standardSturmian_altDirSeq_eq_fiboWord :
    standardSturmianWord altDirSeq altDirSeq_dirSubstSeq = fiboWord := by
  have hsub : Tendsto (fun k ↦ extendWord (dirComp altDirSeq (2 * k) 0)) atTop
      (𝓝 (standardSturmianWord altDirSeq altDirSeq_dirSubstSeq)) :=
    (tendsto_extendWord_dirComp altDirSeq altDirSeq_dirSubstSeq 0).comp
      (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by omega⟩)
  have hlim : Tendsto (fun k ↦ extendWord (dirComp altDirSeq (2 * k) 0)) atTop (𝓝 fiboWord) := by
    refine tendsto_extendWord_of_stabilizes fun m ↦ ⟨m, fun k hk ↦ ?_⟩
    rw [dirComp_altDirSeq_even_eq_iter, ← prefixWord_fiboWord_eq_map]
    have hm_fib : m < Nat.fib (2 * k + 2) :=
      lt_of_lt_of_le (lt_fib_add_two_std m) (Nat.fib_mono (by omega))
    exact ⟨by rw [length_prefixWord]; exact hm_fib, getElem_prefixWord fiboWord _ m _⟩
  exact tendsto_nhds_unique hsub hlim

/-- The infinite Fibonacci word `fiboWord` is Sturmian. -/
theorem fiboWord_isSturmian : IsSturmian fiboWord := by
  rw [← standardSturmian_altDirSeq_eq_fiboWord]
  exact IsSturmian_standardSturmianWord altDirSeq altDirSeq_dirSubstSeq

/-- Exercise `exo:resubstitute` (1): for each Sturmian type `i : Fin 2`, equality
`w₁ = σ_i(R_i(w₁))` fails in general — there exists a Sturmian word `w₁` of type `i` with
`w₁ ≠ σ_i(R_i(w₁))`. -/
theorem exo_resubstitute_part1 (i : Fin 2) :
    ∃ w₁ : ℕ → Fin 2, IsSturmian w₁ ∧ [1 - i, 1 - i] ∉ oneSidedWordFactors w₁ ∧
      w₁ ≠ substInf (sigmaBit i) (sigmaBit_ne_nil i) (renormLetter i w₁) := by
  fin_cases i
  · have hno : [1 - (0 : Fin 2), 1 - (0 : Fin 2)] ∉ oneSidedWordFactors fiboWord := by
      simpa using
        (fiboWord_isSturmian.sturmianTypeOne_iff_not_one_one).mp sturmianTypeOne_fiboWord
    obtain ⟨k, hst, hk_no, hk_ne⟩ :=
      exists_shiftWord_ne_substInf_renormLetter fiboWord fiboWord_isSturmian hno
    exact ⟨shiftWord k fiboWord, hst, hk_no, hk_ne⟩
  · have hst1 : IsSturmian (sturmianRenorm fiboWord) := fiboWord_isSturmian.sturmianRenorm
    have hno1 : [1 - (1 : Fin 2), 1 - (1 : Fin 2)] ∉
        oneSidedWordFactors (sturmianRenorm fiboWord) := by
      have ht := sturmianRenormType_fiboWord 1
      rw [sturmianRenormType_def, Function.iterate_one] at ht
      have hnot : ¬ sturmianTypeOne (sturmianRenorm fiboWord) := fun h ↦ by
        split_ifs at ht <;> simp_all
      simpa [sturmianTypeOne_iff] using hnot
    obtain ⟨k, hst, hk_no, hk_ne⟩ :=
      exists_shiftWord_ne_substInf_renormLetter (sturmianRenorm fiboWord) hst1 hno1
    exact ⟨shiftWord k (sturmianRenorm fiboWord), hst, hk_no, hk_ne⟩

/-- Recursive concatenation sequence `v_0 = [1], v_1 = [0], v_{n+2} = v_{n+1} ++ v_n`. -/
def fiboConcatSeq : ℕ → List (Fin 2)
  | 0 => [1] | 1 => [0] | n + 2 => fiboConcatSeq (n + 1) ++ fiboConcatSeq n

@[simp] theorem fiboConcatSeq_zero : fiboConcatSeq 0 = [1] := by rfl
@[simp] theorem fiboConcatSeq_one : fiboConcatSeq 1 = [0] := by rfl
@[simp] theorem fiboConcatSeq_add_two (n : ℕ) :
    fiboConcatSeq (n + 2) = fiboConcatSeq (n + 1) ++ fiboConcatSeq n := by rfl

/-- `fiboConcatSeq (n + 1)` equals the `Bool`-to-`Fin 2` image of `List.fibonacciWordIter n`. -/
theorem fiboConcatSeq_succ_eq_map_fibonacciWordIter (n : ℕ) :
    fiboConcatSeq (n + 1) =
      (List.fibonacciWordIter n).map (fun b : Bool ↦ if b then (1 : Fin 2) else 0) := by
  induction n using Nat.strong_induction_on with
  | ind n ih => match n with
    | 0 => simp [List.fibonacciWordIter_zero]
    | 1 => rfl
    | k + 2 => rw [List.fibonacciWordIter_add_two, List.map_append, ← ih (k + 1) (by omega),
        ← ih k (by omega), fiboConcatSeq_add_two]

/-- Every `fiboConcatSeq (n + 1)` equals the prefix of `fiboWord` of length `Nat.fib (n + 2)`. -/
theorem prefixWord_fib_eq_fiboConcatSeq_succ (n : ℕ) :
    prefixWord fiboWord (Nat.fib (n + 2)) = fiboConcatSeq (n + 1) := by
  rw [fiboConcatSeq_succ_eq_map_fibonacciWordIter, prefixWord_fiboWord_eq_map]

/-- The concatenation sequence `fiboConcatSeq` converges in `ℕ → Fin 2` to `fiboWord`. -/
theorem tendsto_extendWord_fiboConcatSeq :
    Tendsto (fun n ↦ extendWord (fiboConcatSeq n)) atTop (𝓝 fiboWord) := by
  refine tendsto_extendWord_of_stabilizes fun k ↦ ⟨k + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + (k + 1) = (m + k) + 1 by omega, ← prefixWord_fib_eq_fiboConcatSeq_succ (m + k)]
  have hkm : k < (prefixWord fiboWord (Nat.fib (m + k + 2))).length := by
    rw [length_prefixWord]; exact lt_of_lt_of_le (lt_fib_add_two_std k) (Nat.fib_mono (by omega))
  exact ⟨hkm, getElem_prefixWord fiboWord _ k hkm⟩

end FibonacciStandard

end Papers.arxiv_2603_07816
