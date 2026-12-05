module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Kaneda, Hiroki Arimura, Shunsuke
   Inenaga, "Fully Persistent Dynamic LCE via AVL Trees and AVL Grammars", arXiv:2607.01580,
   https://arxiv.org/abs/2607.01580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01580.Preliminaries
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Generic Fingerprinted Substring Equality and LCE Engine

This module factors out the shared substring-fingerprint, equality, and longest common extension
(LCE) algorithms used across all three representations in `arXiv:2607.01580`:

* Ephemeral enhanced AVL trees (Section 3, `lem:rangefp`, `cor:equal`, `lem:lce`, `thm:dynamic`),
* Fully persistent path-copied enhanced AVL trees (Section 4, `thm:persistent`),
* Fully persistent enhanced AVL grammars (Section 5, `thm:grammarpersistent`).

Given any sequence representation supporting `O(log |s|)` prefix and suffix extraction and `O(1)`
root fingerprint lookup (`FPSeqFamily`), we prove:

1. Range fingerprints in `O(log |s|)` worst-case time and temporary space.
2. Substring equality in `O(log n)` worst-case time and temporary space, with zero false negatives
   and collision probability at most `(ℓ - 1) / (p - 1)`.
3. Longest common extension via top-down repeated-square-root window localization and binary
   search in deterministic worst-case time and temporary space `O(log n + log² ans)`, agreeing
   with exact `lce s i t j` except with probability at most `((2 * log1 n + 3) * n) / (p - 1)`
   over a uniformly chosen nonzero Karp--Rabin base `b ∈ {1, ..., p - 1}`.

## Main definitions

* `Papers.arxiv_2607_01580.FPSeqFamily`
* `Papers.arxiv_2607_01580.fpRangeFp`, `Papers.arxiv_2607_01580.fpEqual`,
  `Papers.arxiv_2607_01580.fpLce`
* `Papers.arxiv_2607_01580.krEqualPure`, `Papers.arxiv_2607_01580.krLcePure`

## Main results

* `Papers.arxiv_2607_01580.fpRangeFp_spec`, `Papers.arxiv_2607_01580.fpEqual_spec`
* `Papers.arxiv_2607_01580.fpLce_spec`
* `Papers.arxiv_2607_01580.krEqualPure_error_prob_le`,
  `Papers.arxiv_2607_01580.krLcePure_error_prob_le`,
  `Papers.arxiv_2607_01580.krLcePure_batch_error_prob_le`
-/

public section

namespace Papers.arxiv_2607_01580

open scoped ENNReal
open Cslib.Probability

/-! ### Abstract Fingerprinted Sequence Interface -/

/-- A fingerprinted dynamic sequence representation supporting logarithmic prefix/suffix
extraction and constant-time root length and Karp--Rabin fingerprint queries. -/
structure FPSeqFamily (α : Type*) (p : ℕ) (enc : α → ZMod p) (b : ZMod p) where
  /-- Sequence handle type. -/
  Seq : Type*
  /-- Structural and auxiliary-field validity invariant. -/
  Valid : Seq → Prop
  /-- Represented string. -/
  str : Seq → List α
  /-- Cached length of the represented string. -/
  len : Seq → ℕ
  /-- Cached Karp--Rabin fingerprint of the represented string. -/
  fp : Seq → ZMod p
  /-- Extract prefix of length `k`, returning `(prefixSeq, time, tempNodes)`. -/
  takePrefix : Seq → ℕ → Seq × ℕ × ℕ
  /-- Extract suffix starting at `i`, returning `(suffixSeq, time, tempNodes)`. -/
  dropPrefix : Seq → ℕ → Seq × ℕ × ℕ
  /-- Time constant factor for prefix/suffix extraction. -/
  cTime : ℕ
  /-- Temporary-node constant factor for prefix/suffix extraction. -/
  cSpace : ℕ
  /-- Positivity of time constant. -/
  cTime_pos : 0 < cTime
  /-- Cached length matches string length. -/
  len_eq : ∀ s, Valid s → len s = (str s).length
  /-- Cached fingerprint matches `krFingerprint`. -/
  fp_eq : ∀ s, Valid s → fp s = krFingerprint b ((str s).map enc)
  /-- Prefix extraction correctness and cost bounds. -/
  takePrefix_spec : ∀ s k, Valid s →
    let res := takePrefix s k
    Valid res.1 ∧ str res.1 = (str s).take k ∧
      res.2.1 ≤ cTime * log1 (len s) ∧ res.2.2 ≤ cSpace * log1 (len s)
  /-- Suffix extraction correctness and cost bounds. -/
  dropPrefix_spec : ∀ s i, Valid s →
    let res := dropPrefix s i
    Valid res.1 ∧ str res.1 = (str s).drop i ∧
      res.2.1 ≤ cTime * log1 (len s) ∧ res.2.2 ≤ cSpace * log1 (len s)

/-! ### Pure String-Level Karp--Rabin Equality and LCE Reference -/

section PureKR

variable {α : Type*} {p : ℕ}

/-- Pure Karp--Rabin equality predicate for two substrings of length `len`. -/
@[expose] def krEqualPure (enc : α → ZMod p) (b : ZMod p)
    (s : List α) (i : ℕ) (t : List α) (j len : ℕ) : Bool :=
  decide (krFingerprint b ((substr s i len).map enc) =
    krFingerprint b ((substr t j len).map enc))

/-- Pure Karp--Rabin binary search on `[lo, hi)` for equal-length prefixes of `u` and `v`. -/
@[expose] def krBinSearchPure (enc : α → ZMod p) (b : ZMod p)
    (u v : List α) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 ≥ hi then lo
    else
      let mid := (lo + hi) / 2
      if krFingerprint b ((u.take mid).map enc) = krFingerprint b ((v.take mid).map enc) then
        krBinSearchPure enc b u v fuel mid hi
      else
        krBinSearchPure enc b u v fuel lo mid

/-- Pure Karp--Rabin square-root shrinking loop followed by binary search. -/
@[expose] def krShrinkPure (enc : α → ZMod p) (b : ZMod p)
    (u v : List α) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m =>
    if m ≤ 1 then 0
    else
      let m' := Nat.sqrt m
      if krFingerprint b ((u.take m').map enc) = krFingerprint b ((v.take m').map enc) then
        krBinSearchPure enc b u v (Nat.log 2 m + 1) m' m
      else
        krShrinkPure enc b u v fuel m'

/-- Pure Karp--Rabin LCE computation matching `fpLce` identically on valid inputs. -/
@[expose] def krLcePure (enc : α → ZMod p) (b : ZMod p)
    (s : List α) (i : ℕ) (t : List α) (j : ℕ) : ℕ :=
  let u := s.drop i
  let v := t.drop j
  let m := min u.length v.length
  if m = 0 then 0
  else if krFingerprint b ((u.take m).map enc) = krFingerprint b ((v.take m).map enc) then m
  else krShrinkPure enc b u v (m + 1) m

/-! #### Honest-Oracle Execution & Deterministic Query Trace -/

/-- Deterministic binary search using exact string equality, returning `(ans, queriedLengths)`. -/
def exactBinSearch [DecidableEq α] (u v : List α) : ℕ → ℕ → ℕ → ℕ × List ℕ
  | 0, lo, _ => (lo, [])
  | fuel + 1, lo, hi =>
    if lo + 1 ≥ hi then (lo, [])
    else
      let mid := (lo + hi) / 2
      if u.take mid = v.take mid then
        let res := exactBinSearch u v fuel mid hi
        (res.1, mid :: res.2)
      else
        let res := exactBinSearch u v fuel lo mid
        (res.1, mid :: res.2)

/-- Deterministic square-root shrinking loop using exact equality, returning `(ans, queries)`. -/
def exactShrink [DecidableEq α] (u v : List α) : ℕ → ℕ → ℕ × List ℕ
  | 0, _ => (0, [])
  | fuel + 1, m =>
    if m ≤ 1 then (0, [])
    else
      let m' := Nat.sqrt m
      if u.take m' = v.take m' then
        let res := exactBinSearch u v (Nat.log 2 m + 1) m' m
        (res.1, m' :: res.2)
      else
        let res := exactShrink u v fuel m'
        (res.1, m' :: res.2)

/-- Deterministic exact LCE computation and the list of prefix lengths it queries. -/
def exactLceTrace [DecidableEq α] (u v : List α) : ℕ × List ℕ :=
  let m := min u.length v.length
  if m = 0 then (0, [])
  else if u.take m = v.take m then (m, [m])
  else
    let res := exactShrink u v (m + 1) m
    (res.1, m :: res.2)

/-- Absence of Karp--Rabin collisions on all mismatching prefix lengths in `qs`. -/
def NoCollisionOn (enc : α → ZMod p) (b : ZMod p) (u v : List α) (qs : List ℕ) : Prop :=
  ∀ k ∈ qs, u.take k ≠ v.take k →
    krFingerprint b ((u.take k).map enc) ≠ krFingerprint b ((v.take k).map enc)

private theorem exactBinSearch_correct [DecidableEq α] (u v : List α) :
    ∀ (fuel lo hi : ℕ), hi ≤ min u.length v.length → hi - lo ≤ 2 ^ fuel →
      lo ≤ List.lcpLen u v → List.lcpLen u v < hi →
      (exactBinSearch u v fuel lo hi).1 = List.lcpLen u v
  | 0, lo, hi, _, hpow, hlo, hhi => by
    simp only [pow_zero] at hpow
    simp only [exactBinSearch]
    omega
  | fuel + 1, lo, hi, hhi_le, hpow, hlo, hhi => by
    simp only [exactBinSearch]
    split_ifs with hstop heq
    · omega
    · have hmid_le : (lo + hi) / 2 ≤ List.lcpLen u v :=
        List.le_lcpLen_iff.mpr ⟨by omega, by omega, heq⟩
      have hpow' : hi - (lo + hi) / 2 ≤ 2 ^ fuel := by
        rw [Nat.pow_succ] at hpow; omega
      exact exactBinSearch_correct u v fuel ((lo + hi) / 2) hi hhi_le hpow' hmid_le hhi
    · have hmid_gt : List.lcpLen u v < (lo + hi) / 2 := by
        by_contra hle
        exact heq (List.le_lcpLen_iff.mp (Nat.le_of_not_lt hle)).2.2
      have hpow' : (lo + hi) / 2 - lo ≤ 2 ^ fuel := by
        rw [Nat.pow_succ] at hpow; omega
      exact exactBinSearch_correct u v fuel lo ((lo + hi) / 2) (by omega) hpow' hlo hmid_gt

private theorem exactBinSearch_queries_spec [DecidableEq α] (u v : List α) :
    ∀ (fuel lo hi : ℕ),
      (exactBinSearch u v fuel lo hi).2.length ≤ fuel ∧
      ∀ k ∈ (exactBinSearch u v fuel lo hi).2, k ≤ hi
  | 0, _, _ => ⟨Nat.zero_le _, fun _ hk => (List.not_mem_nil hk).elim⟩
  | fuel + 1, lo, hi => by
    simp only [exactBinSearch]
    split_ifs with hstop heq
    · exact ⟨Nat.zero_le _, fun _ hk => (List.not_mem_nil hk).elim⟩
    · obtain ⟨hlen, hmem⟩ := exactBinSearch_queries_spec u v fuel ((lo + hi) / 2) hi
      refine ⟨by simpa using Nat.succ_le_succ hlen, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · omega
      · exact hmem k hk
    · obtain ⟨hlen, hmem⟩ := exactBinSearch_queries_spec u v fuel lo ((lo + hi) / 2)
      refine ⟨by simpa using Nat.succ_le_succ hlen, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · omega
      · exact (hmem k hk).trans (by omega)

private theorem exactShrink_correct [DecidableEq α] (u v : List α) :
    ∀ (fuel m : ℕ), 1 ≤ m → m ≤ fuel → m ≤ min u.length v.length →
      List.lcpLen u v < m → (exactShrink u v fuel m).1 = List.lcpLen u v
  | 0, m, hm1, hmf, _, _ => by omega
  | fuel + 1, m, hm1, hmf, hm_le, hlcp => by
    simp only [exactShrink]
    split_ifs with hle1 heq
    · omega
    · have hm'_lt : Nat.sqrt m < m := Nat.sqrt_lt_self (by omega)
      have hm'_le : Nat.sqrt m ≤ List.lcpLen u v :=
        List.le_lcpLen_iff.mpr ⟨by omega, by omega, heq⟩
      have hpow : m - Nat.sqrt m ≤ 2 ^ (Nat.log 2 m + 1) := by
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
        omega
      exact exactBinSearch_correct u v (Nat.log 2 m + 1) (Nat.sqrt m) m hm_le hpow hm'_le hlcp
    · have hm'_lt : Nat.sqrt m < m := Nat.sqrt_lt_self (by omega)
      have hm'_pos : 1 ≤ Nat.sqrt m := by rw [Nat.le_sqrt]; omega
      have hlcp' : List.lcpLen u v < Nat.sqrt m := by
        by_contra hle
        exact heq (List.le_lcpLen_iff.mp (Nat.le_of_not_lt hle)).2.2
      exact exactShrink_correct u v fuel (Nat.sqrt m) hm'_pos (by omega) (by omega) hlcp'

private theorem exactShrink_queries_spec [DecidableEq α] (u v : List α) :
    ∀ (fuel m : ℕ),
      (exactShrink u v fuel m).2.length ≤ 2 * Nat.log 2 m + 2 ∧
      ∀ k ∈ (exactShrink u v fuel m).2, k ≤ m
  | 0, _ => ⟨Nat.zero_le _, fun _ hk => (List.not_mem_nil hk).elim⟩
  | fuel + 1, m => by
    simp only [exactShrink]
    split_ifs with hle1 heq
    · exact ⟨Nat.zero_le _, fun _ hk => (List.not_mem_nil hk).elim⟩
    · obtain ⟨hlen, hmem⟩ := exactBinSearch_queries_spec u v (Nat.log 2 m + 1) (Nat.sqrt m) m
      refine ⟨by simp only [List.length_cons]; omega, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Nat.sqrt_le_self m
      · exact hmem k hk
    · have hm'_le : Nat.sqrt m ≤ m := Nat.sqrt_le_self m
      obtain ⟨hlen, hmem⟩ := exactShrink_queries_spec u v fuel (Nat.sqrt m)
      refine ⟨?_, fun k hk => ?_⟩
      · simp only [List.length_cons]
        by_cases hm4 : m < 4
        · have hm'1 : Nat.sqrt m ≤ 1 := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by omega))
          have hnil : (exactShrink u v fuel (Nat.sqrt m)).2 = [] := by
            cases fuel <;> simp [exactShrink, hm'1]
          rw [hnil]; simp
        · have hlog_pos : 2 ≤ Nat.log 2 m :=
            Nat.le_log_of_pow_le (by decide) (by omega)
          have hhalf := two_mul_natLog_sqrt_le m
          omega
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact hm'_le
        · exact (hmem k hk).trans hm'_le

private theorem exactLceTrace_spec [DecidableEq α] (u v : List α) :
    let res := exactLceTrace u v
    res.1 = List.lcpLen u v ∧
      res.2.length ≤ 2 * log1 (min u.length v.length) + 3 ∧
      ∀ k ∈ res.2, k ≤ min u.length v.length := by
  dsimp only [exactLceTrace]
  set m := min u.length v.length
  by_cases hm0 : m = 0
  · simp only [hm0, ↓reduceIte]
    have hlcp : List.lcpLen u v = 0 := by
      have h1 := List.lcpLen_le_length_left u v
      have h2 := List.lcpLen_le_length_right u v
      omega
    exact ⟨hlcp.symm, by simp, fun _ hk => (List.not_mem_nil hk).elim⟩
  · simp only [hm0, ↓reduceIte]
    by_cases heq : u.take m = v.take m
    · simp only [heq, ↓reduceIte]
      have hlcp_ge : m ≤ List.lcpLen u v :=
        List.le_lcpLen_iff.mpr ⟨min_le_left _ _, min_le_right _ _, heq⟩
      have hlcp_le : List.lcpLen u v ≤ m :=
        le_min (List.lcpLen_le_length_left u v) (List.lcpLen_le_length_right u v)
      refine ⟨by omega, by simp, fun k hk => ?_⟩
      rw [List.mem_singleton.mp hk]
    · simp only [heq, ↓reduceIte]
      have hlcp_lt : List.lcpLen u v < m := by
        by_contra hle
        exact heq (List.le_lcpLen_iff.mp (Nat.le_of_not_lt hle)).2.2
      have hcorr := exactShrink_correct u v (m + 1) m (by omega) (by omega) le_rfl hlcp_lt
      obtain ⟨hlen, hmem⟩ := exactShrink_queries_spec u v (m + 1) m
      have hlog := natLog_le_log1 m
      refine ⟨hcorr, by simp only [List.length_cons]; omega, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact le_rfl
      · exact hmem k hk

private theorem krBinSearchPure_eq_exact [DecidableEq α] (enc : α → ZMod p) (b : ZMod p)
    (u v : List α) :
    ∀ (fuel lo hi : ℕ),
      NoCollisionOn enc b u v (exactBinSearch u v fuel lo hi).2 →
      krBinSearchPure enc b u v fuel lo hi = (exactBinSearch u v fuel lo hi).1
  | 0, _, _, _ => rfl
  | fuel + 1, lo, hi, hnc => by
    by_cases hstop : lo + 1 ≥ hi
    · simp [krBinSearchPure, exactBinSearch, hstop]
    · rw [krBinSearchPure, exactBinSearch]
      simp only [hstop, ↓reduceIte]
      by_cases heq : u.take ((lo + hi) / 2) = v.take ((lo + hi) / 2)
      · simp only [heq, ↓reduceIte]
        have hnc' : NoCollisionOn enc b u v (exactBinSearch u v fuel ((lo + hi) / 2) hi).2 := by
          intro k hk
          apply hnc k
          rw [exactBinSearch]
          simp only [hstop, heq, ↓reduceIte, List.mem_cons]
          exact Or.inr hk
        exact krBinSearchPure_eq_exact enc b u v fuel ((lo + hi) / 2) hi hnc'
      · have hmem : (lo + hi) / 2 ∈ (exactBinSearch u v (fuel + 1) lo hi).2 := by
          rw [exactBinSearch]
          simp only [hstop, heq, ↓reduceIte, List.mem_cons]
          exact Or.inl trivial
        have hfp : krFingerprint b ((u.take ((lo + hi) / 2)).map enc) ≠
            krFingerprint b ((v.take ((lo + hi) / 2)).map enc) :=
          hnc ((lo + hi) / 2) hmem heq
        simp only [heq, hfp, ↓reduceIte]
        have hnc' : NoCollisionOn enc b u v (exactBinSearch u v fuel lo ((lo + hi) / 2)).2 := by
          intro k hk
          apply hnc k
          rw [exactBinSearch]
          simp only [hstop, heq, ↓reduceIte, List.mem_cons]
          exact Or.inr hk
        exact krBinSearchPure_eq_exact enc b u v fuel lo ((lo + hi) / 2) hnc'

private theorem krShrinkPure_eq_exact [DecidableEq α] (enc : α → ZMod p) (b : ZMod p)
    (u v : List α) :
    ∀ (fuel m : ℕ),
      NoCollisionOn enc b u v (exactShrink u v fuel m).2 →
      krShrinkPure enc b u v fuel m = (exactShrink u v fuel m).1
  | 0, _, _ => rfl
  | fuel + 1, m, hnc => by
    by_cases hle1 : m ≤ 1
    · simp [krShrinkPure, exactShrink, hle1]
    · rw [krShrinkPure, exactShrink]
      simp only [hle1, ↓reduceIte]
      by_cases heq : u.take (Nat.sqrt m) = v.take (Nat.sqrt m)
      · simp only [heq, ↓reduceIte]
        have hnc' : NoCollisionOn enc b u v
            (exactBinSearch u v (Nat.log 2 m + 1) (Nat.sqrt m) m).2 := by
          intro k hk
          apply hnc k
          rw [exactShrink]
          simp only [hle1, heq, ↓reduceIte, List.mem_cons]
          exact Or.inr hk
        exact krBinSearchPure_eq_exact enc b u v (Nat.log 2 m + 1) (Nat.sqrt m) m hnc'
      · have hmem : Nat.sqrt m ∈ (exactShrink u v (fuel + 1) m).2 := by
          rw [exactShrink]
          simp only [hle1, heq, ↓reduceIte, List.mem_cons]
          exact Or.inl trivial
        have hfp : krFingerprint b ((u.take (Nat.sqrt m)).map enc) ≠
            krFingerprint b ((v.take (Nat.sqrt m)).map enc) :=
          hnc (Nat.sqrt m) hmem heq
        simp only [heq, hfp, ↓reduceIte]
        have hnc' : NoCollisionOn enc b u v (exactShrink u v fuel (Nat.sqrt m)).2 := by
          intro k hk
          apply hnc k
          rw [exactShrink]
          simp only [hle1, heq, ↓reduceIte, List.mem_cons]
          exact Or.inr hk
        exact krShrinkPure_eq_exact enc b u v fuel (Nat.sqrt m) hnc'

private theorem krLcePure_eq_lce_of_noCollision [DecidableEq α] (enc : α → ZMod p) (b : ZMod p)
    (s : List α) (i : ℕ) (t : List α) (j : ℕ)
    (hnc : NoCollisionOn enc b (s.drop i) (t.drop j) (exactLceTrace (s.drop i) (t.drop j)).2) :
    krLcePure enc b s i t j = lce s i t j := by
  have hspec := exactLceTrace_spec (s.drop i) (t.drop j)
  rw [lce_eq_lcpLen_drop, ← hspec.1]
  rw [krLcePure, exactLceTrace]
  dsimp only
  set u := s.drop i
  set v := t.drop j
  set m := min u.length v.length
  by_cases hm0 : m = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte]
    by_cases heq : u.take m = v.take m
    · simp only [heq, ↓reduceIte]
    · have hmem : m ∈ (exactLceTrace u v).2 := by
        rw [exactLceTrace]
        dsimp only
        change m ∈ (if m = 0 then (0, []) else if u.take m = v.take m then (m, [m]) else
          ((exactShrink u v (m + 1) m).1, m :: (exactShrink u v (m + 1) m).2)).2
        simp only [hm0, heq, ↓reduceIte, List.mem_cons]
        exact Or.inl trivial
      have hfp : krFingerprint b ((u.take m).map enc) ≠
          krFingerprint b ((v.take m).map enc) := hnc m hmem heq
      simp only [heq, hfp, ↓reduceIte]
      have hnc' : NoCollisionOn enc b u v (exactShrink u v (m + 1) m).2 := by
        intro k hk
        apply hnc k
        rw [exactLceTrace]
        dsimp only
        change k ∈ (if m = 0 then (0, []) else if u.take m = v.take m then (m, [m]) else
          ((exactShrink u v (m + 1) m).1, m :: (exactShrink u v (m + 1) m).2)).2
        simp only [hm0, heq, ↓reduceIte, List.mem_cons]
        exact Or.inr hk
      exact krShrinkPure_eq_exact enc b u v (m + 1) m hnc'

/-! #### Probabilistic W.H.P. Error Bounds -/

/-- Substring equality via Karp--Rabin has zero false negatives. -/
theorem krEqualPure_true_of_eq (enc : α → ZMod p) (b : ZMod p)
    {s t : List α} {i j len : ℕ} (heq : substr s i len = substr t j len) :
    krEqualPure enc b s i t j len = true := by
  simp [krEqualPure, heq]

/-- Error probability of a single Karp--Rabin substring equality test over uniform nonzero base
`b ∈ {1, ..., p - 1}` (`cor:equal`, `main.tex:330-332`). -/
theorem krEqualPure_error_prob_le [DecidableEq α] [Fact p.Prime] {enc : α → ZMod p}
    (henc : Function.Injective enc) {s t : List α} {i j len : ℕ}
    (hs : i + len ≤ s.length) (ht : j + len ≤ t.length) :
    (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
      { b | krEqualPure enc b.val s i t j len ≠ decide (substr s i len = substr t j len) } ≤
      ((len - 1 : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) := by
  by_cases heq : substr s i len = substr t j len
  · have hempty :
        { b : KRBase p | krEqualPure enc b.val s i t j len ≠
            decide (substr s i len = substr t j len) } = ∅ := by
      ext b
      simp [krEqualPure, heq]
    simp only [hempty, MeasureTheory.measure_empty, zero_le]
  · have hlen1 : ((substr s i len).map enc).length = len := by
      rw [List.length_map, length_substr_of_le hs]
    have hlen2 : ((substr t j len).map enc).length = len := by
      rw [List.length_map, length_substr_of_le ht]
    have hne : (substr s i len).map enc ≠ (substr t j len).map enc :=
      fun h => heq (List.map_injective_iff.mpr henc h)
    have hcol := krFingerprint_collision_prob_le (p := p) (hlen1.trans hlen2.symm) hne
    rw [hlen1] at hcol
    refine le_trans (MeasureTheory.measure_mono ?_) hcol
    intro b hb
    simpa [krEqualPure, heq] using hb

private theorem not_noCollisionOn_prob_le [Fact p.Prime] {enc : α → ZMod p}
    (henc : Function.Injective enc) (u v : List α) (M : ℕ)
    (hMu : M ≤ u.length) (hMv : M ≤ v.length) :
    ∀ (qs : List ℕ), (∀ k ∈ qs, k ≤ M) →
      (PMF.uniformOfFintype (KRBase p)).toOuterMeasure { b | ¬ NoCollisionOn enc b.val u v qs } ≤
        ((qs.length * M : ℕ) : ℝ≥0∞) / (p - 1 : ℕ)
  | [], _ => by
    have hempty : { b : KRBase p | ¬ NoCollisionOn enc b.val u v [] } = ∅ := by
      ext b; simp [NoCollisionOn]
    simp only [hempty, MeasureTheory.measure_empty, zero_le]
  | k :: qs, hqs => by
    have hkM : k ≤ M := hqs k (List.mem_cons_self ..)
    have hsub : { b : KRBase p | ¬ NoCollisionOn enc b.val u v (k :: qs) } ⊆
        { b : KRBase p | u.take k ≠ v.take k ∧
            krFingerprint b.val ((u.take k).map enc) =
              krFingerprint b.val ((v.take k).map enc) } ∪
        { b : KRBase p | ¬ NoCollisionOn enc b.val u v qs } := by
      intro b hb
      simp only [Set.mem_ofPred_eq, NoCollisionOn, List.mem_cons, not_forall, not_not] at hb
      obtain ⟨r, hr, hne, hfp⟩ := hb
      rcases hr with rfl | hr
      · exact Or.inl ⟨hne, hfp⟩
      · refine Or.inr ?_
        intro hnc
        exact hnc r hr hne hfp
    have h1 : (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
        { b : KRBase p | u.take k ≠ v.take k ∧
            krFingerprint b.val ((u.take k).map enc) =
              krFingerprint b.val ((v.take k).map enc) } ≤
        (M : ℝ≥0∞) / (p - 1 : ℕ) := by
      by_cases heq : u.take k = v.take k
      · have hempty : { b : KRBase p | u.take k ≠ v.take k ∧
            krFingerprint b.val ((u.take k).map enc) =
              krFingerprint b.val ((v.take k).map enc) } = ∅ := by
          ext b; simp [heq]
        simp only [hempty, MeasureTheory.measure_empty, zero_le]
      · have hlen1 : ((u.take k).map enc).length = k := by
          rw [List.length_map, List.length_take]; omega
        have hlen2 : ((v.take k).map enc).length = k := by
          rw [List.length_map, List.length_take]; omega
        have hne : (u.take k).map enc ≠ (v.take k).map enc :=
          fun h => heq (List.map_injective_iff.mpr henc h)
        have hsubk : { b : KRBase p | u.take k ≠ v.take k ∧
            krFingerprint b.val ((u.take k).map enc) =
              krFingerprint b.val ((v.take k).map enc) } ⊆
            { b : KRBase p | krFingerprint b.val ((u.take k).map enc) =
              krFingerprint b.val ((v.take k).map enc) } := fun _ hb => hb.2
        exact (MeasureTheory.measure_mono hsubk).trans
          (krFingerprint_collision_prob_le_of_le (hlen1.trans hlen2.symm)
            (hlen1.le.trans hkM) hne)
    have h2 := not_noCollisionOn_prob_le henc u v M hMu hMv qs
      (fun r hr => hqs r (List.mem_cons_of_mem k hr))
    calc (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
            { b | ¬ NoCollisionOn enc b.val u v (k :: qs) }
        ≤ (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
            { b : KRBase p | u.take k ≠ v.take k ∧
                krFingerprint b.val ((u.take k).map enc) =
                  krFingerprint b.val ((v.take k).map enc) } +
          (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
            { b | ¬ NoCollisionOn enc b.val u v qs } :=
          (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
      _ ≤ (M : ℝ≥0∞) / (p - 1 : ℕ) + ((qs.length * M : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) :=
          add_le_add h1 h2
      _ = (((k :: qs).length * M : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) := by
          rw [← ENNReal.add_div, ← Nat.cast_add]
          congr 2
          simp only [List.length_cons]
          ring

/-- High-probability correctness bound for a single Karp--Rabin LCE query (`lem:lce`,
`main.tex:355-366`): over uniform nonzero `b ∈ {1, ..., p - 1}`, the error probability is at
most `((2 * log1 n + 3) * n) / (p - 1)`, where `n = s.length + t.length`. -/
theorem krLcePure_error_prob_le [DecidableEq α] [Fact p.Prime] {enc : α → ZMod p}
    (henc : Function.Injective enc) (s : List α) (i : ℕ) (t : List α) (j : ℕ) :
    (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
      { b | krLcePure enc b.val s i t j ≠ lce s i t j } ≤
      (((2 * log1 (s.length + t.length) + 3) * (s.length + t.length) : ℕ) : ℝ≥0∞) /
        (p - 1 : ℕ) := by
  set u := s.drop i
  set v := t.drop j
  set M := min u.length v.length
  have hspec := exactLceTrace_spec u v
  have hsub : { b : KRBase p | krLcePure enc b.val s i t j ≠ lce s i t j } ⊆
      { b : KRBase p | ¬ NoCollisionOn enc b.val u v (exactLceTrace u v).2 } := by
    intro b hb hnc
    exact hb (krLcePure_eq_lce_of_noCollision enc b.val s i t j hnc)
  have hprob := not_noCollisionOn_prob_le henc u v M (min_le_left _ _) (min_le_right _ _)
    (exactLceTrace u v).2 hspec.2.2
  have hMn : M ≤ s.length + t.length := by
    have h1 : M ≤ u.length := min_le_left _ _
    have h2 : u.length ≤ s.length := by simp [u]
    omega
  have hlen_le : (exactLceTrace u v).2.length * M ≤
      (2 * log1 (s.length + t.length) + 3) * (s.length + t.length) := by
    have hlogM : log1 M ≤ log1 (s.length + t.length) := log1_mono hMn
    have hlen1 : (exactLceTrace u v).2.length ≤ 2 * log1 (s.length + t.length) + 3 :=
      hspec.2.1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlogM) 3)
    exact Nat.mul_le_mul hlen1 hMn
  refine ((MeasureTheory.measure_mono hsub).trans hprob).trans ?_
  gcongr

/-- Union bound over a finite batch of `Q` LCE queries with string lengths summing to at most
`nMax` (`main.tex:200`): all answers are simultaneously exact except with probability at most
`Q * ((2 * log1 nMax + 3) * nMax) / (p - 1)`. -/
theorem krLcePure_batch_error_prob_le [DecidableEq α] [Fact p.Prime] {enc : α → ZMod p}
    (henc : Function.Injective enc) (nMax : ℕ)
    (queries : List (List α × ℕ × List α × ℕ))
    (hbound : ∀ q ∈ queries, q.1.length + q.2.2.1.length ≤ nMax) :
    (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
      { b | ∃ q ∈ queries, krLcePure enc b.val q.1 q.2.1 q.2.2.1 q.2.2.2 ≠
          lce q.1 q.2.1 q.2.2.1 q.2.2.2 } ≤
      ((queries.length * ((2 * log1 nMax + 3) * nMax) : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) := by
  induction queries with
  | nil =>
    have hempty : { b : KRBase p | ∃ q ∈ ([] : List (List α × ℕ × List α × ℕ)),
        krLcePure enc b.val q.1 q.2.1 q.2.2.1 q.2.2.2 ≠
          lce q.1 q.2.1 q.2.2.1 q.2.2.2 } = ∅ := by
      ext b; simp
    simp only [hempty, MeasureTheory.measure_empty, zero_le]
  | cons q qs ih =>
    have hq : q.1.length + q.2.2.1.length ≤ nMax := hbound q (List.mem_cons_self ..)
    have hqs : ∀ r ∈ qs, r.1.length + r.2.2.1.length ≤ nMax :=
      fun r hr => hbound r (List.mem_cons_of_mem q hr)
    have hsub : { b : KRBase p | ∃ r ∈ q :: qs,
        krLcePure enc b.val r.1 r.2.1 r.2.2.1 r.2.2.2 ≠
          lce r.1 r.2.1 r.2.2.1 r.2.2.2 } ⊆
      { b : KRBase p | krLcePure enc b.val q.1 q.2.1 q.2.2.1 q.2.2.2 ≠
          lce q.1 q.2.1 q.2.2.1 q.2.2.2 } ∪
      { b : KRBase p | ∃ r ∈ qs,
          krLcePure enc b.val r.1 r.2.1 r.2.2.1 r.2.2.2 ≠
            lce r.1 r.2.1 r.2.2.1 r.2.2.2 } := by
      intro b ⟨r, hr, hne⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl hne
      · exact Or.inr ⟨r, hr, hne⟩
    have h1 : (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
        { b : KRBase p | krLcePure enc b.val q.1 q.2.1 q.2.2.1 q.2.2.2 ≠
            lce q.1 q.2.1 q.2.2.1 q.2.2.2 } ≤
        (((2 * log1 nMax + 3) * nMax : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) := by
      refine (krLcePure_error_prob_le henc q.1 q.2.1 q.2.2.1 q.2.2.2).trans ?_
      have hlog := log1_mono hq
      have hmul : (2 * log1 (q.1.length + q.2.2.1.length) + 3) *
          (q.1.length + q.2.2.1.length) ≤ (2 * log1 nMax + 3) * nMax :=
        Nat.mul_le_mul (by omega) hq
      gcongr
    calc (PMF.uniformOfFintype (KRBase p)).toOuterMeasure _
        ≤ (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
            { b : KRBase p | krLcePure enc b.val q.1 q.2.1 q.2.2.1 q.2.2.2 ≠
                lce q.1 q.2.1 q.2.2.1 q.2.2.2 } +
          (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
            { b : KRBase p | ∃ r ∈ qs,
                krLcePure enc b.val r.1 r.2.1 r.2.2.1 r.2.2.2 ≠
                  lce r.1 r.2.1 r.2.2.1 r.2.2.2 } :=
          (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
      _ ≤ (((2 * log1 nMax + 3) * nMax : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) +
          ((qs.length * ((2 * log1 nMax + 3) * nMax) : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) :=
          add_le_add h1 (ih hqs)
      _ = (((q :: qs).length * ((2 * log1 nMax + 3) * nMax) : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) := by
          rw [← ENNReal.add_div, ← Nat.cast_add]
          congr 2
          simp only [List.length_cons]
          ring

end PureKR

/-! ### Generic Algorithms over `FPSeqFamily` -/

section GenericOps

variable {α : Type*} {p : ℕ} {enc : α → ZMod p} {b : ZMod p}

/-- Range fingerprint of `s[i .. i + len - 1]` via two extractions (`lem:rangefp`).
Returns `(fingerprint, time, tempNodes)`. -/
def fpRangeFp (F : FPSeqFamily α p enc b) (s : F.Seq) (i len : ℕ) : ZMod p × ℕ × ℕ :=
  let r1 := F.dropPrefix s i
  let r2 := F.takePrefix r1.1 len
  (F.fp r2.1, r1.2.1 + r2.2.1 + 1, r1.2.2 + r2.2.2)

/-- Correctness and `O(log |s|)` time and temporary-space bounds for `fpRangeFp`. -/
theorem fpRangeFp_spec (F : FPSeqFamily α p enc b) {s : F.Seq} (hs : F.Valid s) (i len : ℕ) :
    let res := fpRangeFp F s i len
    res.1 = krFingerprint b ((substr (F.str s) i len).map enc) ∧
      res.2.1 ≤ 2 * F.cTime * log1 (F.len s) + 1 ∧
      res.2.2 ≤ 2 * F.cSpace * log1 (F.len s) := by
  dsimp only [fpRangeFp]
  obtain ⟨hv1, hstr1, ht1, hs1⟩ := F.dropPrefix_spec s i hs
  obtain ⟨hv2, hstr2, ht2, hs2⟩ := F.takePrefix_spec (F.dropPrefix s i).1 len hv1
  have hlen1 : F.len (F.dropPrefix s i).1 ≤ F.len s := by
    rw [F.len_eq _ hv1, F.len_eq _ hs, hstr1, List.length_drop]
    exact Nat.sub_le _ _
  have hlog1 : log1 (F.len (F.dropPrefix s i).1) ≤ log1 (F.len s) := log1_mono hlen1
  refine ⟨?_, ?_, ?_⟩
  · rw [F.fp_eq _ hv2, hstr2, hstr1, take_drop_eq_substr]
  · have hmul : F.cTime * log1 (F.len (F.dropPrefix s i).1) ≤ F.cTime * log1 (F.len s) :=
      Nat.mul_le_mul_left F.cTime hlog1
    have h2 : 2 * F.cTime * log1 (F.len s) =
        F.cTime * log1 (F.len s) + F.cTime * log1 (F.len s) := by ring
    omega
  · have hmul : F.cSpace * log1 (F.len (F.dropPrefix s i).1) ≤ F.cSpace * log1 (F.len s) :=
      Nat.mul_le_mul_left F.cSpace hlog1
    have h2 : 2 * F.cSpace * log1 (F.len s) =
        F.cSpace * log1 (F.len s) + F.cSpace * log1 (F.len s) := by ring
    omega

/-- Substring equality test comparing two range fingerprints (`cor:equal`).
Returns `(answer, time, tempNodes)`. -/
def fpEqual (F : FPSeqFamily α p enc b) (s : F.Seq) (i : ℕ) (t : F.Seq) (j len : ℕ) :
    Bool × ℕ × ℕ :=
  let r1 := fpRangeFp F s i len
  let r2 := fpRangeFp F t j len
  (decide (r1.1 = r2.1), r1.2.1 + r2.2.1 + 1, r1.2.2 + r2.2.2)

/-- Correctness (matching `krEqualPure`) and `O(log (|s| + |t|))` worst-case time and
temporary-space bounds for `fpEqual`. -/
theorem fpEqual_spec (F : FPSeqFamily α p enc b) {s t : F.Seq}
    (hs : F.Valid s) (ht : F.Valid t) (i j len : ℕ) :
    let res := fpEqual F s i t j len
    res.1 = krEqualPure enc b (F.str s) i (F.str t) j len ∧
      res.2.1 ≤ 4 * F.cTime * log1 (F.len s + F.len t) + 3 ∧
      res.2.2 ≤ 4 * F.cSpace * log1 (F.len s + F.len t) := by
  dsimp only [fpEqual]
  obtain ⟨hfp1, ht1, hs1⟩ := fpRangeFp_spec F hs i len
  obtain ⟨hfp2, ht2, hs2⟩ := fpRangeFp_spec F ht j len
  have hl1 : log1 (F.len s) ≤ log1 (F.len s + F.len t) := log1_mono (Nat.le_add_right _ _)
  have hl2 : log1 (F.len t) ≤ log1 (F.len s + F.len t) := log1_mono (Nat.le_add_left _ _)
  refine ⟨by rw [hfp1, hfp2, krEqualPure], ?_, ?_⟩
  · have hm1 := Nat.mul_le_mul_left (2 * F.cTime) hl1
    have hm2 := Nat.mul_le_mul_left (2 * F.cTime) hl2
    have h4 : 4 * F.cTime * log1 (F.len s + F.len t) =
        2 * F.cTime * log1 (F.len s + F.len t) + 2 * F.cTime * log1 (F.len s + F.len t) := by ring
    omega
  · have hm1 := Nat.mul_le_mul_left (2 * F.cSpace) hl1
    have hm2 := Nat.mul_le_mul_left (2 * F.cSpace) hl2
    have h4 : 4 * F.cSpace * log1 (F.len s + F.len t) =
        2 * F.cSpace * log1 (F.len s + F.len t) + 2 * F.cSpace * log1 (F.len s + F.len t) := by
      ring
    omega

/-- Binary search phase of `fpLce` inside localized windows `(sCur, tCur)` of size `m`.
Returns `(answer, time, tempNodes)`. -/
def fpBinSearch (F : FPSeqFamily α p enc b) (sCur tCur : F.Seq) :
    ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, lo, _ => (lo, 1, 0)
  | fuel + 1, lo, hi =>
    if lo + 1 ≥ hi then (lo, 1, 0)
    else
      let mid := (lo + hi) / 2
      let rs := F.takePrefix sCur mid
      let rt := F.takePrefix tCur mid
      let recRes :=
        if F.fp rs.1 = F.fp rt.1 then
          fpBinSearch F sCur tCur fuel mid hi
        else
          fpBinSearch F sCur tCur fuel lo mid
      (recRes.1, rs.2.1 + rt.2.1 + 2 + recRes.2.1, rs.2.2 + rt.2.2 + recRes.2.2)

/-- Shrinking-window phase of `fpLce`: tests prefixes of length `⌊√m⌋` and shrinks the
window whenever fingerprints differ, switching to `fpBinSearch` on the first match. -/
def fpShrink (F : FPSeqFamily α p enc b) :
    ℕ → F.Seq → F.Seq → ℕ → ℕ × ℕ × ℕ
  | 0, _, _, _ => (0, 1, 0)
  | fuel + 1, sCur, tCur, m =>
    if m ≤ 1 then (0, 1, 0)
    else
      let m' := Nat.sqrt m
      let rs := F.takePrefix sCur m'
      let rt := F.takePrefix tCur m'
      if F.fp rs.1 = F.fp rt.1 then
        let binRes := fpBinSearch F sCur tCur (Nat.log 2 m + 1) m' m
        (binRes.1, rs.2.1 + rt.2.1 + 2 + binRes.2.1, rs.2.2 + rt.2.2 + binRes.2.2)
      else
        let recRes := fpShrink F fuel rs.1 rt.1 m'
        (recRes.1, rs.2.1 + rt.2.1 + 2 + recRes.2.1, rs.2.2 + rt.2.2 + recRes.2.2)

/-- Complete fingerprinted LCE query on `F`: isolates suffixes of equal length `m`, then runs
`fpShrink` + `fpBinSearch` (`lem:lce`, `main.tex:335-366`).
Returns `(answer, time, tempNodes)`. -/
def fpLce (F : FPSeqFamily α p enc b) (s : F.Seq) (i : ℕ) (t : F.Seq) (j : ℕ) :
    ℕ × ℕ × ℕ :=
  let ds := F.dropPrefix s i
  let dt := F.dropPrefix t j
  let m := min (F.len ds.1) (F.len dt.1)
  if m = 0 then
    (0, ds.2.1 + dt.2.1 + 1, ds.2.2 + dt.2.2)
  else
    let s0 := F.takePrefix ds.1 m
    let t0 := F.takePrefix dt.1 m
    let baseTime := ds.2.1 + dt.2.1 + s0.2.1 + t0.2.1 + 2
    let baseSpace := ds.2.2 + dt.2.2 + s0.2.2 + t0.2.2
    if F.fp s0.1 = F.fp t0.1 then
      (m, baseTime, baseSpace)
    else
      let res := fpShrink F (m + 1) s0.1 t0.1 m
      (res.1, baseTime + res.2.1, baseSpace + res.2.2)

private theorem fpBinSearch_spec (F : FPSeqFamily α p enc b) {sCur tCur : F.Seq}
    (hs : F.Valid sCur) (ht : F.Valid tCur) {u v : List α} {m : ℕ}
    (hsu : F.str sCur = u.take m) (htv : F.str tCur = v.take m)
    (hlens : F.len sCur = m) (hlent : F.len tCur = m) :
    ∀ (fuel lo hi : ℕ), hi ≤ m →
      let res := fpBinSearch F sCur tCur fuel lo hi
      res.1 = krBinSearchPure enc b u v fuel lo hi ∧
        lo ≤ res.1 ∧
        res.2.1 ≤ fuel * (2 * F.cTime * log1 m + 2) + 1 ∧
        res.2.2 ≤ fuel * (2 * F.cSpace * log1 m)
  | 0, lo, _, _ => by
    dsimp only [fpBinSearch, krBinSearchPure]
    exact ⟨rfl, le_rfl, by omega, Nat.zero_le _⟩
  | fuel + 1, lo, hi, hhi => by
    by_cases hstop : lo + 1 ≥ hi
    · dsimp only [fpBinSearch, krBinSearchPure]
      simp only [hstop, ↓reduceIte]
      exact ⟨trivial, le_rfl, by omega, Nat.zero_le _⟩
    · rw [fpBinSearch, krBinSearchPure]
      simp only [hstop, ↓reduceIte]
      set mid := (lo + hi) / 2
      have hmid_le : mid ≤ m := by omega
      obtain ⟨hvs, hstrs, hts, hss⟩ := F.takePrefix_spec sCur mid hs
      obtain ⟨hvt, hstrt, htt, hst⟩ := F.takePrefix_spec tCur mid ht
      have hfps : F.fp (F.takePrefix sCur mid).1 = krFingerprint b ((u.take mid).map enc) := by
        rw [F.fp_eq _ hvs, hstrs, hsu, List.take_take, Nat.min_eq_left hmid_le]
      have hfpt : F.fp (F.takePrefix tCur mid).1 = krFingerprint b ((v.take mid).map enc) := by
        rw [F.fp_eq _ hvt, hstrt, htv, List.take_take, Nat.min_eq_left hmid_le]
      rw [hlens] at hts hss
      rw [hlent] at htt hst
      have h2t : 2 * F.cTime * log1 m = F.cTime * log1 m + F.cTime * log1 m := by ring
      have h2s : 2 * F.cSpace * log1 m = F.cSpace * log1 m + F.cSpace * log1 m := by ring
      by_cases hfp : F.fp (F.takePrefix sCur mid).1 = F.fp (F.takePrefix tCur mid).1
      · have hfp' : krFingerprint b ((u.take mid).map enc) =
            krFingerprint b ((v.take mid).map enc) := by rwa [← hfps, ← hfpt]
        simp only [hfp, hfp', ↓reduceIte]
        obtain ⟨heq, hge, htime, hspace⟩ :=
          fpBinSearch_spec F hs ht hsu htv hlens hlent fuel mid hi hhi
        refine ⟨heq, by omega, ?_, ?_⟩
        · rw [Nat.succ_mul]; omega
        · rw [Nat.succ_mul]; omega
      · have hfp' : krFingerprint b ((u.take mid).map enc) ≠
            krFingerprint b ((v.take mid).map enc) := by rwa [← hfps, ← hfpt]
        simp only [hfp, hfp', ↓reduceIte]
        obtain ⟨heq, hge, htime, hspace⟩ :=
          fpBinSearch_spec F hs ht hsu htv hlens hlent fuel lo mid hmid_le
        refine ⟨heq, hge, ?_, ?_⟩
        · rw [Nat.succ_mul]; omega
        · rw [Nat.succ_mul]; omega

private theorem fpShrink_spec (F : FPSeqFamily α p enc b) {u v : List α}
    (hu : ∀ k, k ≤ u.length → (u.take k).length = k)
    (hv : ∀ k, k ≤ v.length → (v.take k).length = k) :
    ∀ (fuel m : ℕ) (sCur tCur : F.Seq),
      m ≤ u.length → m ≤ v.length →
      F.Valid sCur → F.Valid tCur →
      F.str sCur = u.take m → F.str tCur = v.take m →
      let res := fpShrink F fuel sCur tCur m
      res.1 = krShrinkPure enc b u v fuel m ∧
        res.2.1 ≤ (6 * F.cTime + 4) * (Nat.log 2 m + 1) +
          (64 * F.cTime + 64) * (log1 res.1) ^ 2 ∧
        res.2.2 ≤ 6 * F.cSpace * (Nat.log 2 m + 1) + 64 * F.cSpace * (log1 res.1) ^ 2
  | 0, m, _, _, _, _, _, _, _, _ => by
    dsimp only [fpShrink, krShrinkPure]
    have hct : 1 ≤ F.cTime := F.cTime_pos
    have hlin : 1 ≤ (6 * F.cTime + 4) * (Nat.log 2 m + 1) := by
      calc 1 ≤ 6 * F.cTime + 4 := by omega
        _ = (6 * F.cTime + 4) * 1 := (Nat.mul_one _).symm
        _ ≤ (6 * F.cTime + 4) * (Nat.log 2 m + 1) := Nat.mul_le_mul_left _ (by omega)
    exact ⟨rfl, hlin.trans (Nat.le_add_right _ _), Nat.zero_le _⟩
  | fuel + 1, m, sCur, tCur, hmu, hmv, hs, ht, hsu, htv => by
    by_cases hle1 : m ≤ 1
    · dsimp only [fpShrink, krShrinkPure]
      simp only [hle1, ↓reduceIte]
      have hct : 1 ≤ F.cTime := F.cTime_pos
      have hlin : 1 ≤ (6 * F.cTime + 4) * (Nat.log 2 m + 1) := by
        calc 1 ≤ 6 * F.cTime + 4 := by omega
          _ = (6 * F.cTime + 4) * 1 := (Nat.mul_one _).symm
          _ ≤ (6 * F.cTime + 4) * (Nat.log 2 m + 1) := Nat.mul_le_mul_left _ (by omega)
      exact ⟨trivial, hlin.trans (Nat.le_add_right _ _), Nat.zero_le _⟩
    · rw [fpShrink, krShrinkPure]
      simp only [hle1, ↓reduceIte]
      set m' := Nat.sqrt m
      have hm'_lt : m' < m := Nat.sqrt_lt_self (by omega)
      have hm'_le : m' ≤ m := Nat.le_of_lt hm'_lt
      have hm'_pos : 1 ≤ m' := by rw [Nat.le_sqrt]; omega
      have hlens : F.len sCur = m := by rw [F.len_eq _ hs, hsu, hu m hmu]
      have hlent : F.len tCur = m := by rw [F.len_eq _ ht, htv, hv m hmv]
      obtain ⟨hvs', hstrs', hts', hss'⟩ := F.takePrefix_spec sCur m' hs
      obtain ⟨hvt', hstrt', htt', hst'⟩ := F.takePrefix_spec tCur m' ht
      rw [hlens] at hts' hss'
      rw [hlent] at htt' hst'
      have hsu' : F.str (F.takePrefix sCur m').1 = u.take m' := by
        rw [hstrs', hsu, List.take_take, Nat.min_eq_left hm'_le]
      have htv' : F.str (F.takePrefix tCur m').1 = v.take m' := by
        rw [hstrt', htv, List.take_take, Nat.min_eq_left hm'_le]
      have hfps : F.fp (F.takePrefix sCur m').1 = krFingerprint b ((u.take m').map enc) := by
        rw [F.fp_eq _ hvs', hsu']
      have hfpt : F.fp (F.takePrefix tCur m').1 = krFingerprint b ((v.take m').map enc) := by
        rw [F.fp_eq _ hvt', htv']
      by_cases hfp : F.fp (F.takePrefix sCur m').1 = F.fp (F.takePrefix tCur m').1
      · have hfp' : krFingerprint b ((u.take m').map enc) =
            krFingerprint b ((v.take m').map enc) := by rwa [← hfps, ← hfpt]
        simp only [hfp, hfp', ↓reduceIte]
        obtain ⟨heq, hge, htime, hspace⟩ :=
          fpBinSearch_spec F hs ht hsu htv hlens hlent (Nat.log 2 m + 1) m' m le_rfl
        set ans := (fpBinSearch F sCur tCur (Nat.log 2 m + 1) m' m).1
        have hm_lt_sq : m < (ans + 1) ^ 2 := by
          have hsq : m < (m' + 1) ^ 2 := by simpa only [sq] using Nat.lt_succ_sqrt m
          exact lt_of_lt_of_le hsq (Nat.pow_le_pow_left (by omega) 2)
        have hlogm_le : log1 m ≤ 4 * log1 ans :=
          natLog_le_four_mul_log1_of_lt_sq (by omega) hm_lt_sq
        have hlogm_sq : (log1 m) ^ 2 ≤ 16 * (log1 ans) ^ 2 := by
          have hsq := Nat.pow_le_pow_left hlogm_le 2
          calc (log1 m) ^ 2 ≤ (4 * log1 ans) ^ 2 := hsq
            _ = 16 * (log1 ans) ^ 2 := by ring
        have hstep_log : log1 m ≤ Nat.log 2 m + 1 := log1_le_natLog_add_one m
        have h1_le_log : 1 ≤ log1 m := one_le_log1 m
        have hnat_le_log : Nat.log 2 m ≤ log1 m := natLog_le_log1 m
        refine ⟨heq, ?_, ?_⟩
        · have hbin1 : (Nat.log 2 m + 1) * (2 * F.cTime * log1 m + 2) ≤
              (4 * F.cTime + 4) * (log1 m) ^ 2 := by
            have ha : Nat.log 2 m + 1 ≤ 2 * log1 m := by omega
            have hb : 2 * F.cTime * log1 m + 2 ≤ (2 * F.cTime + 2) * log1 m := by
              calc 2 * F.cTime * log1 m + 2
                  ≤ 2 * F.cTime * log1 m + 2 * log1 m := by omega
                _ = (2 * F.cTime + 2) * log1 m := by ring
            calc (Nat.log 2 m + 1) * (2 * F.cTime * log1 m + 2)
                ≤ (2 * log1 m) * ((2 * F.cTime + 2) * log1 m) := Nat.mul_le_mul ha hb
              _ = (4 * F.cTime + 4) * (log1 m) ^ 2 := by ring
          have hbin2 : (4 * F.cTime + 4) * (log1 m) ^ 2 ≤
              (64 * F.cTime + 64) * (log1 ans) ^ 2 := by
            calc (4 * F.cTime + 4) * (log1 m) ^ 2
                ≤ (4 * F.cTime + 4) * (16 * (log1 ans) ^ 2) := Nat.mul_le_mul_left _ hlogm_sq
              _ = (64 * F.cTime + 64) * (log1 ans) ^ 2 := by ring
          have hhead : F.cTime * log1 m + F.cTime * log1 m + 3 ≤
              (6 * F.cTime + 4) * (Nat.log 2 m + 1) := by
            calc F.cTime * log1 m + F.cTime * log1 m + 3
                ≤ F.cTime * (Nat.log 2 m + 1) + F.cTime * (Nat.log 2 m + 1) +
                    3 * (Nat.log 2 m + 1) := by
                  have := Nat.mul_le_mul_left F.cTime hstep_log
                  omega
              _ = (2 * F.cTime + 3) * (Nat.log 2 m + 1) := by ring
              _ ≤ (6 * F.cTime + 4) * (Nat.log 2 m + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
          calc (F.takePrefix sCur m').2.1 + (F.takePrefix tCur m').2.1 + 2 +
                  (fpBinSearch F sCur tCur (Nat.log 2 m + 1) m' m).2.1
              ≤ F.cTime * log1 m + F.cTime * log1 m + 2 +
                  ((Nat.log 2 m + 1) * (2 * F.cTime * log1 m + 2) + 1) := by omega
            _ = (F.cTime * log1 m + F.cTime * log1 m + 3) +
                  (Nat.log 2 m + 1) * (2 * F.cTime * log1 m + 2) := by ring
            _ ≤ (6 * F.cTime + 4) * (Nat.log 2 m + 1) +
                  (64 * F.cTime + 64) * (log1 ans) ^ 2 :=
                Nat.add_le_add hhead (hbin1.trans hbin2)
        · have hbin1 : (Nat.log 2 m + 1) * (2 * F.cSpace * log1 m) ≤
              4 * F.cSpace * (log1 m) ^ 2 := by
            have ha : Nat.log 2 m + 1 ≤ 2 * log1 m := by omega
            calc (Nat.log 2 m + 1) * (2 * F.cSpace * log1 m)
                ≤ (2 * log1 m) * (2 * F.cSpace * log1 m) := Nat.mul_le_mul_right _ ha
              _ = 4 * F.cSpace * (log1 m) ^ 2 := by ring
          have hbin2 : 4 * F.cSpace * (log1 m) ^ 2 ≤ 64 * F.cSpace * (log1 ans) ^ 2 := by
            calc 4 * F.cSpace * (log1 m) ^ 2
                ≤ 4 * F.cSpace * (16 * (log1 ans) ^ 2) := Nat.mul_le_mul_left _ hlogm_sq
              _ = 64 * F.cSpace * (log1 ans) ^ 2 := by ring
          have hhead : F.cSpace * log1 m + F.cSpace * log1 m ≤
              6 * F.cSpace * (Nat.log 2 m + 1) := by
            calc F.cSpace * log1 m + F.cSpace * log1 m
                ≤ F.cSpace * (Nat.log 2 m + 1) + F.cSpace * (Nat.log 2 m + 1) := by
                  have := Nat.mul_le_mul_left F.cSpace hstep_log
                  omega
              _ = 2 * F.cSpace * (Nat.log 2 m + 1) := by ring
              _ ≤ 6 * F.cSpace * (Nat.log 2 m + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
          calc (F.takePrefix sCur m').2.2 + (F.takePrefix tCur m').2.2 +
                  (fpBinSearch F sCur tCur (Nat.log 2 m + 1) m' m).2.2
              ≤ (F.cSpace * log1 m + F.cSpace * log1 m) +
                  (Nat.log 2 m + 1) * (2 * F.cSpace * log1 m) := by omega
            _ ≤ 6 * F.cSpace * (Nat.log 2 m + 1) + 64 * F.cSpace * (log1 ans) ^ 2 :=
                Nat.add_le_add hhead (hbin1.trans hbin2)
      · have hfp' : krFingerprint b ((u.take m').map enc) ≠
            krFingerprint b ((v.take m').map enc) := by rwa [← hfps, ← hfpt]
        simp only [hfp, hfp', ↓reduceIte]
        obtain ⟨heq, htime, hspace⟩ :=
          fpShrink_spec F hu hv fuel m' (F.takePrefix sCur m').1 (F.takePrefix tCur m').1
            (hm'_le.trans hmu) (hm'_le.trans hmv) hvs' hvt' hsu' htv'
        refine ⟨heq, ?_, ?_⟩
        · by_cases hm4 : m < 4
          · have hm'1 : m' = 1 := by
              have hlt2 : m' < 2 := Nat.sqrt_lt'.mpr (by omega)
              omega
            have hlogm1 : log1 m = 1 := log1_eq_one_of_le_three (by omega)
            have hnatm1 : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (by omega)
            have hrec1 :
                (fpShrink F fuel (F.takePrefix sCur m').1 (F.takePrefix tCur m').1 m').2.1 = 1 := by
              rw [hm'1]; cases fuel <;> simp [fpShrink]
            rw [hlogm1] at hts' htt'
            rw [hrec1]
            have hlin : F.cTime + F.cTime + 3 ≤ (6 * F.cTime + 4) * (Nat.log 2 m + 1) := by
              calc F.cTime + F.cTime + 3 ≤ (6 * F.cTime + 4) * 1 := by omega
                _ ≤ (6 * F.cTime + 4) * (Nat.log 2 m + 1) := Nat.mul_le_mul_left _ (by omega)
            have hts1 : (F.takePrefix sCur m').2.1 ≤ F.cTime := by simpa using hts'
            have htt1 : (F.takePrefix tCur m').2.1 ≤ F.cTime := by simpa using htt'
            exact (show _ ≤ F.cTime + F.cTime + 3 by omega).trans
              (hlin.trans (Nat.le_add_right _ _))
          · have hnat_ge2 : 2 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (by omega)
            have hlog1_eq : log1 m = Nat.log 2 m := max_eq_right (by omega)
            have hhalf : 2 * Nat.log 2 m' ≤ Nat.log 2 m := two_mul_natLog_sqrt_le m
            rw [hlog1_eq] at hts' htt'
            have hlin : 2 * F.cTime * Nat.log 2 m + 2 +
                (6 * F.cTime + 4) * (Nat.log 2 m' + 1) ≤
                (6 * F.cTime + 4) * (Nat.log 2 m + 1) := by
              have hmul1 : 6 * F.cTime * Nat.log 2 m' ≤ 3 * F.cTime * Nat.log 2 m := by
                calc 6 * F.cTime * Nat.log 2 m'
                    = 3 * F.cTime * (2 * Nat.log 2 m') := by ring
                  _ ≤ 3 * F.cTime * Nat.log 2 m := Nat.mul_le_mul_left _ hhalf
              have hmul2 : 4 * Nat.log 2 m' ≤ 2 * Nat.log 2 m := by omega
              have hmul3 : 2 * F.cTime * Nat.log 2 m + 3 * F.cTime * Nat.log 2 m +
                  6 * F.cTime ≤ 6 * F.cTime * Nat.log 2 m + 6 * F.cTime := by
                have h56 : 5 * F.cTime ≤ 6 * F.cTime := by omega
                have h56m := Nat.mul_le_mul_right (Nat.log 2 m) h56
                calc 2 * F.cTime * Nat.log 2 m + 3 * F.cTime * Nat.log 2 m + 6 * F.cTime
                    = 5 * F.cTime * Nat.log 2 m + 6 * F.cTime := by ring
                  _ ≤ 6 * F.cTime * Nat.log 2 m + 6 * F.cTime := Nat.add_le_add_right h56m _
              have hexp1 : (6 * F.cTime + 4) * (Nat.log 2 m' + 1) =
                  6 * F.cTime * Nat.log 2 m' + 4 * Nat.log 2 m' + 6 * F.cTime + 4 := by ring
              have hexp2 : (6 * F.cTime + 4) * (Nat.log 2 m + 1) =
                  6 * F.cTime * Nat.log 2 m + 4 * Nat.log 2 m + 6 * F.cTime + 4 := by ring
              rw [hexp1, hexp2]
              omega
            have h2t : 2 * F.cTime * Nat.log 2 m =
                F.cTime * Nat.log 2 m + F.cTime * Nat.log 2 m := by ring
            omega
        · by_cases hm4 : m < 4
          · have hm'1 : m' = 1 := by
              have hlt2 : m' < 2 := Nat.sqrt_lt'.mpr (by omega)
              omega
            have hlogm1 : log1 m = 1 := log1_eq_one_of_le_three (by omega)
            have hrec0 :
                (fpShrink F fuel (F.takePrefix sCur m').1 (F.takePrefix tCur m').1 m').2.2 = 0 := by
              rw [hm'1]; cases fuel <;> simp [fpShrink]
            rw [hlogm1] at hss' hst'
            rw [hrec0]
            have hss1 : (F.takePrefix sCur m').2.2 ≤ F.cSpace := by simpa using hss'
            have hst1 : (F.takePrefix tCur m').2.2 ≤ F.cSpace := by simpa using hst'
            have hlin : F.cSpace + F.cSpace ≤ 6 * F.cSpace * (Nat.log 2 m + 1) := by
              calc F.cSpace + F.cSpace ≤ 6 * F.cSpace * 1 := by omega
                _ ≤ 6 * F.cSpace * (Nat.log 2 m + 1) := Nat.mul_le_mul_left _ (by omega)
            exact (show _ ≤ F.cSpace + F.cSpace by omega).trans (hlin.trans (Nat.le_add_right _ _))
          · have hnat_ge2 : 2 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (by omega)
            have hlog1_eq : log1 m = Nat.log 2 m := max_eq_right (by omega)
            have hhalf := two_mul_natLog_sqrt_le m
            rw [hlog1_eq] at hss' hst'
            have hlin : 2 * F.cSpace * Nat.log 2 m + 6 * F.cSpace * (Nat.log 2 m' + 1) ≤
                6 * F.cSpace * (Nat.log 2 m + 1) := by
              have hmul1 : 6 * F.cSpace * Nat.log 2 m' ≤ 3 * F.cSpace * Nat.log 2 m := by
                calc 6 * F.cSpace * Nat.log 2 m'
                    = 3 * F.cSpace * (2 * Nat.log 2 m') := by ring
                  _ ≤ 3 * F.cSpace * Nat.log 2 m := Nat.mul_le_mul_left _ hhalf
              have h56 : 5 * F.cSpace * Nat.log 2 m ≤ 6 * F.cSpace * Nat.log 2 m :=
                Nat.mul_le_mul_right _ (by omega)
              have hexp1 : 6 * F.cSpace * (Nat.log 2 m' + 1) =
                  6 * F.cSpace * Nat.log 2 m' + 6 * F.cSpace := by ring
              have hexp2 : 6 * F.cSpace * (Nat.log 2 m + 1) =
                  6 * F.cSpace * Nat.log 2 m + 6 * F.cSpace := by ring
              have hexp3 : 2 * F.cSpace * Nat.log 2 m + 3 * F.cSpace * Nat.log 2 m =
                  5 * F.cSpace * Nat.log 2 m := by ring
              rw [hexp1, hexp2]
              omega
            have h2s : 2 * F.cSpace * Nat.log 2 m =
                F.cSpace * Nat.log 2 m + F.cSpace * Nat.log 2 m := by ring
            omega

/-- Full specification of `fpLce`: its answer equals the pure string-level Karp--Rabin answer
`krLcePure`, and both worst-case running time and temporary node count are bounded
deterministically by `O(log (|s| + |t|) + log² ans)` (`lem:lce`, `thm:persistent`). -/
theorem fpLce_spec (F : FPSeqFamily α p enc b) {s t : F.Seq}
    (hs : F.Valid s) (ht : F.Valid t) (i j : ℕ) :
    let res := fpLce F s i t j
    res.1 = krLcePure enc b (F.str s) i (F.str t) j ∧
      res.2.1 ≤ (16 * F.cTime + 10) * log1 (F.len s + F.len t) +
        (64 * F.cTime + 64) * (log1 res.1) ^ 2 ∧
      res.2.2 ≤ 16 * F.cSpace * log1 (F.len s + F.len t) +
        64 * F.cSpace * (log1 res.1) ^ 2 := by
  dsimp only [fpLce, krLcePure]
  obtain ⟨hvds, hstrds, htds, hsds⟩ := F.dropPrefix_spec s i hs
  obtain ⟨hvdt, hstrdt, htdt, hsdt⟩ := F.dropPrefix_spec t j ht
  have hlends : F.len (F.dropPrefix s i).1 = ((F.str s).drop i).length := by
    rw [F.len_eq _ hvds, hstrds]
  have hlendt : F.len (F.dropPrefix t j).1 = ((F.str t).drop j).length := by
    rw [F.len_eq _ hvdt, hstrdt]
  set m := min (F.len (F.dropPrefix s i).1) (F.len (F.dropPrefix t j).1)
  have hm_eq : m = min ((F.str s).drop i).length ((F.str t).drop j).length := by
    rw [← hlends, ← hlendt]
  have hds_le : F.len (F.dropPrefix s i).1 ≤ F.len s := by
    rw [hlends, F.len_eq _ hs, List.length_drop]; exact Nat.sub_le _ _
  have hdt_le : F.len (F.dropPrefix t j).1 ≤ F.len t := by
    rw [hlendt, F.len_eq _ ht, List.length_drop]; exact Nat.sub_le _ _
  set L := log1 (F.len s + F.len t)
  have hL1 : 1 ≤ L := one_le_log1 _
  have hls : log1 (F.len s) ≤ L := log1_mono (Nat.le_add_right _ _)
  have hlt : log1 (F.len t) ≤ L := log1_mono (Nat.le_add_left _ _)
  have hlds : log1 (F.len (F.dropPrefix s i).1) ≤ L := (log1_mono hds_le).trans hls
  have hldt : log1 (F.len (F.dropPrefix t j).1) ≤ L := (log1_mono hdt_le).trans hlt
  have hm_le_sum : m ≤ F.len s + F.len t := by omega
  have hnatm_le : Nat.log 2 m ≤ L := (natLog_le_log1 m).trans (log1_mono hm_le_sum)
  rw [← hm_eq]
  by_cases hm0 : m = 0
  · simp only [hm0, ↓reduceIte]
    have ht1 : F.cTime * log1 (F.len s) ≤ F.cTime * L := Nat.mul_le_mul_left _ hls
    have ht2 : F.cTime * log1 (F.len t) ≤ F.cTime * L := Nat.mul_le_mul_left _ hlt
    have hs1 : F.cSpace * log1 (F.len s) ≤ F.cSpace * L := Nat.mul_le_mul_left _ hls
    have hs2 : F.cSpace * log1 (F.len t) ≤ F.cSpace * L := Nat.mul_le_mul_left _ hlt
    have hsumT : F.cTime * L + F.cTime * L + 1 ≤ (16 * F.cTime + 10) * L := by
      have : F.cTime * L + F.cTime * L + L = (2 * F.cTime + 1) * L := by ring
      have : (2 * F.cTime + 1) * L ≤ (16 * F.cTime + 10) * L :=
        Nat.mul_le_mul_right L (by omega)
      omega
    have hsumS : F.cSpace * L + F.cSpace * L ≤ 16 * F.cSpace * L := by
      have : F.cSpace * L + F.cSpace * L = 2 * F.cSpace * L := by ring
      have : 2 * F.cSpace * L ≤ 16 * F.cSpace * L := Nat.mul_le_mul_right L (by omega)
      omega
    exact ⟨trivial, by omega, by omega⟩
  · simp only [hm0, ↓reduceIte]
    obtain ⟨hvs0, hstrs0, hts0, hss0⟩ := F.takePrefix_spec (F.dropPrefix s i).1 m hvds
    obtain ⟨hvt0, hstrt0, htt0, hst0⟩ := F.takePrefix_spec (F.dropPrefix t j).1 m hvdt
    have hsu0 : F.str (F.takePrefix (F.dropPrefix s i).1 m).1 = ((F.str s).drop i).take m := by
      rw [hstrs0, hstrds]
    have htv0 : F.str (F.takePrefix (F.dropPrefix t j).1 m).1 = ((F.str t).drop j).take m := by
      rw [hstrt0, hstrdt]
    have hfps0 : F.fp (F.takePrefix (F.dropPrefix s i).1 m).1 =
        krFingerprint b ((((F.str s).drop i).take m).map enc) := by
      rw [F.fp_eq _ hvs0, hsu0]
    have hfpt0 : F.fp (F.takePrefix (F.dropPrefix t j).1 m).1 =
        krFingerprint b ((((F.str t).drop j).take m).map enc) := by
      rw [F.fp_eq _ hvt0, htv0]
    have ht1 : F.cTime * log1 (F.len s) ≤ F.cTime * L := Nat.mul_le_mul_left _ hls
    have ht2 : F.cTime * log1 (F.len t) ≤ F.cTime * L := Nat.mul_le_mul_left _ hlt
    have ht3 : F.cTime * log1 (F.len (F.dropPrefix s i).1) ≤ F.cTime * L :=
      Nat.mul_le_mul_left _ hlds
    have ht4 : F.cTime * log1 (F.len (F.dropPrefix t j).1) ≤ F.cTime * L :=
      Nat.mul_le_mul_left _ hldt
    have hs1 : F.cSpace * log1 (F.len s) ≤ F.cSpace * L := Nat.mul_le_mul_left _ hls
    have hs2 : F.cSpace * log1 (F.len t) ≤ F.cSpace * L := Nat.mul_le_mul_left _ hlt
    have hs3 : F.cSpace * log1 (F.len (F.dropPrefix s i).1) ≤ F.cSpace * L :=
      Nat.mul_le_mul_left _ hlds
    have hs4 : F.cSpace * log1 (F.len (F.dropPrefix t j).1) ≤ F.cSpace * L :=
      Nat.mul_le_mul_left _ hldt
    have hbaseT : (F.dropPrefix s i).2.1 + (F.dropPrefix t j).2.1 +
        (F.takePrefix (F.dropPrefix s i).1 m).2.1 +
        (F.takePrefix (F.dropPrefix t j).1 m).2.1 + 2 ≤ (4 * F.cTime + 2) * L := by
      have : F.cTime * L + F.cTime * L + F.cTime * L + F.cTime * L + 2 * L =
          (4 * F.cTime + 2) * L := by ring
      omega
    have hbaseS : (F.dropPrefix s i).2.2 + (F.dropPrefix t j).2.2 +
        (F.takePrefix (F.dropPrefix s i).1 m).2.2 +
        (F.takePrefix (F.dropPrefix t j).1 m).2.2 ≤ 4 * F.cSpace * L := by
      have : F.cSpace * L + F.cSpace * L + F.cSpace * L + F.cSpace * L = 4 * F.cSpace * L := by
        ring
      omega
    by_cases hfp : F.fp (F.takePrefix (F.dropPrefix s i).1 m).1 =
        F.fp (F.takePrefix (F.dropPrefix t j).1 m).1
    · have hfp' : krFingerprint b ((((F.str s).drop i).take m).map enc) =
          krFingerprint b ((((F.str t).drop j).take m).map enc) := by rwa [← hfps0, ← hfpt0]
      simp only [hfp, hfp', ↓reduceIte]
      have h416T : (4 * F.cTime + 2) * L ≤ (16 * F.cTime + 10) * L :=
        Nat.mul_le_mul_right L (by omega)
      have h416S : 4 * F.cSpace * L ≤ 16 * F.cSpace * L :=
        Nat.mul_le_mul_right L (by omega)
      exact ⟨trivial, by omega, by omega⟩
    · have hfp' : krFingerprint b ((((F.str s).drop i).take m).map enc) ≠
          krFingerprint b ((((F.str t).drop j).take m).map enc) := by rwa [← hfps0, ← hfpt0]
      simp only [hfp, hfp', ↓reduceIte]
      obtain ⟨heq, htime, hspace⟩ := fpShrink_spec F
        (fun k hk => List.length_take_of_le hk)
        (fun k hk => List.length_take_of_le hk)
        (m + 1) m
        (F.takePrefix (F.dropPrefix s i).1 m).1
        (F.takePrefix (F.dropPrefix t j).1 m).1
        (hm_eq ▸ min_le_left _ _) (hm_eq ▸ min_le_right _ _)
        hvs0 hvt0 hsu0 htv0
      have hnat_plus : Nat.log 2 m + 1 ≤ 2 * L := by omega
      have hmulT : (6 * F.cTime + 4) * (Nat.log 2 m + 1) ≤ (12 * F.cTime + 8) * L := by
        calc (6 * F.cTime + 4) * (Nat.log 2 m + 1)
            ≤ (6 * F.cTime + 4) * (2 * L) := Nat.mul_le_mul_left _ hnat_plus
          _ = (12 * F.cTime + 8) * L := by ring
      have hmulS : 6 * F.cSpace * (Nat.log 2 m + 1) ≤ 12 * F.cSpace * L := by
        calc 6 * F.cSpace * (Nat.log 2 m + 1)
            ≤ 6 * F.cSpace * (2 * L) := Nat.mul_le_mul_left _ hnat_plus
          _ = 12 * F.cSpace * L := by ring
      have hcombT : (4 * F.cTime + 2) * L + (12 * F.cTime + 8) * L =
          (16 * F.cTime + 10) * L := by ring
      have hcombS : 4 * F.cSpace * L + 12 * F.cSpace * L = 16 * F.cSpace * L := by ring
      exact ⟨heq, by omega, by omega⟩

end GenericOps

end Papers.arxiv_2607_01580
