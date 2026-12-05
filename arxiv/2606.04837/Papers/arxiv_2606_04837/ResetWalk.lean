module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Deelan Cunden, Noemi Cuppone,
   Giovanni Gramegna, Pierpaolo Vivo, "Maximal Minimal Spacing for Random Points",
   arXiv:2606.04837, https://arxiv.org/abs/2606.04837, DOI:
   https://doi.org/10.1007/s10955-026-03680-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04837.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.Renewal.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Threshold-Resetting Random Walk, Equivalence Lemma, and Renewal Cycles

Formalizes the threshold-resetting random walk framework from Section 2.1 and the proof of the
combinatorial equivalence lemma from Section 6 of `MaxMinSpacing_arXiv.tex` (`arXiv:2606.04837`).

## Main declarations

* `nextCrossing`, `crossingTime`, `cycleLength`: crossing times `\tau_k(s)` and cycle lengths
  `L_{k+1}(s) = \tau_{k+1}(s) - \tau_k(s)` in `ℕ∞`.
* `completeCycles`, `lastResetTime`, `resetWalk`, `resetWalkRec`: complete cycles `K_N(s)`, last
  reset time `\Gamma_i^s`, and reset-to-zero walk `X_i^s`.
* `maxMinSpacing_ge_iff_crossingTime_le`, `maxMinSpacing_ge_iff_le_completeCycles`: equivalence
  between `S^* \ge s`, `K_N(s) \ge M`, and `\tau_M(s) \le N`.
* `resetStepKernel`, `isMarkovChain_resetWalkRec`, `isMarkovChain_resetWalk`: Markov property of
  the threshold-resetting walk relative to the increment filtration.
* `ae_tendsto_walkPos_atTop`, `ae_crossingTime_lt_top`, `iIndepFun_cycleLengthNat`,
  `identDistrib_cycleLengthNat`, `identDistrib_cycleLengthNat_firstPassageNat`: non-explosion and
  i.i.d. renewal structure of the natural-valued cycle lengths.

## Source correspondence

`MaxMinSpacing_arXiv.tex` (`arXiv:2606.04837`):
* `\label{def:FirstPassageTime}`, `\label{def:ResetTime}`: `nextCrossing`, `crossingTime`.
* `\label{def:ResetToZeroDef1}`, line 397: `lastResetTime`,
  `resetWalk`, `resetWalkRec`, `resetWalk_walkPos_eq_resetWalkRec`, `cycleLength`.
* Lines 392–393: `resetStepKernel`, `isMarkovChain_resetWalkRec`, `isMarkovChain_resetWalk`.
* Lines 395–400, 1019: `ae_tendsto_walkPos_atTop`, `ae_crossingTime_lt_top`,
  `iIndepFun_cycleLengthNat`, `identDistrib_cycleLengthNat`.
* `\label{defKN}`, lines 974–1014: `completeCycles`,
  `maxMinSpacing_ge_iff_crossingTime_le`, `maxMinSpacing_ge_iff_le_completeCycles`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_04837

/-! ### Crossing times and cycle lengths -/

/-- Minimal index `n > m` at which `P n - P m ≥ s`, or `⊤` if no such index exists. -/
noncomputable def nextCrossing (P : ℕ → ℝ) (s : ℝ) (m : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : m < n ∧ s ≤ P n - P m), (n : ℕ∞)

/-- Definitional unfolding of `nextCrossing`. -/
theorem nextCrossing_def (P : ℕ → ℝ) (s : ℝ) (m : ℕ) :
    nextCrossing P s m = ⨅ (n : ℕ) (_ : m < n ∧ s ≤ P n - P m), (n : ℕ∞) :=
  (rfl)

/-- `nextCrossing P s m` is `⊤` iff `P n - P m < s` for all `n > m`. -/
theorem nextCrossing_eq_top_iff (P : ℕ → ℝ) (s : ℝ) (m : ℕ) :
    nextCrossing P s m = ⊤ ↔ ∀ n, m < n → P n - P m < s := by
  simp [nextCrossing_def, iInf_eq_top]

/-- `nextCrossing P s m ≤ n` iff some index `k ∈ (m, n]` satisfies `s ≤ P k - P m`. -/
theorem nextCrossing_le_iff (P : ℕ → ℝ) (s : ℝ) (m n : ℕ) :
    nextCrossing P s m ≤ (n : ℕ∞) ↔ ∃ k, m < k ∧ k ≤ n ∧ s ≤ P k - P m := by
  classical
  constructor
  · intro hle
    have hne : nextCrossing P s m ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle
    have hex : ∃ k, m < k ∧ s ≤ P k - P m := by
      by_contra hno
      push Not at hno
      exact hne ((nextCrossing_eq_top_iff P s m).mpr hno)
    let k₀ := Nat.find hex
    have hk₀ : m < k₀ ∧ s ≤ P k₀ - P m := Nat.find_spec hex
    have heq : nextCrossing P s m = (k₀ : ℕ∞) := le_antisymm (iInf₂_le k₀ hk₀)
      (le_iInf₂ fun _ hk ↦ ENat.natCast_le_natCast.mpr (Nat.find_le hk))
    rw [heq, ENat.natCast_le_natCast] at hle
    exact ⟨k₀, hk₀.1, hle, hk₀.2⟩
  · rintro ⟨k, hmk, hkn, hsk⟩
    exact (iInf₂_le k ⟨hmk, hsk⟩).trans (ENat.natCast_le_natCast.mpr hkn)

/-- Every crossing index is strictly greater than the starting index `m`. -/
theorem lt_nextCrossing (P : ℕ → ℝ) (s : ℝ) (m : ℕ) : (m : ℕ∞) < nextCrossing P s m := by
  refine lt_of_not_ge fun hle ↦ ?_
  obtain ⟨k, hmk, hkm, _⟩ := (nextCrossing_le_iff P s m m).mp hle
  omega

/-- Strict upper bound characterization of `nextCrossing`. -/
theorem lt_nextCrossing_iff (P : ℕ → ℝ) (s : ℝ) (m n : ℕ) :
    (n : ℕ∞) < nextCrossing P s m ↔ ∀ k, m < k → k ≤ n → P k - P m < s := by
  rw [lt_iff_not_ge, nextCrossing_le_iff]
  push Not
  rfl

/-- Characterization of `nextCrossing P s m = n` as the minimal crossing index above `m`. -/
theorem nextCrossing_eq_coe_iff (P : ℕ → ℝ) (s : ℝ) (m n : ℕ) :
    nextCrossing P s m = (n : ℕ∞) ↔
      m < n ∧ s ≤ P n - P m ∧ ∀ k, m < k → k < n → P k - P m < s := by
  constructor
  · intro heq
    obtain ⟨k, hmk, hkn, hsk⟩ := (nextCrossing_le_iff P s m n).mp heq.le
    have hkeq : k = n := by
      by_contra hne
      have hle := (nextCrossing_le_iff P s m k).mpr ⟨k, hmk, le_rfl, hsk⟩
      rw [heq, ENat.natCast_le_natCast] at hle
      omega
    subst hkeq
    refine ⟨hmk, hsk, fun j hmj hjn ↦ by_contra fun hnot ↦ ?_⟩
    push Not at hnot
    have hle := (nextCrossing_le_iff P s m j).mpr ⟨j, hmj, le_rfl, hnot⟩
    rw [heq, ENat.natCast_le_natCast] at hle
    omega
  · rintro ⟨hmn, hsn, hmin⟩
    refine le_antisymm ((nextCrossing_le_iff P s m n).mpr ⟨n, hmn, le_rfl, hsn⟩)
      (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    rw [← hr, ENat.natCast_lt_natCast] at hlt
    have hle : nextCrossing P s m ≤ ((n - 1 : ℕ) : ℕ∞) := by
      rw [← hr, ENat.natCast_le_natCast]; omega
    obtain ⟨k, hmk, hkn1, hsk⟩ := (nextCrossing_le_iff P s m (n - 1)).mp hle
    exact absurd hsk (not_le_of_gt (hmin k hmk (by omega)))

/-- Sequential crossing times `\tau_k(s)` with `\tau_0(s) = 0` and `\tau_{k+1}(s)` equal to the
first crossing after `\tau_k(s)` (or `⊤` once unreached). -/
noncomputable def crossingTime (P : ℕ → ℝ) (s : ℝ) : ℕ → ℕ∞
  | 0 => 0
  | k + 1 => ENat.recTopCoe ⊤ (nextCrossing P s) (crossingTime P s k)

@[simp]
theorem crossingTime_zero (P : ℕ → ℝ) (s : ℝ) : crossingTime P s 0 = 0 :=
  (rfl)

/-- Recursive step for `crossingTime`. -/
theorem crossingTime_succ (P : ℕ → ℝ) (s : ℝ) (k : ℕ) :
    crossingTime P s (k + 1) = ENat.recTopCoe ⊤ (nextCrossing P s) (crossingTime P s k) :=
  (rfl)

@[simp]
theorem crossingTime_one (P : ℕ → ℝ) (s : ℝ) : crossingTime P s 1 = nextCrossing P s 0 :=
  (rfl)

/-- Evaluation of `crossingTime P s (k + 1)` when `crossingTime P s k = m`. -/
theorem crossingTime_succ_of_eq_natCast {P : ℕ → ℝ} {s : ℝ} {k m : ℕ}
    (hk : crossingTime P s k = (m : ℕ∞)) :
    crossingTime P s (k + 1) = nextCrossing P s m := by
  rw [crossingTime_succ, hk]; rfl

/-- `crossingTime P s (k + 1)` is `⊤` whenever `crossingTime P s k` is `⊤`. -/
theorem crossingTime_succ_of_eq_top {P : ℕ → ℝ} {s : ℝ} {k : ℕ}
    (hk : crossingTime P s k = ⊤) : crossingTime P s (k + 1) = ⊤ := by
  rw [crossingTime_succ, hk]; rfl

/-- `crossingTime P s` is monotone in `k`. -/
theorem monotone_crossingTime (P : ℕ → ℝ) (s : ℝ) : Monotone (crossingTime P s) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : crossingTime P s k = ⊤
  · simp [crossingTime_succ_of_eq_top hk]
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hk
    rw [← hm, crossingTime_succ_of_eq_natCast hm.symm]
    exact (lt_nextCrossing P s m).le

/-- Whenever `crossingTime P s k < ⊤`, the next crossing time is strictly larger. -/
theorem crossingTime_lt_crossingTime_succ {P : ℕ → ℝ} {s : ℝ} {k : ℕ}
    (hk : crossingTime P s k < ⊤) : crossingTime P s k < crossingTime P s (k + 1) := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hk.ne
  rw [← hm, crossingTime_succ_of_eq_natCast hm.symm]
  exact lt_nextCrossing P s m

/-- Strict monotonicity of `crossingTime P s` below infinity. -/
theorem strictMono_crossingTime_of_lt_top {P : ℕ → ℝ} {s : ℝ} {j k : ℕ}
    (hjk : j < k) (hj : crossingTime P s j < ⊤) :
    crossingTime P s j < crossingTime P s k :=
  lt_of_lt_of_le (crossingTime_lt_crossingTime_succ hj) (monotone_crossingTime P s hjk)

/-- The `k`-th crossing time is at least `k`. -/
theorem le_crossingTime (P : ℕ → ℝ) (s : ℝ) (k : ℕ) : (k : ℕ∞) ≤ crossingTime P s k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : crossingTime P s k = ⊤
    · simp [crossingTime_succ_of_eq_top hk]
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hk
      rw [← hm, ENat.natCast_le_natCast] at ih
      rw [crossingTime_succ_of_eq_natCast hm.symm]
      by_cases hnc : nextCrossing P s m = ⊤
      · simp [hnc]
      · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hnc
        have hlt := lt_nextCrossing P s m
        rw [← hr, ENat.natCast_lt_natCast] at hlt
        rw [← hr, ENat.natCast_le_natCast]; omega

/-- Monotonicity of reaching `⊤` for `crossingTime`. -/
theorem crossingTime_eq_top_of_le {P : ℕ → ℝ} {s : ℝ} {j k : ℕ}
    (hj : crossingTime P s j = ⊤) (hjk : j ≤ k) : crossingTime P s k = ⊤ :=
  top_le_iff.mp (hj ▸ monotone_crossingTime P s hjk)

/-- Chain characterization of `crossingTime P s k = n`. -/
theorem crossingTime_eq_natCast_iff (P : ℕ → ℝ) (s : ℝ) (k n : ℕ) :
    crossingTime P s k = (n : ℕ∞) ↔
      ∃ c : Fin (k + 1) → ℕ, c 0 = 0 ∧ c (Fin.last k) = n ∧
        ∀ j : Fin k, nextCrossing P s (c j.castSucc) = (c j.succ : ℕ∞) := by
  induction k generalizing n with
  | zero =>
    constructor
    · intro h
      have hn : n = 0 := ENat.natCast_inj.mp h.symm
      exact ⟨fun _ ↦ 0, rfl, hn.symm, fun j ↦ Fin.elim0 j⟩
    · rintro ⟨c, hc0, hclast, _⟩
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [← h0, hc0] at hclast
      simp [← hclast]
  | succ k ih =>
    constructor
    · intro h
      have hne : crossingTime P s k ≠ ⊤ := fun htop ↦ by
        rw [crossingTime_succ_of_eq_top htop] at h; exact ENat.top_ne_natCast n h
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      obtain ⟨c, hc0, hclast, hstep⟩ := (ih m).mp hm.symm
      have hnc : nextCrossing P s m = (n : ℕ∞) :=
        (crossingTime_succ_of_eq_natCast hm.symm).symm.trans h
      refine ⟨Fin.snoc c n, by simpa [Fin.snoc_castSucc] using hc0, by simp, ?_⟩
      refine Fin.lastCases ?_ (fun r ↦ ?_)
      · simpa [Fin.snoc_castSucc, hclast] using hnc
      · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        exact hstep r
    · rintro ⟨c, hc0, hclast, hstep⟩
      have hk : crossingTime P s k = (c (Fin.last k).castSucc : ℕ∞) := by
        refine (ih _).mpr ⟨fun r ↦ c r.castSucc, hc0, rfl, fun j ↦ ?_⟩
        exact (hstep j.castSucc).trans (congrArg (fun t ↦ (c t : ℕ∞)) (Fin.succ_castSucc j))
      rw [crossingTime_succ_of_eq_natCast hk]
      have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
      simpa [hlast, hclast] using hstep (Fin.last k)

/-- The `(k + 1)`-st cycle length `L_{k+1}(s) = \tau_{k+1}(s) - \tau_k(s)` in `ℕ∞`. -/
noncomputable def cycleLength (P : ℕ → ℝ) (s : ℝ) (k : ℕ) : ℕ∞ :=
  if crossingTime P s (k + 1) = ⊤ then ⊤ else crossingTime P s (k + 1) - crossingTime P s k

/-- Definitional unfolding of `cycleLength`. -/
theorem cycleLength_def (P : ℕ → ℝ) (s : ℝ) (k : ℕ) :
    cycleLength P s k =
      if crossingTime P s (k + 1) = ⊤ then ⊤ else crossingTime P s (k + 1) - crossingTime P s k :=
  (rfl)

/-- Every cycle length is at least `1`. -/
theorem one_le_cycleLength (P : ℕ → ℝ) (s : ℝ) (k : ℕ) : 1 ≤ cycleLength P s k := by
  rw [cycleLength_def]
  split_ifs with htop
  · exact le_top
  · have hlt := crossingTime_lt_crossingTime_succ (lt_top_iff_ne_top.mpr fun h ↦
      htop (crossingTime_succ_of_eq_top h))
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (lt_of_lt_of_le hlt le_top).ne
    rw [← hm, ← hn, ENat.natCast_lt_natCast] at hlt
    rw [← hm, ← hn, ← ENat.natCast_sub]
    exact_mod_cast (by omega : 1 ≤ n - m)

/-- The sum of the first `k` cycle lengths equals the `k`-th crossing time. -/
theorem sum_cycleLength_eq_crossingTime (P : ℕ → ℝ) (s : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, cycleLength P s j = crossingTime P s k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, cycleLength_def]
    split_ifs with htop
    · rw [htop, add_top]
    · have hle := monotone_crossingTime P s (Nat.le_succ k)
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top htop hle)
      rw [← hm, ← hn] at hle ⊢
      rw [← ENat.natCast_sub, ← ENat.natCast_add, ENat.natCast_inj]
      rw [ENat.natCast_le_natCast] at hle; omega

/-! ### Complete cycles and the reset-to-zero walk -/

/-- Number of complete cycles `K_N(s) = \max \{k \ge 0 : \tau_k(s) \le N\}` up to step `N`. -/
noncomputable def completeCycles (P : ℕ → ℝ) (s : ℝ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter fun k ↦ crossingTime P s k ≤ (N : ℕ∞)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), by simp⟩⟩

/-- Definitional unfolding of `completeCycles`. -/
theorem completeCycles_def (P : ℕ → ℝ) (s : ℝ) (N : ℕ) :
    completeCycles P s N =
      @Finset.max' ℕ _ ((Finset.range (N + 1)).filter fun k ↦ crossingTime P s k ≤ (N : ℕ∞))
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), by simp⟩⟩ :=
  (rfl)

/-- `completeCycles P s N` never exceeds `N`. -/
theorem completeCycles_le (P : ℕ → ℝ) (s : ℝ) (N : ℕ) : completeCycles P s N ≤ N := by
  classical
  have hmem := Finset.max'_mem
    ((Finset.range (N + 1)).filter fun k ↦ crossingTime P s k ≤ (N : ℕ∞))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), by simp⟩⟩
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)

@[simp]
theorem completeCycles_zero (P : ℕ → ℝ) (s : ℝ) : completeCycles P s 0 = 0 :=
  Nat.le_zero.mp (completeCycles_le P s 0)

/-- The `completeCycles P s N`-th crossing time is at most `N`. -/
theorem crossingTime_completeCycles_le (P : ℕ → ℝ) (s : ℝ) (N : ℕ) :
    crossingTime P s (completeCycles P s N) ≤ (N : ℕ∞) := by
  classical
  have hmem := Finset.max'_mem
    ((Finset.range (N + 1)).filter fun k ↦ crossingTime P s k ≤ (N : ℕ∞))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), by simp⟩⟩
  exact (Finset.mem_filter.mp hmem).2

/-- At least `k` cycles complete by step `N` iff `\tau_k(s) \le N`. -/
theorem le_completeCycles_iff (P : ℕ → ℝ) (s : ℝ) (k N : ℕ) :
    k ≤ completeCycles P s N ↔ crossingTime P s k ≤ (N : ℕ∞) := by
  classical
  refine ⟨fun hk ↦ (monotone_crossingTime P s hk).trans (crossingTime_completeCycles_le P s N),
    fun hk ↦ ?_⟩
  have hkN : k ≤ N := ENat.natCast_le_natCast.mp ((le_crossingTime P s k).trans hk)
  exact Finset.le_max' _ k
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkN), hk⟩)

/-- The next crossing time after `completeCycles P s N` is strictly greater than `N`. -/
theorem lt_crossingTime_completeCycles_succ (P : ℕ → ℝ) (s : ℝ) (N : ℕ) :
    (N : ℕ∞) < crossingTime P s (completeCycles P s N + 1) :=
  lt_of_not_ge fun hle ↦ by
    have := (le_completeCycles_iff P s (completeCycles P s N + 1) N).mpr hle; omega

/-- Characterization of `completeCycles P s N = k` by bracketing `N` between crossing times. -/
theorem completeCycles_eq_iff (P : ℕ → ℝ) (s : ℝ) (N k : ℕ) :
    completeCycles P s N = k ↔
      crossingTime P s k ≤ (N : ℕ∞) ∧ (N : ℕ∞) < crossingTime P s (k + 1) := by
  refine ⟨fun h ↦ h ▸ ⟨crossingTime_completeCycles_le P s N,
    lt_crossingTime_completeCycles_succ P s N⟩, fun ⟨hk1, hk2⟩ ↦ le_antisymm ?_
    ((le_completeCycles_iff P s k N).mpr hk1)⟩
  refine Nat.lt_succ_iff.mp (lt_of_not_ge fun hnot ↦ ?_)
  exact hk2.not_ge ((le_completeCycles_iff P s (k + 1) N).mp hnot)

/-- Most recent reset time `\Gamma_i^s = \max \{\tau_k(s) : \tau_k(s) \le i\}`. -/
noncomputable def lastResetTime (P : ℕ → ℝ) (s : ℝ) (i : ℕ) : ℕ :=
  (crossingTime P s (completeCycles P s i)).toNat

/-- Definitional unfolding of `lastResetTime`. -/
theorem lastResetTime_def (P : ℕ → ℝ) (s : ℝ) (i : ℕ) :
    lastResetTime P s i = (crossingTime P s (completeCycles P s i)).toNat :=
  (rfl)

/-- Casting `lastResetTime P s i` to `ℕ∞` recovers `crossingTime P s (completeCycles P s i)`. -/
theorem natCast_lastResetTime (P : ℕ → ℝ) (s : ℝ) (i : ℕ) :
    (lastResetTime P s i : ℕ∞) = crossingTime P s (completeCycles P s i) :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top i)
    (crossingTime_completeCycles_le P s i))

/-- `lastResetTime P s i` is at most `i`. -/
theorem lastResetTime_le (P : ℕ → ℝ) (s : ℝ) (i : ℕ) : lastResetTime P s i ≤ i :=
  ENat.natCast_le_natCast.mp
    ((natCast_lastResetTime P s i).symm ▸ crossingTime_completeCycles_le P s i)

@[simp]
theorem lastResetTime_zero (P : ℕ → ℝ) (s : ℝ) : lastResetTime P s 0 = 0 :=
  Nat.le_zero.mp (lastResetTime_le P s 0)

/-- One-step update law for `lastResetTime`. -/
theorem lastResetTime_succ (P : ℕ → ℝ) (s : ℝ) (i : ℕ) :
    lastResetTime P s (i + 1) =
      if s ≤ P (i + 1) - P (lastResetTime P s i) then i + 1 else lastResetTime P s i := by
  set k := completeCycles P s i
  set g := lastResetTime P s i
  have hk_le := crossingTime_completeCycles_le P s i
  have hgt := lt_crossingTime_completeCycles_succ P s i
  have hsucc : crossingTime P s (k + 1) = nextCrossing P s g :=
    crossingTime_succ_of_eq_natCast (natCast_lastResetTime P s i).symm
  split_ifs with hcross
  · have hle_nc : nextCrossing P s g ≤ ((i + 1 : ℕ) : ℕ∞) :=
      (nextCrossing_le_iff P s g (i + 1)).mpr
        ⟨i + 1, Nat.lt_succ_of_le (lastResetTime_le P s i), le_rfl, hcross⟩
    rw [hsucc] at hgt
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_nc)
    have hlt_r : (i : ℕ∞) < (r : ℕ∞) := hr.symm ▸ hgt
    have heq_nc : nextCrossing P s g = ((i + 1 : ℕ) : ℕ∞) :=
      le_antisymm hle_nc (hr ▸ ENat.natCast_le_natCast.mpr (ENat.natCast_lt_natCast.mp hlt_r))
    have hck1 : crossingTime P s (k + 1) = ((i + 1 : ℕ) : ℕ∞) := hsucc.trans heq_nc
    have hc_eq : completeCycles P s (i + 1) = k + 1 :=
      (completeCycles_eq_iff P s (i + 1) (k + 1)).mpr ⟨hck1.le, by
        rw [crossingTime_succ_of_eq_natCast hck1]; exact lt_nextCrossing P s (i + 1)⟩
    simp [lastResetTime_def, hc_eq, hck1]
  · push Not at hcross
    have hlt_nc : ((i + 1 : ℕ) : ℕ∞) < crossingTime P s (k + 1) := by
      rw [hsucc, lt_nextCrossing_iff]
      intro r hgr hri1
      rcases Nat.eq_or_lt_of_le hri1 with rfl | hri
      · exact hcross
      · exact (lt_nextCrossing_iff P s g i).mp (hsucc ▸ hgt) r hgr (Nat.lt_succ_iff.mp hri)
    have hc_eq : completeCycles P s (i + 1) = k :=
      (completeCycles_eq_iff P s (i + 1) k).mpr
        ⟨hk_le.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ i)), hlt_nc⟩
    rw [lastResetTime_def, hc_eq]
    rfl

/-- The reset-to-zero process `X_i^s = P_i - P_{\Gamma_i^s}`. -/
noncomputable def resetWalk (P : ℕ → ℝ) (s : ℝ) (i : ℕ) : ℝ :=
  P i - P (lastResetTime P s i)

/-- Definitional unfolding of `resetWalk`. -/
theorem resetWalk_def (P : ℕ → ℝ) (s : ℝ) (i : ℕ) :
    resetWalk P s i = P i - P (lastResetTime P s i) :=
  (rfl)

@[simp]
theorem resetWalk_zero (P : ℕ → ℝ) (s : ℝ) : resetWalk P s 0 = 0 := by
  simp [resetWalk_def]

/-- Recursive threshold-resetting walk driven by increments `T : ℕ → ℝ`. -/
noncomputable def resetWalkRec (T : ℕ → ℝ) (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => if resetWalkRec T s i + T i < s then resetWalkRec T s i + T i else 0

@[simp]
theorem resetWalkRec_zero (T : ℕ → ℝ) (s : ℝ) : resetWalkRec T s 0 = 0 :=
  (rfl)

@[simp]
theorem resetWalkRec_succ (T : ℕ → ℝ) (s : ℝ) (i : ℕ) :
    resetWalkRec T s (i + 1) =
      if resetWalkRec T s i + T i < s then resetWalkRec T s i + T i else 0 :=
  (rfl)

/-- Equivalence between `resetWalk (walkPos T) s` and `resetWalkRec T s` for all `s : ℝ`. -/
theorem resetWalk_walkPos_eq_resetWalkRec (T : ℕ → ℝ) (s : ℝ) (i : ℕ) :
    resetWalk (walkPos T) s i = resetWalkRec T s i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [resetWalk_def, lastResetTime_succ, resetWalkRec_succ, ← ih, resetWalk_def]
    have hdiff : walkPos T (i + 1) - walkPos T (lastResetTime (walkPos T) s i) =
        (walkPos T i - walkPos T (lastResetTime (walkPos T) s i)) + T i := by
      rw [walkPos_succ]; ring
    by_cases h : s ≤ walkPos T (i + 1) - walkPos T (lastResetTime (walkPos T) s i)
    · have h1 : s ≤ walkPos T i + T i - walkPos T (lastResetTime (walkPos T) s i) := by
        simpa [walkPos_succ] using h
      have h2 : ¬ (walkPos T i - walkPos T (lastResetTime (walkPos T) s i) + T i < s) := by
        linarith
      simp [h1, h2, walkPos_succ]
    · have h1 : ¬ (s ≤ walkPos T i + T i - walkPos T (lastResetTime (walkPos T) s i)) := by
        simpa [walkPos_succ] using h
      simp [h1, walkPos_succ, sub_add_eq_add_sub]

/-- For nonnegative increments and positive threshold `s`, `resetWalkRec` stays in `[0, s)`. -/
theorem resetWalkRec_mem_Ico {T : ℕ → ℝ} {s : ℝ} (hT : ∀ j, 0 ≤ T j) (hs : 0 < s) (i : ℕ) :
    resetWalkRec T s i ∈ Set.Ico 0 s := by
  induction i with
  | zero => simp [hs]
  | succ i ih =>
    rw [resetWalkRec_succ]
    split_ifs with h
    · exact ⟨by linarith [ih.1, hT i], h⟩
    · exact ⟨le_rfl, hs⟩

/-- For nonnegative increments and positive threshold `s`, `resetWalkRec` stays in `[0, s]`. -/
theorem resetWalkRec_mem_Icc {T : ℕ → ℝ} {s : ℝ} (hT : ∀ j, 0 ≤ T j) (hs : 0 < s) (i : ℕ) :
    resetWalkRec T s i ∈ Set.Icc 0 s :=
  Set.Ico_subset_Icc_self (resetWalkRec_mem_Ico hT hs i)

/-! ### Key equivalence -/

/-- The max-min spacing `S^*` is at least `s` iff `\tau_M(s) \le N`. -/
theorem maxMinSpacing_ge_iff_crossingTime_le {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {P : ℕ → ℝ} (hP : Monotone P) (s : ℝ) :
    s ≤ maxMinSpacing M N P ↔ crossingTime P s M ≤ (N : ℕ∞) := by
  rw [le_maxMinSpacing_iff hM hMN P s]
  constructor
  · rintro ⟨i, hi, hgap⟩
    have hi' := mem_admissibleSelections.mp hi
    have hind : ∀ k : ℕ, (hk : k ≤ M) →
        crossingTime P s k ≤ (i ⟨k, Nat.lt_succ_of_le hk⟩ : ℕ∞) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk1
        have hprev := ih (Nat.le_of_succ_le hk1)
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
          (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hprev)
        rw [← hm, ENat.natCast_le_natCast] at hprev
        rw [crossingTime_succ_of_eq_natCast hm.symm]
        let j : Fin M := ⟨k, hk1⟩
        have hstrict := isAdmissibleSelection_strictMono hi' (Fin.castSucc_lt_succ (i := j))
        have hPm : P m ≤ P (i j.castSucc) := hP hprev
        exact (nextCrossing_le_iff P s m (i j.succ)).mpr
          ⟨i j.succ, lt_of_le_of_lt hprev hstrict, le_rfl, by linarith [hgap j]⟩
    have hlast : i ⟨M, Nat.lt_succ_self M⟩ = N := isAdmissibleSelection_last_eq hi'
    simpa [hlast] using hind M le_rfl
  · intro htau
    have hfin : ∀ k ≤ M, crossingTime P s k ≠ ⊤ := fun k hk ↦
      ne_top_of_le_ne_top (ENat.natCast_ne_top N) ((monotone_crossingTime P s hk).trans htau)
    have hnat : ∀ k ≤ M, (crossingTime P s k).toNat ≤ N := fun k hk ↦
      ENat.toNat_le_of_le_natCast ((monotone_crossingTime P s hk).trans htau)
    let i : Fin (M + 1) → ℕ := fun k ↦ if k.1 = M then N else (crossingTime P s k.1).toNat
    have hi0 : i 0 = 0 := by simp [i, Nat.ne_of_lt hM]
    have histrict : StrictMono i := by
      intro a b hab
      rw [Fin.lt_def] at hab
      have ha_lt : a.1 < M := Nat.lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.2)
      have hb_le : b.1 ≤ M := Nat.lt_succ_iff.mp b.2
      dsimp only [i]
      simp only [ha_lt.ne, ↓reduceIte]
      have hlt := strictMono_crossingTime_of_lt_top hab (lt_top_iff_ne_top.mpr (hfin a.1 ha_lt.le))
      split_ifs with hbM
      · have hltN := lt_of_lt_of_le (hbM ▸ hlt) htau
        rw [← ENat.natCast_toNat (hfin a.1 ha_lt.le), ENat.natCast_lt_natCast] at hltN
        exact hltN
      · rw [← ENat.natCast_toNat (hfin a.1 ha_lt.le), ← ENat.natCast_toNat (hfin b.1 hb_le),
          ENat.natCast_lt_natCast] at hlt
        exact hlt
    refine ⟨i, mem_admissibleSelections.mpr
      ((isAdmissibleSelection_def M N i).mpr ⟨hi0, histrict, by simp [i]⟩), fun j ↦ ?_⟩
    have hj_lt : j.1 < M := j.2
    have hjm : crossingTime P s j.1 = ((crossingTime P s j.1).toNat : ℕ∞) :=
      (ENat.natCast_toNat (hfin j.1 hj_lt.le)).symm
    have hjm1 : crossingTime P s (j.1 + 1) = ((crossingTime P s (j.1 + 1)).toNat : ℕ∞) :=
      (ENat.natCast_toNat (hfin (j.1 + 1) hj_lt)).symm
    have hs_step := ((nextCrossing_eq_coe_iff P s _ _).mp
      ((crossingTime_succ_of_eq_natCast hjm).symm.trans hjm1)).2.1
    rw [show i j.castSucc = (crossingTime P s j.1).toNat by simp [i, hj_lt.ne]]
    by_cases hj1 : j.1 + 1 = M
    · have hPN : P (crossingTime P s (j.1 + 1)).toNat ≤ P N := hP (hnat (j.1 + 1) hj_lt)
      simpa [i, hj1] using le_trans hs_step (by linarith)
    · simpa [i, hj1] using hs_step

/-- The max-min spacing `S^*` is at least `s` iff `M \le K_N(s)`. -/
theorem maxMinSpacing_ge_iff_le_completeCycles {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {P : ℕ → ℝ} (hP : Monotone P) (s : ℝ) :
    s ≤ maxMinSpacing M N P ↔ M ≤ completeCycles P s N :=
  (maxMinSpacing_ge_iff_crossingTime_le hM hMN hP s).trans (le_completeCycles_iff P s M N).symm

/-! ### Measurability of the reset walk and crossing times -/

private theorem measurable_comp_nat {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {g : Ω → ℕ} (hg : Measurable g) {f : ℕ → Ω → α} (hf : ∀ n, Measurable (f n)) :
    Measurable fun ω ↦ f (g ω) ω := by
  intro A hA
  have hpre : (fun ω ↦ f (g ω) ω) ⁻¹' A = ⋃ n : ℕ, (g ⁻¹' {n} ∩ f n ⁻¹' A) := by
    ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hg (measurableSet_singleton n)).inter (hf n hA)

@[fun_prop]
theorem measurable_nextCrossing {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Ω → ℝ}
    (hP : ∀ n, Measurable (P n)) (s : ℝ) (m : ℕ) :
    Measurable (fun ω ↦ nextCrossing (fun k ↦ P k ω) s m) := by
  have hnat (n : ℕ) :
      MeasurableSet ((fun ω ↦ nextCrossing (fun k ↦ P k ω) s m) ⁻¹' {(n : ℕ∞)}) := by
    by_cases hmn : m < n
    · have heq : (fun ω ↦ nextCrossing (fun k ↦ P k ω) s m) ⁻¹' {(n : ℕ∞)} =
          {ω | s ≤ P n ω - P m ω} ∩ ⋂ k ∈ Finset.Ioo m n, {ω | P k ω - P m ω < s} := by
        ext ω; simp [nextCrossing_eq_coe_iff, hmn]
      rw [heq]
      exact (measurableSet_le measurable_const ((hP n).sub (hP m))).inter
        (Finset.measurableSet_biInter _ fun k _ ↦
          measurableSet_lt ((hP k).sub (hP m)) measurable_const)
    · have heq : (fun ω ↦ nextCrossing (fun k ↦ P k ω) s m) ⁻¹' {(n : ℕ∞)} = ∅ := by
        ext ω; simp [nextCrossing_eq_coe_iff, hmn]
      rw [heq]; exact MeasurableSet.empty
  refine measurable_to_countable' fun a ↦ ?_
  by_cases ha : a = ⊤
  · subst ha
    have heq : (fun ω ↦ nextCrossing (fun k ↦ P k ω) s m) ⁻¹' {⊤} =
        (⋃ n : ℕ, (fun ω ↦ nextCrossing (fun k ↦ P k ω) s m) ⁻¹' {(n : ℕ∞)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        not_exists]
      exact ⟨fun htop n ↦ by simp [htop], fun h ↦ by_contra fun hne ↦ by
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne; exact h n hn.symm⟩
    rw [heq]; exact (MeasurableSet.iUnion hnat).compl
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp ha; exact hnat n

@[fun_prop]
theorem measurable_crossingTime {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Ω → ℝ}
    (hP : ∀ n, Measurable (P n)) (s : ℝ) (k : ℕ) :
    Measurable (fun ω ↦ crossingTime (fun n ↦ P n ω) s k) := by
  induction k with
  | zero => simp only [crossingTime_zero]; exact measurable_const
  | succ k ih =>
    classical
    refine measurable_to_countable' fun a ↦ ?_
    have heq : (fun ω ↦ crossingTime (fun n ↦ P n ω) s (k + 1)) ⁻¹' {a} =
        ((fun ω ↦ crossingTime (fun n ↦ P n ω) s k) ⁻¹' {⊤} ∩
          if a = ⊤ then Set.univ else ∅) ∪
        ⋃ m : ℕ, ((fun ω ↦ crossingTime (fun n ↦ P n ω) s k) ⁻¹' {(m : ℕ∞)} ∩
          (fun ω ↦ nextCrossing (fun n ↦ P n ω) s m) ⁻¹' {a}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
        Set.mem_iUnion]
      by_cases hck : crossingTime (fun n ↦ P n ω) s k = ⊤
      · rw [crossingTime_succ_of_eq_top hck]
        by_cases ha : a = ⊤ <;> simp [hck, ha, eq_comm]
      · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hck
        rw [crossingTime_succ_of_eq_natCast hm.symm]
        simp [hm.symm]
    rw [heq]
    refine ((ih (measurableSet_singleton ⊤)).inter (by split_ifs <;> simp)).union ?_
    exact MeasurableSet.iUnion fun m ↦ (ih (measurableSet_singleton (m : ℕ∞))).inter
      (measurable_nextCrossing hP s m (measurableSet_singleton a))

@[fun_prop]
theorem measurable_cycleLength {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Ω → ℝ}
    (hP : ∀ n, Measurable (P n)) (s : ℝ) (k : ℕ) :
    Measurable (fun ω ↦ cycleLength (fun n ↦ P n ω) s k) := by
  have hcomp : (fun ω ↦ cycleLength (fun n ↦ P n ω) s k) =
      (fun p : ℕ∞ × ℕ∞ ↦ if p.2 = ⊤ then ⊤ else p.2 - p.1) ∘
        fun ω ↦ (crossingTime (fun n ↦ P n ω) s k, crossingTime (fun n ↦ P n ω) s (k + 1)) :=
    rfl
  rw [hcomp]
  exact (measurable_of_countable _).comp
    ((measurable_crossingTime hP s k).prodMk (measurable_crossingTime hP s (k + 1)))

@[fun_prop]
theorem measurable_completeCycles {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Ω → ℝ}
    (hP : ∀ n, Measurable (P n)) (s : ℝ) (N : ℕ) :
    Measurable (fun ω ↦ completeCycles (fun n ↦ P n ω) s N) := by
  have hm_le (j : ℕ) : MeasurableSet {ω | crossingTime (fun n ↦ P n ω) s j ≤ (N : ℕ∞)} := by
    have heq : {ω | crossingTime (fun n ↦ P n ω) s j ≤ (N : ℕ∞)} =
        ⋃ r ∈ Finset.range (N + 1), {ω | crossingTime (fun n ↦ P n ω) s j = (r : ℕ∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
      refine ⟨fun hle ↦ ?_,
        fun ⟨r, hr, he⟩ ↦ he ▸ ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp hr)⟩
      obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top N) hle)
      exact ⟨r, Nat.lt_succ_of_le (ENat.natCast_le_natCast.mp (hr ▸ hle)), hr.symm⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun r _ ↦
      measurable_crossingTime hP s j (measurableSet_singleton (r : ℕ∞))
  refine measurable_to_countable' fun k ↦ ?_
  have heq : (fun ω ↦ completeCycles (fun n ↦ P n ω) s N) ⁻¹' {k} =
      {ω | crossingTime (fun n ↦ P n ω) s k ≤ (N : ℕ∞)} ∩
        {ω | crossingTime (fun n ↦ P n ω) s (k + 1) ≤ (N : ℕ∞)}ᶜ := by
    ext ω; simp [completeCycles_eq_iff]
  rw [heq]
  exact (hm_le k).inter (hm_le (k + 1)).compl

@[fun_prop]
theorem measurable_lastResetTime {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Ω → ℝ}
    (hP : ∀ n, Measurable (P n)) (s : ℝ) (i : ℕ) :
    Measurable (fun ω ↦ lastResetTime (fun n ↦ P n ω) s i) := by
  simp_rw [lastResetTime_def]
  exact measurable_comp_nat (measurable_completeCycles hP s i) fun k ↦
    (measurable_of_countable ENat.toNat).comp (measurable_crossingTime hP s k)

@[fun_prop]
theorem measurable_resetWalk {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Ω → ℝ}
    (hP : ∀ n, Measurable (P n)) (s : ℝ) (i : ℕ) :
    Measurable (fun ω ↦ resetWalk (fun n ↦ P n ω) s i) := by
  simp_rw [resetWalk_def]
  exact (hP i).sub (measurable_comp_nat (measurable_lastResetTime hP s i) hP)

@[fun_prop]
theorem measurable_resetWalkRec {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (s : ℝ) (i : ℕ) :
    Measurable (fun ω ↦ resetWalkRec (fun j ↦ T j ω) s i) := by
  induction i with
  | zero => simp only [resetWalkRec_zero]; exact measurable_const
  | succ i ih =>
    simp only [resetWalkRec_succ]
    exact Measurable.ite (measurableSet_lt (ih.add (hT i)) measurable_const)
      (ih.add (hT i)) measurable_const

/-! ### Markov property of the threshold-resetting walk -/

/-- One-step transition kernel of the threshold-resetting walk with threshold `s` and increment
law `ν`: from state `x`, it moves to `x + T` if `x + T < s` and resets to `0` otherwise. -/
noncomputable def resetStepKernel (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : ℝ) :
    Kernel ℝ ℝ where
  toFun x := ν.map fun t ↦ if x + t < s then x + t else 0
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    let f : ℝ × ℝ → ℝ := fun p ↦ if p.1 + p.2 < s then p.1 + p.2 else 0
    have hf : Measurable f :=
      Measurable.ite (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
        (measurable_fst.add measurable_snd) measurable_const
    have heq : (fun x ↦ (ν.map fun t ↦ f (x, t)) A) =
        fun x ↦ ∫⁻ t, (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ∘ f) (x, t) ∂ν := by
      funext x
      have hfx : Measurable fun t ↦ f (x, t) := hf.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_indicator_one hA, lintegral_map (measurable_one.indicator hA) hfx]
      rfl
    rw [heq]
    exact Measurable.lintegral_prod_right' ((measurable_one.indicator hA).comp hf)

@[simp]
theorem resetStepKernel_apply (ν : Measure ℝ) [IsProbabilityMeasure ν] (s x : ℝ) :
    resetStepKernel ν s x = ν.map (fun t ↦ if x + t < s then x + t else 0) :=
  (rfl)

/-- `resetStepKernel ν s` is a Markov kernel whenever `ν` is a probability measure. -/
instance isMarkovKernel_resetStepKernel (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : ℝ) :
    IsMarkovKernel (resetStepKernel ν s) := by
  refine ⟨fun x ↦ ?_⟩
  rw [resetStepKernel_apply]
  have hm : Measurable fun t ↦ if x + t < s then x + t else 0 :=
    Measurable.ite (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
      (measurable_const.add measurable_id) measurable_const
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Filtration generated by the first `n` increments `T 0, ..., T (n - 1)`. -/
def incrementFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] (T : ℕ → Ω → ℝ)
    (hT : ∀ n, Measurable (T n)) : MeasureTheory.Filtration ℕ mΩ where
  seq n := MeasurableSpace.comap (fun ω (i : Fin n) ↦ T i ω) inferInstance
  mono' m n hmn := by
    refine Measurable.comap_le ?_
    have hcomp : (fun ω (i : Fin m) ↦ T i ω) =
        (fun w (i : Fin m) ↦ w (Fin.castLE hmn i)) ∘ fun ω (i : Fin n) ↦ T i ω := rfl
    rw [hcomp]
    exact (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castLE hmn i)).comp
      (comap_measurable _)
  le' n := (measurable_pi_iff.mpr fun (i : Fin n) ↦ hT i.1).comap_le

/-- Evaluating `incrementFiltration` at step `n`. -/
theorem incrementFiltration_apply {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ)
    (hT : ∀ n, Measurable (T n)) (n : ℕ) :
    incrementFiltration T hT n =
      MeasurableSpace.comap (fun ω (i : Fin n) ↦ T i ω) inferInstance :=
  (rfl)

private theorem adapted_resetWalkRec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {T : ℕ → Ω → ℝ} {ℱ : MeasureTheory.Filtration ℕ mΩ}
    (hℱ : ∀ n, ℱ n = MeasurableSpace.comap (fun ω (i : Fin n) ↦ T i ω) inferInstance)
    (s : ℝ) : Adapted ℱ (fun n ω ↦ resetWalkRec (fun j ↦ T j ω) s n) := by
  intro n
  induction n with
  | zero => simp only [resetWalkRec_zero]; exact measurable_const
  | succ n ih =>
    have ih' : Measurable[ℱ (n + 1)] (fun ω ↦ resetWalkRec (fun j ↦ T j ω) s n) :=
      ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl
    have hTn : Measurable[ℱ (n + 1)] (T n) := by
      rw [hℱ (n + 1)]
      have hcomp : T n = (fun w : Fin (n + 1) → ℝ ↦ w (Fin.last n)) ∘
          fun ω (i : Fin (n + 1)) ↦ T i ω := by funext ω; simp
      rw [hcomp]
      exact (measurable_pi_apply (Fin.last n)).comp (comap_measurable _)
    simp only [resetWalkRec_succ]
    exact Measurable.ite (measurableSet_lt (ih'.add hTn) measurable_const)
      (ih'.add hTn) measurable_const

/-- `resetWalkRec` is a homogeneous Markov chain with kernel `resetStepKernel ν s` relative to
the increment filtration. -/
theorem isMarkovChain_resetWalkRec {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : P.map (T 0) = ν) (s : ℝ) {ℱ : MeasureTheory.Filtration ℕ mΩ}
    (hℱ : ∀ n, ℱ n = MeasurableSpace.comap (fun ω (i : Fin n) ↦ T i ω) inferInstance) :
    TauCeti.Probability.IsMarkovChain ℱ (fun n ω ↦ resetWalkRec (fun j ↦ T j ω) s n)
      (resetStepKernel ν s) P := by
  have := hindep.isProbabilityMeasure
  have hadapt := adapted_resetWalkRec hℱ s
  refine ⟨hadapt, fun n f hf ⟨C, hC⟩ ↦ ?_⟩
  let g : ℝ × ℝ → ℝ := fun p ↦ f (if p.1 + p.2 < s then p.1 + p.2 else 0)
  have hg : StronglyMeasurable g :=
    (hf.comp (Measurable.ite (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
      (measurable_fst.add measurable_snd) measurable_const)).stronglyMeasurable
  have hint : Integrable (fun ω ↦ g (resetWalkRec (fun j ↦ T j ω) s n, T n ω)) P :=
    ⟨(hg.measurable.comp ((hadapt.measurable).prodMk (hT n))).aestronglyMeasurable,
      .of_bounded (Eventually.of_forall fun ω ↦ hC _)⟩
  have hind : Indep (MeasurableSpace.comap (T n) inferInstance) (ℱ n) P := by
    rw [hℱ n]; exact (hindep.indepFun_prefix hT n).symm
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le n) (hadapt n) (hT n) hind hg hint
  have hmap : P.map (T n) = ν := (hid n).map_eq.trans hν
  have hint_eq (x : ℝ) : (∫ t, g (x, t) ∂(P.map (T n))) =
      ∫ y, f y ∂(resetStepKernel ν s x) := by
    rw [hmap, resetStepKernel_apply]
    have hm : Measurable fun t ↦ if x + t < s then x + t else 0 :=
      Measurable.ite (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
        (measurable_const.add measurable_id) measurable_const
    exact (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm
  simpa only [resetWalkRec_succ, g, hint_eq] using hce

/-- `resetWalk (walkPos T) s` is a homogeneous Markov chain with kernel `resetStepKernel ν s`
relative to the increment filtration. -/
theorem isMarkovChain_resetWalk {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : P.map (T 0) = ν) (s : ℝ) {ℱ : MeasureTheory.Filtration ℕ mΩ}
    (hℱ : ∀ n, ℱ n = MeasurableSpace.comap (fun ω (i : Fin n) ↦ T i ω) inferInstance) :
    TauCeti.Probability.IsMarkovChain ℱ (fun n ω ↦ resetWalk (walkPos (fun j ↦ T j ω)) s n)
      (resetStepKernel ν s) P := by
  simpa only [resetWalk_walkPos_eq_resetWalkRec] using
    isMarkovChain_resetWalkRec hT hindep hid hν s hℱ

/-! ### Non-explosion and i.i.d. renewal cycles -/

/-- Natural-valued `(k + 1)`-st cycle length `(cycleLength P s k).toNat`. -/
noncomputable def cycleLengthNat (P : ℕ → ℝ) (s : ℝ) (k : ℕ) : ℕ :=
  (cycleLength P s k).toNat

/-- Definitional unfolding of `cycleLengthNat`. -/
theorem cycleLengthNat_def (P : ℕ → ℝ) (s : ℝ) (k : ℕ) :
    cycleLengthNat P s k = (cycleLength P s k).toNat :=
  (rfl)

/-- Natural-valued first-passage time `(crossingTime P s 1).toNat`. -/
noncomputable def firstPassageNat (P : ℕ → ℝ) (s : ℝ) : ℕ :=
  (crossingTime P s 1).toNat

/-- Definitional unfolding of `firstPassageNat`. -/
theorem firstPassageNat_def (P : ℕ → ℝ) (s : ℝ) :
    firstPassageNat P s = (crossingTime P s 1).toNat :=
  (rfl)

/-- The zeroth cycle length equals the first-passage time. -/
theorem cycleLengthNat_zero (P : ℕ → ℝ) (s : ℝ) :
    cycleLengthNat P s 0 = firstPassageNat P s := by
  rw [cycleLengthNat_def, firstPassageNat_def, cycleLength_def]
  split_ifs with htop <;> simp [htop]

/-- Natural-valued `k`-th crossing time `(crossingTime P s k).toNat`. -/
noncomputable def crossingTimeNat (P : ℕ → ℝ) (s : ℝ) (k : ℕ) : ℕ :=
  (crossingTime P s k).toNat

/-- Definitional unfolding of `crossingTimeNat`. -/
theorem crossingTimeNat_def (P : ℕ → ℝ) (s : ℝ) (k : ℕ) :
    crossingTimeNat P s k = (crossingTime P s k).toNat :=
  (rfl)

@[fun_prop]
theorem measurable_cycleLengthNat {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Ω → ℝ}
    (hP : ∀ n, Measurable (P n)) (s : ℝ) (k : ℕ) :
    Measurable (fun ω ↦ cycleLengthNat (fun n ↦ P n ω) s k) := by
  simp_rw [cycleLengthNat_def]
  exact (measurable_of_countable ENat.toNat).comp (measurable_cycleLength hP s k)

@[fun_prop]
theorem measurable_firstPassageNat {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Ω → ℝ}
    (hP : ∀ n, Measurable (P n)) (s : ℝ) :
    Measurable (fun ω ↦ firstPassageNat (fun n ↦ P n ω) s) := by
  simp_rw [firstPassageNat_def]
  exact (measurable_of_countable ENat.toNat).comp (measurable_crossingTime hP s 1)

@[fun_prop]
theorem measurable_crossingTimeNat {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Ω → ℝ}
    (hP : ∀ n, Measurable (P n)) (s : ℝ) (k : ℕ) :
    Measurable (fun ω ↦ crossingTimeNat (fun n ↦ P n ω) s k) := by
  simp_rw [crossingTimeNat_def]
  exact (measurable_of_countable ENat.toNat).comp (measurable_crossingTime hP s k)

/-- When `crossingTime P s k ≠ ⊤`, `crossingTimeNat P s k` is the sum of the first `k`
natural cycle lengths. -/
theorem crossingTimeNat_eq_sum_cycleLengthNat {P : ℕ → ℝ} {s : ℝ} {k : ℕ}
    (hk : crossingTime P s k ≠ ⊤) :
    crossingTimeNat P s k = ∑ j ∈ Finset.range k, cycleLengthNat P s j := by
  rw [← ENat.natCast_inj, crossingTimeNat_def, ENat.natCast_toNat hk,
    ← sum_cycleLength_eq_crossingTime P s k, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hct : crossingTime P s (j + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top hk (monotone_crossingTime P s (Finset.mem_range.mp hj))
  have hcl : cycleLength P s j ≠ ⊤ := by
    simp only [cycleLength_def, hct, ↓reduceIte]
    exact ENat.sub_ne_top_iff.mpr (Or.inl hct)
  rw [cycleLengthNat_def, ENat.natCast_toNat hcl]

/-- Shifted i.i.d. increments preserve the infinite product law of the sequence. -/
theorem hasLaw_shift_increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (m : ℕ) :
    HasLaw (fun ω j ↦ T (m + j) ω) (Measure.infinitePi fun _ : ℕ ↦ P.map (T 0)) P := by
  have := hindep.isProbabilityMeasure
  refine ⟨(measurable_pi_iff.mpr fun j ↦ hT (m + j)).aemeasurable, ?_⟩
  rw [(hindep.precomp (add_right_injective m)).map_fun_eq_infinitePi_map (fun j ↦ hT (m + j))]
  congr 1; funext j; exact (hid (m + j)).map_eq

/-- The shifted walk `(walkPos (fun j ↦ T (m + j) ω))` has the same law as `(walkPos T)`. -/
theorem hasLaw_walkPos_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (m : ℕ) :
    IdentDistrib (fun ω n ↦ walkPos (fun j ↦ T (m + j) ω) n)
      (fun ω n ↦ walkPos (fun j ↦ T j ω) n) P P := by
  let W : (ℕ → ℝ) → ℕ → ℝ := fun w n ↦ walkPos w n
  have hW : Measurable W :=
    measurable_pi_iff.mpr fun n ↦ measurable_walkPos (fun j ↦ measurable_pi_apply j) n
  have h1 := (hasLaw_shift_increments hT hindep hid m).map_eq
  have h2 : P.map (fun ω j ↦ T j ω) = Measure.infinitePi fun _ : ℕ ↦ P.map (T 0) := by
    simpa only [Nat.zero_add] using (hasLaw_shift_increments hT hindep hid 0).map_eq
  refine ⟨(hW.comp (measurable_pi_iff.mpr fun j ↦ hT (m + j))).aemeasurable,
    (hW.comp (measurable_pi_iff.mpr hT)).aemeasurable, ?_⟩
  change P.map (W ∘ fun ω j ↦ T (m + j) ω) = P.map (W ∘ fun ω j ↦ T j ω)
  rw [← Measure.map_map hW (measurable_pi_iff.mpr fun j ↦ hT (m + j)),
    ← Measure.map_map hW (measurable_pi_iff.mpr hT), h1, h2]

/-- Non-explosion of the partial-sum walk for nondegenerate nonnegative i.i.d. increments. -/
theorem ae_tendsto_walkPos_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω) (hzero : P {ω | T 0 ω = 0} < 1) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ walkPos (fun j ↦ T j ω) n) Filter.atTop Filter.atTop := by
  have := hindep.isProbabilityMeasure
  let T' : ℕ → Ω → ℝ≥0 := fun n ω ↦ (T n ω).toNNReal
  have hindep' : iIndepFun T' P :=
    hindep.comp (fun _ ↦ Real.toNNReal) (fun _ ↦ measurable_real_toNNReal)
  have hid' (n : ℕ) : IdentDistrib (T' n) (T' 0) P P := (hid n).comp measurable_real_toNNReal
  have hset0 : ({ω | T' 0 ω = 0} : Set Ω) =ᵐ[P] {ω | T 0 ω = 0} := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [hnn] with ω hω
    change (T 0 ω).toNNReal = 0 ↔ T 0 ω = 0
    rw [Real.toNNReal_eq_zero]
    exact ⟨fun h ↦ le_antisymm h hω, fun h ↦ h.le⟩
  have hzero' : P {ω | T' 0 ω = 0} < 1 := by rwa [measure_congr hset0]
  have hae_nn : ∀ᵐ ω ∂P, ∀ n, 0 ≤ T n ω := by
    refine ae_all_iff.mpr fun n ↦ ?_
    rw [ae_iff]
    have hlt0 : P (T 0 ⁻¹' Set.Iio 0) = 0 := by
      change P {ω | T 0 ω < 0} = 0
      simpa [ae_iff, not_le] using hnn
    have hlt_n : P {ω | T n ω < 0} = 0 := by
      change P (T n ⁻¹' Set.Iio 0) = 0
      exact ((hid n).measure_mem_eq measurableSet_Iio).trans hlt0
    simpa [not_le] using hlt_n
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop hindep' hid' hzero', hae_nn]
    with ω hω hnn_ω
  have heq : (fun n ↦ walkPos (fun j ↦ T j ω) n) =
      fun n ↦ ((TauCeti.Probability.arrival T' n ω : ℝ≥0) : ℝ) := by
    funext n; rw [walkPos_def, TauCeti.Probability.arrival_def, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (Real.coe_toNNReal (T j ω) (hnn_ω j)).symm
  exact heq ▸ NNReal.tendsto_coe_atTop.mpr hω

/-- Almost surely every crossing time `\tau_k(s)` is finite. -/
theorem ae_forall_crossingTime_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω) (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) :
    ∀ᵐ ω ∂P, ∀ k, crossingTime (fun n ↦ walkPos (fun j ↦ T j ω) n) s k ≠ ⊤ := by
  filter_upwards [ae_tendsto_walkPos_atTop hindep hid hnn hzero] with ω hω k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ih
    rw [crossingTime_succ_of_eq_natCast hm.symm]
    obtain ⟨n, hn1, hn2⟩ := ((Filter.tendsto_atTop.mp hω)
      (walkPos (fun j ↦ T j ω) m + s) |>.and (Filter.eventually_gt_atTop m)).exists
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top n)
      ((nextCrossing_le_iff _ s m n).mpr ⟨n, hn2, le_rfl, by linarith⟩)

/-- Almost surely the `k`-th crossing time `\tau_k(s)` is finite. -/
theorem ae_crossingTime_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω) (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) (k : ℕ) :
    ∀ᵐ ω ∂P, crossingTime (fun n ↦ walkPos (fun j ↦ T j ω) n) s k ≠ ⊤ := by
  filter_upwards [ae_forall_crossingTime_ne_top hindep hid hnn hzero s] with ω hω; exact hω k

/-- Almost surely every natural cycle length is at least `1`. -/
theorem ae_cycleLengthNat_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω) (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) (k : ℕ) :
    ∀ᵐ ω ∂P, 1 ≤ cycleLengthNat (walkPos (fun j ↦ T j ω)) s k := by
  filter_upwards [ae_crossingTime_lt_top hindep hid hnn hzero s (k + 1)] with ω hω
  have hne : cycleLength (walkPos (fun j ↦ T j ω)) s k ≠ ⊤ := by
    simp only [cycleLength_def, hω, ↓reduceIte]
    exact ENat.sub_ne_top_iff.mpr (Or.inl hω)
  rw [cycleLengthNat_def, ← ENat.natCast_le_natCast, ENat.natCast_toNat hne]
  exact one_le_cycleLength _ s k

private theorem measurable_blockSigma_walkPos {Ω : Type*} (T : ℕ → Ω → ℝ) {r n : ℕ}
    (hrn : r ≤ n) :
    Measurable[TauCeti.Probability.blockSigma T (Set.Iio n)]
      (fun ω ↦ walkPos (fun j ↦ T j ω) r) := by
  let _ := TauCeti.Probability.blockSigma T (Set.Iio n)
  simp_rw [walkPos_def]
  exact Finset.measurable_sum _ fun j hj ↦ TauCeti.Probability.measurable_blockSigma_of_mem
    (Set.mem_Iio.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hrn))

private theorem measurableSet_blockSigma_nextCrossing_eq {Ω : Type*} (T : ℕ → Ω → ℝ) (s : ℝ)
    (m r : ℕ) :
    MeasurableSet[TauCeti.Probability.blockSigma T (Set.Iio r)]
      {ω | nextCrossing (walkPos (fun j ↦ T j ω)) s m = (r : ℕ∞)} := by
  let _ := TauCeti.Probability.blockSigma T (Set.Iio r)
  by_cases hmr : m < r
  · have heq : {ω | nextCrossing (walkPos (fun j ↦ T j ω)) s m = (r : ℕ∞)} =
        {ω | s ≤ walkPos (fun j ↦ T j ω) r - walkPos (fun j ↦ T j ω) m} ∩
          ⋂ j ∈ Finset.Ioo m r,
            {ω | walkPos (fun j ↦ T j ω) j - walkPos (fun j ↦ T j ω) m < s} := by
      ext ω; simp [nextCrossing_eq_coe_iff, hmr]
    rw [heq]
    refine (measurableSet_le measurable_const ((measurable_blockSigma_walkPos T le_rfl).sub
      (measurable_blockSigma_walkPos T hmr.le))).inter
        (Finset.measurableSet_biInter _ fun j hj ↦ ?_)
    exact measurableSet_lt ((measurable_blockSigma_walkPos T (Finset.mem_Ioo.mp hj).2.le).sub
      (measurable_blockSigma_walkPos T hmr.le)) measurable_const
  · have heq : {ω | nextCrossing (walkPos (fun j ↦ T j ω)) s m = (r : ℕ∞)} = ∅ := by
      ext ω; simp [nextCrossing_eq_coe_iff, hmr]
    rw [heq]; exact MeasurableSet.empty

private theorem measurableSet_blockSigma_crossingTime_eq {Ω : Type*} (T : ℕ → Ω → ℝ) (s : ℝ)
    (k : ℕ) :
    ∀ n : ℕ, MeasurableSet[TauCeti.Probability.blockSigma T (Set.Iio n)]
      {ω | crossingTime (walkPos (fun j ↦ T j ω)) s k = (n : ℕ∞)} := by
  induction k with
  | zero =>
    intro n; let _ := TauCeti.Probability.blockSigma T (Set.Iio n)
    by_cases h0 : n = 0
    · subst h0; simp [MeasurableSet.univ]
    · have heq : {ω | crossingTime (walkPos (fun j ↦ T j ω)) s 0 = (n : ℕ∞)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, crossingTime_zero, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ h0 (ENat.natCast_inj.mp h.symm)
      rw [heq]; exact MeasurableSet.empty
  | succ k ih =>
    intro n; let _ := TauCeti.Probability.blockSigma T (Set.Iio n)
    have heq : {ω | crossingTime (walkPos (fun j ↦ T j ω)) s (k + 1) = (n : ℕ∞)} =
        ⋃ m ∈ Finset.range n, ({ω | crossingTime (walkPos (fun j ↦ T j ω)) s k = (m : ℕ∞)} ∩
          {ω | nextCrossing (walkPos (fun j ↦ T j ω)) s m = (n : ℕ∞)}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
      constructor
      · intro h
        have hne : crossingTime (walkPos (fun j ↦ T j ω)) s k ≠ ⊤ := fun htop ↦ by
          rw [crossingTime_succ_of_eq_top htop] at h; exact ENat.top_ne_natCast n h
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
        have hnc : nextCrossing (walkPos (fun j ↦ T j ω)) s m = (n : ℕ∞) :=
          (crossingTime_succ_of_eq_natCast hm.symm).symm.trans h
        exact ⟨m, ((nextCrossing_eq_coe_iff _ s m n).mp hnc).1, hm.symm, hnc⟩
      · rintro ⟨m, _, hm, hnc⟩; rw [crossingTime_succ_of_eq_natCast hm, hnc]
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun m hm ↦ ?_
    exact (TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio (Finset.mem_range.mp hm).le)
      _ (ih m)).inter (measurableSet_blockSigma_nextCrossing_eq T s m n)

private theorem measurableSet_blockSigma_cycles_slice {Ω : Type*} (T : ℕ → Ω → ℝ) (s : ℝ)
    (k n : ℕ) (B : Set (Fin k → ℕ)) :
    MeasurableSet[TauCeti.Probability.blockSigma T (Set.Iio n)]
      {ω | crossingTime (walkPos (fun j ↦ T j ω)) s k = (n : ℕ∞) ∧
        (fun j : Fin k ↦ cycleLengthNat (walkPos (fun j ↦ T j ω)) s j.1) ∈ B} := by
  classical
  let Φ : (Fin (k + 1) → Fin (n + 1)) → (Fin k → ℕ) :=
    fun a j ↦ (a j.succ).1 - (a j.castSucc).1
  let slice : (Fin (k + 1) → Fin (n + 1)) → Set Ω := fun a ↦
    {ω | crossingTime (walkPos (fun j ↦ T j ω)) s k = (n : ℕ∞)} ∩
      ⋂ r : Fin (k + 1), {ω | crossingTime (walkPos (fun j ↦ T j ω)) s r.1 = ((a r).1 : ℕ∞)}
  have heq : {ω | crossingTime (walkPos (fun j ↦ T j ω)) s k = (n : ℕ∞) ∧
        (fun j : Fin k ↦ cycleLengthNat (walkPos (fun j ↦ T j ω)) s j.1) ∈ B} =
      ⋃ a ∈ Finset.univ.filter (fun a ↦ Φ a ∈ B), slice a := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      slice, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hkn, hB⟩
      have hle_n (r : Fin (k + 1)) :
          (crossingTime (walkPos (fun j ↦ T j ω)) s r.1).toNat < n + 1 :=
        Nat.lt_succ_of_le (ENat.toNat_le_of_le_natCast
          ((monotone_crossingTime _ s (Nat.lt_succ_iff.mp r.2)).trans hkn.le))
      let a : Fin (k + 1) → Fin (n + 1) := fun r ↦
        ⟨(crossingTime (walkPos (fun j ↦ T j ω)) s r.1).toNat, hle_n r⟩
      have ha_eq (r : Fin (k + 1)) :
          crossingTime (walkPos (fun j ↦ T j ω)) s r.1 = ((a r).1 : ℕ∞) :=
        (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top n)
          ((monotone_crossingTime _ s (Nat.lt_succ_iff.mp r.2)).trans hkn.le))).symm
      have hΦ : Φ a = fun j : Fin k ↦ cycleLengthNat (walkPos (fun j ↦ T j ω)) s j.1 := by
        funext j
        have hne1 := ne_top_of_le_ne_top (ENat.natCast_ne_top n)
          ((monotone_crossingTime _ s j.2).trans hkn.le)
        have hne0 := ne_top_of_le_ne_top hne1 (monotone_crossingTime _ s (Nat.le_succ j.1))
        simp only [Φ, a, cycleLengthNat_def, cycleLength_def, Fin.val_succ, Fin.val_castSucc,
          hne1, ↓reduceIte]
        rw [ENat.toNat_sub hne0]
      exact ⟨a, hΦ.symm ▸ hB, hkn, ha_eq⟩
    · rintro ⟨a, haB, hkn, ha⟩
      refine ⟨hkn, ?_⟩
      convert haB using 1
      funext j
      have h1 := ha j.succ
      have h0 := ha j.castSucc
      simp only [Fin.val_succ, Fin.val_castSucc] at h1 h0
      simp only [Φ, cycleLengthNat_def, cycleLength_def, h1, h0, ENat.natCast_ne_top, ↓reduceIte]
      rw [← ENat.natCast_sub, ENat.toNat_natCast]
  rw [heq]
  let _ := TauCeti.Probability.blockSigma T (Set.Iio n)
  refine Finset.measurableSet_biUnion _ fun a _ ↦
    (measurableSet_blockSigma_crossingTime_eq T s k n).inter (MeasurableSet.iInter fun r ↦ ?_)
  exact TauCeti.Probability.blockSigma_mono
    (Set.Iio_subset_Iio (Nat.lt_succ_iff.mp (a r).2)) _
    (measurableSet_blockSigma_crossingTime_eq T s r.1 (a r).1)

private theorem nextCrossing_walkPos_shift_eq {T : ℕ → ℝ} {s : ℝ} {n : ℕ} :
    nextCrossing (walkPos T) s n =
      (n : ℕ∞) + nextCrossing (walkPos fun j ↦ T (n + j)) s 0 := by
  have hsub (r : ℕ) : walkPos T (n + r) - walkPos T n = walkPos (fun j ↦ T (n + j)) r := by
    rw [walkPos_add, add_sub_cancel_left]
  by_cases htop : nextCrossing (walkPos fun j ↦ T (n + j)) s 0 = ⊤
  · rw [htop, add_top]
    refine (nextCrossing_eq_top_iff _ s n).mpr fun m hnm ↦ ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have hgt := (nextCrossing_eq_top_iff _ s 0).mp htop (r + 1) (Nat.zero_lt_succ r)
    rw [walkPos_zero, sub_zero] at hgt
    rw [Nat.add_assoc, hsub (r + 1)]
    exact hgt
  · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hr, ← ENat.natCast_add, nextCrossing_eq_coe_iff]
    obtain ⟨hr0, hrs, hrmin⟩ := (nextCrossing_eq_coe_iff _ s 0 r).mp hr.symm
    rw [walkPos_zero, sub_zero] at hrs
    refine ⟨by omega, by simpa [hsub r] using hrs, fun m hnm hmnr ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have hlt := hrmin (j + 1) (Nat.zero_lt_succ j) (by omega)
    rw [walkPos_zero, sub_zero] at hlt
    rw [Nat.add_assoc, hsub (j + 1)]
    exact hlt

private theorem cycleLengthNat_eq_firstPassageNat_shift {P : ℕ → ℝ} {T : ℕ → ℝ} {s : ℝ}
    {k n : ℕ} (hP : P = walkPos T) (hk : crossingTime P s k = (n : ℕ∞)) :
    cycleLengthNat P s k = firstPassageNat (walkPos fun j ↦ T (n + j)) s := by
  subst hP
  rw [cycleLengthNat_def, firstPassageNat_def, crossingTime_one, cycleLength_def]
  have hk1 : crossingTime (walkPos T) s (k + 1) =
      (n : ℕ∞) + nextCrossing (walkPos fun j ↦ T (n + j)) s 0 := by
    rw [crossingTime_succ_of_eq_natCast hk, nextCrossing_walkPos_shift_eq]
  rw [hk1, hk]
  by_cases htop : nextCrossing (walkPos fun j ↦ T (n + j)) s 0 = ⊤
  · simp [htop]
  · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop
    simp only [← hr, ← ENat.natCast_add, ENat.natCast_ne_top, ↓reduceIte, ← ENat.natCast_sub,
      add_tsub_cancel_left, ENat.toNat_natCast]

private theorem iIndepFun_of_indepFun_prefix {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ → Ω → α}
    (hind : ∀ k, IndepFun (fun ω (j : Fin k) ↦ L j.1 ω) (L k) P) : iIndepFun L P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S B hB
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hE_meas : MeasurableSet[MeasurableSpace.comap (fun ω (j : Fin a) ↦ L j.1 ω) inferInstance]
        (⋂ b ∈ S, L b ⁻¹' B b) := by
      refine Finset.measurableSet_biInter S fun b hb ↦ ?_
      have hba : b < a := ha b hb
      have hcomp : L b = (fun w : Fin a → α ↦ w ⟨b, hba⟩) ∘ fun ω (j : Fin a) ↦ L j.1 ω := rfl
      have hmeas_b : Measurable[MeasurableSpace.comap (fun ω (j : Fin a) ↦ L j.1 ω) inferInstance]
          (L b) := by
        rw [hcomp]; exact (measurable_pi_apply (⟨b, hba⟩ : Fin a)).comp (comap_measurable _)
      exact hmeas_b (hB b (Finset.mem_insert_of_mem hb))
    have ha_meas : MeasurableSet[MeasurableSpace.comap (L a) inferInstance] (L a ⁻¹' B a) :=
      ⟨B a, hB a (Finset.mem_insert_self a S), rfl⟩
    rw [Finset.set_biInter_insert, Finset.prod_insert fun h ↦ lt_irrefl a (ha a h)]
    rw [← ih fun b hb ↦ hB b (Finset.mem_insert_of_mem hb)]
    exact (IndepFun_iff _ _ _).mp (hind a).symm _ _ ha_meas hE_meas

private theorem cycleLengthNat_shift_indep_and_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) (k : ℕ) :
    IndepFun (fun ω (j : Fin k) ↦ cycleLengthNat (walkPos (fun i ↦ T i ω)) s j.1)
      (fun ω ↦ cycleLengthNat (walkPos (fun i ↦ T i ω)) s k) P ∧
      IdentDistrib (fun ω ↦ cycleLengthNat (walkPos (fun i ↦ T i ω)) s k)
        (fun ω ↦ firstPassageNat (walkPos (fun i ↦ T i ω)) s) P P := by
  have := hindep.isProbabilityMeasure
  let τ : ℕ → Ω → ℕ∞ := fun r ω ↦ crossingTime (walkPos (fun i ↦ T i ω)) s r
  let L : ℕ → Ω → ℕ := fun r ω ↦ cycleLengthNat (walkPos (fun i ↦ T i ω)) s r
  let Tshift : Ω → ℕ → ℝ := fun ω j ↦ T ((τ k ω).toNat + j) ω
  have hτ_meas : Measurable (τ k) := measurable_crossingTime (measurable_walkPos hT) s k
  have hTs_meas : Measurable Tshift := measurable_pi_iff.mpr fun j ↦
    measurable_comp_nat ((measurable_of_countable ENat.toNat).comp hτ_meas) fun n ↦ hT (n + j)
  have hae_fin : ∀ᵐ ω ∂P, τ k ω ≠ ⊤ := ae_crossingTime_lt_top hindep hid hnn hzero s k
  have hfactor (B : Set (Fin k → ℕ)) {C : Set (ℕ → ℝ)} (hC : MeasurableSet C) :
      P ((fun ω (j : Fin k) ↦ L j.1 ω) ⁻¹' B ∩ Tshift ⁻¹' C) =
        P ((fun ω (j : Fin k) ↦ L j.1 ω) ⁻¹' B) * P ((fun ω j ↦ T j ω) ⁻¹' C) := by
    let D : ℕ → Set Ω := fun n ↦ {ω | τ k ω = (n : ℕ∞) ∧ (fun j : Fin k ↦ L j.1 ω) ∈ B}
    have hD_block (n : ℕ) := measurableSet_blockSigma_cycles_slice T s k n B
    have hD_meas (n : ℕ) : MeasurableSet (D n) :=
      TauCeti.Probability.blockSigma_le (Set.Iio n) (fun i _ ↦ hT i) _ (hD_block n)
    have hD_disj : Pairwise (Disjoint on D) := fun m n hmn ↦
      disjoint_left.mpr fun ω hm hn ↦ hmn (ENat.natCast_inj.mp (hm.1.symm.trans hn.1))
    have hUnion : (fun ω (j : Fin k) ↦ L j.1 ω) ⁻¹' B =ᵐ[P] ⋃ n : ℕ, D n := by
      refine eventuallyEqSet_iff.mpr ?_
      filter_upwards [hae_fin] with ω hω
      simp only [Set.mem_preimage, Set.mem_iUnion, D, Set.mem_ofPred_eq]
      exact ⟨fun hB ↦ let ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hω; ⟨n, hn.symm, hB⟩,
        fun ⟨_, _, hB⟩ ↦ hB⟩
    have hslice (n : ℕ) : P (D n ∩ Tshift ⁻¹' C) = P (D n) * P ((fun ω j ↦ T j ω) ⁻¹' C) := by
      have hDn_eq : D n ∩ Tshift ⁻¹' C = D n ∩ (fun ω j ↦ T (n + j) ω) ⁻¹' C := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, D, Set.mem_ofPred_eq]
        refine and_congr_right fun hω ↦ ?_
        have heq_w : Tshift ω = fun j ↦ T (n + j) ω := by funext j; simp [Tshift, hω.1]
        rw [heq_w]
      rw [hDn_eq]
      have hind_block := TauCeti.Probability.indep_blockSigma_of_disjoint hindep hT
        (Set.Iio_disjoint_Ici (a := n) le_rfl)
      have hC_block : MeasurableSet[TauCeti.Probability.blockSigma T (Set.Ici n)]
          ((fun ω j ↦ T (n + j) ω) ⁻¹' C) := by
        let _ := TauCeti.Probability.blockSigma T (Set.Ici n)
        exact (measurable_pi_iff.mpr fun j ↦ TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := T) (Set.mem_Ici.mpr (Nat.le_add_right n j))) hC
      rw [(Indep_iff _ _ P).mp hind_block _ _ (hD_block n) hC_block]
      congr 1
      rw [← Measure.map_apply (measurable_pi_iff.mpr fun j ↦ hT (n + j)) hC,
        (hasLaw_shift_increments hT hindep hid n).map_eq,
        ← (hasLaw_shift_increments hT hindep hid 0).map_eq]
      simp only [Nat.zero_add]
      exact Measure.map_apply (measurable_pi_iff.mpr hT) hC
    have hC_ae : Tshift ⁻¹' C =ᵐ[P] Tshift ⁻¹' C :=
      eventuallyEqSet_iff.mpr (ae_of_all _ fun _ ↦ Iff.rfl)
    have hLHS := measure_congr (hUnion.inter hC_ae)
    rw [hLHS, Set.iUnion_inter, measure_iUnion (fun m n hmn ↦
      (hD_disj hmn).mono Set.inter_subset_left Set.inter_subset_left)
      (fun n ↦ (hD_meas n).inter (hTs_meas hC))]
    simp_rw [hslice, ENNReal.tsum_mul_right]
    rw [← measure_iUnion hD_disj hD_meas, ← measure_congr hUnion]
  have hlaw_Tshift : P.map Tshift = P.map (fun ω j ↦ T j ω) := by
    ext C hC
    rw [Measure.map_apply hTs_meas hC, Measure.map_apply (measurable_pi_iff.mpr hT) hC]
    simpa using hfactor Set.univ hC
  have hind_Tshift : IndepFun (fun ω (j : Fin k) ↦ L j.1 ω) Tshift P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro B C _ hC
    rw [hfactor B hC, ← Measure.map_apply (measurable_pi_iff.mpr hT) hC, ← hlaw_Tshift,
      Measure.map_apply hTs_meas hC]
  let φ : (ℕ → ℝ) → ℕ := fun w ↦ firstPassageNat (walkPos w) s
  have hφ : Measurable φ :=
    measurable_firstPassageNat (measurable_walkPos fun j ↦ measurable_pi_apply j) s
  have hae_eq : L k =ᵐ[P] φ ∘ Tshift := by
    filter_upwards [hae_fin] with ω hω
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hω
    have htn : (τ k ω).toNat = n := by rw [← hn, ENat.toNat_natCast]
    simpa [L, φ, Tshift, htn] using cycleLengthNat_eq_firstPassageNat_shift
      (P := walkPos (fun i ↦ T i ω)) (T := fun i ↦ T i ω) (k := k) (n := n) rfl hn.symm
  refine ⟨(hind_Tshift.comp measurable_id hφ).congr (ae_of_all _ fun _ ↦ rfl) hae_eq.symm, ?_⟩
  have hid_T : IdentDistrib Tshift (fun ω j ↦ T j ω) P P :=
    ⟨hTs_meas.aemeasurable, (measurable_pi_iff.mpr hT).aemeasurable, hlaw_Tshift⟩
  have hL_meas : Measurable (L k) := measurable_cycleLengthNat (measurable_walkPos hT) s k
  exact (IdentDistrib.of_ae_eq hL_meas.aemeasurable hae_eq).trans (hid_T.comp hφ)

/-- The natural-valued cycle lengths `cycleLengthNat (walkPos (T · ω)) s k` are mutually
independent. -/
theorem iIndepFun_cycleLengthNat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) :
    iIndepFun (fun k ω ↦ cycleLengthNat (walkPos (fun j ↦ T j ω)) s k) P := by
  have := hindep.isProbabilityMeasure
  exact iIndepFun_of_indepFun_prefix
    fun k ↦ (cycleLengthNat_shift_indep_and_law hT hindep hid hnn hzero s k).1

/-- Each natural-valued cycle length has the same distribution as the first-passage time. -/
theorem identDistrib_cycleLengthNat_firstPassageNat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) (k : ℕ) :
    IdentDistrib (fun ω ↦ cycleLengthNat (walkPos (fun j ↦ T j ω)) s k)
      (fun ω ↦ firstPassageNat (walkPos (fun j ↦ T j ω)) s) P P :=
  (cycleLengthNat_shift_indep_and_law hT hindep hid hnn hzero s k).2

/-- Any two natural-valued cycle lengths are identically distributed. -/
theorem identDistrib_cycleLengthNat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) (j k : ℕ) :
    IdentDistrib (fun ω ↦ cycleLengthNat (walkPos (fun i ↦ T i ω)) s j)
      (fun ω ↦ cycleLengthNat (walkPos (fun i ↦ T i ω)) s k) P P :=
  (identDistrib_cycleLengthNat_firstPassageNat hT hindep hid hnn hzero s j).trans
    (identDistrib_cycleLengthNat_firstPassageNat hT hindep hid hnn hzero s k).symm

/-- Probability of `\tau_M(s) \le N` expressed as the sum of point probabilities over
`M \le n \le N`. -/
theorem measureReal_crossingTime_le_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {W : ℕ → Ω → ℝ} (hW : ∀ n, Measurable (W n)) (s : ℝ) (M N : ℕ) :
    P.real {ω | crossingTime (fun n ↦ W n ω) s M ≤ (N : ℕ∞)} =
      ∑ n ∈ Finset.Icc M N, P.real {ω | crossingTime (fun n ↦ W n ω) s M = (n : ℕ∞)} := by
  have hset : {ω | crossingTime (fun n ↦ W n ω) s M ≤ (N : ℕ∞)} =
      ⋃ n ∈ Finset.Icc M N, {ω | crossingTime (fun n ↦ W n ω) s M = (n : ℕ∞)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    constructor
    · intro hle
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top N) hle)
      exact ⟨n, ⟨ENat.natCast_le_natCast.mp (hn ▸ le_crossingTime _ s M),
        ENat.natCast_le_natCast.mp (hn ▸ hle)⟩, hn.symm⟩
    · rintro ⟨n, ⟨_, hnN⟩, hn⟩
      rw [hn, ENat.natCast_le_natCast]; exact hnN
  rw [hset]
  exact measureReal_biUnion_finset
    (fun m _ n _ hmn ↦ disjoint_left.mpr fun ω hm hn ↦
      hmn (ENat.natCast_inj.mp (hm.symm.trans hn)))
    (fun n _ ↦ measurable_crossingTime hW s M (measurableSet_singleton (n : ℕ∞)))
    (fun n _ ↦ measure_ne_top P _)

/-- Tail event probability `P(\tau_M(s) \le N)` rewritten via the sum of the first `M` natural
cycle lengths. -/
theorem measureReal_crossingTime_add_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω) (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) (M N : ℕ) :
    P.real {ω | crossingTime (walkPos (fun j ↦ T j ω)) s M ≤ (N : ℕ∞)} =
      P.real {ω | ∑ j ∈ Finset.range M, cycleLengthNat (walkPos (fun j ↦ T j ω)) s j ≤ N} := by
  have hae : {ω | crossingTime (walkPos (fun j ↦ T j ω)) s M ≤ (N : ℕ∞)} =ᵐ[P]
      {ω | ∑ j ∈ Finset.range M, cycleLengthNat (walkPos (fun j ↦ T j ω)) s j ≤ N} := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [ae_crossingTime_lt_top hindep hid hnn hzero s M] with ω hω
    have hsum := crossingTimeNat_eq_sum_cycleLengthNat hω
    rw [crossingTimeNat_def] at hsum
    rw [← hsum, ← ENat.natCast_le_natCast (m := N), ENat.natCast_toNat hω]
  exact measureReal_congr hae

end Papers.arxiv_2606_04837
