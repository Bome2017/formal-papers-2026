module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Yang, Erik Edward Aldape, Beren
   Millidge, "PUFFER: Incremental Fuzzy Deduplication for Continuously Evolving Corpora",
   arXiv:2608.28622v1, https://arxiv.org/abs/2608.28622v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Derivation for Fixed-Fanout Tiered Compaction

This module formalizes Appendix B (`app:complexity`, lines 913–982) and the asymptotic
complexity claims in the Abstract (line 165) and Section 3 (lines 610, 659) of
`arXiv:2608.28622v1` (*PUFFER: Incremental Fuzzy Deduplication for Continuously Evolving Corpora*).

## Main definitions

* `Papers.arxiv_2608_28622.TierSeg` and `TierReachable`: inductive state-transition model of
  `T`-fanout tiered compaction with `L0` arrivals (protected or unprotected) and `T`-way merges.
* `Papers.arxiv_2608_28622.AtRest`: no compaction level holds `T` or more unprotected segments.
* `Papers.arxiv_2608_28622.balancedMerge`: balanced pairwise merging of sorted lists with exact
  comparison cost (for compacted withdrawal reconstruction).
* `Papers.arxiv_2608_28622.snapshotRebuildCost`: cumulative linear-scan cost of repeated
  snapshot rebuilding across `K` equal-sized releases.

## Main results

* `Papers.arxiv_2608_28622.TierReachable.weight_eq_pow`: every level-`ℓ` segment is the union
  of exactly `T ^ ℓ` `L0` arrivals.
* `Papers.arxiv_2608_28622.TierReachable.level_le_natLog` and `liveSegmentCount_le`: maximum
  level `L ≤ log_T K` and rest live-segment count `S ≤ (T - 1) * (L + 1) + P = O(log_T K)`.
* `Papers.arxiv_2608_28622.TierReachable.unprotectedLevelCount_eq_digit`: at rest, the count
  of unprotected segments at level `ℓ` equals the `ℓ`-th base-`T` digit of the unprotected
  arrival count (bridging Appendix B to Appendix E).
* `Papers.arxiv_2608_28622.commitCost_sum_log_le` and `commitCost_mergeSort_le`:
  `∑ m_k log₂ m_k ≤ N log₂ m_max ≤ N log₂ N` and `Cslib.Algorithms.Lean.TimeM.mergeSort` bound.
* `Papers.arxiv_2608_28622.compactionWrites_le` and `balancedMerge_time_le`: compaction write
  bound `≤ N * log_T K` and compacted withdrawal merge bound `≤ N * clog₂ K`.
* `Papers.arxiv_2608_28622.cumulativeCostBound_isBigO` and `snapshotRebuildCost_bounds`:
  `O(N log₂ N log_T K)` cumulative bound vs. `Θ(K N)` for repeated snapshot rebuilding.
-/

public section

namespace Papers.arxiv_2608_28622

section TieredCompaction

/-- A live segment in the tiered compaction model, tracking its compaction level `ℓ`, the number
of `L0` arrivals merged into it (`weight`), and whether it is protected from compaction. -/
@[ext]
structure TierSeg where
  /-- Compaction tier level (`0` on arrival). -/
  level : ℕ
  /-- Number of `L0` arrivals combined into this segment. -/
  weight : ℕ
  /-- Whether this segment is protected (`L0` segments excluded from compaction). -/
  protectedSeg : Bool

/-- Total number of `L0` arrivals (`K`) represented by all live segments in state `s`. -/
def totalArrivals (s : List TierSeg) : ℕ :=
  (s.map (·.weight)).sum

/-- Number of protected `L0` segments (`P`) in state `s`. -/
def protectedCount (s : List TierSeg) : ℕ :=
  (s.filter (·.protectedSeg)).length

/-- Number of unprotected segments at level `ℓ` in state `s`. -/
def unprotectedLevelCount (s : List TierSeg) (ℓ : ℕ) : ℕ :=
  (s.filter (fun seg => !seg.protectedSeg && decide (seg.level = ℓ))).length

/-- Reachable states of `T`-fanout tiered compaction: start empty, arrive at `L0` (weight `1`,
protected or unprotected), or merge `T` unprotected segments at level `ℓ` into one unprotected
segment at level `ℓ + 1` summing their weights (Appendix B, `app:complexity`, lines 923–929). -/
inductive TierReachable (T : ℕ) : List TierSeg → Prop where
  | empty : TierReachable T []
  | arrive {s : List TierSeg} (prot : Bool) (hs : TierReachable T s) :
      TierReachable T ({ level := 0, weight := 1, protectedSeg := prot } :: s)
  | merge {s chosen rest : List TierSeg} {ℓ : ℕ}
      (hs : TierReachable T s)
      (hperm : s.Perm (chosen ++ rest))
      (hcard : chosen.length = T)
      (helig : ∀ seg ∈ chosen, seg.level = ℓ ∧ seg.protectedSeg = false) :
      TierReachable T
        ({ level := ℓ + 1, weight := (chosen.map (·.weight)).sum, protectedSeg := false } :: rest)

/-- A tiered compaction state is at rest if every level holds strictly fewer than `T` unprotected
segments (Appendix B, `app:complexity`, lines 927–929). -/
def AtRest (T : ℕ) (s : List TierSeg) : Prop :=
  ∀ ℓ : ℕ, unprotectedLevelCount s ℓ < T

/-- By induction on the `T`-way merge rule, every level-`ℓ` segment in a reachable state is the
union of exactly `T ^ ℓ` `L0` arrivals, and every protected segment remains at level `0`
(Appendix B, `app:complexity`, lines 924–926). -/
theorem TierReachable.weight_eq_pow {T : ℕ} {s : List TierSeg} (h : TierReachable T s) :
    ∀ seg ∈ s, seg.weight = T ^ seg.level ∧ (seg.protectedSeg = true → seg.level = 0) := by
  induction h with
  | empty => intro seg hseg; simp at hseg
  | arrive prot _ ih =>
    intro seg hseg
    rcases List.mem_cons.mp hseg with rfl | hmem
    · exact ⟨by simp, fun _ => rfl⟩
    · exact ih seg hmem
  | @merge s chosen rest ℓ _ hperm hcard helig ih =>
    intro seg hseg
    rcases List.mem_cons.mp hseg with rfl | hmem
    · refine ⟨?_, by simp⟩
      have hmap : chosen.map (·.weight) = List.replicate chosen.length (T ^ ℓ) := by
        apply List.ext_getElem
        · simp
        · intro i hi₁ _
          have hi : i < chosen.length := by simpa using hi₁
          simp only [List.getElem_map, List.getElem_replicate]
          have hmem_c : chosen[i] ∈ chosen := List.getElem_mem hi
          have hmem_s : chosen[i] ∈ s := hperm.mem_iff.mpr (List.mem_append_left _ hmem_c)
          rw [(ih _ hmem_s).1, (helig _ hmem_c).1]
      rw [hmap, List.sum_replicate, smul_eq_mul, hcard, pow_succ']
    · exact ih seg (hperm.mem_iff.mpr (List.mem_append_right _ hmem))

/-- Every live segment's weight `T ^ seg.level` is bounded above by the total arrival count `K`. -/
theorem TierReachable.pow_level_le_totalArrivals {T : ℕ} {s : List TierSeg}
    (h : TierReachable T s) {seg : TierSeg} (hseg : seg ∈ s) :
    T ^ seg.level ≤ totalArrivals s := by
  rw [← (h.weight_eq_pow seg hseg).1, totalArrivals]
  exact List.le_sum_of_mem (List.mem_map_of_mem hseg)

/-- With `K = totalArrivals s` arrivals and fanout `T ≥ 2`, every occupied level `ℓ` obeys
`ℓ ≤ Nat.log T K` (Appendix B, `app:complexity`, lines 926–927). -/
theorem TierReachable.level_le_natLog {T : ℕ} (hT : 2 ≤ T) {s : List TierSeg}
    (h : TierReachable T s) {seg : TierSeg} (hseg : seg ∈ s) :
    seg.level ≤ Nat.log T (totalArrivals s) :=
  Nat.le_log_of_pow_le (by omega) (h.pow_level_le_totalArrivals hseg)

/-- Real-valued level bound `ℓ ≤ log_T K` for any occupied level (Appendix B, line 927). -/
theorem TierReachable.level_le_logb {T : ℕ} (hT : 2 ≤ T) {s : List TierSeg}
    (h : TierReachable T s) {seg : TierSeg} (hseg : seg ∈ s) :
    (seg.level : ℝ) ≤ Real.logb (T : ℝ) (totalArrivals s : ℝ) := by
  have h1 : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hpow : ((T : ℝ) ^ seg.level) ≤ (totalArrivals s : ℝ) := by
    exact_mod_cast h.pow_level_le_totalArrivals hseg
  calc
    (seg.level : ℝ) = Real.logb (T : ℝ) ((T : ℝ) ^ seg.level) := by
      rw [Real.logb_pow, Real.logb_self_eq_one h1, mul_one]
    _ ≤ Real.logb (T : ℝ) (totalArrivals s : ℝ) :=
      Real.logb_le_logb_of_le h1 (by positivity) hpow

/-- Partition of `s.length` into protected segments plus unprotected segments grouped by level
up to a bound `L`. -/
private theorem length_eq_sum_unprotected_add_protected (s : List TierSeg) (L : ℕ)
    (hle : ∀ seg ∈ s, seg.protectedSeg = false → seg.level < L) :
    s.length = (∑ ℓ ∈ Finset.range L, unprotectedLevelCount s ℓ) + protectedCount s := by
  induction s with
  | nil => simp [unprotectedLevelCount, protectedCount]
  | cons hd tl ih =>
    have htl : ∀ seg ∈ tl, seg.protectedSeg = false → seg.level < L :=
      fun seg hseg => hle seg (List.mem_cons_of_mem hd hseg)
    rw [List.length_cons, ih htl]
    cases hprot : hd.protectedSeg
    · have hlt : hd.level < L := hle hd List.mem_cons_self hprot
      have hprot_eq : protectedCount (hd :: tl) = protectedCount tl := by
        simp [protectedCount, hprot]
      have hunprot : ∀ ℓ : ℕ, unprotectedLevelCount (hd :: tl) ℓ =
          unprotectedLevelCount tl ℓ + if ℓ = hd.level then 1 else 0 := by
        intro ℓ
        simp only [unprotectedLevelCount, List.filter_cons, hprot, Bool.not_false, Bool.true_and]
        by_cases heq : hd.level = ℓ
        · subst heq; simp
        · have hne : ℓ ≠ hd.level := Ne.symm heq
          simp [heq, hne]
      rw [hprot_eq]
      simp_rw [hunprot]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range L) hd.level,
        ite_eq_left (Finset.mem_range.mpr hlt)]
      omega
    · have hprot_eq : protectedCount (hd :: tl) = protectedCount tl + 1 := by
        simp [protectedCount, hprot]
      have hunprot : ∀ ℓ : ℕ, unprotectedLevelCount (hd :: tl) ℓ = unprotectedLevelCount tl ℓ := by
        intro ℓ
        simp [unprotectedLevelCount, hprot]
      rw [hprot_eq]
      simp_rw [hunprot]
      omega

/-- Exact rest live-segment bound: in any reachable state at rest with `T ≥ 2`,
`S ≤ (T - 1) * (Nat.log T K + 1) + P` (Appendix B, `app:complexity`, line 931). -/
theorem TierReachable.liveSegmentCount_le {T : ℕ} (hT : 2 ≤ T) {s : List TierSeg}
    (h : TierReachable T s) (hrest : AtRest T s) :
    s.length ≤ (T - 1) * (Nat.log T (totalArrivals s) + 1) + protectedCount s := by
  let L := Nat.log T (totalArrivals s) + 1
  have hbound : ∀ seg ∈ s, seg.protectedSeg = false → seg.level < L := fun seg hseg _ =>
    Nat.lt_succ_of_le (h.level_le_natLog hT hseg)
  rw [length_eq_sum_unprotected_add_protected s L hbound]
  have hsum : (∑ ℓ ∈ Finset.range L, unprotectedLevelCount s ℓ) ≤ (T - 1) * L := by
    calc
      (∑ ℓ ∈ Finset.range L, unprotectedLevelCount s ℓ)
        ≤ ∑ _ℓ ∈ Finset.range L, (T - 1) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          have := hrest ℓ
          omega
      _ = L * (T - 1) := by simp
      _ = (T - 1) * L := mul_comm _ _
  exact Nat.add_le_add_right hsum _

/-- Real-valued rest live-segment bound `S ≤ (T - 1) * (log_T K + 1) + P`
(Appendix B, `app:complexity`, line 931). -/
theorem TierReachable.liveSegmentCount_le_real {T : ℕ} (hT : 2 ≤ T) {s : List TierSeg}
    (h : TierReachable T s) (hrest : AtRest T s) (hK : 1 ≤ totalArrivals s) :
    (s.length : ℝ) ≤
      (T - 1 : ℝ) * (Real.logb (T : ℝ) (totalArrivals s : ℝ) + 1) + (protectedCount s : ℝ) := by
  have hnat := h.liveSegmentCount_le hT hrest
  have hlog : (Nat.log T (totalArrivals s) : ℝ) ≤ Real.logb (T : ℝ) (totalArrivals s : ℝ) := by
    have h1 : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
    have hpow : (T : ℝ) ^ Nat.log T (totalArrivals s) ≤ (totalArrivals s : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self T (by omega : totalArrivals s ≠ 0)
    calc
      (Nat.log T (totalArrivals s) : ℝ)
        = Real.logb (T : ℝ) ((T : ℝ) ^ Nat.log T (totalArrivals s)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one h1, mul_one]
      _ ≤ Real.logb (T : ℝ) (totalArrivals s : ℝ) :=
          Real.logb_le_logb_of_le h1 (by positivity) hpow
  have hcast : (s.length : ℝ) ≤
      ((T - 1 : ℕ) : ℝ) * ((Nat.log T (totalArrivals s) : ℝ) + 1) + (protectedCount s : ℝ) := by
    exact_mod_cast hnat
  have hTcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ T by omega), Nat.cast_one]
  rw [hTcast] at hcast
  have hTpos : (0 : ℝ) ≤ (T : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
    linarith
  nlinarith

/-- Decomposition of `totalArrivals` into `∑ ℓ < L, unprotectedLevelCount s ℓ * T ^ ℓ` plus
`protectedCount s`. -/
private theorem totalArrivals_eq_sum_unprotected_add_protected {T : ℕ} {s : List TierSeg}
    (h : TierReachable T s) (L : ℕ)
    (hle : ∀ seg ∈ s, seg.protectedSeg = false → seg.level < L) :
    totalArrivals s =
      (∑ ℓ ∈ Finset.range L, unprotectedLevelCount s ℓ * T ^ ℓ) + protectedCount s := by
  suffices ∀ (segs : List TierSeg),
      (∀ seg ∈ segs, seg.weight = T ^ seg.level ∧ (seg.protectedSeg = true → seg.level = 0)) →
      (∀ seg ∈ segs, seg.protectedSeg = false → seg.level < L) →
      totalArrivals segs =
        (∑ ℓ ∈ Finset.range L, unprotectedLevelCount segs ℓ * T ^ ℓ) + protectedCount segs from
    this s h.weight_eq_pow hle
  intro segs hw hbound
  induction segs with
  | nil => simp [totalArrivals, unprotectedLevelCount, protectedCount]
  | cons hd tl ih =>
    have hwtl : ∀ seg ∈ tl,
        seg.weight = T ^ seg.level ∧ (seg.protectedSeg = true → seg.level = 0) :=
      fun seg hseg => hw seg (List.mem_cons_of_mem hd hseg)
    have htl : ∀ seg ∈ tl, seg.protectedSeg = false → seg.level < L :=
      fun seg hseg => hbound seg (List.mem_cons_of_mem hd hseg)
    have hhd := hw hd List.mem_cons_self
    rw [totalArrivals, List.map_cons, List.sum_cons, ← totalArrivals, ih hwtl htl]
    cases hprot : hd.protectedSeg
    · have hlt : hd.level < L := hbound hd List.mem_cons_self hprot
      have hprot_eq : protectedCount (hd :: tl) = protectedCount tl := by
        simp [protectedCount, hprot]
      have hunprot : ∀ ℓ : ℕ, unprotectedLevelCount (hd :: tl) ℓ * T ^ ℓ =
          unprotectedLevelCount tl ℓ * T ^ ℓ + if ℓ = hd.level then T ^ hd.level else 0 := by
        intro ℓ
        simp only [unprotectedLevelCount, List.filter_cons, hprot, Bool.not_false, Bool.true_and]
        by_cases heq : hd.level = ℓ
        · subst heq; simp [add_mul]
        · have hne : ℓ ≠ hd.level := Ne.symm heq
          simp [heq, hne]
      rw [hprot_eq, hhd.1]
      simp_rw [hunprot]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range L) hd.level,
        ite_eq_left (Finset.mem_range.mpr hlt)]
      omega
    · have hlev0 : hd.level = 0 := hhd.2 hprot
      have hw1 : hd.weight = 1 := by rw [hhd.1, hlev0, pow_zero]
      have hprot_eq : protectedCount (hd :: tl) = protectedCount tl + 1 := by
        simp [protectedCount, hprot]
      have hunprot : ∀ ℓ : ℕ, unprotectedLevelCount (hd :: tl) ℓ = unprotectedLevelCount tl ℓ := by
        intro ℓ
        simp [unprotectedLevelCount, hprot]
      rw [hw1, hprot_eq]
      simp_rw [hunprot]
      omega

/-- Uniqueness of base-`T` digit expansion: if `∑ ℓ < L, c ℓ * T ^ ℓ = n` with `c ℓ < T` for all
`ℓ` and `c ℓ = 0` for `ℓ ≥ L`, then `c ℓ = (n / T ^ ℓ) % T` for every `ℓ`. -/
private theorem eq_baseT_digit_of_sum_pow {T L n : ℕ} (hT : 2 ≤ T) {c : ℕ → ℕ}
    (hc : ∀ ℓ, c ℓ < T) (hzero : ∀ ℓ, L ≤ ℓ → c ℓ = 0)
    (hsum : ∑ ℓ ∈ Finset.range L, c ℓ * T ^ ℓ = n) :
    ∀ ℓ : ℕ, c ℓ = (n / T ^ ℓ) % T := by
  induction L generalizing n c with
  | zero =>
    intro ℓ
    simp only [Finset.range_zero, Finset.sum_empty] at hsum
    subst hsum
    simp [hzero ℓ (Nat.zero_le ℓ)]
  | succ L ih =>
    have hsplit : ∑ ℓ ∈ Finset.range (L + 1), c ℓ * T ^ ℓ =
        c 0 + T * ∑ ℓ ∈ Finset.range L, c (ℓ + 1) * T ^ ℓ := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, pow_succ', ← mul_assoc]
      rw [Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    rw [hsplit] at hsum
    have hc0 : c 0 = n % T := by
      rw [← hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0)]
    have hdiv : n / T = ∑ ℓ ∈ Finset.range L, c (ℓ + 1) * T ^ ℓ := by
      rw [← hsum, Nat.add_mul_div_left _ _ (by omega : 0 < T),
        Nat.div_eq_of_lt (hc 0), zero_add]
    intro ℓ
    cases ℓ with
    | zero => simpa using hc0
    | succ ℓ' =>
      have hih := ih (n := n / T) (c := fun k => c (k + 1)) (fun k => hc (k + 1))
        (fun k hk => hzero (k + 1) (Nat.succ_le_succ hk)) hdiv.symm ℓ'
      rw [hih, Nat.div_div_eq_div_mul, ← pow_succ']

/-- **Exact bridge from Appendix B to Appendix E**: in any reachable state at rest with fanout
`T ≥ 2`, the unprotected segments form an exact base-`T` counter over the `U = K - P` unprotected
arrivals — the count of unprotected segments at level `ℓ` equals the `ℓ`-th base-`T` digit
`(U / T ^ ℓ) % T` (Appendix E, `app:lambert`, lines 1136–1140). -/
theorem TierReachable.unprotectedLevelCount_eq_digit {T : ℕ} (hT : 2 ≤ T) {s : List TierSeg}
    (h : TierReachable T s) (hrest : AtRest T s) (ℓ : ℕ) :
    unprotectedLevelCount s ℓ = ((totalArrivals s - protectedCount s) / T ^ ℓ) % T := by
  let L := max (Nat.log T (totalArrivals s) + 1) 1
  have hle : ∀ seg ∈ s, seg.protectedSeg = false → seg.level < L := by
    intro seg hseg _
    by_cases hK : 1 ≤ totalArrivals s
    · exact lt_of_lt_of_le (Nat.lt_succ_of_le (h.level_le_natLog hT hseg)) (le_max_left _ _)
    · have h0 : totalArrivals s = 0 := by omega
      have hpow := h.pow_level_le_totalArrivals hseg
      rw [h0] at hpow
      have hpos : 0 < T ^ seg.level := Nat.pow_pos (by omega)
      omega
  have htot := totalArrivals_eq_sum_unprotected_add_protected h L hle
  have hsub : ∑ k ∈ Finset.range L, unprotectedLevelCount s k * T ^ k =
      totalArrivals s - protectedCount s := by
    omega
  have hzero : ∀ k, L ≤ k → unprotectedLevelCount s k = 0 := by
    intro k hk
    rw [unprotectedLevelCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro seg hseg
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_and]
    intro hprot heq
    have hlt := hle seg hseg hprot
    omega
  exact eq_baseT_digit_of_sum_pow hT hrest hzero hsub ℓ

/-- For fixed fanout `T ≥ 2` and protected count `P`, the rest live-segment bound is
`O(log_T K)` as `K → ∞` (Appendix B, `app:complexity`, lines 931–935). -/
theorem liveSegmentBound_isBigO {T : ℕ} (hT : 2 ≤ T) (P : ℕ) :
    (fun K : ℕ => (T - 1 : ℝ) * (Real.logb (T : ℝ) (K : ℝ) + 1) + (P : ℝ)) =O[Filter.atTop]
      (fun K : ℕ => Real.logb (T : ℝ) (K : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(T - 1 : ℝ) + (T - 1 : ℝ) + (P : ℝ), Filter.eventually_atTop.mpr ⟨T, fun K hK => ?_⟩⟩
  have h1 : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hlog1 : (1 : ℝ) ≤ Real.logb (T : ℝ) (K : ℝ) := by
    rw [← Real.logb_self_eq_one h1]
    exact Real.logb_le_logb_of_le h1 (by positivity) (by exact_mod_cast hK)
  have hTpos : (0 : ℝ) ≤ (T : ℝ) - 1 := by linarith
  have hPpos : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  rw [Real.norm_of_nonneg (by nlinarith), Real.norm_of_nonneg (by linarith)]
  nlinarith

end TieredCompaction

section CommitCompactionWithdrawal

/-- **Commit sorting inequality**: for any finite collection of releases with sizes `m_k`, total
`N = ∑ m_k`, and maximum `m_max = sup m_k`,
`∑ m_k log₂ m_k ≤ N log₂ m_max ≤ N log₂ N` (Appendix B, `app:complexity`, line 950). -/
theorem commitCost_sum_log_le {ι : Type*} (s : Finset ι) (m : ι → ℕ) :
    let N := ∑ k ∈ s, m k
    let mMax := s.sup m
    (∑ k ∈ s, (m k : ℝ) * Real.logb 2 (m k : ℝ)) ≤ (N : ℝ) * Real.logb 2 (mMax : ℝ) ∧
      (N : ℝ) * Real.logb 2 (mMax : ℝ) ≤ (N : ℝ) * Real.logb 2 (N : ℝ) := by
  intro N mMax
  have h1 : (1 : ℝ) < 2 := by norm_num
  constructor
  · calc
      ∑ k ∈ s, (m k : ℝ) * Real.logb 2 (m k : ℝ)
        ≤ ∑ k ∈ s, (m k : ℝ) * Real.logb 2 (mMax : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          by_cases hmk : m k = 0
          · simp [hmk]
          · have hpos : (0 : ℝ) < (m k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hmk
            have hle : (m k : ℝ) ≤ (mMax : ℝ) := by
              exact_mod_cast Finset.le_sup (f := m) hk
            exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le h1 hpos hle) hpos.le
      _ = (∑ k ∈ s, (m k : ℝ)) * Real.logb 2 (mMax : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (N : ℝ) * Real.logb 2 (mMax : ℝ) := by simp [N]
  · by_cases hmMax : mMax = 0
    · have hN0 : N = 0 := Finset.sum_eq_zero fun k hk =>
        Nat.eq_zero_of_le_zero (hmMax ▸ Finset.le_sup (f := m) hk)
      simp [hmMax, hN0]
    · have hpos : (0 : ℝ) < (mMax : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hmMax
      have hle : mMax ≤ N := Finset.sup_le fun k hk =>
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
      have hleR : (mMax : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
      exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le h1 hpos hleR) (Nat.cast_nonneg N)

/-- **Commit `mergeSort` comparison bound**: sorting each of `K` releases with
`Cslib.Algorithms.Lean.TimeM.mergeSort` takes at most `N * Nat.clog 2 N` total comparisons
(Appendix B, `app:complexity`, lines 946–950). -/
theorem commitCost_mergeSort_le {α : Type} [LinearOrder α] {K : ℕ} (rs : Fin K → List α) :
    let N := ∑ k : Fin K, (rs k).length
    (∑ k : Fin K, (Cslib.Algorithms.Lean.TimeM.mergeSort (rs k)).time) ≤ N * Nat.clog 2 N := by
  intro N
  calc
    ∑ k : Fin K, (Cslib.Algorithms.Lean.TimeM.mergeSort (rs k)).time
      ≤ ∑ k : Fin K, (rs k).length * Nat.clog 2 (rs k).length :=
        Finset.sum_le_sum fun k _ => Cslib.Algorithms.Lean.TimeM.mergeSort_time (rs k)
    _ ≤ ∑ k : Fin K, (rs k).length * Nat.clog 2 N := by
        refine Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ ?_
        exact Nat.clog_mono_right 2
          (Finset.single_le_sum (f := fun i : Fin K => (rs i).length)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    _ = N * Nat.clog 2 N := (Finset.sum_mul _ _ _).symm

/-- **Compaction total rewrite bound**: if each of `N` keys resides at a final level
`finalLevel i ≤ Nat.log T K` and is rewritten once per level promotion, total rewrites across
all `N` keys obey `∑ i, finalLevel i ≤ N * Nat.log T K ≤ N * log_T K`
(Appendix B, `app:complexity`, lines 952–961). -/
theorem compactionWrites_le {N K T : ℕ} (hT : 2 ≤ T) (hK : 1 ≤ K) (finalLevel : Fin N → ℕ)
    (hlev : ∀ i : Fin N, finalLevel i ≤ Nat.log T K) :
    ((∑ i : Fin N, finalLevel i : ℕ) : ℝ) ≤ (N : ℝ) * Real.logb (T : ℝ) (K : ℝ) := by
  have hsum : ∑ i : Fin N, finalLevel i ≤ N * Nat.log T K := by
    calc
      ∑ i : Fin N, finalLevel i ≤ ∑ _i : Fin N, Nat.log T K :=
        Finset.sum_le_sum fun i _ => hlev i
      _ = N * Nat.log T K := by simp
  have h1 : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hlog : (Nat.log T K : ℝ) ≤ Real.logb (T : ℝ) (K : ℝ) := by
    have hpow : (T : ℝ) ^ Nat.log T K ≤ (K : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self T (by omega : K ≠ 0)
    calc
      (Nat.log T K : ℝ) = Real.logb (T : ℝ) ((T : ℝ) ^ Nat.log T K) := by
        rw [Real.logb_pow, Real.logb_self_eq_one h1, mul_one]
      _ ≤ Real.logb (T : ℝ) (K : ℝ) := Real.logb_le_logb_of_le h1 (by positivity) hpow
  calc
    ((∑ i : Fin N, finalLevel i : ℕ) : ℝ) ≤ ((N * Nat.log T K : ℕ) : ℝ) := by
      exact_mod_cast hsum
    _ = (N : ℝ) * (Nat.log T K : ℝ) := by push_cast; rfl
    _ ≤ (N : ℝ) * Real.logb (T : ℝ) (K : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N)

/-- Balanced pairwise merge of a list of sorted lists, using `Cslib.Algorithms.Lean.TimeM.merge`
at each internal merge node (modeling streamed multi-way merge during compacted withdrawal). -/
def balancedMerge {α : Type} [LinearOrder α] (ls : List (List α)) :
    Cslib.Algorithms.Lean.TimeM ℕ (List α) :=
  if h : ls.length ≤ 1 then
    pure (ls.headD [])
  else
    let mid := ls.length / 2
    do
      let left ← balancedMerge (ls.take mid)
      let right ← balancedMerge (ls.drop mid)
      Cslib.Algorithms.Lean.TimeM.merge left right
termination_by ls.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- Output length of `balancedMerge` equals the sum of input list lengths. -/
theorem balancedMerge_ret_length {α : Type} [LinearOrder α] (ls : List (List α)) :
    (balancedMerge ls).ret.length = (ls.map List.length).sum := by
  fun_induction balancedMerge ls with
  | case1 ls h =>
    cases ls with
    | nil => simp
    | cons a tl =>
      cases tl with
      | nil => simp
      | cons b _ => simp at h
  | case2 ls h mid ihL ihR =>
    simp only [Cslib.Algorithms.Lean.TimeM.ret_bind,
      Cslib.Algorithms.Lean.TimeM.merge_ret_length_eq_sum, ihL, ihR]
    have hsplit : ls.take mid ++ ls.drop mid = ls := List.take_append_drop mid ls
    rw [← List.sum_append, ← List.map_append, hsplit]

/-- **Compacted withdrawal merge complexity**: balanced pairwise merging of `r` sorted lists
(surviving constituents of a compacted segment, where `r ≤ K`) of total length `M ≤ N` takes
at most `M * Nat.clog 2 r ≤ N * Nat.clog 2 K` comparisons
(Appendix B, `app:complexity`, lines 966–967). -/
theorem balancedMerge_time_le {α : Type} [LinearOrder α] (ls : List (List α)) :
    (balancedMerge ls).time ≤ (ls.map List.length).sum * Nat.clog 2 ls.length := by
  fun_induction balancedMerge ls with
  | case1 ls h =>
    simp
  | case2 ls h mid ihL ihR =>
    have hgt : 1 < ls.length := by omega
    have hlenL : (ls.take mid).length = mid := by
      simp only [List.length_take]; omega
    have hlenR : (ls.drop mid).length = ls.length - mid := List.length_drop
    have hclogL : Nat.clog 2 (ls.take mid).length ≤ Nat.clog 2 ls.length - 1 := by
      rw [hlenL]
      exact Cslib.Algorithms.Lean.TimeM.clog2_floor_half_le ls.length
    have hclogR : Nat.clog 2 (ls.drop mid).length ≤ Nat.clog 2 ls.length - 1 := by
      rw [hlenR]
      have hsub : ls.length - mid = (ls.length + 1) / 2 := by omega
      rw [hsub]
      exact Cslib.Algorithms.Lean.TimeM.clog2_half_le ls.length
    have hclog_pos : 1 ≤ Nat.clog 2 ls.length := by
      have : 0 < Nat.clog 2 ls.length := Nat.clog_pos (by decide) hgt
      omega
    have hsum_split : (ls.map List.length).sum =
        ((ls.take mid).map List.length).sum + ((ls.drop mid).map List.length).sum := by
      have hsplit : ls.take mid ++ ls.drop mid = ls := List.take_append_drop mid ls
      conv_lhs => rw [← hsplit, List.map_append, List.sum_append]
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind]
    have hm := Cslib.Algorithms.Lean.TimeM.merge_time (balancedMerge (ls.take mid)).ret
      (balancedMerge (ls.drop mid)).ret
    rw [balancedMerge_ret_length, balancedMerge_ret_length] at hm
    have hL' : (balancedMerge (ls.take mid)).time ≤
        ((ls.take mid).map List.length).sum * (Nat.clog 2 ls.length - 1) :=
      ihL.trans (Nat.mul_le_mul_left _ hclogL)
    have hR' : (balancedMerge (ls.drop mid)).time ≤
        ((ls.drop mid).map List.length).sum * (Nat.clog 2 ls.length - 1) :=
      ihR.trans (Nat.mul_le_mul_left _ hclogR)
    have hstep :
        ((ls.take mid).map List.length).sum * (Nat.clog 2 ls.length - 1) +
        ((ls.drop mid).map List.length).sum * (Nat.clog 2 ls.length - 1) +
        (((ls.take mid).map List.length).sum + ((ls.drop mid).map List.length).sum) =
        (ls.map List.length).sum * Nat.clog 2 ls.length := by
      rw [hsum_split, ← add_mul]
      have h1 : Nat.clog 2 ls.length - 1 + 1 = Nat.clog 2 ls.length := Nat.sub_add_cancel hclog_pos
      calc
        (((ls.take mid).map List.length).sum + ((ls.drop mid).map List.length).sum) *
            (Nat.clog 2 ls.length - 1) +
          (((ls.take mid).map List.length).sum + ((ls.drop mid).map List.length).sum)
          = (((ls.take mid).map List.length).sum + ((ls.drop mid).map List.length).sum) *
              (Nat.clog 2 ls.length - 1 + 1) := by ring
        _ = (((ls.take mid).map List.length).sum + ((ls.drop mid).map List.length).sum) *
              Nat.clog 2 ls.length := by rw [h1]
    omega

end CommitCompactionWithdrawal

section CumulativeAndSnapshot

/-- Combined per-band cumulative upper bound (screening + commit + compaction) from Appendix B
(`app:complexity`, lines 938–976), parameterized by fanout `T`, protected count `P`, releases `K`,
and total ingested keys `N`. -/
noncomputable def cumulativeCostBound (T P K N : ℕ) : ℝ :=
  (N : ℝ) * ((T - 1 : ℝ) * (Real.logb (T : ℝ) (K : ℝ) + 1) + (P : ℝ)) *
      (Real.logb 2 (N : ℝ) + 1) +
    (N : ℝ) * Real.logb 2 (N : ℝ) +
    (N : ℝ) * Real.logb (T : ℝ) (K : ℝ)

/-- **Cumulative complexity bound**: for fixed fanout `T ≥ 2` and bounded protected count `P`,
the combined screening + commit + compaction cost obeys `O(N log₂ N log_T K)` as `K, N → ∞`
(Abstract line 165; Appendix B, `app:complexity`, lines 969–976). -/
theorem cumulativeCostBound_isBigO {T : ℕ} (hT : 2 ≤ T) (P : ℕ) :
    (fun p : ℕ × ℕ => cumulativeCostBound T P p.1 p.2)
      =O[Filter.atTop ×ˢ Filter.atTop]
      (fun p : ℕ × ℕ => (p.2 : ℝ) * Real.logb 2 (p.2 : ℝ) * Real.logb (T : ℝ) (p.1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * (T : ℝ) + 2 * (P : ℝ) + 2, ?_⟩
  refine Filter.eventually_prod_iff.mpr
    ⟨fun K => T ≤ K, Filter.eventually_atTop.mpr ⟨T, fun _ h => h⟩,
     fun N => 2 ≤ N, Filter.eventually_atTop.mpr ⟨2, fun _ h => h⟩, fun {K} hK {N} hN => ?_⟩
  have h1T : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hlogK : (1 : ℝ) ≤ Real.logb (T : ℝ) (K : ℝ) := by
    rw [← Real.logb_self_eq_one h1T]
    exact Real.logb_le_logb_of_le h1T (by positivity) (by exact_mod_cast hK)
  have hlogN : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    rw [← Real.logb_self_eq_one h12]
    exact Real.logb_le_logb_of_le h12 (by positivity) (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hTpos : (0 : ℝ) ≤ (T : ℝ) - 1 := by linarith
  have hPpos : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  have hseg : (T - 1 : ℝ) * (Real.logb (T : ℝ) (K : ℝ) + 1) + (P : ℝ) ≤
      (2 * (T : ℝ) + (P : ℝ)) * Real.logb (T : ℝ) (K : ℝ) := by
    nlinarith
  have hprobe : Real.logb 2 (N : ℝ) + 1 ≤ 2 * Real.logb 2 (N : ℝ) := by linarith
  have hscreen :
      (N : ℝ) * ((T - 1 : ℝ) * (Real.logb (T : ℝ) (K : ℝ) + 1) + (P : ℝ)) *
        (Real.logb 2 (N : ℝ) + 1) ≤
      (4 * (T : ℝ) + 2 * (P : ℝ)) *
        ((N : ℝ) * Real.logb 2 (N : ℝ) * Real.logb (T : ℝ) (K : ℝ)) := by
    have hmul : ((T - 1 : ℝ) * (Real.logb (T : ℝ) (K : ℝ) + 1) + (P : ℝ)) *
        (Real.logb 2 (N : ℝ) + 1) ≤
        ((2 * (T : ℝ) + (P : ℝ)) * Real.logb (T : ℝ) (K : ℝ)) * (2 * Real.logb 2 (N : ℝ)) :=
      mul_le_mul hseg hprobe (by linarith) (by nlinarith)
    have := mul_le_mul_of_nonneg_left hmul hNpos
    linarith
  have hcommit : (N : ℝ) * Real.logb 2 (N : ℝ) ≤
      (N : ℝ) * Real.logb 2 (N : ℝ) * Real.logb (T : ℝ) (K : ℝ) := by
    nlinarith [mul_nonneg hNpos (show (0 : ℝ) ≤ Real.logb 2 (N : ℝ) by linarith)]
  have hcompact : (N : ℝ) * Real.logb (T : ℝ) (K : ℝ) ≤
      (N : ℝ) * Real.logb 2 (N : ℝ) * Real.logb (T : ℝ) (K : ℝ) := by
    nlinarith [mul_nonneg hNpos (show (0 : ℝ) ≤ Real.logb (T : ℝ) (K : ℝ) by linarith)]
  have hnonneg_lhs : 0 ≤ cumulativeCostBound T P K N := by
    unfold cumulativeCostBound
    have h1 : 0 ≤ (N : ℝ) * ((T - 1 : ℝ) * (Real.logb (T : ℝ) (K : ℝ) + 1) + (P : ℝ)) *
        (Real.logb 2 (N : ℝ) + 1) := by
      have : 0 ≤ (T - 1 : ℝ) * (Real.logb (T : ℝ) (K : ℝ) + 1) + (P : ℝ) := by nlinarith
      exact mul_nonneg (mul_nonneg hNpos this) (by linarith)
    have h2 : 0 ≤ (N : ℝ) * Real.logb 2 (N : ℝ) := mul_nonneg hNpos (by linarith)
    have h3 : 0 ≤ (N : ℝ) * Real.logb (T : ℝ) (K : ℝ) := mul_nonneg hNpos (by linarith)
    linarith
  have hnonneg_rhs : 0 ≤ (N : ℝ) * Real.logb 2 (N : ℝ) * Real.logb (T : ℝ) (K : ℝ) :=
    mul_nonneg (mul_nonneg hNpos (by linarith)) (by linarith)
  rw [Real.norm_of_nonneg hnonneg_lhs, Real.norm_of_nonneg hnonneg_rhs]
  unfold cumulativeCostBound
  linarith

/-- Cumulative work of repeated snapshot rebuilding across `K` equal-sized releases of size `m`,
assuming optimistic linear work `k * m` at release `k` (Abstract line 165; Appendix B, lines
977–981). -/
def snapshotRebuildCost (K m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, (k + 1) * m

/-- Closed form `2 * snapshotRebuildCost K m = m * K * (K + 1)`. -/
theorem two_mul_snapshotRebuildCost (K m : ℕ) :
    2 * snapshotRebuildCost K m = m * K * (K + 1) := by
  unfold snapshotRebuildCost
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Real-valued exact identity `snapshotRebuildCost K m = N * (K + 1) / 2` where `N = m * K`,
giving tight two-sided `Θ(K * N)` bounds `(1/2) K N ≤ snapshotRebuildCost K m ≤ K N` for `K ≥ 1`
(Appendix B, `app:complexity`, lines 977–981). -/
theorem snapshotRebuildCost_bounds {K m : ℕ} (hK : 1 ≤ K) :
    let N : ℝ := (m * K : ℕ)
    (snapshotRebuildCost K m : ℝ) = N * ((K : ℝ) + 1) / 2 ∧
      (1 / 2 : ℝ) * ((K : ℝ) * N) ≤ (snapshotRebuildCost K m : ℝ) ∧
      (snapshotRebuildCost K m : ℝ) ≤ (K : ℝ) * N := by
  intro N
  have h2 : (2 : ℝ) * (snapshotRebuildCost K m : ℝ) = (m : ℝ) * (K : ℝ) * ((K : ℝ) + 1) := by
    exact_mod_cast two_mul_snapshotRebuildCost K m
  have hN : N = (m : ℝ) * (K : ℝ) := by simp [N]
  have heq : (snapshotRebuildCost K m : ℝ) = N * ((K : ℝ) + 1) / 2 := by
    rw [hN]; linarith
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]; nlinarith
  · rw [heq]; nlinarith

/-- Concrete non-degenerate witness for the tiered compaction state machine at fanout `T = 4`,
`K = 10` arrivals (`P = 1` protected, `9 = 2 * 4 + 1` unprotected), verifying base-4 digit
counts `(1, 2)` at levels `(0, 1)`, rest live-segment count `4`, and exact level-1 weight `4`. -/
theorem complexity_nonvacuity_witness :
    let l1 : TierSeg := { level := 1, weight := 4, protectedSeg := false }
    let l0u : TierSeg := { level := 0, weight := 1, protectedSeg := false }
    let l0p : TierSeg := { level := 0, weight := 1, protectedSeg := true }
    let state : List TierSeg := [l0p, l0u, l1, l1]
    TierReachable 4 state ∧
      AtRest 4 state ∧
      totalArrivals state = 10 ∧
      protectedCount state = 1 ∧
      unprotectedLevelCount state 0 = 1 ∧
      unprotectedLevelCount state 1 = 2 := by
  intro l1 l0u l0p state
  have h0 : TierReachable 4 [] := .empty
  have h4 : TierReachable 4 [l0u, l0u, l0u, l0u] :=
    .arrive false (.arrive false (.arrive false (.arrive false h0)))
  have h5 : TierReachable 4 [l1] :=
    .merge (chosen := [l0u, l0u, l0u, l0u]) (rest := []) (ℓ := 0) h4 List.Perm.rfl rfl
      (by intro seg hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
  have h9 : TierReachable 4 [l0u, l0u, l0u, l0u, l1] :=
    .arrive false (.arrive false (.arrive false (.arrive false h5)))
  have h10 : TierReachable 4 [l1, l1] :=
    .merge (chosen := [l0u, l0u, l0u, l0u]) (rest := [l1]) (ℓ := 0) h9 List.Perm.rfl rfl
      (by intro seg hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
  have hstate : TierReachable 4 state := .arrive true (.arrive false h10)
  refine ⟨hstate, ?_, rfl, rfl, rfl, rfl⟩
  intro ℓ
  match ℓ with
  | 0 => decide
  | 1 => decide
  | ℓ + 2 =>
    simp [state, l1, l0u, l0p, unprotectedLevelCount]

end CumulativeAndSnapshot

end Papers.arxiv_2608_28622
