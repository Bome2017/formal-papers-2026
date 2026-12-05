module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Cslib.Algorithms.Lean.TimeM
public import Cslib.Probability.PMF
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2606_09785.PrimMST

import CslibFrontier.Probability.Concentration
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Log

/-!
# Randomized Approximate Hamming Minimum Spanning Tree (`thm:mstalg`)

This module proves Theorem `thm:mstalg` (Kowaluk, Lingas, and Persson `[KLP26]`) unconditionally
under standard Lean axioms: for any `n ≥ 2`, any `n` binary vectors `X : Fin n → Fin n → Bool`,
and any `0 < ε < 1 / 2`, there is a randomized algorithm in `PMF (TimeM ℕ (SimpleGraph (Fin n)))`
running in deterministic `O(n ^ 2 * log n / ε ^ 2)` ticks that outputs a spanning tree `T` on
`Fin n` whose Hamming weight is at most `((1 + ε) / (1 - ε))` times the minimum Hamming spanning
tree weight, with probability at least `1 - 1 / n`.
-/

namespace Papers.arxiv_2606_09785

open Cslib.Algorithms.Lean

public section

/-! ### 2. `O(n ^ 2)` Radix-Partition First-Difference Matrix -/

section RadixLCP

private def recordPairsRow {n : ℕ} (u : Fin n) (t : ℕ) :
    List (Fin n) → (Fin n → Fin n → ℕ) → TimeM ℕ (Fin n → Fin n → ℕ)
  | [], mat => pure mat
  | v :: vs, mat => do
    TimeM.tick 1
    let mat' : Fin n → Fin n → ℕ :=
      fun x y ↦ if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then t else mat x y
    recordPairsRow u t vs mat'

private lemma recordPairsRow_time {n : ℕ} (u : Fin n) (t : ℕ) (B1 : List (Fin n))
    (mat : Fin n → Fin n → ℕ) :
    (recordPairsRow u t B1 mat).time = B1.length := by
  induction B1 generalizing mat with
  | nil => simp [recordPairsRow]
  | cons v vs ih => simp [recordPairsRow, ih, Nat.add_comm]

private lemma recordPairsRow_ret {n : ℕ} (u : Fin n) (t : ℕ) (B1 : List (Fin n))
    (mat : Fin n → Fin n → ℕ) (x y : Fin n) :
    (recordPairsRow u t B1 mat).ret x y =
      if (x = u ∧ y ∈ B1) ∨ (x ∈ B1 ∧ y = u) then t else mat x y := by
  induction B1 generalizing mat with
  | nil => simp [recordPairsRow]
  | cons v vs ih =>
    simp only [recordPairsRow, TimeM.ret_bind, ih, List.mem_cons]
    by_cases h1 : (x = u ∧ y ∈ vs) ∨ (x ∈ vs ∧ y = u)
    · have h2 : (x = u ∧ (y = v ∨ y ∈ vs)) ∨ ((x = v ∨ x ∈ vs) ∧ y = u) := by tauto
      simp only [h1, h2, ↓reduceIte]
    · by_cases h3 : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
      · have h2 : (x = u ∧ (y = v ∨ y ∈ vs)) ∨ ((x = v ∨ x ∈ vs) ∧ y = u) := by tauto
        simp only [h1, h2, h3, ↓reduceIte]
      · have h2 : ¬ ((x = u ∧ (y = v ∨ y ∈ vs)) ∨ ((x = v ∨ x ∈ vs) ∧ y = u)) := by tauto
        simp only [h1, h2, h3, ↓reduceIte]

private def recordPairs {n : ℕ} (B1 : List (Fin n)) (t : ℕ) :
    List (Fin n) → (Fin n → Fin n → ℕ) → TimeM ℕ (Fin n → Fin n → ℕ)
  | [], mat => pure mat
  | u :: us, mat => do
    let mat' ← recordPairsRow u t B1 mat
    recordPairs B1 t us mat'

private lemma recordPairs_time {n : ℕ} (B0 B1 : List (Fin n)) (t : ℕ)
    (mat : Fin n → Fin n → ℕ) :
    (recordPairs B1 t B0 mat).time = B0.length * B1.length := by
  induction B0 generalizing mat with
  | nil => simp [recordPairs]
  | cons u us ih =>
    simp only [recordPairs, TimeM.time_bind, recordPairsRow_time, ih, List.length_cons]
    ring

private lemma recordPairs_ret {n : ℕ} (B0 B1 : List (Fin n)) (t : ℕ)
    (mat : Fin n → Fin n → ℕ) (x y : Fin n) :
    (recordPairs B1 t B0 mat).ret x y =
      if (x ∈ B0 ∧ y ∈ B1) ∨ (x ∈ B1 ∧ y ∈ B0) then t else mat x y := by
  induction B0 generalizing mat with
  | nil => simp [recordPairs]
  | cons u us ih =>
    simp only [recordPairs, TimeM.ret_bind, ih, recordPairsRow_ret, List.mem_cons]
    by_cases h1 : (x ∈ us ∧ y ∈ B1) ∨ (x ∈ B1 ∧ y ∈ us)
    · have h2 : ((x = u ∨ x ∈ us) ∧ y ∈ B1) ∨ (x ∈ B1 ∧ (y = u ∨ y ∈ us)) := by tauto
      simp only [h1, h2, ↓reduceIte]
    · by_cases h3 : (x = u ∧ y ∈ B1) ∨ (x ∈ B1 ∧ y = u)
      · have h2 : ((x = u ∨ x ∈ us) ∧ y ∈ B1) ∨ (x ∈ B1 ∧ (y = u ∨ y ∈ us)) := by tauto
        simp only [h1, h2, h3, ↓reduceIte]
      · have h2 : ¬ (((x = u ∨ x ∈ us) ∧ y ∈ B1) ∨ (x ∈ B1 ∧ (y = u ∨ y ∈ us))) := by tauto
        simp only [h1, h2, h3, ↓reduceIte]

private def splitBuckets {n : ℕ} (X : Fin n → Fin n → Bool) (coord : Fin n) (t : ℕ) :
    List (List (Fin n)) → (Fin n → Fin n → ℕ) →
      TimeM ℕ (List (List (Fin n)) × (Fin n → Fin n → ℕ))
  | [], mat => pure ([], mat)
  | B :: rest, mat => do
    TimeM.tick B.length
    let B0 := B.filter fun u ↦ !(X u coord)
    let B1 := B.filter fun u ↦ X u coord
    let mat' ← recordPairs B1 t B0 mat
    let (restB, mat'') ← splitBuckets X coord t rest mat'
    let headB := (if B0.isEmpty then [] else [B0]) ++ (if B1.isEmpty then [] else [B1])
    pure (headB ++ restB, mat'')

private def sumLen {α : Type*} (L : List (List α)) : ℕ :=
  (L.map List.length).sum

private def sumSq {α : Type*} (L : List (List α)) : ℕ :=
  (L.map fun B ↦ B.length ^ 2).sum

private lemma list_length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter fun x ↦ !(p x)).length + (l.filter p).length = l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases ha : p a <;> simp [ha] <;> omega

private lemma splitBuckets_time_potential {n : ℕ} (X : Fin n → Fin n → Bool) (coord : Fin n)
    (t : ℕ) (buckets : List (List (Fin n))) (mat : Fin n → Fin n → ℕ) :
    let res := splitBuckets X coord t buckets mat
    sumLen res.ret.1 = sumLen buckets ∧
    2 * res.time + sumSq res.ret.1 = 2 * sumLen buckets + sumSq buckets := by
  induction buckets generalizing mat with
  | nil => simp [splitBuckets, sumLen, sumSq]
  | cons B rest ih =>
    simp only [splitBuckets, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
      TimeM.ret_pure, recordPairs_time, add_zero]
    let B0 := B.filter fun u ↦ !(X u coord)
    let B1 := B.filter fun u ↦ X u coord
    have hlenB : B0.length + B1.length = B.length :=
      list_length_filter_add_not B (fun u ↦ X u coord)
    have hheadLen : sumLen ((if B0.isEmpty then [] else [B0]) ++
        (if B1.isEmpty then [] else [B1])) = B0.length + B1.length := by
      cases h0 : B0 <;> cases h1 : B1 <;> simp [sumLen]
    have hheadSq : sumSq ((if B0.isEmpty then [] else [B0]) ++
        (if B1.isEmpty then [] else [B1])) = B0.length ^ 2 + B1.length ^ 2 := by
      cases h0 : B0 <;> cases h1 : B1 <;> simp [sumSq]
    obtain ⟨ihLen, ihPot⟩ := ih (recordPairs B1 t B0 mat).ret
    have hAppLen : ∀ L₁ L₂ : List (List (Fin n)), sumLen (L₁ ++ L₂) = sumLen L₁ + sumLen L₂ :=
      fun L₁ L₂ ↦ by simp [sumLen]
    have hAppSq : ∀ L₁ L₂ : List (List (Fin n)), sumSq (L₁ ++ L₂) = sumSq L₁ + sumSq L₂ :=
      fun L₁ L₂ ↦ by simp [sumSq]
    constructor
    · rw [hAppLen, hheadLen, ihLen]
      simp only [sumLen, List.map_cons, List.sum_cons]
      omega
    · rw [hAppSq, hheadSq]
      simp only [sumLen, sumSq, List.map_cons, List.sum_cons] at ihPot ⊢
      have hsq : B.length ^ 2 = B0.length ^ 2 + B1.length ^ 2 + 2 * (B0.length * B1.length) := by
        rw [← hlenB]; ring
      dsimp only [B0, B1] at ihPot hsq ⊢
      omega

private lemma splitBuckets_spec {n : ℕ} (X : Fin n → Fin n → Bool) (coord : Fin n) (t : ℕ)
    (buckets : List (List (Fin n))) (mat : Fin n → Fin n → ℕ) :
    let res := splitBuckets X coord t buckets mat
    (∀ x y : Fin n, (∃ B' ∈ res.ret.1, x ∈ B' ∧ y ∈ B') ↔
      (∃ B ∈ buckets, x ∈ B ∧ y ∈ B) ∧ X x coord = X y coord) ∧
    (∀ x y : Fin n, res.ret.2 x y =
      if (∃ B ∈ buckets, x ∈ B ∧ y ∈ B) ∧ X x coord ≠ X y coord then t else mat x y) := by
  induction buckets generalizing mat with
  | nil =>
    simp [splitBuckets]
  | cons B rest ih =>
    simp only [splitBuckets, TimeM.ret_bind, TimeM.ret_pure]
    let B0 := B.filter fun u ↦ !(X u coord)
    let B1 := B.filter fun u ↦ X u coord
    obtain ⟨ihB, ihM⟩ := ih (recordPairs B1 t B0 mat).ret
    constructor
    · intro x y
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro ⟨C, hC, hxC, hyC⟩
        rcases hC with (hC0 | hC1) | hCrest
        · split_ifs at hC0
          · cases hC0
          · rw [List.mem_singleton] at hC0
            subst hC0
            have hx0 := List.mem_filter.mp hxC
            have hy0 := List.mem_filter.mp hyC
            refine ⟨⟨B, Or.inl rfl, hx0.1, hy0.1⟩, ?_⟩
            cases h1 : X x coord <;> cases h2 : X y coord <;> simp_all
        · split_ifs at hC1
          · cases hC1
          · rw [List.mem_singleton] at hC1
            subst hC1
            have hx1 := List.mem_filter.mp hxC
            have hy1 := List.mem_filter.mp hyC
            refine ⟨⟨B, Or.inl rfl, hx1.1, hy1.1⟩, ?_⟩
            rw [hx1.2, hy1.2]
        · obtain ⟨⟨D, hD, hxD, hyD⟩, heq⟩ := (ihB x y).mp ⟨C, hCrest, hxC, hyC⟩
          exact ⟨⟨D, Or.inr hD, hxD, hyD⟩, heq⟩
      · rintro ⟨⟨D, rfl | hD, hxD, hyD⟩, heq⟩
        · cases hxx : X x coord
          · have hx0 : x ∈ B0 := List.mem_filter.mpr ⟨hxD, by simp [hxx]⟩
            have hy0 : y ∈ B0 := List.mem_filter.mpr ⟨hyD, by simp [← heq, hxx]⟩
            have hne : B0.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hx0)
            have hmem0 : B0 ∈ (if B0.isEmpty = true then [] else [B0]) := by
              simp [hne]
            exact ⟨B0, Or.inl (Or.inl hmem0), hx0, hy0⟩
          · have hx1 : x ∈ B1 := List.mem_filter.mpr ⟨hxD, by simp [hxx]⟩
            have hy1 : y ∈ B1 := List.mem_filter.mpr ⟨hyD, by simp [← heq, hxx]⟩
            have hne : B1.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hx1)
            have hmem1 : B1 ∈ (if B1.isEmpty = true then [] else [B1]) := by
              simp [hne]
            exact ⟨B1, Or.inl (Or.inr hmem1), hx1, hy1⟩
        · obtain ⟨C, hC, hxC, hyC⟩ := (ihB x y).mpr ⟨⟨D, hD, hxD, hyD⟩, heq⟩
          exact ⟨C, Or.inr hC, hxC, hyC⟩
    · intro x y
      rw [ihM x y, recordPairs_ret]
      have hB01 : ((x ∈ B0 ∧ y ∈ B1) ∨ (x ∈ B1 ∧ y ∈ B0)) ↔
          (x ∈ B ∧ y ∈ B) ∧ X x coord ≠ X y coord := by
        simp only [B0, B1, List.mem_filter, Bool.not_eq_true']
        cases hx : X x coord <;> cases hy : X y coord <;> simp
      have htot_iff : ((∃ D ∈ B :: rest, x ∈ D ∧ y ∈ D) ∧ X x coord ≠ X y coord) ↔
          (((∃ C ∈ rest, x ∈ C ∧ y ∈ C) ∧ X x coord ≠ X y coord) ∨
            ((x ∈ B ∧ y ∈ B) ∧ X x coord ≠ X y coord)) := by
        constructor
        · rintro ⟨⟨D, hD, hxD, hyD⟩, hne⟩
          rcases List.mem_cons.mp hD with rfl | hD'
          · exact Or.inr ⟨⟨hxD, hyD⟩, hne⟩
          · exact Or.inl ⟨⟨D, hD', hxD, hyD⟩, hne⟩
        · rintro (⟨⟨C, hC, h⟩, hne⟩ | ⟨h, hne⟩)
          · exact ⟨⟨C, List.mem_cons_of_mem _ hC, h⟩, hne⟩
          · exact ⟨⟨B, List.mem_cons_self .., h⟩, hne⟩
      by_cases h1 : (∃ C ∈ rest, x ∈ C ∧ y ∈ C) ∧ X x coord ≠ X y coord
      · have htot : (∃ D ∈ B :: rest, x ∈ D ∧ y ∈ D) ∧ X x coord ≠ X y coord :=
          htot_iff.mpr (Or.inl h1)
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true htot)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        by_cases h2 : (x ∈ B ∧ y ∈ B) ∧ X x coord ≠ X y coord
        · have htot : (∃ D ∈ B :: rest, x ∈ D ∧ y ∈ D) ∧ X x coord ≠ X y coord :=
            htot_iff.mpr (Or.inr h2)
          rw [ite_eq_left_of_eq_true _ _ (eq_true (hB01.mpr h2)),
            ite_eq_left_of_eq_true _ _ (eq_true htot)]
        · have htot : ¬ ((∃ D ∈ B :: rest, x ∈ D ∧ y ∈ D) ∧ X x coord ≠ X y coord) :=
            fun h ↦ (htot_iff.mp h).elim h1 h2
          rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hB01.mp h2)),
            ite_eq_right_of_eq_false _ _ (eq_false htot)]

private def radixLCPLoop {n : ℕ} (X : Fin n → Fin n → Bool) (c : Fin n → Fin n) :
    (t : ℕ) → t ≤ n → List (List (Fin n)) → (Fin n → Fin n → ℕ) →
      TimeM ℕ (List (List (Fin n)) × (Fin n → Fin n → ℕ))
  | 0, _, buckets, mat => pure (buckets, mat)
  | t + 1, ht, buckets, mat => do
    let (b', m') ← radixLCPLoop X c t (by omega) buckets mat
    splitBuckets X (c ⟨t, ht⟩) t b' m'

/-- **`O(n ^ 2)` radix-partition first-difference matrix algorithm (`radixLCPTimeM`)**:
given `X : Fin n → Fin n → Bool` and a sequence of `n` coordinates `c : Fin n → Fin n`, computes
for all `(u, v) : Fin n × Fin n` the first index `t < n` where `X u (c t) ≠ X v (c t)` (or `n`
if they agree on all `n` sampled coordinates), in at most `2 * n ^ 2` ticks. -/
def radixLCPTimeM {n : ℕ} (X : Fin n → Fin n → Bool) (c : Fin n → Fin n) :
    TimeM ℕ (Fin n → Fin n → ℕ) := do
  let (_, mat) ← radixLCPLoop X c n le_rfl [List.finRange n] (fun _ _ ↦ n)
  pure mat

/-- Running time of `radixLCPTimeM`: at most `2 * n ^ 2` ticks. -/
theorem radixLCPTimeM_time_le {n : ℕ} (X : Fin n → Fin n → Bool) (c : Fin n → Fin n) :
    (radixLCPTimeM X c).time ≤ 2 * n ^ 2 := by
  have hloop : ∀ (t : ℕ) (ht : t ≤ n),
      let res := radixLCPLoop X c t ht [List.finRange n] (fun _ _ ↦ n)
      sumLen res.ret.1 = n ∧ 2 * res.time + sumSq res.ret.1 = 2 * t * n + n ^ 2 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [radixLCPLoop, sumLen, sumSq]
    | succ t ih =>
      intro ht
      obtain ⟨ihLen, ihPot⟩ := ih (by omega)
      have hsp := splitBuckets_time_potential X (c ⟨t, ht⟩) t
        (radixLCPLoop X c t (by omega) [List.finRange n] (fun _ _ ↦ n)).ret.1
        (radixLCPLoop X c t (by omega) [List.finRange n] (fun _ _ ↦ n)).ret.2
      simp only [radixLCPLoop, TimeM.time_bind, TimeM.ret_bind]
      constructor
      · rw [hsp.1, ihLen]
      · linarith [hsp.2]
  obtain ⟨_, hpot⟩ := hloop n le_rfl
  simp only [radixLCPTimeM, TimeM.time_bind, TimeM.time_pure, add_zero]
  have h2sq : 2 * n * n = 2 * n ^ 2 := by ring
  omega

/-- Correctness of `radixLCPTimeM`: for any `k ≤ n` and any `u, v : Fin n`,
`k ≤ (radixLCPTimeM X c).ret u v` if and only if `X u (c j) = X v (c j)` for every `j < k`. -/
theorem radixLCPTimeM_ge_iff {n : ℕ} (X : Fin n → Fin n → Bool) (c : Fin n → Fin n)
    (u v : Fin n) {k : ℕ} (hk : k ≤ n) :
    k ≤ (radixLCPTimeM X c).ret u v ↔
      ∀ j : Fin n, j.1 < k → X u (c j) = X v (c j) := by
  have hloop : ∀ (t : ℕ) (ht : t ≤ n),
      let res := radixLCPLoop X c t ht [List.finRange n] (fun _ _ ↦ n)
      (∀ x y : Fin n, (∃ B ∈ res.ret.1, x ∈ B ∧ y ∈ B) ↔
        ∀ j : Fin n, j.1 < t → X x (c j) = X y (c j)) ∧
      (∀ x y : Fin n, ∀ m ≤ t,
        (m ≤ res.ret.2 x y ↔ ∀ j : Fin n, j.1 < m → X x (c j) = X y (c j))) ∧
      (∀ x y : Fin n, (∀ j : Fin n, j.1 < t → X x (c j) = X y (c j)) → res.ret.2 x y = n) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun x y ↦ by simp [radixLCPLoop], fun x y m hm ↦ by
          have hm0 : m = 0 := by omega
          subst hm0; simp [radixLCPLoop],
        fun x y _ ↦ rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨ihSame, ihGe, ihEqN⟩ := ih (by omega)
      have hsp := splitBuckets_spec X (c ⟨t, ht⟩) t
        (radixLCPLoop X c t (by omega) [List.finRange n] (fun _ _ ↦ n)).ret.1
        (radixLCPLoop X c t (by omega) [List.finRange n] (fun _ _ ↦ n)).ret.2
      simp only [radixLCPLoop, TimeM.ret_bind]
      refine ⟨?_, ?_, ?_⟩
      · intro x y
        rw [hsp.1 x y, ihSame x y]
        constructor
        · rintro ⟨hprev, hnow⟩ j hj
          by_cases hlt : j.1 < t
          · exact hprev j hlt
          · have hj_eq : j = ⟨t, ht⟩ := Fin.ext (by change j.1 = t; omega)
            rw [hj_eq]; exact hnow
        · intro hall
          exact ⟨fun j hj ↦ hall j (by omega), hall ⟨t, ht⟩ (Nat.lt_succ_self t)⟩
      · intro x y m hm
        rw [hsp.2 x y]
        split_ifs with hdiff
        · rw [ihSame x y] at hdiff
          constructor
          · intro hmt j hj
            exact hdiff.1 j (by omega)
          · intro hall
            by_contra hgt
            have ht_lt : t < m := by omega
            exact hdiff.2 (hall ⟨t, ht⟩ ht_lt)
        · rw [ihSame x y] at hdiff
          by_cases hmt : m ≤ t
          · exact ihGe x y m hmt
          · have hm_eq : m = t + 1 := by omega
            subst hm_eq
            constructor
            · intro hle j hj
              have hprev : ∀ j' : Fin n, j'.1 < t → X x (c j') = X y (c j') :=
                (ihGe x y t le_rfl).mp (by omega)
              by_cases hlt : j.1 < t
              · exact hprev j hlt
              · have hj_eq : j = ⟨t, ht⟩ := Fin.ext (by change j.1 = t; omega)
                rw [hj_eq]
                by_contra hne
                exact hdiff ⟨hprev, hne⟩
            · intro hall
              have hprev : ∀ j' : Fin n, j'.1 < t → X x (c j') = X y (c j') :=
                fun j' hj' ↦ hall j' (by omega)
              rw [ihEqN x y hprev]; omega
      · intro x y hall
        rw [hsp.2 x y]
        have hprev : ∀ j' : Fin n, j'.1 < t → X x (c j') = X y (c j') :=
          fun j' hj' ↦ hall j' (by omega)
        have hnow : X x (c ⟨t, ht⟩) = X y (c ⟨t, ht⟩) := hall ⟨t, ht⟩ (Nat.lt_succ_self t)
        have hnot : ¬ ((∃ B ∈ (radixLCPLoop X c t (by omega) [List.finRange n]
              (fun _ _ ↦ n)).ret.1, x ∈ B ∧ y ∈ B) ∧
            X x (c ⟨t, ht⟩) ≠ X y (c ⟨t, ht⟩)) := fun h ↦ h.2 hnow
        simp only [hnot, ↓reduceIte]
        exact ihEqN x y hprev
  exact (hloop n le_rfl).2.1 u v k hk

end RadixLCP

/-! ### 3. Dyadic-Scale Survival Estimator and Theorem `thm:mstalg` -/

section ApproxHammingMST

/-- Number of independent coordinate-sequence trials for `(1 ± ε)`-accurate dyadic survival
estimation across all pairs `(u, v)` and all `O(log n)` dyadic scales. -/
noncomputable def mstTrialCount (n : ℕ) (ε : ℝ) : ℕ :=
  ⌈8 * Real.log (4 * (n : ℝ) ^ 3) / (ε / 22) ^ 2⌉₊ + 1

private def lcpBin (sMax t : ℕ) : Fin (sMax + 2) :=
  if t = 0 then ⟨0, by omega⟩ else ⟨min (Nat.log 2 t + 1) (sMax + 1), by omega⟩

private lemma le_lcpBin_iff {sMax t : ℕ} (s : Fin (sMax + 1)) :
    2 ^ s.1 ≤ t ↔ s.1 + 1 ≤ (lcpBin sMax t).1 := by
  dsimp only [lcpBin]
  split_ifs with ht
  · subst ht
    have hpow : 1 ≤ 2 ^ s.1 := Nat.one_le_pow s.1 2 (by norm_num)
    change 2 ^ s.1 ≤ 0 ↔ s.1 + 1 ≤ 0; omega
  · simp only [le_min_iff]
    have hs : s.1 + 1 ≤ sMax + 1 := by omega
    simp only [hs, and_true, Nat.add_le_add_iff_right]
    exact (Nat.le_log_iff_pow_le (by norm_num) ht).symm

private def accumHistTimeM {n R : ℕ} (X : Fin n → Fin n → Bool) (ω : Fin R → (Fin n → Fin n)) :
    (r : ℕ) → r ≤ R → (Fin n → Fin n → Fin (Nat.log 2 n + 2) → ℕ) →
      TimeM ℕ (Fin n → Fin n → Fin (Nat.log 2 n + 2) → ℕ)
  | 0, _, hist => pure hist
  | r + 1, hr, hist => do
    let hist' ← accumHistTimeM X ω r (by omega) hist
    let mat ← radixLCPTimeM X (ω ⟨r, hr⟩)
    TimeM.tick (n ^ 2)
    pure fun u v b ↦
      hist' u v b + if lcpBin (Nat.log 2 n) (mat u v) = b then 1 else 0

private lemma accumHistTimeM_time_le {n R : ℕ} (X : Fin n → Fin n → Bool)
    (ω : Fin R → (Fin n → Fin n)) :
    ∀ (r : ℕ) (hr : r ≤ R) (hist : Fin n → Fin n → Fin (Nat.log 2 n + 2) → ℕ),
      (accumHistTimeM X ω r hr hist).time ≤ 3 * r * n ^ 2 := by
  intro r
  induction r with
  | zero => intro _ hist; simp [accumHistTimeM]
  | succ r ih =>
    intro hr hist
    simp only [accumHistTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    have h1 := ih (by omega) hist
    have h2 := radixLCPTimeM_time_le X (ω ⟨r, hr⟩)
    nlinarith

private lemma accumHistTimeM_ret {n R : ℕ} (X : Fin n → Fin n → Bool)
    (ω : Fin R → (Fin n → Fin n)) :
    ∀ (r : ℕ) (hr : r ≤ R) (u v : Fin n) (b : Fin (Nat.log 2 n + 2)),
      (accumHistTimeM X ω r hr (fun _ _ _ ↦ 0)).ret u v b =
        ((Finset.univ : Finset (Fin R)).filter fun i ↦
          i.1 < r ∧ lcpBin (Nat.log 2 n) ((radixLCPTimeM X (ω i)).ret u v) = b).card := by
  intro r
  induction r with
  | zero =>
    intro _ u v b
    simp [accumHistTimeM]
  | succ r ih =>
    intro hr u v b
    simp only [accumHistTimeM, TimeM.ret_bind, TimeM.ret_pure, ih (by omega) u v b]
    let ir : Fin R := ⟨r, hr⟩
    have hsplit : (Finset.univ.filter fun i : Fin R ↦
        i.1 < r + 1 ∧ lcpBin (Nat.log 2 n) ((radixLCPTimeM X (ω i)).ret u v) = b) =
        (if lcpBin (Nat.log 2 n) ((radixLCPTimeM X (ω ir)).ret u v) = b then
          insert ir (Finset.univ.filter fun i : Fin R ↦
            i.1 < r ∧ lcpBin (Nat.log 2 n) ((radixLCPTimeM X (ω i)).ret u v) = b)
        else
          Finset.univ.filter fun i : Fin R ↦
            i.1 < r ∧ lcpBin (Nat.log 2 n) ((radixLCPTimeM X (ω i)).ret u v) = b) := by
      split_ifs with h
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hlt, hb⟩
          by_cases heq : i = ir
          · exact Or.inl heq
          · have hlt' : i.1 < r := by
              have : i.1 ≠ r := fun h' ↦ heq (Fin.ext h')
              omega
            exact Or.inr ⟨hlt', hb⟩
        · rintro (rfl | ⟨hlt, hb⟩)
          · exact ⟨Nat.lt_succ_self r, h⟩
          · exact ⟨by omega, hb⟩
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hb⟩
          refine ⟨?_, hb⟩
          by_contra hge
          have heq : i = ir := Fin.ext (by change i.1 = r; omega)
          exact h (heq ▸ hb)
        · rintro ⟨hlt, hb⟩
          exact ⟨by omega, hb⟩
    rw [hsplit]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem]
      simp [ir]
    · simp

private noncomputable def estDistFromSurv {n R : ℕ} (surv : Fin (Nat.log 2 n + 1) → ℕ) : ℝ :=
  let sMax := Nat.log 2 n
  let pHat : Fin (sMax + 1) → ℝ := fun s ↦ (surv s : ℝ) / (R : ℝ)
  let goodScales : Finset (Fin (sMax + 1)) :=
    Finset.univ.filter fun s ↦ (1 / 2 : ℝ) ≤ pHat s
  let sStar : Fin (sMax + 1) :=
    if h : goodScales.Nonempty then goodScales.max' h else ⟨0, Nat.zero_lt_succ _⟩
  (n : ℝ) * (1 - (pHat sStar) ^ (1 / ((2 ^ sStar.1 : ℕ) : ℝ)))

/-- Deterministic `TimeM ℕ` algorithm computing an approximate Hamming MST from `R` sampled
coordinate sequences `ω : Fin R → (Fin n → Fin n)`. -/
noncomputable def approxMSTFromSamplesTimeM {n : ℕ} (hn : 2 ≤ n) (X : Fin n → Fin n → Bool)
    (ε : ℝ) (ω : Fin (mstTrialCount n ε) → (Fin n → Fin n)) :
    TimeM ℕ (SimpleGraph (Fin n)) := do
  let R := mstTrialCount n ε
  let sMax := Nat.log 2 n
  let hist ← accumHistTimeM X ω R le_rfl (fun _ _ _ ↦ 0)
  TimeM.tick (2 * n ^ 2 * (sMax + 2))
  let surv : Fin n → Fin n → Fin (sMax + 1) → ℕ := fun u v s ↦
    ∑ b ∈ (Finset.univ.filter fun b : Fin (sMax + 2) ↦ s.1 + 1 ≤ b.1), hist u v b
  let dHat : Fin n → Fin n → ℝ := fun u v ↦ estDistFromSurv (n := n) (R := R) (surv u v)
  primMSTTimeM (by omega : 1 ≤ n) dHat

/-- Deterministic worst-case tick bound for `approxMSTFromSamplesTimeM`. -/
theorem approxMSTFromSamplesTimeM_time_le {n : ℕ} (hn : 2 ≤ n) (X : Fin n → Fin n → Bool)
    (ε : ℝ) (ω : Fin (mstTrialCount n ε) → (Fin n → Fin n)) :
    (approxMSTFromSamplesTimeM hn X ε ω).time ≤
      3 * mstTrialCount n ε * n ^ 2 + 2 * n ^ 2 * (Nat.log 2 n + 2) + 2 * n ^ 2 := by
  simp only [approxMSTFromSamplesTimeM, TimeM.time_bind, TimeM.time_tick]
  have h1 := accumHistTimeM_time_le X ω (mstTrialCount n ε) le_rfl (fun _ _ _ ↦ 0)
  have h2 := primMSTTimeM_time_le (by omega : 1 ≤ n)
    (fun u v ↦ estDistFromSurv (n := n) (R := mstTrialCount n ε) (fun s ↦
      ∑ b ∈ Finset.univ.filter (fun b : Fin (Nat.log 2 n + 2) ↦ s.1 + 1 ≤ b.1),
        (accumHistTimeM X ω (mstTrialCount n ε) le_rfl (fun _ _ _ ↦ 0)).ret u v b))
  omega

/-- Randomized approximate Hamming MST algorithm in `PMF (TimeM ℕ (SimpleGraph (Fin n)))`:
samples `R = mstTrialCount n ε` i.i.d. uniform coordinate sequences and runs
`approxMSTFromSamplesTimeM`. -/
noncomputable def approxHammingMSTAlg {n : ℕ} (hn : 2 ≤ n) (X : Fin n → Fin n → Bool) (ε : ℝ) :
    PMF (TimeM ℕ (SimpleGraph (Fin n))) :=
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin (mstTrialCount n ε) → (Fin n → Fin n))).map
    (approxMSTFromSamplesTimeM hn X ε)

private lemma rpow_inv_lipschitz_on_quarter {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx : 1 / 4 ≤ x) (hy : 1 / 4 ≤ y) :
    |x ^ (1 / (k : ℝ)) - y ^ (1 / (k : ℝ))| ≤ (4 / (k : ℝ)) * |x - y| := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hinv_pos : 0 < 1 / (k : ℝ) := by positivity
  have hinv_le : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; exact hk1
  suffices h : ∀ a b : ℝ, 1 / 4 ≤ a → a ≤ b →
      |b ^ (1 / (k : ℝ)) - a ^ (1 / (k : ℝ))| ≤ (4 / (k : ℝ)) * (b - a) by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm]
      exact h x y hx hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h y x hy hyx
  intro a b ha hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have ha_pos : 0 < a := by linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 / (k : ℝ))) (Set.Icc a b) := fun t ht ↦
      (Real.continuousAt_rpow_const t (1 / (k : ℝ))
        (Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo a b,
        HasDerivAt (fun t : ℝ ↦ t ^ (1 / (k : ℝ))) ((1 / (k : ℝ)) * t ^ (1 / (k : ℝ) - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (p := 1 / (k : ℝ)) (Or.inl (lt_trans ha_pos ht.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 / (k : ℝ)))
      (fun t ↦ (1 / (k : ℝ)) * t ^ (1 / (k : ℝ) - 1)) hlt hcont hderiv
    have hξ_ge : 1 / 4 ≤ ξ := le_trans ha hξ.1.le
    have hξ_pos : 0 < ξ := by linarith
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have heq : b ^ (1 / (k : ℝ)) - a ^ (1 / (k : ℝ)) =
        (1 / (k : ℝ)) * ξ ^ (1 / (k : ℝ) - 1) * (b - a) := by
      have := (eq_div_iff hba_pos.ne').mp hslope
      linarith
    have hpow_le : ξ ^ (1 / (k : ℝ) - 1) ≤ 4 := by
      by_cases hξ1 : 1 ≤ ξ
      · have hle1 : ξ ^ (1 / (k : ℝ) - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hξ1 (by linarith)
        linarith
      · have hξ_lt1 : ξ ≤ 1 := le_of_not_ge hξ1
        have h1 : ξ ^ (1 / (k : ℝ) - 1) ≤ ξ ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hξ_pos hξ_lt1 (by linarith)
        rw [Real.rpow_neg_one] at h1
        have hinv4 : ξ⁻¹ ≤ 4 := by
          rw [inv_le_comm₀ hξ_pos (by norm_num)]; linarith
        exact h1.trans hinv4
    have hnn : 0 ≤ (1 / (k : ℝ)) * ξ ^ (1 / (k : ℝ) - 1) * (b - a) := by positivity
    rw [heq, abs_of_nonneg hnn]
    calc (1 / (k : ℝ)) * ξ ^ (1 / (k : ℝ) - 1) * (b - a)
        ≤ (1 / (k : ℝ)) * 4 * (b - a) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hinv_pos.le)
            hba_pos.le
      _ = (4 / (k : ℝ)) * (b - a) := by ring

private lemma estDist_approx_of_good {n R : ℕ} (hn : 2 ≤ n) (hR : 1 ≤ R)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    {d : ℕ} (hd_le : d ≤ n) (surv : Fin (Nat.log 2 n + 1) → ℕ)
    (_hsurv_le : ∀ s, surv s ≤ R)
    (hsurv_zero : d = 0 → ∀ s, surv s = R)
    (hgood : ∀ s : Fin (Nat.log 2 n + 1),
      |(surv s : ℝ) / (R : ℝ) - (1 - (d : ℝ) / (n : ℝ)) ^ (2 ^ s.1)| < ε / 22) :
    (1 - ε) * (d : ℝ) ≤ estDistFromSurv (n := n) (R := R) surv ∧
      estDistFromSurv (n := n) (R := R) surv ≤ (1 + ε) * (d : ℝ) := by
  let sMax := Nat.log 2 n
  let pHat : Fin (sMax + 1) → ℝ := fun s ↦ (surv s : ℝ) / (R : ℝ)
  let pTrue : Fin (sMax + 1) → ℝ := fun s ↦ (1 - (d : ℝ) / (n : ℝ)) ^ (2 ^ s.1)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hγ_lt : ε / 22 < 1 / 44 := by linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hall1 : ∀ s, pHat s = 1 := fun s ↦ by
      dsimp only [pHat]; rw [hsurv_zero rfl s, div_self hRpos.ne']
    have hval : estDistFromSurv (n := n) (R := R) surv = 0 := by
      dsimp only [estDistFromSurv]
      set gs := Finset.univ.filter fun s : Fin (sMax + 1) ↦ (1 / 2 : ℝ) ≤ (surv s : ℝ) / (R : ℝ)
      have h1 : ∀ s : Fin (sMax + 1), (surv s : ℝ) / (R : ℝ) = 1 := hall1
      split_ifs with hne
      · rw [h1 (gs.max' hne), Real.one_rpow, sub_self, mul_zero]
      · rw [h1 ⟨0, Nat.zero_lt_succ _⟩, Real.one_rpow, sub_self, mul_zero]
    rw [hval]; simp
  · have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hdn_nn : 0 ≤ 1 - (d : ℝ) / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hnpos]; exact_mod_cast hd_le
    let goodScales : Finset (Fin (sMax + 1)) :=
      Finset.univ.filter fun s ↦ (1 / 2 : ℝ) ≤ pHat s
    by_cases hne : goodScales.Nonempty
    · let sStar : Fin (sMax + 1) := goodScales.max' hne
      let k : ℕ := 2 ^ sStar.1
      have hk_pos : 1 ≤ k := Nat.one_le_pow sStar.1 2 (by norm_num)
      have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      have hpHat_ge : 1 / 2 ≤ pHat sStar := (Finset.mem_filter.mp (goodScales.max'_mem hne)).2
      have hpHat_q : 1 / 4 ≤ pHat sStar := by linarith
      have hpTrue_q : 1 / 4 ≤ pTrue sStar := by
        have h1 := (abs_lt.mp (hgood sStar)).2
        dsimp only [pHat, pTrue] at hpHat_ge h1 ⊢
        linarith
      have hroot_true : (pTrue sStar) ^ (1 / (k : ℝ)) = 1 - (d : ℝ) / (n : ℝ) := by
        dsimp only [pTrue, k]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdn_nn]
        have hmul : ((2 ^ sStar.1 : ℕ) : ℝ) * (1 / ((2 ^ sStar.1 : ℕ) : ℝ)) = 1 := by
          field_simp
        rw [hmul, Real.rpow_one]
      have hdn_lb : 3 / (16 * (k : ℝ)) ≤ (d : ℝ) / (n : ℝ) := by
        by_cases htop : sStar.1 = sMax
        · have h2k : (n : ℝ) < 2 * (k : ℝ) := by
            have hlt : n < 2 ^ (sMax + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
            have hEq : 2 ^ (sMax + 1) = 2 * k := by
              dsimp only [k]; rw [htop, pow_succ, mul_comm]
            exact_mod_cast (hEq ▸ hlt)
          have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
          have h1 : 1 / (2 * (k : ℝ)) ≤ (d : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hnpos]
            nlinarith
          have h2 : 3 / (16 * (k : ℝ)) ≤ 1 / (2 * (k : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          exact h2.trans h1
        · let sNext : Fin (sMax + 1) := ⟨sStar.1 + 1, by omega⟩
          have hnot_mem : sNext ∉ goodScales := fun hmem ↦ by
            have hle := goodScales.le_max' sNext hmem
            have : sNext.1 ≤ sStar.1 := hle
            dsimp only [sNext] at this; omega
          have hpHat_lt : pHat sNext < 1 / 2 := by
            by_contra hge; exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
          have hpTrue_lt : pTrue sNext < 5 / 8 := by
            have h1 := (abs_lt.mp (hgood sNext)).1
            dsimp only [pHat, pTrue] at hpHat_lt h1 ⊢
            linarith
          have hbern : 1 - (2 * (k : ℝ)) * ((d : ℝ) / (n : ℝ)) ≤ pTrue sNext := by
            have hpow : pTrue sNext = (1 + -((d : ℝ) / (n : ℝ))) ^ (2 * k) := by
              dsimp only [pTrue, sNext, k]
              rw [pow_succ', sub_eq_add_neg]
            rw [hpow]
            have hneg2 : (-2 : ℝ) ≤ -((d : ℝ) / (n : ℝ)) := by
              have : (d : ℝ) / (n : ℝ) ≤ 1 := by
                rw [div_le_one hnpos]; exact_mod_cast hd_le
              linarith
            have h1 := one_add_mul_le_pow hneg2 (2 * k)
            push_cast at h1
            linarith
          have hstep : 3 / 8 < (2 * (k : ℝ)) * ((d : ℝ) / (n : ℝ)) := by linarith
          rw [div_le_iff₀ (by positivity)]
          linarith
      have hlip := rpow_inv_lipschitz_on_quarter hk_pos hpHat_q hpTrue_q
      rw [hroot_true] at hlip
      have hdiff_lt : |pHat sStar - pTrue sStar| < ε / 22 := hgood sStar
      have hval_eq : estDistFromSurv (n := n) (R := R) surv =
          (n : ℝ) * (1 - (pHat sStar) ^ (1 / (k : ℝ))) := by
        dsimp only [estDistFromSurv]
        change (n : ℝ) * (1 - (pHat (if h : goodScales.Nonempty then goodScales.max' h
            else ⟨0, Nat.zero_lt_succ _⟩)) ^ (1 / ((2 ^ (if h : goodScales.Nonempty then
              goodScales.max' h else ⟨0, Nat.zero_lt_succ _⟩).1 : ℕ) : ℝ))) = _
        simp only [hne, ↓reduceDIte]; rfl
      rw [hval_eq]
      have herr : |(n : ℝ) * (1 - (pHat sStar) ^ (1 / (k : ℝ))) - (d : ℝ)| ≤ ε * (d : ℝ) := by
        have hrew : (n : ℝ) * (1 - (pHat sStar) ^ (1 / (k : ℝ))) - (d : ℝ) =
            (n : ℝ) * ((1 - (d : ℝ) / (n : ℝ)) - (pHat sStar) ^ (1 / (k : ℝ))) := by
          field_simp; ring
        rw [hrew, abs_mul, abs_of_pos hnpos, abs_sub_comm]
        calc (n : ℝ) * |(pHat sStar) ^ (1 / (k : ℝ)) - (1 - (d : ℝ) / (n : ℝ))|
            ≤ (n : ℝ) * ((4 / (k : ℝ)) * |pHat sStar - pTrue sStar|) :=
              mul_le_mul_of_nonneg_left hlip hnpos.le
          _ ≤ (n : ℝ) * ((4 / (k : ℝ)) * (ε / 22)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hdiff_lt.le (by positivity)) hnpos.le
          _ = ((64 / 3) * (ε / 22)) * ((n : ℝ) * (3 / (16 * (k : ℝ)))) := by ring
          _ ≤ ε * ((n : ℝ) * ((d : ℝ) / (n : ℝ))) := by
              refine mul_le_mul (by linarith)
                (mul_le_mul_of_nonneg_left hdn_lb hnpos.le) (by positivity) hε0.le
          _ = ε * (d : ℝ) := by field_simp
      obtain ⟨h1, h2⟩ := abs_le.mp herr
      constructor <;> linarith
    · -- Even at `s = 0` (`k = 1`), `pHat 0 < 1 / 2`, so `d / n > 1 / 2 - γ > 1 / 4`.
      have h0_lt : pHat ⟨0, Nat.zero_lt_succ _⟩ < 1 / 2 := by
        by_contra hge
        exact hne ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
      have hp0_true : pTrue ⟨0, Nat.zero_lt_succ _⟩ = 1 - (d : ℝ) / (n : ℝ) := by
        simp [pTrue]
      have hgood0 := hgood ⟨0, Nat.zero_lt_succ _⟩
      rw [show (surv ⟨0, Nat.zero_lt_succ _⟩ : ℝ) / (R : ℝ) = pHat ⟨0, Nat.zero_lt_succ _⟩ from rfl,
        show (1 - (d : ℝ) / (n : ℝ)) ^ (2 ^ (0 : ℕ)) = 1 - (d : ℝ) / (n : ℝ) by simp] at hgood0
      have hdn_ge : 1 / 4 ≤ (d : ℝ) / (n : ℝ) := by
        have := (abs_lt.mp hgood0).1
        linarith
      have hval_eq : estDistFromSurv (n := n) (R := R) surv =
          (n : ℝ) * (1 - pHat ⟨0, Nat.zero_lt_succ _⟩) := by
        dsimp only [estDistFromSurv]
        change (n : ℝ) * (1 - (pHat (if h : goodScales.Nonempty then goodScales.max' h
            else ⟨0, Nat.zero_lt_succ _⟩)) ^ (1 / ((2 ^ (if h : goodScales.Nonempty then
              goodScales.max' h else ⟨0, Nat.zero_lt_succ _⟩).1 : ℕ) : ℝ))) = _
        simp only [hne, ↓reduceDIte, pow_zero, Nat.cast_one, div_one, Real.rpow_one]
      rw [hval_eq]
      have herr : |(n : ℝ) * (1 - pHat ⟨0, Nat.zero_lt_succ _⟩) - (d : ℝ)| ≤ ε * (d : ℝ) := by
        have hrew : (n : ℝ) * (1 - pHat ⟨0, Nat.zero_lt_succ _⟩) - (d : ℝ) =
            (n : ℝ) * ((1 - (d : ℝ) / (n : ℝ)) - pHat ⟨0, Nat.zero_lt_succ _⟩) := by
          field_simp; ring
        rw [hrew, abs_mul, abs_of_pos hnpos, abs_sub_comm]
        have h1 : (n : ℝ) * |pHat ⟨0, Nat.zero_lt_succ _⟩ - (1 - (d : ℝ) / (n : ℝ))| ≤
            (n : ℝ) * (ε / 22) := mul_le_mul_of_nonneg_left hgood0.le hnpos.le
        have h2 : (n : ℝ) / 4 ≤ (d : ℝ) := by
          have := (le_div_iff₀ hnpos).mp hdn_ge; linarith
        nlinarith
      obtain ⟨h1, h2⟩ := abs_le.mp herr
      constructor <;> linarith

private lemma expect_agreeScore {n : ℕ} (hn : 1 ≤ n) (X : Fin n → Fin n → Bool) (u v : Fin n)
    {k : ℕ} (hk : k ≤ n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let score : (Fin n → Fin n) → ℝ := fun c ↦
      if ∀ j : Fin n, j.1 < k → X u (c j) = X v (c j) then 1 else 0
    (∑ c : Fin n → Fin n, score c) / (Fintype.card (Fin n → Fin n) : ℝ) =
      (1 - (hammingDist (X u) (X v) : ℝ) / (n : ℝ)) ^ k := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  dsimp only
  let agreeSet : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ X u a = X v a
  have hagree_card : agreeSet.card = n - hammingDist (X u) (X v) := by
    have hsum : agreeSet.card + hammingDist (X u) (X v) = n := by
      rw [hammingDist]
      have hcompl := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun a : Fin n ↦ X u a = X v a)
      simpa only [Finset.card_univ, Fintype.card_fin, agreeSet] using hcompl
    omega
  let S : Fin n → Finset (Fin n) := fun j ↦ if j.1 < k then agreeSet else Finset.univ
  have hfilt : (Finset.univ.filter fun c : Fin n → Fin n ↦
      ∀ j : Fin n, j.1 < k → X u (c j) = X v (c j)) = Fintype.piFinset S := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S, agreeSet]
    refine forall_congr' fun j ↦ ?_
    split_ifs with hj
    · simp [hj]
    · simp [hj]
  have hsum_eq : (∑ c : Fin n → Fin n,
      (if ∀ j : Fin n, j.1 < k → X u (c j) = X v (c j) then (1 : ℝ) else 0)) =
      ((Fintype.piFinset S).card : ℝ) := by
    rw [Finset.sum_boole, hfilt]
  rw [hsum_eq, Fintype.card_piFinset]
  have hprod : (∏ j : Fin n, (S j).card) = (n - hammingDist (X u) (X v)) ^ k * n ^ (n - k) := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j : Fin n ↦ j.1 < k) (f := fun j ↦ (S j).card)
    rw [← hsplit]
    have hlt_card : (Finset.univ.filter fun j : Fin n ↦ j.1 < k).card = k := by
      trans (Finset.univ : Finset (Fin k)).card
      · refine Finset.card_bij
          (fun (j : Fin n) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)) ?_
        intro j _
        exact ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
      · simp
    have hge_card : (Finset.univ.filter fun j : Fin n ↦ ¬ j.1 < k).card = n - k := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun j : Fin n ↦ j.1 < k)
      rw [hlt_card, Finset.card_univ, Fintype.card_fin] at htot
      omega
    have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), (S j).card =
        (n - hammingDist (X u) (X v)) ^ k := by
      calc ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), (S j).card
          = ∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k),
              (n - hammingDist (X u) (X v)) :=
            Finset.prod_congr rfl fun j hj ↦ by
              have hlt := (Finset.mem_filter.mp hj).2
              simp only [S, hlt, ↓reduceIte, hagree_card]
        _ = (n - hammingDist (X u) (X v)) ^ k := by rw [Finset.prod_const, hlt_card]
    have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < k), (S j).card =
        n ^ (n - k) := by
      calc ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < k), (S j).card
          = ∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < k), n :=
            Finset.prod_congr rfl fun j hj ↦ by
              have hge := (Finset.mem_filter.mp hj).2
              simp only [S, hge, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
        _ = n ^ (n - k) := by rw [Finset.prod_const, hge_card]
    rw [h1, h2]
  rw [hprod, Fintype.card_fun, Fintype.card_fin]
  have hd_le : hammingDist (X u) (X v) ≤ n := by
    simpa only [Fintype.card_fin] using hammingDist_le_card_fintype (x := X u) (y := X v)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  push_cast [Nat.cast_sub hd_le]
  have hpow_n : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow_n, mul_div_mul_right _ _ (pow_ne_zero _ hnpos.ne'), ← div_pow, sub_div,
    div_self hnpos.ne']

/-- **Theorem `thm:mstalg` (`main.tex:453-456`, Kowaluk–Lingas–Persson `[KLP26]`, unconditional)**:
there is a universal constant `C_time > 0` such that for every `n ≥ 2`, every `0 < ε < 1 / 2`, and
every family `X : Fin n → Fin n → Bool` of `n` binary vectors of length `n`, the randomized
algorithm `approxHammingMSTAlg hn X ε : PMF (TimeM ℕ (SimpleGraph (Fin n)))`:
1. always runs in deterministic time at most `C_time * n ^ 2 * log n / ε ^ 2` ticks, and
2. outputs a spanning tree `T` on `Fin n` whose Hamming weight is at most
   `((1 + ε) / (1 - ε)) * minHammingMSTWeight X`, with failure probability at most `1 / n`. -/
theorem approxHammingMST_timeM :
    ∃ C_time : ℝ, 0 < C_time ∧
      ∀ {n : ℕ} (hn : 2 ≤ n) (X : Fin n → Fin n → Bool) {ε : ℝ},
        0 < ε → ε < 1 / 2 →
        (∀ m ∈ (approxHammingMSTAlg hn X ε).support,
          (m.time : ℝ) ≤ C_time * (n : ℝ) ^ 2 * Real.log (n : ℝ) / ε ^ 2) ∧
        (approxHammingMSTAlg hn X ε).toOuterMeasure
          {m | ¬ (m.ret.IsTree ∧
            (hammingTreeWeight X m.ret : ℝ) ≤
              ((1 + ε) / (1 - ε)) * (minHammingMSTWeight X : ℝ))} ≤
          ENNReal.ofReal (1 / (n : ℝ)) := by
  classical
  refine ⟨100000, by norm_num, fun {n} hn X {ε} hε0 hεhalf ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let R := mstTrialCount n ε
  let sMax := Nat.log 2 n
  have hR_pos : 1 ≤ R := by dsimp only [R, mstTrialCount]; omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h2
    have h2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  -- Part 1: Deterministic running-time bound `≤ 100000 * n^2 * log n / ε^2`.
  have htime_all : ∀ ω : Fin R → (Fin n → Fin n),
      ((approxMSTFromSamplesTimeM hn X ε ω).time : ℝ) ≤
        100000 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / ε ^ 2 := by
    intro ω
    have ht : ((approxMSTFromSamplesTimeM hn X ε ω).time : ℝ) ≤
        3 * (R : ℝ) * (n : ℝ) ^ 2 + 2 * (n : ℝ) ^ 2 * ((sMax : ℝ) + 2) + 2 * (n : ℝ) ^ 2 := by
      exact_mod_cast approxMSTFromSamplesTimeM_time_le hn X ε ω
    have hsMax_le : (sMax : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have h2pow : (2 : ℝ) ^ sMax ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have hlog := Real.log_le_log (by positivity) h2pow
      rw [Real.log_pow] at hlog
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      nlinarith
    have hlog4n3 : Real.log (4 * (n : ℝ) ^ 3) ≤ 5 * Real.log (n : ℝ) := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have hle : 4 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 5 := by
        calc 4 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := by gcongr
          _ = (n : ℝ) ^ 5 := by ring
      have := Real.log_le_log (by positivity) hle
      rwa [Real.log_pow] at this
    have hR_le : (R : ℝ) ≤ 20000 * Real.log (n : ℝ) / ε ^ 2 := by
      have hlog4_nn : 0 ≤ Real.log (4 * (n : ℝ) ^ 3) := by
        have h1 : (1 : ℝ) ≤ 4 * (n : ℝ) ^ 3 := by
          have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith [sq_nonneg (n : ℝ)]
        exact Real.log_nonneg h1
      have hceil : (⌈8 * Real.log (4 * (n : ℝ) ^ 3) / (ε / 22) ^ 2⌉₊ : ℝ) ≤
          8 * Real.log (4 * (n : ℝ) ^ 3) / (ε / 22) ^ 2 + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hR_eq : (R : ℝ) = (⌈8 * Real.log (4 * (n : ℝ) ^ 3) / (ε / 22) ^ 2⌉₊ : ℝ) + 1 := by
        dsimp only [R, mstTrialCount]; push_cast; rfl
      have h1 : 8 * Real.log (4 * (n : ℝ) ^ 3) / (ε / 22) ^ 2 ≤
          19360 * Real.log (n : ℝ) / ε ^ 2 := by
        have : 8 * Real.log (4 * (n : ℝ) ^ 3) / (ε / 22) ^ 2 =
            3872 * Real.log (4 * (n : ℝ) ^ 3) / ε ^ 2 := by ring
        rw [this, div_le_div_iff_of_pos_right (by positivity)]
        linarith
      have h2 : (2 : ℝ) ≤ 640 * Real.log (n : ℝ) / ε ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : ε ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith
      calc (R : ℝ)
          ≤ 19360 * Real.log (n : ℝ) / ε ^ 2 + 2 := by linarith
        _ ≤ 19360 * Real.log (n : ℝ) / ε ^ 2 + 640 * Real.log (n : ℝ) / ε ^ 2 := by linarith
        _ = 20000 * Real.log (n : ℝ) / ε ^ 2 := by ring
    have hε2_le : ε ^ 2 ≤ 1 / 4 := by nlinarith
    have hdiv_ge : 4 * Real.log (n : ℝ) ≤ Real.log (n : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h1_le_log : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
    have hterm1 : 3 * (R : ℝ) * (n : ℝ) ^ 2 ≤ 60000 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / ε ^ 2 := by
      calc 3 * (R : ℝ) * (n : ℝ) ^ 2
          ≤ 3 * (20000 * Real.log (n : ℝ) / ε ^ 2) * (n : ℝ) ^ 2 := by
            gcongr
        _ = 60000 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / ε ^ 2 := by ring
    have hterm2 : 2 * (n : ℝ) ^ 2 * ((sMax : ℝ) + 2) + 2 * (n : ℝ) ^ 2 ≤
        40000 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / ε ^ 2 := by
      have hA : (sMax : ℝ) + 3 ≤ 8 * Real.log (n : ℝ) := by linarith
      have hB : 2 * (n : ℝ) ^ 2 * ((sMax : ℝ) + 3) ≤ 16 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
        nlinarith
      have hC : 16 * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤
          40000 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / ε ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have h16 : 16 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * ε ^ 2 ≤
            16 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * (1 / 4) :=
          mul_le_mul_of_nonneg_left hε2_le (by positivity)
        have hnn : 0 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) := by positivity
        linarith
      linarith
    calc ((approxMSTFromSamplesTimeM hn X ε ω).time : ℝ)
        ≤ 60000 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / ε ^ 2 +
            40000 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / ε ^ 2 := by linarith
      _ = 100000 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / ε ^ 2 := by ring
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · rw [approxHammingMSTAlg, PMF.mem_support_map_iff] at hm
    obtain ⟨ω, _, rfl⟩ := hm
    exact htime_all ω
  -- Part 2: Failure probability ≤ 1 / n via Hoeffding + union bound.
  let Ω := Fin R → (Fin n → Fin n)
  let μ : PMF Ω := Cslib.Probability.PMF.uniformOfFintype Ω
  let γ : ℝ := ε / 22
  have hγ_pos : 0 < γ := by positivity
  let score (u v : Fin n) (s : Fin (sMax + 1)) (c : Fin n → Fin n) : ℝ :=
    if ∀ j : Fin n, j.1 < 2 ^ s.1 → X u (c j) = X v (c j) then 1 else 0
  let Bad (p : (Fin n × Fin n) × Fin (sMax + 1)) : Set Ω :=
    {ω | γ ≤ |(∑ r : Fin R, score p.1.1 p.1.2 p.2 (ω r)) / (R : ℝ) -
      (1 - (hammingDist (X p.1.1) (X p.1.2) : ℝ) / (n : ℝ)) ^ (2 ^ p.2.1)|}
  -- Every bad outcome in `approxHammingMSTAlg` must lie in `⋃ p, Bad p`.
  have hsub_bad :
      (approxMSTFromSamplesTimeM hn X ε) ⁻¹'
        {m | ¬ (m.ret.IsTree ∧
          (hammingTreeWeight X m.ret : ℝ) ≤
            ((1 + ε) / (1 - ε)) * (minHammingMSTWeight X : ℝ))} ⊆
      ⋃ p : (Fin n × Fin n) × Fin (sMax + 1), Bad p := by
    intro ω hω
    by_contra hgood_all
    simp only [Set.mem_iUnion, not_exists] at hgood_all
    apply hω
    -- Extract the survival counts and distance estimates for `ω`.
    let hist := (accumHistTimeM X ω R le_rfl (fun _ _ _ ↦ 0)).ret
    let surv : Fin n → Fin n → Fin (sMax + 1) → ℕ := fun u v s ↦
      ∑ b ∈ Finset.univ.filter (fun b : Fin (sMax + 2) ↦ s.1 + 1 ≤ b.1), hist u v b
    let dHat : Fin n → Fin n → ℝ := fun u v ↦ estDistFromSurv (n := n) (R := R) (surv u v)
    have hsurv_eq : ∀ u v s, (surv u v s : ℝ) =
        ∑ r : Fin R, score u v s (ω r) := by
      intro u v s
      have hk_le : 2 ^ s.1 ≤ n :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ s.2)).trans
          (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
      have hcard_eq : surv u v s =
          (Finset.univ.filter fun r : Fin R ↦
            ∀ j : Fin n, j.1 < 2 ^ s.1 → X u (ω r j) = X v (ω r j)).card := by
        dsimp only [surv, hist]
        have hfib : (Finset.univ.filter fun r : Fin R ↦
            s.1 + 1 ≤ (lcpBin sMax ((radixLCPTimeM X (ω r)).ret u v)).1).card =
            ∑ b ∈ Finset.univ.filter (fun b : Fin (sMax + 2) ↦ s.1 + 1 ≤ b.1),
              (Finset.univ.filter fun r : Fin R ↦
                lcpBin sMax ((radixLCPTimeM X (ω r)).ret u v) = b).card := by
          rw [Finset.card_eq_sum_card_fiberwise
            (f := fun r : Fin R ↦ lcpBin sMax ((radixLCPTimeM X (ω r)).ret u v))
            (t := Finset.univ.filter fun b : Fin (sMax + 2) ↦ s.1 + 1 ≤ b.1)
            (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          congr 1; ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ (Finset.mem_filter.mp hb).2, h⟩⟩
        have hsum_hist :
            ∑ b ∈ Finset.univ.filter (fun b : Fin (sMax + 2) ↦ s.1 + 1 ≤ b.1),
              (accumHistTimeM X ω R le_rfl (fun _ _ _ ↦ 0)).ret u v b =
            ∑ b ∈ Finset.univ.filter (fun b : Fin (sMax + 2) ↦ s.1 + 1 ≤ b.1),
              (Finset.univ.filter fun r : Fin R ↦
                lcpBin sMax ((radixLCPTimeM X (ω r)).ret u v) = b).card := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [accumHistTimeM_ret]
          congr 1; ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨r.2, h⟩⟩
        rw [hsum_hist, ← hfib]
        congr 1; ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← le_lcpBin_iff s, radixLCPTimeM_ge_iff X (ω r) u v hk_le]
      rw [hcard_eq]
      simp only [score, Finset.sum_boole]
    have hdHat_symm : ∀ u v, dHat u v = dHat v u := by
      intro u v
      have hsurv_symm : surv u v = surv v u := by
        funext s
        have h1 : (surv u v s : ℝ) = (surv v u s : ℝ) := by
          rw [hsurv_eq u v s, hsurv_eq v u s]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [score, eq_comm]
        exact_mod_cast h1
      simp only [dHat, hsurv_symm]
    have hdHat_approx : ∀ u v : Fin n,
        (1 - ε) * (hammingDist (X u) (X v) : ℝ) ≤ dHat u v ∧
          dHat u v ≤ (1 + ε) * (hammingDist (X u) (X v) : ℝ) := by
      intro u v
      refine estDist_approx_of_good hn hR_pos hε0 hεhalf
        (by simpa only [Fintype.card_fin] using hammingDist_le_card_fintype (x := X u) (y := X v))
        (surv u v) ?_ ?_ ?_
      · intro s
        have h1 : (surv u v s : ℝ) ≤ (R : ℝ) := by
          rw [hsurv_eq u v s]
          calc ∑ r : Fin R, score u v s (ω r)
              ≤ ∑ _r : Fin R, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
                dsimp only [score]; split_ifs <;> norm_num
            _ = (R : ℝ) := by simp
        exact_mod_cast h1
      · intro h0 s
        have hXeq : X u = X v := hammingDist_eq_zero.mp h0
        have h1 : (surv u v s : ℝ) = (R : ℝ) := by
          rw [hsurv_eq u v s]
          simp [score, hXeq]
        exact_mod_cast h1
      · intro s
        have hnot := hgood_all ((u, v), s)
        change ¬ (ε / 22 ≤ |(∑ r : Fin R, score u v s (ω r)) / (R : ℝ) -
          (1 - (hammingDist (X u) (X v) : ℝ) / (n : ℝ)) ^ (2 ^ s.1)|) at hnot
        rw [← hsurv_eq u v s] at hnot
        exact lt_of_not_ge hnot
    -- Apply `primMSTTimeM_spec` to `dHat`.
    have hret_eq : (approxMSTFromSamplesTimeM hn X ε ω).ret =
        (primMSTTimeM (by omega : 1 ≤ n) dHat).ret := rfl
    rw [hret_eq]
    obtain ⟨hT_tree, hT_opt⟩ := primMSTTimeM_spec (by omega : 1 ≤ n) dHat hdHat_symm
    refine ⟨hT_tree, ?_⟩
    -- Obtain an optimal Hamming spanning tree `Tstar` achieving `minHammingMSTWeight X`.
    have hex_opt : ∃ Tstar : SimpleGraph (Fin n), Tstar.IsTree ∧
        hammingTreeWeight X Tstar = minHammingMSTWeight X := by
      exact Nat.sInf_mem
        (s := {W : ℕ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ hammingTreeWeight X T = W})
        ⟨hammingTreeWeight X (primMSTTimeM (by omega : 1 ≤ n) dHat).ret, _, hT_tree, rfl⟩
    obtain ⟨Tstar, hTstar_tree, hTstar_wt⟩ := hex_opt
    have hle1 : (1 - ε) * (hammingTreeWeight X (primMSTTimeM (by omega : 1 ≤ n) dHat).ret : ℝ) ≤
        graphRealWeight dHat hdHat_symm (primMSTTimeM (by omega : 1 ≤ n) dHat).ret := by
      rw [hammingTreeWeight_eq, graphRealWeight_eq, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v => exact (hdHat_approx u v).1
    have hle2 : graphRealWeight dHat hdHat_symm Tstar ≤
        (1 + ε) * (hammingTreeWeight X Tstar : ℝ) := by
      rw [hammingTreeWeight_eq, graphRealWeight_eq, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v => exact (hdHat_approx u v).2
    have hle_chain :
        (1 - ε) * (hammingTreeWeight X (primMSTTimeM (by omega : 1 ≤ n) dHat).ret : ℝ) ≤
          (1 + ε) * (minHammingMSTWeight X : ℝ) := by
      rw [← hTstar_wt]
      exact hle1.trans ((hT_opt Tstar hTstar_tree).trans hle2)
    have h1m : 0 < 1 - ε := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1m]
    linarith
  -- Bound each `Bad p` by Hoeffding (`uniform_abs_sum_div_sub_expect_ge_le`) and take union bound.
  have hBad_le : ∀ p : (Fin n × Fin n) × Fin (sMax + 1),
      μ.toOuterMeasure (Bad p) ≤ ENNReal.ofReal (2 * Real.exp (-(R : ℝ) * γ ^ 2 / 2)) := by
    intro ⟨⟨u, v⟩, s⟩
    have hk_le : 2 ^ s.1 ≤ n :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ s.2)).trans
        (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
    have hhoeff := Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le
      (m := R) (α := Fin n → Fin n) (score u v s)
      (fun c ↦ by dsimp only [score]; split_ifs <;> norm_num) hγ_pos.le
    have hexp_eq : (Finset.univ.expect fun c : Fin n → Fin n ↦ score u v s c) =
        (1 - (hammingDist (X u) (X v) : ℝ) / (n : ℝ)) ^ (2 ^ s.1) := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
      exact expect_agreeScore (by omega : 1 ≤ n) X u v hk_le
    rw [hexp_eq] at hhoeff
    have hcoeff : -((R : ℝ) * γ ^ 2 / 2) = -(R : ℝ) * γ ^ 2 / 2 := by ring
    simpa only [μ, Bad, neg_mul, hcoeff] using hhoeff
  have hmap_le : (approxHammingMSTAlg hn X ε).toOuterMeasure
      {m | ¬ (m.ret.IsTree ∧
        (hammingTreeWeight X m.ret : ℝ) ≤
          ((1 + ε) / (1 - ε)) * (minHammingMSTWeight X : ℝ))} ≤
      μ.toOuterMeasure (⋃ p : (Fin n × Fin n) × Fin (sMax + 1), Bad p) := by
    rw [approxHammingMSTAlg, PMF.toOuterMeasure_map_apply]
    exact μ.toOuterMeasure.mono hsub_bad
  have hunion_le : μ.toOuterMeasure (⋃ p : (Fin n × Fin n) × Fin (sMax + 1), Bad p) ≤
      ∑ p : (Fin n × Fin n) × Fin (sMax + 1), μ.toOuterMeasure (Bad p) :=
    MeasureTheory.measure_iUnion_fintype_le μ.toOuterMeasure Bad
  have hsum_le : (∑ p : (Fin n × Fin n) × Fin (sMax + 1), μ.toOuterMeasure (Bad p)) ≤
      ENNReal.ofReal (1 / (n : ℝ)) := by
    calc (∑ p : (Fin n × Fin n) × Fin (sMax + 1), μ.toOuterMeasure (Bad p))
        ≤ ∑ _p : (Fin n × Fin n) × Fin (sMax + 1),
            ENNReal.ofReal (2 * Real.exp (-(R : ℝ) * γ ^ 2 / 2)) :=
          Finset.sum_le_sum fun p _ ↦ hBad_le p
      _ = ENNReal.ofReal
            ((Fintype.card ((Fin n × Fin n) × Fin (sMax + 1)) : ℝ) *
              (2 * Real.exp (-(R : ℝ) * γ ^ 2 / 2))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have hcard_le : (Fintype.card ((Fin n × Fin n) × Fin (sMax + 1)) : ℝ) ≤
              2 * (n : ℝ) ^ 3 := by
            simp only [Fintype.card_prod, Fintype.card_fin]
            have hs_le : sMax + 1 ≤ 2 * n := by
              have h1 : sMax < n := Nat.log_lt_self 2 (by omega)
              omega
            have h1 : n * n * (sMax + 1) ≤ 2 * n ^ 3 := by
              have : n * n * (2 * n) = 2 * n ^ 3 := by ring
              calc n * n * (sMax + 1) ≤ n * n * (2 * n) := Nat.mul_le_mul_left _ hs_le
                _ = 2 * n ^ 3 := this
            exact_mod_cast h1
          have hR_ge : 8 * Real.log (4 * (n : ℝ) ^ 3) / γ ^ 2 ≤ (R : ℝ) := by
            have hceil := Nat.le_ceil (8 * Real.log (4 * (n : ℝ) ^ 3) / γ ^ 2)
            have hR_eq : (R : ℝ) = (⌈8 * Real.log (4 * (n : ℝ) ^ 3) / γ ^ 2⌉₊ : ℝ) + 1 := by
              dsimp only [R, mstTrialCount, γ]; push_cast; rfl
            linarith
          have hexp_bound : 4 * Real.log (4 * (n : ℝ) ^ 3) ≤ (R : ℝ) * γ ^ 2 / 2 := by
            have h1 := (div_le_iff₀ (by positivity : 0 < γ ^ 2)).mp hR_ge
            linarith
          have hlog_ge : Real.log (4 * (n : ℝ) ^ 4) ≤ 4 * Real.log (4 * (n : ℝ) ^ 3) := by
            have hle : 4 * (n : ℝ) ^ 4 ≤ (4 * (n : ℝ) ^ 3) ^ 4 := by
              have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
              have h8 : (1 : ℝ) ≤ (n : ℝ) ^ 8 := one_le_pow₀ h2
              have hmul : 256 * (n : ℝ) ^ 4 * 1 ≤ 256 * (n : ℝ) ^ 4 * (n : ℝ) ^ 8 :=
                mul_le_mul_of_nonneg_left h8 (by positivity)
              have h4 : 0 ≤ (n : ℝ) ^ 4 := by positivity
              calc 4 * (n : ℝ) ^ 4 ≤ 256 * (n : ℝ) ^ 4 * (n : ℝ) ^ 8 := by linarith
                _ = (4 * (n : ℝ) ^ 3) ^ 4 := by ring
            have := Real.log_le_log (by positivity) hle
            rwa [Real.log_pow] at this
          have hexp_le : Real.exp (-(R : ℝ) * γ ^ 2 / 2) ≤ 1 / (4 * (n : ℝ) ^ 4) := by
            rw [show -(R : ℝ) * γ ^ 2 / 2 = -((R : ℝ) * γ ^ 2 / 2) by ring, Real.exp_neg,
              one_div]
            rw [inv_le_inv₀ (Real.exp_pos _) (by positivity)]
            calc 4 * (n : ℝ) ^ 4 = Real.exp (Real.log (4 * (n : ℝ) ^ 4)) :=
                  (Real.exp_log (by positivity)).symm
              _ ≤ Real.exp ((R : ℝ) * γ ^ 2 / 2) :=
                  Real.exp_le_exp.mpr (hlog_ge.trans hexp_bound)
          calc (Fintype.card ((Fin n × Fin n) × Fin (sMax + 1)) : ℝ) *
                (2 * Real.exp (-(R : ℝ) * γ ^ 2 / 2))
              ≤ (2 * (n : ℝ) ^ 3) * (2 * (1 / (4 * (n : ℝ) ^ 4))) := by
                exact mul_le_mul hcard_le (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
                  (by positivity) (by positivity)
            _ = 1 / (n : ℝ) := by field_simp; norm_num
  exact hmap_le.trans (hunion_le.trans hsum_le)

end ApproxHammingMST

end

end Papers.arxiv_2606_09785
