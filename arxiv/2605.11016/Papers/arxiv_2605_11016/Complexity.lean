module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunho Cha, Jungwoo Lee, "Counting
   anticommuting Pauli pairs in linear time", arXiv:2605.11016,
   https://arxiv.org/abs/2605.11016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2605_11016.LocalityZeta

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Running Time, Space, and Expected-Time Analysis

This module formalizes Section 6 (Lemmas 7–8, Theorem 9, and Corollary 10) of Hyunho Cha and
Jungwoo Lee, *Counting anticommuting Pauli pairs in linear time* (`arXiv:2605.11016`),
instrumenting the locality-zeta procedures in `Cslib.Algorithms.Lean.TimeM` and proving exact,
deterministic, asymptotic, and probabilistic expected-time bounds over arbitrary seed distributions
`PMF Ω`.

## Main definitions

* `insertSparseM`, `insertStringM`, `antiCountAgainstPreviousM`, `countAllAnticommutingPairsM`,
  `certifyWithWitnessM`: `TimeM ℕ`-instrumented implementations of the Section 4.4 procedures
  charging `opCost r` per dictionary operation on a key of length `r`.
* `dictKeyLengthSpace`, `dictTotalSpace`: dictionary key-length and key-plus-count storage space.
* `expectedTime`: expected running time `∑' ω, μ ω * T ω` over any probability distribution
  `μ : PMF Ω`.

## Main results

* `insertUpdateCount_eq_two_pow`, `sum_powerset_card_eq`, `insertStringM_time_le_linear`,
  `insertStringM_time_le_affine`, `insertExpectedTime_le`, `card_keys_after_inserts_le`
  (**Lemma 7**, `lem:insertion_cost`): `2^w` updates, `O(w 2^w)` expected time, and at most
  `∑_i 2^{wt(P⁽ⁱ⁾)}` stored keys.
* `queryLookupCount_eq_three_pow`, `sum_powerset_two_pow_mul_card`,
  `antiCountAgainstPreviousM_time_le_linear`, `antiCountAgainstPreviousM_time_le_affine`,
  `queryExpectedTime_le` (**Lemma 8**, `lem:query-cost`): `3^w` lookups and `O(w 3^w)` expected
  time.
* `totalCountTime_le_linear`, `totalCountTime_le_affine`, `totalCountTime_le_kLocal`,
  `totalCountExpectedTime_le_kLocal`, `totalDictKeyLengthSpace_le`,
  `totalDictTotalSpace_le_kLocal` (**Theorem 9**, Total complexity): `O(∑_i w_i 3^{w_i})` expected
  time and `O(∑_i w_i 2^{w_i})` space, specializing to `O(m k 3^k)` time and `O(m k 2^k)` space
  for `k`-local inputs (`1 ≤ k`).
* `certifyWithWitnessM_correct_and_time_le`, `certifyWithWitnessExpectedTime_le_kLocal`
  (**Corollary 10**): certification with witness correctness and `O(m k 3^k)` expected time.
-/

public section

namespace Papers.arxiv_2605_11016

open Asymptotics Cslib.Algorithms.Lean Filter Finset
open scoped BigOperators ENNReal

/-! ### 1. Exact combinatorial powerset sums (Section 6) -/

private theorem sum_powerset_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α}
    (has : a ∉ s) (f : Finset α → ℕ) :
    ∑ A ∈ (insert a s).powerset, f A =
      (∑ t ∈ s.powerset, f t) + ∑ t ∈ s.powerset, f (insert a t) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : a ∉ t₁ := fun h ↦ has (Finset.mem_powerset.mp ht₁ h)
    have h2 : a ∉ t₂ := fun h ↦ has (Finset.mem_powerset.mp ht₂ h)
    have := congrArg (fun u ↦ u.erase a) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [Finset.mem_image] at ht₂
    rcases ht₂ with ⟨u, _, rfl⟩
    exact has (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self a u))

/-- Double-counting identity `2 * ∑_{A ⊆ S} |A| = |S| * 2^{|S|}`. -/
theorem two_mul_sum_powerset_card {α : Type*} (S : Finset α) :
    2 * ∑ A ∈ S.powerset, A.card = S.card * 2 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [sum_powerset_insert has]
    have hcard : ∀ t ∈ s.powerset, (insert a t).card = t.card + 1 := fun t ht ↦
      Finset.card_insert_of_notMem fun h ↦ has (Finset.mem_powerset.mp ht h)
    have hsum : (∑ t ∈ s.powerset, (insert a t).card) =
        (∑ t ∈ s.powerset, t.card) + 2 ^ s.card := by
      calc ∑ t ∈ s.powerset, (insert a t).card
          = ∑ t ∈ s.powerset, (t.card + 1) := Finset.sum_congr rfl hcard
        _ = (∑ t ∈ s.powerset, t.card) + ∑ _t ∈ s.powerset, 1 := Finset.sum_add_distrib
        _ = (∑ t ∈ s.powerset, t.card) + 2 ^ s.card := by
            simp [Finset.card_powerset]
    rw [hsum, Finset.card_insert_of_notMem has, pow_succ]
    linarith

/-- Exact insertion key-length sum: `∑_{A ⊆ S} |A| = |S| * 2^{|S| - 1}` (Lemma 7 proof). -/
theorem sum_powerset_card_eq {α : Type*} (S : Finset α) :
    ∑ A ∈ S.powerset, A.card = S.card * 2 ^ (S.card - 1) := by
  have h := two_mul_sum_powerset_card S
  cases hc : S.card with
  | zero =>
    rw [hc] at h
    linarith
  | succ w =>
    rw [hc] at h
    rw [Nat.add_sub_cancel]
    rw [pow_succ] at h
    linarith

/-- Exact query lookup count: `∑_{A ⊆ S} 2^{|A|} = 3^{|S|}` (Lemma 8 proof). -/
theorem sum_powerset_two_pow {α : Type*} (S : Finset α) :
    ∑ A ∈ S.powerset, 2 ^ A.card = 3 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [sum_powerset_insert has]
    have hsum : (∑ t ∈ s.powerset, 2 ^ (insert a t).card) =
        2 * ∑ t ∈ s.powerset, 2 ^ t.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hnot : a ∉ t := fun h ↦ has (Finset.mem_powerset.mp ht h)
      rw [Finset.card_insert_of_notMem hnot, pow_succ']
    rw [hsum, ih, Finset.card_insert_of_notMem has, pow_succ]
    ring

/-- Double-counting identity `3 * ∑_{A ⊆ S} 2^{|A|} * |A| = 2 * |S| * 3^{|S|}`. -/
theorem three_mul_sum_powerset_two_pow_mul_card {α : Type*} (S : Finset α) :
    3 * ∑ A ∈ S.powerset, 2 ^ A.card * A.card = 2 * S.card * 3 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [sum_powerset_insert has]
    have hsum : (∑ t ∈ s.powerset, 2 ^ (insert a t).card * (insert a t).card) =
        2 * (∑ t ∈ s.powerset, 2 ^ t.card * t.card) + 2 * 3 ^ s.card := by
      calc ∑ t ∈ s.powerset, 2 ^ (insert a t).card * (insert a t).card
          = ∑ t ∈ s.powerset, (2 * (2 ^ t.card * t.card) + 2 * 2 ^ t.card) := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have hnot : a ∉ t := fun h ↦ has (Finset.mem_powerset.mp ht h)
            rw [Finset.card_insert_of_notMem hnot, pow_succ']
            ring
        _ = (∑ t ∈ s.powerset, 2 * (2 ^ t.card * t.card)) +
              ∑ t ∈ s.powerset, 2 * 2 ^ t.card := Finset.sum_add_distrib
        _ = 2 * (∑ t ∈ s.powerset, 2 ^ t.card * t.card) + 2 * 3 ^ s.card := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, sum_powerset_two_pow]
    rw [hsum, Finset.card_insert_of_notMem has, pow_succ]
    linarith

/-- Exact query key-length sum: `∑_{A ⊆ S} 2^{|A|} * |A| = 2 * |S| * 3^{|S| - 1}`. -/
theorem sum_powerset_two_pow_mul_card {α : Type*} (S : Finset α) :
    ∑ A ∈ S.powerset, 2 ^ A.card * A.card = 2 * S.card * 3 ^ (S.card - 1) := by
  have h := three_mul_sum_powerset_two_pow_mul_card S
  cases hc : S.card with
  | zero =>
    rw [hc] at h
    linarith
  | succ w =>
    rw [hc] at h
    rw [Nat.add_sub_cancel]
    rw [pow_succ] at h
    linarith

theorem sum_powerset_card_le {α : Type*} (S : Finset α) :
    ∑ A ∈ S.powerset, A.card ≤ S.card * 2 ^ S.card := by
  have h := two_mul_sum_powerset_card S
  set M := ∑ A ∈ S.powerset, A.card
  set N := S.card * 2 ^ S.card
  omega

theorem sum_powerset_two_pow_mul_card_le {α : Type*} (S : Finset α) :
    ∑ A ∈ S.powerset, 2 ^ A.card * A.card ≤ S.card * 3 ^ S.card := by
  have h := three_mul_sum_powerset_two_pow_mul_card S
  set M := ∑ A ∈ S.powerset, 2 ^ A.card * A.card
  set N := S.card * 3 ^ S.card
  have h' : 3 * M = 2 * N := by rw [h]; ring
  omega

/-! ### 2. `TimeM`-instrumented procedures and exact cost formulas -/

/-- Helper folding a `TimeM`-instrumented update over a list. -/
def foldlMTime {α β : Type*} (f : β → α → TimeM ℕ β) (init : β) : List α → TimeM ℕ β
  | [] => pure init
  | x :: xs => do
    let acc ← f init x
    foldlMTime f acc xs

theorem foldlMTime_ret {α β : Type*} (f : β → α → TimeM ℕ β) (init : β) (l : List α) :
    (foldlMTime f init l).ret = l.foldl (fun b a ↦ (f b a).ret) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp [foldlMTime, ih]

theorem foldlMTime_time_eq_sum {α β : Type*} (f : β → α → TimeM ℕ β) (g : α → ℕ)
    (hf : ∀ b a, (f b a).time = g a) (init : β) (l : List α) :
    (foldlMTime f init l).time = (l.map g).sum := by
  induction l generalizing init with
  | nil => simp [foldlMTime]
  | cons x xs ih =>
    simp [foldlMTime, hf, ih]

/-- `TimeM ℕ`-instrumented `Insert(Q, D)` on a sparse Pauli string `s`, charging `opCost |A|`
for each dictionary update on pattern `(A, Q|_A)`. -/
def insertSparseM {n : ℕ} (opCost : ℕ → ℕ) (s : SparsePauliString n) (D : PatternDict n) :
    TimeM ℕ (PatternDict n) :=
  foldlMTime
    (fun acc p ↦ do
      TimeM.tick (opCost p.dom.card)
      pure (acc.increment p))
    D (subpatternsList s.entries)

/-- `TimeM ℕ`-instrumented `Insert(Q, D)` for a Pauli string `Q`. -/
def insertStringM {n : ℕ} (opCost : ℕ → ℕ) (Q : PauliString n) (D : PatternDict n) :
    TimeM ℕ (PatternDict n) :=
  insertSparseM opCost (SparsePauliString.ofPauliString Q) D

/-- `insertSparseM` computes the exact same dictionary as `insertSparse`. -/
theorem insertSparseM_ret {n : ℕ} (opCost : ℕ → ℕ) (s : SparsePauliString n) (D : PatternDict n) :
    (insertSparseM opCost s D).ret = insertSparse s D := by
  rw [insertSparseM, foldlMTime_ret, insertSparse_eq_foldl]
  rfl

/-- `insertStringM` computes the exact same dictionary as `insertString`. -/
theorem insertStringM_ret {n : ℕ} (opCost : ℕ → ℕ) (Q : PauliString n) (D : PatternDict n) :
    (insertStringM opCost Q D).ret = insertString Q D := by
  rw [insertStringM, insertString_eq_insertSparse]
  exact insertSparseM_ret opCost _ D

private theorem map_dom_subpatternsList_sum {n : ℕ} (opCost : ℕ → ℕ) (s : SparsePauliString n) :
    ((subpatternsList s.entries).map fun p ↦ opCost p.dom.card).sum =
      ∑ A ∈ s.toPauliString.support.powerset, opCost A.card := by
  have hnodup := nodup_subpatternsList s.sorted
  rw [← List.sum_toFinset _ hnodup]
  refine Finset.sum_bij (fun p _ ↦ p.dom) ?_ ?_ ?_ ?_
  · intro p hp
    rw [List.mem_toFinset, mem_subpatternsList_iff_contains, contains_iff] at hp
    exact Finset.mem_powerset.mpr hp.1
  · intro p₁ hp₁ p₂ hp₂ hdom
    rw [List.mem_toFinset, mem_subpatternsList_iff_contains] at hp₁ hp₂
    have h1 := (contains_iff_restrict_eq.mp hp₁).2
    have h2 := (contains_iff_restrict_eq.mp hp₂).2
    rw [← h1, ← h2, hdom]
  · intro A hA
    have hsub : A ⊆ s.toPauliString.support := Finset.mem_powerset.mp hA
    refine ⟨s.toPauliString.restrict A, ?_, PauliString.dom_restrict_of_subset hsub⟩
    rw [List.mem_toFinset, mem_subpatternsList_iff_contains]
    exact contains_restrict hsub
  · intro _ _; rfl

/-- Exact time cost of `insertSparseM`: `∑_{A ⊆ supp(Q)} opCost(|A|)`. -/
theorem insertSparseM_time_eq {n : ℕ} (opCost : ℕ → ℕ) (s : SparsePauliString n)
    (D : PatternDict n) :
    (insertSparseM opCost s D).time = ∑ A ∈ s.toPauliString.support.powerset, opCost A.card := by
  rw [insertSparseM, foldlMTime_time_eq_sum _ (fun p ↦ opCost p.dom.card) (fun _ _ ↦ by simp)]
  exact map_dom_subpatternsList_sum opCost s

/-- Exact time cost of `insertStringM`: `∑_{A ⊆ supp(Q)} opCost(|A|)`. -/
theorem insertStringM_time_eq {n : ℕ} (opCost : ℕ → ℕ) (Q : PauliString n) (D : PatternDict n) :
    (insertStringM opCost Q D).time = ∑ A ∈ Q.support.powerset, opCost A.card := by
  rw [insertStringM, insertSparseM_time_eq, SparsePauliString.toPauliString_ofPauliString]

/-- **Lemma 7 (`lem:insertion_cost`, update count)**: inserting a string `Q` of weight `w`
performs exactly `2^w` dictionary updates. -/
theorem insertUpdateCount_eq_two_pow {n : ℕ} (Q : PauliString n) (D : PatternDict n) :
    (insertStringM (fun _ ↦ 1) Q D).time = 2 ^ Q.weight := by
  rw [insertStringM_time_eq, Finset.sum_const, Finset.card_powerset, smul_eq_mul, mul_one,
    PauliString.weight_eq_card_support]

/-- **Lemma 7 (`lem:insertion_cost`, key-length sum)**: the total key length across all updates
when inserting `Q` of weight `w` is `w * 2^{w - 1}`. -/
theorem insertKeyLengthSum_eq {n : ℕ} (Q : PauliString n) (D : PatternDict n) :
    (insertStringM id Q D).time = Q.weight * 2 ^ (Q.weight - 1) := by
  rw [insertStringM_time_eq, PauliString.weight_eq_card_support]
  exact sum_powerset_card_eq Q.support

/-- **Lemma 7 (`lem:insertion_cost`, `O(r)` cost model)**: if dictionary update of key length `r`
costs at most `C * r`, inserting `Q` of weight `w` costs at most `C * (w * 2^w)`. -/
theorem insertStringM_time_le_linear {n C : ℕ} {opCost : ℕ → ℕ}
    (hop : ∀ r, opCost r ≤ C * r) (Q : PauliString n) (D : PatternDict n) :
    (insertStringM opCost Q D).time ≤ C * (Q.weight * 2 ^ Q.weight) := by
  rw [insertStringM_time_eq, PauliString.weight_eq_card_support]
  calc ∑ A ∈ Q.support.powerset, opCost A.card
      ≤ ∑ A ∈ Q.support.powerset, C * A.card := Finset.sum_le_sum fun A _ ↦ hop A.card
    _ = C * ∑ A ∈ Q.support.powerset, A.card := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (Q.support.card * 2 ^ Q.support.card) :=
        Nat.mul_le_mul_left C (sum_powerset_card_le Q.support)

/-- **Lemma 7 (`lem:insertion_cost`, `O(r + 1)` cost model)**: if dictionary update of key length
`r` costs at most `C * (r + 1)`, inserting `Q` of weight `w` costs at most `C * ((w + 1) * 2^w)`,
hence at most `2 * C * (w * 2^w)` for `w ≥ 1`. -/
theorem insertStringM_time_le_affine {n C : ℕ} {opCost : ℕ → ℕ}
    (hop : ∀ r, opCost r ≤ C * (r + 1)) (Q : PauliString n) (D : PatternDict n) :
    (insertStringM opCost Q D).time ≤ C * ((Q.weight + 1) * 2 ^ Q.weight) := by
  rw [insertStringM_time_eq, PauliString.weight_eq_card_support]
  calc ∑ A ∈ Q.support.powerset, opCost A.card
      ≤ ∑ A ∈ Q.support.powerset, C * (A.card + 1) := Finset.sum_le_sum fun A _ ↦ hop A.card
    _ = C * ((∑ A ∈ Q.support.powerset, A.card) + 2 ^ Q.support.card) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_powerset,
          smul_eq_mul, mul_one]
    _ ≤ C * (Q.support.card * 2 ^ Q.support.card + 2 ^ Q.support.card) :=
        Nat.mul_le_mul_left C (Nat.add_le_add_right (sum_powerset_card_le Q.support) _)
    _ = C * ((Q.support.card + 1) * 2 ^ Q.support.card) := by ring

/-- Asymptotic form of Lemma 7 (`O(w 2^w)` as `w → ∞`, including unit-floor `r + 1` cost). -/
theorem insertAffineCost_isBigO :
    (fun w : ℕ ↦ (((w + 1) * 2 ^ w : ℕ) : ℝ)) =O[atTop]
      (fun w : ℕ ↦ ((w * 2 ^ w : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun w hw ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle : (w + 1) * 2 ^ w ≤ 2 * (w * 2 ^ w) := by
    have : w + 1 ≤ 2 * w := by omega
    calc (w + 1) * 2 ^ w ≤ (2 * w) * 2 ^ w := Nat.mul_le_mul_right _ this
      _ = 2 * (w * 2 ^ w) := by ring
  exact_mod_cast hle

/-- All sublists of a list of qubit indices (used to enumerate `A ⊆ supp(P)` in `TimeM`). -/
def indexSublists {n : ℕ} : List (Fin n) → List (List (Fin n))
  | [] => [[]]
  | j :: rest =>
    let sub := indexSublists rest
    sub ++ sub.map (j :: ·)

private theorem nodup_of_mem_indexSublists {n : ℕ} {l a : List (Fin n)} (hl : l.Nodup)
    (ha : a ∈ indexSublists l) :
    a.Nodup ∧ a.toFinset ⊆ l.toFinset := by
  induction l generalizing a with
  | nil =>
    simp only [indexSublists, List.mem_singleton] at ha
    subst ha; simp
  | cons j rest ih =>
    rw [List.nodup_cons] at hl
    simp only [indexSublists, List.mem_append, List.mem_map] at ha
    rcases ha with hrest | ⟨b, hb, rfl⟩
    · obtain ⟨hnd, hsub⟩ := ih hl.2 hrest
      exact ⟨hnd, hsub.trans (by simp [Finset.subset_insert])⟩
    · obtain ⟨hnd, hsub⟩ := ih hl.2 hb
      have hj_not : j ∉ b := fun hjb ↦
        hl.1 (List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hjb)))
      refine ⟨List.nodup_cons.mpr ⟨hj_not, hnd⟩, ?_⟩
      intro k hk
      simp only [List.toFinset_cons, Finset.mem_insert] at hk ⊢
      rcases hk with rfl | hkb
      · exact .inl rfl
      · exact .inr (hsub hkb)

private theorem indexSublists_toFinset_nodup {n : ℕ} {l : List (Fin n)} (hl : l.Nodup) :
    ((indexSublists l).map List.toFinset).Nodup := by
  induction l with
  | nil => simp [indexSublists]
  | cons j rest ih =>
    rw [List.nodup_cons] at hl
    have hrest := ih hl.2
    simp only [indexSublists, List.map_append, List.map_map]
    rw [List.nodup_append]
    refine ⟨hrest, ?_, ?_⟩
    · have hmap : ((indexSublists rest).map (List.toFinset ∘ (j :: ·))) =
          ((indexSublists rest).map List.toFinset).map (insert j) := by
        simp [List.map_map, Function.comp_def, List.toFinset_cons]
      rw [hmap, List.nodup_map_iff_inj_on hrest]
      intro A hA B hB heq
      rw [List.mem_map] at hA hB
      rcases hA with ⟨a, ha, rfl⟩
      rcases hB with ⟨b, hb, rfl⟩
      have hjA : j ∉ a.toFinset := fun h ↦
        hl.1 (List.mem_toFinset.mp ((nodup_of_mem_indexSublists hl.2 ha).2 h))
      have hjB : j ∉ b.toFinset := fun h ↦
        hl.1 (List.mem_toFinset.mp ((nodup_of_mem_indexSublists hl.2 hb).2 h))
      have := congrArg (fun u ↦ u.erase j) heq
      simpa [Finset.erase_insert hjA, Finset.erase_insert hjB] using this
    · intro A hA B hB heq
      rw [List.mem_map] at hA hB
      rcases hA with ⟨a, ha, rfl⟩
      rcases hB with ⟨b, hb, rfl⟩
      have hjA : j ∉ a.toFinset := fun h ↦
        hl.1 (List.mem_toFinset.mp ((nodup_of_mem_indexSublists hl.2 ha).2 h))
      have hjB : j ∈ (j :: b).toFinset := by simp
      exact hjA (heq ▸ hjB)

private theorem mem_indexSublists_toFinset_iff {n : ℕ} {l : List (Fin n)} (hl : l.Nodup)
    (A : Finset (Fin n)) :
    A ∈ (indexSublists l).map List.toFinset ↔ A ⊆ l.toFinset := by
  induction l generalizing A with
  | nil =>
    simp only [indexSublists, List.map_cons, List.map_nil, List.mem_singleton, List.toFinset_nil,
      Finset.subset_empty]
  | cons j rest ih =>
    rw [List.nodup_cons] at hl
    simp only [indexSublists, List.map_append, List.mem_append, List.map_map]
    have hmap : ((indexSublists rest).map (List.toFinset ∘ (j :: ·))) =
        ((indexSublists rest).map List.toFinset).map (insert j) := by
      simp [List.map_map, Function.comp_def, List.toFinset_cons]
    rw [hmap, ih hl.2, List.mem_map]
    constructor
    · rintro (hsub | ⟨B, hB, rfl⟩)
      · exact hsub.trans (by simp [Finset.subset_insert])
      · rw [ih hl.2] at hB
        intro k hk
        simp only [Finset.mem_insert, List.toFinset_cons] at hk ⊢
        rcases hk with rfl | hkB
        · exact .inl rfl
        · exact .inr (hB hkB)
    · intro hsub
      by_cases hj : j ∈ A
      · right
        refine ⟨A.erase j, ?_, Finset.insert_erase hj⟩
        rw [ih hl.2]
        intro k hk
        have hkne : k ≠ j := Finset.ne_of_mem_erase hk
        have hkin := hsub (Finset.mem_of_mem_erase hk)
        simp only [List.toFinset_cons, Finset.mem_insert] at hkin
        exact hkin.resolve_left hkne
      · left
        intro k hk
        have hkne : k ≠ j := fun h ↦ hj (h ▸ hk)
        have hkin := hsub hk
        simp only [List.toFinset_cons, Finset.mem_insert] at hkin
        exact hkin.resolve_left hkne

private theorem sum_map_indexSublists {n : ℕ} {M : Type*} [AddCommMonoid M]
    (l : List (Fin n)) (hl : l.Nodup) (f : Finset (Fin n) → M) :
    ((indexSublists l).map fun a ↦ f a.toFinset).sum = ∑ A ∈ l.toFinset.powerset, f A := by
  have h1 : ((indexSublists l).map fun a ↦ f a.toFinset) =
      ((indexSublists l).map List.toFinset).map f := by
    rw [List.map_map]; rfl
  rw [h1, ← List.sum_toFinset _ (indexSublists_toFinset_nodup hl)]
  congr 1
  ext A
  rw [List.mem_toFinset, mem_indexSublists_toFinset_iff hl, Finset.mem_powerset]

/-- `TimeM ℕ`-instrumented inner loop of `AntiCountAgainstPrevious` for a fixed subset
`a ⊆ supp(P)`. -/
def querySubsetM {n : ℕ} (opCost : ℕ → ℕ) (P : PauliString n) (D : PatternDict n)
    (a : List (Fin n)) : TimeM ℕ ℕ :=
  foldlMTime
    (fun acc p ↦ do
      TimeM.tick (opCost p.dom.card)
      pure (acc + D.lookup p))
    0 (conflictingList P a)

private theorem foldl_add_eq_sum {α : Type*} (f : α → ℕ) (init : ℕ) (l : List α) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp [ih, Nat.add_assoc]

private theorem foldl_add_int_eq_sum {α : Type*} (f : α → ℤ) (init : ℤ) (l : List α) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp [ih, add_assoc]

private theorem querySubsetM_ret {n : ℕ} (opCost : ℕ → ℕ) (P : PauliString n) (D : PatternDict n)
    {a : List (Fin n)} (ha : a.Nodup) :
    (querySubsetM opCost P D a).ret = conflictPatternSum D P a.toFinset := by
  rw [querySubsetM, foldlMTime_ret, conflictPatternSum_eq_sum]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  have hfold : (conflictingList P a).foldl (fun acc p ↦ acc + D.lookup p) 0 =
      ((conflictingList P a).map D.lookup).sum := by
    simpa using foldl_add_eq_sum D.lookup 0 (conflictingList P a)
  rw [hfold, ← List.sum_toFinset _ (nodup_conflictingList P ha)]
  congr 1
  ext p
  rw [List.mem_toFinset, mem_conflictingList_iff P ha, mem_conflictingAssignments]
  simp

private theorem querySubsetM_time {n : ℕ} (opCost : ℕ → ℕ) (P : PauliString n) (D : PatternDict n)
    {a : List (Fin n)} (ha : a.Nodup) (hsub : a.toFinset ⊆ P.support) :
    (querySubsetM opCost P D a).time = 2 ^ a.toFinset.card * opCost a.toFinset.card := by
  rw [querySubsetM, foldlMTime_time_eq_sum _ (fun p ↦ opCost p.dom.card) (fun _ _ ↦ by simp)]
  have hmap : ((conflictingList P a).map fun p ↦ opCost p.dom.card) =
      List.replicate (conflictingList P a).length (opCost a.toFinset.card) := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      simp only [List.getElem_map, List.getElem_replicate]
      have hidx : idx < (conflictingList P a).length := by simpa using h1
      have hmem : (conflictingList P a)[idx] ∈ conflictingList P a := List.getElem_mem hidx
      rw [((mem_conflictingList_iff P ha _).mp hmem).1]
  rw [hmap, List.sum_replicate, smul_eq_mul, length_conflictingList P,
    List.toFinset_card_of_nodup ha]
  intro j hj
  exact PauliString.mem_support.mp (hsub (List.mem_toFinset.mpr hj))

/-- `TimeM ℕ`-instrumented `AntiCountAgainstPrevious(P, D, N)` (Section 4.4), executing the exact
nested loops over `A ⊆ supp(P)` and `a ∈ ConflictingAssignments(P, A)` and charging `opCost |A|`
per dictionary lookup. -/
def antiCountAgainstPreviousM {n : ℕ} (opCost : ℕ → ℕ) (P : PauliString n) (D : PatternDict n)
    (N : ℕ) : TimeM ℕ ℕ := do
  let suppList := (SparsePauliString.ofPauliString P).entries.map Prod.fst
  let Z ← foldlMTime
    (fun (Z : ℤ) (a : List (Fin n)) ↦ do
      let F ← querySubsetM opCost P D a
      pure (Z + (-2 : ℤ) ^ a.length * (F : ℤ)))
    (0 : ℤ) (indexSublists suppList)
  pure (((N : ℤ) - Z) / 2).toNat

private theorem ofPauliString_fst_nodup {n : ℕ} (P : PauliString n) :
    ((SparsePauliString.ofPauliString P).entries.map Prod.fst).Nodup :=
  List.pairwise_map.mpr ((SparsePauliString.ofPauliString P).sorted.imp fun h ↦ ne_of_lt h)

private theorem ofPauliString_fst_toFinset {n : ℕ} (P : PauliString n) :
    ((SparsePauliString.ofPauliString P).entries.map Prod.fst).toFinset = P.support := by
  ext j
  rw [List.mem_toFinset, List.mem_map]
  have hmem := SparsePauliString.mem_support_toPauliString_iff (SparsePauliString.ofPauliString P) j
  rw [SparsePauliString.toPauliString_ofPauliString] at hmem
  rw [hmem]
  constructor
  · rintro ⟨⟨i, a⟩, ha, rfl⟩; exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩; exact ⟨(j, a), ha, rfl⟩

/-- `antiCountAgainstPreviousM` returns the exact same integer as `antiCountAgainstPrevious`. -/
theorem antiCountAgainstPreviousM_ret {n : ℕ} (opCost : ℕ → ℕ) (P : PauliString n)
    (D : PatternDict n) (N : ℕ) :
    (antiCountAgainstPreviousM opCost P D N).ret = antiCountAgainstPrevious P D N := by
  rw [antiCountAgainstPreviousM, antiCountAgainstPrevious_eq_toNat]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  congr 3
  rw [foldlMTime_ret, zetaSum_eq_sum]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  set l := (SparsePauliString.ofPauliString P).entries.map Prod.fst
  have hl : l.Nodup := ofPauliString_fst_nodup P
  have hl_fin : l.toFinset = P.support := ofPauliString_fst_toFinset P
  have hfold :
      (indexSublists l).foldl
        (fun (Z : ℤ) (a : List (Fin n)) ↦
          Z + (-2 : ℤ) ^ a.length * ((querySubsetM opCost P D a).ret : ℤ)) 0 =
        ((indexSublists l).map fun a ↦
          (-2 : ℤ) ^ a.length * ((querySubsetM opCost P D a).ret : ℤ)).sum := by
    simpa using foldl_add_int_eq_sum
      (fun a ↦ (-2 : ℤ) ^ a.length * ((querySubsetM opCost P D a).ret : ℤ)) 0 (indexSublists l)
  rw [hfold]
  have hcongr :
      ((indexSublists l).map fun a ↦
        (-2 : ℤ) ^ a.length * ((querySubsetM opCost P D a).ret : ℤ)) =
      ((indexSublists l).map fun a ↦
        (-2 : ℤ) ^ a.toFinset.card * (conflictPatternSum D P a.toFinset : ℤ)) := by
    refine List.map_congr_left fun a ha ↦ ?_
    obtain ⟨ha_nd, _⟩ := nodup_of_mem_indexSublists hl ha
    rw [querySubsetM_ret opCost P D ha_nd, List.toFinset_card_of_nodup ha_nd]
  rw [hcongr, sum_map_indexSublists l hl
    (fun A ↦ (-2 : ℤ) ^ A.card * (conflictPatternSum D P A : ℤ)), hl_fin]

/-- Exact time cost of `antiCountAgainstPreviousM`:
`∑_{A ⊆ supp(P)} 2^{|A|} * opCost(|A|)`. -/
theorem antiCountAgainstPreviousM_time_eq {n : ℕ} (opCost : ℕ → ℕ) (P : PauliString n)
    (D : PatternDict n) (N : ℕ) :
    (antiCountAgainstPreviousM opCost P D N).time =
      ∑ A ∈ P.support.powerset, 2 ^ A.card * opCost A.card := by
  unfold antiCountAgainstPreviousM
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  set l := (SparsePauliString.ofPauliString P).entries.map Prod.fst
  have hl : l.Nodup := ofPauliString_fst_nodup P
  have hl_fin : l.toFinset = P.support := ofPauliString_fst_toFinset P
  rw [foldlMTime_time_eq_sum _ (fun a ↦ (querySubsetM opCost P D a).time)
    (fun _ _ ↦ by simp)]
  have hcongr :
      ((indexSublists l).map fun a ↦ (querySubsetM opCost P D a).time) =
      ((indexSublists l).map fun a ↦ 2 ^ a.toFinset.card * opCost a.toFinset.card) := by
    refine List.map_congr_left fun a ha ↦ ?_
    obtain ⟨ha_nd, ha_sub⟩ := nodup_of_mem_indexSublists hl ha
    rw [hl_fin] at ha_sub
    exact querySubsetM_time opCost P D ha_nd ha_sub
  rw [hcongr, sum_map_indexSublists l hl (fun A ↦ 2 ^ A.card * opCost A.card), hl_fin]

/-- **Lemma 8 (`lem:query-cost`, lookup count)**: for a query string `P` of weight `w`,
`AntiCountAgainstPrevious` performs exactly `3^w` dictionary lookups. -/
theorem queryLookupCount_eq_three_pow {n : ℕ} (P : PauliString n) (D : PatternDict n) (N : ℕ) :
    (antiCountAgainstPreviousM (fun _ ↦ 1) P D N).time = 3 ^ P.weight := by
  rw [antiCountAgainstPreviousM_time_eq, PauliString.weight_eq_card_support]
  simpa using sum_powerset_two_pow P.support

/-- **Lemma 8 (`lem:query-cost`, key-length sum)**: total key length across all lookups for a query
string `P` of weight `w` is `2 * w * 3^{w - 1}`. -/
theorem queryKeyLengthSum_eq {n : ℕ} (P : PauliString n) (D : PatternDict n) (N : ℕ) :
    (antiCountAgainstPreviousM id P D N).time = 2 * P.weight * 3 ^ (P.weight - 1) := by
  rw [antiCountAgainstPreviousM_time_eq, PauliString.weight_eq_card_support]
  exact sum_powerset_two_pow_mul_card P.support

/-- **Lemma 8 (`lem:query-cost`, `O(r)` cost model)**: if lookup of key length `r` costs at most
`C * r`, querying `P` of weight `w` costs at most `C * (w * 3^w)`. -/
theorem antiCountAgainstPreviousM_time_le_linear {n C : ℕ} {opCost : ℕ → ℕ}
    (hop : ∀ r, opCost r ≤ C * r) (P : PauliString n) (D : PatternDict n) (N : ℕ) :
    (antiCountAgainstPreviousM opCost P D N).time ≤ C * (P.weight * 3 ^ P.weight) := by
  rw [antiCountAgainstPreviousM_time_eq, PauliString.weight_eq_card_support]
  calc ∑ A ∈ P.support.powerset, 2 ^ A.card * opCost A.card
      ≤ ∑ A ∈ P.support.powerset, 2 ^ A.card * (C * A.card) :=
        Finset.sum_le_sum fun A _ ↦ Nat.mul_le_mul_left _ (hop A.card)
    _ = C * ∑ A ∈ P.support.powerset, 2 ^ A.card * A.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ ↦ by ring
    _ ≤ C * (P.support.card * 3 ^ P.support.card) :=
        Nat.mul_le_mul_left C (sum_powerset_two_pow_mul_card_le P.support)

/-- **Lemma 8 (`lem:query-cost`, `O(r + 1)` cost model)**: if lookup of key length `r` costs at
most `C * (r + 1)`, querying `P` of weight `w` costs at most `C * ((w + 1) * 3^w)`. -/
theorem antiCountAgainstPreviousM_time_le_affine {n C : ℕ} {opCost : ℕ → ℕ}
    (hop : ∀ r, opCost r ≤ C * (r + 1)) (P : PauliString n) (D : PatternDict n) (N : ℕ) :
    (antiCountAgainstPreviousM opCost P D N).time ≤ C * ((P.weight + 1) * 3 ^ P.weight) := by
  rw [antiCountAgainstPreviousM_time_eq, PauliString.weight_eq_card_support]
  calc ∑ A ∈ P.support.powerset, 2 ^ A.card * opCost A.card
      ≤ ∑ A ∈ P.support.powerset, C * (2 ^ A.card * A.card + 2 ^ A.card) := by
        refine Finset.sum_le_sum fun A _ ↦ ?_
        calc 2 ^ A.card * opCost A.card
            ≤ 2 ^ A.card * (C * (A.card + 1)) := Nat.mul_le_mul_left _ (hop A.card)
          _ = C * (2 ^ A.card * A.card + 2 ^ A.card) := by ring
    _ = C * ((∑ A ∈ P.support.powerset, 2 ^ A.card * A.card) + 3 ^ P.support.card) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_powerset_two_pow]
    _ ≤ C * (P.support.card * 3 ^ P.support.card + 3 ^ P.support.card) :=
        Nat.mul_le_mul_left C (Nat.add_le_add_right (sum_powerset_two_pow_mul_card_le P.support) _)
    _ = C * ((P.support.card + 1) * 3 ^ P.support.card) := by ring

/-- Asymptotic form of Lemma 8 (`O(w 3^w)` as `w → ∞`, including unit-floor `r + 1` cost). -/
theorem queryAffineCost_isBigO :
    (fun w : ℕ ↦ (((w + 1) * 3 ^ w : ℕ) : ℝ)) =O[atTop]
      (fun w : ℕ ↦ ((w * 3 ^ w : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun w hw ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle : (w + 1) * 3 ^ w ≤ 2 * (w * 3 ^ w) := by
    have : w + 1 ≤ 2 * w := by omega
    calc (w + 1) * 3 ^ w ≤ (2 * w) * 3 ^ w := Nat.mul_le_mul_right _ this
      _ = 2 * (w * 3 ^ w) := by ring
  exact_mod_cast hle

/-! ### 3. Total time and space complexity (Theorem 9) -/

/-- `TimeM ℕ`-instrumented loop step of `CountAllAnticommutingPairs`. -/
def countStepM {n : ℕ} (opCost : ℕ → ℕ) (st : CountState n) (P : PauliString n) :
    TimeM ℕ (CountState n) := do
  let c ← antiCountAgainstPreviousM opCost P st.dict st.inserted
  let D' ← insertStringM opCost P st.dict
  pure ⟨D', st.inserted + 1, st.total + c⟩

/-- `TimeM ℕ`-instrumented `CountAllAnticommutingPairs(P⁽¹⁾, ..., P⁽ᵐ⁾)` returning the final
`CountState` (total anticommuting pair count + final dictionary). -/
def countAllAnticommutingPairsM {n m : ℕ} (opCost : ℕ → ℕ) (P : Fin m → PauliString n) :
    TimeM ℕ (CountState n) :=
  foldlMTime (countStepM opCost) ⟨PatternDict.empty n, 0, 0⟩ (List.ofFn P)

/-- `countAllAnticommutingPairsM` returns the exact `CountState` of `countLoopList`. -/
theorem countAllAnticommutingPairsM_ret {n m : ℕ} (opCost : ℕ → ℕ) (P : Fin m → PauliString n) :
    (countAllAnticommutingPairsM opCost P).ret = countLoopList (List.ofFn P) := by
  rw [countAllAnticommutingPairsM, foldlMTime_ret, countLoopList_eq_foldl]
  congr 1
  funext st Q
  rw [countStep_eq]
  simp [countStepM, antiCountAgainstPreviousM_ret, insertStringM_ret]

/-- `countAllAnticommutingPairsM` returns the exact anticommutation count `A(P⁽¹⁾, ..., P⁽ᵐ⁾)`. -/
theorem countAllAnticommutingPairsM_ret_total {n m : ℕ} (opCost : ℕ → ℕ)
    (P : Fin m → PauliString n) :
    (countAllAnticommutingPairsM opCost P).ret.total = PauliString.anticommCount P := by
  rw [countAllAnticommutingPairsM_ret, ← countAllAnticommutingPairs_eq_total]
  exact countAllAnticommutingPairs_eq_anticommCount P

/-- Exact total time of `CountAllAnticommutingPairs`: sum over `i` of query cost plus insertion
cost for `P⁽ⁱ⁾`. -/
theorem countAllAnticommutingPairsM_time_eq {n m : ℕ} (opCost : ℕ → ℕ)
    (P : Fin m → PauliString n) :
    (countAllAnticommutingPairsM opCost P).time =
      ∑ i : Fin m,
        ((∑ A ∈ (P i).support.powerset, 2 ^ A.card * opCost A.card) +
          ∑ A ∈ (P i).support.powerset, opCost A.card) := by
  rw [countAllAnticommutingPairsM,
    foldlMTime_time_eq_sum _
      (fun Q ↦ (∑ A ∈ Q.support.powerset, 2 ^ A.card * opCost A.card) +
        ∑ A ∈ Q.support.powerset, opCost A.card)
      (fun st Q ↦ by
        simp [countStepM, antiCountAgainstPreviousM_time_eq, insertStringM_time_eq])]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

/-- Total key-length storage used by all distinct keys in dictionary `D`. -/
def dictKeyLengthSpace {n : ℕ} (D : PatternDict n) : ℕ :=
  ∑ p ∈ D.keys, p.dom.card

/-- Total dictionary storage counting both key lengths and `1` count word per distinct key. -/
def dictTotalSpace {n : ℕ} (D : PatternDict n) : ℕ :=
  ∑ p ∈ D.keys, (p.dom.card + 1)

@[simp]
theorem dictKeyLengthSpace_empty {n : ℕ} :
    dictKeyLengthSpace (PatternDict.empty (n := n)) = 0 := by
  simp [dictKeyLengthSpace]

@[simp]
theorem dictTotalSpace_empty {n : ℕ} :
    dictTotalSpace (PatternDict.empty (n := n)) = 0 := by
  simp [dictTotalSpace]

theorem dictTotalSpace_eq_keyLengthSpace_add_card {n : ℕ} (D : PatternDict n) :
    dictTotalSpace D = dictKeyLengthSpace D + D.keys.card := by
  simp [dictTotalSpace, dictKeyLengthSpace, Finset.sum_add_distrib]

theorem le_dictKeyLengthSpace_of_mem {n : ℕ} {D : PatternDict n} {p : PauliPattern n}
    (hp : p ∈ D.keys) :
    p.dom.card ≤ dictKeyLengthSpace D := by
  exact Finset.single_le_sum (f := fun q ↦ q.dom.card) (fun _ _ ↦ Nat.zero_le _) hp

private theorem sum_union_le_nat {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private theorem keys_countLoopList_subset {n : ℕ} (Ps : List (PauliString n)) :
    (countLoopList Ps).dict.keys.card ≤ (Ps.map fun Q ↦ 2 ^ Q.weight).sum ∧
      dictKeyLengthSpace (countLoopList Ps).dict ≤
        (Ps.map fun Q ↦ Q.weight * 2 ^ (Q.weight - 1)).sum := by
  induction Ps using List.reverseRecOn with
  | nil => simp [dictKeyLengthSpace]
  | append_singleton Ps Q ih =>
    rw [countLoopList_append_singleton, countStep_eq, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton]
    dsimp only
    set s := SparsePauliString.ofPauliString Q
    have hcard_sub : (subpatternsList s.entries).toFinset.card = 2 ^ Q.weight := by
      rw [List.toFinset_card_of_nodup (nodup_subpatternsList s.sorted), length_subpatternsList,
        s.entries_length_eq_weight, SparsePauliString.toPauliString_ofPauliString]
    have hlen_sub : ∑ p ∈ (subpatternsList s.entries).toFinset, p.dom.card =
        Q.weight * 2 ^ (Q.weight - 1) := by
      rw [List.sum_toFinset _ (nodup_subpatternsList s.sorted)]
      have hmap := map_dom_subpatternsList_sum (fun r ↦ r) s
      rw [hmap, SparsePauliString.toPauliString_ofPauliString, PauliString.weight_eq_card_support]
      exact sum_powerset_card_eq Q.support
    constructor
    · rw [keys_insertString]
      calc ((countLoopList Ps).dict.keys ∪ (subpatternsList s.entries).toFinset).card
          ≤ (countLoopList Ps).dict.keys.card + (subpatternsList s.entries).toFinset.card :=
            Finset.card_union_le _ _
        _ ≤ (Ps.map fun R ↦ 2 ^ R.weight).sum + 2 ^ Q.weight := by
            rw [hcard_sub]; exact Nat.add_le_add_right ih.1 _
    · unfold dictKeyLengthSpace
      rw [keys_insertString]
      calc ∑ p ∈ (countLoopList Ps).dict.keys ∪ (subpatternsList s.entries).toFinset, p.dom.card
          ≤ (∑ p ∈ (countLoopList Ps).dict.keys, p.dom.card) +
              ∑ p ∈ (subpatternsList s.entries).toFinset, p.dom.card :=
            sum_union_le_nat _ _ _
        _ ≤ (Ps.map fun R ↦ R.weight * 2 ^ (R.weight - 1)).sum + Q.weight * 2 ^ (Q.weight - 1) := by
            rw [hlen_sub]; exact Nat.add_le_add_right ih.2 _

/-- **Lemma 7 (`lem:insertion_cost`, part 2)**: the number of distinct dictionary keys stored after
inserting `P⁽¹⁾, ..., P⁽ᵐ⁾` is at most `∑_i 2^{wt(P⁽ⁱ⁾)}`. -/
theorem card_keys_after_inserts_le {n m : ℕ} (opCost : ℕ → ℕ) (P : Fin m → PauliString n) :
    (countAllAnticommutingPairsM opCost P).ret.dict.keys.card ≤
      ∑ i : Fin m, 2 ^ (P i).weight := by
  rw [countAllAnticommutingPairsM_ret]
  have h := (keys_countLoopList_subset (List.ofFn P)).1
  simpa [List.map_ofFn, List.sum_ofFn] using h

/-- **Theorem 9 (Total complexity — key-length space)**: dictionary key storage is at most
`∑_i w_i * 2^{w_i - 1} ≤ ∑_i w_i * 2^{w_i}`. -/
theorem totalDictKeyLengthSpace_le {n m : ℕ} (opCost : ℕ → ℕ) (P : Fin m → PauliString n) :
    dictKeyLengthSpace (countAllAnticommutingPairsM opCost P).ret.dict ≤
      ∑ i : Fin m, (P i).weight * 2 ^ (P i).weight := by
  rw [countAllAnticommutingPairsM_ret]
  have h := (keys_countLoopList_subset (List.ofFn P)).2
  rw [List.map_ofFn, List.sum_ofFn] at h
  refine le_trans h (Finset.sum_le_sum fun i _ ↦ ?_)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ 1))

/-- **Theorem 9 (Total complexity — space with `1` count word per key, `k`-local)**:
if `w_i ≤ k` for every `i` and `1 ≤ k`, total dictionary space (key lengths + counts) is at most
`2 * (m * k * 2^k)` (even when some strings have weight `0`). -/
theorem totalDictTotalSpace_le_kLocal {n m k : ℕ} (hk : 1 ≤ k) (opCost : ℕ → ℕ)
    (P : Fin m → PauliString n) (hloc : ∀ i, (P i).IsKLocal k) :
    dictTotalSpace (countAllAnticommutingPairsM opCost P).ret.dict ≤ 2 * (m * k * 2 ^ k) := by
  have hsplit : dictTotalSpace (countAllAnticommutingPairsM opCost P).ret.dict =
      dictKeyLengthSpace (countAllAnticommutingPairsM opCost P).ret.dict +
        (countAllAnticommutingPairsM opCost P).ret.dict.keys.card := by
    simp [dictTotalSpace, dictKeyLengthSpace, Finset.sum_add_distrib]
  rw [hsplit]
  have h1 := totalDictKeyLengthSpace_le opCost P
  have h2 := card_keys_after_inserts_le opCost P
  have hb1 : ∑ i : Fin m, (P i).weight * 2 ^ (P i).weight ≤ m * (k * 2 ^ k) := by
    calc ∑ i : Fin m, (P i).weight * 2 ^ (P i).weight
        ≤ ∑ _i : Fin m, k * 2 ^ k := Finset.sum_le_sum fun i _ ↦ by
          have hi : (P i).weight ≤ k := PauliString.isKLocal_iff.mp (hloc i)
          exact Nat.mul_le_mul hi (Nat.pow_le_pow_right (by omega) hi)
      _ = m * (k * 2 ^ k) := by simp
  have hb2 : ∑ i : Fin m, 2 ^ (P i).weight ≤ m * (k * 2 ^ k) := by
    calc ∑ i : Fin m, 2 ^ (P i).weight
        ≤ ∑ _i : Fin m, 1 * 2 ^ k := Finset.sum_le_sum fun i _ ↦ by
          have hi : (P i).weight ≤ k := PauliString.isKLocal_iff.mp (hloc i)
          simpa using Nat.pow_le_pow_right (by omega) hi
      _ ≤ ∑ _i : Fin m, k * 2 ^ k :=
          Finset.sum_le_sum fun _ _ ↦ Nat.mul_le_mul_right _ hk
      _ = m * (k * 2 ^ k) := by simp
  calc dictKeyLengthSpace (countAllAnticommutingPairsM opCost P).ret.dict +
        (countAllAnticommutingPairsM opCost P).ret.dict.keys.card
      ≤ m * (k * 2 ^ k) + m * (k * 2 ^ k) := Nat.add_le_add (le_trans h1 hb1) (le_trans h2 hb2)
    _ = 2 * (m * k * 2 ^ k) := by ring

/-- **Theorem 9 (Total complexity — `O(r)` cost model)**: total time is at most
`2 * C * ∑_i w_i * 3^{w_i}`. -/
theorem totalCountTime_le_linear {n m C : ℕ} {opCost : ℕ → ℕ}
    (hop : ∀ r, opCost r ≤ C * r) (P : Fin m → PauliString n) :
    (countAllAnticommutingPairsM opCost P).time ≤
      2 * C * ∑ i : Fin m, (P i).weight * 3 ^ (P i).weight := by
  rw [countAllAnticommutingPairsM_time_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hq : ∑ A ∈ (P i).support.powerset, 2 ^ A.card * opCost A.card ≤
      C * ((P i).weight * 3 ^ (P i).weight) := by
    simpa [antiCountAgainstPreviousM_time_eq] using
      antiCountAgainstPreviousM_time_le_linear hop (P i) (PatternDict.empty n) 0
  have hi : ∑ A ∈ (P i).support.powerset, opCost A.card ≤
      C * ((P i).weight * 2 ^ (P i).weight) := by
    simpa [insertStringM_time_eq] using
      insertStringM_time_le_linear hop (P i) (PatternDict.empty n)
  have h23 : 2 ^ (P i).weight ≤ 3 ^ (P i).weight := Nat.pow_le_pow_left (by omega) _
  have hi' : C * ((P i).weight * 2 ^ (P i).weight) ≤ C * ((P i).weight * 3 ^ (P i).weight) :=
    Nat.mul_le_mul_left C (Nat.mul_le_mul_left _ h23)
  calc (∑ A ∈ (P i).support.powerset, 2 ^ A.card * opCost A.card) +
        ∑ A ∈ (P i).support.powerset, opCost A.card
      ≤ C * ((P i).weight * 3 ^ (P i).weight) + C * ((P i).weight * 3 ^ (P i).weight) :=
        Nat.add_le_add hq (le_trans hi hi')
    _ = 2 * C * ((P i).weight * 3 ^ (P i).weight) := by ring

/-- **Theorem 9 (Total complexity — `O(r + 1)` cost model)**: total time is at most
`2 * C * ∑_i (w_i + 1) * 3^{w_i}` unconditionally. -/
theorem totalCountTime_le_affine {n m C : ℕ} {opCost : ℕ → ℕ}
    (hop : ∀ r, opCost r ≤ C * (r + 1)) (P : Fin m → PauliString n) :
    (countAllAnticommutingPairsM opCost P).time ≤
      2 * C * ∑ i : Fin m, ((P i).weight + 1) * 3 ^ (P i).weight := by
  rw [countAllAnticommutingPairsM_time_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hq : ∑ A ∈ (P i).support.powerset, 2 ^ A.card * opCost A.card ≤
      C * (((P i).weight + 1) * 3 ^ (P i).weight) := by
    simpa [antiCountAgainstPreviousM_time_eq] using
      antiCountAgainstPreviousM_time_le_affine hop (P i) (PatternDict.empty n) 0
  have hi : ∑ A ∈ (P i).support.powerset, opCost A.card ≤
      C * (((P i).weight + 1) * 2 ^ (P i).weight) := by
    simpa [insertStringM_time_eq] using
      insertStringM_time_le_affine hop (P i) (PatternDict.empty n)
  have h23 : 2 ^ (P i).weight ≤ 3 ^ (P i).weight := Nat.pow_le_pow_left (by omega) _
  have hi' : C * (((P i).weight + 1) * 2 ^ (P i).weight) ≤
      C * (((P i).weight + 1) * 3 ^ (P i).weight) :=
    Nat.mul_le_mul_left C (Nat.mul_le_mul_left _ h23)
  calc (∑ A ∈ (P i).support.powerset, 2 ^ A.card * opCost A.card) +
        ∑ A ∈ (P i).support.powerset, opCost A.card
      ≤ C * (((P i).weight + 1) * 3 ^ (P i).weight) +
          C * (((P i).weight + 1) * 3 ^ (P i).weight) :=
        Nat.add_le_add hq (le_trans hi hi')
    _ = 2 * C * (((P i).weight + 1) * 3 ^ (P i).weight) := by ring

/-- **Theorem 9 (Total complexity — `k`-local `O(m k 3^k)` bound)**: if `w_i ≤ k` for every `i`
and `1 ≤ k`, total time under `opCost r ≤ C * (r + 1)` is at most `4 * C * (m * k * 3^k)`. -/
theorem totalCountTime_le_kLocal {n m k C : ℕ} (hk : 1 ≤ k) {opCost : ℕ → ℕ}
    (hop : ∀ r, opCost r ≤ C * (r + 1)) (P : Fin m → PauliString n)
    (hloc : ∀ i, (P i).IsKLocal k) :
    (countAllAnticommutingPairsM opCost P).time ≤ 4 * C * (m * k * 3 ^ k) := by
  have haff := totalCountTime_le_affine hop P
  have hsum : ∑ i : Fin m, ((P i).weight + 1) * 3 ^ (P i).weight ≤ m * (2 * k * 3 ^ k) := by
    calc ∑ i : Fin m, ((P i).weight + 1) * 3 ^ (P i).weight
        ≤ ∑ _i : Fin m, 2 * k * 3 ^ k := Finset.sum_le_sum fun i _ ↦ by
          have hi : (P i).weight ≤ k := PauliString.isKLocal_iff.mp (hloc i)
          have hw : (P i).weight + 1 ≤ 2 * k := by omega
          exact Nat.mul_le_mul hw (Nat.pow_le_pow_right (by omega) hi)
      _ = m * (2 * k * 3 ^ k) := by simp
  calc (countAllAnticommutingPairsM opCost P).time
      ≤ 2 * C * (m * (2 * k * 3 ^ k)) := le_trans haff (Nat.mul_le_mul_left _ hsum)
    _ = 4 * C * (m * k * 3 ^ k) := by ring

/-! ### 4. Expected time under randomized hash tables (`PMF Ω`) -/

/-- Expected value `𝔼_{ω ∼ μ}[T(ω)]` in `ℝ≥0∞` for a random nonnegative integer cost `T` over a
probability distribution `μ : PMF Ω`. -/
noncomputable def expectedTime {Ω : Type*} (μ : PMF Ω) (T : Ω → ℕ) : ℝ≥0∞ :=
  ∑' ω : Ω, μ ω * (T ω : ℝ≥0∞)

/-- Semantic equation for `expectedTime`. -/
theorem expectedTime_eq_tsum {Ω : Type*} (μ : PMF Ω) (T : Ω → ℕ) :
    expectedTime μ T = ∑' ω : Ω, μ ω * (T ω : ℝ≥0∞) := by
  rfl

/-- Linearity of expectation for a finite sum of random nonnegative integer costs. -/
theorem expectedTime_finset_sum {Ω ι : Type*} (μ : PMF Ω) (s : Finset ι) (f : ι → Ω → ℕ) :
    expectedTime μ (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, expectedTime μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expectedTime]
  | insert a t hat ih =>
    simp only [Finset.sum_insert hat, ← ih]
    unfold expectedTime
    have hsplit : (fun ω ↦ μ ω * ((f a ω + ∑ i ∈ t, f i ω : ℕ) : ℝ≥0∞)) =
        fun ω ↦ μ ω * (f a ω : ℝ≥0∞) + μ ω * ((∑ i ∈ t, f i ω : ℕ) : ℝ≥0∞) := by
      funext ω
      rw [Nat.cast_add, mul_add]
    rw [hsplit, tsum_add]

/-- Expectation of a constant cost equals that constant. -/
theorem expectedTime_const {Ω : Type*} (μ : PMF Ω) (c : ℕ) :
    expectedTime μ (fun _ ↦ c) = (c : ℝ≥0∞) := by
  unfold expectedTime
  rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

/-- Expectation of a sum of two random costs. -/
theorem expectedTime_add {Ω : Type*} (μ : PMF Ω) (f g : Ω → ℕ) :
    expectedTime μ (fun ω ↦ f ω + g ω) = expectedTime μ f + expectedTime μ g := by
  unfold expectedTime
  have h : (fun ω ↦ μ ω * ((f ω + g ω : ℕ) : ℝ≥0∞)) =
      fun ω ↦ μ ω * (f ω : ℝ≥0∞) + μ ω * (g ω : ℝ≥0∞) := by
    funext ω; rw [Nat.cast_add, mul_add]
  rw [h, tsum_add]

/-- Expectation of a scaled random cost. -/
theorem expectedTime_mul_const {Ω : Type*} (μ : PMF Ω) (a : ℕ) (f : Ω → ℕ) :
    expectedTime μ (fun ω ↦ a * f ω) = (a : ℝ≥0∞) * expectedTime μ f := by
  unfold expectedTime
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun ω ↦ ?_
  rw [Nat.cast_mul]
  ring

/-- Monotonicity of expectation. -/
theorem expectedTime_mono {Ω : Type*} (μ : PMF Ω) {f g : Ω → ℕ} (h : ∀ ω, f ω ≤ g ω) :
    expectedTime μ f ≤ expectedTime μ g := by
  refine tsum_le_tsum fun ω ↦ ?_
  have hle : (f ω : ℝ≥0∞) ≤ (g ω : ℝ≥0∞) := Nat.cast_le.mpr (h ω)
  gcongr

/-- **Lemma 7 (`lem:insertion_cost`, expected time)**: under any randomized hash table whose
expected cost for a key of length `r` is at most `C * (r + 1)`, inserting `Q` of weight `w` takes
expected time at most `C * ((w + 1) * 2^w)`. -/
theorem insertExpectedTime_le {Ω : Type*} {n : ℕ} (μ : PMF Ω) (randOpCost : Ω → ℕ → ℕ)
    (C : ℝ≥0∞) (hop : ∀ r, expectedTime μ (fun ω ↦ randOpCost ω r) ≤ C * ((r + 1 : ℕ) : ℝ≥0∞))
    (Q : PauliString n) (D : PatternDict n) :
    expectedTime μ (fun ω ↦ (insertStringM (randOpCost ω) Q D).time) ≤
      C * (((Q.weight + 1) * 2 ^ Q.weight : ℕ) : ℝ≥0∞) := by
  have heq : (fun ω ↦ (insertStringM (randOpCost ω) Q D).time) =
      fun ω ↦ ∑ A ∈ Q.support.powerset, randOpCost ω A.card := by
    funext ω; exact insertStringM_time_eq _ Q D
  rw [heq, expectedTime_finset_sum]
  calc ∑ A ∈ Q.support.powerset, expectedTime μ (fun ω ↦ randOpCost ω A.card)
      ≤ ∑ A ∈ Q.support.powerset, C * ((A.card + 1 : ℕ) : ℝ≥0∞) :=
        Finset.sum_le_sum fun A _ ↦ hop A.card
    _ = C * ∑ A ∈ Q.support.powerset, ((A.card + 1 : ℕ) : ℝ≥0∞) := (Finset.mul_sum _ _ _).symm
    _ = C * (((∑ A ∈ Q.support.powerset, (A.card + 1) : ℕ) : ℝ≥0∞)) := by
        rw [Nat.cast_sum]
    _ ≤ C * (((Q.weight + 1) * 2 ^ Q.weight : ℕ) : ℝ≥0∞) := by
        gcongr
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_powerset, smul_eq_mul, mul_one,
          PauliString.weight_eq_card_support]
        have hle := sum_powerset_card_le Q.support
        calc (∑ A ∈ Q.support.powerset, A.card) + 2 ^ Q.support.card
            ≤ Q.support.card * 2 ^ Q.support.card + 2 ^ Q.support.card :=
              Nat.add_le_add_right hle _
          _ = (Q.support.card + 1) * 2 ^ Q.support.card := by ring

/-- **Lemma 8 (`lem:query-cost`, expected time)**: under any randomized hash table whose expected
lookup cost for a key of length `r` is at most `C * (r + 1)`, querying `P` of weight `w` takes
expected time at most `C * ((w + 1) * 3^w)`. -/
theorem queryExpectedTime_le {Ω : Type*} {n : ℕ} (μ : PMF Ω) (randOpCost : Ω → ℕ → ℕ)
    (C : ℝ≥0∞) (hop : ∀ r, expectedTime μ (fun ω ↦ randOpCost ω r) ≤ C * ((r + 1 : ℕ) : ℝ≥0∞))
    (P : PauliString n) (D : PatternDict n) (N : ℕ) :
    expectedTime μ (fun ω ↦ (antiCountAgainstPreviousM (randOpCost ω) P D N).time) ≤
      C * (((P.weight + 1) * 3 ^ P.weight : ℕ) : ℝ≥0∞) := by
  have heq : (fun ω ↦ (antiCountAgainstPreviousM (randOpCost ω) P D N).time) =
      fun ω ↦ ∑ A ∈ P.support.powerset, 2 ^ A.card * randOpCost ω A.card := by
    funext ω; exact antiCountAgainstPreviousM_time_eq _ P D N
  rw [heq, expectedTime_finset_sum]
  calc ∑ A ∈ P.support.powerset, expectedTime μ (fun ω ↦ 2 ^ A.card * randOpCost ω A.card)
      = ∑ A ∈ P.support.powerset,
          ((2 ^ A.card : ℕ) : ℝ≥0∞) * expectedTime μ (fun ω ↦ randOpCost ω A.card) :=
        Finset.sum_congr rfl fun A _ ↦ expectedTime_mul_const μ (2 ^ A.card) _
    _ ≤ ∑ A ∈ P.support.powerset,
          ((2 ^ A.card : ℕ) : ℝ≥0∞) * (C * ((A.card + 1 : ℕ) : ℝ≥0∞)) := by
        refine Finset.sum_le_sum fun A _ ↦ ?_
        have := hop A.card
        gcongr
    _ = C * (((∑ A ∈ P.support.powerset, 2 ^ A.card * (A.card + 1) : ℕ) : ℝ≥0∞)) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ ↦ by rw [Nat.cast_mul]; ring
    _ ≤ C * (((P.weight + 1) * 3 ^ P.weight : ℕ) : ℝ≥0∞) := by
        gcongr
        have hsplit : ∑ A ∈ P.support.powerset, 2 ^ A.card * (A.card + 1) =
            (∑ A ∈ P.support.powerset, 2 ^ A.card * A.card) + 3 ^ P.support.card := by
          calc ∑ A ∈ P.support.powerset, 2 ^ A.card * (A.card + 1)
              = ∑ A ∈ P.support.powerset, (2 ^ A.card * A.card + 2 ^ A.card) :=
                Finset.sum_congr rfl fun A _ ↦ by ring
            _ = (∑ A ∈ P.support.powerset, 2 ^ A.card * A.card) +
                  ∑ A ∈ P.support.powerset, 2 ^ A.card := Finset.sum_add_distrib
            _ = _ := by rw [sum_powerset_two_pow]
        rw [hsplit, PauliString.weight_eq_card_support]
        have hle := sum_powerset_two_pow_mul_card_le P.support
        calc (∑ A ∈ P.support.powerset, 2 ^ A.card * A.card) + 3 ^ P.support.card
            ≤ P.support.card * 3 ^ P.support.card + 3 ^ P.support.card :=
              Nat.add_le_add_right hle _
          _ = (P.support.card + 1) * 3 ^ P.support.card := by ring

/-- **Theorem 9 (Total complexity — probabilistic expected time)**: for `k`-local inputs (`1 ≤ k`),
`CountAllAnticommutingPairs` takes expected time at most `4 * C * (m * k * 3^k)`. -/
theorem totalCountExpectedTime_le_kLocal {Ω : Type*} {n m k : ℕ} (hk : 1 ≤ k) (μ : PMF Ω)
    (randOpCost : Ω → ℕ → ℕ) (C : ℝ≥0∞)
    (hop : ∀ r, expectedTime μ (fun ω ↦ randOpCost ω r) ≤ C * ((r + 1 : ℕ) : ℝ≥0∞))
    (P : Fin m → PauliString n) (hloc : ∀ i, (P i).IsKLocal k) :
    expectedTime μ (fun ω ↦ (countAllAnticommutingPairsM (randOpCost ω) P).time) ≤
      4 * C * ((m * k * 3 ^ k : ℕ) : ℝ≥0∞) := by
  have heq : (fun ω ↦ (countAllAnticommutingPairsM (randOpCost ω) P).time) =
      fun ω ↦ ∑ i : Fin m,
        ((antiCountAgainstPreviousM (randOpCost ω) (P i) (PatternDict.empty n) 0).time +
          (insertStringM (randOpCost ω) (P i) (PatternDict.empty n)).time) := by
    funext ω
    rw [countAllAnticommutingPairsM_time_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [antiCountAgainstPreviousM_time_eq, insertStringM_time_eq]
  rw [heq, expectedTime_finset_sum]
  calc ∑ i : Fin m, expectedTime μ (fun ω ↦
          (antiCountAgainstPreviousM (randOpCost ω) (P i) (PatternDict.empty n) 0).time +
            (insertStringM (randOpCost ω) (P i) (PatternDict.empty n)).time)
      = ∑ i : Fin m,
          (expectedTime μ (fun ω ↦
              (antiCountAgainstPreviousM (randOpCost ω) (P i) (PatternDict.empty n) 0).time) +
            expectedTime μ (fun ω ↦
              (insertStringM (randOpCost ω) (P i) (PatternDict.empty n)).time)) :=
        Finset.sum_congr rfl fun i _ ↦ expectedTime_add μ _ _
    _ ≤ ∑ i : Fin m,
          (C * (((P i).weight + 1) * 3 ^ (P i).weight : ℕ) +
            C * (((P i).weight + 1) * 2 ^ (P i).weight : ℕ)) :=
        Finset.sum_le_sum fun i _ ↦
          add_le_add (queryExpectedTime_le μ randOpCost C hop (P i) _ _)
            (insertExpectedTime_le μ randOpCost C hop (P i) _)
    _ ≤ ∑ _i : Fin m, (4 * C * ((k * 3 ^ k : ℕ) : ℝ≥0∞)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : (P i).weight ≤ k := PauliString.isKLocal_iff.mp (hloc i)
        have hw : (P i).weight + 1 ≤ 2 * k := by omega
        have h3 : ((P i).weight + 1) * 3 ^ (P i).weight ≤ 2 * (k * 3 ^ k) := by
          calc ((P i).weight + 1) * 3 ^ (P i).weight
              ≤ (2 * k) * 3 ^ k := Nat.mul_le_mul hw (Nat.pow_le_pow_right (by omega) hi)
            _ = 2 * (k * 3 ^ k) := by ring
        have h2 : ((P i).weight + 1) * 2 ^ (P i).weight ≤ 2 * (k * 3 ^ k) := by
          calc ((P i).weight + 1) * 2 ^ (P i).weight
              ≤ ((P i).weight + 1) * 3 ^ (P i).weight :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
            _ ≤ 2 * (k * 3 ^ k) := h3
        have h3' : ((((P i).weight + 1) * 3 ^ (P i).weight : ℕ) : ℝ≥0∞) ≤
            2 * ((k * 3 ^ k : ℕ) : ℝ≥0∞) := by
          calc ((((P i).weight + 1) * 3 ^ (P i).weight : ℕ) : ℝ≥0∞)
              ≤ ((2 * (k * 3 ^ k) : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr h3
            _ = 2 * ((k * 3 ^ k : ℕ) : ℝ≥0∞) := by rw [Nat.cast_mul]; norm_num
        have h2' : ((((P i).weight + 1) * 2 ^ (P i).weight : ℕ) : ℝ≥0∞) ≤
            2 * ((k * 3 ^ k : ℕ) : ℝ≥0∞) := by
          calc ((((P i).weight + 1) * 2 ^ (P i).weight : ℕ) : ℝ≥0∞)
              ≤ ((2 * (k * 3 ^ k) : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr h2
            _ = 2 * ((k * 3 ^ k : ℕ) : ℝ≥0∞) := by rw [Nat.cast_mul]; norm_num
        calc C * ((((P i).weight + 1) * 3 ^ (P i).weight : ℕ) : ℝ≥0∞) +
              C * ((((P i).weight + 1) * 2 ^ (P i).weight : ℕ) : ℝ≥0∞)
            ≤ C * (2 * ((k * 3 ^ k : ℕ) : ℝ≥0∞)) + C * (2 * ((k * 3 ^ k : ℕ) : ℝ≥0∞)) := by
              gcongr
          _ = 4 * C * ((k * 3 ^ k : ℕ) : ℝ≥0∞) := by ring
    _ = 4 * C * ((m * k * 3 ^ k : ℕ) : ℝ≥0∞) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        ring

/-! ### 5. Certification with witness complexity (Corollary 10) -/

/-- `TimeM ℕ`-instrumented witness scan using Lemma 1's two-pointer sparse parity check. -/
def scanWitnessM {n m : ℕ} (P : Fin m → PauliString n) (i : Fin m) :
    (k : ℕ) → k ≤ i.val → TimeM ℕ (Option (Fin m))
  | 0, _ => pure none
  | k + 1, hk => do
    let j : Fin m := ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
      (Nat.le_trans hk (Nat.le_of_lt i.isLt))⟩
    let anti ← SparsePauliString.sparseAnticommutesM
      (SparsePauliString.ofPauliString (P j))
      (SparsePauliString.ofPauliString (P i))
    if anti then
      pure (some j)
    else
      scanWitnessM P i k (Nat.le_of_succ_le hk)

theorem scanWitnessM_ret {n m : ℕ} (P : Fin m → PauliString n) (i : Fin m) (k : ℕ)
    (hk : k ≤ i.val) :
    (scanWitnessM P i k hk).ret = scanWitnessAux P i k hk := by
  induction k with
  | zero =>
    rw [scanWitnessAux_zero]
    rfl
  | succ k ih =>
    rw [scanWitnessM, scanWitnessAux_succ]
    simp only [TimeM.ret_bind]
    split_ifs <;> simp [ih]

/-- The witness scan costs at most `k * (2 * cap + 1)` steps on `cap`-local strings (`O(mk)`). -/
theorem scanWitnessM_time_le {n m cap : ℕ} (P : Fin m → PauliString n)
    (hloc : ∀ j, (P j).IsKLocal cap) (i : Fin m) (k : ℕ) (hk : k ≤ i.val) :
    (scanWitnessM P i k hk).time ≤ k * (2 * cap + 1) := by
  induction k with
  | zero => simp [scanWitnessM]
  | succ k ih =>
    simp only [scanWitnessM, TimeM.time_bind]
    set j : Fin m := ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
      (Nat.le_trans hk (Nat.le_of_lt i.isLt))⟩
    have hstep :
        (SparsePauliString.sparseAnticommutesM (SparsePauliString.ofPauliString (P j))
          (SparsePauliString.ofPauliString (P i))).time ≤ 2 * cap + 1 := by
      have h := SparsePauliString.sparseAnticommutesM_time_le
        (SparsePauliString.ofPauliString (P j)) (SparsePauliString.ofPauliString (P i))
      rw [SparsePauliString.toPauliString_ofPauliString,
        SparsePauliString.toPauliString_ofPauliString] at h
      have hj : (P j).weight ≤ cap := PauliString.isKLocal_iff.mp (hloc j)
      have hi : (P i).weight ≤ cap := PauliString.isKLocal_iff.mp (hloc i)
      omega
    split_ifs
    · simp only [TimeM.time_pure, add_zero]
      calc (SparsePauliString.sparseAnticommutesM _ _).time ≤ 2 * cap + 1 := hstep
        _ = 1 * (2 * cap + 1) := by ring
        _ ≤ (k + 1) * (2 * cap + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le k))
    · have hrec := ih (Nat.le_of_succ_le hk)
      calc (SparsePauliString.sparseAnticommutesM _ _).time + (scanWitnessM P i k _).time
          ≤ (2 * cap + 1) + k * (2 * cap + 1) := Nat.add_le_add hstep hrec
        _ = (k + 1) * (2 * cap + 1) := by ring

/-- `TimeM ℕ`-instrumented certification loop with witness. -/
def certifyLoopM {n m : ℕ} (opCost : ℕ → ℕ) (P : Fin m → PauliString n) :
    (k : ℕ) → k ≤ m → PatternDict n → TimeM ℕ (Option (Fin m × Fin m))
  | k, _hk, D =>
    if hlt : k < m then
      let i : Fin m := ⟨k, hlt⟩
      do
        let c ← antiCountAgainstPreviousM opCost (P i) D k
        if c > 0 then
          let w ← scanWitnessM P i k (le_refl k)
          pure (w.map fun j ↦ (j, i))
        else
          let D' ← insertStringM opCost (P i) D
          certifyLoopM opCost P (k + 1) (Nat.succ_le_of_lt hlt) D'
    else
      pure none
termination_by k => m - k

/-- `TimeM ℕ`-instrumented certification algorithm with witness (Section 4.4 & Corollary 10). -/
def certifyWithWitnessM {n m : ℕ} (opCost : ℕ → ℕ) (P : Fin m → PauliString n) :
    TimeM ℕ (Option (Fin m × Fin m)) :=
  certifyLoopM opCost P 0 (Nat.zero_le m) (PatternDict.empty n)

private theorem certifyLoopM_ret {n m : ℕ} (opCost : ℕ → ℕ) (P : Fin m → PauliString n)
    (k : ℕ) (hk : k ≤ m) (D : PatternDict n) :
    (certifyLoopM opCost P k hk D).ret = certifyLoop P k hk D := by
  unfold certifyLoopM
  by_cases hlt : k < m
  · rw [dite_eq_left hlt, certifyLoop_lt P hlt D]
    simp only [TimeM.ret_bind, antiCountAgainstPreviousM_ret]
    by_cases hpos : antiCountAgainstPrevious (P ⟨k, hlt⟩) D k > 0
    · rw [ite_eq_left hpos, ite_eq_left hpos]
      simp only [TimeM.ret_bind, TimeM.ret_pure, scanWitnessM_ret]
      cases scanWitnessAux P ⟨k, hlt⟩ k (le_refl k) <;> rfl
    · rw [ite_eq_right hpos, ite_eq_right hpos]
      simp only [TimeM.ret_bind, insertStringM_ret]
      exact certifyLoopM_ret opCost P (k + 1) (Nat.succ_le_of_lt hlt) _
  · rw [dite_eq_right hlt, certifyLoop_ge P hk hlt D]
    rfl
termination_by m - k

/-- `certifyWithWitnessM` returns the exact same output as `certifyWithWitness`. -/
theorem certifyWithWitnessM_ret {n m : ℕ} (opCost : ℕ → ℕ) (P : Fin m → PauliString n) :
    (certifyWithWitnessM opCost P).ret = certifyWithWitness P := by
  rw [certifyWithWitnessM, certifyWithWitness_eq_loop]
  exact certifyLoopM_ret opCost P 0 (Nat.zero_le m) (PatternDict.empty n)

private theorem certifyLoopM_time_le_total_plus_scan {n m cap : ℕ} (opCost : ℕ → ℕ)
    (P : Fin m → PauliString n) (hloc : ∀ j, (P j).IsKLocal cap)
    (k : ℕ) (hk : k ≤ m) (D : PatternDict n) :
    (certifyLoopM opCost P k hk D).time ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ i.val),
        ((antiCountAgainstPreviousM opCost (P i) (PatternDict.empty n) 0).time +
          (insertStringM opCost (P i) (PatternDict.empty n)).time)) +
        m * (2 * cap + 1) := by
  unfold certifyLoopM
  by_cases hlt : k < m
  · rw [dite_eq_left hlt]
    set i : Fin m := ⟨k, hlt⟩
    simp only [TimeM.time_bind]
    have hq_eq : (antiCountAgainstPreviousM opCost (P i) D k).time =
        (antiCountAgainstPreviousM opCost (P i) (PatternDict.empty n) 0).time := by
      rw [antiCountAgainstPreviousM_time_eq, antiCountAgainstPreviousM_time_eq]
    have hi_eq : (insertStringM opCost (P i) D).time =
        (insertStringM opCost (P i) (PatternDict.empty n)).time := by
      rw [insertStringM_time_eq, insertStringM_time_eq]
    have hset : (Finset.univ.filter fun x : Fin m ↦ k ≤ x.val) =
        insert i (Finset.univ.filter fun x : Fin m ↦ k + 1 ≤ x.val) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i]
      constructor
      · intro hx
        rcases eq_or_lt_of_le hx with rfl | hgt
        · exact .inl (Fin.ext rfl)
        · exact .inr hgt
      · rintro (rfl | hgt)
        · exact le_refl k
        · exact Nat.le_of_succ_le hgt
    have hi_not : i ∉ Finset.univ.filter fun x : Fin m ↦ k + 1 ≤ x.val := by
      simp [i]
    rw [hset, Finset.sum_insert hi_not]
    by_cases hpos : (antiCountAgainstPreviousM opCost (P i) D k).ret > 0
    · rw [ite_eq_left hpos]
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      have hscan : (scanWitnessM P i k (le_refl k)).time ≤ m * (2 * cap + 1) :=
        le_trans (scanWitnessM_time_le P hloc i k (le_refl k))
          (Nat.mul_le_mul_right _ (Nat.le_of_lt hlt))
      rw [hq_eq]
      set q := (antiCountAgainstPreviousM opCost (P i) (PatternDict.empty n) 0).time
      set ins := (insertStringM opCost (P i) (PatternDict.empty n)).time
      set rest := ∑ x ∈ Finset.univ.filter (fun x : Fin m ↦ k + 1 ≤ x.val),
        ((antiCountAgainstPreviousM opCost (P x) (PatternDict.empty n) 0).time +
          (insertStringM opCost (P x) (PatternDict.empty n)).time)
      set sc := (scanWitnessM P i k (le_refl k)).time
      omega
    · rw [ite_eq_right hpos]
      simp only [TimeM.time_bind]
      have hrec := certifyLoopM_time_le_total_plus_scan opCost P hloc (k + 1)
        (Nat.succ_le_of_lt hlt) (insertStringM opCost (P i) D).ret
      rw [hq_eq, hi_eq]
      linarith
  · rw [dite_eq_right hlt]
    simp
termination_by m - k

/-- **Corollary 10 (deterministic `O(m k 3^k)` bound + correctness)**:
for `k`-local inputs (`1 ≤ k`), `certifyWithWitnessM` returns either a valid all-commuting
certificate or a valid anticommuting witness `(i, j)` with `i < j` in time at most
`(4 * C + 3) * (m * k * 3^k)`. -/
theorem certifyWithWitnessM_correct_and_time_le {n m k C : ℕ} (hk : 1 ≤ k) {opCost : ℕ → ℕ}
    (hop : ∀ r, opCost r ≤ C * (r + 1)) (P : Fin m → PauliString n)
    (hloc : ∀ i, (P i).IsKLocal k) :
    ((certifyWithWitnessM opCost P).ret = none ↔ PauliString.AllCommute P) ∧
      (∀ i j : Fin m, (certifyWithWitnessM opCost P).ret = some (i, j) →
        i < j ∧ (P i).toMatrix * (P j).toMatrix = -((P j).toMatrix * (P i).toMatrix)) ∧
      (certifyWithWitnessM opCost P).time ≤ (4 * C + 3) * (m * k * 3 ^ k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [certifyWithWitnessM_ret]
    exact certifyWithWitness_eq_none_iff P
  · intro i j hij
    rw [certifyWithWitnessM_ret] at hij
    exact certifyWithWitness_eq_some_spec P hij
  · have hbound := certifyLoopM_time_le_total_plus_scan opCost P hloc 0 (Nat.zero_le m)
      (PatternDict.empty n)
    have hall : (Finset.univ.filter fun x : Fin m ↦ 0 ≤ x.val) = Finset.univ := by
      ext x; simp
    rw [hall] at hbound
    have hcount_eq :
        (∑ i : Fin m,
          ((antiCountAgainstPreviousM opCost (P i) (PatternDict.empty n) 0).time +
            (insertStringM opCost (P i) (PatternDict.empty n)).time)) =
          (countAllAnticommutingPairsM opCost P).time := by
      rw [countAllAnticommutingPairsM_time_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [antiCountAgainstPreviousM_time_eq, insertStringM_time_eq]
    rw [hcount_eq] at hbound
    have hct := totalCountTime_le_kLocal hk hop P hloc
    have hscan : m * (2 * k + 1) ≤ 3 * (m * k * 3 ^ k) := by
      have h1 : 2 * k + 1 ≤ 3 * k := by omega
      have h2 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
      calc m * (2 * k + 1) ≤ m * (3 * k) := Nat.mul_le_mul_left m h1
        _ = 3 * (m * k) * 1 := by ring
        _ ≤ 3 * (m * k) * 3 ^ k := Nat.mul_le_mul_left _ h2
        _ = 3 * (m * k * 3 ^ k) := by ring
    calc (certifyWithWitnessM opCost P).time
        ≤ 4 * C * (m * k * 3 ^ k) + 3 * (m * k * 3 ^ k) :=
          le_trans hbound (Nat.add_le_add hct hscan)
      _ = (4 * C + 3) * (m * k * 3 ^ k) := by ring

/-- **Corollary 10 (probabilistic expected time)**: under any randomized hash table whose expected
lookup/update cost for key length `r` is at most `C * (r + 1)`, `certifyWithWitnessM` runs in
expected time at most `(4 * C + 3) * (m * k * 3^k)`. -/
theorem certifyWithWitnessExpectedTime_le_kLocal {Ω : Type*} {n m k : ℕ} (hk : 1 ≤ k)
    (μ : PMF Ω) (randOpCost : Ω → ℕ → ℕ) (C : ℝ≥0∞)
    (hop : ∀ r, expectedTime μ (fun ω ↦ randOpCost ω r) ≤ C * ((r + 1 : ℕ) : ℝ≥0∞))
    (P : Fin m → PauliString n) (hloc : ∀ i, (P i).IsKLocal k) :
    expectedTime μ (fun ω ↦ (certifyWithWitnessM (randOpCost ω) P).time) ≤
      (4 * C + 3) * ((m * k * 3 ^ k : ℕ) : ℝ≥0∞) := by
  have hpt : ∀ ω, (certifyWithWitnessM (randOpCost ω) P).time ≤
      (countAllAnticommutingPairsM (randOpCost ω) P).time + m * (2 * k + 1) := by
    intro ω
    have hbound := certifyLoopM_time_le_total_plus_scan (randOpCost ω) P hloc 0 (Nat.zero_le m)
      (PatternDict.empty n)
    have hall : (Finset.univ.filter fun x : Fin m ↦ 0 ≤ x.val) = Finset.univ := by ext x; simp
    rw [hall] at hbound
    have hcount_eq :
        (∑ i : Fin m,
          ((antiCountAgainstPreviousM (randOpCost ω) (P i) (PatternDict.empty n) 0).time +
            (insertStringM (randOpCost ω) (P i) (PatternDict.empty n)).time)) =
          (countAllAnticommutingPairsM (randOpCost ω) P).time := by
      rw [countAllAnticommutingPairsM_time_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [antiCountAgainstPreviousM_time_eq, insertStringM_time_eq]
    rwa [hcount_eq] at hbound
  have hscan : m * (2 * k + 1) ≤ 3 * (m * k * 3 ^ k) := by
    have h1 : 2 * k + 1 ≤ 3 * k := by omega
    have h2 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    calc m * (2 * k + 1) ≤ m * (3 * k) := Nat.mul_le_mul_left m h1
      _ = 3 * (m * k) * 1 := by ring
      _ ≤ 3 * (m * k) * 3 ^ k := Nat.mul_le_mul_left _ h2
      _ = 3 * (m * k * 3 ^ k) := by ring
  calc expectedTime μ (fun ω ↦ (certifyWithWitnessM (randOpCost ω) P).time)
      ≤ expectedTime μ (fun ω ↦
          (countAllAnticommutingPairsM (randOpCost ω) P).time + m * (2 * k + 1)) :=
        expectedTime_mono μ hpt
    _ = expectedTime μ (fun ω ↦ (countAllAnticommutingPairsM (randOpCost ω) P).time) +
          ((m * (2 * k + 1) : ℕ) : ℝ≥0∞) := by
        rw [expectedTime_add, expectedTime_const]
    _ ≤ 4 * C * ((m * k * 3 ^ k : ℕ) : ℝ≥0∞) + 3 * ((m * k * 3 ^ k : ℕ) : ℝ≥0∞) := by
        refine add_le_add (totalCountExpectedTime_le_kLocal hk μ randOpCost C hop P hloc) ?_
        exact_mod_cast hscan
    _ = (4 * C + 3) * ((m * k * 3 ^ k : ℕ) : ℝ≥0∞) := by ring

end Papers.arxiv_2605_11016
