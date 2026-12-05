module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Honorato-Droguett, "Linear-Time
   Transformations Between Connectivity Maintenance and Points Spreading on Linear and Cyclic
   Domains", arXiv:2608.22219, https://arxiv.org/abs/2608.22219. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22219.Linear

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# O(n log n) Slope-Trick L₁ Isotonic Regression via Leftist Max-Heaps

This module builds a self-contained, unconditional `O(n log n)` Real-RAM (`Cslib.FreeM RealRAMOp`)
solver for linear `L₁` isotonic regression (`min_{z_0 ≤ ... ≤ z_{n-1}} ∑_i |z_i - a_i|`) and
proves both its optimality and its exact pointwise-maximum threshold-cut characterization. These
results are used in `Algorithms.lean` to prove Corollaries 1 and 2 of `arXiv:2608.22219`
unconditionally under standard Lean axioms.

## Main definitions

* `isoStep`, `isoPrefixSum`, `isoRunningMin`, `isoCut`: threshold-decomposition functions for `L₁`
  isotonic regression.
* `LeftistHeap`, `LeftistHeap.mergeM`, `LeftistHeap.insertM`, `LeftistHeap.popMaxM`: leftist
  max-heap implemented in `Cslib.FreeM RealRAMOp` with logarithmic operation bounds.
* `linearIsoM`: slope-trick `O(n log n)` Real-RAM algorithm for linear `L₁` isotonic regression.

## Main results

* `iso_opt_of_threshold_min`: finite threshold-decomposition optimality criterion for `L₁`
  isotonic regression.
* `count_linearIsoM`: `(linearIsoM a).countQueries RealRAMOp.honest ≤ n * (3 + 4 * log₂(n + 2))`.
* `linearIsoM_monotone`, `isoCut_linearIsoM_is_smallest_min`, `linearIsoM_optimal`: `linearIsoM`
  computes the exact pointwise-maximum optimal linear `L₁` isotonic regression solution.
-/

public section

namespace Papers.arxiv_2608_22219

open Cslib (FreeM)

/-! ### Finite Threshold Decomposition for L₁ Isotonic Regression -/

/-- Threshold step function: `+1` if `s ≤ v`, `-1` if `v < s`. -/
noncomputable def isoStep (s v : ℝ) : ℤ := by
  classical
  exact if s ≤ v then 1 else -1

/-- Equation lemma for `isoStep`. -/
theorem isoStep_eq (s v : ℝ) : isoStep s v = by classical exact if s ≤ v then 1 else -1 := by rfl

/-- `isoStep` evaluates to `1` when `s ≤ v`. -/
theorem isoStep_of_le {s v : ℝ} (h : s ≤ v) : isoStep s v = 1 := by
  classical
  simp [isoStep, h]

/-- `isoStep` evaluates to `-1` when `v < s`. -/
theorem isoStep_of_gt {s v : ℝ} (h : v < s) : isoStep s v = -1 := by
  classical
  simp [isoStep, not_le.mpr h]

/-- Threshold prefix sum `S_a(s, k) = ∑_{j < k} isoStep s (a j)`. -/
noncomputable def isoPrefixSum {n : ℕ} (a : Fin n → ℝ) (s : ℝ) (k : ℕ) : ℤ :=
  ∑ j : Fin n, if j.1 < k then isoStep s (a j) else 0

/-- Equation lemma for `isoPrefixSum`. -/
theorem isoPrefixSum_eq {n : ℕ} (a : Fin n → ℝ) (s : ℝ) (k : ℕ) :
    isoPrefixSum a s k = ∑ j : Fin n, if j.1 < k then isoStep s (a j) else 0 := by rfl

/-- `isoPrefixSum` vanishes at `k = 0`. -/
theorem isoPrefixSum_zero {n : ℕ} (a : Fin n → ℝ) (s : ℝ) : isoPrefixSum a s 0 = 0 := by
  rw [isoPrefixSum_eq]
  simp

/-- One-step recurrence for `isoPrefixSum`. -/
theorem isoPrefixSum_succ {n : ℕ} (a : Fin n → ℝ) (s : ℝ) {k : ℕ} (hk : k < n) :
    isoPrefixSum a s (k + 1) = isoPrefixSum a s k + isoStep s (a ⟨k, hk⟩) := by
  rw [isoPrefixSum_eq, isoPrefixSum_eq]
  have hdiff :
      (∑ j : Fin n, if j.1 < k + 1 then isoStep s (a j) else 0) -
        (∑ j : Fin n, if j.1 < k then isoStep s (a j) else 0) =
      isoStep s (a ⟨k, hk⟩) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · simp
    · intro j _ hjk
      have hne : j.1 ≠ k := fun h ↦ hjk (Fin.ext h)
      by_cases hlt : j.1 < k
      · have hlt2 : j.1 < k + 1 := by omega
        simp [hlt, hlt2]
      · have hlt2 : ¬ j.1 < k + 1 := by omega
        simp [hlt, hlt2]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  linarith

/-- Running prefix minimum `μ_a(s, k) = min_{0 ≤ r ≤ k} S_a(s, r)`. -/
noncomputable def isoRunningMin {n : ℕ} (a : Fin n → ℝ) (s : ℝ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => min (isoRunningMin a s k) (isoPrefixSum a s (k + 1))

/-- Base value of `isoRunningMin`. -/
theorem isoRunningMin_zero {n : ℕ} (a : Fin n → ℝ) (s : ℝ) : isoRunningMin a s 0 = 0 := by rfl

/-- Recursive step of `isoRunningMin`. -/
theorem isoRunningMin_succ {n : ℕ} (a : Fin n → ℝ) (s : ℝ) (k : ℕ) :
    isoRunningMin a s (k + 1) = min (isoRunningMin a s k) (isoPrefixSum a s (k + 1)) := by rfl

/-- `isoRunningMin a s k` is antitone in `k`. -/
theorem isoRunningMin_antitone {n : ℕ} (a : Fin n → ℝ) (s : ℝ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    isoRunningMin a s k₂ ≤ isoRunningMin a s k₁ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (min_le_left _ _) ih

/-- `isoRunningMin a s k ≤ isoPrefixSum a s r` for all `r ≤ k`. -/
theorem isoRunningMin_le_of_le {n : ℕ} (a : Fin n → ℝ) (s : ℝ) {r k : ℕ} (h : r ≤ k) :
    isoRunningMin a s k ≤ isoPrefixSum a s r := by
  apply le_trans (isoRunningMin_antitone a s h)
  cases r with
  | zero => rw [isoRunningMin_zero, isoPrefixSum_zero]
  | succ m => exact min_le_right _ _

/-- `isoRunningMin a s k` is attained at some index `r ≤ k`. -/
theorem exists_eq_isoRunningMin {n : ℕ} (a : Fin n → ℝ) (s : ℝ) (k : ℕ) :
    ∃ r ≤ k, isoPrefixSum a s r = isoRunningMin a s k := by
  induction k with
  | zero => exact ⟨0, le_rfl, isoPrefixSum_zero a s⟩
  | succ m ih =>
    rw [isoRunningMin_succ]
    rcases le_total (isoRunningMin a s m) (isoPrefixSum a s (m + 1)) with h | h
    · rw [min_eq_left h]
      obtain ⟨r, hr, heq⟩ := ih
      exact ⟨r, by omega, heq⟩
    · rw [min_eq_right h]
      exact ⟨m + 1, le_rfl, rfl⟩

/-- Threshold cut index `cut(x, s) = |{ j : Fin n | x j < s }|`. -/
noncomputable def isoCut {n : ℕ} (x : Fin n → ℝ) (s : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Fin n ↦ x j < s)).card

/-- `isoCut x s ≤ n`. -/
theorem isoCut_le {n : ℕ} (x : Fin n → ℝ) (s : ℝ) : isoCut x s ≤ n := by
  classical
  simpa only [isoCut, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j : Fin n ↦ x j < s)

/-- For monotone `x`, `j.1 < isoCut x s ↔ x j < s`. -/
theorem lt_isoCut_iff {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) (s : ℝ) (j : Fin n) :
    j.1 < isoCut x s ↔ x j < s := by
  classical
  let F : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ x i < s)
  have hcut : isoCut x s = F.card := by rfl
  rw [hcut]
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have hsub : F ⊆ Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1) := by
      intro i hi
      have hxi : x i < s := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      by_contra hji
      push Not at hji
      have hle : x j ≤ x i := hx (Fin.mk_le_mk.mpr hji)
      linarith
    have hcard_le : F.card ≤ (Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1)).card :=
      Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1)).card = j.1 := by
      have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1)).card =
          (Finset.univ : Finset (Fin j.1)).card := by
        refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val (n := j.1)) hab)
        · intro k _
          exact ⟨⟨k.1, lt_trans k.2 j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    omega
  · intro hxj
    have hsub : Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j.1) ⊆ F := by
      intro i hi
      have hij : i.1 ≤ j.1 := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_lt (hx hij) hxj⟩
    have hcard_le : (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j.1)).card ≤ F.card :=
      Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j.1)).card = j.1 + 1 := by
      have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j.1)).card =
          (Finset.univ : Finset (Fin (j.1 + 1))).card := by
        refine Finset.card_bij (fun i hi ↦ ⟨i.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2⟩)
          ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val (n := j.1 + 1)) hab)
        · intro k _
          exact ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ k.2⟩,
            rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    omega

/-! #### Private Finite-Grid Integral Identity -/

private noncomputable def insertSorted (x : ℝ) : List ℝ → List ℝ
  | [] => [x]
  | y :: ys => by classical exact if x ≤ y then x :: y :: ys else y :: insertSorted x ys

private noncomputable def sortList : List ℝ → List ℝ
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

private theorem mem_insertSorted (x z : ℝ) (l : List ℝ) :
    z ∈ insertSorted x l ↔ z = x ∨ z ∈ l := by
  classical
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    split_ifs
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, ih]
      tauto

private theorem pairwise_insertSorted (x : ℝ) {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) :
    (insertSorted x l).Pairwise (· ≤ ·) := by
  classical
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    rw [List.pairwise_cons] at hl
    split_ifs with hxy
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, hl.1, hl.2⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hxy
      · exact le_trans hxy (hl.1 z hzs)
    · rw [List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, ih hl.2⟩
      rcases (mem_insertSorted x z ys).mp hz with rfl | hzs
      · exact le_of_not_ge hxy
      · exact hl.1 z hzs

private theorem mem_sortList (z : ℝ) (l : List ℝ) : z ∈ sortList l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih =>
    simp only [sortList, mem_insertSorted, ih, List.mem_cons]

private theorem pairwise_sortList (l : List ℝ) : (sortList l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih => exact pairwise_insertSorted x ih

private noncomputable def sepInd (u v s : ℝ) : ℝ := by
  classical
  exact if (u < s ∧ s ≤ v) ∨ (v < s ∧ s ≤ u) then 1 else 0

private noncomputable def evalGrid (u v : ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | t₀ :: t₁ :: rest => (t₁ - t₀) * sepInd u v ((t₀ + t₁) / 2) + evalGrid u v (t₁ :: rest)

private theorem sepInd_comm (u v s : ℝ) : sepInd u v s = sepInd v u s := by
  classical
  simp only [sepInd, or_comm]

private theorem evalGrid_comm (u v : ℝ) (T : List ℝ) : evalGrid u v T = evalGrid v u T := by
  induction T with
  | nil => rfl
  | cons t₀ rest ih =>
    cases rest with
    | nil => rfl
    | cons t₁ tail =>
      simp only [evalGrid, sepInd_comm, ih]

private theorem evalGrid_eq_zero_of_ge {u v : ℝ} (huv : u ≤ v) :
    ∀ {T : List ℝ}, (∀ x ∈ T, v ≤ x) → evalGrid u v T = 0
  | [], _ => rfl
  | [_], _ => rfl
  | t₀ :: t₁ :: rest, hge => by
    classical
    have h0 : v ≤ t₀ := hge t₀ (List.mem_cons_self ..)
    have h1 : v ≤ t₁ := hge t₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hterm : (t₁ - t₀) * sepInd u v ((t₀ + t₁) / 2) = 0 := by
      by_cases heq : t₀ = t₁
      · rw [heq, sub_self, zero_mul]
      · have hsep : sepInd u v ((t₀ + t₁) / 2) = 0 := by
          simp only [sepInd]
          split_ifs with h
          · rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · have : t₀ = v ∧ t₁ = v := ⟨by linarith, by linarith⟩
              exact absurd (this.1.trans this.2.symm) heq
            · linarith
          · rfl
        rw [hsep, mul_zero]
    have htail : evalGrid u v (t₁ :: rest) = 0 :=
      evalGrid_eq_zero_of_ge huv fun x hx ↦ hge x (List.mem_cons_of_mem _ hx)
    simp only [evalGrid, hterm, zero_add, htail]

private theorem evalGrid_eq_sub_max {u v : ℝ} (huv : u ≤ v) :
    ∀ {T : List ℝ}, T.Pairwise (· ≤ ·) → ∀ t₀ rest, T = t₀ :: rest →
      (u ≤ t₀ ∨ u ∈ T) → v ∈ T → evalGrid u v T = v - max u t₀
  | [], _, _, _, hne, _, _ => by cases hne
  | [a], _, t₀, rest, heq, _, hv => by
    injection heq with h1 h2
    subst h1; subst h2
    have hva : v = a := List.mem_singleton.mp hv
    subst hva
    simp [evalGrid, max_eq_right huv]
  | a :: b :: tail, hpw, t₀, rest, heq, hu, hv => by
    classical
    injection heq with h1 h2
    subst h1; subst h2
    rw [List.pairwise_cons] at hpw
    have hab : a ≤ b := hpw.1 b (List.mem_cons_self ..)
    have hpw_tail : (b :: tail).Pairwise (· ≤ ·) := hpw.2
    rcases List.mem_cons.mp hv with rfl | hv_tail
    · have hge_tail : ∀ x ∈ b :: tail, v ≤ x := by
        intro x hx
        exact hpw.1 x hx
      have htail0 : evalGrid u v (b :: tail) = 0 := evalGrid_eq_zero_of_ge huv hge_tail
      have hterm : (b - v) * sepInd u v ((v + b) / 2) = 0 := by
        by_cases hvb : v = b
        · rw [hvb, sub_self, zero_mul]
        · have hsep : sepInd u v ((v + b) / 2) = 0 := by
            simp only [sepInd]
            split_ifs with h
            · rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact absurd (le_antisymm hab (by linarith)) hvb
              · linarith
            · rfl
          rw [hsep, mul_zero]
      simp only [evalGrid, hterm, zero_add, htail0, max_eq_right huv, sub_self]
    · have hbv : b ≤ v := by
        rcases List.mem_cons.mp hv_tail with rfl | hvt
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpw_tail).1 v hvt
      have hu_tail : u ≤ b ∨ u ∈ b :: tail := by
        rcases hu with hle | humem
        · exact Or.inl (le_trans hle hab)
        · rcases List.mem_cons.mp humem with rfl | hut
          · exact Or.inl hab
          · exact Or.inr hut
      have ih := evalGrid_eq_sub_max huv hpw_tail b tail rfl hu_tail hv_tail
      simp only [evalGrid, ih]
      by_cases hab_eq : a = b
      · subst hab_eq
        ring
      · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
        by_cases hua : u ≤ a
        · have hsep : sepInd u v ((a + b) / 2) = 1 := by
            simp only [sepInd]
            have hcond : (u < (a + b) / 2 ∧ (a + b) / 2 ≤ v) ∨
                (v < (a + b) / 2 ∧ (a + b) / 2 ≤ u) := Or.inl ⟨by linarith, by linarith⟩
            simp [hcond]
          rw [hsep, mul_one, max_eq_right hua, max_eq_right (le_trans hua hab)]
          ring
        · have hbu : b ≤ u := by
            rcases hu with hle | humem
            · exact absurd hle hua
            · rcases List.mem_cons.mp humem with rfl | hut
              · exact absurd le_rfl hua
              · rcases List.mem_cons.mp hut with rfl | hut'
                · exact le_rfl
                · exact (List.pairwise_cons.mp hpw_tail).1 u hut'
          have hsep : sepInd u v ((a + b) / 2) = 0 := by
            simp only [sepInd]
            split_ifs with h
            · rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> linarith
            · rfl
          rw [hsep, mul_zero, zero_add, max_eq_left (le_of_not_ge hua), max_eq_left hbu]

private theorem evalGrid_eq_abs {u v : ℝ} {T : List ℝ} (hT : T.Pairwise (· ≤ ·))
    (hu : u ∈ T) (hv : v ∈ T) : evalGrid u v T = |u - v| := by
  cases T with
  | nil => exact absurd hu (List.not_mem_nil)
  | cons t₀ rest =>
    have ht₀_u : t₀ ≤ u := by
      rcases List.mem_cons.mp hu with rfl | hur
      · exact le_rfl
      · exact (List.pairwise_cons.mp hT).1 u hur
    have ht₀_v : t₀ ≤ v := by
      rcases List.mem_cons.mp hv with rfl | hvr
      · exact le_rfl
      · exact (List.pairwise_cons.mp hT).1 v hvr
    rcases le_total u v with huv | hvu
    · rw [evalGrid_eq_sub_max huv hT t₀ rest rfl (Or.inr hu) hv, max_eq_left ht₀_u,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    · rw [evalGrid_comm, evalGrid_eq_sub_max hvu hT t₀ rest rfl (Or.inr hv) hu, max_eq_left ht₀_v,
        abs_of_nonneg (sub_nonneg.mpr hvu)]

private theorem sum_sepInd_eq_isoPrefixSum {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x)
    (a : Fin n → ℝ) (s : ℝ) :
    (∑ j : Fin n, sepInd (x j) (a j) s) =
      (∑ j : Fin n, by classical exact if a j < s then (1 : ℝ) else 0) +
        (isoPrefixSum a s (isoCut x s) : ℝ) := by
  classical
  rw [isoPrefixSum_eq, Int.cast_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hcut : j.1 < isoCut x s ↔ x j < s := lt_isoCut_iff hx s j
  simp only [sepInd, isoStep, hcut]
  by_cases hxj : x j < s <;> by_cases haj : s ≤ a j
  · have hna : ¬ a j < s := not_lt.mpr haj
    have hnx : ¬ s ≤ x j := not_le.mpr hxj
    simp [hxj, haj, hna]
  · have ha_lt : a j < s := lt_of_not_ge haj
    simp [hxj, haj, ha_lt]
  · have hna : ¬ a j < s := not_lt.mpr haj
    simp [hxj, haj, hna]
  · have ha_lt : a j < s := lt_of_not_ge haj
    have hx_ge : s ≤ x j := le_of_not_gt hxj
    simp [hxj, haj, ha_lt, hx_ge]

private theorem sum_evalGrid_le_of_prefix_le {n : ℕ} {x y : Fin n → ℝ}
    (hx : Monotone x) (hy : Monotone y) (a : Fin n → ℝ)
    (hmin : ∀ s : ℝ, isoPrefixSum a s (isoCut x s) ≤ isoPrefixSum a s (isoCut y s)) :
    ∀ {T : List ℝ}, T.Pairwise (· ≤ ·) →
      (∑ j : Fin n, evalGrid (x j) (a j) T) ≤ ∑ j : Fin n, evalGrid (y j) (a j) T
  | [], _ => by simp [evalGrid]
  | [_], _ => by simp [evalGrid]
  | t₀ :: t₁ :: rest, hpw => by
    rw [List.pairwise_cons] at hpw
    have ht : 0 ≤ t₁ - t₀ := sub_nonneg.mpr (hpw.1 t₁ (List.mem_cons_self ..))
    have ih := sum_evalGrid_le_of_prefix_le hx hy a hmin hpw.2
    simp only [evalGrid, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hstep : (∑ j : Fin n, sepInd (x j) (a j) ((t₀ + t₁) / 2)) ≤
        ∑ j : Fin n, sepInd (y j) (a j) ((t₀ + t₁) / 2) := by
      rw [sum_sepInd_eq_isoPrefixSum hx a ((t₀ + t₁) / 2),
        sum_sepInd_eq_isoPrefixSum hy a ((t₀ + t₁) / 2)]
      have hcast : (isoPrefixSum a ((t₀ + t₁) / 2) (isoCut x ((t₀ + t₁) / 2)) : ℝ) ≤
          (isoPrefixSum a ((t₀ + t₁) / 2) (isoCut y ((t₀ + t₁) / 2)) : ℝ) := by
        exact_mod_cast hmin ((t₀ + t₁) / 2)
      linarith
    have hmul : (t₁ - t₀) * (∑ j : Fin n, sepInd (x j) (a j) ((t₀ + t₁) / 2)) ≤
        (t₁ - t₀) * (∑ j : Fin n, sepInd (y j) (a j) ((t₀ + t₁) / 2)) :=
      mul_le_mul_of_nonneg_left hstep ht
    linarith

/-- **Threshold optimality criterion for `L₁` isotonic regression**:
if `x` and `y` are monotone and `S_a(s, cut(x, s)) ≤ S_a(s, cut(y, s))` for every threshold
`s ∈ ℝ`, then `lineCostOne a x ≤ lineCostOne a y`. -/
theorem iso_opt_of_threshold_min {n : ℕ} {a x y : Fin n → ℝ}
    (hx : Monotone x) (hy : Monotone y)
    (hmin : ∀ s : ℝ, isoPrefixSum a s (isoCut x s) ≤ isoPrefixSum a s (isoCut y s)) :
    lineCostOne a x ≤ lineCostOne a y := by
  let L : List ℝ := List.ofFn x ++ List.ofFn y ++ List.ofFn a
  let T : List ℝ := sortList L
  have hT : T.Pairwise (· ≤ ·) := pairwise_sortList L
  have hx_mem : ∀ j : Fin n, x j ∈ T := fun j ↦
    (mem_sortList _ _).mpr
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  have hy_mem : ∀ j : Fin n, y j ∈ T := fun j ↦
    (mem_sortList _ _).mpr
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  have ha_mem : ∀ j : Fin n, a j ∈ T := fun j ↦
    (mem_sortList _ _).mpr (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
  rw [lineCostOne_eq_sum_abs, lineCostOne_eq_sum_abs]
  have h1 : (∑ j : Fin n, |a j - x j|) = ∑ j : Fin n, evalGrid (x j) (a j) T := by
    apply Finset.sum_congr rfl
    intro j _
    rw [abs_sub_comm, evalGrid_eq_abs hT (hx_mem j) (ha_mem j)]
  have h2 : (∑ j : Fin n, |a j - y j|) = ∑ j : Fin n, evalGrid (y j) (a j) T := by
    apply Finset.sum_congr rfl
    intro j _
    rw [abs_sub_comm, evalGrid_eq_abs hT (hy_mem j) (ha_mem j)]
  rw [h1, h2]
  exact sum_evalGrid_le_of_prefix_le hx hy a hmin hT

/-! ### Leftist Max-Heap in `Cslib.FreeM RealRAMOp` -/

/-- Leftist max-heap over `ℝ` storing the right-spine rank in each internal node. -/
inductive LeftistHeap : Type where
  /-- Empty heap. -/
  | empty : LeftistHeap
  /-- Internal node with cached right-spine rank `rk`, key `val`, and subtrees `left`, `right`. -/
  | node (rk : ℕ) (val : ℝ) (left right : LeftistHeap) : LeftistHeap

namespace LeftistHeap

/-- Cached right-spine rank (`0` for `empty`). -/
def rank : LeftistHeap → ℕ
  | .empty => 0
  | .node rk _ _ _ => rk

/-- Number of keys stored in a leftist heap. -/
def size : LeftistHeap → ℕ
  | .empty => 0
  | .node _ _ l r => 1 + l.size + r.size

/-- Key membership predicate on a leftist heap. -/
def mem (x : ℝ) : LeftistHeap → Prop
  | .empty => False
  | .node _ v l r => x = v ∨ l.mem x ∨ r.mem x

/-- Threshold indicator `1` if `s ≤ v` else `0`. -/
noncomputable def indGe (s v : ℝ) : ℕ := by
  classical
  exact if s ≤ v then 1 else 0

/-- `indGe` evaluates to `1` when `s ≤ v`. -/
theorem indGe_of_le {s v : ℝ} (h : s ≤ v) : indGe s v = 1 := by
  classical
  simp [indGe, h]

/-- `indGe` evaluates to `0` when `v < s`. -/
theorem indGe_of_gt {s v : ℝ} (h : v < s) : indGe s v = 0 := by
  classical
  simp [indGe, not_le.mpr h]

/-- Number of keys in the heap that are `≥ s`. -/
noncomputable def countGe (s : ℝ) : LeftistHeap → ℕ
  | .empty => 0
  | .node _ v l r => indGe s v + l.countGe s + r.countGe s

/-- Leftist structural invariant: every node has `r.rank ≤ l.rank` and `rk = r.rank + 1`. -/
def IsLeftist : LeftistHeap → Prop
  | .empty => True
  | .node rk _ l r => l.IsLeftist ∧ r.IsLeftist ∧ r.rank ≤ l.rank ∧ rk = r.rank + 1

/-- Max-heap ordering invariant: every key in both subtrees is `≤ val`. -/
def IsMaxHeap : LeftistHeap → Prop
  | .empty => True
  | .node _ v l r => l.IsMaxHeap ∧ r.IsMaxHeap ∧ (∀ x, l.mem x → x ≤ v) ∧ (∀ x, r.mem x → x ≤ v)

/-- Construct a leftist node restoring the rank ordering `r.rank ≤ l.rank`. -/
def makeNode (v : ℝ) (l r : LeftistHeap) : LeftistHeap :=
  if r.rank ≤ l.rank then .node (r.rank + 1) v l r else .node (l.rank + 1) v r l

/-- Exponential size lower bound `2 ^ h.rank ≤ h.size + 1` for leftist heaps. -/
theorem two_pow_rank_le_size_add_one : ∀ h : LeftistHeap, h.IsLeftist → 2 ^ h.rank ≤ h.size + 1
  | .empty, _ => by simp [rank, size]
  | .node rk _ l r, ⟨hl, hr, hle, hrk⟩ => by
    have h1 := two_pow_rank_le_size_add_one l hl
    have h2 := two_pow_rank_le_size_add_one r hr
    have hpow : 2 ^ r.rank ≤ 2 ^ l.rank := Nat.pow_le_pow_right (by norm_num) hle
    change 2 ^ rk ≤ (1 + l.size + r.size) + 1
    rw [hrk, pow_succ]
    omega

/-- Logarithmic rank bound `h.rank ≤ Nat.log 2 (h.size + 1)` for leftist heaps. -/
theorem rank_le_log_size_add_one (h : LeftistHeap) (hl : h.IsLeftist) :
    h.rank ≤ Nat.log 2 (h.size + 1) :=
  Nat.le_log_of_pow_le (by norm_num) (two_pow_rank_le_size_add_one h hl)

/-- `size` of `makeNode`. -/
theorem size_makeNode (v : ℝ) (l r : LeftistHeap) :
    (makeNode v l r).size = 1 + l.size + r.size := by
  unfold makeNode
  split_ifs
  · rfl
  · change 1 + r.size + l.size = 1 + l.size + r.size
    omega

/-- Membership in `makeNode`. -/
theorem mem_makeNode (v : ℝ) (l r : LeftistHeap) (x : ℝ) :
    (makeNode v l r).mem x ↔ x = v ∨ l.mem x ∨ r.mem x := by
  unfold makeNode
  split_ifs
  · rfl
  · change (x = v ∨ r.mem x ∨ l.mem x) ↔ (x = v ∨ l.mem x ∨ r.mem x)
    tauto

/-- `countGe` of `makeNode`. -/
theorem countGe_makeNode (s v : ℝ) (l r : LeftistHeap) :
    (makeNode v l r).countGe s = indGe s v + l.countGe s + r.countGe s := by
  unfold makeNode
  split_ifs
  · rfl
  · change indGe s v + r.countGe s + l.countGe s = indGe s v + l.countGe s + r.countGe s
    omega

/-- `makeNode` preserves `IsLeftist`. -/
theorem isLeftist_makeNode (v : ℝ) {l r : LeftistHeap} (hl : l.IsLeftist) (hr : r.IsLeftist) :
    (makeNode v l r).IsLeftist := by
  unfold makeNode
  split_ifs with h
  · exact ⟨hl, hr, h, rfl⟩
  · exact ⟨hr, hl, by omega, rfl⟩

/-- `makeNode` preserves `IsMaxHeap` when `v` dominates all keys in `l` and `r`. -/
theorem isMaxHeap_makeNode {v : ℝ} {l r : LeftistHeap} (hl : l.IsMaxHeap) (hr : r.IsMaxHeap)
    (hvl : ∀ x, l.mem x → x ≤ v) (hvr : ∀ x, r.mem x → x ≤ v) :
    (makeNode v l r).IsMaxHeap := by
  unfold makeNode
  split_ifs
  · exact ⟨hl, hr, hvl, hvr⟩
  · exact ⟨hr, hl, hvr, hvl⟩

/-- `countGe s h = 0` iff every key in `h` is strictly less than `s`. -/
theorem countGe_eq_zero_iff (s : ℝ) : ∀ h : LeftistHeap, h.countGe s = 0 ↔ ∀ x, h.mem x → x < s
  | .empty => by simp [countGe, mem]
  | .node _ v l r => by
    simp only [countGe, mem, Nat.add_eq_zero_iff]
    rw [countGe_eq_zero_iff s l, countGe_eq_zero_iff s r]
    constructor
    · rintro ⟨⟨hv, hl⟩, hr⟩ x (rfl | hxl | hxr)
      · by_contra hle
        push Not at hle
        rw [indGe_of_le hle] at hv
        omega
      · exact hl x hxl
      · exact hr x hxr
    · intro hall
      refine ⟨⟨indGe_of_gt (hall v (Or.inl rfl)), fun x hx ↦ hall x (Or.inr (Or.inl hx))⟩,
        fun x hx ↦ hall x (Or.inr (Or.inr hx))⟩

/-- Merge two leftist max-heaps in `O(rank₁ + rank₂)` Real-RAM comparisons. -/
def mergeM : LeftistHeap → LeftistHeap → FreeM RealRAMOp LeftistHeap
  | .empty, h2 => pure h2
  | h1, .empty => pure h1
  | .node rk1 v1 l1 r1, .node rk2 v2 l2 r2 => do
    let le ← RealRAMOp.doLe v1 v2
    if le then
      let merged ← mergeM (.node rk1 v1 l1 r1) r2
      pure (makeNode v2 l2 merged)
    else
      let merged ← mergeM r1 (.node rk2 v2 l2 r2)
      pure (makeNode v1 l1 merged)
termination_by h1 h2 => h1.size + h2.size
decreasing_by
  · simp only [size]; omega
  · simp only [size]; omega

/-- Combined structural invariants and operation bound for `mergeM`. -/
theorem mergeM_spec : ∀ (h1 h2 : LeftistHeap),
    h1.IsLeftist → h2.IsLeftist → h1.IsMaxHeap → h2.IsMaxHeap →
    let res := (mergeM h1 h2).eval RealRAMOp.honest
    res.IsLeftist ∧ res.IsMaxHeap ∧ res.size = h1.size + h2.size ∧
      (∀ x, res.mem x ↔ h1.mem x ∨ h2.mem x) ∧
      (∀ s, res.countGe s = h1.countGe s + h2.countGe s) ∧
      (mergeM h1 h2).countQueries RealRAMOp.honest ≤ h1.rank + h2.rank := by
  intro h1 h2
  induction hn : h1.size + h2.size using Nat.strong_induction_on generalizing h1 h2 with
  | ind m ih =>
    intro hl1 hl2 hm1 hm2
    cases h1 with
    | empty =>
      rw [← hn]
      simp only [mergeM, FreeM.eval_pure, FreeM.countQueries_pure, size, mem, countGe, rank,
        zero_add, false_or, implies_true, Nat.zero_le, and_self, hl2, hm2]
    | node rk1 v1 l1 r1 =>
      cases h2 with
      | empty =>
        rw [← hn]
        simp only [mergeM, FreeM.eval_pure, FreeM.countQueries_pure, size, mem, countGe, rank,
          add_zero, or_false, implies_true, Nat.zero_le, and_self, hl1, hm1]
      | node rk2 v2 l2 r2 =>
        dsimp only
        rw [mergeM]
        rw [FreeM.eval_bind, FreeM.countQueries_bind]
        have hle_cnt : (RealRAMOp.doLe v1 v2).countQueries RealRAMOp.honest = 1 :=
          FreeM.countQueries_lift ..
        rw [hle_cnt]
        rcases hl1 with ⟨hll1, hlr1, hrl1, hrk1⟩
        rcases hl2 with ⟨hll2, hlr2, hrl2, hrk2⟩
        rcases hm1 with ⟨hml1, hmr1, hdom_l1, hdom_r1⟩
        rcases hm2 with ⟨hml2, hmr2, hdom_l2, hdom_r2⟩
        cases hcmp : (RealRAMOp.doLe v1 v2).eval RealRAMOp.honest with
        | true =>
          have hv12 : v1 ≤ v2 := (RealRAMOp.eval_doLe_eq_true v1 v2).mp hcmp
          simp only [↓reduceIte, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
            FreeM.countQueries_pure, add_zero]
          have hlt : (LeftistHeap.node rk1 v1 l1 r1).size + r2.size < m := by
            simp only [size] at hn ⊢; omega
          obtain ⟨hresL, hresM, hresSz, hresMem, hresCnt, hresQ⟩ :=
            ih _ hlt (.node rk1 v1 l1 r1) r2 rfl ⟨hll1, hlr1, hrl1, hrk1⟩ hlr2
              ⟨hml1, hmr1, hdom_l1, hdom_r1⟩ hmr2
          refine ⟨isLeftist_makeNode v2 hll2 hresL, ?_, ?_, ?_, ?_, ?_⟩
          · refine isMaxHeap_makeNode hml2 hresM hdom_l2 fun x hx ↦ ?_
            rcases (hresMem x).mp hx with h1m | h2m
            · rcases h1m with rfl | h1l | h1r
              · exact hv12
              · exact le_trans (hdom_l1 x h1l) hv12
              · exact le_trans (hdom_r1 x h1r) hv12
            · exact hdom_r2 x h2m
          · rw [size_makeNode, hresSz, ← hn]
            change 1 + l2.size + ((1 + l1.size + r1.size) + r2.size) =
              (1 + l1.size + r1.size) + (1 + l2.size + r2.size)
            omega
          · intro x
            rw [mem_makeNode, hresMem]
            simp only [mem]; tauto
          · intro s
            rw [countGe_makeNode, hresCnt]
            simp only [countGe]; omega
          · have hrk_node1 : (LeftistHeap.node rk1 v1 l1 r1).rank = rk1 := rfl
            have hrk_node2 : (LeftistHeap.node rk2 v2 l2 r2).rank = rk2 := rfl
            rw [hrk_node1] at hresQ
            rw [hrk_node1, hrk_node2]
            omega
        | false =>
          have hv21 : v2 ≤ v1 := by
            by_contra hnot
            push Not at hnot
            have ht := (RealRAMOp.eval_doLe_eq_true v1 v2).mpr hnot.le
            rw [hcmp] at ht
            exact Bool.false_ne_true ht
          simp only [Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure,
            FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
          have hlt : r1.size + (LeftistHeap.node rk2 v2 l2 r2).size < m := by
            simp only [size] at hn ⊢; omega
          obtain ⟨hresL, hresM, hresSz, hresMem, hresCnt, hresQ⟩ :=
            ih _ hlt r1 (.node rk2 v2 l2 r2) rfl hlr1 ⟨hll2, hlr2, hrl2, hrk2⟩
              hmr1 ⟨hml2, hmr2, hdom_l2, hdom_r2⟩
          refine ⟨isLeftist_makeNode v1 hll1 hresL, ?_, ?_, ?_, ?_, ?_⟩
          · refine isMaxHeap_makeNode hml1 hresM hdom_l1 fun x hx ↦ ?_
            rcases (hresMem x).mp hx with h1m | h2m
            · exact hdom_r1 x h1m
            · rcases h2m with rfl | h2l | h2r
              · exact hv21
              · exact le_trans (hdom_l2 x h2l) hv21
              · exact le_trans (hdom_r2 x h2r) hv21
          · rw [size_makeNode, hresSz, ← hn]
            change 1 + l1.size + (r1.size + (1 + l2.size + r2.size)) =
              (1 + l1.size + r1.size) + (1 + l2.size + r2.size)
            omega
          · intro x
            rw [mem_makeNode, hresMem]
            simp only [mem]; tauto
          · intro s
            rw [countGe_makeNode, hresCnt]
            simp only [countGe]; omega
          · have hrk_node1 : (LeftistHeap.node rk1 v1 l1 r1).rank = rk1 := rfl
            have hrk_node2 : (LeftistHeap.node rk2 v2 l2 r2).rank = rk2 := rfl
            rw [hrk_node2] at hresQ
            rw [hrk_node1, hrk_node2]
            omega

/-- Insert a key `v` into a leftist max-heap in `O(log (size + 1))` comparisons. -/
def insertM (v : ℝ) (h : LeftistHeap) : FreeM RealRAMOp LeftistHeap :=
  mergeM (.node 1 v .empty .empty) h

/-- Structural invariants and query bound for `insertM`. -/
theorem insertM_spec (v : ℝ) (h : LeftistHeap) (hl : h.IsLeftist) (hm : h.IsMaxHeap) :
    let res := (insertM v h).eval RealRAMOp.honest
    res.IsLeftist ∧ res.IsMaxHeap ∧ res.size = h.size + 1 ∧
      (∀ s, res.countGe s = indGe s v + h.countGe s) ∧
      (insertM v h).countQueries RealRAMOp.honest ≤ 1 + Nat.log 2 (h.size + 1) := by
  have hsingL : (LeftistHeap.node 1 v .empty .empty).IsLeftist := ⟨trivial, trivial, le_rfl, rfl⟩
  have hsingM : (LeftistHeap.node 1 v .empty .empty).IsMaxHeap :=
    ⟨trivial, trivial, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩
  obtain ⟨hL, hM, hSz, _, hCnt, hQ⟩ := mergeM_spec (.node 1 v .empty .empty) h hsingL hl hsingM hm
  have hsz1 : (LeftistHeap.node 1 v .empty .empty).size = 1 := rfl
  have hrk1 : (LeftistHeap.node 1 v .empty .empty).rank = 1 := rfl
  refine ⟨hL, hM, ?_, ?_, ?_⟩
  · change ((mergeM (.node 1 v .empty .empty) h).eval RealRAMOp.honest).size = h.size + 1
    rw [hSz, hsz1]
    omega
  · intro s
    have hs := hCnt s
    change ((mergeM (.node 1 v .empty .empty) h).eval RealRAMOp.honest).countGe s =
      indGe s v + h.countGe s
    rw [hs]
    change (indGe s v + 0 + 0) + h.countGe s = indGe s v + h.countGe s
    omega
  · have hrk := rank_le_log_size_add_one h hl
    change (mergeM (.node 1 v .empty .empty) h).countQueries RealRAMOp.honest ≤
      1 + Nat.log 2 (h.size + 1)
    rw [hrk1] at hQ
    omega

/-- Pop the maximum element from a leftist max-heap (`(0, empty)` if empty). -/
def popMaxM : LeftistHeap → FreeM RealRAMOp (ℝ × LeftistHeap)
  | .empty => pure (0, .empty)
  | .node _ v l r => do
    let merged ← mergeM l r
    pure (v, merged)

/-- Structural invariants, threshold-count update, and query bound for `popMaxM` on nonempty
heaps. -/
theorem popMaxM_spec (h : LeftistHeap) (hne : 0 < h.size) (hl : h.IsLeftist) (hm : h.IsMaxHeap) :
    let res := (popMaxM h).eval RealRAMOp.honest
    res.2.IsLeftist ∧ res.2.IsMaxHeap ∧ res.2.size + 1 = h.size ∧
      (∀ s : ℝ, (res.1 < s ↔ h.countGe s = 0) ∧ res.2.countGe s = h.countGe s - 1) ∧
      (popMaxM h).countQueries RealRAMOp.honest ≤ 2 * Nat.log 2 (h.size + 1) := by
  cases h with
  | empty => simp [size] at hne
  | node rk v l r =>
    rcases hl with ⟨hll, hlr, _, _⟩
    rcases hm with ⟨hml, hmr, hdom_l, hdom_r⟩
    obtain ⟨hL, hM, hSz, _, hCnt, hQ⟩ := mergeM_spec l r hll hlr hml hmr
    dsimp only
    simp only [popMaxM, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
      FreeM.countQueries_pure, add_zero]
    refine ⟨hL, hM, ?_, ?_, ?_⟩
    · simp only [size]; omega
    · intro s
      have hcnt_node : (LeftistHeap.node rk v l r).countGe s =
          indGe s v + l.countGe s + r.countGe s := rfl
      have hlt_iff : v < s ↔ (LeftistHeap.node rk v l r).countGe s = 0 := by
        rw [countGe_eq_zero_iff]
        constructor
        · intro hvs x hx
          rcases hx with rfl | hxl | hxr
          · exact hvs
          · exact lt_of_le_of_lt (hdom_l x hxl) hvs
          · exact lt_of_le_of_lt (hdom_r x hxr) hvs
        · intro hall
          exact hall v (Or.inl rfl)
      refine ⟨hlt_iff, ?_⟩
      rw [hCnt s, hcnt_node]
      by_cases hsv : s ≤ v
      · rw [indGe_of_le hsv]
        omega
      · have hvs : v < s := lt_of_not_ge hsv
        have hzero : (LeftistHeap.node rk v l r).countGe s = 0 := hlt_iff.mp hvs
        rw [hcnt_node, indGe_of_gt hvs] at hzero
        rw [indGe_of_gt hvs]
        omega
    · have hl_rk : l.rank ≤ Nat.log 2 (l.size + 1) := rank_le_log_size_add_one l hll
      have hr_rk : r.rank ≤ Nat.log 2 (r.size + 1) := rank_le_log_size_add_one r hlr
      have hl_log : Nat.log 2 (l.size + 1) ≤ Nat.log 2 ((LeftistHeap.node rk v l r).size + 1) :=
        Nat.log_mono_right (by simp only [size]; omega)
      have hr_log : Nat.log 2 (r.size + 1) ≤ Nat.log 2 ((LeftistHeap.node rk v l r).size + 1) :=
        Nat.log_mono_right (by simp only [size]; omega)
      omega

end LeftistHeap

/-! ### Slope-Trick `O(n log n)` Linear `L₁` Isotonic Regression Algorithm -/

/-- Forward pass of the slope-trick algorithm: at step `k`, push `a_k` twice into the leftist
max-heap and pop the current maximum `m_k`. -/
def slopeForwardM {n : ℕ} (a : Fin n → ℝ) :
    (k : ℕ) → k ≤ n → FreeM RealRAMOp (LeftistHeap × (Fin k → ℝ))
  | 0, _ => pure (.empty, Fin.elim0)
  | k + 1, hk => do
    let (h, m) ← slopeForwardM a k (by omega)
    let h1 ← LeftistHeap.insertM (a ⟨k, hk⟩) h
    let h2 ← LeftistHeap.insertM (a ⟨k, hk⟩) h1
    let (mk, h') ← LeftistHeap.popMaxM h2
    pure (h', Fin.snoc m mk)

/-- Lindley-recursion invariant and `O(k log n)` query bound for `slopeForwardM`:
for every prefix `k ≤ n`, the heap `h_k` has size `k`, satisfies
`(h_k.countGe s : ℤ) = isoPrefixSum a s k - isoRunningMin a s k`, and each popped maximum `m_j`
satisfies `m_j < s ↔ isoRunningMin a s (j + 1) < isoRunningMin a s j`. -/
theorem slopeForwardM_spec {n : ℕ} (a : Fin n → ℝ) : ∀ (k : ℕ) (hk : k ≤ n),
    let res := (slopeForwardM a k hk).eval RealRAMOp.honest
    res.1.IsLeftist ∧ res.1.IsMaxHeap ∧ res.1.size = k ∧
      (∀ s : ℝ, (res.1.countGe s : ℤ) = isoPrefixSum a s k - isoRunningMin a s k) ∧
      (∀ (j : Fin k) (s : ℝ), res.2 j < s ↔ isoRunningMin a s (j.1 + 1) < isoRunningMin a s j.1) ∧
      (slopeForwardM a k hk).countQueries RealRAMOp.honest ≤ k * (2 + 4 * Nat.log 2 (n + 2)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨trivial, trivial, rfl, ?_, fun j ↦ Fin.elim0 j, ?_⟩
    · intro s
      simp [slopeForwardM, LeftistHeap.countGe, isoPrefixSum_zero, isoRunningMin_zero]
    · simp [slopeForwardM]
  | succ k ih =>
    intro hk
    dsimp only
    unfold slopeForwardM
    rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_pure,
      FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_bind,
      FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
    dsimp only
    obtain ⟨hL, hM, hSz, hCnt, hPop, hQ⟩ := ih (by omega)
    set prev := (slopeForwardM a k (by omega)).eval RealRAMOp.honest
    obtain ⟨h1L, h1M, h1Sz, h1Cnt, h1Q⟩ := LeftistHeap.insertM_spec (a ⟨k, hk⟩) prev.1 hL hM
    set h1 := (LeftistHeap.insertM (a ⟨k, hk⟩) prev.1).eval RealRAMOp.honest
    obtain ⟨h2L, h2M, h2Sz, h2Cnt, h2Q⟩ := LeftistHeap.insertM_spec (a ⟨k, hk⟩) h1 h1L h1M
    set h2 := (LeftistHeap.insertM (a ⟨k, hk⟩) h1).eval RealRAMOp.honest
    have h2_pos : 0 < h2.size := by omega
    obtain ⟨h'L, h'M, h'Sz, h'Pop, h'Q⟩ := LeftistHeap.popMaxM_spec h2 h2_pos h2L h2M
    refine ⟨h'L, h'M, by omega, ?_, ?_, ?_⟩
    · intro s
      have hcnt2 : h2.countGe s =
          2 * LeftistHeap.indGe s (a ⟨k, hk⟩) + prev.1.countGe s := by
        rw [h2Cnt s, h1Cnt s]
        omega
      have hstep : isoPrefixSum a s (k + 1) = isoPrefixSum a s k + isoStep s (a ⟨k, hk⟩) :=
        isoPrefixSum_succ a s hk
      have hrun : isoRunningMin a s (k + 1) =
          min (isoRunningMin a s k) (isoPrefixSum a s (k + 1)) := isoRunningMin_succ a s k
      have hprev_eq := hCnt s
      have hpop_cnt := (h'Pop s).2
      rw [hpop_cnt, hcnt2, hrun, hstep]
      by_cases hsa : s ≤ a ⟨k, hk⟩
      · rw [isoStep_of_le hsa, LeftistHeap.indGe_of_le hsa]
        have hmin_eq : min (isoRunningMin a s k) (isoPrefixSum a s k + 1) = isoRunningMin a s k :=
          min_eq_left (by omega)
        rw [hmin_eq]
        omega
      · have hlt : a ⟨k, hk⟩ < s := lt_of_not_ge hsa
        rw [isoStep_of_gt hlt, LeftistHeap.indGe_of_gt hlt]
        by_cases h0 : prev.1.countGe s = 0
        · rw [h0]
          have hmin_eq : min (isoRunningMin a s k) (isoPrefixSum a s k + -1) =
              isoPrefixSum a s k + -1 := min_eq_right (by omega)
          rw [hmin_eq]
          omega
        · have hpos : 0 < prev.1.countGe s := Nat.pos_of_ne_zero h0
          have hmin_eq : min (isoRunningMin a s k) (isoPrefixSum a s k + -1) =
              isoRunningMin a s k := min_eq_left (by omega)
          rw [hmin_eq]
          omega
    · intro j s
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Fin.snoc_last, Fin.val_last]
        rw [(h'Pop s).1]
        have hcnt2 : h2.countGe s =
            2 * LeftistHeap.indGe s (a ⟨k, hk⟩) + prev.1.countGe s := by
          rw [h2Cnt s, h1Cnt s]
          omega
        have hstep := isoPrefixSum_succ a s hk
        have hrun := isoRunningMin_succ a s k
        have hprev_eq := hCnt s
        rw [hcnt2, hrun, hstep]
        by_cases hsa : s ≤ a ⟨k, hk⟩
        · rw [isoStep_of_le hsa, LeftistHeap.indGe_of_le hsa]
          have hmin_eq : min (isoRunningMin a s k) (isoPrefixSum a s k + 1) =
              isoRunningMin a s k := min_eq_left (by omega)
          rw [hmin_eq]
          omega
        · have hlt : a ⟨k, hk⟩ < s := lt_of_not_ge hsa
          rw [isoStep_of_gt hlt, LeftistHeap.indGe_of_gt hlt]
          constructor
          · intro h0
            have hmin_eq : min (isoRunningMin a s k) (isoPrefixSum a s k + -1) =
                isoPrefixSum a s k + -1 := min_eq_right (by omega)
            rw [hmin_eq]
            omega
          · intro hlt_min
            by_contra hne0
            have hpos : 0 < prev.1.countGe s := by omega
            have hmin_eq : min (isoRunningMin a s k) (isoPrefixSum a s k + -1) =
                isoRunningMin a s k := min_eq_left (by omega)
            rw [hmin_eq] at hlt_min
            omega
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        exact hPop i s
    · have hl1 : Nat.log 2 (prev.1.size + 1) ≤ Nat.log 2 (n + 2) :=
        Nat.log_mono_right (by omega)
      have hl2 : Nat.log 2 (h1.size + 1) ≤ Nat.log 2 (n + 2) :=
        Nat.log_mono_right (by omega)
      have hl3 : Nat.log 2 (h2.size + 1) ≤ Nat.log 2 (n + 2) :=
        Nat.log_mono_right (by omega)
      have hmul : (k + 1) * (2 + 4 * Nat.log 2 (n + 2)) =
          k * (2 + 4 * Nat.log 2 (n + 2)) + (2 + 4 * Nat.log 2 (n + 2)) := by ring
      omega

/-- Backward suffix-minimum pass computing `z_{n - 1 - j} = min_{n - 1 - j ≤ r < n} m_r`
in `d - 1` comparisons. -/
def revSuffixMinM {n : ℕ} (m : Fin n → ℝ) : (d : ℕ) → d ≤ n → FreeM RealRAMOp (Fin d → ℝ)
  | 0, _ => pure Fin.elim0
  | 1, hd => pure (fun _ ↦ m ⟨n - 1, by omega⟩)
  | d + 2, hd => do
    let prev ← revSuffixMinM m (d + 1) (by omega)
    let nxt ← RealRAMOp.doMin (prev ⟨d, Nat.lt_succ_self d⟩) (m ⟨n - 1 - (d + 1), by omega⟩)
    pure (Fin.snoc prev nxt)

/-- Evaluation and query-count specification for `revSuffixMinM`. -/
theorem revSuffixMinM_spec {n : ℕ} (m : Fin n → ℝ) : ∀ (d : ℕ) (hd : d ≤ n),
    let zrev := (revSuffixMinM m d hd).eval RealRAMOp.honest
    (∀ (j : Fin d) (s : ℝ),
      zrev j < s ↔ ∃ r : Fin n, n - 1 - j.1 ≤ r.1 ∧ m r < s) ∧
    (∀ (j₁ j₂ : Fin d), j₁ ≤ j₂ → zrev j₂ ≤ zrev j₁) ∧
    (revSuffixMinM m d hd).countQueries RealRAMOp.honest ≤ d := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [revSuffixMinM, FreeM.eval_pure, FreeM.countQueries_pure, le_rfl, and_true]
    exact ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | succ d ih =>
    cases d with
    | zero =>
      intro hd
      simp only [revSuffixMinM, FreeM.eval_pure, FreeM.countQueries_pure, Nat.zero_le, and_true]
      refine ⟨fun j s ↦ ?_, fun _ _ _ ↦ le_rfl⟩
      have hj0 : j.1 = 0 := by omega
      constructor
      · intro hlt
        refine ⟨⟨n - 1, by omega⟩, ?_, hlt⟩
        dsimp only
        omega
      · rintro ⟨r, hr, hmr⟩
        have hreq : r = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rwa [← hreq]
    | succ d' =>
      intro hd
      obtain ⟨hiff, hanti, hq⟩ := ih (by omega)
      dsimp only
      unfold revSuffixMinM
      rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_pure, RealRAMOp.eval_doMin,
        FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_pure,
        RealRAMOp.count_doMin, add_zero]
      refine ⟨?_, ?_, by omega⟩
      · intro j s
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [Fin.snoc_last, Fin.val_last, min_lt_iff]
          rw [hiff ⟨d', Nat.lt_succ_self d'⟩ s]
          dsimp only
          constructor
          · rintro (⟨r, hr, hmr⟩ | hcur)
            · exact ⟨r, by omega, hmr⟩
            · refine ⟨⟨n - 1 - (d' + 1), by omega⟩, ?_, hcur⟩
              dsimp only
              omega
          · rintro ⟨r, hr, hmr⟩
            by_cases heq : r.1 = n - 1 - (d' + 1)
            · right
              have hfin : (⟨n - 1 - (d' + 1), by omega⟩ : Fin n) = r := Fin.ext heq.symm
              rwa [hfin]
            · left
              exact ⟨r, by omega, hmr⟩
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact hiff i s
      · intro j₁ j₂
        refine Fin.lastCases ?_ (fun i₂ ↦ ?_) j₂
        · refine Fin.lastCases ?_ (fun i₁ _ ↦ ?_) j₁
          · intro _
            simp only [Fin.snoc_last]
            exact le_rfl
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            have hi1 : i₁ ≤ ⟨d', Nat.lt_succ_self d'⟩ := by
              simp only [Fin.le_def]; omega
            exact le_trans (min_le_left _ _) (hanti i₁ ⟨d', Nat.lt_succ_self d'⟩ hi1)
        · refine Fin.lastCases ?_ (fun i₁ hle ↦ ?_) j₁
          · intro hle
            exfalso
            have := Fin.le_def.mp hle
            simp only [Fin.val_last, Fin.val_castSucc] at this
            omega
          · simp only [Fin.snoc_castSucc]
            exact hanti i₁ i₂ (Fin.castSucc_le_castSucc_iff.mp hle)

/-- `O(n log n)` Real-RAM slope-trick algorithm for linear `L₁` isotonic regression. -/
def linearIsoM {n : ℕ} (a : Fin n → ℝ) : FreeM RealRAMOp (Fin n → ℝ) := do
  let (_, m) ← slopeForwardM a n le_rfl
  let zrev ← revSuffixMinM m n le_rfl
  pure (fun i ↦ zrev ⟨n - 1 - i.1, by omega⟩)

/-- `linearIsoM` runs in `O(n log n)` Real-RAM operations
(`≤ n * (3 + 4 * Nat.log 2 (n + 2))`). -/
theorem count_linearIsoM {n : ℕ} (a : Fin n → ℝ) :
    (linearIsoM a).countQueries RealRAMOp.honest ≤ n * (3 + 4 * Nat.log 2 (n + 2)) := by
  unfold linearIsoM
  rw [FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  have h1 := (slopeForwardM_spec a n le_rfl).2.2.2.2.2
  have h2 := (revSuffixMinM_spec ((slopeForwardM a n le_rfl).eval RealRAMOp.honest).2 n le_rfl).2.2
  have hmul : n * (3 + 4 * Nat.log 2 (n + 2)) = n * (2 + 4 * Nat.log 2 (n + 2)) + n := by ring
  omega

/-- The output of `linearIsoM` is monotone. -/
theorem linearIsoM_monotone {n : ℕ} (a : Fin n → ℝ) :
    Monotone ((linearIsoM a).eval RealRAMOp.honest) := by
  unfold linearIsoM
  rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_pure]
  have hanti :=
    (revSuffixMinM_spec ((slopeForwardM a n le_rfl).eval RealRAMOp.honest).2 n le_rfl).2.1
  intro i₁ i₂ hle
  exact hanti ⟨n - 1 - i₂.1, by omega⟩ ⟨n - 1 - i₁.1, by omega⟩ (by simp only [Fin.le_def]; omega)

/-- Exact threshold characterization of `linearIsoM`:
`z*_j < s ↔ isoRunningMin a s n < isoRunningMin a s j.1`. -/
theorem linearIsoM_lt_iff {n : ℕ} (a : Fin n → ℝ) (j : Fin n) (s : ℝ) :
    ((linearIsoM a).eval RealRAMOp.honest) j < s ↔
      isoRunningMin a s n < isoRunningMin a s j.1 := by
  unfold linearIsoM
  rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_pure]
  have hpop := (slopeForwardM_spec a n le_rfl).2.2.2.2.1
  have hrev :=
    (revSuffixMinM_spec ((slopeForwardM a n le_rfl).eval RealRAMOp.honest).2 n le_rfl).1
  rw [hrev ⟨n - 1 - j.1, by omega⟩ s]
  have hsub : n - 1 - (n - 1 - j.1) = j.1 := by omega
  simp_rw [hsub, hpop]
  constructor
  · rintro ⟨r, hr, hlt⟩
    have h1 : isoRunningMin a s n ≤ isoRunningMin a s (r.1 + 1) :=
      isoRunningMin_antitone a s (by omega)
    have h2 : isoRunningMin a s r.1 ≤ isoRunningMin a s j.1 :=
      isoRunningMin_antitone a s hr
    omega
  · intro hlt
    suffices h : ∀ d : ℕ, j.1 + d ≤ n → isoRunningMin a s (j.1 + d) < isoRunningMin a s j.1 →
        ∃ r : Fin n, j.1 ≤ r.1 ∧ isoRunningMin a s (r.1 + 1) < isoRunningMin a s r.1 by
      have hnd : j.1 + (n - j.1) = n := by omega
      exact h (n - j.1) (by omega) (by rwa [hnd])
    intro d
    induction d with
    | zero =>
      intro _ hbad
      simp only [add_zero, lt_irrefl] at hbad
    | succ d ih =>
      intro hd hbad
      by_cases hprev : isoRunningMin a s (j.1 + d) < isoRunningMin a s j.1
      · exact ih (by omega) hprev
      · have hle : isoRunningMin a s (j.1 + d) ≤ isoRunningMin a s j.1 :=
          isoRunningMin_antitone a s (by omega)
        have heq : isoRunningMin a s (j.1 + d) = isoRunningMin a s j.1 := by omega
        refine ⟨⟨j.1 + d, by omega⟩, ?_, ?_⟩
        · dsimp only; omega
        · simpa only [← Nat.add_assoc, heq] using hbad

/-- Exact smallest-minimizer characterization of `isoCut` for `linearIsoM`:
for every `s ∈ ℝ`, letting `k* = isoCut z* s`, `S_a(s, k*) = min_{0 ≤ r ≤ n} S_a(s, r)` AND
`S_a(s, k*) < S_a(s, r)` for every `r < k*`. -/
theorem isoCut_linearIsoM_is_smallest_min {n : ℕ} (a : Fin n → ℝ) (s : ℝ) :
    let kstar := isoCut ((linearIsoM a).eval RealRAMOp.honest) s
    isoPrefixSum a s kstar = isoRunningMin a s n ∧
      (∀ r ≤ n, isoPrefixSum a s kstar ≤ isoPrefixSum a s r) ∧
      (∀ r < kstar, isoPrefixSum a s kstar < isoPrefixSum a s r) := by
  set z := (linearIsoM a).eval RealRAMOp.honest
  set kstar := isoCut z s
  have hz_mono : Monotone z := linearIsoM_monotone a
  have hk_le : kstar ≤ n := isoCut_le z s
  have hstrict : ∀ r < kstar, isoRunningMin a s n < isoPrefixSum a s r := by
    intro r hr
    have hrn : r < n := lt_of_lt_of_le hr hk_le
    have hzlt : z ⟨r, hrn⟩ < s := (lt_isoCut_iff hz_mono s ⟨r, hrn⟩).mp hr
    have hrun := (linearIsoM_lt_iff a ⟨r, hrn⟩ s).mp hzlt
    dsimp only at hrun
    have hle := isoRunningMin_le_of_le a s (r := r) (k := r) le_rfl
    omega
  have heq : isoPrefixSum a s kstar = isoRunningMin a s n := by
    by_cases hkn : kstar = n
    · obtain ⟨r₀, hr₀_le, hr₀_eq⟩ := exists_eq_isoRunningMin a s n
      by_cases hlt : r₀ < kstar
      · linarith [hstrict r₀ hlt]
      · have hr₀_eq_k : r₀ = kstar := by omega
        rwa [← hr₀_eq_k]
    · have hkn_lt : kstar < n := lt_of_le_of_ne hk_le hkn
      have hnotlt : ¬ z ⟨kstar, hkn_lt⟩ < s := by
        intro hlt
        exact lt_irrefl kstar ((lt_isoCut_iff hz_mono s ⟨kstar, hkn_lt⟩).mpr hlt)
      have hnotrun : ¬ isoRunningMin a s n < isoRunningMin a s kstar := by
        intro hlt
        exact hnotlt ((linearIsoM_lt_iff a ⟨kstar, hkn_lt⟩ s).mpr hlt)
      have hrun_le : isoRunningMin a s n ≤ isoRunningMin a s kstar :=
        isoRunningMin_antitone a s hk_le
      have hrun_eq : isoRunningMin a s kstar = isoRunningMin a s n := by omega
      obtain ⟨r₀, hr₀_le, hr₀_eq⟩ := exists_eq_isoRunningMin a s kstar
      by_cases hlt : r₀ < kstar
      · linarith [hstrict r₀ hlt, hr₀_eq, hrun_eq]
      · have hr₀_eq_k : r₀ = kstar := by omega
        rw [← hr₀_eq_k, hr₀_eq, hrun_eq]
  refine ⟨heq, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [heq]
    exact isoRunningMin_le_of_le a s hr
  · rw [heq]
    exact hstrict r hr

/-- **Optimality of `linearIsoM`**: `linearIsoM a` achieves the exact minimum `L₁` isotonic
regression cost over all monotone `y : Fin n → ℝ`. -/
theorem linearIsoM_optimal {n : ℕ} (a : Fin n → ℝ) {y : Fin n → ℝ} (hy : Monotone y) :
    lineCostOne a ((linearIsoM a).eval RealRAMOp.honest) ≤ lineCostOne a y := by
  apply iso_opt_of_threshold_min (linearIsoM_monotone a) hy
  intro s
  exact (isoCut_linearIsoM_is_smallest_min a s).2.1 (isoCut y s) (isoCut_le y s)

end Papers.arxiv_2608_22219
