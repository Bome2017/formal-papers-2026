module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Borém Fabris, Nutan Limaye, Srikanth
   Srinivasan, and Amir Yehudayoff, "Multilinear Algebraic Branching Programs and the
   Min-Partition Rank Method", lipics-ccc-2026-22, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.22. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.lipics_ccc_2026_22.Defs
import CslibFrontier.Foundations.Combinatorics.LovaszSteinCover
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties of Balanced-Chain Set Systems (Section 2)

This module formalizes Section 2 (plus the Section 1 intervals example) of
*Multilinear Algebraic Branching Programs and the Min-Partition Rank Method*
(Fabris, Limaye, Srinivasan, Yehudayoff; LIPIcs CCC 2026, `doi:10.4230/LIPIcs.CCC.2026.22`).
Observation 13 and the Alon–Kumar–Volk unbalancing theorem are in `Unbalancing.lean`.

## Main results

* `card_intervalSetSystem_le_pow` (Definition 11): `|ℐ_{n, m}| ≤ (n / m)^{6m}` for `1 ≤ m ≤ n/2`.
* `intervalSetSystem_worst_case_partition` (Section 1 example): explicit balanced partition of
  `[4m]` forcing chain-balance at least `m` on `ℐ_{4m, 1}`.
* `theorem12_interval_chainBalance` (Theorem 12): `cbal(ℐ_{n, 2⌈lg n⌉}) = 1` for even `n ≥ 2`.
* `lemma14_worst_case_to_avg_case` (Lemma 14 / Lemma 6): worst-case to average-case reduction
  with size `O(s n / p)` via the Sapozhenko–Lovász–Stein greedy covering bound.
* `lemma15_reduce_balance_to_one` (Lemma 15): converting an `l`-balanced-chain set system of size
  `s` into a `1`-balanced-chain set system of size at most `s · ∑_{j ≤ l} C(n, j)`.
-/

public section

namespace Papers.lipics_ccc_2026_22

open Finset

/-! ### 1. Size of the `m`-Interval Set System (Definition 11) -/

section IntervalSize

/-- Boundary transitions of `S ⊆ Fin n` viewed as points in `Fin (n + 1)`. -/
private def boundarySet {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i : Fin (n + 1) =>
    (∃ h : i.val < n, (⟨i.val, h⟩ : Fin n) ∈ S) ≠
    (∃ h : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin n) ∈ S)

private theorem boundarySet_injective (n : ℕ) :
    Function.Injective (boundarySet (n := n)) := by
  intro S₁ S₂ h
  have hmem : ∀ k : ℕ, ∀ hk : k < n, (⟨k, hk⟩ : Fin n) ∈ S₁ ↔ (⟨k, hk⟩ : Fin n) ∈ S₂ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, by omega⟩ : Fin (n + 1)) ∈ boundarySet S₁ ↔
          (⟨0, by omega⟩ : Fin (n + 1)) ∈ boundarySet S₂ := by rw [h]
      simp only [boundarySet, mem_filter, mem_univ, true_and, hk, exists_true_left,
        lt_self_iff_false, IsEmpty.exists_iff, ne_eq, eq_iff_iff, iff_false, not_not] at h0
      exact h0
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hi : (⟨k + 1, by omega⟩ : Fin (n + 1)) ∈ boundarySet S₁ ↔
          (⟨k + 1, by omega⟩ : Fin (n + 1)) ∈ boundarySet S₂ := by rw [h]
      simp only [boundarySet, mem_filter, mem_univ, true_and, hk, exists_true_left,
        Nat.succ_pos, Nat.add_sub_cancel, ne_eq, eq_iff_iff] at hi
      tauto
  ext x
  exact hmem x.val x.isLt

private theorem card_boundarySet_le_of_mem_intervalSetSystem {n m : ℕ} {S : Finset (Fin n)}
    (hS : S ∈ intervalSetSystem n m) : (boundarySet S).card ≤ 2 * m := by
  classical
  rw [mem_intervalSetSystem] at hS
  obtain ⟨l, I, hlm, hI, rfl⟩ := hS
  choose a b hab using hI
  let endpoints : Finset (Fin (n + 1)) :=
    Finset.univ.biUnion fun j : Fin l =>
      {⟨min (a j) n, by omega⟩, ⟨min (b j) n, by omega⟩}
  have hsub : boundarySet (Finset.univ.biUnion I) ⊆ endpoints := by
    intro i hi
    simp only [boundarySet, mem_filter, mem_univ, true_and, ne_eq, eq_iff_iff] at hi
    by_cases hR : ∃ h : i.val < n, (⟨i.val, h⟩ : Fin n) ∈ Finset.univ.biUnion I
    · have hL : ¬ ∃ h : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin n) ∈ Finset.univ.biUnion I := by
        intro hL; exact hi ⟨fun _ => hL, fun _ => hR⟩
      obtain ⟨h1, hmem⟩ := hR
      rw [Finset.mem_biUnion] at hmem
      obtain ⟨j, _, hj⟩ := hmem
      have hjab := (hab j ⟨i.val, h1⟩).mp hj
      dsimp only at hjab
      have haj : a j = i.val := by
        by_contra hne
        have hlt : a j < i.val := by omega
        have hpos : 0 < i.val := by omega
        have hprev : (⟨i.val - 1, by omega⟩ : Fin n) ∈ I j :=
          (hab j ⟨i.val - 1, by omega⟩).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
        exact hL ⟨hpos, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hprev⟩⟩
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_univ j, ?_⟩
      simp only [mem_insert, mem_singleton]
      left; ext; simp [haj]; omega
    · have hL : ∃ h : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin n) ∈ Finset.univ.biUnion I := by
        by_contra hL; exact hi ⟨fun h => absurd h hR, fun h => absurd h hL⟩
      obtain ⟨h1, hmem⟩ := hL
      rw [Finset.mem_biUnion] at hmem
      obtain ⟨j, _, hj⟩ := hmem
      have hjab := (hab j ⟨i.val - 1, by omega⟩).mp hj
      dsimp only at hjab
      have hi_le : i.val ≤ n := Nat.le_of_lt_succ i.isLt
      have hbj : min (b j) n = i.val := by
        by_cases hi_lt : i.val < n
        · have hb_eq : b j = i.val := by
            by_contra hne
            have hlt : i.val < b j := by omega
            have hnext : (⟨i.val, hi_lt⟩ : Fin n) ∈ I j :=
              (hab j ⟨i.val, hi_lt⟩).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
            exact hR ⟨hi_lt, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hnext⟩⟩
          omega
        · have hi_eq : i.val = n := by omega
          omega
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_univ j, ?_⟩
      simp only [mem_insert, mem_singleton]
      right; ext; exact hbj.symm
  calc (boundarySet (Finset.univ.biUnion I)).card
      ≤ endpoints.card := Finset.card_le_card hsub
    _ ≤ ∑ _j : Fin l, 2 := by
        refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun j _ => ?_)
        exact Finset.card_le_two
    _ = 2 * l := by simp [mul_comm]
    _ ≤ 2 * m := by omega

/-- The cardinality of `ℐ_{n, m}` is at most `∑_{j ≤ 2m} C(n + 1, j)` (Definition 11). -/
theorem card_intervalSetSystem_le_sum_choose (n m : ℕ) :
    (intervalSetSystem n m).card ≤ ∑ j ∈ Finset.range (2 * m + 1), (n + 1).choose j := by
  let target : Finset (Finset (Fin (n + 1))) :=
    (Finset.range (2 * m + 1)).biUnion fun j =>
      (Finset.univ : Finset (Fin (n + 1))).powersetCard j
  have hmaps : ∀ S ∈ intervalSetSystem n m, boundarySet S ∈ target := by
    intro S hS
    rw [Finset.mem_biUnion]
    exact ⟨(boundarySet S).card,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (card_boundarySet_le_of_mem_intervalSetSystem hS)),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  calc (intervalSetSystem n m).card
      ≤ target.card :=
        Finset.card_le_card_of_injOn boundarySet hmaps (boundarySet_injective n).injOn
    _ ≤ ∑ j ∈ Finset.range (2 * m + 1),
          ((Finset.univ : Finset (Fin (n + 1))).powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (2 * m + 1), (n + 1).choose j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp

/-- Standard binomial tail bound: `∑_{j ≤ k} C(N, j) ≤ (e N / k) ^ k` for `1 ≤ k ≤ N`. -/
theorem sum_choose_le_exp_mul_div_pow {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    (∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ)) ≤ (Real.exp 1 * N / k) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (hk.trans hkN)
  set x : ℝ := (k : ℝ) / N
  have hxpos : 0 < x := div_pos hkpos hNpos
  have hxle : x ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hkN)
  have h1 : x ^ k * ∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ) ≤ (1 + x) ^ N := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range (k + 1), x ^ k * (N.choose j : ℝ)
        ≤ ∑ j ∈ Finset.range (k + 1), x ^ j * (N.choose j : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hxpos.le hxle hjk)
            (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (N + 1), x ^ j * (N.choose j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun _ _ _ => by positivity)
      _ = (x + 1) ^ N := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ => by simp
      _ = (1 + x) ^ N := by ring
  have h2 : (1 + x) ^ N ≤ Real.exp 1 ^ k := by
    calc (1 + x) ^ N ≤ (Real.exp x) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) N
      _ = Real.exp ((N : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (k : ℝ) := by
          congr 1; simp only [x]; field_simp
      _ = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  have h3 : ∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ) ≤ Real.exp 1 ^ k / x ^ k := by
    rw [le_div_iff₀ (pow_pos hxpos k), mul_comm]
    exact h1.trans h2
  refine h3.trans_eq ?_
  rw [← div_pow]
  congr 1
  simp only [x]
  field_simp

/-- Size bound for `ℐ_{n, m}` (Definition 11): `|ℐ_{n, m}| ≤ (n / m)^{6m}` for `1 ≤ m ≤ n / 2`. -/
theorem card_intervalSetSystem_le_pow {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m ≤ n) :
    ((intervalSetSystem n m).card : ℝ) ≤ ((n : ℝ) / m) ^ (6 * m) := by
  have h1 : ((intervalSetSystem n m).card : ℝ) ≤
      ∑ j ∈ Finset.range (2 * m + 1), ((n + 1).choose j : ℝ) := by
    exact_mod_cast card_intervalSetSystem_le_sum_choose n m
  have h2 := sum_choose_le_exp_mul_div_pow (N := n + 1) (k := 2 * m) (by omega) (by omega)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hratio : (2 : ℝ) ≤ (n : ℝ) / m := (le_div_iff₀ hmpos).mpr (by exact_mod_cast hmn)
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hbase : Real.exp 1 * ((n + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) ≤ ((n : ℝ) / m) ^ 3 := by
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      push_cast; have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    have hstep1 : Real.exp 1 * ((n + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) ≤ 3 * ((n : ℝ) / m) := by
      push_cast
      rw [div_le_iff₀ (by positivity)]
      have hmul : Real.exp 1 * ((n : ℝ) + 1) ≤ 3 * (2 * (n : ℝ)) := by
        have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
        push_cast at hn1
        nlinarith [hexp, hn1]
      calc Real.exp 1 * ((n : ℝ) + 1) ≤ 3 * (2 * (n : ℝ)) := hmul
        _ = 3 * ((n : ℝ) / m) * (2 * (m : ℝ)) := by field_simp
    have hstep2 : 3 * ((n : ℝ) / m) ≤ ((n : ℝ) / m) ^ 3 := by
      nlinarith [hratio, sq_nonneg ((n : ℝ) / m)]
    exact hstep1.trans hstep2
  calc ((intervalSetSystem n m).card : ℝ)
      ≤ (Real.exp 1 * ((n + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ^ (2 * m) := h1.trans h2
    _ ≤ (((n : ℝ) / m) ^ 3) ^ (2 * m) :=
        pow_le_pow_left₀ (by positivity) hbase (2 * m)
    _ = ((n : ℝ) / m) ^ (6 * m) := by rw [← pow_mul]; ring_nf

end IntervalSize

/-! ### 2. Worst-Case Partition for `ℐ_{n, 1}` (Section 1 Example) -/

/-- Section 1 example: for `n = 4m` (`m ≥ 1`), the partition taking `+1` on `[0, m) ∪ [3m, 4m)`
and `-1` on `[m, 3m)` is balanced and forces chain-balance at least `m` on `ℐ_{4m, 1}`. -/
theorem intervalSetSystem_worst_case_partition (m : ℕ) (hm : 1 ≤ m) :
    ∃ f : Fin (4 * m) → Bool, IsBalanced f ∧
      ∀ C, IsMaximalChain (intervalSetSystem (4 * m) 1) C →
        ∃ i, m ≤ (partSum f (C i)).natAbs := by
  classical
  let f : Fin (4 * m) → Bool := fun j => decide (j.val < m ∨ 3 * m ≤ j.val)
  refine ⟨f, ?_, ?_⟩
  · rw [isBalanced_iff_card_filter, Fintype.card_fin]
    have hfilt : (Finset.univ.filter fun x : Fin (4 * m) => f x = true) =
        (Finset.univ.filter fun x : Fin (4 * m) => x.val < m) ∪
        (Finset.univ.filter fun x : Fin (4 * m) => 3 * m ≤ x.val) := by
      ext x; simp [f]
    have hdisj : Disjoint
        (Finset.univ.filter fun x : Fin (4 * m) => x.val < m)
        (Finset.univ.filter fun x : Fin (4 * m) => 3 * m ≤ x.val) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hc1 : (Finset.univ.filter fun x : Fin (4 * m) => x.val < m).card = m := by
      have hcm : (Finset.univ : Finset (Fin m)).card = m := by simp
      conv_rhs => rw [← hcm]
      refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        (fun y _ => ⟨⟨y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, rfl⟩)
    have hc2 : (Finset.univ.filter fun x : Fin (4 * m) => 3 * m ≤ x.val).card = m := by
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin m)))
        (fun x hx => ⟨x.val - 3 * m, by have := (Finset.mem_filter.mp hx).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ h => by
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          have hv : x₁.val - 3 * m = x₂.val - 3 * m := congrArg (Fin.val : Fin m → ℕ) h
          exact Fin.ext (by omega))
        (fun y _ => ⟨⟨y.val + 3 * m, by have := y.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)).trans
        (Finset.card_fin m)
    rw [hfilt, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  · intro C hC
    have hcard4 : Fintype.card (Fin (4 * m)) = 4 * m := Fintype.card_fin _
    let mid : Finset (Fin (4 * m)) := Finset.univ.filter fun x => m ≤ x.val ∧ x.val < 3 * m
    have hex : ∃ k : ℕ, ∃ hk : k < Fintype.card (Fin (4 * m)) + 1, mid ⊆ C ⟨k, hk⟩ := by
      refine ⟨4 * m, by omega, ?_⟩
      have hlast := hC.last_eq_univ
      have heq : (⟨4 * m, by omega⟩ : Fin (Fintype.card (Fin (4 * m)) + 1)) =
          Fin.last (Fintype.card (Fin (4 * m))) := by ext; simp
      rw [heq, hlast]
      exact Finset.subset_univ _
    let t := Nat.find hex
    have ht_spec := Nat.find_spec hex
    obtain ⟨ht_lt, hmid_sub⟩ := ht_spec
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      have hC0 : C ⟨t, ht_lt⟩ = ∅ := by
        have heq : (⟨t, ht_lt⟩ : Fin (Fintype.card (Fin (4 * m)) + 1)) = 0 := by ext; simp [ht0]
        rw [heq]; exact hC.zero_eq_empty
      rw [hC0, Finset.subset_empty] at hmid_sub
      have hmem : (⟨m, by omega⟩ : Fin (4 * m)) ∈ mid := by simp [mid]; omega
      rw [hmid_sub] at hmem
      exact Finset.notMem_empty _ hmem
    let ti : Fin (Fintype.card (Fin (4 * m)) + 1) := ⟨t, ht_lt⟩
    let tip : Fin (Fintype.card (Fin (4 * m)) + 1) := ⟨t - 1, by omega⟩
    have hnot_prev : ¬ mid ⊆ C tip := by
      intro hsub
      exact Nat.find_min hex (by omega : t - 1 < t) ⟨by omega, hsub⟩
    have hsub_step : C tip ⊆ C ti := hC.2.2 tip ti (by change t - 1 ≤ t; omega)
    have hcard_diff : (C ti \ C tip).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub_step, hC.2.1 ti, hC.2.1 tip]
      simp [ti, tip]; omega
    obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hcard_diff
    have hx₀_mid : x₀ ∈ mid := by
      by_contra hnot
      apply hnot_prev
      intro y hy
      have hy_ti := hmid_sub hy
      by_cases hy_tip : y ∈ C tip
      · exact hy_tip
      · exfalso
        have hy_diff : y ∈ C ti \ C tip := Finset.mem_sdiff.mpr ⟨hy_ti, hy_tip⟩
        rw [hx₀_eq, Finset.mem_singleton] at hy_diff
        exact hnot (hy_diff ▸ hy)
    have hIt : IsInterval (C ti) := mem_intervalSetSystem_one.mp (hC.1 ti)
    have hIp : IsInterval (C tip) := mem_intervalSetSystem_one.mp (hC.1 tip)
    obtain ⟨a, b, hab⟩ := hIt
    obtain ⟨a', b', hab'⟩ := hIp
    have hmid_mem : ∀ y : Fin (4 * m), m ≤ y.val → y.val < 3 * m → a ≤ y.val ∧ y.val < b :=
      fun y h1 h2 => (hab y).mp (hmid_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩))
    have ha_le : a ≤ m := (hmid_mem ⟨m, by omega⟩ (by simp) (by simp; omega)).1
    have hb_ge : 3 * m ≤ b := by
      have h1 := (hmid_mem ⟨3 * m - 1, by omega⟩ (by simp; omega) (by simp; omega)).2
      dsimp only at h1
      omega
    have hx₀_ti : x₀ ∈ C ti := (Finset.mem_sdiff.mp (by rw [hx₀_eq]; simp)).1
    have hx₀_not_tip : x₀ ∉ C tip := (Finset.mem_sdiff.mp (by rw [hx₀_eq]; simp)).2
    have hCti_bound : (∀ y ∈ C ti, m ≤ y.val) ∨ (∀ y ∈ C ti, y.val < 3 * m) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨y₁, hy₁, hy₁_lt⟩, ⟨y₂, hy₂, hy₂_ge⟩⟩ := hboth
      have hy₁_tip : y₁ ∈ C tip := by
        by_contra hnot
        have : y₁ ∈ C ti \ C tip := Finset.mem_sdiff.mpr ⟨hy₁, hnot⟩
        rw [hx₀_eq, Finset.mem_singleton] at this
        have := (Finset.mem_filter.mp (this ▸ hx₀_mid)).2.1
        omega
      have hy₂_tip : y₂ ∈ C tip := by
        by_contra hnot
        have : y₂ ∈ C ti \ C tip := Finset.mem_sdiff.mpr ⟨hy₂, hnot⟩
        rw [hx₀_eq, Finset.mem_singleton] at this
        have := (Finset.mem_filter.mp (this ▸ hx₀_mid)).2.2
        omega
      have h1' := (hab' y₁).mp hy₁_tip
      have h2' := (hab' y₂).mp hy₂_tip
      have hx₀_bounds := (Finset.mem_filter.mp hx₀_mid).2
      have hx₀_in_tip : x₀ ∈ C tip := (hab' x₀).mpr ⟨by omega, by omega⟩
      exact hx₀_not_tip hx₀_in_tip
    refine ⟨ti, ?_⟩
    have hmid_card : mid.card = 2 * m := by
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (2 * m))))
        (fun x hx => ⟨x.val - m, by have := (Finset.mem_filter.mp hx).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ h => by
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          have hv : x₁.val - m = x₂.val - m := congrArg (Fin.val : Fin (2 * m) → ℕ) h
          exact Fin.ext (by omega))
        (fun y _ => ⟨⟨y.val + m, by have := y.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp; have := y.isLt; omega⟩,
          by ext; simp⟩)).trans (Finset.card_fin _)
    have htrue_le : ((C ti).filter fun x => f x = true).card ≤ m := by
      rcases hCti_bound with hge | hlt
      · have hsub : ((C ti).filter fun x => f x = true) ⊆
            Finset.univ.filter fun x : Fin (4 * m) => 3 * m ≤ x.val := by
          intro x hx
          simp only [mem_filter, mem_univ, true_and, f, decide_eq_true_eq] at hx ⊢
          have := hge x hx.1
          omega
        refine (Finset.card_le_card hsub).trans_eq ?_
        refine (Finset.card_bij (t := (Finset.univ : Finset (Fin m)))
          (fun x hx => ⟨x.val - 3 * m, by have := (Finset.mem_filter.mp hx).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ h => by
            have h1 := (Finset.mem_filter.mp hx₁).2
            have h2 := (Finset.mem_filter.mp hx₂).2
            have hv : x₁.val - 3 * m = x₂.val - 3 * m := congrArg (Fin.val : Fin m → ℕ) h
            exact Fin.ext (by omega))
          (fun y _ => ⟨⟨y.val + 3 * m, by have := y.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by ext; simp⟩)).trans
          (Finset.card_fin m)
      · have hsub : ((C ti).filter fun x => f x = true) ⊆
            Finset.univ.filter fun x : Fin (4 * m) => x.val < m := by
          intro x hx
          simp only [mem_filter, mem_univ, true_and, f, decide_eq_true_eq] at hx ⊢
          have := hlt x hx.1
          omega
        refine (Finset.card_le_card hsub).trans_eq ?_
        have hcm : (Finset.univ : Finset (Fin m)).card = m := by simp
        conv_rhs => rw [← hcm]
        refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ _ x₂ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
          (fun y _ => ⟨⟨y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, rfl⟩)
    have hfalse_ge : 2 * m ≤ ((C ti).filter fun x => f x = false).card := by
      have hsub : mid ⊆ (C ti).filter fun x => f x = false := by
        intro x hx
        rw [Finset.mem_filter]
        refine ⟨hmid_sub hx, ?_⟩
        have hb := (Finset.mem_filter.mp hx).2
        simp [f]; omega
      exact hmid_card ▸ Finset.card_le_card hsub
    have hcard_eq : ((C ti).filter fun x => f x = true).card +
        ((C ti).filter fun x => f x = false).card = (C ti).card := by
      have h := Finset.card_filter_add_card_filter_not (s := C ti) (p := fun x => f x = true)
      have hne : ((C ti).filter fun x => ¬ f x = true) = ((C ti).filter fun x => f x = false) := by
        ext x; simp
      rwa [hne] at h
    have hps := partSum_eq_two_mul_filter_sub_card f (C ti)
    omega

/-! ### 3. Theorem 12: Chain-Balance of `(2⌈lg n⌉)`-Interval Set Systems -/

section Theorem12

/-- Half-open interval `{x : Fin n | a ≤ x.val ∧ x.val < b}`. -/
private def icoFinset (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < b

private theorem isInterval_icoFinset (n a b : ℕ) : IsInterval (icoFinset n a b) :=
  ⟨a, b, fun x => by simp [icoFinset]⟩

private theorem card_icoFinset {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (icoFinset n a b).card = b - a := by
  rw [← Finset.card_fin (b - a)]
  refine Finset.card_bij
    (fun x hx => ⟨x.val - a, by have := (Finset.mem_filter.mp hx).2; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h => by
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      have hv : x₁.val - a = x₂.val - a := congrArg Fin.val h
      exact Fin.ext (by omega))
    (fun y _ => ⟨⟨a + y.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp; omega⟩, by ext; simp⟩)

/-- Discrete IVT for even-valued functions stepping by at most `2`. -/
private theorem exists_zero_of_even_step_two {g : ℕ → ℤ} {q : ℕ}
    (heven : ∀ j ≤ q, Even (g j))
    (hstep : ∀ j < q, |g (j + 1) - g j| ≤ 2)
    (hsign : g 0 * g q ≤ 0) :
    ∃ j ≤ q, g j = 0 := by
  induction q with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    nlinarith [hsign]
  | succ q ih =>
    by_cases h0 : g (q + 1) = 0
    · exact ⟨q + 1, le_rfl, h0⟩
    · by_cases hq : g q = 0
      · exact ⟨q, Nat.le_succ q, hq⟩
      · by_cases hsame : g 0 * g q ≤ 0
        · obtain ⟨j, hj, hgj⟩ := ih (fun k hk => heven k (Nat.le_succ_of_le hk))
            (fun k hk => hstep k (Nat.lt_succ_of_lt hk)) hsame
          exact ⟨j, Nat.le_succ_of_le hj, hgj⟩
        · exfalso
          obtain ⟨a, ha⟩ := heven q (Nat.le_succ q)
          obtain ⟨b, hb⟩ := heven (q + 1) le_rfl
          have hs := hstep q (Nat.lt_succ_self q)
          have hgt : 0 < g 0 * g q := lt_of_not_ge hsame
          have hneg : g q * g (q + 1) < 0 := by
            have hg0_ne : g 0 ≠ 0 := by
              intro h; rw [h, zero_mul] at hgt; exact lt_irrefl 0 hgt
            rcases lt_or_gt_of_ne hg0_ne with h0n | h0p
            · have hqn : g q < 0 := by nlinarith
              have hq1p : 0 ≤ g (q + 1) := by nlinarith
              have hq1p' : 0 < g (q + 1) := lt_of_le_of_ne hq1p (Ne.symm h0)
              nlinarith
            · have hqp : 0 < g q := by nlinarith
              have hq1n : g (q + 1) ≤ 0 := by nlinarith
              have hq1n' : g (q + 1) < 0 := lt_of_le_of_ne hq1n h0
              nlinarith
          have habs : |g (q + 1) - g q| ≥ 4 := by
            rw [ha] at hq hneg ⊢
            rw [hb] at h0 hneg ⊢
            rcases lt_or_gt_of_ne (show a ≠ 0 by omega) with ha' | ha'
            · have hb' : 0 < b := by nlinarith
              rw [abs_of_nonneg (by omega)]; omega
            · have hb' : b < 0 := by nlinarith
              rw [abs_of_nonpos (by omega)]; omega
          omega

/-- Sliding-window lemma: for any even `n = 2m` (`m ≥ 1`) and balanced `f`, letting
`q = 2 * (m / 2)`, there is an interval `[j, j + q)` with `f([j, j + q)) = 0`. -/
private theorem exists_balanced_even_interval {m : ℕ} (_hm : 1 ≤ m) {f : Fin (2 * m) → Bool}
    (hf : IsBalanced f) :
    ∃ j ≤ 2 * m - 2 * (m / 2),
      partSum f (icoFinset (2 * m) j (j + 2 * (m / 2))) = 0 := by
  set q := 2 * (m / 2)
  let g : ℕ → ℤ := fun j => partSum f (icoFinset (2 * m) j (j + q))
  have hge : ∀ j ≤ q, Even (g j) := by
    intro j hj
    have hps := partSum_eq_two_mul_filter_sub_card f (icoFinset (2 * m) j (j + q))
    have hc := card_icoFinset (n := 2 * m) (a := j) (b := j + q) (by omega) (by omega)
    rw [hc, Nat.add_sub_cancel_left] at hps
    refine ⟨((icoFinset (2 * m) j (j + q)).filter fun x => f x = true).card - (m / 2 : ℤ), ?_⟩
    simp only [g]; omega
  have hstep : ∀ j < q, |g (j + 1) - g j| ≤ 2 := by
    intro j hj
    have h1 : icoFinset (2 * m) j (j + q + 1) =
        insert ⟨j, by omega⟩ (icoFinset (2 * m) (j + 1) (j + 1 + q)) := by
      ext x; simp only [icoFinset, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    have h2 : icoFinset (2 * m) j (j + q + 1) =
        insert ⟨j + q, by omega⟩ (icoFinset (2 * m) j (j + q)) := by
      ext x; simp only [icoFinset, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    have hn1 : (⟨j, by omega⟩ : Fin (2 * m)) ∉ icoFinset (2 * m) (j + 1) (j + 1 + q) := by
      simp [icoFinset]
    have hn2 : (⟨j + q, by omega⟩ : Fin (2 * m)) ∉ icoFinset (2 * m) j (j + q) := by
      simp [icoFinset]
    have heq1 := partSum_insert (f := f) hn1
    have heq2 := partSum_insert (f := f) hn2
    rw [← h1, h2] at heq1
    have hdiff : g (j + 1) - g j = signVal (f ⟨j + q, by omega⟩) - signVal (f ⟨j, by omega⟩) := by
      simp only [g]; linarith
    rw [hdiff]
    have ha1 := signVal_abs (f ⟨j + q, by omega⟩)
    have ha2 := signVal_abs (f ⟨j, by omega⟩)
    linarith [abs_sub (signVal (f ⟨j + q, by omega⟩)) (signVal (f ⟨j, by omega⟩))]
  have hsign : g 0 * g q ≤ 0 := by
    have hdisj1 : Disjoint (icoFinset (2 * m) 0 q) (icoFinset (2 * m) q (2 * q)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [icoFinset, mem_filter, mem_univ, true_and] at hx1 hx2
      omega
    have hun1 : icoFinset (2 * m) 0 q ∪ icoFinset (2 * m) q (2 * q) =
        icoFinset (2 * m) 0 (2 * q) := by
      ext x; simp only [mem_union, icoFinset, mem_filter, mem_univ, true_and]; omega
    have hdisj2 : Disjoint (icoFinset (2 * m) 0 (2 * q)) (icoFinset (2 * m) (2 * q) (2 * m)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [icoFinset, mem_filter, mem_univ, true_and] at hx1 hx2
      omega
    have hun2 : icoFinset (2 * m) 0 (2 * q) ∪ icoFinset (2 * m) (2 * q) (2 * m) = Finset.univ := by
      ext x; simp only [mem_union, icoFinset, mem_filter, mem_univ, true_and, iff_true]; omega
    have htot : g 0 + g q + partSum f (icoFinset (2 * m) (2 * q) (2 * m)) = 0 := by
      have h := partSum_union (f := f) hdisj2
      rw [hun2, hf, ← hun1, partSum_union hdisj1] at h
      have hqeq : q + q = 2 * q := by omega
      simp only [g, zero_add, hqeq]
      exact h.symm
    have hrem_card : (icoFinset (2 * m) (2 * q) (2 * m)).card ≤ 2 := by
      rw [card_icoFinset (by omega) le_rfl]; omega
    have hrem_abs : (partSum f (icoFinset (2 * m) (2 * q) (2 * m))).natAbs ≤ 2 :=
      (partSum_abs_le_card f _).trans hrem_card
    obtain ⟨a, ha⟩ := hge 0 (Nat.zero_le q)
    obtain ⟨b, hb⟩ := hge q le_rfl
    have hab : (2 * (a + b)).natAbs ≤ 2 := by
      have : g 0 + g q = 2 * (a + b) := by omega
      have : partSum f (icoFinset (2 * m) (2 * q) (2 * m)) = -(2 * (a + b)) := by omega
      rw [this, Int.natAbs_neg] at hrem_abs
      exact hrem_abs
    have hsum_abs : |a + b| ≤ 1 := by
      rcases abs_cases (a + b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have hab_sign : a * b ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hpos; exact lt_irrefl 0 hpos
      rcases lt_or_gt_of_ne ha0 with han | hap
      · have hbn : b < 0 := by nlinarith
        have : a + b ≤ -2 := by omega
        rw [abs_of_nonpos (by omega)] at hsum_abs; omega
      · have hbp : 0 < b := by nlinarith
        have : 2 ≤ a + b := by omega
        rw [abs_of_nonneg (by omega)] at hsum_abs; omega
    have : g 0 * g q = 4 * (a * b) := by rw [ha, hb]; ring
    nlinarith
  obtain ⟨j, hj, hgj⟩ := exists_zero_of_even_step_two hge hstep hsign
  exact ⟨j, by omega, hgj⟩

/-- Tight inductive bound for Theorem 12: `ℐ_{n, ⌈lg n⌉}` is a `1`-balanced-chain set system for
every even `n`. -/
theorem isBalancedChain_intervalSetSystem_clog :
    ∀ n : ℕ, Even n → IsBalancedChain 1 (intervalSetSystem n (Nat.clog 2 n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro heven
    rw [isBalancedChain_iff]
    intro f hf
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨fun _ => ∅, ⟨fun _ => ?_, fun i => by fin_cases i; simp, fun _ _ _ => Subset.rfl⟩,
        fun i => by fin_cases i; simp⟩
      rw [mem_intervalSetSystem]
      exact ⟨0, Fin.elim0, Nat.zero_le _, fun j => j.elim0, by simp⟩
    · obtain ⟨m, hm_eq⟩ := heven
      have hm1 : 1 ≤ m := by omega
      have hn_eq : n = 2 * m := by omega
      by_cases hm_one : m = 1
      · have hn2 : n = 2 := by omega
        subst hn2
        let C : Fin (Fintype.card (Fin 2) + 1) → Finset (Fin 2) := fun i =>
          match i.val with
          | 0 => ∅
          | 1 => {0}
          | _ => Finset.univ
        refine ⟨C, ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
        · rw [mem_intervalSetSystem]
          have hclog : Nat.clog 2 2 = 1 := by decide
          rw [hclog]
          have hI : IsInterval (C i) := by
            fin_cases i
            · exact isInterval_empty 2
            · refine ⟨0, 1, fun x => ?_⟩; fin_cases x <;> decide
            · exact isInterval_univ 2
          exact ⟨1, fun _ => C i, le_rfl, fun _ => hI, by ext x; simp⟩
        · fin_cases i <;> decide
        · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
        · fin_cases i
          · simp [C]
          · simp [C, partSum_singleton, signVal_natAbs]
          · change (partSum f Finset.univ).natAbs ≤ 1
            rw [hf]; decide
      · have hm2 : 2 ≤ m := by omega
        set q := 2 * (m / 2)
        have hq_even : Even q := ⟨m / 2, by omega⟩
        have hq_ge : 2 ≤ q := by omega
        have hq_lt : q < n := by omega
        have hr_even : Even (n - q) := ⟨m - m / 2, by omega⟩
        have hr_ge : 2 ≤ n - q := by omega
        have hr_lt : n - q < n := by omega
        have hclog_q : Nat.clog 2 q ≤ Nat.clog 2 n := Nat.clog_mono_right 2 (le_of_lt hq_lt)
        have hclog_r : Nat.clog 2 (n - q) + 1 ≤ Nat.clog 2 n := by
          set r := Nat.clog 2 n
          have hr2 : 2 ≤ r := by
            have h1 : Nat.clog 2 4 ≤ Nat.clog 2 n := Nat.clog_mono_right 2 (by omega)
            have h2 : Nat.clog 2 4 = 2 := by decide
            omega
          suffices hpow : n - q ≤ 2 ^ (r - 1) by
            have hle := Nat.clog_le_iff_le_pow (by decide : 1 < 2) |>.mpr hpow
            omega
          by_contra hgt
          push Not at hgt
          have hpow_even : Even (2 ^ (r - 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
          obtain ⟨a, ha⟩ := hr_even
          obtain ⟨b, hb⟩ := hpow_even
          have hstep : 2 ^ (r - 1) + 2 ≤ n - q := by omega
          have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          have hle_n : n ≤ 2 ^ r := Nat.le_pow_clog (by decide) n
          omega
        -- Find a balanced interval `I = [j, j + q)` of `Fin n`.
        let e2m : Fin (2 * m) ≃ Fin n := finCongr hn_eq.symm
        have hf2m : IsBalanced (f ∘ e2m) := (isBalanced_comp_equiv e2m).mpr hf
        obtain ⟨j, hj_le, hj_bal⟩ := exists_balanced_even_interval hm1 hf2m
        let I : Finset (Fin n) := icoFinset n j (j + q)
        have hI_bal : partSum f I = 0 := by
          have hmap : I = (icoFinset (2 * m) j (j + q)).map e2m.toEmbedding := by
            ext x
            simp only [I, icoFinset, mem_filter, mem_univ, true_and, mem_map,
              Equiv.coe_toEmbedding]
            constructor
            · intro hx
              exact ⟨⟨x.val, by omega⟩, hx, by ext; rfl⟩
            · rintro ⟨y, hy, rfl⟩; exact hy
          rw [hmap, partSum_map]
          exact hj_bal
        have hI_card : I.card = q := by
          simpa [I] using card_icoFinset (n := n) (a := j) (b := j + q) (by omega) (by omega)
        -- Order-preserving embedding `Fin q ↪ Fin n` onto `I`.
        let embIn : Fin q ↪ Fin n :=
          ⟨fun x => ⟨j + x.val, by omega⟩, fun x y h => Fin.ext (by
            have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
        have hembIn : ∀ y : Fin q, (embIn y).val = j + y.val := fun _ => rfl
        -- Order-preserving embedding `Fin (n - q) ↪ Fin n` onto `Iᶜ`.
        let embOut : Fin (n - q) ↪ Fin n :=
          ⟨fun x => if h : x.val < j then ⟨x.val, by omega⟩ else ⟨x.val + q, by omega⟩,
            fun x y h => by
              have hv := congrArg Fin.val h
              dsimp only at hv
              split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)⟩
        have hembOut : ∀ y : Fin (n - q),
            (embOut y).val = if y.val < j then y.val else y.val + q := fun y => by
          change (if h : y.val < j then (⟨y.val, by omega⟩ : Fin n)
            else ⟨y.val + q, by omega⟩).val = _
          split_ifs <;> rfl
        have hIn_bal : IsBalanced (fun x : Fin q => f (embIn x)) := by
          rw [isBalanced_iff_partSum_univ]
          have hmap : Finset.univ.map embIn = I := by
            ext x
            simp only [I, icoFinset, mem_map, mem_univ, true_and, mem_filter]
            constructor
            · rintro ⟨y, rfl⟩; rw [hembIn]; omega
            · intro hx; exact ⟨⟨x.val - j, by omega⟩, Fin.ext (by rw [hembIn]; dsimp only; omega)⟩
          exact (partSum_map f embIn Finset.univ).symm.trans (by rw [hmap, hI_bal])
        have hOut_bal : IsBalanced (fun x : Fin (n - q) => f (embOut x)) := by
          rw [isBalanced_iff_partSum_univ]
          have hmap : Finset.univ.map embOut = Iᶜ := by
            ext x
            simp only [I, icoFinset, mem_map, mem_univ, true_and, mem_compl, mem_filter]
            constructor
            · rintro ⟨y, rfl⟩
              rw [hembOut]
              split_ifs <;> omega
            · intro hx
              by_cases hlt : x.val < j
              · exact ⟨⟨x.val, by omega⟩,
                  Fin.ext (by rw [hembOut]; dsimp only; simp only [hlt, ↓reduceIte])⟩
              · have hge : j + q ≤ x.val := by omega
                have hnot : ¬ x.val - q < j := by omega
                exact ⟨⟨x.val - q, by omega⟩,
                  Fin.ext (by rw [hembOut]; dsimp only; simp only [hnot, ↓reduceIte]; omega)⟩
          have hc_bal : partSum f Iᶜ = 0 := by
            rw [partSum_compl_of_isBalanced hf I, hI_bal, neg_zero]
          exact (partSum_map f embOut Finset.univ).symm.trans (by rw [hmap, hc_bal])
        obtain ⟨Cin, hCin, hCin_bal⟩ :=
          isBalancedChain_iff.mp (ih q hq_lt hq_even) _ hIn_bal
        obtain ⟨Cout, hCout, hCout_bal⟩ :=
          isBalancedChain_iff.mp (ih (n - q) hr_lt hr_even) _ hOut_bal
        -- Helper: image of an interval under `embIn` is an interval.
        have himgIn : ∀ J : Finset (Fin q), IsInterval J → IsInterval (J.map embIn) := by
          rintro J ⟨a, b, hab⟩
          refine ⟨j + min a q, j + min b q, fun x => ?_⟩
          simp only [mem_map]
          constructor
          · rintro ⟨y, hy, rfl⟩
            have := (hab y).mp hy; rw [hembIn]; omega
          · intro hx
            refine ⟨⟨x.val - j, by omega⟩, (hab ⟨x.val - j, by omega⟩).mpr
              ⟨by dsimp only; omega, by dsimp only; omega⟩,
              Fin.ext (by rw [hembIn]; dsimp only; omega)⟩
        -- Helper: `I ∪ J.map embOut` is an interval whenever `J` is an interval crossing `j`,
        -- and `J.map embOut` is an interval otherwise.
        have himgOut : ∀ J : Finset (Fin (n - q)), IsInterval J →
            ∃ K : Finset (Fin n), IsInterval K ∧ J.map embOut ⊆ K ∧ K ⊆ I ∪ J.map embOut := by
          rintro J ⟨a, b, hab⟩
          by_cases hemp : b ≤ a
          · refine ⟨∅, isInterval_empty n, ?_, Finset.empty_subset _⟩
            intro x hx
            obtain ⟨y, hy, _⟩ := Finset.mem_map.mp hx
            have := (hab y).mp hy; omega
          · by_cases hL : b ≤ j
            · refine ⟨J.map embOut, ⟨a, b, fun x => ?_⟩, Subset.rfl, Finset.subset_union_right⟩
              simp only [mem_map]
              constructor
              · rintro ⟨y, hy, rfl⟩
                have := (hab y).mp hy
                have hyl : y.val < j := by omega
                rw [hembOut]; simp only [hyl, ↓reduceIte]; exact this
              · intro hx
                have hxl : x.val < j := by omega
                refine ⟨⟨x.val, by omega⟩, (hab ⟨x.val, by omega⟩).mpr hx,
                  Fin.ext (by rw [hembOut]; dsimp only; simp only [hxl, ↓reduceIte])⟩
            · by_cases hR : j ≤ a
              · refine ⟨J.map embOut, ⟨a + q, min b (n - q) + q, fun x => ?_⟩, Subset.rfl,
                    Finset.subset_union_right⟩
                simp only [mem_map]
                constructor
                · rintro ⟨y, hy, rfl⟩
                  have := (hab y).mp hy
                  have hyn : ¬ y.val < j := by omega
                  rw [hembOut]; simp only [hyn, ↓reduceIte]; omega
                · intro hx
                  have hxn : ¬ x.val - q < j := by omega
                  refine ⟨⟨x.val - q, by omega⟩, (hab ⟨x.val - q, by omega⟩).mpr
                    ⟨by dsimp only; omega, by dsimp only; omega⟩,
                    Fin.ext (by rw [hembOut]; dsimp only; simp only [hxn, ↓reduceIte]; omega)⟩
              · -- `a < j < b`: union with `I` bridges the gap into `[a, min b (n - q) + q)`.
                refine ⟨icoFinset n a (min b (n - q) + q), isInterval_icoFinset _ _ _, ?_, ?_⟩
                · intro x hx
                  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
                  have := (hab y).mp hy
                  simp only [icoFinset, mem_filter, mem_univ, true_and]
                  rw [hembOut]; split_ifs <;> omega
                · intro x hx
                  simp only [icoFinset, mem_filter, mem_univ, true_and] at hx
                  rw [Finset.mem_union]
                  by_cases hxj : x.val < j
                  · right
                    rw [Finset.mem_map]
                    exact ⟨⟨x.val, by omega⟩, (hab ⟨x.val, by omega⟩).mpr
                      ⟨by dsimp only; omega, by dsimp only; omega⟩,
                      Fin.ext (by rw [hembOut]; dsimp only; simp only [hxj, ↓reduceIte])⟩
                  · by_cases hxi : x.val < j + q
                    · left; simp [I, icoFinset]; omega
                    · right
                      rw [Finset.mem_map]
                      have hnot : ¬ x.val - q < j := by omega
                      exact ⟨⟨x.val - q, by omega⟩, (hab ⟨x.val - q, by omega⟩).mpr
                        ⟨by dsimp only; omega, by dsimp only; omega⟩,
                        Fin.ext (by rw [hembOut]; dsimp only; simp only [hnot, ↓reduceIte]; omega)⟩
        -- Assemble the maximal chain `C` on `Fin n`.
        let C : Fin (Fintype.card (Fin n) + 1) → Finset (Fin n) := fun i =>
          if hi : i.val ≤ q then
            (Cin ⟨i.val, by simp; omega⟩).map embIn
          else
            I ∪ (Cout ⟨i.val - q, by have := i.isLt; simp at this ⊢; omega⟩).map embOut
        have hdisj_I_out : ∀ S : Finset (Fin (n - q)), Disjoint I (S.map embOut) := by
          intro S
          rw [Finset.disjoint_left]
          intro x hxI hxS
          obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxS
          simp only [I, icoFinset, mem_filter, mem_univ, true_and] at hxI
          rw [hembOut] at hxI
          split_ifs at hxI <;> omega
        refine ⟨C, ⟨fun i => ?_, fun i => ?_, fun i₁ i₂ hle => ?_⟩, fun i => ?_⟩
        · -- Membership in `intervalSetSystem n (Nat.clog 2 n)`.
          by_cases hi : i.val ≤ q
          · simp only [C, hi, ↓reduceDIte]
            have hmem := mem_intervalSetSystem.mp (hCin.1 ⟨i.val, by simp; omega⟩)
            obtain ⟨l, J, hl, hJ, hEq⟩ := hmem
            rw [mem_intervalSetSystem]
            refine ⟨l, fun t => (J t).map embIn, hl.trans hclog_q,
              fun t => himgIn (J t) (hJ t), ?_⟩
            rw [hEq]
            ext x
            simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨y, ⟨t, hyt⟩, rfl⟩; exact ⟨t, y, hyt, rfl⟩
            · rintro ⟨t, y, hyt, rfl⟩; exact ⟨y, ⟨t, hyt⟩, rfl⟩
          · simp only [C, hi, ↓reduceDIte]
            have hmem := mem_intervalSetSystem.mp
              (hCout.1 ⟨i.val - q, by have := i.isLt; simp at this ⊢; omega⟩)
            obtain ⟨l, J, hl, hJ, hEq⟩ := hmem
            choose K hK_int hJ_sub hK_sub using fun t => himgOut (J t) (hJ t)
            rw [mem_intervalSetSystem]
            refine ⟨l + 1, Fin.cons I K, by omega,
              Fin.cases (isInterval_icoFinset n j (j + q)) hK_int, ?_⟩
            ext x
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, hEq,
              Finset.mem_map]
            constructor
            · rintro (hxI | ⟨y, ⟨t, hyt⟩, rfl⟩)
              · exact ⟨0, by simpa using hxI⟩
              · exact ⟨t.succ, by simpa using hJ_sub t (Finset.mem_map.mpr ⟨y, hyt, rfl⟩)⟩
            · rintro ⟨t, hxt⟩
              refine Fin.cases ?_ ?_ t hxt
              · intro hx0; left; simpa using hx0
              · intro t' hxt'
                have h := hK_sub t' (by simpa using hxt')
                rw [Finset.mem_union] at h
                rcases h with hxI | hxJ
                · exact Or.inl hxI
                · obtain ⟨y, hyt', rfl⟩ := Finset.mem_map.mp hxJ
                  exact Or.inr ⟨y, ⟨t', hyt'⟩, rfl⟩
        · -- Cardinality `(C i).card = i.val`.
          by_cases hi : i.val ≤ q
          · simp only [C, hi, ↓reduceDIte, Finset.card_map]
            exact hCin.2.1 ⟨i.val, by simp; omega⟩
          · simp only [C, hi, ↓reduceDIte]
            rw [Finset.card_union_of_disjoint (hdisj_I_out _), Finset.card_map, hI_card,
              hCout.2.1 ⟨i.val - q, by have := i.isLt; simp at this ⊢; omega⟩]
            simp; omega
        · -- Monotonicity `C i₁ ⊆ C i₂`.
          by_cases h1 : i₁.val ≤ q
          · by_cases h2 : i₂.val ≤ q
            · simp only [C, h1, h2, ↓reduceDIte]
              exact Finset.map_subset_map.mpr (hCin.2.2 _ _ (by change i₁.val ≤ i₂.val; exact hle))
            · simp only [C, h1, h2, ↓reduceDIte]
              have hsubI : (Cin ⟨i₁.val, by simp; omega⟩).map embIn ⊆ I := by
                intro x hx
                obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
                simp only [I, icoFinset, mem_filter, mem_univ, true_and]
                rw [hembIn]; omega
              exact hsubI.trans Finset.subset_union_left
          · have h2 : ¬ i₂.val ≤ q := by have : i₁.val ≤ i₂.val := hle; omega
            simp only [C, h1, h2, ↓reduceDIte]
            exact Finset.union_subset_union_right
              (Finset.map_subset_map.mpr (hCout.2.2 _ _
                (by change i₁.val - q ≤ i₂.val - q; omega)))
        · -- Discrepancy `|(partSum f (C i))| ≤ 1`.
          by_cases hi : i.val ≤ q
          · simp only [C, hi, ↓reduceDIte]
            rw [partSum_map f embIn _]
            exact hCin_bal ⟨i.val, by simp; omega⟩
          · simp only [C, hi, ↓reduceDIte]
            rw [partSum_union (hdisj_I_out _), hI_bal, zero_add]
            rw [partSum_map f embOut _]
            exact hCout_bal ⟨i.val - q, by have := i.isLt; simp at this ⊢; omega⟩

/-- **Theorem 12**: For every even `n ≥ 2`, the chain-balance of the `(2⌈lg n⌉)`-interval set
system `ℐ_{n, 2⌈lg n⌉}` is equal to `1`. -/
theorem theorem12_interval_chainBalance {n : ℕ} (heven : Even n) (hn : 2 ≤ n) :
    chainBalance (intervalSetSystem n (2 * Nat.clog 2 n)) = 1 := by
  have hsub : intervalSetSystem n (Nat.clog 2 n) ⊆ intervalSetSystem n (2 * Nat.clog 2 n) := by
    intro S hS
    rw [mem_intervalSetSystem] at hS ⊢
    obtain ⟨l, I, hl, hI, hEq⟩ := hS
    exact ⟨l, I, by omega, hI, hEq⟩
  have hle : chainBalance (intervalSetSystem n (2 * Nat.clog 2 n)) ≤ 1 := by
    have hbc : IsBalancedChain 1 (intervalSetSystem n (2 * Nat.clog 2 n)) := by
      rw [isBalancedChain_iff]
      intro f hf
      exact (isBalancedChain_iff.mp (isBalancedChain_intervalSetSystem_clog n heven) f hf).mono_set
        hsub
    exact hbc
  refine le_antisymm hle ?_
  obtain ⟨f, hf⟩ := balancedPartitions_nonempty_of_even (X := Fin n) (by simpa using heven)
  have hf_bal : IsBalanced f := mem_balancedPartitions.mp hf
  refine le_trans ?_ (le_chainBalance hf_bal)
  by_contra hlt
  push Not at hlt
  have h0 : chainBalanceAt (intervalSetSystem n (2 * Nat.clog 2 n)) f ≤ ((0 : ℕ) : ℕ∞) := by
    exact Order.le_of_lt_succ hlt
  obtain ⟨C, hC, hC0⟩ := chainBalanceAt_le_iff.mp h0
  have h1 : (C ⟨1, by simp; omega⟩).card = 1 := hC.2.1 ⟨1, by simp; omega⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
  have hbal1 := hC0 ⟨1, by simp; omega⟩
  rw [hx, partSum_singleton, signVal_natAbs] at hbal1
  omega

end Theorem12

/-! ### 5. Lemma 14 (Lemma 6): Worst-Case to Average-Case Reduction -/

section Lemma14

private theorem card_perm_comp_eq_const {X : Type*} [Fintype X] [DecidableEq X]
    {f₀ g : X → Bool} (hf₀ : IsBalanced f₀) (hg : IsBalanced g) :
    (Finset.univ.filter fun π : Equiv.Perm X => f₀ ∘ π = g).card =
      (Finset.univ.filter fun π : Equiv.Perm X => f₀ ∘ π = f₀).card := by
  have hct : (Finset.univ.filter fun x : X => f₀ x = true).card =
      (Finset.univ.filter fun x : X => g x = true).card := by
    have h1 := (isBalanced_iff_card_filter f₀).mp hf₀
    have h2 := (isBalanced_iff_card_filter g).mp hg
    omega
  have hcf : (Finset.univ.filter fun x : X => f₀ x = false).card =
      (Finset.univ.filter fun x : X => g x = false).card := by
    have h1 := (isBalanced_iff_card_false f₀).mp hf₀
    have h2 := (isBalanced_iff_card_false g).mp hg
    omega
  have eT : {x : X // f₀ x = true} ≃ {x : X // g x = true} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using hct)
  have eF : {x : X // f₀ x = false} ≃ {x : X // g x = false} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using hcf)
  let σ : Equiv.Perm X :=
    { toFun := fun x => if h : g x = true then (eT.symm ⟨x, h⟩).1
        else (eF.symm ⟨x, Bool.eq_false_iff.mpr h⟩).1
      invFun := fun y => if h : f₀ y = true then (eT ⟨y, h⟩).1
        else (eF ⟨y, Bool.eq_false_iff.mpr h⟩).1
      left_inv := fun x => by
        dsimp only
        split_ifs with h1 h2 h3
        · exact congrArg Subtype.val (eT.apply_symm_apply ⟨x, h1⟩)
        · exact absurd (eT.symm ⟨x, h1⟩).2 h2
        · have hnt : f₀ (eF.symm ⟨x, Bool.eq_false_iff.mpr h1⟩).1 = false :=
            (eF.symm ⟨x, Bool.eq_false_iff.mpr h1⟩).2
          rw [hnt] at h3; exact Bool.noConfusion h3
        · exact congrArg Subtype.val (eF.apply_symm_apply ⟨x, Bool.eq_false_iff.mpr h1⟩)
      right_inv := fun y => by
        dsimp only
        split_ifs with h1 h2 h3
        · exact congrArg Subtype.val (eT.symm_apply_apply ⟨y, h1⟩)
        · exact absurd (eT ⟨y, h1⟩).2 h2
        · have hnt : g (eF ⟨y, Bool.eq_false_iff.mpr h1⟩).1 = false :=
            (eF ⟨y, Bool.eq_false_iff.mpr h1⟩).2
          rw [hnt] at h3; exact Bool.noConfusion h3
        · exact congrArg Subtype.val (eF.symm_apply_apply ⟨y, Bool.eq_false_iff.mpr h1⟩) }
  have hσ : f₀ ∘ σ = g := by
    funext x
    simp only [Function.comp_apply, σ, Equiv.coe_fn_mk]
    split_ifs with h
    · rw [(eT.symm ⟨x, h⟩).2, h]
    · have hf : g x = false := Bool.eq_false_iff.mpr h
      rw [(eF.symm ⟨x, hf⟩).2, hf]
  refine Finset.card_bij (fun π _ => π * σ.symm) (fun π hπ => ?_)
    (fun π₁ _ π₂ _ h => mul_right_cancel h) (fun τ hτ => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    funext x
    have h1 := congrFun hπ (σ.symm x)
    have h2 := congrFun hσ (σ.symm x)
    simp only [Function.comp_apply, Equiv.Perm.mul_apply] at h1 h2 ⊢
    rw [h1, ← h2, Equiv.apply_symm_apply]
  · simp only [mem_filter, mem_univ, true_and] at hτ
    refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_right τ σ⟩
    funext x
    have h1 := congrFun hτ (σ x)
    have h2 := congrFun hσ x
    simp only [Function.comp_apply, Equiv.Perm.mul_apply] at h1 h2 ⊢
    rw [h1, h2]

/-- **Lemma 14 (Lemma 6, worst-case to average-case reduction)**: if `𝒳` is a
`(p, l)`-balanced-chain set system over `X` (`|X| = n` even, `p > 0`), then there is an
`l`-balanced-chain set system `𝒴` over `X` of size at most `(1 + n ln 2) · |𝒳| / p`. -/
theorem lemma14_worst_case_to_avg_case {X : Type*} [Fintype X] [DecidableEq X]
    (heven : Even (Fintype.card X)) {l : ℕ} {p : ℝ} (hp : 0 < p)
    {𝒳 : Finset (Finset X)} (h𝒳 : IsAvgBalancedChain p (l : ℝ) 𝒳) :
    ∃ 𝒴 : Finset (Finset X), IsBalancedChain l 𝒴 ∧
      (𝒴.card : ℝ) ≤ (1 + (Fintype.card X : ℝ) * Real.log 2) * (𝒳.card : ℝ) / p := by
  classical
  let W := balancedPartitions X
  have hW : W.Nonempty := balancedPartitions_nonempty_of_even heven
  let hit : Equiv.Perm X → (X → Bool) → Prop := fun π f => HasBalancedChain 𝒳 (f ∘ π) l
  have hdeg : ∀ f ∈ W, p * (Fintype.card (Equiv.Perm X) : ℝ) ≤
      ((Finset.univ.filter fun π : Equiv.Perm X => hit π f).card : ℝ) := by
    intro f hf
    have hf_bal : IsBalanced f := mem_balancedPartitions.mp hf
    let goodW := W.filter fun g => HasBalancedChain 𝒳 g l
    have hfiber : ∀ g ∈ W,
        (Finset.univ.filter fun π : Equiv.Perm X => f ∘ π = g).card =
        (Finset.univ.filter fun π : Equiv.Perm X => f ∘ π = f).card :=
      fun g hg => card_perm_comp_eq_const hf_bal (mem_balancedPartitions.mp hg)
    set c₀ := (Finset.univ.filter fun π : Equiv.Perm X => f ∘ π = f).card
    have htot : Fintype.card (Equiv.Perm X) = W.card * c₀ := by
      have hpart : (Finset.univ : Finset (Equiv.Perm X)) =
          W.biUnion fun g => Finset.univ.filter fun π : Equiv.Perm X => f ∘ π = g := by
        ext π
        simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
        exact ⟨f ∘ π, mem_balancedPartitions.mpr ((isBalanced_comp_equiv π).mpr hf_bal), rfl⟩
      rw [← Finset.card_univ, hpart, Finset.card_biUnion]
      · rw [Finset.sum_congr rfl fun g hg => hfiber g hg, Finset.sum_const, smul_eq_mul]
      · intro g₁ _ g₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro π h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hgood_perm : (Finset.univ.filter fun π : Equiv.Perm X => hit π f).card =
        goodW.card * c₀ := by
      have hpart : (Finset.univ.filter fun π : Equiv.Perm X => hit π f) =
          goodW.biUnion fun g => Finset.univ.filter fun π : Equiv.Perm X => f ∘ π = g := by
        ext π
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, goodW, hit]
        constructor
        · intro h
          exact ⟨f ∘ π, ⟨mem_balancedPartitions.mpr ((isBalanced_comp_equiv π).mpr hf_bal), h⟩, rfl⟩
        · rintro ⟨g, ⟨_, hg⟩, hEq⟩
          rwa [hEq]
      rw [hpart, Finset.card_biUnion]
      · rw [Finset.sum_congr rfl fun g hg => hfiber g (Finset.mem_filter.mp hg).1,
          Finset.sum_const, smul_eq_mul]
      · intro g₁ _ g₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro π h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hp_prob : p * (W.card : ℝ) ≤ (goodW.card : ℝ) := by
      have havg : p ≤ balancedProb X (fun g => HasBalancedChain 𝒳 g l) := by
        refine h𝒳.trans (balancedProb_mono fun g _ hg => ?_)
        exact hasBalancedChainReal_natCast_iff.mp hg
      rw [balancedProb_eq_div] at havg
      have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
      have hgood_eq : (balancedPartitions X).filter (fun g => HasBalancedChain 𝒳 g l) = goodW := rfl
      rw [hgood_eq] at havg
      exact (le_div_iff₀ hWpos).mp havg
    rw [htot, hgood_perm, Nat.cast_mul, Nat.cast_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) c₀]
  obtain ⟨G, hGcov, hGcard⟩ :=
    Cslib.exists_cover_card_le_of_mul_le_card_hit hW hit hp hdeg
  let 𝒴 : Finset (Finset X) := G.biUnion fun π => 𝒳.image fun S => S.map π.toEmbedding
  refine ⟨𝒴, ?_, ?_⟩
  · rw [isBalancedChain_iff]
    intro f hf
    obtain ⟨π, hπG, C, hC, hCbal⟩ := hGcov f (mem_balancedPartitions.mpr hf)
    refine ⟨fun i => (C i).map π.toEmbedding, ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩,
      fun i => ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨π, hπG, Finset.mem_image.mpr ⟨C i, hC.1 i, rfl⟩⟩
    · rw [Finset.card_map]; exact hC.2.1 i
    · exact Finset.map_subset_map.mpr (hC.2.2 i j hij)
    · have hps : partSum f ((C i).map π.toEmbedding) = partSum (f ∘ π) (C i) :=
        partSum_map f π.toEmbedding (C i)
      rw [hps]; exact hCbal i
  · have hW_le : (W.card : ℝ) ≤ (2 : ℝ) ^ Fintype.card X := by
      have h1 : W.card ≤ Fintype.card (X → Bool) := Finset.card_le_univ W
      have h2 : Fintype.card (X → Bool) = 2 ^ Fintype.card X := by simp
      exact_mod_cast h1.trans_eq h2
    have hlog : Real.log (W.card : ℝ) ≤ (Fintype.card X : ℝ) * Real.log 2 := by
      have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
      calc Real.log (W.card : ℝ) ≤ Real.log ((2 : ℝ) ^ Fintype.card X) :=
            Real.log_le_log hWpos hW_le
        _ = (Fintype.card X : ℝ) * Real.log 2 := Real.log_pow 2 _
    have h𝒴_card : (𝒴.card : ℝ) ≤ (G.card : ℝ) * (𝒳.card : ℝ) := by
      have hnat : 𝒴.card ≤ G.card * 𝒳.card := by
        calc 𝒴.card ≤ ∑ π ∈ G, (𝒳.image fun S => S.map π.toEmbedding).card := Finset.card_biUnion_le
          _ ≤ ∑ _π ∈ G, 𝒳.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = G.card * 𝒳.card := by rw [Finset.sum_const, smul_eq_mul]
      exact_mod_cast hnat
    calc (𝒴.card : ℝ) ≤ (G.card : ℝ) * (𝒳.card : ℝ) := h𝒴_card
      _ ≤ ((1 + Real.log (W.card : ℝ)) / p) * (𝒳.card : ℝ) :=
          mul_le_mul_of_nonneg_right hGcard (Nat.cast_nonneg _)
      _ ≤ ((1 + (Fintype.card X : ℝ) * Real.log 2) / p) * (𝒳.card : ℝ) := by
          gcongr
      _ = (1 + (Fintype.card X : ℝ) * Real.log 2) * (𝒳.card : ℝ) / p := by ring

end Lemma14

/-! ### 6. Lemma 15: Converting `l`-Balancedness to `1`-Balancedness -/

section Lemma15

/-- **Lemma 15**: Any `l`-balanced-chain set system `𝒳` over an even-sized `X` can be converted
into a `1`-balanced-chain set system `𝒴` over `X` of size at most
`|𝒳| · ∑_{j ≤ l} C(|X|, j)`. -/
theorem lemma15_reduce_balance_to_one {X : Type*} [Fintype X]
    (heven : Even (Fintype.card X)) {l : ℕ} {𝒳 : Finset (Finset X)}
    (h𝒳 : IsBalancedChain l 𝒳) :
    ∃ 𝒴 : Finset (Finset X), IsBalancedChain 1 𝒴 ∧
      𝒴.card ≤ 𝒳.card * ∑ j ∈ Finset.range (l + 1), (Fintype.card X).choose j := by
  classical
  let 𝒴 : Finset (Finset X) :=
    𝒳.biUnion fun S => (S.powerset.filter fun T => T.card ≤ l).image fun T => S \ T
  refine ⟨𝒴, ?_, ?_⟩
  · rw [isBalancedChain_iff]
    intro f hf
    obtain ⟨C, hC, hCbal⟩ := isBalancedChain_iff.mp h𝒳 f hf
    let n := Fintype.card X
    obtain ⟨m, hm_eq⟩ := heven
    have hn_eq : n = 2 * m := by omega
    -- Count `+1` and `-1` elements in `C i`.
    let cp (i : Fin (n + 1)) : Finset X := (C i).filter fun x => f x = true
    let cm (i : Fin (n + 1)) : Finset X := (C i).filter fun x => f x = false
    have hcp_cm_card : ∀ i, (cp i).card + (cm i).card = i.val := by
      intro i
      have h := Finset.card_filter_add_card_filter_not (s := C i) (p := fun x => f x = true)
      have hne : ((C i).filter fun x => ¬ f x = true) = cm i := by ext x; simp [cm]
      rw [hne, hC.2.1 i] at h
      exact h
    have hcp_cm_diff : ∀ i, ((cp i).card : ℤ) - ((cm i).card : ℤ) = partSum f (C i) := by
      intro i
      have hps := partSum_eq_two_mul_filter_sub_card f (C i)
      have hc := hcp_cm_card i
      have hci := hC.2.1 i
      simp only [cp, cm] at hc ⊢
      omega
    have hcp_mono : Monotone cp := fun i j hij =>
      Finset.filter_subset_filter _ (hC.2.2 i j hij)
    have hcm_mono : Monotone cm := fun i j hij =>
      Finset.filter_subset_filter _ (hC.2.2 i j hij)
    have hcp_step : ∀ i : Fin n, (cp i.succ).card ≤ (cp i.castSucc).card + 1 := by
      intro i
      have hsubm := hcm_mono (show i.castSucc ≤ i.succ from Nat.le_succ i.val)
      have h1 := hcp_cm_card i.castSucc
      have h2 := hcp_cm_card i.succ
      have h3 := Finset.card_le_card hsubm
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    have hcm_step : ∀ i : Fin n, (cm i.succ).card ≤ (cm i.castSucc).card + 1 := by
      intro i
      have hsub := hcp_mono (show i.castSucc ≤ i.succ from Nat.le_succ i.val)
      have h1 := hcp_cm_card i.castSucc
      have h2 := hcp_cm_card i.succ
      have h3 := Finset.card_le_card hsub
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    have hcp_last : (cp (Fin.last n)).card = m := by
      have h := (isBalanced_iff_card_filter f).mp hf
      have hlast : C (Fin.last n) = Finset.univ := hC.last_eq_univ
      simp only [cp, hlast]; omega
    have hcm_last : (cm (Fin.last n)).card = m := by
      have h := (isBalanced_iff_card_false f).mp hf
      have hlast : C (Fin.last n) = Finset.univ := hC.last_eq_univ
      simp only [cm, hlast]; omega
    -- First time `cp` reaches `r`, and first time `cm` reaches `r`.
    have hex_p : ∀ r ≤ m, ∃ k : ℕ, ∃ hk : k < n + 1, r ≤ (cp ⟨k, hk⟩).card :=
      fun r hr => ⟨n, Nat.lt_succ_self n, by
        have : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
        rw [this, hcp_last]; exact hr⟩
    have hex_m : ∀ r ≤ m, ∃ k : ℕ, ∃ hk : k < n + 1, r ≤ (cm ⟨k, hk⟩).card :=
      fun r hr => ⟨n, Nat.lt_succ_self n, by
        have : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
        rw [this, hcm_last]; exact hr⟩
    let tp (r : ℕ) (hr : r ≤ m) : Fin (n + 1) :=
      ⟨Nat.find (hex_p r hr), (Nat.find_spec (hex_p r hr)).1⟩
    let tm (r : ℕ) (hr : r ≤ m) : Fin (n + 1) :=
      ⟨Nat.find (hex_m r hr), (Nat.find_spec (hex_m r hr)).1⟩
    have htp_card : ∀ r (hr : r ≤ m), (cp (tp r hr)).card = r := by
      intro r hr
      have hge : r ≤ (cp (tp r hr)).card := (Nat.find_spec (hex_p r hr)).2
      by_cases hr0 : r = 0
      · subst hr0
        have h0 : Nat.find (hex_p 0 hr) = 0 :=
          Nat.eq_zero_of_le_zero (Nat.find_min' (hex_p 0 hr) ⟨Nat.zero_lt_succ n, Nat.zero_le _⟩)
        have hC0 : C (tp 0 hr) = ∅ := by
          have : tp 0 hr = 0 := Fin.ext h0
          rw [this]; exact hC.zero_eq_empty
        simp [cp, hC0]
      · have hpos : 0 < (tp r hr).val := by
          by_contra h0
          have hC0 : C (tp r hr) = ∅ := by
            have : tp r hr = 0 := Fin.ext (by change (tp r hr).val = 0; omega)
            rw [this]; exact hC.zero_eq_empty
          simp [cp, hC0] at hge; omega
        let prev : Fin n := ⟨(tp r hr).val - 1, by have := (tp r hr).isLt; omega⟩
        have hprev_lt : (cp prev.castSucc).card < r := by
          by_contra hge'
          push Not at hge'
          have hlt_find : prev.val < Nat.find (hex_p r hr) := by
            have : (tp r hr).val = Nat.find (hex_p r hr) := rfl
            simp only [prev]; omega
          exact Nat.find_min (hex_p r hr) hlt_find ⟨by have := prev.isLt; omega, hge'⟩
        have hstep := hcp_step prev
        have hsucc_eq : prev.succ = tp r hr := Fin.ext (by simp [prev]; omega)
        rw [hsucc_eq] at hstep
        omega
    have htm_card : ∀ r (hr : r ≤ m), (cm (tm r hr)).card = r := by
      intro r hr
      have hge : r ≤ (cm (tm r hr)).card := (Nat.find_spec (hex_m r hr)).2
      by_cases hr0 : r = 0
      · subst hr0
        have h0 : Nat.find (hex_m 0 hr) = 0 :=
          Nat.eq_zero_of_le_zero (Nat.find_min' (hex_m 0 hr) ⟨Nat.zero_lt_succ n, Nat.zero_le _⟩)
        have hC0 : C (tm 0 hr) = ∅ := by
          have : tm 0 hr = 0 := Fin.ext h0
          rw [this]; exact hC.zero_eq_empty
        simp [cm, hC0]
      · have hpos : 0 < (tm r hr).val := by
          by_contra h0
          have hC0 : C (tm r hr) = ∅ := by
            have : tm r hr = 0 := Fin.ext (by change (tm r hr).val = 0; omega)
            rw [this]; exact hC.zero_eq_empty
          simp [cm, hC0] at hge; omega
        let prev : Fin n := ⟨(tm r hr).val - 1, by have := (tm r hr).isLt; omega⟩
        have hprev_lt : (cm prev.castSucc).card < r := by
          by_contra hge'
          push Not at hge'
          have hlt_find : prev.val < Nat.find (hex_m r hr) := by
            have : (tm r hr).val = Nat.find (hex_m r hr) := rfl
            simp only [prev]; omega
          exact Nat.find_min (hex_m r hr) hlt_find ⟨by have := prev.isLt; omega, hge'⟩
        have hstep := hcm_step prev
        have hsucc_eq : prev.succ = tm r hr := Fin.ext (by simp [prev]; omega)
        rw [hsucc_eq] at hstep
        omega
    have htp_mono : ∀ r₁ r₂ (h1 : r₁ ≤ m) (h2 : r₂ ≤ m), r₁ ≤ r₂ → tp r₁ h1 ≤ tp r₂ h2 := by
      intro r₁ r₂ h1 h2 hle
      exact Nat.find_min' (hex_p r₁ h1) ⟨(tp r₂ h2).isLt, hle.trans (htp_card r₂ h2).ge⟩
    have htm_mono : ∀ r₁ r₂ (h1 : r₁ ≤ m) (h2 : r₂ ≤ m), r₁ ≤ r₂ → tm r₁ h1 ≤ tm r₂ h2 := by
      intro r₁ r₂ h1 h2 hle
      exact Nat.find_min' (hex_m r₁ h1) ⟨(tm r₂ h2).isLt, hle.trans (htm_card r₂ h2).ge⟩
    -- Define the 1-balanced chain `D`:
    let P (r : ℕ) (hr : r ≤ m) : Finset X := cp (tp r hr)
    let M (r : ℕ) (hr : r ≤ m) : Finset X := cm (tm r hr)
    let D : Fin (n + 1) → Finset X := fun i =>
      if h : Even i.val then
        P (i.val / 2) (by have := i.isLt; omega) ∪ M (i.val / 2) (by have := i.isLt; omega)
      else
        have hodd : i.val / 2 + 1 ≤ m := by
          obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp h
          have := i.isLt; omega
        if tp (i.val / 2 + 1) hodd ≤ tm (i.val / 2 + 1) hodd then
          P (i.val / 2 + 1) hodd ∪ M (i.val / 2) (by omega)
        else
          P (i.val / 2) (by omega) ∪ M (i.val / 2 + 1) hodd
    have hPM_disj : ∀ r₁ r₂ h1 h2, Disjoint (P r₁ h1) (M r₂ h2) := by
      intro r₁ r₂ h1 h2
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1' := (Finset.mem_filter.mp hx1).2
      have h2' := (Finset.mem_filter.mp hx2).2
      rw [h1'] at h2'; exact Bool.noConfusion h2'
    have htp_ne_tm : ∀ a b (ha : a ≤ m) (hb : b ≤ m), 1 ≤ a → 1 ≤ b → tp a ha ≠ tm b hb := by
      intro a b ha hb ha1 hb1 heq
      set k := tp a ha
      have hk_pos : 0 < k.val := by
        by_contra h0
        have hC0 : C k = ∅ := by
          have : k = 0 := Fin.ext (by change k.val = 0; omega)
          rw [this]; exact hC.zero_eq_empty
        have hc := htp_card a ha
        simp only [k, cp, hC0, Finset.filter_empty, Finset.card_empty] at hc
        omega
      let prev : Fin n := ⟨k.val - 1, by have := k.isLt; omega⟩
      have hp_lt : (cp prev.castSucc).card < a := by
        by_contra hge
        push Not at hge
        have hlt_find : prev.val < Nat.find (hex_p a ha) := by
          have : k.val = Nat.find (hex_p a ha) := rfl
          simp only [prev]; omega
        exact Nat.find_min (hex_p a ha) hlt_find ⟨by have := prev.isLt; omega, hge⟩
      have hm_lt : (cm prev.castSucc).card < b := by
        by_contra hge
        push Not at hge
        have htm_eq : Nat.find (hex_m b hb) = k.val := by
          simpa [k, tm] using (congrArg Fin.val heq).symm
        have hlt_find : prev.val < Nat.find (hex_m b hb) := by
          rw [htm_eq]; simp only [prev]; omega
        exact Nat.find_min (hex_m b hb) hlt_find ⟨by have := prev.isLt; omega, hge⟩
      have h1 := hcp_cm_card prev.castSucc
      have h2 := hcp_cm_card k
      have h3 : (cp k).card = a := htp_card a ha
      have h4 : (cm k).card = b := by rw [show k = tm b hb from heq]; exact htm_card b hb
      have hprev_val : prev.castSucc.val = k.val - 1 := by simp [prev]
      omega
    have hmem_of_sdiff : ∀ (A : Finset X) (k : Fin (n + 1)),
        A ⊆ C k → (C k \ A).card ≤ l → A ∈ 𝒴 := by
      intro A k hsub hcard
      rw [Finset.mem_biUnion]
      refine ⟨C k, hC.1 k, Finset.mem_image.mpr ⟨C k \ A, ?_, Finset.sdiff_sdiff_eq_self hsub⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, hcard⟩
    have hPM_card : ∀ a b (ha : a ≤ m) (hb : b ≤ m), (P a ha ∪ M b hb).card = a + b := by
      intro a b ha hb
      rw [Finset.card_union_of_disjoint (hPM_disj a b ha hb)]
      change (cp (tp a ha)).card + (cm (tm b hb)).card = a + b
      rw [htp_card a ha, htm_card b hb]
    have hPM_partSum : ∀ a b (ha : a ≤ m) (hb : b ≤ m),
        partSum f (P a ha ∪ M b hb) = (a : ℤ) - (b : ℤ) := by
      intro a b ha hb
      rw [partSum_union (hPM_disj a b ha hb)]
      have hP : partSum f (P a ha) = (a : ℤ) := by
        rw [partSum_eq_sum]
        have h1 : ∀ x ∈ P a ha, signVal (f x) = 1 := fun x hx => by
          rw [(Finset.mem_filter.mp hx).2]; rfl
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        change ((cp (tp a ha)).card : ℤ) = (a : ℤ)
        rw [htp_card a ha]
      have hM : partSum f (M b hb) = -(b : ℤ) := by
        rw [partSum_eq_sum]
        have h1 : ∀ x ∈ M b hb, signVal (f x) = -1 := fun x hx => by
          rw [(Finset.mem_filter.mp hx).2]; rfl
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        change ((cm (tm b hb)).card : ℤ) * (-1) = -(b : ℤ)
        rw [htm_card b hb]; ring
      rw [hP, hM]; ring
    have hPM_sdiff : ∀ a b (ha : a ≤ m) (hb : b ≤ m) (k : Fin (n + 1)),
        tp a ha ≤ k → tm b hb ≤ k →
        P a ha ∪ M b hb ⊆ C k ∧
        (C k \ (P a ha ∪ M b hb)).card = ((cp k).card - a) + ((cm k).card - b) := by
      intro a b ha hb k hpk hmk
      have hsub : P a ha ∪ M b hb ⊆ C k := Finset.union_subset
        ((Finset.filter_subset _ _).trans (hC.2.2 _ _ hpk))
        ((Finset.filter_subset _ _).trans (hC.2.2 _ _ hmk))
      have hle_a : a ≤ (cp k).card := (htp_card a ha) ▸ Finset.card_le_card (hcp_mono hpk)
      have hle_b : b ≤ (cm k).card := (htm_card b hb) ▸ Finset.card_le_card (hcm_mono hmk)
      refine ⟨hsub, ?_⟩
      rw [Finset.card_sdiff_of_subset hsub, hC.2.1 k, ← hcp_cm_card k, hPM_card a b ha hb]
      omega
    have hP_mono : ∀ r₁ r₂ (h1 : r₁ ≤ m) (h2 : r₂ ≤ m), r₁ ≤ r₂ → P r₁ h1 ⊆ P r₂ h2 :=
      fun r₁ r₂ h1 h2 hle => hcp_mono (htp_mono r₁ r₂ h1 h2 hle)
    have hM_mono : ∀ r₁ r₂ (h1 : r₁ ≤ m) (h2 : r₂ ≤ m), r₁ ≤ r₂ → M r₁ h1 ⊆ M r₂ h2 :=
      fun r₁ r₂ h1 h2 hle => hcm_mono (htm_mono r₁ r₂ h1 h2 hle)
    refine ⟨D, ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
    · -- `D i ∈ 𝒴`.
      by_cases hi : Even i.val
      · simp only [D, hi, ↓reduceDIte]
        have hr : i.val / 2 ≤ m := by have := i.isLt; omega
        set r := i.val / 2
        set k := max (tp r hr) (tm r hr)
        obtain ⟨hsub, hsdiff⟩ := hPM_sdiff r r hr hr k (le_max_left _ _) (le_max_right _ _)
        refine hmem_of_sdiff _ k hsub ?_
        rw [hsdiff]
        have hps := hcp_cm_diff k
        have hbal := hCbal k
        have hle_a : r ≤ (cp k).card :=
          (htp_card r hr) ▸ Finset.card_le_card (hcp_mono (le_max_left _ _))
        have hle_b : r ≤ (cm k).card :=
          (htm_card r hr) ▸ Finset.card_le_card (hcm_mono (le_max_right _ _))
        rcases le_total (tp r hr) (tm r hr) with hle | hle
        · have hcmk : (cm k).card = r := by
            rw [show k = tm r hr from max_eq_right hle, htm_card r hr]
          omega
        · have hcpk : (cp k).card = r := by
            rw [show k = tp r hr from max_eq_left hle, htp_card r hr]
          omega
      · simp only [D, hi, ↓reduceDIte]
        have hr : i.val / 2 ≤ m := by have := i.isLt; omega
        have hr1 : i.val / 2 + 1 ≤ m := by
          obtain ⟨q, hq⟩ : ∃ q, i.val = 2 * q + 1 := Nat.not_even_iff_odd.mp hi
          have := i.isLt; omega
        set r := i.val / 2
        split_ifs with hord
        · set k := max (tp (r + 1) hr1) (tm r hr)
          obtain ⟨hsub, hsdiff⟩ := hPM_sdiff (r + 1) r hr1 hr k (le_max_left _ _) (le_max_right _ _)
          refine hmem_of_sdiff _ k hsub ?_
          rw [hsdiff]
          have hps := hcp_cm_diff k
          have hbal := hCbal k
          have hle_a : r + 1 ≤ (cp k).card :=
            (htp_card (r + 1) hr1) ▸ Finset.card_le_card (hcp_mono (le_max_left _ _))
          have hle_b : r ≤ (cm k).card :=
            (htm_card r hr) ▸ Finset.card_le_card (hcm_mono (le_max_right _ _))
          rcases le_total (tp (r + 1) hr1) (tm r hr) with hle | hle
          · have hcmk : (cm k).card = r := by
              rw [show k = tm r hr from max_eq_right hle, htm_card r hr]
            omega
          · have hkeq : k = tp (r + 1) hr1 := max_eq_left hle
            have hcpk : (cp k).card = r + 1 := by rw [hkeq, htp_card (r + 1) hr1]
            have hlt_tm : k < tm (r + 1) hr1 :=
              lt_of_le_of_ne (hkeq ▸ hord)
                (hkeq ▸ htp_ne_tm (r + 1) (r + 1) hr1 hr1 (by omega) (by omega))
            have hcm_lt : (cm k).card < r + 1 := by
              by_contra hge
              push Not at hge
              exact Nat.find_min (hex_m (r + 1) hr1) hlt_tm ⟨k.isLt, hge⟩
            omega
        · have hord' : tm (r + 1) hr1 < tp (r + 1) hr1 := lt_of_not_ge hord
          set k := max (tp r hr) (tm (r + 1) hr1)
          obtain ⟨hsub, hsdiff⟩ := hPM_sdiff r (r + 1) hr hr1 k (le_max_left _ _) (le_max_right _ _)
          refine hmem_of_sdiff _ k hsub ?_
          rw [hsdiff]
          have hps := hcp_cm_diff k
          have hbal := hCbal k
          have hle_a : r ≤ (cp k).card :=
            (htp_card r hr) ▸ Finset.card_le_card (hcp_mono (le_max_left _ _))
          have hle_b : r + 1 ≤ (cm k).card :=
            (htm_card (r + 1) hr1) ▸ Finset.card_le_card (hcm_mono (le_max_right _ _))
          rcases le_total (tm (r + 1) hr1) (tp r hr) with hle | hle
          · have hcpk : (cp k).card = r := by
              rw [show k = tp r hr from max_eq_left hle, htp_card r hr]
            omega
          · have hkeq : k = tm (r + 1) hr1 := max_eq_right hle
            have hcmk : (cm k).card = r + 1 := by rw [hkeq, htm_card (r + 1) hr1]
            have hlt_tp : k < tp (r + 1) hr1 := hkeq ▸ hord'
            have hcp_lt : (cp k).card < r + 1 := by
              by_contra hge
              push Not at hge
              exact Nat.find_min (hex_p (r + 1) hr1) hlt_tp ⟨k.isLt, hge⟩
            omega
    · -- `(D i).card = i.val`.
      by_cases hi : Even i.val
      · simp only [D, hi, ↓reduceDIte, hPM_card]
        obtain ⟨q, hq⟩ := hi; omega
      · simp only [D, hi, ↓reduceDIte]
        obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hi
        split_ifs <;> rw [hPM_card] <;> omega
    · -- `D i ⊆ D j` for `i ≤ j`.
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact Subset.rfl
      · have hltv : i.val < j.val := hlt
        have hU_sub : ∀ {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ≤ m) (hb₁ : b₁ ≤ m) (ha₂ : a₂ ≤ m)
            (hb₂ : b₂ ≤ m), a₁ ≤ a₂ → b₁ ≤ b₂ → P a₁ ha₁ ∪ M b₁ hb₁ ⊆ P a₂ ha₂ ∪ M b₂ hb₂ :=
          fun ha₁ hb₁ ha₂ hb₂ ha hb =>
            Finset.union_subset_union (hP_mono _ _ ha₁ ha₂ ha) (hM_mono _ _ hb₁ hb₂ hb)
        by_cases hi : Even i.val <;> by_cases hj : Even j.val
        · simp only [D, hi, hj, ↓reduceDIte]
          exact hU_sub (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [D, hi, hj, ↓reduceDIte]
          obtain ⟨qj, hqj⟩ := Nat.not_even_iff_odd.mp hj
          split_ifs <;>
            exact hU_sub (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [D, hi, hj, ↓reduceDIte]
          obtain ⟨qi, hqi⟩ := Nat.not_even_iff_odd.mp hi
          obtain ⟨qj, hqj⟩ := hj
          split_ifs <;>
            exact hU_sub (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [D, hi, hj, ↓reduceDIte]
          obtain ⟨qi, hqi⟩ := Nat.not_even_iff_odd.mp hi
          obtain ⟨qj, hqj⟩ := Nat.not_even_iff_odd.mp hj
          split_ifs <;>
            exact hU_sub (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · -- `(partSum f (D i)).natAbs ≤ 1`.
      by_cases hi : Even i.val
      · simp only [D, hi, ↓reduceDIte, hPM_partSum]; omega
      · simp only [D, hi, ↓reduceDIte]
        split_ifs <;> simp only [hPM_partSum] <;> omega
  · -- Size bound `|𝒴| ≤ |𝒳| * ∑_{j ≤ l} C(n, j)`.
    have hinner : ∀ S : Finset X,
        ((S.powerset.filter fun T => T.card ≤ l).image fun T => S \ T).card ≤
          ∑ j ∈ Finset.range (l + 1), (Fintype.card X).choose j := by
      intro S
      refine Finset.card_image_le.trans ?_
      have hsub : (S.powerset.filter fun T => T.card ≤ l) ⊆
          (Finset.range (l + 1)).biUnion fun j =>
            (Finset.univ : Finset X).powersetCard j := by
        intro T hT
        rw [Finset.mem_filter] at hT
        rw [Finset.mem_biUnion]
        exact ⟨T.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hT.2),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
      calc (S.powerset.filter fun T => T.card ≤ l).card
          ≤ ((Finset.range (l + 1)).biUnion fun j =>
              (Finset.univ : Finset X).powersetCard j).card := Finset.card_le_card hsub
        _ ≤ ∑ j ∈ Finset.range (l + 1), ((Finset.univ : Finset X).powersetCard j).card :=
            Finset.card_biUnion_le
        _ = ∑ j ∈ Finset.range (l + 1), (Fintype.card X).choose j := by
            refine Finset.sum_congr rfl fun j _ => by simp
    calc 𝒴.card ≤ ∑ S ∈ 𝒳, ((S.powerset.filter fun T => T.card ≤ l).image fun T => S \ T).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ 𝒳, ∑ j ∈ Finset.range (l + 1), (Fintype.card X).choose j :=
          Finset.sum_le_sum fun S _ => hinner S
      _ = 𝒳.card * ∑ j ∈ Finset.range (l + 1), (Fintype.card X).choose j := by
          rw [Finset.sum_const, smul_eq_mul]

end Lemma15

end Papers.lipics_ccc_2026_22
