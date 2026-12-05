module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youlong Ding, "Linear-Time Verification of
   Rings and Fields", arXiv:2608.07272, https://arxiv.org/abs/2608.07272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07272.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odometer Lemma and Biadditive / Associativity Reductions

This module formalizes Lemma 3.5 (`lem:odometer`, `main.tex:385-404`) and the algebraic core of
Section 5 (`sec:ring`, `main.tex:558-671`) of Youlong Ding, *"Linear-Time Verification of Rings and
Fields"* (`arXiv:2608.07272`).

## Main definitions

* `Papers.arxiv_2608_07272.carryCount`, `Papers.arxiv_2608_07272.odometerIncrements`:
  carry wrap length and elementary coordinate increments for mixed-radix counting transitions.
* `Papers.arxiv_2608_07272.rebuiltMul`: rebuilt multiplication table `M̃(x, y)` from structure
  constants on additive generators (`main.tex:558-565`, Equation (5.1)).

## Main results

* `Papers.arxiv_2608_07272.lem_odometer_bijective`,
  `Papers.arxiv_2608_07272.lem_odometer_step`,
  `Papers.arxiv_2608_07272.lem_odometer_total_increments_le` (Lemma 3.5, `lem:odometer`,
  `main.tex:385-404`).
* `Papers.arxiv_2608_07272.biadditive_iff_rebuilt` (`main.tex:558-619`) and
  `Papers.arxiv_2608_07272.assoc_iff_generators` (`main.tex:644-671`).
-/

public section

namespace Papers.arxiv_2608_07272

/-! ### Lemma 3.5 (Odometer, `lem:odometer`, `main.tex:385-404`) -/

/-- Recursive helper computing `carryCount` from coordinate `i`. -/
private def carryCountGo {k : ℕ} (d : Fin k → ℕ) (m i : ℕ) : ℕ :=
  if h : i < k then
    if (m / prefixProd d i) % d ⟨i, h⟩ + 1 = d ⟨i, h⟩ then
      carryCountGo d m (i + 1)
    else i
  else k
termination_by k - i

/-- Number of trailing digits of `mixedRadixTuple d m` equal to `d i - 1` (the wrap length on
advancing from rank `m` to `m + 1`). -/
def carryCount {k : ℕ} (d : Fin k → ℕ) (m : ℕ) : ℕ :=
  carryCountGo d m 0

private theorem carryCountGo_le {k : ℕ} (d : Fin k → ℕ) (m i : ℕ) :
    carryCountGo d m i ≤ k := by
  unfold carryCountGo
  split_ifs with h1 h2
  · exact carryCountGo_le d m (i + 1)
  · exact Nat.le_of_lt h1
  · exact le_rfl
termination_by k - i

private theorem carryCountGo_spec {k : ℕ} (d : Fin k → ℕ) (m i : ℕ) (hi : i ≤ k) :
    let r := carryCountGo d m i
    (∀ j : Fin k, i ≤ j.1 → j.1 < r → (m / prefixProd d j.1) % d j + 1 = d j) ∧
    (∀ hr : r < k, (m / prefixProd d r) % d ⟨r, hr⟩ + 1 ≠ d ⟨r, hr⟩) := by
  unfold carryCountGo
  split_ifs with h1 h2
  · obtain ⟨hprev, hstop⟩ := carryCountGo_spec d m (i + 1) h1
    refine ⟨fun j hji hjr => ?_, hstop⟩
    by_cases hji' : j.1 = i
    · have hj : j = ⟨i, h1⟩ := Fin.ext hji'
      subst hj
      exact h2
    · exact hprev j (by omega) hjr
  · exact ⟨fun j hji hjr => by omega, fun _ => h2⟩
  · exact ⟨fun j hji hjr => by omega, fun hr => by omega⟩
termination_by k - i

/-- Every digit strictly below `carryCount d m` is maximal (`d j - 1`). -/
theorem digit_eq_sub_one_of_lt_carryCount {k : ℕ} (d : Fin k → ℕ) (m : ℕ)
    {j : Fin k} (hj : j.1 < carryCount d m) :
    (m / prefixProd d j.1) % d j + 1 = d j :=
  (carryCountGo_spec d m 0 (Nat.zero_le k)).1 j (Nat.zero_le _) hj

/-- When `carryCount d m < k`, the digit at `carryCount d m` is strictly below `d r - 1`. -/
theorem digit_add_one_lt_of_eq_carryCount {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    (m : ℕ) (hr : carryCount d m < k) :
    (m / prefixProd d (carryCount d m)) % d ⟨carryCount d m, hr⟩ + 1 <
      d ⟨carryCount d m, hr⟩ := by
  unfold carryCount at hr ⊢
  have hne := (carryCountGo_spec d m 0 (Nat.zero_le k)).2 hr
  have hlt := Nat.mod_lt (m / prefixProd d (carryCountGo d m 0)) (hd ⟨carryCountGo d m 0, hr⟩)
  omega

/-- Divisibility characterization of `carryCount`:
`prefixProd d r ∣ m + 1 ↔ r ≤ carryCount d m` for `r ≤ k` when `∀ i, 0 < d i`. -/
theorem prefixProd_dvd_succ_iff {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i) (m : ℕ) :
    ∀ r ≤ k, (prefixProd d r ∣ m + 1 ↔ r ≤ carryCount d m) := by
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ k := Nat.le_of_succ_le hr
    have hpr_pos : 0 < prefixProd d r := prefixProd_pos hd r
    have hdiv_iff : prefixProd d (r + 1) ∣ m + 1 ↔
        prefixProd d r ∣ m + 1 ∧ (m / prefixProd d r) % d ⟨r, hr⟩ + 1 = d ⟨r, hr⟩ := by
      rw [prefixProd_succ d hr]
      constructor
      · rintro ⟨q, hq⟩
        have hdvd_r : prefixProd d r ∣ m + 1 := ⟨d ⟨r, hr⟩ * q, by rw [hq]; ring⟩
        refine ⟨hdvd_r, ?_⟩
        have hd_pos : 0 < d ⟨r, hr⟩ := hd ⟨r, hr⟩
        have hq_pos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · simp at hq
          · exact hpos
        have hmul_pos : 0 < d ⟨r, hr⟩ * q := Nat.mul_pos hd_pos hq_pos
        have hm1_eq : m + 1 = (d ⟨r, hr⟩ * q - 1) * prefixProd d r + prefixProd d r := by
          have h1 : m + 1 = (d ⟨r, hr⟩ * q) * prefixProd d r := by rw [hq]; ring
          rw [h1, Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hmul_pos)]
        have hm_eq : m = (prefixProd d r - 1) + (d ⟨r, hr⟩ * q - 1) * prefixProd d r := by omega
        have hdiv : m / prefixProd d r = d ⟨r, hr⟩ * q - 1 := by
          rw [hm_eq, Nat.add_mul_div_right _ _ hpr_pos, Nat.div_eq_of_lt (by omega), zero_add]
        have hdq : d ⟨r, hr⟩ * q - 1 = (d ⟨r, hr⟩ - 1) + d ⟨r, hr⟩ * (q - 1) := by
          have h2 : d ⟨r, hr⟩ * q = d ⟨r, hr⟩ + d ⟨r, hr⟩ * (q - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one,
              Nat.add_sub_cancel' (Nat.le_mul_of_pos_right _ hq_pos)]
          omega
        rw [hdiv, hdq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · rintro ⟨⟨t, ht⟩, hdig⟩
        have ht_pos : 0 < t := by
          rcases Nat.eq_zero_or_pos t with rfl | hpos
          · simp at ht
          · exact hpos
        have hm1_eq : m + 1 = (t - 1) * prefixProd d r + prefixProd d r := by
          rw [ht, Nat.sub_mul, one_mul, mul_comm (prefixProd d r) t,
            Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ ht_pos)]
        have hm_eq : m = (prefixProd d r - 1) + (t - 1) * prefixProd d r := by omega
        have hdiv : m / prefixProd d r = t - 1 := by
          rw [hm_eq, Nat.add_mul_div_right _ _ hpr_pos, Nat.div_eq_of_lt (by omega), zero_add]
        rw [hdiv] at hdig
        have hd_pos : 0 < d ⟨r, hr⟩ := hd ⟨r, hr⟩
        have ht_mod : t % d ⟨r, hr⟩ = 0 := by
          have h1 : (t - 1) % d ⟨r, hr⟩ = d ⟨r, hr⟩ - 1 := by omega
          have h2 : t = (t - 1) + 1 := by omega
          rw [h2, Nat.add_mod, h1]
          by_cases hd1 : d ⟨r, hr⟩ = 1
          · simp [hd1]
          · rw [Nat.mod_eq_of_lt (by omega : 1 < d ⟨r, hr⟩),
              Nat.sub_add_cancel hd_pos, Nat.mod_self]
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero ht_mod
        exact ⟨q, by rw [ht, hq]; ring⟩
    rw [hdiv_iff, ih hr']
    constructor
    · rintro ⟨hle, hdig⟩
      by_cases heq : r = carryCount d m
      · have hr_lt : carryCountGo d m 0 < k := by unfold carryCount at heq; omega
        have hne : (m / prefixProd d (carryCountGo d m 0)) % d ⟨carryCountGo d m 0, hr_lt⟩ + 1 ≠
            d ⟨carryCountGo d m 0, hr_lt⟩ :=
          (carryCountGo_spec d m 0 (Nat.zero_le k)).2 hr_lt
        have hdig' : (m / prefixProd d (carryCountGo d m 0)) % d ⟨carryCountGo d m 0, hr_lt⟩ + 1 =
            d ⟨carryCountGo d m 0, hr_lt⟩ := by
          have hr_eq : r = carryCountGo d m 0 := heq
          simpa [hr_eq] using hdig
        exact absurd hdig' hne
      · omega
    · intro hle
      exact ⟨Nat.le_of_succ_le hle, digit_eq_sub_one_of_lt_carryCount d m (j := ⟨r, hr⟩) hle⟩

/-- When `m + 1 < ∏ i, d i`, `carryCount d m < k`. -/
theorem carryCount_lt {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    {m : ℕ} (hm : m + 1 < ∏ i : Fin k, d i) : carryCount d m < k := by
  have hle : carryCount d m ≤ k := carryCountGo_le d m 0
  by_contra hge
  have hkeq : k ≤ carryCount d m := by omega
  have hdvd := (prefixProd_dvd_succ_iff hd m k le_rfl).mpr hkeq
  rw [prefixProd_full] at hdvd
  have := Nat.le_of_dvd (Nat.succ_pos m) hdvd
  omega

/-- The sequence `[0, 1, …, carryCount d m]` of elementary coordinate increments (`e_0, …, e_r`)
in the odometer transition `t^{(m)} → t^{(m+1)}` (`main.tex:387-390`). -/
def odometerIncrements {k : ℕ} (d : Fin k → ℕ) (m : ℕ) : List (Fin k) :=
  (List.finRange k).filter (fun i => i.1 ≤ carryCount d m)

/-- Length of `odometerIncrements d m` equals `carryCount d m + 1` whenever `m + 1 < ∏ i, d i`. -/
theorem length_odometerIncrements {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    {m : ℕ} (hm : m + 1 < ∏ i : Fin k, d i) :
    (odometerIncrements d m).length = carryCount d m + 1 := by
  have hlt := carryCount_lt hd hm
  unfold odometerIncrements
  have hcard : ((List.finRange k).filter (fun i : Fin k => i.1 ≤ carryCount d m)).length =
      (Finset.univ.filter (fun i : Fin k => i.1 ≤ carryCount d m)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
    congr 1
    ext i
    simp
  rw [hcard]
  have hbij : (Finset.univ.filter (fun i : Fin k => i.1 ≤ carryCount d m)).card =
      (Finset.range (carryCount d m + 1)).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range]; omega
    · intro i _ j _ h; exact Fin.ext h
    · intro b hb
      simp only [Finset.mem_range] at hb
      exact ⟨⟨b, by omega⟩, by simp; omega, rfl⟩
  rw [hbij, Finset.card_range]

/-- **Lemma 3.5 (Odometer — bijection, `lem:odometer`, `main.tex:385-393`)**:
Mixed-radix enumeration `m ↦ t^{(m)}` visits every tuple of `𝒟(d₁, …, dₖ)` exactly once. -/
theorem lem_odometer_bijective {k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, 0 < d i) :
    Function.Bijective (fun m : Fin (∏ i : Fin k, d i) => mixedRadixTuple d m.1) := by
  have heq : (fun m : Fin (∏ i : Fin k, d i) => mixedRadixTuple d m.1) =
      (mixedRadixEquiv d hd).symm :=
    funext fun m => (mixedRadixEquiv_symm_apply d hd m).symm
  rw [heq]
  exact (mixedRadixEquiv d hd).symm.bijective

/-- **Lemma 3.5 (Odometer — transition decomposition, `lem:odometer`, `main.tex:385-393`)**:
Each transition `t^{(m)} → t^{(m+1)}` equals adding `e_0, e_1, …, e_r` in `𝒟(d₁, …, dₖ)`, where
digits `0, …, r - 1` wrap from `d_i - 1` to `0` and digit `r` increments without wrapping. -/
theorem lem_odometer_step {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    {m : ℕ} (hm : m + 1 < ∏ i : Fin k, d i) :
    mixedRadixTuple d (m + 1) =
      (odometerIncrements d m).foldl (fun acc i => acc + unitVec d i) (mixedRadixTuple d m) := by
  have hfold : ∀ (l : List (Fin k)) (x : TupleGroup d),
      l.foldl (fun acc i => acc + unitVec d i) x = x + (l.map (unitVec d)).sum := by
    intro l
    induction l with
    | nil => intro x; simp
    | cons a l ih =>
      intro x
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]
  rw [hfold]
  funext j
  have hsum_j : ((odometerIncrements d m).map (unitVec d)).sum j =
      if j.1 ≤ carryCount d m then (1 : ZMod (d j)) else 0 := by
    have hmap : ∀ (l : List (Fin k)), l.Nodup →
        (l.map (unitVec d)).sum j = if j ∈ l then (1 : ZMod (d j)) else 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, unitVec_apply, ih hl.2,
          List.mem_cons]
        by_cases hja : j = a
        · subst hja; simp [hl.1]
        · simp [hja]
    have hnodup : (odometerIncrements d m).Nodup := (List.nodup_finRange k).filter _
    rw [hmap _ hnodup]
    simp [odometerIncrements]
  simp only [Pi.add_apply, hsum_j]
  have hp_pos : 0 < prefixProd d j.1 := prefixProd_pos hd j.1
  have hr_lt := carryCount_lt hd hm
  by_cases hj_lt : j.1 < carryCount d m
  · have hle : j.1 ≤ carryCount d m := Nat.le_of_lt hj_lt
    simp only [hle, ↓reduceIte]
    have hdvd_next : prefixProd d (j.1 + 1) ∣ m + 1 :=
      (prefixProd_dvd_succ_iff hd m (j.1 + 1) j.isLt).mpr hj_lt
    have hdig_m := digit_eq_sub_one_of_lt_carryCount d m hj_lt
    have hdig_m1 : ((m + 1) / prefixProd d j.1) % d j = 0 := by
      obtain ⟨q, hq⟩ := hdvd_next
      rw [prefixProd_succ d j.isLt] at hq
      have hj_eq : (⟨j.1, j.isLt⟩ : Fin k) = j := Fin.eta j j.isLt
      rw [hj_eq] at hq
      have hdiv : (m + 1) / prefixProd d j.1 = d j * q := by
        rw [hq, mul_assoc, mul_comm (prefixProd d j.1), Nat.mul_div_cancel _ hp_pos]
      rw [hdiv, Nat.mul_mod_right]
    simp only [mixedRadixTuple_apply, stride_eq_prefixProd, hdig_m1, Nat.cast_zero]
    rw [← Nat.cast_one, ← Nat.cast_add, hdig_m, ZMod.natCast_self]
  · by_cases hj_eq : j.1 = carryCount d m
    · have hle : j.1 ≤ carryCount d m := le_of_eq hj_eq
      simp only [hle, ↓reduceIte]
      have hdvd_j : prefixProd d j.1 ∣ m + 1 :=
        (prefixProd_dvd_succ_iff hd m j.1 (Nat.le_of_lt j.isLt)).mpr hle
      obtain ⟨q, hq⟩ := hdvd_j
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hpos
        · simp at hq
        · exact hpos
      have hm1_eq : m + 1 = (q - 1) * prefixProd d j.1 + prefixProd d j.1 := by
        rw [hq, Nat.sub_mul, one_mul, mul_comm (prefixProd d j.1) q,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hq_pos)]
      have hm_eq : m = (prefixProd d j.1 - 1) + (q - 1) * prefixProd d j.1 := by omega
      have hm_div : m / prefixProd d j.1 = q - 1 := by
        rw [hm_eq, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt (by omega), zero_add]
      have hm1_div : (m + 1) / prefixProd d j.1 = q := by
        rw [hq, mul_comm, Nat.mul_div_cancel _ hp_pos]
      have hlt_d : (m / prefixProd d j.1) % d j + 1 < d j := by
        have h := digit_add_one_lt_of_eq_carryCount hd m hr_lt
        have hj' : (⟨carryCount d m, hr_lt⟩ : Fin k) = j := Fin.ext hj_eq.symm
        simpa only [hj', hj_eq] using h
      have hmod_m1 : ((m + 1) / prefixProd d j.1) % d j = (m / prefixProd d j.1) % d j + 1 := by
        rw [hm1_div, show q = (q - 1) + 1 by omega, ← hm_div]
        have hmod1 : (m / prefixProd d j.1 + 1) % d j =
            ((m / prefixProd d j.1) % d j + 1) % d j := by
          rw [Nat.add_mod, Nat.add_mod ((m / prefixProd d j.1) % d j) 1 (d j), Nat.mod_mod]
        rw [hmod1, Nat.mod_eq_of_lt hlt_d]
      simp only [mixedRadixTuple_apply, stride_eq_prefixProd, hmod_m1, Nat.cast_add, Nat.cast_one]
    · have hnotle : ¬(j.1 ≤ carryCount d m) := by omega
      simp only [hnotle, ↓reduceIte, add_zero]
      have hndvd : ¬(prefixProd d j.1 ∣ m + 1) := by
        intro h
        exact hnotle ((prefixProd_dvd_succ_iff hd m j.1 (Nat.le_of_lt j.isLt)).mp h)
      have hdiv_eq : (m + 1) / prefixProd d j.1 = m / prefixProd d j.1 := by
        have hrem : m % prefixProd d j.1 + 1 < prefixProd d j.1 := by
          have hlt := Nat.mod_lt m hp_pos
          by_contra hge
          have hrem_eq : m % prefixProd d j.1 + 1 = prefixProd d j.1 := by omega
          apply hndvd
          refine ⟨m / prefixProd d j.1 + 1, ?_⟩
          have hdm := Nat.div_add_mod m (prefixProd d j.1)
          rw [mul_add, mul_one]; omega
        have hdm := Nat.div_add_mod m (prefixProd d j.1)
        have h1 : m + 1 = (m % prefixProd d j.1 + 1) +
            prefixProd d j.1 * (m / prefixProd d j.1) := by omega
        rw [h1, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hrem, zero_add]
      simp only [mixedRadixTuple_apply, stride_eq_prefixProd, hdiv_eq]

/-- **Lemma 3.5 (Odometer — `≤ 2n` total increments, `lem:odometer`, `main.tex:390-402`)**:
When `d_i ≥ 2` for all `i` and `∏ i, d_i = n`, the total number of elementary increments across all
`n - 1` transitions is at most `2 * n`. -/
theorem lem_odometer_total_increments_le {k n : ℕ} {d : Fin k → ℕ}
    (hd : ∀ i, 2 ≤ d i) (hprod : ∏ i : Fin k, d i = n) :
    ∑ m : Fin (n - 1), (odometerIncrements d m.1).length ≤ 2 * n := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hd i; omega
  have hsum_swap :
      ∑ m : Fin (n - 1), (odometerIncrements d m.1).length =
        ∑ i : Fin k, (Finset.univ.filter fun m : Fin (n - 1) => i.1 ≤ carryCount d m.1).card := by
    have hterm : ∀ m : Fin (n - 1),
        (odometerIncrements d m.1).length =
          ∑ i : Fin k, if i.1 ≤ carryCount d m.1 then 1 else 0 := by
      intro m
      have hm_lt : m.1 + 1 < ∏ i, d i := by rw [hprod]; omega
      rw [length_odometerIncrements hd_pos hm_lt]
      have hcard : (Finset.univ.filter fun i : Fin k => i.1 ≤ carryCount d m.1).card =
          carryCount d m.1 + 1 := by
        have hlt := carryCount_lt hd_pos hm_lt
        refine (Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_).trans (Finset.card_range _)
        · intro i hi; simp at hi ⊢; omega
        · intro i _ j _ h; exact Fin.ext h
        · intro b hb; simp at hb; exact ⟨⟨b, by omega⟩, by simp; omega, rfl⟩
      rw [← hcard, Finset.sum_boole, Nat.cast_id]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hsum_swap]
  have hcount_le : ∀ i : Fin k,
      (Finset.univ.filter fun m : Fin (n - 1) => i.1 ≤ carryCount d m.1).card ≤
        n / 2 ^ i.1 := by
    intro i
    have hbij : (Finset.univ.filter fun m : Fin (n - 1) => i.1 ≤ carryCount d m.1).card ≤
        (Finset.Icc 1 (n / prefixProd d i.1)).card := by
      refine Finset.card_le_card_of_injOn (fun m => (m.1 + 1) / prefixProd d i.1) ?_ ?_
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have hdvd := (prefixProd_dvd_succ_iff hd_pos m.1 i.1 (Nat.le_of_lt i.isLt)).mpr hm
        have hp_pos := prefixProd_pos hd_pos i.1
        have hpos : 1 ≤ (m.1 + 1) / prefixProd d i.1 := by
          obtain ⟨q, hq⟩ := hdvd
          have hq_pos : 0 < q := by
            rcases Nat.eq_zero_or_pos q with rfl | hpos
            · simp at hq
            · exact hpos
          rw [hq, mul_comm, Nat.mul_div_cancel _ hp_pos]
          exact hq_pos
        have hle : (m.1 + 1) / prefixProd d i.1 ≤ n / prefixProd d i.1 :=
          Nat.div_le_div_right (by omega)
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
        have hd1 := (prefixProd_dvd_succ_iff hd_pos m₁.1 i.1 (Nat.le_of_lt i.isLt)).mpr hm₁
        have hd2 := (prefixProd_dvd_succ_iff hd_pos m₂.1 i.1 (Nat.le_of_lt i.isLt)).mpr hm₂
        have h1 := Nat.mul_div_cancel' hd1
        have h2 := Nat.mul_div_cancel' hd2
        have hmul : prefixProd d i.1 * ((m₁.1 + 1) / prefixProd d i.1) =
            prefixProd d i.1 * ((m₂.1 + 1) / prefixProd d i.1) := congrArg _ heq
        rw [h1, h2] at hmul
        exact Fin.ext (by omega)
    have hpow := two_pow_le_prefixProd hd (Nat.le_of_lt i.isLt)
    calc (Finset.univ.filter fun m : Fin (n - 1) => i.1 ≤ carryCount d m.1).card
        ≤ (Finset.Icc 1 (n / prefixProd d i.1)).card := hbij
      _ = n / prefixProd d i.1 := by simp
      _ ≤ n / 2 ^ i.1 := Nat.div_le_div_left hpow (Nat.two_pow_pos i.1)
  have hgeom : ∀ r : ℕ, ∑ i ∈ Finset.range r, n / 2 ^ i ≤ 2 * n := by
    intro r
    have haux : ∀ m : ℕ, ∀ r : ℕ, ∑ i ∈ Finset.range r, m / 2 ^ i ≤ 2 * m := by
      intro m r
      induction r generalizing m with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ']
        have hshift : ∀ i, m / 2 ^ (i + 1) = (m / 2) / 2 ^ i := fun i => by
          rw [pow_succ', Nat.div_div_eq_div_mul]
        simp_rw [hshift]
        have h1 := ih (m / 2)
        simp only [pow_zero, Nat.div_one]
        omega
    exact haux n r
  calc ∑ i : Fin k, (Finset.univ.filter fun m : Fin (n - 1) => i.1 ≤ carryCount d m.1).card
      ≤ ∑ i : Fin k, n / 2 ^ i.1 := Finset.sum_le_sum fun i _ => hcount_le i
    _ = ∑ i ∈ Finset.range k, n / 2 ^ i := Fin.sum_univ_eq_sum_range (fun i => n / 2 ^ i) k
    _ ≤ 2 * n := hgeom k

theorem odometerIncrements_nodup {k : ℕ} (d : Fin k → ℕ) (m : ℕ) :
    (odometerIncrements d m).Nodup :=
  (List.nodup_finRange k).filter _

theorem mem_odometerIncrements_iff {k : ℕ} (d : Fin k → ℕ) (m : ℕ) (i : Fin k) :
    i ∈ odometerIncrements d m ↔ i.1 ≤ carryCount d m := by
  simp [odometerIncrements]

theorem mixedRadixTuple_val_eq {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    (m : ℕ) (j : Fin k) :
    (mixedRadixTuple d m j).val = (m / prefixProd d j.1) % d j := by
  have : NeZero (d j) := ⟨(hd j).ne'⟩
  rw [mixedRadixTuple_apply, stride_eq_prefixProd, ZMod.val_natCast,
    Nat.mod_eq_of_lt (Nat.mod_lt _ (hd j))]

/-- Exact digit-wise update from `mixedRadixTuple d m` to `mixedRadixTuple d (m + 1)`. -/
theorem mixedRadixTuple_succ_val {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i)
    {m : ℕ} (hm : m + 1 < ∏ i : Fin k, d i) (j : Fin k) :
    (mixedRadixTuple d (m + 1) j).val =
      if j.1 < carryCount d m then 0
      else if j.1 = carryCount d m then (mixedRadixTuple d m j).val + 1
      else (mixedRadixTuple d m j).val := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hd i; omega
  have : ∀ i, NeZero (d i) := fun i => ⟨(hd_pos i).ne'⟩
  have hstep := lem_odometer_step hd_pos hm
  have hfold : ∀ (l : List (Fin k)) (x : TupleGroup d),
      (l.foldl (fun acc i => acc + unitVec d i) x) j =
        x j + ((l.map (unitVec d)).sum j) := by
    intro l
    induction l with
    | nil => intro x; simp
    | cons a l ih =>
      intro x
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, Pi.add_apply, ih, add_assoc]
  have hmap : ∀ (l : List (Fin k)), l.Nodup →
      (l.map (unitVec d)).sum j = if j ∈ l then (1 : ZMod (d j)) else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, unitVec_apply, ih hl.2, List.mem_cons]
      by_cases hja : j = a
      · subst hja; simp [hl.1]
      · simp [hja]
  have hj_eq : mixedRadixTuple d (m + 1) j =
      mixedRadixTuple d m j + (if j.1 ≤ carryCount d m then 1 else 0) := by
    have h1 := congrFun hstep j
    rw [hfold, hmap _ (odometerIncrements_nodup d m)] at h1
    simpa only [mem_odometerIncrements_iff] using h1
  rw [hj_eq]
  have hv := mixedRadixTuple_val_eq hd_pos m j
  have : Fact (1 < d j) := ⟨by have := hd j; omega⟩
  by_cases hlt : j.1 < carryCount d m
  · have hle : j.1 ≤ carryCount d m := Nat.le_of_lt hlt
    rw [ite_eq_left hle, ite_eq_left hlt]
    have hdig := digit_eq_sub_one_of_lt_carryCount d m hlt
    rw [ZMod.val_add, ZMod.val_one, hv, hdig, Nat.mod_self]
  · by_cases heq : j.1 = carryCount d m
    · have hle : j.1 ≤ carryCount d m := le_of_eq heq
      rw [ite_eq_left hle, ite_eq_right hlt, ite_eq_left heq]
      have hrl : carryCount d m < k := carryCount_lt hd_pos hm
      have hlt_d : (mixedRadixTuple d m j).val + 1 < d j := by
        rw [hv]
        have h := digit_add_one_lt_of_eq_carryCount hd_pos m hrl
        have hj' : (⟨carryCount d m, hrl⟩ : Fin k) = j := Fin.ext heq.symm
        simpa only [hj', heq] using h
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hlt_d]
    · have hnotle : ¬ j.1 ≤ carryCount d m := by omega
      rw [ite_eq_right hnotle, ite_eq_right hlt, ite_eq_right heq, add_zero]

/-- Sum of `carryCount d m + 1` over `m ∈ Fin (n - 1)` is at most `2 * n`. -/
theorem sum_carryCount_add_one_le {k n : ℕ} {d : Fin k → ℕ}
    (hd : ∀ i, 2 ≤ d i) (hprod : ∏ i : Fin k, d i = n) :
    ∑ m : Fin (n - 1), (carryCount d m.1 + 1) ≤ 2 * n := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hd i; omega
  have hlen : ∀ m : Fin (n - 1), (odometerIncrements d m.1).length = carryCount d m.1 + 1 :=
    fun m => length_odometerIncrements hd_pos (by rw [hprod]; omega)
  simpa only [hlen] using lem_odometer_total_increments_le hd hprod

private theorem mixedRadixRank_add_unitVec_lt {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i)
    [∀ i, NeZero (d i)] (z : TupleGroup d) (j : Fin k) (hlt : (z j).val + 1 < d j) :
    mixedRadixRank d (z + unitVec d j) = mixedRadixRank d z + prefixProd d j.1 := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hd i; omega
  have h1lt : ∀ i, 1 < d i := fun i => by have := hd i; omega
  let m := mixedRadixRank d z
  have hm_lt : m < ∏ i : Fin k, d i := mixedRadixRank_lt hd_pos z
  have hm_tup : mixedRadixTuple d m = z := mixedRadixTuple_mixedRadixRank hd_pos z
  have hdig : ∀ i : Fin k, (m / prefixProd d i.1) % d i = (z i).val := fun i => by
    rw [← mixedRadixTuple_val_eq hd_pos m i, hm_tup]
  have hpj_pos : 0 < prefixProd d j.1 := prefixProd_pos hd_pos j.1
  have hpj1_pos : 0 < prefixProd d (j.1 + 1) := prefixProd_pos hd_pos (j.1 + 1)
  have hpp_succ : prefixProd d (j.1 + 1) = prefixProd d j.1 * d j := by
    simpa only [Fin.eta] using prefixProd_succ d j.isLt
  have hrem_lt : m % prefixProd d (j.1 + 1) + prefixProd d j.1 < prefixProd d (j.1 + 1) := by
    have hmod_mul : m % prefixProd d (j.1 + 1) =
        m % prefixProd d j.1 + prefixProd d j.1 * ((m / prefixProd d j.1) % d j) := by
      rw [hpp_succ, Nat.mod_mul]
    have hlt_rem : m % prefixProd d j.1 < prefixProd d j.1 := Nat.mod_lt m hpj_pos
    rw [hmod_mul, hdig j, hpp_succ]
    have hle_dj : (z j).val + 2 ≤ d j := by omega
    have hmul : prefixProd d j.1 * ((z j).val + 2) ≤ prefixProd d j.1 * d j :=
      Nat.mul_le_mul_left _ hle_dj
    nlinarith
  have hm1_div_succ : (m + prefixProd d j.1) / prefixProd d (j.1 + 1) =
      m / prefixProd d (j.1 + 1) := by
    have hdecomp : m + prefixProd d j.1 =
        (m % prefixProd d (j.1 + 1) + prefixProd d j.1) +
          prefixProd d (j.1 + 1) * (m / prefixProd d (j.1 + 1)) := by
      have := Nat.div_add_mod m (prefixProd d (j.1 + 1)); omega
    rw [hdecomp, Nat.add_mul_div_left _ _ hpj1_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
  have hpp_dvd : ∀ {a b : ℕ}, a ≤ b → b ≤ k → prefixProd d a ∣ prefixProd d b := by
    intro a b hab hb
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact dvd_refl _
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact dvd_refl _
      · rw [prefixProd_succ d hb]
        exact dvd_mul_of_dvd_left (ih (by omega) (Nat.le_of_succ_le hb)) _
  have hm1_lt : m + prefixProd d j.1 < ∏ i : Fin k, d i := by
    have hdvd_full : prefixProd d (j.1 + 1) ∣ ∏ i : Fin k, d i := by
      rw [← prefixProd_full]; exact hpp_dvd j.isLt le_rfl
    have hq_lt : m / prefixProd d (j.1 + 1) < (∏ i : Fin k, d i) / prefixProd d (j.1 + 1) := by
      have h1 := Nat.mul_div_cancel' hdvd_full
      have h2 := Nat.div_add_mod m (prefixProd d (j.1 + 1))
      by_contra hge
      have : (∏ i : Fin k, d i) ≤ prefixProd d (j.1 + 1) * (m / prefixProd d (j.1 + 1)) := by
        rw [← h1]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hdecomp : m + prefixProd d j.1 =
        (m % prefixProd d (j.1 + 1) + prefixProd d j.1) +
          prefixProd d (j.1 + 1) * (m / prefixProd d (j.1 + 1)) := by
      have := Nat.div_add_mod m (prefixProd d (j.1 + 1)); omega
    have h1 := Nat.mul_div_cancel' hdvd_full
    have hle : prefixProd d (j.1 + 1) * (m / prefixProd d (j.1 + 1) + 1) ≤ ∏ i : Fin k, d i := by
      rw [← h1]; exact Nat.mul_le_mul_left _ hq_lt
    nlinarith
  have htup_eq : mixedRadixTuple d (m + prefixProd d j.1) = z + unitVec d j := by
    funext i
    have : Fact (1 < d i) := ⟨h1lt i⟩
    apply ZMod.val_injective
    rw [mixedRadixTuple_val_eq hd_pos]
    by_cases hij : i.1 < j.1
    · have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hij
      simp only [Pi.add_apply, unitVec_apply, hne, ↓reduceIte, add_zero]
      have hpi_pos : 0 < prefixProd d i.1 := prefixProd_pos hd_pos i.1
      have hdvd_i1 : prefixProd d (i.1 + 1) ∣ prefixProd d j.1 := hpp_dvd hij (Nat.le_of_lt j.isLt)
      obtain ⟨q, hq⟩ := hdvd_i1
      have hppi : prefixProd d (i.1 + 1) = prefixProd d i.1 * d i := by
        simpa only [Fin.eta] using prefixProd_succ d i.isLt
      rw [hppi] at hq
      have hdiv : (m + prefixProd d j.1) / prefixProd d i.1 =
          m / prefixProd d i.1 + d i * q := by
        rw [hq, mul_assoc, Nat.add_mul_div_left _ _ hpi_pos]
      rw [hdiv, Nat.add_mul_mod_self_left, hdig i]
    · by_cases heq : i.1 = j.1
      · have hi_eq : i = j := Fin.ext heq
        subst hi_eq
        simp only [Pi.add_apply, unitVec_apply, ↓reduceIte, ZMod.val_add, ZMod.val_one]
        rw [Nat.mod_eq_of_lt hlt, Nat.add_div_right _ hpj_pos, Nat.add_mod, hdig i,
          Nat.mod_eq_of_lt (by omega : 1 < d i), Nat.mod_eq_of_lt hlt]
      · have hgt : j.1 + 1 ≤ i.1 := by omega
        have hne : i ≠ j := fun h => heq (congrArg Fin.val h)
        simp only [Pi.add_apply, unitVec_apply, hne, ↓reduceIte, add_zero]
        obtain ⟨q, hq⟩ := hpp_dvd hgt (Nat.le_of_lt i.isLt)
        have hdiv : (m + prefixProd d j.1) / prefixProd d i.1 = m / prefixProd d i.1 := by
          rw [hq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hm1_div_succ]
        rw [hdiv, hdig i]
  rw [← htup_eq, mixedRadixRank_mixedRadixTuple hd_pos hm1_lt]

/-- Elementary increment `z ↦ z + unitVec d j` updates `mixedRadixRank` by `+ prefixProd d j` when
not wrapping and `- (d j - 1) * prefixProd d j` when wrapping. -/
theorem mixedRadixRank_add_unitVec {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i)
    [∀ i, NeZero (d i)] (z : TupleGroup d) (j : Fin k) :
    if (z j).val + 1 < d j then
      mixedRadixRank d (z + unitVec d j) = mixedRadixRank d z + prefixProd d j.1
    else
      (d j - 1) * prefixProd d j.1 ≤ mixedRadixRank d z ∧
      mixedRadixRank d (z + unitVec d j) = mixedRadixRank d z - (d j - 1) * prefixProd d j.1 := by
  have h1lt : ∀ i, 1 < d i := fun i => by have := hd i; omega
  have : Fact (1 < d j) := ⟨h1lt j⟩
  by_cases hlt : (z j).val + 1 < d j
  · rw [ite_eq_left hlt]
    exact mixedRadixRank_add_unitVec_lt hd z j hlt
  · rw [ite_eq_right hlt]
    have hsmul : ∀ (t : ℕ) (w : TupleGroup d), (w j).val + t < d j →
        mixedRadixRank d (w + t • unitVec d j) = mixedRadixRank d w + t * prefixProd d j.1 := by
      intro t
      induction t with
      | zero => intro w _; simp
      | succ t ih =>
        intro w hwt
        have hstep := mixedRadixRank_add_unitVec_lt hd (w + t • unitVec d j) j (by
          have hval : ((w + t • unitVec d j) j).val = (w j).val + t := by
            simp only [Pi.add_apply, Pi.smul_apply, unitVec_apply, ↓reduceIte, nsmul_eq_mul,
              mul_one, ZMod.val_add, ZMod.val_natCast]
            have htm : t % d j = t := Nat.mod_eq_of_lt (by omega)
            rw [htm, Nat.mod_eq_of_lt (by omega)]
          omega)
        rw [succ_nsmul, ← add_assoc, hstep, ih w (by omega)]
        ring
    let z' := z + unitVec d j
    have hz'_j : (z' j).val = 0 := by
      have hzj_lt : (z j).val < d j := ZMod.val_lt _
      have hzj_eq : (z j).val + 1 = d j := by omega
      simp only [z', Pi.add_apply, unitVec_apply, ↓reduceIte, ZMod.val_add, ZMod.val_one, hzj_eq,
        Nat.mod_self]
    have hback : z' + (d j - 1) • unitVec d j = z := by
      funext i
      simp only [z', Pi.add_apply, Pi.smul_apply, unitVec_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, add_assoc]
        have hsum : (1 : ZMod (d i)) + (d i - 1) • (1 : ZMod (d i)) = 0 := by
          rw [nsmul_eq_mul, mul_one, ← Nat.cast_one, ← Nat.cast_add,
            Nat.add_sub_cancel' (by have := hd i; omega), ZMod.natCast_self]
        rw [hsum, add_zero]
      · simp [hij]
    have hEq := hsmul (d j - 1) z' (by rw [hz'_j]; have := hd j; omega)
    rw [hback] at hEq
    dsimp only [z'] at hEq
    exact ⟨by omega, by omega⟩

/-- Partial carry increment vector `(1, …, 1, 0, …, 0)` on the first `j` coordinates. -/
theorem mixedRadixTuple_add_carry_eq {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    {m : ℕ} (hm : m + 1 < ∏ i : Fin k, d i) :
    mixedRadixTuple d m +
      (fun i : Fin k => if i.1 < carryCount d m + 1 then (1 : ZMod (d i)) else 0) =
      mixedRadixTuple d (m + 1) := by
  have hstep := lem_odometer_step hd hm
  have hfold : ∀ (l : List (Fin k)) (x : TupleGroup d),
      l.foldl (fun acc i => acc + unitVec d i) x = x + (l.map (unitVec d)).sum := by
    intro l
    induction l with
    | nil => intro x; simp
    | cons a l ih => intro x; simp [ih, add_assoc]
  rw [hfold] at hstep
  rw [hstep]
  congr 1
  funext i
  have hmap : ∀ (l : List (Fin k)), l.Nodup →
      (l.map (unitVec d)).sum i = if i ∈ l then (1 : ZMod (d i)) else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, unitVec_apply, ih hl.2, List.mem_cons]
      by_cases hia : i = a
      · subst hia; simp [hl.1]
      · simp [hia]
  rw [hmap _ (odometerIncrements_nodup d m)]
  simp only [mem_odometerIncrements_iff]
  have : i.1 < carryCount d m + 1 ↔ i.1 ≤ carryCount d m := by omega
  simp [this]

/-! ### Section 5: Algebraic core of `VerifyDistributive` and `VerifyRing` -/

/-- Rebuilt multiplication `M̃(x, y) = ∑_{i, j} (x_i y_j) · c_{ij}` (`main.tex:558-565`,
Equation (5.1)) relative to an additive isomorphism `σ : G ≃+ TupleGroup d`. -/
def rebuiltMul {G : Type*} [AddCommGroup G] {k : ℕ} {d : Fin k → ℕ}
    (σ : G ≃+ TupleGroup d) (c : Fin k → Fin k → G) (x y : G) : G :=
  ∑ i : Fin k, ∑ j : Fin k, ((σ x i).val * (σ y j).val) • c i j

/-- When `d_j • c_{ij} = 0`, `rebuiltMul` is left-distributive (`main.tex:612-618`). -/
theorem rebuiltMul_add_right {G : Type*} [AddCommGroup G] {k : ℕ} {d : Fin k → ℕ}
    [∀ i, NeZero (d i)] (σ : G ≃+ TupleGroup d) (c : Fin k → Fin k → G)
    (hcR : ∀ i j, d j • c i j = 0) (x y z : G) :
    rebuiltMul σ c x (y + z) = rebuiltMul σ c x y + rebuiltMul σ c x z := by
  unfold rebuiltMul
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcoord : σ (y + z) j = σ y j + σ z j := by rw [σ.map_add]; rfl
  rw [hcoord, ZMod.val_add]
  have hdiv : ((σ y j).val + (σ z j).val) =
      d j * (((σ y j).val + (σ z j).val) / d j) +
      ((σ y j).val + (σ z j).val) % d j := (Nat.div_add_mod _ _).symm
  have hsmul_mod : (((σ x i).val * (((σ y j).val + (σ z j).val) % d j)) • c i j) =
      ((σ x i).val * ((σ y j).val + (σ z j).val)) • c i j := by
    have hmul : (σ x i).val * ((σ y j).val + (σ z j).val) =
        ((σ x i).val * (((σ y j).val + (σ z j).val) / d j)) * d j +
        (σ x i).val * (((σ y j).val + (σ z j).val) % d j) := by
      calc (σ x i).val * ((σ y j).val + (σ z j).val)
          = (σ x i).val * (d j * (((σ y j).val + (σ z j).val) / d j) +
              ((σ y j).val + (σ z j).val) % d j) := by rw [← hdiv]
        _ = ((σ x i).val * (((σ y j).val + (σ z j).val) / d j)) * d j +
              (σ x i).val * (((σ y j).val + (σ z j).val) % d j) := by ring
    have hkill : ((σ x i).val * (((σ y j).val + (σ z j).val) / d j) * d j) • c i j = 0 := by
      rw [mul_comm _ (d j), mul_nsmul, hcR i j, smul_zero]
    rw [hmul, add_nsmul, hkill, zero_add]
  rw [hsmul_mod, mul_add, add_nsmul]

/-- When `d_i • c_{ij} = 0`, `rebuiltMul` is right-distributive (`main.tex:612-618`). -/
theorem rebuiltMul_add_left {G : Type*} [AddCommGroup G] {k : ℕ} {d : Fin k → ℕ}
    [∀ i, NeZero (d i)] (σ : G ≃+ TupleGroup d) (c : Fin k → Fin k → G)
    (hcL : ∀ i j, d i • c i j = 0) (x y z : G) :
    rebuiltMul σ c (y + z) x = rebuiltMul σ c y x + rebuiltMul σ c z x := by
  unfold rebuiltMul
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcoord : σ (y + z) i = σ y i + σ z i := by rw [σ.map_add]; rfl
  rw [hcoord, ZMod.val_add]
  have hdiv : ((σ y i).val + (σ z i).val) =
      d i * (((σ y i).val + (σ z i).val) / d i) +
      ((σ y i).val + (σ z i).val) % d i := (Nat.div_add_mod _ _).symm
  have hsmul_mod : ((((σ y i).val + (σ z i).val) % d i * (σ x j).val) • c i j) =
      (((σ y i).val + (σ z i).val) * (σ x j).val) • c i j := by
    have hmul : ((σ y i).val + (σ z i).val) * (σ x j).val =
        ((((σ y i).val + (σ z i).val) / d i) * (σ x j).val) * d i +
        (((σ y i).val + (σ z i).val) % d i) * (σ x j).val := by
      calc ((σ y i).val + (σ z i).val) * (σ x j).val
          = (d i * (((σ y i).val + (σ z i).val) / d i) +
              ((σ y i).val + (σ z i).val) % d i) * (σ x j).val := by rw [← hdiv]
        _ = ((((σ y i).val + (σ z i).val) / d i) * (σ x j).val) * d i +
              (((σ y i).val + (σ z i).val) % d i) * (σ x j).val := by ring
    have hkill : ((((σ y i).val + (σ z i).val) / d i) * (σ x j).val * d i) • c i j = 0 := by
      rw [mul_comm _ (d i), mul_nsmul, hcL i j, smul_zero]
    rw [hmul, add_nsmul, hkill, zero_add]
  rw [hsmul_mod, add_mul, add_nsmul]

/-- Value of `rebuiltMul` on a generator `g_i = σ.symm (unitVec d i)` (`main.tex:595-601`). -/
theorem rebuiltMul_generator_left {G : Type*} [AddCommGroup G] {k : ℕ} {d : Fin k → ℕ}
    (hd : ∀ i, 2 ≤ d i) (σ : G ≃+ TupleGroup d)
    (c : Fin k → Fin k → G) (i : Fin k) (y : G) :
    rebuiltMul σ c (σ.symm (unitVec d i)) y = ∑ j : Fin k, (σ y j).val • c i j := by
  unfold rebuiltMul
  rw [σ.apply_symm_apply]
  have hsingle : ∀ i' : Fin k,
      ∑ j : Fin k, ((unitVec d i i').val * (σ y j).val) • c i' j =
        if i' = i then ∑ j : Fin k, (σ y j).val • c i j else 0 := by
    intro i'
    by_cases h : i' = i
    · subst h
      simp only [↓reduceIte, unitVec_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : Fact (1 < d i') := ⟨by have := hd i'; omega⟩
      rw [ZMod.val_one, one_mul]
    · simp only [h, ↓reduceIte, unitVec_apply, ZMod.val_zero, zero_mul, zero_smul,
        Finset.sum_const_zero]
  simp [hsingle]

/-- Biadditive multiplication preserves `nsmul` on both sides. -/
private theorem biadditive_nsmul_left {G : Type*} [AddCommGroup G]
    {M : G → G → G} (hbi : IsBiadditive (· + ·) M) (m : ℕ) (x y : G) :
    M (m • x) y = m • M x y := by
  have hR : ∀ a b c, M (b + c) a = M b a + M c a := hbi.right_distrib
  induction m with
  | zero =>
    have h0 : M 0 y + M 0 y = M 0 y := by
      rw [← hR y 0 0, zero_add]
    simpa only [zero_smul] using add_right_cancel (by simpa using h0 : M 0 y + M 0 y = 0 + M 0 y)
  | succ m ih =>
    rw [succ_nsmul, hR y (m • x) x, ih, succ_nsmul]

private theorem biadditive_nsmul_right {G : Type*} [AddCommGroup G]
    {M : G → G → G} (hbi : IsBiadditive (· + ·) M) (m : ℕ) (x y : G) :
    M x (m • y) = m • M x y := by
  have hL : ∀ a b c, M a (b + c) = M a b + M a c := hbi.left_distrib
  induction m with
  | zero =>
    have h0 : M x 0 + M x 0 = M x 0 := by
      rw [← hL x 0 0, zero_add]
    simpa only [zero_smul] using add_right_cancel (by simpa using h0 : M x 0 + M x 0 = 0 + M x 0)
  | succ m ih =>
    rw [succ_nsmul, hL x (m • y) y, ih, succ_nsmul]

private theorem biadditive_sum_left {G : Type*} {ι : Type*} [AddCommGroup G]
    {M : G → G → G} (hbi : IsBiadditive (· + ·) M)
    (s : Finset ι) (f : ι → G) (y : G) :
    M (∑ i ∈ s, f i) y = ∑ i ∈ s, M (f i) y := by
  classical
  have hR : ∀ a b c, M (b + c) a = M b a + M c a := hbi.right_distrib
  induction s using Finset.induction with
  | empty =>
    simpa using biadditive_nsmul_left hbi 0 0 y
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hR y (f a) _, ih]

private theorem biadditive_sum_right {G : Type*} {ι : Type*} [AddCommGroup G]
    {M : G → G → G} (hbi : IsBiadditive (· + ·) M)
    (x : G) (s : Finset ι) (f : ι → G) :
    M x (∑ i ∈ s, f i) = ∑ i ∈ s, M x (f i) := by
  classical
  have hL : ∀ a b c, M a (b + c) = M a b + M a c := hbi.left_distrib
  induction s using Finset.induction with
  | empty =>
    simpa using biadditive_nsmul_right hbi 0 x 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hL x (f a) _, ih]

/-- **Equations (5.1)–(5.3) (`main.tex:558-619`)**: over a certified finite abelian group
`σ : G ≃+ 𝒟(d₁, …, dₖ)` with generators `g_i = σ⁻¹(e_i)` and structure constants
`c_{ij} = M(g_i, g_j)`, `M` is biadditive if and only if the order conditions
`d_i • c_{ij} = 0` and `d_j • c_{ij} = 0` hold and `M = rebuiltMul σ c`. -/
theorem biadditive_iff_rebuilt {G : Type*} [AddCommGroup G] {k : ℕ} {d : Fin k → ℕ}
    [∀ i, NeZero (d i)] (σ : G ≃+ TupleGroup d) (M : G → G → G) :
    let g : Fin k → G := fun i => σ.symm (unitVec d i)
    let c : Fin k → Fin k → G := fun i j => M (g i) (g j)
    IsBiadditive (· + ·) M ↔
      (∀ i j, d i • c i j = 0 ∧ d j • c i j = 0) ∧
      ∀ x y, M x y = rebuiltMul σ c x y := by
  intro g c
  have hσ_nsmul : ∀ (m : ℕ) (x : G), σ (m • x) = m • σ x := fun m x =>
    map_nsmul σ.toAddMonoidHom m x
  have hσ_sum : ∀ (s : Finset (Fin k)) (f : Fin k → G),
      σ (∑ i ∈ s, f i) = ∑ i ∈ s, σ (f i) := fun s f =>
    map_sum σ.toAddMonoidHom f s
  have hord_g : ∀ i : Fin k, d i • g i = 0 := fun i => by
    apply σ.injective
    rw [hσ_nsmul, σ.map_zero, σ.apply_symm_apply]
    funext j
    simp only [Pi.smul_apply, unitVec_apply, Pi.zero_apply]
    split_ifs with h
    · subst h; simp
    · simp
  have hrep : ∀ x : G, x = ∑ i : Fin k, (σ x i).val • g i := fun x => by
    apply σ.injective
    rw [hσ_sum]
    have hterm : ∀ i : Fin k, σ ((σ x i).val • g i) = (σ x i).val • unitVec d i := fun i => by
      rw [hσ_nsmul, σ.apply_symm_apply]
    simp_rw [hterm]
    exact tupleGroup_eq_sum_unitVec d (σ x)
  constructor
  · intro hbi
    refine ⟨fun i j => ⟨?_, ?_⟩, fun x y => ?_⟩
    · rw [← biadditive_nsmul_left hbi, hord_g i]
      simpa using biadditive_nsmul_left hbi 0 (g i) (g j)
    · rw [← biadditive_nsmul_right hbi, hord_g j]
      simpa using biadditive_nsmul_right hbi 0 (g i) (g j)
    · conv_lhs => rw [hrep x, hrep y]
      rw [biadditive_sum_left hbi]
      unfold rebuiltMul
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [biadditive_sum_right hbi]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [biadditive_nsmul_left hbi, biadditive_nsmul_right hbi, smul_comm, mul_nsmul]
  · rintro ⟨hord, heq⟩
    rw [isBiadditive_iff]
    constructor
    · intro x y z
      rw [heq, heq, heq]
      exact rebuiltMul_add_right σ c (fun i j => (hord i j).2) x y z
    · intro x y z
      rw [heq, heq, heq]
      exact rebuiltMul_add_left σ c (fun i j => (hord i j).1) x y z

private theorem sub_add_sub_comm_add {G : Type*} [AddCommGroup G] (a b c d : G) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc, add_assoc]
  congr 1
  rw [← add_assoc b, add_comm b (-c), add_assoc]

/-- **Associativity reduction to additive generators (`main.tex:644-671`)**:
once `M` is biadditive over an abelian group `G` generated by `g_1, …, g_k`, the associator
`F(x, y, z) = M (M x y) z - M x (M y z)` is triadditive, so `M` is associative on all triples iff
it is associative on all triples of generators. -/
theorem assoc_iff_generators {G : Type*} [AddCommGroup G] {k : ℕ} {d : Fin k → ℕ}
    [∀ i, NeZero (d i)] (σ : G ≃+ TupleGroup d) (M : G → G → G)
    (hbi : IsBiadditive (· + ·) M) :
    let g : Fin k → G := fun i => σ.symm (unitVec d i)
    (∀ x y z, M (M x y) z = M x (M y z)) ↔
      ∀ i j l : Fin k, M (M (g i) (g j)) (g l) = M (g i) (M (g j) (g l)) := by
  intro g
  have hL : ∀ a b c, M a (b + c) = M a b + M a c := hbi.left_distrib
  have hR : ∀ a b c, M (b + c) a = M b a + M c a := hbi.right_distrib
  constructor
  · intro hassoc i j l; exact hassoc (g i) (g j) (g l)
  · intro hgen x y z
    have hσ_nsmul : ∀ (m : ℕ) (u : G), σ (m • u) = m • σ u := fun m u =>
      map_nsmul σ.toAddMonoidHom m u
    have hσ_sum : ∀ (s : Finset (Fin k)) (f : Fin k → G),
        σ (∑ i ∈ s, f i) = ∑ i ∈ s, σ (f i) := fun s f =>
      map_sum σ.toAddMonoidHom f s
    have hrep : ∀ u : G, u = ∑ i : Fin k, (σ u i).val • g i := fun u => by
      apply σ.injective
      rw [hσ_sum]
      have hterm : ∀ i : Fin k, σ ((σ u i).val • g i) = (σ u i).val • unitVec d i := fun i => by
        rw [hσ_nsmul, σ.apply_symm_apply]
      simp_rw [hterm]
      exact tupleGroup_eq_sum_unitVec d (σ u)
    let F : G → G → G → G := fun a b c => M (M a b) c - M a (M b c)
    have hF_zero_iff : ∀ a b c, F a b c = 0 ↔ M (M a b) c = M a (M b c) := fun a b c => by
      dsimp only [F]; exact sub_eq_zero
    have hF1 : ∀ a₁ a₂ b c, F (a₁ + a₂) b c = F a₁ b c + F a₂ b c := fun a₁ a₂ b c => by
      simp only [F, hR b a₁ a₂, hR c (M a₁ b) (M a₂ b), hR (M b c) a₁ a₂]
      exact sub_add_sub_comm_add _ _ _ _
    have hF2 : ∀ a b₁ b₂ c, F a (b₁ + b₂) c = F a b₁ c + F a b₂ c := fun a b₁ b₂ c => by
      simp only [F, hL a b₁ b₂, hR c (M a b₁) (M a b₂), hR c b₁ b₂,
        hL a (M b₁ c) (M b₂ c)]
      exact sub_add_sub_comm_add _ _ _ _
    have hF3 : ∀ a b c₁ c₂, F a b (c₁ + c₂) = F a b c₁ + F a b c₂ := fun a b c₁ c₂ => by
      simp only [F, hL (M a b) c₁ c₂, hL b c₁ c₂, hL a (M b c₁) (M b c₂)]
      exact sub_add_sub_comm_add _ _ _ _
    have hF_nsmul1 : ∀ (m : ℕ) a b c, F (m • a) b c = m • F a b c := fun m a b c => by
      induction m with
      | zero =>
        have h0 : F 0 b c + F 0 b c = F 0 b c := by rw [← hF1, zero_add]
        simpa only [zero_smul] using add_right_cancel
          (by simpa using h0 : F 0 b c + F 0 b c = 0 + F 0 b c)
      | succ m ih => rw [succ_nsmul, hF1, ih, succ_nsmul]
    have hF_nsmul2 : ∀ (m : ℕ) a b c, F a (m • b) c = m • F a b c := fun m a b c => by
      induction m with
      | zero =>
        have h0 : F a 0 c + F a 0 c = F a 0 c := by rw [← hF2, zero_add]
        simpa only [zero_smul] using add_right_cancel
          (by simpa using h0 : F a 0 c + F a 0 c = 0 + F a 0 c)
      | succ m ih => rw [succ_nsmul, hF2, ih, succ_nsmul]
    have hF_nsmul3 : ∀ (m : ℕ) a b c, F a b (m • c) = m • F a b c := fun m a b c => by
      induction m with
      | zero =>
        have h0 : F a b 0 + F a b 0 = F a b 0 := by rw [← hF3, zero_add]
        simpa only [zero_smul] using add_right_cancel
          (by simpa using h0 : F a b 0 + F a b 0 = 0 + F a b 0)
      | succ m ih => rw [succ_nsmul, hF3, ih, succ_nsmul]
    have hF_sum1 : ∀ (s : Finset (Fin k)) (f : Fin k → G) b c,
        F (∑ i ∈ s, f i) b c = ∑ i ∈ s, F (f i) b c := by
      classical
      intro s f b c
      induction s using Finset.induction with
      | empty => simpa using hF_nsmul1 0 0 b c
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hF1, ih]
    have hF_sum2 : ∀ a (s : Finset (Fin k)) (f : Fin k → G) c,
        F a (∑ i ∈ s, f i) c = ∑ i ∈ s, F a (f i) c := by
      classical
      intro a s f c
      induction s using Finset.induction with
      | empty => simpa using hF_nsmul2 0 a 0 c
      | insert u s hu ih => rw [Finset.sum_insert hu, Finset.sum_insert hu, hF2, ih]
    have hF_sum3 : ∀ a b (s : Finset (Fin k)) (f : Fin k → G),
        F a b (∑ i ∈ s, f i) = ∑ i ∈ s, F a b (f i) := by
      classical
      intro a b s f
      induction s using Finset.induction with
      | empty => simpa using hF_nsmul3 0 a b 0
      | insert u s hu ih => rw [Finset.sum_insert hu, Finset.sum_insert hu, hF3, ih]
    rw [← hF_zero_iff]
    conv_lhs => rw [hrep x, hrep y, hrep z]
    rw [hF_sum1]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hF_nsmul1, hF_sum2]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    rw [hF_nsmul2, hF_sum3]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ => ?_)
    rw [hF_nsmul3, (hF_zero_iff _ _ _).mpr (hgen i j l), smul_zero]

end Papers.arxiv_2608_07272
