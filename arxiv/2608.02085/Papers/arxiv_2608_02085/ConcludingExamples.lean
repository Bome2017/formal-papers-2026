module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Jinlong Tang, Guoce Xin, Chen
   Zhang, "Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions",
   arXiv:2608.02085, https://arxiv.org/abs/2608.02085. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02085.PeriodBounds

/-!
# Concluding Counterexamples with Large Minimum Parts, Distinct Parts, and Collapse to Period 1

This module formalizes Examples 1–6 from Section 6 of Feihu Liu, Jinlong Tang, Guoce Xin, and Chen
Zhang, *Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions*
(`PeriodCollapseBeck5.tex`, `arXiv:2608.02085`):

1. **All parts greater than `1`**:
   * `concluding_example_one`: `[2, 2, 2, 2, 5, 9, 25]`, `j = 0`, actual period `225`, predicted
     period `450`.
   * `concluding_example_two`: `[2, 2, 2, 2, 9, 9, 29]`, `j = 0`, actual period `261`, predicted
     period `522`.
2. **Pairwise distinct parts (`Nodup`) and all parts greater than `1`**:
   * `concluding_example_three`: `[2, 3, 4, 5, 6, 10, 14, 57]`, `j = 1`, actual period `15`,
     predicted period `30`.
   * `concluding_example_four`: `[2, 3, 6, 7, 10, 11, 14, 22, 97]`, `j = 1`, actual period `231`,
     predicted period `462`.
3. **Other period-collapse ratios (ratio `3`, collapsing to minimum period `1`)**:
   * `concluding_example_five`: `[3, 9, 27, 30, 132, 255, 1299]`, `listGcd = 3`, `j = 2`, actual
     period `1`, predicted period `3`.
   * `concluding_example_six`: `[3, 3, 3, 15, 21, 30, 90, 477]`, `listGcd = 3`, `j = 3`, actual
     period `1`, predicted period `3`.

## Main declarations

* `Papers.arxiv_2608_02085.concluding_example_one`
* `Papers.arxiv_2608_02085.concluding_example_two`
* `Papers.arxiv_2608_02085.concluding_example_three`
* `Papers.arxiv_2608_02085.concluding_example_four`
* `Papers.arxiv_2608_02085.concluding_example_five`
* `Papers.arxiv_2608_02085.concluding_example_six`

## Source correspondence

Corresponds to `PeriodCollapseBeck5.tex` (Section 6, lines
1034–1053).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02085

open scoped Finset BigOperators

private lemma sum_fin_list (a : List ℕ) (f : ℕ → ℂ) :
    (∑ i : Fin a.length, f a[i]) = (a.map f).sum := by
  induction a with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.sum_cons]
    refine (Fin.sum_univ_succ (n := rest.length)
      fun i : Fin (x :: rest).length ↦ f (x :: rest)[i]).trans ?_
    change f x + (∑ i : Fin rest.length, f rest[i]) = f x + (rest.map f).sum
    rw [ih]

private lemma coeff_logDeriv_phiFun_of_forall_pow_eq_one {a : List ℕ}
    (ha : ∀ x ∈ a, 0 < x) {ζ : ℂ} (hpow : ∀ x ∈ a, ζ ^ x = 1) :
    PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv (phiFun a ζ)) 0) =
        (a.map fun x : ℕ ↦ (x : ℂ)).sum / 2 ∧
      PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv (phiFun a ζ)) 0) =
        -(a.map fun x : ℕ ↦ (x : ℂ) ^ 2).sum / 12 ∧
      PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv (phiFun a ζ)) 0) = 0 ∧
      PowerSeries.coeff 3 (TauCeti.taylorSeries (logDeriv (phiFun a ζ)) 0) =
        (a.map fun x : ℕ ↦ (x : ℂ) ^ 4).sum / 720 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_taylorSeries_logDeriv_phiFun ha ζ 0, ← sum_fin_list, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem : a[i] ∈ a := List.getElem_mem i.isLt
    rw [coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (ha _ hmem) (hpow _ hmem),
      div_eq_mul_inv]
  · rw [coeff_taylorSeries_logDeriv_phiFun ha ζ 1, ← sum_fin_list, div_eq_mul_inv, neg_mul,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem : a[i] ∈ a := List.getElem_mem i.isLt
    rw [coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (ha _ hmem) (hpow _ hmem),
      div_eq_mul_inv, neg_mul]
  · rw [coeff_taylorSeries_logDeriv_phiFun ha ζ 2]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmem : a[i] ∈ a := List.getElem_mem i.isLt
    exact coeff_two_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (ha _ hmem) (hpow _ hmem)
  · rw [coeff_taylorSeries_logDeriv_phiFun ha ζ 3, ← sum_fin_list, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem : a[i] ∈ a := List.getElem_mem i.isLt
    rw [coeff_three_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (ha _ hmem) (hpow _ hmem),
      div_eq_mul_inv]

private lemma minPeriodZ_dvd_of_only_neg_one {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (hne : a ≠ [])
    {j d : ℕ} (hj : j < a.length) (hmult2 : divMultiplicity a 2 = j + 4)
    (honly2 : ∀ ζ ∈ muFinset (listLcm a), j < divMultiplicity a (orderOf ζ) → ¬ orderOf ζ ∣ d →
      orderOf ζ = 2)
    (hsum : let l0 := (a.map fun x : ℕ ↦ (x : ℂ)).sum / 2
      let l1 := (a.map fun x : ℕ ↦
        if 2 ∣ x then -((x : ℂ) ^ 2 / 12) else -((x : ℂ) ^ 2 / 4)).sum
      l0 ^ 3 + 3 * l0 * l1 = 0) :
    minPeriodZ (restrictedPartitionCoeff a j) ∣ d := by
  refine minPeriodZ_restrictedPartitionCoeff_dvd_of_forall_zero ha hne hj
    fun ζ hζ hdiv hndvd ↦ ?_
  have hord2 : orderOf ζ = 2 := honly2 ζ hζ hdiv hndvd
  rw [hord2, hmult2, eq_neg_one_of_orderOf_eq_two hord2, show j + 4 - 1 - j = 3 by omega,
    coeff_taylorSeries_three_eq (analyticAt_phiFun_zero ha (-1)) (phiFun_zero_ne_zero ha (-1))]
  obtain ⟨hl0, hl1, hl2⟩ := coeff_logDeriv_phiFun_neg_one ha
  rw [hl0, hl1, hl2]
  dsimp only at hsum
  linear_combination (phiFun a (-1) 0 / 6) * hsum

private lemma coeff_four_phiFun_eq_zero_of_dvd_three {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (ha3 : ∀ x ∈ a, 3 ∣ x) {ζ : ℂ} (hord3 : orderOf ζ = 3)
    (hsum : let l0 := (a.map fun x : ℕ ↦ (x : ℂ)).sum / 2
      let l1 := -(a.map fun x : ℕ ↦ (x : ℂ) ^ 2).sum / 12
      let l3 := (a.map fun x : ℕ ↦ (x : ℂ) ^ 4).sum / 720
      l0 ^ 4 + 6 * l0 ^ 2 * l1 + 3 * l1 ^ 2 + 6 * l3 = 0) :
    PowerSeries.coeff 4 (TauCeti.taylorSeries (phiFun a ζ) 0) = 0 := by
  have hζ3 : ζ ^ 3 = 1 := by rw [← hord3]; exact pow_orderOf_eq_one ζ
  have hpow : ∀ x ∈ a, ζ ^ x = 1 := fun x hx ↦ by
    obtain ⟨k, rfl⟩ := ha3 x hx
    rw [pow_mul, hζ3, one_pow]
  obtain ⟨hl0, hl1, hl2, hl3⟩ := coeff_logDeriv_phiFun_of_forall_pow_eq_one ha hpow
  rw [coeff_taylorSeries_four_eq (analyticAt_phiFun_zero ha ζ) (phiFun_zero_ne_zero ha ζ),
    hl0, hl1, hl2, hl3]
  dsimp only at hsum
  linear_combination (phiFun a ζ 0 / 24) * hsum

private lemma divMultiplicity_exampleFive_le {m : ℕ}
    (hm : 2 < divMultiplicity [3, 9, 27, 30, 132, 255, 1299] m) : m ≤ 27 := by
  by_contra hgt
  have hlt27 : 27 < m := Nat.lt_of_not_le hgt
  have h1 : divMultiplicity [3, 9, 27] m = 0 := by
    refine divMultiplicity_eq_zero_of_lt (by decide) fun x hx ↦ ?_
    have hxle : x ≤ 27 := (by decide : ∀ y ∈ ([3, 9, 27] : List ℕ), y ≤ 27) x hx
    omega
  have hsplit : ([3, 9, 27, 30, 132, 255, 1299] : List ℕ) =
      [3, 9, 27] ++ [30, 132, 255, 1299] := rfl
  rw [hsplit, divMultiplicity_append, h1, zero_add] at hm
  simp only [divMultiplicity_cons, divMultiplicity_nil, add_zero] at hm
  by_cases h30 : m ∣ 30 <;> by_cases h132 : m ∣ 132 <;> by_cases h255 : m ∣ 255
  · have h6 : m ≤ 6 := Nat.le_of_dvd (by norm_num)
      ((Nat.dvd_gcd h30 h132).trans (by norm_num : Nat.gcd 30 132 ∣ 6))
    omega
  · have h6 : m ≤ 6 := Nat.le_of_dvd (by norm_num)
      ((Nat.dvd_gcd h30 h132).trans (by norm_num : Nat.gcd 30 132 ∣ 6))
    omega
  · have h15 : m ≤ 15 := Nat.le_of_dvd (by norm_num)
      ((Nat.dvd_gcd h30 h255).trans (by norm_num : Nat.gcd 30 255 ∣ 15))
    omega
  · simp only [h30, h132, h255, ↓reduceIte] at hm
    split_ifs at hm <;> omega
  · have h3 : m ≤ 3 := Nat.le_of_dvd (by norm_num)
      ((Nat.dvd_gcd h132 h255).trans (by norm_num : Nat.gcd 132 255 ∣ 3))
    omega
  · simp only [h30, h132, h255, ↓reduceIte] at hm
    split_ifs at hm <;> omega
  · simp only [h30, h132, h255, ↓reduceIte] at hm
    split_ifs at hm <;> omega
  · simp only [h30, h132, h255, ↓reduceIte] at hm
    split_ifs at hm <;> omega

private lemma divMultiplicity_exampleSix_le {m : ℕ}
    (hm : 3 < divMultiplicity [3, 3, 3, 15, 21, 30, 90, 477] m) : m ≤ 30 := by
  by_contra hgt
  have hlt30 : 30 < m := Nat.lt_of_not_le hgt
  have h1 : divMultiplicity [3, 3, 3, 15, 21, 30] m = 0 := by
    refine divMultiplicity_eq_zero_of_lt (by decide) fun x hx ↦ ?_
    have hxle : x ≤ 30 := (by decide : ∀ y ∈ ([3, 3, 3, 15, 21, 30] : List ℕ), y ≤ 30) x hx
    omega
  have h2 : divMultiplicity [90, 477] m ≤ 2 := divMultiplicity_le_length [90, 477] m
  have hsplit : ([3, 3, 3, 15, 21, 30, 90, 477] : List ℕ) =
      [3, 3, 3, 15, 21, 30] ++ [90, 477] := rfl
  rw [hsplit, divMultiplicity_append, h1] at hm
  omega

/-- Period-collapse witness with all parts strictly greater than `1`: for
`a = [2, 2, 2, 2, 5, 9, 25]` and `j = 0`, we have `∀ x ∈ a, 1 < x`,
`minPeriodZ (restrictedPartitionCoeff a 0) = 225`, and `bswPredictedPeriod a 0 = 450`. -/
theorem concluding_example_one :
    let a : List ℕ := [2, 2, 2, 2, 5, 9, 25]
    (∀ x ∈ a, 1 < x) ∧ minPeriodZ (restrictedPartitionCoeff a 0) = 225 ∧
      bswPredictedPeriod a 0 = 450 := by
  intro a
  have hgt1 : ∀ x ∈ a, 1 < x := by decide
  have ha : ∀ x ∈ a, 0 < x := fun x hx ↦ lt_trans zero_lt_one (hgt1 x hx)
  have hne : a ≠ [] := by decide
  have hpred : bswPredictedPeriod a 0 = 450 := by
    rw [bswPredictedPeriod_zero_eq_listLcm ha]
    decide
  have hlow : bswLowerBoundPeriod a 0 = 225 := by
    have hS : ∀ m : ℕ, m ∈ ({3, 5, 9, 25} : Finset ℕ) ↔
        0 < m ∧ 0 + 1 ≤ divMultiplicity a m ∧ divMultiplicity a m ≤ 0 + 2 := fun m ↦ by
      constructor
      · intro hm
        have hdec : ∀ k ∈ ({3, 5, 9, 25} : Finset ℕ),
            0 < k ∧ 1 ≤ divMultiplicity a k ∧ divMultiplicity a k ≤ 2 := by decide
        exact hdec m hm
      · rintro ⟨hm0, hlo, hhi⟩
        obtain ⟨x, hx, hmx⟩ :=
          (divMultiplicity_pos_iff a m).mp (by omega : 0 < divMultiplicity a m)
        have hmle : m ≤ 25 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
        have hdec : ∀ k ∈ Finset.Icc 1 25,
            1 ≤ divMultiplicity a k → divMultiplicity a k ≤ 2 →
              k ∈ ({3, 5, 9, 25} : Finset ℕ) := by decide
        exact hdec m (Finset.mem_Icc.mpr ⟨hm0, hmle⟩) hlo hhi
    rw [bswLowerBoundPeriod_eq_lcm_of_finset ha hS]
    decide
  have h225_dvd : 225 ∣ minPeriodZ (restrictedPartitionCoeff a 0) := by
    rw [← hlow]
    exact (period_sandwich ha hne (by decide)).1
  have hdvd_225 : minPeriodZ (restrictedPartitionCoeff a 0) ∣ 225 := by
    refine minPeriodZ_dvd_of_only_neg_one ha hne (by decide) (by decide) ?_ ?_
    · intro ζ hζ hdiv hndvd
      have hord_pos : 0 < orderOf ζ := orderOf_pos_of_mem_muFinset (listLcm_pos ha) hζ
      obtain ⟨x, hx, hmx⟩ := (divMultiplicity_pos_iff a (orderOf ζ)).mp hdiv
      have hmle : orderOf ζ ≤ 25 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
      have hdec : ∀ k ∈ Finset.Icc 1 25, 0 < divMultiplicity a k → ¬ k ∣ 225 → k = 2 := by decide
      exact hdec (orderOf ζ) (Finset.mem_Icc.mpr ⟨hord_pos, hmle⟩) hdiv hndvd
    · simp only [a, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      norm_num
  exact ⟨hgt1, Nat.dvd_antisymm hdvd_225 h225_dvd, hpred⟩

/-- Period-collapse witness with all parts strictly greater than `1`: for
`a = [2, 2, 2, 2, 9, 9, 29]` and `j = 0`, we have `∀ x ∈ a, 1 < x`,
`minPeriodZ (restrictedPartitionCoeff a 0) = 261`, and `bswPredictedPeriod a 0 = 522`. -/
theorem concluding_example_two :
    let a : List ℕ := [2, 2, 2, 2, 9, 9, 29]
    (∀ x ∈ a, 1 < x) ∧ minPeriodZ (restrictedPartitionCoeff a 0) = 261 ∧
      bswPredictedPeriod a 0 = 522 := by
  intro a
  have hgt1 : ∀ x ∈ a, 1 < x := by decide
  have ha : ∀ x ∈ a, 0 < x := fun x hx ↦ lt_trans zero_lt_one (hgt1 x hx)
  have hne : a ≠ [] := by decide
  have hpred : bswPredictedPeriod a 0 = 522 := by
    rw [bswPredictedPeriod_zero_eq_listLcm ha]
    decide
  have hlow : bswLowerBoundPeriod a 0 = 261 := by
    have hS : ∀ m : ℕ, m ∈ ({3, 9, 29} : Finset ℕ) ↔
        0 < m ∧ 0 + 1 ≤ divMultiplicity a m ∧ divMultiplicity a m ≤ 0 + 2 := fun m ↦ by
      constructor
      · intro hm
        have hdec : ∀ k ∈ ({3, 9, 29} : Finset ℕ),
            0 < k ∧ 1 ≤ divMultiplicity a k ∧ divMultiplicity a k ≤ 2 := by decide
        exact hdec m hm
      · rintro ⟨hm0, hlo, hhi⟩
        obtain ⟨x, hx, hmx⟩ :=
          (divMultiplicity_pos_iff a m).mp (by omega : 0 < divMultiplicity a m)
        have hmle : m ≤ 29 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
        have hdec : ∀ k ∈ Finset.Icc 1 29,
            1 ≤ divMultiplicity a k → divMultiplicity a k ≤ 2 →
              k ∈ ({3, 9, 29} : Finset ℕ) := by decide
        exact hdec m (Finset.mem_Icc.mpr ⟨hm0, hmle⟩) hlo hhi
    rw [bswLowerBoundPeriod_eq_lcm_of_finset ha hS]
    decide
  have h261_dvd : 261 ∣ minPeriodZ (restrictedPartitionCoeff a 0) := by
    rw [← hlow]
    exact (period_sandwich ha hne (by decide)).1
  have hdvd_261 : minPeriodZ (restrictedPartitionCoeff a 0) ∣ 261 := by
    refine minPeriodZ_dvd_of_only_neg_one ha hne (by decide) (by decide) ?_ ?_
    · intro ζ hζ hdiv hndvd
      have hord_pos : 0 < orderOf ζ := orderOf_pos_of_mem_muFinset (listLcm_pos ha) hζ
      obtain ⟨x, hx, hmx⟩ := (divMultiplicity_pos_iff a (orderOf ζ)).mp hdiv
      have hmle : orderOf ζ ≤ 29 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
      have hdec : ∀ k ∈ Finset.Icc 1 29, 0 < divMultiplicity a k → ¬ k ∣ 261 → k = 2 := by decide
      exact hdec (orderOf ζ) (Finset.mem_Icc.mpr ⟨hord_pos, hmle⟩) hdiv hndvd
    · simp only [a, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      norm_num
  exact ⟨hgt1, Nat.dvd_antisymm hdvd_261 h261_dvd, hpred⟩

/-- Distinct-parts period-collapse witness with all parts strictly greater than `1`: for
`a = [2, 3, 4, 5, 6, 10, 14, 57]` and `j = 1`, we have `a.Nodup`, `∀ x ∈ a, 1 < x`,
`minPeriodZ (restrictedPartitionCoeff a 1) = 15`, and `bswPredictedPeriod a 1 = 30`. -/
theorem concluding_example_three :
    let a : List ℕ := [2, 3, 4, 5, 6, 10, 14, 57]
    a.Nodup ∧ (∀ x ∈ a, 1 < x) ∧ minPeriodZ (restrictedPartitionCoeff a 1) = 15 ∧
      bswPredictedPeriod a 1 = 30 := by
  intro a
  have hnodup : a.Nodup := by decide
  have hgt1 : ∀ x ∈ a, 1 < x := by decide
  have ha : ∀ x ∈ a, 0 < x := fun x hx ↦ lt_trans zero_lt_one (hgt1 x hx)
  have hne : a ≠ [] := by decide
  have hpred : bswPredictedPeriod a 1 = 30 := by
    have hS : ∀ m : ℕ, m ∈ ({1, 2, 3, 5} : Finset ℕ) ↔ 0 < m ∧ 1 < divMultiplicity a m :=
      fun m ↦ by
      constructor
      · intro hm
        have hdec : ∀ k ∈ ({1, 2, 3, 5} : Finset ℕ), 0 < k ∧ 1 < divMultiplicity a k := by decide
        exact hdec m hm
      · rintro ⟨hm0, hgt⟩
        obtain ⟨x, hx, hmx⟩ :=
          (divMultiplicity_pos_iff a m).mp (by omega : 0 < divMultiplicity a m)
        have hmle : m ≤ 57 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
        have hdec : ∀ k ∈ Finset.Icc 1 57,
            1 < divMultiplicity a k → k ∈ ({1, 2, 3, 5} : Finset ℕ) := by decide
        exact hdec m (Finset.mem_Icc.mpr ⟨hm0, hmle⟩) hgt
    rw [bswPredictedPeriod_eq_lcm_of_finset ha hS]
    decide
  have hlow : bswLowerBoundPeriod a 1 = 15 := by
    have hS : ∀ m : ℕ, m ∈ ({3, 5} : Finset ℕ) ↔
        0 < m ∧ 1 + 1 ≤ divMultiplicity a m ∧ divMultiplicity a m ≤ 1 + 2 := fun m ↦ by
      constructor
      · intro hm
        have hdec : ∀ k ∈ ({3, 5} : Finset ℕ),
            0 < k ∧ 2 ≤ divMultiplicity a k ∧ divMultiplicity a k ≤ 3 := by decide
        exact hdec m hm
      · rintro ⟨hm0, hlo, hhi⟩
        obtain ⟨x, hx, hmx⟩ :=
          (divMultiplicity_pos_iff a m).mp (by omega : 0 < divMultiplicity a m)
        have hmle : m ≤ 57 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
        have hdec : ∀ k ∈ Finset.Icc 1 57,
            2 ≤ divMultiplicity a k → divMultiplicity a k ≤ 3 →
              k ∈ ({3, 5} : Finset ℕ) := by decide
        exact hdec m (Finset.mem_Icc.mpr ⟨hm0, hmle⟩) hlo hhi
    rw [bswLowerBoundPeriod_eq_lcm_of_finset ha hS]
    decide
  have h15_dvd : 15 ∣ minPeriodZ (restrictedPartitionCoeff a 1) := by
    rw [← hlow]
    exact (period_sandwich ha hne (by decide)).1
  have hdvd_15 : minPeriodZ (restrictedPartitionCoeff a 1) ∣ 15 := by
    refine minPeriodZ_dvd_of_only_neg_one ha hne (by decide) (by decide) ?_ ?_
    · intro ζ hζ hdiv hndvd
      have hord_pos : 0 < orderOf ζ := orderOf_pos_of_mem_muFinset (listLcm_pos ha) hζ
      obtain ⟨x, hx, hmx⟩ :=
        (divMultiplicity_pos_iff a (orderOf ζ)).mp (by omega : 0 < divMultiplicity a (orderOf ζ))
      have hmle : orderOf ζ ≤ 57 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
      have hdec : ∀ k ∈ Finset.Icc 1 57, 1 < divMultiplicity a k → ¬ k ∣ 15 → k = 2 := by decide
      exact hdec (orderOf ζ) (Finset.mem_Icc.mpr ⟨hord_pos, hmle⟩) hdiv hndvd
    · simp only [a, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      norm_num
  exact ⟨hnodup, hgt1, Nat.dvd_antisymm hdvd_15 h15_dvd, hpred⟩

/-- Distinct-parts period-collapse witness with all parts strictly greater than `1`: for
`a = [2, 3, 6, 7, 10, 11, 14, 22, 97]` and `j = 1`, we have `a.Nodup`, `∀ x ∈ a, 1 < x`,
`minPeriodZ (restrictedPartitionCoeff a 1) = 231`, and `bswPredictedPeriod a 1 = 462`. -/
theorem concluding_example_four :
    let a : List ℕ := [2, 3, 6, 7, 10, 11, 14, 22, 97]
    a.Nodup ∧ (∀ x ∈ a, 1 < x) ∧ minPeriodZ (restrictedPartitionCoeff a 1) = 231 ∧
      bswPredictedPeriod a 1 = 462 := by
  intro a
  have hnodup : a.Nodup := by decide
  have hgt1 : ∀ x ∈ a, 1 < x := by decide
  have ha : ∀ x ∈ a, 0 < x := fun x hx ↦ lt_trans zero_lt_one (hgt1 x hx)
  have hne : a ≠ [] := by decide
  have hpred : bswPredictedPeriod a 1 = 462 := by
    have hS : ∀ m : ℕ, m ∈ ({1, 2, 3, 7, 11} : Finset ℕ) ↔ 0 < m ∧ 1 < divMultiplicity a m :=
      fun m ↦ by
      constructor
      · intro hm
        have hdec : ∀ k ∈ ({1, 2, 3, 7, 11} : Finset ℕ),
            0 < k ∧ 1 < divMultiplicity a k := by decide
        exact hdec m hm
      · rintro ⟨hm0, hgt⟩
        obtain ⟨x, hx, hmx⟩ :=
          (divMultiplicity_pos_iff a m).mp (by omega : 0 < divMultiplicity a m)
        have hmle : m ≤ 97 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
        have hdec : ∀ k ∈ Finset.Icc 1 97,
            1 < divMultiplicity a k → k ∈ ({1, 2, 3, 7, 11} : Finset ℕ) := by decide
        exact hdec m (Finset.mem_Icc.mpr ⟨hm0, hmle⟩) hgt
    rw [bswPredictedPeriod_eq_lcm_of_finset ha hS]
    decide
  have hlow : bswLowerBoundPeriod a 1 = 231 := by
    have hS : ∀ m : ℕ, m ∈ ({3, 7, 11} : Finset ℕ) ↔
        0 < m ∧ 1 + 1 ≤ divMultiplicity a m ∧ divMultiplicity a m ≤ 1 + 2 := fun m ↦ by
      constructor
      · intro hm
        have hdec : ∀ k ∈ ({3, 7, 11} : Finset ℕ),
            0 < k ∧ 2 ≤ divMultiplicity a k ∧ divMultiplicity a k ≤ 3 := by decide
        exact hdec m hm
      · rintro ⟨hm0, hlo, hhi⟩
        obtain ⟨x, hx, hmx⟩ :=
          (divMultiplicity_pos_iff a m).mp (by omega : 0 < divMultiplicity a m)
        have hmle : m ≤ 97 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
        have hdec : ∀ k ∈ Finset.Icc 1 97,
            2 ≤ divMultiplicity a k → divMultiplicity a k ≤ 3 →
              k ∈ ({3, 7, 11} : Finset ℕ) := by decide
        exact hdec m (Finset.mem_Icc.mpr ⟨hm0, hmle⟩) hlo hhi
    rw [bswLowerBoundPeriod_eq_lcm_of_finset ha hS]
    decide
  have h231_dvd : 231 ∣ minPeriodZ (restrictedPartitionCoeff a 1) := by
    rw [← hlow]
    exact (period_sandwich ha hne (by decide)).1
  have hdvd_231 : minPeriodZ (restrictedPartitionCoeff a 1) ∣ 231 := by
    refine minPeriodZ_dvd_of_only_neg_one ha hne (by decide) (by decide) ?_ ?_
    · intro ζ hζ hdiv hndvd
      have hord_pos : 0 < orderOf ζ := orderOf_pos_of_mem_muFinset (listLcm_pos ha) hζ
      obtain ⟨x, hx, hmx⟩ :=
        (divMultiplicity_pos_iff a (orderOf ζ)).mp (by omega : 0 < divMultiplicity a (orderOf ζ))
      have hmle : orderOf ζ ≤ 97 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
      have hdec : ∀ k ∈ Finset.Icc 1 97,
          1 < divMultiplicity a k → ¬ k ∣ 231 → k = 2 := by decide
      exact hdec (orderOf ζ) (Finset.mem_Icc.mpr ⟨hord_pos, hmle⟩) hdiv hndvd
    · simp only [a, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      norm_num
  exact ⟨hnodup, hgt1, Nat.dvd_antisymm hdvd_231 h231_dvd, hpred⟩

/-- Factor-`3` period-collapse witness: for `a = [3, 9, 27, 30, 132, 255, 1299]` and `j = 2`,
we have `listGcd a = 3`, `minPeriodZ (restrictedPartitionCoeff a 2) = 1`, and
`bswPredictedPeriod a 2 = 3`. -/
theorem concluding_example_five :
    let a : List ℕ := [3, 9, 27, 30, 132, 255, 1299]
    listGcd a = 3 ∧ minPeriodZ (restrictedPartitionCoeff a 2) = 1 ∧
      bswPredictedPeriod a 2 = 3 := by
  intro a
  have hgcd : listGcd a = 3 := by decide
  have ha : ∀ x ∈ a, 0 < x := by decide
  have ha3 : ∀ x ∈ a, 3 ∣ x := by decide
  have hne : a ≠ [] := by decide
  have hpred : bswPredictedPeriod a 2 = 3 := by
    have hS : ∀ m : ℕ, m ∈ ({1, 3} : Finset ℕ) ↔ 0 < m ∧ 2 < divMultiplicity a m := fun m ↦ by
      constructor
      · intro hm
        have hdec : ∀ k ∈ ({1, 3} : Finset ℕ), 0 < k ∧ 2 < divMultiplicity a k := by decide
        exact hdec m hm
      · rintro ⟨hm0, hgt⟩
        have hm27 : m ≤ 27 := divMultiplicity_exampleFive_le hgt
        have hdec : ∀ k ∈ Finset.Icc 1 27,
            2 < divMultiplicity a k → k ∈ ({1, 3} : Finset ℕ) := by decide
        exact hdec m (Finset.mem_Icc.mpr ⟨hm0, hm27⟩) hgt
    rw [bswPredictedPeriod_eq_lcm_of_finset ha hS]
    decide
  have hdvd_1 : minPeriodZ (restrictedPartitionCoeff a 2) ∣ 1 := by
    refine minPeriodZ_restrictedPartitionCoeff_dvd_of_forall_zero ha hne (by decide)
      fun ζ hζ hdiv hndvd ↦ ?_
    have hord_pos : 0 < orderOf ζ := orderOf_pos_of_mem_muFinset (listLcm_pos ha) hζ
    have hm27 : orderOf ζ ≤ 27 := divMultiplicity_exampleFive_le hdiv
    have hord3 : orderOf ζ = 3 := by
      have hdec : ∀ k ∈ Finset.Icc 1 27, 2 < divMultiplicity a k → ¬ k ∣ 1 → k = 3 := by decide
      exact hdec (orderOf ζ) (Finset.mem_Icc.mpr ⟨hord_pos, hm27⟩) hdiv hndvd
    have hmult3 : divMultiplicity a (orderOf ζ) = 7 := by rw [hord3]; decide
    rw [hmult3]
    simp only [Nat.reduceSub]
    refine coeff_four_phiFun_eq_zero_of_dvd_three ha ha3 hord3 ?_
    simp only [a, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
  exact ⟨hgcd, Nat.dvd_one.mp hdvd_1, hpred⟩

/-- Factor-`3` period-collapse witness: for `a = [3, 3, 3, 15, 21, 30, 90, 477]` and `j = 3`,
we have `listGcd a = 3`, `minPeriodZ (restrictedPartitionCoeff a 3) = 1`, and
`bswPredictedPeriod a 3 = 3`. -/
theorem concluding_example_six :
    let a : List ℕ := [3, 3, 3, 15, 21, 30, 90, 477]
    listGcd a = 3 ∧ minPeriodZ (restrictedPartitionCoeff a 3) = 1 ∧
      bswPredictedPeriod a 3 = 3 := by
  intro a
  have hgcd : listGcd a = 3 := by decide
  have ha : ∀ x ∈ a, 0 < x := by decide
  have ha3 : ∀ x ∈ a, 3 ∣ x := by decide
  have hne : a ≠ [] := by decide
  have hpred : bswPredictedPeriod a 3 = 3 := by
    have hS : ∀ m : ℕ, m ∈ ({1, 3} : Finset ℕ) ↔ 0 < m ∧ 3 < divMultiplicity a m := fun m ↦ by
      constructor
      · intro hm
        have hdec : ∀ k ∈ ({1, 3} : Finset ℕ), 0 < k ∧ 3 < divMultiplicity a k := by decide
        exact hdec m hm
      · rintro ⟨hm0, hgt⟩
        have hm30 : m ≤ 30 := divMultiplicity_exampleSix_le hgt
        have hdec : ∀ k ∈ Finset.Icc 1 30,
            3 < divMultiplicity a k → k ∈ ({1, 3} : Finset ℕ) := by decide
        exact hdec m (Finset.mem_Icc.mpr ⟨hm0, hm30⟩) hgt
    rw [bswPredictedPeriod_eq_lcm_of_finset ha hS]
    decide
  have hdvd_1 : minPeriodZ (restrictedPartitionCoeff a 3) ∣ 1 := by
    refine minPeriodZ_restrictedPartitionCoeff_dvd_of_forall_zero ha hne (by decide)
      fun ζ hζ hdiv hndvd ↦ ?_
    have hord_pos : 0 < orderOf ζ := orderOf_pos_of_mem_muFinset (listLcm_pos ha) hζ
    have hm30 : orderOf ζ ≤ 30 := divMultiplicity_exampleSix_le hdiv
    have hord3 : orderOf ζ = 3 := by
      have hdec : ∀ k ∈ Finset.Icc 1 30, 3 < divMultiplicity a k → ¬ k ∣ 1 → k = 3 := by decide
      exact hdec (orderOf ζ) (Finset.mem_Icc.mpr ⟨hord_pos, hm30⟩) hdiv hndvd
    have hmult3 : divMultiplicity a (orderOf ζ) = 8 := by rw [hord3]; decide
    rw [hmult3]
    simp only [Nat.reduceSub]
    refine coeff_four_phiFun_eq_zero_of_dvd_three ha ha3 hord3 ?_
    simp only [a, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
  exact ⟨hgcd, Nat.dvd_one.mp hdvd_1, hpred⟩

end Papers.arxiv_2608_02085
