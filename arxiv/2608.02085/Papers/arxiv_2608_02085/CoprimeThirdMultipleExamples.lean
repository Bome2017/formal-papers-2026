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
# Coprime Third-Multiple Counterexamples

This module formalizes Section 6, Examples 7 and 8 of Feihu Liu, Jinlong Tang, Guoce Xin, and Chen
Zhang, *Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions*
(`PeriodCollapseBeck5.tex`, `arXiv:2608.02085`), together with
erratum witnesses for the typographical error in lines 1058 and 1060:

1. **Example 7 (`ex7List`)**: a 31-part tuple with `listGcd ex7List = 1`, actual minimum period
   `minPeriodZ (restrictedPartitionCoeff ex7List 0) = 3203200`, and Beck–Sam–Woods predicted
   period `bswPredictedPeriod ex7List 0 = 9609600 = 3 * 3203200`.
2. **Example 8 (`ex8List`)**: a 31-part tuple with `listGcd ex8List = 1`, actual minimum period
   `minPeriodZ (restrictedPartitionCoeff ex8List 0) = 8688680`, and Beck–Sam–Woods predicted
   period `bswPredictedPeriod ex8List 0 = 26066040 = 3 * 8688680`.

## Main declarations

* `Papers.arxiv_2608_02085.ex7List`, `ex7List_def`, `ex8List`, `ex8List_def`: the two 31-part
  coprime counterexample tuples.
* `Papers.arxiv_2608_02085.concluding_example_seven`,
  `Papers.arxiv_2608_02085.concluding_example_eight`: verification of `listGcd = 1`, exact
  minimum period `per(c_0)`, and predicted period `p_0 = 3 * per(c_0)` for Examples 7 and 8.
* `Papers.arxiv_2608_02085.concluding_example_seven_erratum_witness`,
  `Papers.arxiv_2608_02085.concluding_example_eight_erratum_witness`: formal refutations of the
  literal equations `p_0 = 3 c_0(k)` printed in the source.

## Source correspondence

Corresponds to `PeriodCollapseBeck5.tex` (Section 6, lines
1054–1061):
* Example 7 (lines 1057–1058): `ex7List`, `concluding_example_seven`,
  `concluding_example_seven_erratum_witness`.
* Example 8 (lines 1059–1060): `ex8List`, `concluding_example_eight`,
  `concluding_example_eight_erratum_witness`.

## Formalization Notes

In `PeriodCollapseBeck5.tex` (Section 6, lines 1058 and 1060), the authors write
`$p_0 = 9609600 = 3 c_0(k)$` and `$p_0 = 26066040 = 3 c_0(k)$`. Both occurrences of `$3 c_0(k)$`
are typographical errors for `$3 \per(c_0)$`, since `c_0(k)` is a periodic function of minimum
period `3203200` (resp. `8688680`) rather than a constant function equal to `3203200` (resp.
`8688680`). Both literal equations are refuted in `concluding_example_seven_erratum_witness` and
`concluding_example_eight_erratum_witness`.
-/

public section

namespace Papers.arxiv_2608_02085

open scoped BigOperators

/-- The 31-part tuple for the seventh concluding example. -/
def ex7List : List ℕ :=
  [3, 3, 3, 3, 4, 70, 325, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 8, 8, 11, 14, 14, 14, 14,
    26, 50, 128]

/-- Definitional formula for `ex7List`. -/
@[simp]
theorem ex7List_def :
    ex7List =
      [3, 3, 3, 3, 4, 70, 325, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 8, 8, 11, 14, 14, 14, 14,
        26, 50, 128] := by
  rfl

/-- The 31-part tuple for the eighth concluding example. -/
def ex8List : List ℕ :=
  [3, 3, 3, 3, 4, 130, 520, 2, 2, 5, 5, 5, 5, 5, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 11, 11, 11, 11,
    62, 77, 245]

/-- Definitional formula for `ex8List`. -/
@[simp]
theorem ex8List_def :
    ex8List =
      [3, 3, 3, 3, 4, 130, 520, 2, 2, 5, 5, 5, 5, 5, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 11, 11, 11, 11,
        62, 77, 245] := by
  rfl

private def n0Const (m : ℕ) : ℤ :=
  if m % 3 = 0 then 3 * (m : ℤ)
  else if m % 3 = 1 then 2 * (m : ℤ)
  else 4 * (m : ℤ)

private def n0Omega (m : ℕ) : ℤ :=
  if m % 3 = 0 then 0
  else if m % 3 = 1 then -(m : ℤ)
  else (m : ℤ)

private def n1 (m : ℕ) : ℤ :=
  if m % 3 = 0 then -((m : ℤ) ^ 2)
  else -4 * (m : ℤ) ^ 2

private def n2 (m : ℕ) : ℤ :=
  if m % 3 = 0 then 0
  else if m % 3 = 1 then (m : ℤ) ^ 3
  else -((m : ℤ) ^ 3)

private lemma sum_fin_list_intCast (a : List ℕ) (f : ℕ → ℤ) :
    (∑ i : Fin a.length, ((f a[i] : ℤ) : ℂ)) = (((a.map f).sum : ℤ) : ℂ) := by
  induction a with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.sum_cons, Int.cast_add]
    refine (Fin.sum_univ_succ (n := rest.length)
      fun i : Fin (x :: rest).length ↦ ((f (x :: rest)[i] : ℤ) : ℂ)).trans ?_
    change ((f x : ℤ) : ℂ) + (∑ i : Fin rest.length, ((f rest[i] : ℤ) : ℂ)) =
      ((f x : ℤ) : ℂ) + (((rest.map f).sum : ℤ) : ℂ)
    rw [ih]

private lemma coeff_logDeriv_phiFun_orderOf_eq_three {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    {ω : ℂ} (hω : orderOf ω = 3) :
    PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv (phiFun a ω)) 0) =
        (((a.map n0Const).sum : ℤ) : ℂ) / 6 + (((a.map n0Omega).sum : ℤ) : ℂ) / 3 * ω ∧
      PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv (phiFun a ω)) 0) =
        (((a.map n1).sum : ℤ) : ℂ) / 12 ∧
      PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv (phiFun a ω)) 0) =
        (((a.map n2).sum : ℤ) : ℂ) / 18 * (1 + 2 * ω) := by
  have hω_sq : ω ^ 2 + ω + 1 = 0 := sq_add_self_add_one_eq_zero_of_orderOf_eq_three hω
  have hω3 : ω ^ 3 = 1 := hω ▸ pow_orderOf_eq_one ω
  have hω1 : ω ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hω; norm_num at hω
  have hω2 : ω ^ 2 ≠ 1 := fun h ↦ by
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hω] at hd
    norm_num at hd
  have h1ω : 1 - ω ≠ 0 := sub_ne_zero.mpr hω1.symm
  have h1ω2 : 1 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hω2.symm
  have hq1 : ω / (1 - ω) = (ω - 1) / 3 := by field_simp [h1ω]; linear_combination hω_sq
  have hq2 : ω ^ 2 / (1 - ω ^ 2) = -(ω + 2) / 3 := by
    field_simp [h1ω2]; linear_combination -hω3 + hω_sq
  have hs1 : ω / (1 - ω) ^ 2 = -1 / 3 := by field_simp [h1ω]; linear_combination hω_sq
  have hs2 : ω ^ 2 / (1 - ω ^ 2) ^ 2 = -1 / 3 := by
    field_simp [h1ω2]; linear_combination ω * hω3 + hω_sq
  have hc1 : -(ω * (1 + ω) / (2 * (1 - ω) ^ 3)) = (1 + 2 * ω) / 18 := by
    field_simp [h1ω]
    linear_combination (4 * ω - 10) * hω3 - 12 * hω_sq
  have hc2 : -(ω ^ 2 * (1 + ω ^ 2) / (2 * (1 - ω ^ 2) ^ 3)) = -(1 + 2 * ω) / 18 := by
    have hnum : -(ω ^ 2 * (1 + ω ^ 2)) = 1 := by linear_combination -ω * hω3 - hω_sq
    have hden : (1 - ω ^ 2) ^ 3 * (-(1 + 2 * ω)) = 9 := by
      have h12 : 1 - ω ^ 2 = 2 + ω := by linear_combination -hω_sq
      rw [h12]
      linear_combination (-2 * ω - 13) * hω3 - 30 * hω_sq
    field_simp [h1ω2]
    linear_combination 18 * hnum - 2 * hden
  have hpow : ∀ m : ℕ, ω ^ m = ω ^ (m % 3) := fun m ↦ by
    have hm3 : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
    conv_lhs => rw [hm3, pow_add, pow_mul, hω3, one_pow, one_mul]
  have hfac0 : ∀ m : ℕ, 0 < m →
      PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv (phiFactor ω m)) 0) =
        ((n0Const m : ℤ) : ℂ) / 6 + ((n0Omega m : ℤ) : ℂ) / 3 * ω := fun m hm ↦ by
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with hmod | hmod | hmod
    · have hωm : ω ^ m = 1 := by rw [hpow m, hmod, pow_zero]
      rw [coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_eq_one hm hωm]
      simp [n0Const, n0Omega, hmod]; ring
    · have hωm : ω ^ m = ω := by rw [hpow m, hmod, pow_one]
      have hωm_ne : ω ^ m ≠ 1 := by rw [hωm]; exact hω1
      rw [coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hωm_ne, hωm]
      rw [show -((m : ℂ) * ω / (1 - ω)) = -(m : ℂ) * (ω / (1 - ω)) by ring, hq1]
      simp [n0Const, n0Omega, hmod]; ring
    · have hωm : ω ^ m = ω ^ 2 := by rw [hpow m, hmod]
      have hωm_ne : ω ^ m ≠ 1 := by rw [hωm]; exact hω2
      rw [coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hωm_ne, hωm]
      rw [show -((m : ℂ) * ω ^ 2 / (1 - ω ^ 2)) = -(m : ℂ) * (ω ^ 2 / (1 - ω ^ 2)) by ring, hq2]
      simp [n0Const, n0Omega, hmod]; ring
  have hfac1 : ∀ m : ℕ, 0 < m →
      PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv (phiFactor ω m)) 0) =
        ((n1 m : ℤ) : ℂ) / 12 := fun m hm ↦ by
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with hmod | hmod | hmod
    · have hωm : ω ^ m = 1 := by rw [hpow m, hmod, pow_zero]
      rw [coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_eq_one hm hωm]
      simp [n1, hmod]
    · have hωm : ω ^ m = ω := by rw [hpow m, hmod, pow_one]
      have hωm_ne : ω ^ m ≠ 1 := by rw [hωm]; exact hω1
      rw [coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hωm_ne, hωm]
      rw [show (m : ℂ) ^ 2 * ω / (1 - ω) ^ 2 = (m : ℂ) ^ 2 * (ω / (1 - ω) ^ 2) by ring, hs1]
      simp [n1, hmod]; ring
    · have hωm : ω ^ m = ω ^ 2 := by rw [hpow m, hmod]
      have hωm_ne : ω ^ m ≠ 1 := by rw [hωm]; exact hω2
      rw [coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hωm_ne, hωm]
      rw [show (m : ℂ) ^ 2 * ω ^ 2 / (1 - ω ^ 2) ^ 2 = (m : ℂ) ^ 2 * (ω ^ 2 / (1 - ω ^ 2) ^ 2) by
        ring, hs2]
      simp [n1, hmod]; ring
  have hfac2 : ∀ m : ℕ, 0 < m →
      PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv (phiFactor ω m)) 0) =
        ((n2 m : ℤ) : ℂ) / 18 * (1 + 2 * ω) := fun m hm ↦ by
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with hmod | hmod | hmod
    · have hωm : ω ^ m = 1 := by rw [hpow m, hmod, pow_zero]
      rw [coeff_two_taylorSeries_logDeriv_phiFactor_of_pow_eq_one hm hωm]
      simp [n2, hmod]
    · have hωm : ω ^ m = ω := by rw [hpow m, hmod, pow_one]
      have hωm_ne : ω ^ m ≠ 1 := by rw [hωm]; exact hω1
      rw [coeff_two_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hωm_ne, hωm]
      rw [show -((m : ℂ) ^ 3 * ω * (1 + ω) / (2 * (1 - ω) ^ 3)) =
        (m : ℂ) ^ 3 * -(ω * (1 + ω) / (2 * (1 - ω) ^ 3)) by ring, hc1]
      simp [n2, hmod]; ring
    · have hωm : ω ^ m = ω ^ 2 := by rw [hpow m, hmod]
      have hωm_ne : ω ^ m ≠ 1 := by rw [hωm]; exact hω2
      rw [coeff_two_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hωm_ne, hωm]
      rw [show -((m : ℂ) ^ 3 * ω ^ 2 * (1 + ω ^ 2) / (2 * (1 - ω ^ 2) ^ 3)) =
        (m : ℂ) ^ 3 * -(ω ^ 2 * (1 + ω ^ 2) / (2 * (1 - ω ^ 2) ^ 3)) by ring, hc2]
      simp [n2, hmod]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_taylorSeries_logDeriv_phiFun ha ω 0]
    calc
      (∑ i : Fin a.length,
          PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv (phiFactor ω a[i])) 0))
          = ∑ i : Fin a.length,
              (((n0Const a[i] : ℤ) : ℂ) / 6 + ((n0Omega a[i] : ℤ) : ℂ) / 3 * ω) :=
            Finset.sum_congr rfl fun i _ ↦ hfac0 a[i] (ha a[i] (List.getElem_mem i.isLt))
      _ = (∑ i : Fin a.length, ((n0Const a[i] : ℤ) : ℂ)) / 6 +
            (∑ i : Fin a.length, ((n0Omega a[i] : ℤ) : ℂ)) / 3 * ω := by
            rw [Finset.sum_add_distrib]
            simp only [div_eq_mul_inv, ← Finset.sum_mul]
      _ = (((a.map n0Const).sum : ℤ) : ℂ) / 6 + (((a.map n0Omega).sum : ℤ) : ℂ) / 3 * ω := by
            rw [sum_fin_list_intCast, sum_fin_list_intCast]
  · rw [coeff_taylorSeries_logDeriv_phiFun ha ω 1]
    calc
      (∑ i : Fin a.length,
          PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv (phiFactor ω a[i])) 0))
          = ∑ i : Fin a.length, ((n1 a[i] : ℤ) : ℂ) / 12 :=
            Finset.sum_congr rfl fun i _ ↦ hfac1 a[i] (ha a[i] (List.getElem_mem i.isLt))
      _ = (∑ i : Fin a.length, ((n1 a[i] : ℤ) : ℂ)) / 12 := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul]
      _ = (((a.map n1).sum : ℤ) : ℂ) / 12 := by rw [sum_fin_list_intCast]
  · rw [coeff_taylorSeries_logDeriv_phiFun ha ω 2]
    calc
      (∑ i : Fin a.length,
          PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv (phiFactor ω a[i])) 0))
          = ∑ i : Fin a.length, ((n2 a[i] : ℤ) : ℂ) / 18 * (1 + 2 * ω) :=
            Finset.sum_congr rfl fun i _ ↦ hfac2 a[i] (ha a[i] (List.getElem_mem i.isLt))
      _ = (∑ i : Fin a.length, ((n2 a[i] : ℤ) : ℂ)) / 18 * (1 + 2 * ω) := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul]
      _ = (((a.map n2).sum : ℤ) : ℂ) / 18 * (1 + 2 * ω) := by rw [sum_fin_list_intCast]

private lemma minPeriodZ_dvd_of_all_eq_three_or_dvd {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (hne : a ≠ []) {d : ℕ} (hall : ∀ x ∈ a, x = 3 ∨ x ∣ d) (hmult3 : divMultiplicity a 3 = 4)
    (hcancel : ∀ ω : ℂ, orderOf ω = 3 →
      PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv (phiFun a ω)) 0) ^ 3 +
        3 * PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv (phiFun a ω)) 0) *
          PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv (phiFun a ω)) 0) +
        2 * PowerSeries.coeff 2 (TauCeti.taylorSeries (logDeriv (phiFun a ω)) 0) = 0) :
    minPeriodZ (restrictedPartitionCoeff a 0) ∣ d := by
  refine minPeriodZ_restrictedPartitionCoeff_dvd_of_forall_zero ha hne
    (List.length_pos_of_ne_nil hne) fun ζ _ hdiv hndvd ↦ ?_
  obtain ⟨x, hx, hmx⟩ := (divMultiplicity_pos_iff a (orderOf ζ)).mp hdiv
  have hx3 : x = 3 := (hall x hx).resolve_right fun hxd ↦ hndvd (hmx.trans hxd)
  rw [hx3] at hmx
  have hord1 : orderOf ζ ≠ 1 := fun h1 ↦ hndvd (by rw [h1]; exact one_dvd d)
  have hord3 : orderOf ζ = 3 := ((Nat.dvd_prime Nat.prime_three).mp hmx).resolve_left hord1
  rw [hord3, hmult3]
  simp only [Nat.reduceSub, Nat.sub_zero]
  rw [coeff_taylorSeries_three_eq (analyticAt_phiFun_zero ha ζ) (phiFun_zero_ne_zero ha ζ),
    hcancel ζ hord3, mul_zero, zero_div]

/-- Verification of the first coprime third-multiple counterexample: `listGcd ex7List = 1`,
`minPeriodZ (restrictedPartitionCoeff ex7List 0) = 3203200`, and
`bswPredictedPeriod ex7List 0 = 9609600`. -/
theorem concluding_example_seven :
    listGcd ex7List = 1 ∧
      minPeriodZ (restrictedPartitionCoeff ex7List 0) = 3203200 ∧
      bswPredictedPeriod ex7List 0 = 9609600 := by
  have ha : ∀ x ∈ ex7List, 0 < x := by decide
  have hne : ex7List ≠ [] := by decide
  have hgcd : listGcd ex7List = 1 := by decide
  have hpred : bswPredictedPeriod ex7List 0 = 9609600 := by
    rw [bswPredictedPeriod_zero_eq_listLcm ha]
    decide
  have hsand := (period_sandwich ha hne (List.length_pos_of_ne_nil hne)).1
  have h3203200_dvd : 3203200 ∣ minPeriodZ (restrictedPartitionCoeff ex7List 0) := by
    have h128 : 128 ∣ minPeriodZ (restrictedPartitionCoeff ex7List 0) :=
      (dvd_bswLowerBoundPeriod ha (by decide) (by decide) (by decide)).trans hsand
    have h70 : 70 ∣ minPeriodZ (restrictedPartitionCoeff ex7List 0) :=
      (dvd_bswLowerBoundPeriod ha (by decide) (by decide) (by decide)).trans hsand
    have h25 : 25 ∣ minPeriodZ (restrictedPartitionCoeff ex7List 0) :=
      (dvd_bswLowerBoundPeriod ha (by decide) (by decide) (by decide)).trans hsand
    have h13 : 13 ∣ minPeriodZ (restrictedPartitionCoeff ex7List 0) :=
      (dvd_bswLowerBoundPeriod ha (by decide) (by decide) (by decide)).trans hsand
    have h11 : 11 ∣ minPeriodZ (restrictedPartitionCoeff ex7List 0) :=
      (dvd_bswLowerBoundPeriod ha (by decide) (by decide) (by decide)).trans hsand
    rw [← show Nat.lcm 128 (Nat.lcm 70 (Nat.lcm 25 (Nat.lcm 13 11))) = 3203200 by decide]
    exact Nat.lcm_dvd h128 (Nat.lcm_dvd h70 (Nat.lcm_dvd h25 (Nat.lcm_dvd h13 h11)))
  have hdvd_3203200 : minPeriodZ (restrictedPartitionCoeff ex7List 0) ∣ 3203200 := by
    refine minPeriodZ_dvd_of_all_eq_three_or_dvd ha hne (by decide) (by decide) fun ω hω ↦ ?_
    obtain ⟨hl0, hl1, hl2⟩ := coeff_logDeriv_phiFun_orderOf_eq_three ha hω
    have h0c : (ex7List.map n0Const).sum = 2106 := by decide
    have h0w : (ex7List.map n0Omega).sum = -81 := by decide
    have h1 : (ex7List.map n1).sum = -524880 := by decide
    have h2 : (ex7List.map n2).sum = 32417901 := by decide
    rw [hl0, hl1, hl2, h0c, h0w, h1, h2]
    push_cast
    have hω_sq : ω ^ 2 + ω + 1 = 0 := sq_add_self_add_one_eq_zero_of_orderOf_eq_three hω
    linear_combination (787320 - 19683 * ω) * hω_sq
  exact ⟨hgcd, Nat.dvd_antisymm hdvd_3203200 h3203200_dvd, hpred⟩

/-- Verification of the second coprime third-multiple counterexample: `listGcd ex8List = 1`,
`minPeriodZ (restrictedPartitionCoeff ex8List 0) = 8688680`, and
`bswPredictedPeriod ex8List 0 = 26066040`. -/
theorem concluding_example_eight :
    listGcd ex8List = 1 ∧
      minPeriodZ (restrictedPartitionCoeff ex8List 0) = 8688680 ∧
      bswPredictedPeriod ex8List 0 = 26066040 := by
  have ha : ∀ x ∈ ex8List, 0 < x := by decide
  have hne : ex8List ≠ [] := by decide
  have hgcd : listGcd ex8List = 1 := by decide
  have hpred : bswPredictedPeriod ex8List 0 = 26066040 := by
    rw [bswPredictedPeriod_zero_eq_listLcm ha]
    decide
  have hsand := (period_sandwich ha hne (List.length_pos_of_ne_nil hne)).1
  have h8688680_dvd : 8688680 ∣ minPeriodZ (restrictedPartitionCoeff ex8List 0) := by
    have h520 : 520 ∣ minPeriodZ (restrictedPartitionCoeff ex8List 0) :=
      (dvd_bswLowerBoundPeriod ha (by decide) (by decide) (by decide)).trans hsand
    have h245 : 245 ∣ minPeriodZ (restrictedPartitionCoeff ex8List 0) :=
      (dvd_bswLowerBoundPeriod ha (by decide) (by decide) (by decide)).trans hsand
    have h77 : 77 ∣ minPeriodZ (restrictedPartitionCoeff ex8List 0) :=
      (dvd_bswLowerBoundPeriod ha (by decide) (by decide) (by decide)).trans hsand
    have h62 : 62 ∣ minPeriodZ (restrictedPartitionCoeff ex8List 0) :=
      (dvd_bswLowerBoundPeriod ha (by decide) (by decide) (by decide)).trans hsand
    rw [← show Nat.lcm 520 (Nat.lcm 245 (Nat.lcm 77 62)) = 8688680 by decide]
    exact Nat.lcm_dvd h520 (Nat.lcm_dvd h245 (Nat.lcm_dvd h77 h62))
  have hdvd_8688680 : minPeriodZ (restrictedPartitionCoeff ex8List 0) ∣ 8688680 := by
    refine minPeriodZ_dvd_of_all_eq_three_or_dvd ha hne (by decide) (by decide) fun ω hω ↦ ?_
    obtain ⟨hl0, hl1, hl2⟩ := coeff_logDeriv_phiFun_orderOf_eq_three ha hω
    have h0c : (ex8List.map n0Const).sum = 3492 := by decide
    have h0w : (ex8List.map n0Omega).sum = -117 := by decide
    have h1 : (ex8List.map n1).sum = -1433520 := by decide
    have h2 : (ex8List.map n2).sum = 127392993 := by decide
    rw [hl0, hl1, hl2, h0c, h0w, h1, h2]
    push_cast
    have hω_sq : ω ^ 2 + ω + 1 = 0 := sq_add_self_add_one_eq_zero_of_orderOf_eq_three hω
    linear_combination (2714985 - 59319 * ω) * hω_sq
  exact ⟨hgcd, Nat.dvd_antisymm hdvd_8688680 h8688680_dvd, hpred⟩

/-- Erratum witness for the seventh concluding example: the literal source equation
`9609600 = 3 * c_0(k)` for all `k : ℤ` fails, since it would force `c_0` to be constant of
minimum period `1`, contradicting `minPeriodZ (restrictedPartitionCoeff ex7List 0) = 3203200`. -/
theorem concluding_example_seven_erratum_witness :
    ¬ ∀ k : ℤ, (9609600 : ℂ) = 3 * restrictedPartitionCoeff ex7List 0 k := by
  intro h
  have hfun : restrictedPartitionCoeff ex7List 0 = fun _ : ℤ ↦ (3203200 : ℂ) :=
    funext fun k ↦ by linear_combination -(h k) / 3
  have hper1 : minPeriodZ (restrictedPartitionCoeff ex7List 0) = 1 := by
    rw [hfun, minPeriodZ_const]
  have hper2 := concluding_example_seven.2.1
  omega

/-- Erratum witness for the eighth concluding example: the literal source equation
`26066040 = 3 * c_0(k)` for all `k : ℤ` fails, since it would force `c_0` to be constant of
minimum period `1`, contradicting `minPeriodZ (restrictedPartitionCoeff ex8List 0) = 8688680`. -/
theorem concluding_example_eight_erratum_witness :
    ¬ ∀ k : ℤ, (26066040 : ℂ) = 3 * restrictedPartitionCoeff ex8List 0 k := by
  intro h
  have hfun : restrictedPartitionCoeff ex8List 0 = fun _ : ℤ ↦ (8688680 : ℂ) :=
    funext fun k ↦ by linear_combination -(h k) / 3
  have hper1 : minPeriodZ (restrictedPartitionCoeff ex8List 0) = 1 := by
    rw [hfun, minPeriodZ_const]
  have hper2 := concluding_example_eight.2.1
  omega

end Papers.arxiv_2608_02085
