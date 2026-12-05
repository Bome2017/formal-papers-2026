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

public import Papers.arxiv_2608_02085.LocalResidueFormula
public import Papers.arxiv_2608_02085.LogDerivTaylor

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Period Sandwich Bounds and Distinct-Parts Corollary

This module formalizes the period divisibility bounds from Sections 1.5 and 3.2 of Feihu Liu,
Jinlong Tang, Guoce Xin, and Chen Zhang, *Counterexamples to the Minimum Period Conjecture for
Restricted Partition Functions*
(`PeriodCollapseBeck5.tex`, `arXiv:2608.02085`):

1. **Lower bound and period sandwich (`bswLowerBoundPeriod`, `thm:period-sandwich`,
   `thm:sandwich-intro`)**: definition and divisibility API for
   $\mathrm{lcm}\{m > 0 : j + 1 \le b_m \le j + 2\}$, divisibility criteria for
   `minPeriodZ (restrictedPartitionCoeff a j)`, and the divisibility sandwich
   `bswLowerBoundPeriod a j ∣ minPeriodZ (restrictedPartitionCoeff a j)` and
   `minPeriodZ (restrictedPartitionCoeff a j) ∣ bswPredictedPeriod a j`.
2. **Distinct-parts corollary**: when all parts of `a` are pairwise distinct (`a.Nodup`),
   `bswLowerBoundPeriod a 0 = listLcm a` and
   `minPeriodZ (restrictedPartitionCoeff a 0) = listLcm a`.

## Main declarations

* `Papers.arxiv_2608_02085.bswLowerBoundPeriod`, `bswLowerBoundPeriod_def`,
  `bswLowerBoundPeriod_pos`, `dvd_bswLowerBoundPeriod`, `bswLowerBoundPeriod_dvd_iff`,
  `bswLowerBoundPeriod_eq_lcm_of_finset`, `bswLowerBoundPeriod_dvd_bswPredictedPeriod`,
  `bswLowerBoundPeriod_zero_of_nodup`: lower bound period and its divisibility API.
* `Papers.arxiv_2608_02085.dvd_minPeriodZ_restrictedPartitionCoeff_of_isPrimitiveRoot`,
  `minPeriodZ_restrictedPartitionCoeff_dvd_of_forall_zero`, `norm_exp_two_pi_mul_I_div`,
  `period_sandwich`, `minPeriodZ_restrictedPartitionCoeff_zero_of_nodup`: period sandwich bounds
  and distinct-parts equality.

## Source correspondence

Corresponds to `PeriodCollapseBeck5.tex` (Sections 1.5 and 3.2):
* , , ,
  : `bswLowerBoundPeriod`, `period_sandwich`.
* Section 3.2 unlabelled Corollary (lines 641–647):
  `minPeriodZ_restrictedPartitionCoeff_zero_of_nodup`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_02085

open scoped Finset Topology BigOperators Real
open Filter Complex

/-! ### Lower bound period, period sandwich, and distinct-parts corollary -/

/-- The lower-bound period `lcm {m > 0 | j + 1 ≤ divMultiplicity a m ∧ divMultiplicity a m ≤ j + 2}`
for `restrictedPartitionCoeff a j` (computed over `Finset.Icc 1 (a.foldr max 0)`). -/
def bswLowerBoundPeriod (a : List ℕ) (j : ℕ) : ℕ :=
  ((Finset.Icc 1 (a.foldr max 0)).filter
    fun m ↦ j + 1 ≤ divMultiplicity a m ∧ divMultiplicity a m ≤ j + 2).lcm id

/-- Definitional formula for `bswLowerBoundPeriod`. -/
theorem bswLowerBoundPeriod_def (a : List ℕ) (j : ℕ) :
    bswLowerBoundPeriod a j =
      ((Finset.Icc 1 (a.foldr max 0)).filter
        fun m ↦ j + 1 ≤ divMultiplicity a m ∧ divMultiplicity a m ≤ j + 2).lcm id :=
  rfl

/-- `bswLowerBoundPeriod a j` is always strictly positive. -/
theorem bswLowerBoundPeriod_pos (a : List ℕ) (j : ℕ) : 0 < bswLowerBoundPeriod a j := by
  rw [bswLowerBoundPeriod_def, Nat.pos_iff_ne_zero]
  refine Finset.lcm_ne_zero_iff.mpr fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  dsimp only [id_eq]
  omega

/-- If all entries of `a` are positive, then any `m > 0` with `j + 1 ≤ divMultiplicity a m ≤ j + 2`
divides `bswLowerBoundPeriod a j`. -/
theorem dvd_bswLowerBoundPeriod {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) {j m : ℕ} (hm : 0 < m)
    (hlo : j + 1 ≤ divMultiplicity a m) (hhi : divMultiplicity a m ≤ j + 2) :
    m ∣ bswLowerBoundPeriod a j := by
  have hpos : 0 < divMultiplicity a m := by omega
  obtain ⟨x, hx, hmx⟩ := (divMultiplicity_pos_iff a m).mp hpos
  have hm_le : m ≤ a.foldr max 0 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
  have hmem : m ∈ (Finset.Icc 1 (a.foldr max 0)).filter
      fun k ↦ j + 1 ≤ divMultiplicity a k ∧ divMultiplicity a k ≤ j + 2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hm_le⟩, hlo, hhi⟩
  rw [bswLowerBoundPeriod_def]
  exact Finset.dvd_lcm hmem

/-- Divisibility characterization of `bswLowerBoundPeriod a j` when all entries of `a` are
positive. -/
theorem bswLowerBoundPeriod_dvd_iff {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (j d : ℕ) :
    bswLowerBoundPeriod a j ∣ d ↔
      ∀ m : ℕ, 0 < m → j + 1 ≤ divMultiplicity a m → divMultiplicity a m ≤ j + 2 → m ∣ d := by
  constructor
  · intro hd m hm hlo hhi
    exact (dvd_bswLowerBoundPeriod ha hm hlo hhi).trans hd
  · intro h
    rw [bswLowerBoundPeriod_def]
    refine Finset.lcm_dvd fun m hm ↦ ?_
    obtain ⟨hmIcc, hlo, hhi⟩ := Finset.mem_filter.mp hm
    exact h m (Finset.mem_Icc.mp hmIcc).1 hlo hhi

/-- For any finite set `S : Finset ℕ` characterizing `{m > 0 | j + 1 ≤ b_m ≤ j + 2}` when all
entries of `a` are positive, `bswLowerBoundPeriod a j = S.lcm id`. -/
theorem bswLowerBoundPeriod_eq_lcm_of_finset {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) {j : ℕ}
    {S : Finset ℕ}
    (hS : ∀ m : ℕ, m ∈ S ↔ 0 < m ∧ j + 1 ≤ divMultiplicity a m ∧ divMultiplicity a m ≤ j + 2) :
    bswLowerBoundPeriod a j = S.lcm id := by
  rw [bswLowerBoundPeriod_def]
  have hset : ((Finset.Icc 1 (a.foldr max 0)).filter
      fun m ↦ j + 1 ≤ divMultiplicity a m ∧ divMultiplicity a m ≤ j + 2) = S := by
    ext m
    rw [Finset.mem_filter, Finset.mem_Icc, hS]
    constructor
    · rintro ⟨⟨hm1, _⟩, hdiv⟩
      exact ⟨hm1, hdiv⟩
    · rintro ⟨hm0, hlo, hhi⟩
      have hpos : 0 < divMultiplicity a m := by omega
      obtain ⟨x, hx, hmx⟩ := (divMultiplicity_pos_iff a m).mp hpos
      have hm_le : m ≤ a.foldr max 0 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
      exact ⟨⟨hm0, hm_le⟩, hlo, hhi⟩
  rw [hset]

/-- The lower-bound period `bswLowerBoundPeriod a j` always divides `bswPredictedPeriod a j`. -/
theorem bswLowerBoundPeriod_dvd_bswPredictedPeriod {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (j : ℕ) :
    bswLowerBoundPeriod a j ∣ bswPredictedPeriod a j := by
  rw [bswLowerBoundPeriod_dvd_iff ha]
  intro m hm hlo _
  exact dvd_bswPredictedPeriod ha hm (by omega)

/-- If `ζ` is a primitive `m`-th root of unity with `j < divMultiplicity a m` and nonvanishing
Taylor coefficient `[t^{b_m - 1 - j}] Φ_ζ(t) ≠ 0`, then
`m ∣ minPeriodZ (restrictedPartitionCoeff a j)`. -/
theorem dvd_minPeriodZ_restrictedPartitionCoeff_of_isPrimitiveRoot {a : List ℕ}
    (ha : ∀ x ∈ a, 0 < x) (hne : a ≠ []) {j m : ℕ} (hj : j < a.length)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hdiv : j < divMultiplicity a m)
    (hcoeff : PowerSeries.coeff (divMultiplicity a m - 1 - j)
      (TauCeti.taylorSeries (phiFun a ζ) 0) ≠ 0) :
    m ∣ minPeriodZ (restrictedPartitionCoeff a j) := by
  have hpos : 0 < divMultiplicity a m := lt_of_le_of_lt (Nat.zero_le j) hdiv
  obtain ⟨x, hx, hmx⟩ := (divMultiplicity_pos_iff a m).mp hpos
  have hN : 0 < listLcm a := listLcm_pos ha
  have hmN : m ∣ listLcm a := hmx.trans (dvd_listLcm_of_mem hx)
  obtain ⟨q, hq⟩ := hmN
  have hmem : ζ ∈ muFinset (listLcm a) := by
    rw [mem_muFinset_iff hN, hq, pow_mul, hζ.pow_eq_one, one_pow]
  have hord : orderOf ζ = m := hζ.eq_orderOf.symm
  rw [minPeriodZ_restrictedPartitionCoeff_eq_lcm_taylor ha hne hj, ← hord]
  exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨hmem, by rwa [hord], by rwa [hord]⟩)

/-- Upper-period criterion: if `[t^{s_ζ - 1 - j}] Φ_ζ(t) = 0` for every `ζ ∈ μ_N` with `s_ζ > j`
and `¬ orderOf ζ ∣ d`, then `minPeriodZ (restrictedPartitionCoeff a j) ∣ d`. -/
theorem minPeriodZ_restrictedPartitionCoeff_dvd_of_forall_zero {a : List ℕ}
    (ha : ∀ x ∈ a, 0 < x) (hne : a ≠ []) {j d : ℕ} (hj : j < a.length)
    (hzero : ∀ ζ ∈ muFinset (listLcm a), j < divMultiplicity a (orderOf ζ) →
      ¬ orderOf ζ ∣ d →
      PowerSeries.coeff (divMultiplicity a (orderOf ζ) - 1 - j)
        (TauCeti.taylorSeries (phiFun a ζ) 0) = 0) :
    minPeriodZ (restrictedPartitionCoeff a j) ∣ d := by
  rw [minPeriodZ_restrictedPartitionCoeff_eq_lcm_taylor ha hne hj]
  refine Finset.lcm_dvd fun ζ hζ ↦ ?_
  obtain ⟨hmem, hdiv, hcoeff⟩ := Finset.mem_filter.mp hζ
  by_contra hndvd
  exact hcoeff (hzero ζ hmem hdiv hndvd)

/-- Every standard primitive `m`-th root `Complex.exp (2 * Real.pi * Complex.I / m)` lies on the
unit circle. -/
theorem norm_exp_two_pi_mul_I_div (m : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / m)‖ = 1 := by
  have hexp : Complex.exp (2 * Real.pi * Complex.I / m) =
      Complex.exp (((2 * Real.pi / m : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring_nf
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

/-- **Period Sandwich Theorem**: for every nonempty list `a` of positive integers and
`j < a.length`, `bswLowerBoundPeriod a j ∣ minPeriodZ (restrictedPartitionCoeff a j)` and
`minPeriodZ (restrictedPartitionCoeff a j) ∣ bswPredictedPeriod a j`. -/
theorem period_sandwich {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (hne : a ≠ []) {j : ℕ}
    (hj : j < a.length) :
    bswLowerBoundPeriod a j ∣ minPeriodZ (restrictedPartitionCoeff a j) ∧
      minPeriodZ (restrictedPartitionCoeff a j) ∣ bswPredictedPeriod a j := by
  constructor
  · rw [bswLowerBoundPeriod_dvd_iff ha]
    intro m hm hlo hhi
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
    have hdiv : j < divMultiplicity a m := by omega
    have hcoeff : PowerSeries.coeff (divMultiplicity a m - 1 - j)
        (TauCeti.taylorSeries (phiFun a ζ) 0) ≠ 0 := by
      have hcases : divMultiplicity a m = j + 1 ∨ divMultiplicity a m = j + 2 := by omega
      rcases hcases with heq | heq
      · rw [heq, show j + 1 - 1 - j = 0 by omega, TauCeti.coeff_taylorSeries]
        exact phiFun_zero_ne_zero ha ζ
      · rw [heq, show j + 2 - 1 - j = 1 by omega,
          coeff_taylorSeries_eq_inv_factorial_mul_iteratedDeriv (analyticAt_phiFun_zero ha ζ) 1,
          Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one]
        exact deriv_phiFun_zero_ne_zero_of_norm_eq_one ha hne (norm_exp_two_pi_mul_I_div m)
    exact dvd_minPeriodZ_restrictedPartitionCoeff_of_isPrimitiveRoot ha hne hj hζ hdiv hcoeff
  · refine minPeriodZ_restrictedPartitionCoeff_dvd_of_forall_zero ha hne hj
      fun ζ hζ hdiv hndvd ↦ ?_
    have hord_pos : 0 < orderOf ζ := orderOf_pos_of_mem_muFinset (listLcm_pos ha) hζ
    exact absurd (dvd_bswPredictedPeriod ha hord_pos hdiv) hndvd

/-- When all entries of `a` are positive and pairwise distinct (`a.Nodup`),
`bswLowerBoundPeriod a 0 = listLcm a`. -/
theorem bswLowerBoundPeriod_zero_of_nodup {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (hnodup : a.Nodup) : bswLowerBoundPeriod a 0 = listLcm a := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← bswPredictedPeriod_zero_eq_listLcm ha]
    exact bswLowerBoundPeriod_dvd_bswPredictedPeriod ha 0
  · refine listLcm_dvd fun x hx ↦ ?_
    let S : Finset ℕ := a.toFinset.filter (fun y ↦ x ∣ y)
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, dvd_rfl⟩
    let y : ℕ := S.max' ⟨x, hxS⟩
    have hyS : y ∈ S := Finset.max'_mem S ⟨x, hxS⟩
    have hya : y ∈ a := List.mem_toFinset.mp (Finset.mem_filter.mp hyS).1
    have hxy : x ∣ y := (Finset.mem_filter.mp hyS).2
    have hy_pos : 0 < y := ha y hya
    have hdiv1 : divMultiplicity a y = 1 := by
      obtain ⟨i₀, hi₀, hy_eq⟩ := List.mem_iff_getElem.mp hya
      have hfilt : ((Finset.univ : Finset (Fin a.length)).filter fun i ↦ y ∣ a[i]) =
          {⟨i₀, hi₀⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hyi
          have haiS : a[i] ∈ S :=
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem i.isLt), hxy.trans hyi⟩
          have hle : a[i] ≤ y := Finset.le_max' S a[i] haiS
          have hge : y ≤ a[i] := Nat.le_of_dvd (ha a[i] (List.getElem_mem i.isLt)) hyi
          have ha_eq : a[i.val] = a[i₀] := by rw [hy_eq]; change a[i] = y; omega
          exact Fin.ext (hnodup.getElem_inj_iff.mp ha_eq)
        · rintro rfl
          simp [hy_eq]
      rw [divMultiplicity_def, hfilt, Finset.card_singleton]
    have hydvd : y ∣ bswLowerBoundPeriod a 0 :=
      dvd_bswLowerBoundPeriod ha hy_pos (by omega) (by omega)
    exact hxy.trans hydvd

/-- Distinct-parts corollary: if the parts in `a` are positive, nonempty, and pairwise distinct
(`a.Nodup`), then `minPeriodZ (restrictedPartitionCoeff a 0) = listLcm a`. -/
theorem minPeriodZ_restrictedPartitionCoeff_zero_of_nodup {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (hne : a ≠ []) (hnodup : a.Nodup) :
    minPeriodZ (restrictedPartitionCoeff a 0) = listLcm a := by
  have hlen : 0 < a.length := List.length_pos_of_ne_nil hne
  obtain ⟨hlo, hhi⟩ := period_sandwich ha hne hlen
  rw [bswLowerBoundPeriod_zero_of_nodup ha hnodup] at hlo
  rw [bswPredictedPeriod_zero_eq_listLcm ha] at hhi
  exact Nat.dvd_antisymm hhi hlo

end Papers.arxiv_2608_02085
