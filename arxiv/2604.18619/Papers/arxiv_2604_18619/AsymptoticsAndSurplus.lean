module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rethna Pulikkoonattu, "The Apple Pear
   Basket Problem: A Combinatorial Exploration", arXiv:2604.18619 (v1),
   https://arxiv.org/abs/2604.18619v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18619.Basic
public import Papers.arxiv_2604_18619.GeneralSolution
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotic Behaviour and Surplus Distribution Analysis

This module formalizes Sections 5 and 7 of *The Apple–Pear Basket Problem: A Combinatorial
Exploration* (`arXiv:2604.18619v1`):

1. **Section 5 (Asymptotic Behaviour)**:
   - The real pear bound satisfies `(1 + √(1 + 8N)) / (2 √(2N)) → 1` as `N → ∞`, and
     `nMax N ≤ 2 √N` for all `N : ℕ`, so `nMax N = O(√N)`.
   - Along the sequence of perfect numbers `N_m = (2m + 1)(2m) / 2 = m(2m + 1)`,
     `nMax N_m / √(2 N_m) → 1` as `m → ∞`, showing the `√(2N)` growth rate is sharp.
   - Along primes `p ≥ 5`, `nMax p = 1`, so `∃ᶠ N in atTop, nMax N = 1`,
     `Filter.liminf (fun N ↦ (nMax N : ℝ)) atTop = 1`, and
     `Filter.liminf basketEfficiency atTop = 0`.
2. **Section 7 (`sec:surplus`, Proposition 4 — Surplus Distribution)**:
   - Explicit bijection (`Equiv`) between valid `n`-element pear sets summing to `N` and integer
     partitions of the surplus `S = N - n(n - 1) / 2` into at most `n` parts.
   - Proof that for `1 ≤ n` and `n(n - 1) / 2 ≤ N`, the number of valid pear distributions is at
     least `1`, grows monotonically with the surplus `S`, grows strictly with `S` for `n ≥ 2` and
     `S ≥ 1`, and diverges to `∞` as `S → ∞` when `n ≥ 2`.

## Main declarations

- `Papers.arxiv_2604_18619.tendsto_pearBound_div_sqrt_two_mul`:
  `pearBound N / √(2N) → 1` as `N → ∞`
- `Papers.arxiv_2604_18619.nMax_le_two_mul_sqrt` and
  `Papers.arxiv_2604_18619.nMax_isBigO_sqrt`: `nMax N = O(√N)` upper bound
- `Papers.arxiv_2604_18619.tendsto_nMax_perfect_div_sqrt_two_mul`: exact `√(2N)` scaling along
  perfect values
- `Papers.arxiv_2604_18619.frequently_nMax_eq_one`,
  `Papers.arxiv_2604_18619.liminf_nMax_eq_one`, and
  `Papers.arxiv_2604_18619.liminf_basketEfficiency_eq_zero`: persistent prime floor `n_max = 1`
- `Papers.arxiv_2604_18619.validPearSets`,
  `Papers.arxiv_2604_18619.validPearSetCount`, and
  `Papers.arxiv_2604_18619.boundedPartitions`: valid pear distributions and partitions of `S`
- `Papers.arxiv_2604_18619.validPearSetsEquivBoundedPartitions`: explicit equivalence between
  valid pear sets for `(N, n)` and partitions of `surplus N n` into at most `n` parts
- `Papers.arxiv_2604_18619.one_le_validPearSetCount`,
  `Papers.arxiv_2604_18619.validPearSetCount_mono_surplus`,
  `Papers.arxiv_2604_18619.validPearSetCount_lt_add_two`, and
  `Papers.arxiv_2604_18619.exists_validPearSetCount_ge`: Proposition 4 (`sec:surplus`)

## Source correspondence

- `basket_problem_nature.tex`, Section 5: Asymptotic behaviour of
  `n_max(N)` (`√(2N)` envelope, perfect tightness, prime floor)
- `basket_problem_nature.tex`, Section 7 (`\label{sec:surplus}`,
  Proposition 4): Surplus distribution count and growth with `S = N - n(n - 1) / 2`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_18619

open Asymptotics Filter Finset
open scoped Topology

/-! ### Section 5: Asymptotic Behaviour -/

/-- Explicit upper bound `pearBound N ≤ 2 √N` for every `N ≥ 1`. -/
theorem pearBound_le_two_mul_sqrt {N : ℕ} (hN : 1 ≤ N) :
    pearBound N ≤ 2 * Real.sqrt (N : ℝ) := by
  rw [pearBound_def]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hN1
  have hsqrt8 : Real.sqrt (1 + 8 * (N : ℝ)) ≤ 3 * Real.sqrt (N : ℝ) := by
    calc Real.sqrt (1 + 8 * (N : ℝ)) ≤ Real.sqrt (9 * (N : ℝ)) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (3 ^ 2 * (N : ℝ)) := by norm_num
      _ = 3 * Real.sqrt (N : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  linarith

/-- Explicit upper bound `(nMax N : ℝ) ≤ 2 √N` for all `N : ℕ`. -/
theorem nMax_le_two_mul_sqrt (N : ℕ) :
    (nMax N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  cases N with
  | zero =>
    have h0 : nMax 0 = 0 := by decide
    simp [h0]
  | succ k =>
    exact (nMax_le_pearBound (Nat.succ_pos k)).trans (pearBound_le_two_mul_sqrt (Nat.succ_pos k))

/-- Big-O envelope bound: `nMax N = O(√N)` as `N → ∞`. -/
theorem nMax_isBigO_sqrt :
    (fun N : ℕ ↦ (nMax N : ℝ)) =O[atTop] fun N : ℕ ↦ Real.sqrt (N : ℝ) := by
  refine IsBigO.of_bound 2 (Filter.Eventually.of_forall fun N ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact nMax_le_two_mul_sqrt N

/-- Elementary sandwich `√(2N) ≤ pearBound N ≤ √(2N) + 1` for every `N : ℕ`. -/
theorem sqrt_two_mul_le_pearBound_le (N : ℕ) :
    Real.sqrt (2 * (N : ℝ)) ≤ pearBound N ∧ pearBound N ≤ Real.sqrt (2 * (N : ℝ)) + 1 := by
  rw [pearBound_def]
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hs : (0 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_nonneg _
  have hsq2 : (Real.sqrt (2 * (N : ℝ))) ^ 2 = 2 * (N : ℝ) := Real.sq_sqrt (by positivity)
  constructor
  · have hcases : 2 * Real.sqrt (2 * (N : ℝ)) - 1 ≤ 0 ∨ 0 ≤ 2 * Real.sqrt (2 * (N : ℝ)) - 1 :=
      le_total _ _
    rcases hcases with hneg | hpos
    · have hsqrt_pos : (0 : ℝ) ≤ Real.sqrt (1 + 8 * (N : ℝ)) := Real.sqrt_nonneg _
      linarith
    · have hsq : (2 * Real.sqrt (2 * (N : ℝ)) - 1) ^ 2 ≤ 1 + 8 * (N : ℝ) := by
        nlinarith
      have hlin : 2 * Real.sqrt (2 * (N : ℝ)) - 1 ≤ Real.sqrt (1 + 8 * (N : ℝ)) := by
        calc 2 * Real.sqrt (2 * (N : ℝ)) - 1 =
              Real.sqrt ((2 * Real.sqrt (2 * (N : ℝ)) - 1) ^ 2) := (Real.sqrt_sq hpos).symm
          _ ≤ Real.sqrt (1 + 8 * (N : ℝ)) := Real.sqrt_le_sqrt hsq
      linarith
  · have hsq : 1 + 8 * (N : ℝ) ≤ (2 * Real.sqrt (2 * (N : ℝ)) + 1) ^ 2 := by
      nlinarith
    have hlin : Real.sqrt (1 + 8 * (N : ℝ)) ≤ 2 * Real.sqrt (2 * (N : ℝ)) + 1 := by
      calc Real.sqrt (1 + 8 * (N : ℝ)) ≤
            Real.sqrt ((2 * Real.sqrt (2 * (N : ℝ)) + 1) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * Real.sqrt (2 * (N : ℝ)) + 1 := Real.sqrt_sq (by positivity)
    linarith

/-- Asymptotic growth rate of the pear bound: `pearBound N / √(2N) → 1` as `N → ∞`. -/
theorem tendsto_pearBound_div_sqrt_two_mul :
    Tendsto (fun N : ℕ ↦ pearBound N / Real.sqrt (2 * (N : ℝ))) atTop (nhds 1) := by
  have hsqrt_top : Tendsto (fun N : ℕ ↦ Real.sqrt (2 * (N : ℝ))) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (max b 0 ^ 2)
    refine ⟨M, fun n hn ↦ ?_⟩
    have hb : max b 0 ≤ Real.sqrt (2 * (n : ℝ)) := by
      calc max b 0 = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
        _ ≤ Real.sqrt (2 * (n : ℝ)) := by
            refine Real.sqrt_le_sqrt ?_
            have hnR : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith [le_max_right b 0]
    exact (le_max_left b 0).trans hb
  have hinv_zero : Tendsto (fun N : ℕ ↦ 1 + 1 / Real.sqrt (2 * (N : ℝ))) atTop (nhds 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (2 * (N : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 1 / Real.sqrt (2 * (N : ℝ))) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add h0
    rwa [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_zero ?_ ?_
  · refine (eventually_ge_atTop 1).mono fun N hN ↦ ?_
    have hpos : (0 : ℝ) < Real.sqrt (2 * (N : ℝ)) :=
      Real.sqrt_pos.mpr (by have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; positivity)
    exact (one_le_div hpos).mpr (sqrt_two_mul_le_pearBound_le N).1
  · refine (eventually_ge_atTop 1).mono fun N hN ↦ ?_
    have hpos : (0 : ℝ) < Real.sqrt (2 * (N : ℝ)) :=
      Real.sqrt_pos.mpr (by have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; positivity)
    calc pearBound N / Real.sqrt (2 * (N : ℝ)) ≤
          (Real.sqrt (2 * (N : ℝ)) + 1) / Real.sqrt (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right (sqrt_two_mul_le_pearBound_le N).2 hpos.le
      _ = 1 + 1 / Real.sqrt (2 * (N : ℝ)) := by field_simp

/-- Sharpness of the `√(2N)` rate along perfect numbers `N_m = (2m + 1)(2m) / 2`:
`nMax N_m / √(2 N_m) → 1` as `m → ∞`. -/
theorem tendsto_nMax_perfect_div_sqrt_two_mul :
    Tendsto
      (fun m : ℕ ↦
        (nMax ((2 * m + 1) * (2 * m) / 2) : ℝ) /
          Real.sqrt (2 * (((2 * m + 1) * (2 * m) / 2 : ℕ) : ℝ)))
      atTop (nhds 1) := by
  have hev : ∀ᶠ m : ℕ in atTop,
      (nMax ((2 * m + 1) * (2 * m) / 2) : ℝ) /
        Real.sqrt (2 * (((2 * m + 1) * (2 * m) / 2 : ℕ) : ℝ)) =
      pearBound ((2 * m + 1) * (2 * m) / 2) /
        Real.sqrt (2 * (((2 * m + 1) * (2 * m) / 2 : ℕ) : ℝ)) := by
    refine (eventually_ge_atTop 1).mono fun m hm ↦ ?_
    have hnmax : nMax ((2 * m + 1) * (2 * m) / 2) = 2 * m + 1 := by
      simpa [Nat.add_sub_cancel] using
        nMax_of_odd_triangular (n := 2 * m + 1) (by omega) ⟨m, rfl⟩
    have htri_eq : ((2 * m + 1 : ℕ) : ℝ) = pearBound ((2 * m + 1) * (2 * m) / 2) := by
      simpa [Nat.add_sub_cancel] using
        (triangular_eq_iff_eq_pearBound (n := 2 * m + 1) (N := (2 * m + 1) * (2 * m) / 2)
          (by omega)).mp (by simp)
    rw [hnmax, htri_eq]
  rw [tendsto_congr' hev]
  refine tendsto_pearBound_div_sqrt_two_mul.comp ?_
  refine tendsto_atTop_atTop.mpr fun B ↦ ⟨B + 1, fun m hm ↦ ?_⟩
  have hmul : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by ring
  have hdiv : (2 * m + 1) * (2 * m) / 2 = (2 * m + 1) * m := by omega
  have hge : 1 * (B + 1) ≤ (2 * m + 1) * m := Nat.mul_le_mul (by omega) hm
  omega

/-- Infinitely many integers attain the lower floor `nMax N = 1` (witnessed by all primes
`p ≥ 5`). -/
theorem frequently_nMax_eq_one : ∃ᶠ N : ℕ in atTop, nMax N = 1 := by
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨p, hMp, hprime⟩ := Nat.exists_infinite_primes (max M 5)
  exact ⟨p, (le_max_left M 5).trans hMp, nMax_prime_eq_one hprime ((le_max_right M 5).trans hMp)⟩

/-- The `liminf` of `(nMax N : ℝ)` as `N → ∞` equals `1`. -/
theorem liminf_nMax_eq_one :
    Filter.liminf (fun N : ℕ ↦ (nMax N : ℝ)) atTop = 1 := by
  apply le_antisymm
  · refine Filter.liminf_le_of_frequently_le
      (frequently_nMax_eq_one.mono fun N hN ↦ by simp [hN])
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun N ↦ Nat.cast_nonneg _)⟩
  · refine Filter.le_liminf_of_le ?_ ?_
    · refine ⟨1, fun a ha ↦ ?_⟩
      have ha' : ∀ᶠ N : ℕ in atTop, a ≤ (nMax N : ℝ) := Filter.eventually_map.mp ha
      obtain ⟨N, haN, hN1⟩ := (ha'.and_frequently frequently_nMax_eq_one).exists
      have hcast : (nMax N : ℝ) = 1 := by simp [hN1]
      linarith
    · refine (eventually_ge_atTop 1).mono fun N hN ↦ ?_
      exact Nat.one_le_cast.mpr (one_le_nMax hN)

/-- Along primes `p ≥ 5`, basket-packing efficiency tends to `0`, so
`Filter.liminf basketEfficiency atTop = 0`. -/
theorem liminf_basketEfficiency_eq_zero :
    Filter.liminf basketEfficiency atTop = 0 := by
  have heff_nonneg : ∀ N : ℕ, 0 ≤ basketEfficiency N := by
    intro N
    cases N with
    | zero =>
      have h0 : nMax 0 = 0 := by decide
      rw [basketEfficiency_def, h0]
      simp
    | succ k => exact (basketEfficiency_pos (Nat.succ_pos k)).le
  have heff_le_one : ∀ N : ℕ, basketEfficiency N ≤ 1 := by
    intro N
    cases N with
    | zero =>
      have h0 : nMax 0 = 0 := by decide
      rw [basketEfficiency_def, h0]
      simp
    | succ k => exact basketEfficiency_le_one (Nat.succ_pos k)
  have h0_le : 0 ≤ Filter.liminf basketEfficiency atTop := by
    refine Filter.le_liminf_of_le
      ⟨1, fun a ha ↦ ?_⟩ (Filter.Eventually.of_forall heff_nonneg)
    obtain ⟨N, haN⟩ := (Filter.eventually_map.mp ha).exists
    exact haN.trans (heff_le_one N)
  apply le_antisymm _ h0_le
  refine Filter.liminf_le_of_le
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall heff_nonneg)⟩ ?_
  intro b hb
  by_contra hb_not_le
  push Not at hb_not_le
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hb
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 / b) ^ 2)
  obtain ⟨p, hMp, hprime⟩ := Nat.exists_infinite_primes (max (max N₀ (M + 1)) 5)
  have hpN₀ : N₀ ≤ p := (le_max_left _ _).trans ((le_max_left _ 5).trans hMp)
  have hpM : M + 1 ≤ p := (le_max_right _ _).trans ((le_max_left _ 5).trans hMp)
  have hp5 : 5 ≤ p := (le_max_right _ 5).trans hMp
  have hbp : b ≤ basketEfficiency p := hN₀ p hpN₀
  have hlt_sqrt : 2 / b < Real.sqrt (1 + 8 * (p : ℝ)) := by
    have hMpR : ((M + 1 : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hpM
    push_cast at hMpR
    have hsq_lt : (2 / b) ^ 2 < 1 + 8 * (p : ℝ) := by linarith
    calc 2 / b = Real.sqrt ((2 / b) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt (1 + 8 * (p : ℝ)) := Real.sqrt_lt_sqrt (by positivity) hsq_lt
  have heff_lt : basketEfficiency p < b := by
    rw [basketEfficiency_prime hprime hp5]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 2 < Real.sqrt (1 + 8 * (p : ℝ)) * b := (div_lt_iff₀ hb_not_le).mp hlt_sqrt
    linarith
  linarith

/-! ### Section 7 (`sec:surplus`, Proposition 4): Surplus Distribution and Partition Count -/

/-- The finite set of all valid pear-count sets `A : Finset ℕ` of cardinality `n` summing to `N`.
Every element of such a set lies in `Finset.range (N + 1)`. -/
def validPearSets (N n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range (N + 1)).powersetCard n).filter fun A ↦ ∑ x ∈ A, x = N

/-- Membership characterization for `validPearSets N n`. -/
@[simp]
theorem mem_validPearSets {N n : ℕ} {A : Finset ℕ} :
    A ∈ validPearSets N n ↔ A.card = n ∧ ∑ x ∈ A, x = N := by
  simp only [validPearSets, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hcard⟩, hsum⟩
    exact ⟨hcard, hsum⟩
  · rintro ⟨hcard, hsum⟩
    refine ⟨⟨fun x hx ↦ ?_, hcard⟩, hsum⟩
    have hle : x ≤ ∑ y ∈ A, y :=
      Finset.single_le_sum (f := fun y : ℕ ↦ y) (fun _ _ ↦ Nat.zero_le _) hx
    omega

/-- Number of distinct valid pear-count sets for `(N, n)`. -/
def validPearSetCount (N n : ℕ) : ℕ :=
  (validPearSets N n).card

/-- The finite set of integer partitions of `S` into at most `n` non-negative parts, represented
as antitone tuples `lam : Fin n → ℕ` summing to `S`. -/
def boundedPartitions (S n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (S + 1)).filter fun lam ↦
    Antitone lam ∧ ∑ i, lam i = S

/-- Membership characterization for `boundedPartitions S n`. -/
@[simp]
theorem mem_boundedPartitions {S n : ℕ} {lam : Fin n → ℕ} :
    lam ∈ boundedPartitions S n ↔ Antitone lam ∧ ∑ i, lam i = S := by
  simp only [boundedPartitions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨_, hanti, hsum⟩
    exact ⟨hanti, hsum⟩
  · rintro ⟨hanti, hsum⟩
    refine ⟨fun i ↦ ?_, hanti, hsum⟩
    have hle : lam i ≤ ∑ j, lam j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Explicit bijection between `validPearSets N n` and `boundedPartitions (surplus N n) n`
whenever `n(n - 1) / 2 ≤ N`. -/
def validPearSetsEquivBoundedPartitions {N n : ℕ} (h : n * (n - 1) / 2 ≤ N) :
    validPearSets N n ≃ boundedPartitions (surplus N n) n where
  toFun A := by
    obtain ⟨hcard, hsum⟩ := mem_validPearSets.mp A.2
    let f : Fin n → ℕ := fun j ↦ (A.1.orderIsoOfFin hcard j).1
    have hf_smono : StrictMono f := fun i j hij ↦ (A.1.orderIsoOfFin hcard).strictMono hij
    have hdiff : ∀ j k : Fin n, j ≤ k → f j - j.1 ≤ f k - k.1 := by
      rintro ⟨j', hj'⟩ ⟨k', hk'⟩ hjk
      simp only [Fin.mk_le_mk] at hjk ⊢
      induction k' with
      | zero =>
        have hj0 : j' = 0 := by omega
        subst hj0
        exact le_rfl
      | succ m ih =>
        by_cases hjm : j' ≤ m
        · have hm : m < n := Nat.lt_of_succ_lt hk'
          have h1 : f ⟨j', hj'⟩ - j' ≤ f ⟨m, hm⟩ - m := ih hm hjm
          have h2 : f ⟨m, hm⟩ < f ⟨m + 1, hk'⟩ :=
            hf_smono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
          omega
        · have hjeq : j' = m + 1 := by omega
          subst hjeq
          exact le_rfl
    let rev : Fin n ≃ Fin n :=
      ⟨fun i ↦ ⟨n - 1 - i.1, by omega⟩, fun i ↦ ⟨n - 1 - i.1, by omega⟩,
        fun i ↦ by ext; dsimp; omega, fun i ↦ by ext; dsimp; omega⟩
    refine ⟨fun i ↦ f (rev i) - (rev i).1, mem_boundedPartitions.mpr ⟨?_, ?_⟩⟩
    · intro i j hij
      have hrev : rev j ≤ rev i := by
        simp only [rev, Equiv.coe_fn_mk, Fin.mk_le_mk]
        omega
      exact hdiff (rev j) (rev i) hrev
    · have hsum_rev : ∑ i : Fin n, (f (rev i) - (rev i).1) = ∑ j : Fin n, (f j - j.1) :=
        Equiv.sum_comp rev (fun j : Fin n ↦ f j - j.1)
      rw [hsum_rev, Finset.sum_tsub_distrib _ (fun j _ ↦ strictMono_fin_ge hf_smono j)]
      have hsum_f : ∑ j : Fin n, f j = N := by
        rw [← hsum, ← Finset.sum_coe_sort A.1 (fun x ↦ x),
          ← Equiv.sum_comp (A.1.orderIsoOfFin hcard).toEquiv (fun x : A.1 ↦ (x : ℕ))]
        rfl
      have hsum_id : ∑ j : Fin n, j.1 = n * (n - 1) / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ j) n, sum_range_eq_triangular]
      rw [hsum_f, hsum_id, surplus_def]
  invFun lam := by
    obtain ⟨hanti, hsum⟩ := mem_boundedPartitions.mp lam.2
    let rev : Fin n ≃ Fin n :=
      ⟨fun i ↦ ⟨n - 1 - i.1, by omega⟩, fun i ↦ ⟨n - 1 - i.1, by omega⟩,
        fun i ↦ by ext; dsimp; omega, fun i ↦ by ext; dsimp; omega⟩
    let f : Fin n → ℕ := fun j ↦ j.1 + lam.1 (rev j)
    have hf_smono : StrictMono f := by
      intro j k hjk
      have hrev : rev k ≤ rev j := by
        simp only [rev, Equiv.coe_fn_mk, Fin.mk_le_mk]
        omega
      have hlam : lam.1 (rev j) ≤ lam.1 (rev k) := hanti hrev
      dsimp [f]
      omega
    refine ⟨Finset.univ.image f, mem_validPearSets.mpr ⟨?_, ?_⟩⟩
    · rw [Finset.card_image_of_injective _ hf_smono.injective, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.sum_image (fun _ _ _ _ hxy ↦ hf_smono.injective hxy)]
      dsimp [f]
      rw [Finset.sum_add_distrib]
      have hsum_id : ∑ j : Fin n, j.1 = n * (n - 1) / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ j) n, sum_range_eq_triangular]
      have hsum_lam : ∑ j : Fin n, lam.1 (rev j) = surplus N n := by
        rw [Equiv.sum_comp rev lam.1, hsum]
      rw [hsum_id, hsum_lam, surplus_def]
      omega
  left_inv A := by
    ext x
    obtain ⟨hcard, _⟩ := mem_validPearSets.mp A.2
    set iso := A.1.orderIsoOfFin hcard
    have hf_smono : StrictMono (fun j : Fin n ↦ (iso j).1) := fun i j hij ↦ iso.strictMono hij
    let rev : Fin n ≃ Fin n :=
      ⟨fun i ↦ ⟨n - 1 - i.1, by omega⟩, fun i ↦ ⟨n - 1 - i.1, by omega⟩,
        fun i ↦ by ext; dsimp; omega, fun i ↦ by ext; dsimp; omega⟩
    have hrev2 : ∀ j : Fin n, rev (rev j) = j := fun j ↦ by
      ext
      dsimp [rev]
      omega
    let g : Fin n → ℕ := fun j ↦ j.1 + ((iso (rev (rev j))).1 - (rev (rev j)).1)
    have hg_eq : g = fun j : Fin n ↦ (iso j).1 := by
      ext j
      dsimp only [g]
      rw [hrev2 j]
      have hle := strictMono_fin_ge hf_smono j
      omega
    change x ∈ Finset.univ.image g ↔ x ∈ A.1
    rw [hg_eq, Finset.mem_image]
    constructor
    · rintro ⟨j, _, rfl⟩
      exact (iso j).2
    · intro hx
      refine ⟨iso.symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      simp
  right_inv lam := by
    ext i
    obtain ⟨hanti, _⟩ := mem_boundedPartitions.mp lam.2
    let rev : Fin n ≃ Fin n :=
      ⟨fun i ↦ ⟨n - 1 - i.1, by omega⟩, fun i ↦ ⟨n - 1 - i.1, by omega⟩,
        fun i ↦ by ext; dsimp; omega, fun i ↦ by ext; dsimp; omega⟩
    have hrev2 : ∀ j : Fin n, rev (rev j) = j := fun j ↦ by
      ext
      dsimp [rev]
      omega
    let f : Fin n → ℕ := fun j ↦ j.1 + lam.1 (rev j)
    have hf_smono : StrictMono f := by
      intro j k hjk
      have hrev : rev k ≤ rev j := by
        simp only [rev, Equiv.coe_fn_mk, Fin.mk_le_mk]
        omega
      have hlam : lam.1 (rev j) ≤ lam.1 (rev k) := hanti hrev
      dsimp [f]
      omega
    have hcard : (Finset.univ.image f).card = n := by
      rw [Finset.card_image_of_injective _ (@StrictMono.injective _ _ _ _ f hf_smono),
        Finset.card_univ, Fintype.card_fin]
    let iso_f : Fin n ≃o (Finset.univ.image f) :=
      { toEquiv := Equiv.ofBijective
          (fun j ↦ ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
          ⟨fun a b hab ↦ (@StrictMono.injective _ _ _ _ f hf_smono) (congrArg Subtype.val hab),
           fun ⟨y, hy⟩ ↦ by
             rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
             exact ⟨j, rfl⟩⟩
        map_rel_iff' := hf_smono.le_iff_le }
    have hiso_eq : (Finset.univ.image f).orderIsoOfFin hcard = iso_f :=
      Subsingleton.elim _ _
    change ((Finset.univ.image f).orderIsoOfFin hcard (rev i)).1 - (rev i).1 = lam.1 i
    rw [hiso_eq]
    change f (rev i) - (rev i).1 = lam.1 i
    dsimp only [f]
    rw [hrev2 i]
    omega

/-- Exact formula equating `validPearSetCount N n` with the number of partitions of
`surplus N n` into at most `n` parts. -/
theorem validPearSetCount_eq_card_boundedPartitions {N n : ℕ} (h : n * (n - 1) / 2 ≤ N) :
    validPearSetCount N n = (boundedPartitions (surplus N n) n).card := by
  rw [validPearSetCount]
  simpa only [Fintype.card_coe] using Fintype.card_congr (validPearSetsEquivBoundedPartitions h)

/-- Proposition 4 (`sec:surplus`), Part 1: for any `1 ≤ n` and `n(n - 1) / 2 ≤ N`, there is at
least one valid pear distribution (`1 ≤ validPearSetCount N n`). -/
theorem one_le_validPearSetCount {N n : ℕ} (hn : 1 ≤ n) (h : n * (n - 1) / 2 ≤ N) :
    1 ≤ validPearSetCount N n := by
  refine Finset.card_pos.mpr ⟨canonicalPearSet N n, mem_validPearSets.mpr ?_⟩
  exact ⟨canonicalPearSet_card N n, sum_canonicalPearSet hn h⟩

/-- Proposition 4 (`sec:surplus`), Part 2 (monotonicity in surplus): if `1 ≤ n` and
`n(n - 1) / 2 ≤ N₁ ≤ N₂` (so `surplus N₁ n ≤ surplus N₂ n`), then
`validPearSetCount N₁ n ≤ validPearSetCount N₂ n`. -/
theorem validPearSetCount_mono_surplus {N₁ N₂ n : ℕ} (hn : 1 ≤ n)
    (h1 : n * (n - 1) / 2 ≤ N₁) (h12 : N₁ ≤ N₂) :
    validPearSetCount N₁ n ≤ validPearSetCount N₂ n := by
  have h2 : n * (n - 1) / 2 ≤ N₂ := h1.trans h12
  rw [validPearSetCount_eq_card_boundedPartitions h1,
    validPearSetCount_eq_card_boundedPartitions h2]
  set S₁ := surplus N₁ n
  set S₂ := surplus N₂ n
  have hS : S₁ ≤ S₂ := by
    dsimp only [S₁, S₂]
    rw [surplus_def, surplus_def]
    omega
  let i0 : Fin n := ⟨0, by omega⟩
  let step : (Fin n → ℕ) → (Fin n → ℕ) :=
    fun lam ↦ Function.update lam i0 (lam i0 + (S₂ - S₁))
  refine Finset.card_le_card_of_injOn step ?_ ?_
  · intro lam hlam
    obtain ⟨hanti, hsum⟩ := mem_boundedPartitions.mp hlam
    refine mem_boundedPartitions.mpr ⟨?_, ?_⟩
    · intro a b hab
      simp only [step, Function.update_apply]
      split_ifs with hb ha ha
      · exact le_rfl
      · exfalso
        have hb0 : b.1 = 0 := congrArg Fin.val hb
        have ha0 : a.1 = 0 := by have := Fin.le_def.mp hab; omega
        exact ha (Fin.ext ha0)
      · rw [ha] at hab
        exact (hanti hab).trans (Nat.le_add_right _ _)
      · exact hanti hab
    · simp only [step]
      rw [Finset.sum_update_of_mem (Finset.mem_univ i0)]
      have hsplit : ∑ i ∈ Finset.univ.erase i0, lam i + lam i0 = ∑ i : Fin n, lam i :=
        Finset.sum_erase_add Finset.univ lam (Finset.mem_univ i0)
      rw [Finset.erase_eq] at hsplit
      omega
  · intro lam₁ _ lam₂ _ heq
    ext j
    have hj := congrFun heq j
    simp only [step, Function.update_apply] at hj
    split_ifs at hj with h0
    · rw [h0]
      omega
    · exact hj

/-- Proposition 4 (`sec:surplus`), Part 3 (strict growth in surplus): when `2 ≤ n` and `S : ℕ`,
increasing the surplus by `2` strictly increases the number of valid pear distributions
(sharp even at `n = 2`, where `count(S) = ⌊S / 2⌋ + 1`). -/
theorem validPearSetCount_lt_add_two {n : ℕ} (hn : 2 ≤ n) (S : ℕ) :
    validPearSetCount (n * (n - 1) / 2 + S) n <
      validPearSetCount (n * (n - 1) / 2 + (S + 2)) n := by
  have h1 : n * (n - 1) / 2 ≤ n * (n - 1) / 2 + S := Nat.le_add_right _ _
  have h2 : n * (n - 1) / 2 ≤ n * (n - 1) / 2 + (S + 2) := Nat.le_add_right _ _
  rw [validPearSetCount_eq_card_boundedPartitions h1,
    validPearSetCount_eq_card_boundedPartitions h2]
  have hsur1 : surplus (n * (n - 1) / 2 + S) n = S := by
    rw [surplus_def]
    omega
  have hsur2 : surplus (n * (n - 1) / 2 + (S + 2)) n = S + 2 := by
    rw [surplus_def]
    omega
  rw [hsur1, hsur2]
  let i1 : Fin n := ⟨1, by omega⟩
  let bump : Fin n → ℕ := fun j ↦ if j.1 ≤ 1 then 1 else 0
  let step : (Fin n → ℕ) → (Fin n → ℕ) := fun lam j ↦ lam j + bump j
  let witness : Fin n → ℕ := fun j ↦ if j.1 = 0 then S + 2 else 0
  have hbump_anti : Antitone bump := by
    intro a b hab
    simp only [bump]
    have hab' : a.1 ≤ b.1 := Fin.le_def.mp hab
    split_ifs <;> omega
  have hbump_sum : ∑ j : Fin n, bump j = 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∑ x : Fin k, bump x.succ.succ = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [bump]
    rw [hrest]
    simp [bump]
  have hinj : Set.InjOn step (boundedPartitions S n) := by
    intro lam₁ _ lam₂ _ heq
    ext j
    have hj : lam₁ j + bump j = lam₂ j + bump j := congrFun heq j
    omega
  have hsub : (boundedPartitions S n).image step ⊆ boundedPartitions (S + 2) n := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨lam, hlam, rfl⟩
    obtain ⟨hanti, hsum⟩ := mem_boundedPartitions.mp hlam
    refine mem_boundedPartitions.mpr ⟨hanti.add hbump_anti, ?_⟩
    simp only [step, Finset.sum_add_distrib, hsum, hbump_sum]
  have hwit_mem : witness ∈ boundedPartitions (S + 2) n := by
    refine mem_boundedPartitions.mpr ⟨?_, ?_⟩
    · intro a b hab
      simp only [witness]
      have hab' : a.1 ≤ b.1 := Fin.le_def.mp hab
      split_ifs <;> omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [Fin.sum_univ_succ]
      have hrest : ∑ x : Fin (k + 1), witness x.succ = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [witness]
      rw [hrest]
      simp [witness]
  have hwit_not_mem : witness ∉ (boundedPartitions S n).image step := by
    rintro hmem
    rcases Finset.mem_image.mp hmem with ⟨lam, _, heq⟩
    have hval := congrFun heq i1
    simp only [step, bump, witness, i1, le_rfl, ↓reduceIte, one_ne_zero] at hval
    omega
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset hsub).mpr ⟨witness, hwit_mem, hwit_not_mem⟩)

/-- Proposition 4 (`sec:surplus`), Part 4 (unbounded growth): for any `n ≥ 2` and any target
`M : ℕ`, there exists a valid basket-problem instance `(N, n)` with `n ∣ N`,
`n(n - 1) / 2 ≤ N`, and `M ≤ validPearSetCount N n`. -/
theorem exists_validPearSetCount_ge {n : ℕ} (hn : 2 ≤ n) (M : ℕ) :
    ∃ N : ℕ, n ∣ N ∧ n * (n - 1) / 2 ≤ N ∧ M ≤ validPearSetCount N n := by
  have hgrow : ∀ k : ℕ, k + 1 ≤ validPearSetCount (n * (n - 1) / 2 + 2 * k) n := by
    intro k
    induction k with
    | zero =>
      simpa using one_le_validPearSetCount (by omega) le_rfl
    | succ m ih =>
      have hlt := validPearSetCount_lt_add_two hn (2 * m)
      have heq : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [heq]
      omega
  let N := n * (n * (n - 1) / 2 + 2 * M)
  refine ⟨N, dvd_mul_right n _, ?_, ?_⟩
  · have hle_N : n * (n - 1) / 2 + 2 * M ≤ N := by
      have : 1 * (n * (n - 1) / 2 + 2 * M) ≤ n * (n * (n - 1) / 2 + 2 * M) :=
        Nat.mul_le_mul_right _ (by omega)
      simpa [N] using this
    omega
  · have hle_N : n * (n - 1) / 2 + 2 * M ≤ N := by
      have : 1 * (n * (n - 1) / 2 + 2 * M) ≤ n * (n * (n - 1) / 2 + 2 * M) :=
        Nat.mul_le_mul_right _ (by omega)
      simpa [N] using this
    have hM : M ≤ M + 1 := Nat.le_succ M
    exact hM.trans
      ((hgrow M).trans (validPearSetCount_mono_surplus (by omega) (Nat.le_add_right _ _) hle_N))

end Papers.arxiv_2604_18619
