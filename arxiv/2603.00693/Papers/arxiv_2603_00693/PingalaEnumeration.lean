module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjorn Andreas Ager-Hart, Melissa Beerbower,
   Pamela E. Harris, Joakim Jakovleski, Matt McClinton, "Counting ℓ-Interval Fubini Rankings
   Through their Parking Outcomes", arXiv:2603.00693 (v1), https://arxiv.org/abs/2603.00693v1.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.KBonacci.Basic
public import Papers.arxiv_2603_00693.UnitFubiniEnumeration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm

/-!
# Pingala Numbers and Outcome Enumeration of `ℓ`-Interval Fubini Rankings

This module formalizes Section 4 (`arXiv:2603.00693v1`, L1074–L1235): defining the `ℓ`-Pingala
numbers (`Papers.arxiv_2603_00693.pingalaNumber`) via `Nat.kBonacci (ℓ + 1) (n + ℓ)`, proving
that weakly increasing `ℓ`-interval Fubini rankings obey the `(ℓ + 1)`-term Pingala recurrence and
are enumerated by `pingalaNumber ℓ n`, lifting the run-restriction shift bijection to `ℓ`-interval
Fubini rankings (`Papers.arxiv_2603_00693.intervalRunRestrictionEquivMonotone`), establishing the
multiset-product formula for `|(intervalOutcomePreimage π ℓ)|` and composition-sum formula for
`|(intervalFubiniRankings n ℓ)|`, and verifying the `π = 1342` (`4`) example.

## Main declarations

- `Papers.arxiv_2603_00693.pingalaNumber`, `Papers.arxiv_2603_00693.pingalaNumber_zero`,
  `Papers.arxiv_2603_00693.pingalaNumber_of_le`, `Papers.arxiv_2603_00693.pingalaNumber_of_gt`,
  `Papers.arxiv_2603_00693.pingalaNumber_zero_left`,
  `Papers.arxiv_2603_00693.pingalaNumber_one_eq_fib`,
  `Papers.arxiv_2603_00693.pingalaNumber_two_witness`: `ℓ`-Pingala numbers via `Nat.kBonacci`,
  seed values, recurrence, `ℓ = 0` and `ℓ = 1` Fibonacci identifications, and `P_n(2)` values.
- `Papers.arxiv_2603_00693.card_monotone_intervalFubiniRankings_recurrence_of_le`,
  `Papers.arxiv_2603_00693.card_monotone_intervalFubiniRankings_eq_pingala`,
  `Papers.arxiv_2603_00693.card_intervalOutcomePreimage_one`: Section 4 recurrence for weakly
  increasing `ℓ`-interval Fubini rankings and exact enumeration by `pingalaNumber ℓ n`.
- `Papers.arxiv_2603_00693.intervalRunRestrictionSet`,
  `Papers.arxiv_2603_00693.intervalRunRestrictionEquivMonotone`,
  `Papers.arxiv_2603_00693.card_intervalRunRestrictionSet`: run-restriction set `FR_τ(ℓ)` and
  bijection with weakly increasing `ℓ`-interval Fubini rankings of length
  `(runComposition π).blocksFun r`.
- `Papers.arxiv_2603_00693.smallRunLengths`, `Papers.arxiv_2603_00693.largeRunLengths`,
  `Papers.arxiv_2603_00693.card_intervalOutcomePreimage_eq_prod_pingala`,
  `Papers.arxiv_2603_00693.card_intervalOutcomePreimage`,
  `Papers.arxiv_2603_00693.intervalOutcomePreimage_witness_1342`: product and multiset
  enumeration of `intervalOutcomePreimage π ℓ` for all `ℓ : ℕ`, with explicit `π = 1342, ℓ = 2`
  verification.
- `Papers.arxiv_2603_00693.card_intervalFubiniRankings_eq_sum_comp`: composition formula for
  `|FR_n(ℓ)|` (`Corollary 4.1`).

## Source correspondence

- `Final.tex` (Section 4, `arXiv:2603.00693v1`):
  - Theorem 4.1:
    `card_monotone_intervalFubiniRankings_recurrence_of_le`.
  - Definition 4.1 & Eq. (9):
    `pingalaNumber`, `card_monotone_intervalFubiniRankings_eq_pingala`,
    `pingalaNumber_one_eq_fib`.
  - Definition (`FR_τ(ℓ)`, L1110–L1113) & Lemma 4.1: `intervalRunRestrictionSet`,
    `intervalRunRestrictionEquivMonotone`, `card_intervalRunRestrictionSet`.
  - Theorem 4.2: `smallRunLengths`, `largeRunLengths`,
    `card_intervalOutcomePreimage`, `card_intervalOutcomePreimage_eq_prod_pingala`.
  - Example (`π = 1342, ℓ = 2`, L1203–L1208): `intervalOutcomePreimage_witness_1342`.
  - Corollary 4.1:
    `card_intervalFubiniRankings_eq_sum_comp`.

## Formalization Notes

None for the main theorems; Corollary 4.1's proof at L1229 has a typographical exponent
`2^{c_1 - 1}` where L1215 correctly has `2^{c_i - 1}`, and the `π = 1342, ℓ = 2` example at
L1204 places run length `3 = ℓ + 1` in `B_π` rather than `S_π` (documented in
`ExamplesAndErrata.lean` and `README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open Combinatorics
open scoped BigOperators

/-! ### `ℓ`-Pingala numbers (`Definition 4.1`) -/

/-- The `n`-th *`ℓ`-Pingala number* `P_n(ℓ)`, defined via the canonical `(ℓ + 1)`-bonacci
sequence as `Nat.kBonacci (ℓ + 1) (n + ℓ)`:
- `P_0(ℓ) = 1`,
- `P_j(ℓ) = 2 ^ (j - 1)` for `1 ≤ j ≤ ℓ + 1`, and
- `P_n(ℓ) = ∑ x ∈ Finset.range (ℓ + 1), P_{n - 1 - x}(ℓ)` for `n ≥ ℓ + 2`. -/
def pingalaNumber (ℓ n : ℕ) : ℕ :=
  PaperLib.Nat.kBonacci (ℓ + 1) (n + ℓ)

/-- Definitional unfolding of `pingalaNumber` in terms of `PaperLib.Nat.kBonacci`. -/
theorem pingalaNumber_def (ℓ n : ℕ) :
    pingalaNumber ℓ n = PaperLib.Nat.kBonacci (ℓ + 1) (n + ℓ) :=
  rfl

/-- Seed value `P_0(ℓ) = 1`. -/
@[simp]
theorem pingalaNumber_zero (ℓ : ℕ) : pingalaNumber ℓ 0 = 1 := by
  simpa [pingalaNumber] using PaperLib.Nat.kBonacci_sub_one (k := ℓ + 1) (by omega)

/-- Initial-block formula: for `1 ≤ n ≤ ℓ + 1`, `pingalaNumber ℓ n = 2 ^ (n - 1)`. -/
theorem pingalaNumber_of_le (ℓ n : ℕ) (hn : 1 ≤ n) (hle : n ≤ ℓ + 1) :
    pingalaNumber ℓ n = 2 ^ (n - 1) := by
  rw [pingalaNumber]
  rcases eq_or_lt_of_le (Nat.zero_le ℓ) with h0 | hpos
  · have hℓ0 : ℓ = 0 := h0.symm
    have hn1 : n = 1 := by omega
    subst hℓ0 hn1
    simp [PaperLib.Nat.kBonacci_one_left]
  · have h2 : 2 ≤ ℓ + 1 := by omega
    have hlo : ℓ + 1 ≤ n + ℓ := by omega
    have hhi : n + ℓ < 2 * (ℓ + 1) := by omega
    rw [PaperLib.Nat.kBonacci_eq_two_pow_sub h2 hlo hhi]
    congr 1
    omega

/-- Recurrence formula: for `ℓ + 1 < n`,
`pingalaNumber ℓ n = ∑ x ∈ Finset.range (ℓ + 1), pingalaNumber ℓ (n - 1 - x)`. -/
theorem pingalaNumber_of_gt (ℓ n : ℕ) (hlt : ℓ + 1 < n) :
    pingalaNumber ℓ n = ∑ x ∈ Finset.range (ℓ + 1), pingalaNumber ℓ (n - 1 - x) := by
  rw [pingalaNumber, PaperLib.Nat.kBonacci_eq_sum (k := ℓ + 1) (by omega) (by omega)]
  have hsub : n + ℓ - (ℓ + 1) = n - 1 := by omega
  rw [hsub]
  symm
  refine Finset.sum_bij (fun x _ ↦ n - 1 - x + ℓ)
    (fun x hx ↦ by
      have hx' : x < ℓ + 1 := Finset.mem_range.mp hx
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      have h1 : x₁ < ℓ + 1 := Finset.mem_range.mp hx₁
      have h2 : x₂ < ℓ + 1 := Finset.mem_range.mp hx₂
      omega)
    (fun j hj ↦ by
      rcases Finset.mem_Ico.mp hj with ⟨hj1, hj2⟩
      exact ⟨n + ℓ - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

/-- Recurrence at `n + 1` whenever `ℓ + 1 ≤ n`. -/
theorem pingalaNumber_succ_of_le (ℓ n : ℕ) (hle : ℓ + 1 ≤ n) :
    pingalaNumber ℓ (n + 1) = ∑ x ∈ Finset.range (ℓ + 1), pingalaNumber ℓ (n - x) :=
  pingalaNumber_of_gt ℓ (n + 1) (by omega)

/-- For `ℓ = 0`, every `0`-Pingala number equals `1`. -/
@[simp]
theorem pingalaNumber_zero_left (n : ℕ) : pingalaNumber 0 n = 1 := by
  simp [pingalaNumber, PaperLib.Nat.kBonacci_one_left]

/-- For `ℓ = 1`, `pingalaNumber 1 n` equals the shifted Fibonacci number `Nat.fib (n + 1)`
(matching `F_1 = 1, F_2 = 2`). -/
@[simp]
theorem pingalaNumber_one_eq_fib (n : ℕ) : pingalaNumber 1 n = Nat.fib (n + 1) := by
  simp [pingalaNumber, PaperLib.Nat.kBonacci_two_eq_fib]

/-- Explicit small evaluations of the `2`-Pingala numbers used in Section 4 (`P_3(2) = 4`,
`P_4(2) = 7`, `P_5(2) = 13`). -/
theorem pingalaNumber_two_witness :
    pingalaNumber 2 0 = 1 ∧ pingalaNumber 2 1 = 1 ∧ pingalaNumber 2 2 = 2 ∧
      pingalaNumber 2 3 = 4 ∧ pingalaNumber 2 4 = 7 ∧ pingalaNumber 2 5 = 13 :=
  ⟨pingalaNumber_zero 2, PaperLib.Nat.tribonacci_three, PaperLib.Nat.tribonacci_four,
    PaperLib.Nat.tribonacci_five, PaperLib.Nat.tribonacci_six, PaperLib.Nat.tribonacci_seven⟩

/-! ### Weakly increasing `ℓ`-interval Fubini enumeration (`Theorem 4.1`) -/

/-- **Theorem 4.1** (`arXiv:2603.00693v1`, Section 4): if `ℓ + 1 ≤ n`, the count of weakly
increasing `ℓ`-interval Fubini rankings of length `n` satisfies the `(ℓ + 1)`-term recurrence
`∑ x ∈ Finset.range (ℓ + 1), |FR_{n - 1 - x}^↑(ℓ)|`. -/
theorem card_monotone_intervalFubiniRankings_recurrence_of_le {n ℓ : ℕ} (hle : ℓ + 1 ≤ n) :
    (Finset.univ.filter fun α : Fin n → Fin n ↦
        IsIntervalFubiniRanking α ℓ ∧ Monotone α).card =
      ∑ x ∈ Finset.range (ℓ + 1),
        (Finset.univ.filter fun β : Fin (n - 1 - x) → Fin (n - 1 - x) ↦
          IsIntervalFubiniRanking β ℓ ∧ Monotone β).card := by
  have hrec := card_monotone_intervalFubiniRankings_recurrence n ℓ (by omega)
  rwa [min_eq_left hle] at hrec

/-- Exact enumeration of weakly increasing `ℓ`-interval Fubini rankings of length `n` for all
`n, ℓ : ℕ` (`arXiv:2603.00693v1`, Eq. 9): `|FR_n^↑(ℓ)| = P_n(ℓ)`. -/
theorem card_monotone_intervalFubiniRankings_eq_pingala (n ℓ : ℕ) :
    (Finset.univ.filter fun α : Fin n → Fin n ↦
        IsIntervalFubiniRanking α ℓ ∧ Monotone α).card = pingalaNumber ℓ n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · have h0 : (Finset.univ.filter fun α : Fin 0 → Fin 0 ↦
          IsIntervalFubiniRanking α ℓ ∧ Monotone α).card = 1 := by
        have huniv : (Finset.univ.filter fun α : Fin 0 → Fin 0 ↦
            IsIntervalFubiniRanking α ℓ ∧ Monotone α) = Finset.univ := by
          ext α
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          refine ⟨⟨⟨fun h ↦ absurd h (Nat.not_lt_zero 0), fun j ↦ j.elim0⟩, fun r ↦ r.elim0⟩,
            fun a ↦ a.elim0⟩
        rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        decide
      rw [h0, pingalaNumber_zero]
    · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      by_cases hle : m ≤ ℓ + 1
      · rw [card_monotone_intervalFubiniRankings_of_le hm_pos hle,
          pingalaNumber_of_le ℓ m hm_pos hle]
      · have hgt : ℓ + 1 < m := Nat.lt_of_not_ge hle
        rw [card_monotone_intervalFubiniRankings_recurrence_of_le hgt.le,
          pingalaNumber_of_gt ℓ m hgt]
        refine Finset.sum_congr rfl fun x _ ↦ ih (m - 1 - x) (by omega)

/-- For every `n, ℓ : ℕ`, the number of `ℓ`-interval Fubini rankings of length `n` with identity
parking outcome `1` equals `pingalaNumber ℓ n`. -/
theorem card_intervalOutcomePreimage_one (n ℓ : ℕ) :
    (intervalOutcomePreimage (1 : Equiv.Perm (Fin n)) ℓ).card = pingalaNumber ℓ n := by
  rw [← card_monotone_intervalFubiniRankings_eq_pingala n ℓ]
  refine Finset.card_bij (fun α _ ↦ α)
    (fun α hα ↦ by
      obtain ⟨hα_int, hpo⟩ := mem_intervalOutcomePreimage.mp hα
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα_int,
        (parkingOutcome_eq_one_iff_monotone hα_int.1).mp hpo⟩)
    (fun _ _ _ _ h ↦ h)
    (fun α hα ↦ by
      obtain ⟨hα_int, hα_mono⟩ := (Finset.mem_filter.mp hα).2
      exact ⟨α, mem_intervalOutcomePreimage.mpr
        ⟨hα_int, (parkingOutcome_eq_one_iff_monotone hα_int.1).mpr hα_mono⟩, rfl⟩)

/-! ### `ℓ`-interval run restrictions (`Lemma 4.1`) -/

/-- The finset `FR_τ(ℓ)` of restrictions `α|_τ` of `ℓ`-interval Fubini rankings
`α ∈ O⁻¹_{FR_n(ℓ)}(π)` to the `r`-th run `τ` of `π`. -/
noncomputable def intervalRunRestrictionSet {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length) (ℓ : ℕ) :
    Finset (Fin ((runComposition π).blocksFun r) → Fin n) :=
  (intervalOutcomePreimage π ℓ).image (runRestriction π r)

/-- Definitional unfolding of `intervalRunRestrictionSet`. -/
theorem intervalRunRestrictionSet_def {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length) (ℓ : ℕ) :
    intervalRunRestrictionSet π r ℓ = (intervalOutcomePreimage π ℓ).image (runRestriction π r) :=
  rfl

/-- Membership characterization for `intervalRunRestrictionSet`. -/
@[simp, grind =]
theorem mem_intervalRunRestrictionSet {n ℓ : ℕ} {π : Equiv.Perm (Fin n)}
    {r : Fin (runComposition π).length} {β : Fin ((runComposition π).blocksFun r) → Fin n} :
    β ∈ intervalRunRestrictionSet π r ℓ ↔
      ∃ α ∈ intervalOutcomePreimage π ℓ, runRestriction π r α = β := by
  simp [intervalRunRestrictionSet_def]

/-- Every `ℓ`-interval run restriction belongs to the unrestricted run restriction set `FR_τ`. -/
theorem intervalRunRestrictionSet_subset {n ℓ : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length) :
    intervalRunRestrictionSet π r ℓ ⊆ runRestrictionSet π r := by
  intro β hβ
  obtain ⟨α, hα, rfl⟩ := mem_intervalRunRestrictionSet.mp hβ
  obtain ⟨hα_int, hpo⟩ := mem_intervalOutcomePreimage.mp hα
  exact mem_runRestrictionSet.mpr ⟨α, mem_fubiniOutcomePreimage.mpr ⟨hα_int.1, hpo⟩, rfl⟩

/-- **Lemma 4.1** (`arXiv:2603.00693v1`, Section 4): restricting the shift map
`runRestrictionEquivMonotone π r` defines a bijection between `intervalRunRestrictionSet π r ℓ`
and weakly increasing `ℓ`-interval Fubini rankings of length `(runComposition π).blocksFun r`. -/
noncomputable def intervalRunRestrictionEquivMonotone {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length) (ℓ : ℕ) :
    {β : Fin ((runComposition π).blocksFun r) → Fin n //
      β ∈ intervalRunRestrictionSet π r ℓ} ≃
      {f : Fin ((runComposition π).blocksFun r) → Fin ((runComposition π).blocksFun r) //
        IsIntervalFubiniRanking f ℓ ∧ Monotone f} where
  toFun β :=
    let β' : {x : Fin ((runComposition π).blocksFun r) → Fin n // x ∈ runRestrictionSet π r} :=
      ⟨β.1, intervalRunRestrictionSet_subset π r β.2⟩
    let f := runRestrictionEquivMonotone π r β'
    have hle : ∀ w : Fin ((runComposition π).blocksFun r), prefCount f.1 w ≤ ℓ + 1 := by
      refine (forall_prefCount_runRestrictionEquivMonotone_le_iff π r β' (ℓ + 1)).mpr fun v ↦ ?_
      by_cases hv : ∃ j : Fin ((runComposition π).blocksFun r), β.1 j = v
      · rcases hv with ⟨j, rfl⟩
        obtain ⟨α, hα, hαβ⟩ := mem_intervalRunRestrictionSet.mp β.2
        obtain ⟨hα_int, hpo⟩ := mem_intervalOutcomePreimage.mp hα
        have hα_fub : α ∈ fubiniOutcomePreimage π :=
          mem_fubiniOutcomePreimage.mpr ⟨hα_int.1, hpo⟩
        have hcnt := card_filter_runRestriction_eq hα_fub r j
        rw [← hαβ]
        change (Finset.univ.filter fun j' : Fin ((runComposition π).blocksFun r) ↦
            runRestriction π r α j' = runRestriction π r α j).card ≤ ℓ + 1
        rw [hcnt]
        exact hα_int.2 _
      · have h0 : (Finset.univ.filter fun j' : Fin ((runComposition π).blocksFun r) ↦
            β'.1 j' = v).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _
          exact fun h ↦ hv ⟨j, h⟩
        omega
    ⟨f.1, ⟨f.2.1, hle⟩, f.2.2⟩
  invFun f :=
    let β_all : ∀ r' : Fin (runComposition π).length,
        Fin ((runComposition π).blocksFun r') → Fin ((runComposition π).blocksFun r') :=
      fun r' ↦
        if h : r' = r then
          fun j' ↦ Fin.cast (congrArg (runComposition π).blocksFun h.symm)
            (f.1 (Fin.cast (congrArg (runComposition π).blocksFun h) j'))
        else id
    let α := glueRuns π β_all
    have hβ_all : ∀ r' : Fin (runComposition π).length,
        IsIntervalFubiniRanking (β_all r') ℓ ∧ Monotone (β_all r') := by
      intro r'
      rcases eq_or_ne r' r with rfl | h
      · simpa [β_all] using f.2
      · simp only [β_all, h, ↓reduceDIte]
        have hid : IsIntervalFubiniRanking (id : Fin ((runComposition π).blocksFun r') →
            Fin ((runComposition π).blocksFun r')) ℓ := by
          refine ⟨isFubiniRanking_of_perm 1, fun w ↦ ?_⟩
          rw [prefCount_def]
          have hcard : (Finset.univ.filter fun j : Fin ((runComposition π).blocksFun r') ↦
              id j = w) = {w} := by
            ext j; simp
          rw [hcard, Finset.card_singleton]
          omega
        exact ⟨hid, monotone_id⟩
    have hα_fub : IsFubiniRanking α := isFubiniRanking_glueRuns π β_all fun r' ↦ (hβ_all r').1.1
    have hα_po : parkingOutcome α (isParkingFunction_of_isFubiniRanking hα_fub) = π :=
      parkingOutcome_glueRuns π β_all fun r' ↦ ⟨(hβ_all r').1.1, (hβ_all r').2⟩
    have hα_le : ∀ v : Fin n, prefCount α v ≤ ℓ + 1 :=
      (prefCount_glueRuns_le_iff π β_all (ℓ + 1)).mpr fun r' w ↦ (hβ_all r').1.2 w
    have hα_mem : α ∈ intervalOutcomePreimage π ℓ :=
      mem_intervalOutcomePreimage.mpr ⟨⟨hα_fub, hα_le⟩, hα_po⟩
    ⟨runRestriction π r α, mem_intervalRunRestrictionSet.mpr ⟨α, hα_mem, rfl⟩⟩
  left_inv β := by
    apply Subtype.ext
    dsimp only
    let β_all : ∀ r' : Fin (runComposition π).length,
        Fin ((runComposition π).blocksFun r') → Fin ((runComposition π).blocksFun r') :=
      fun r' ↦
        if h : r' = r then
          fun j' ↦ Fin.cast (congrArg (runComposition π).blocksFun h.symm)
            ((runRestrictionEquivMonotone π r
              ⟨β.1, intervalRunRestrictionSet_subset π r β.2⟩).1
              (Fin.cast (congrArg (runComposition π).blocksFun h) j'))
        else id
    let α := glueRuns π β_all
    let β_sub : {x : Fin ((runComposition π).blocksFun r) → Fin n // x ∈ runRestrictionSet π r} :=
      ⟨β.1, intervalRunRestrictionSet_subset π r β.2⟩
    let α_sub : {x : Fin ((runComposition π).blocksFun r) → Fin n // x ∈ runRestrictionSet π r} :=
      ⟨runRestriction π r α, mem_runRestrictionSet.mpr
        ⟨α, fubiniOutcomePreimage_subset_fubiniRankings π |> fun _ ↦
          mem_fubiniOutcomePreimage.mpr ⟨isFubiniRanking_glueRuns π β_all fun r' ↦ by
            rcases eq_or_ne r' r with rfl | h
            · simpa [β_all] using (runRestrictionEquivMonotone π r' β_sub).2.1
            · simp only [β_all, h, ↓reduceDIte]
              exact isFubiniRanking_of_perm 1,
          parkingOutcome_glueRuns π β_all fun r' ↦ by
            rcases eq_or_ne r' r with rfl | h
            · simpa [β_all] using (runRestrictionEquivMonotone π r' β_sub).2
            · simp only [β_all, h, ↓reduceDIte]
              exact ⟨isFubiniRanking_of_perm 1, monotone_id⟩⟩, rfl⟩⟩
    have heq : runRestrictionEquivMonotone π r α_sub = runRestrictionEquivMonotone π r β_sub := by
      apply Subtype.ext
      ext j : 1
      rw [Fin.ext_iff, runRestrictionEquivMonotone_apply]
      dsimp only [α_sub, α, runRestriction_apply]
      rw [glueRuns_runSlice, glueRuns_runSlice]
      simp only [β_all, ↓reduceDIte, Fin.cast_eq_self]
      have hf := (runRestrictionEquivMonotone π r β_sub).2
      have hf0 : ((runRestrictionEquivMonotone π r β_sub).1
          ⟨0, blocksFun_pos (runComposition π) r⟩ : ℕ) = 0 := by
        have hchar := (isFubiniRanking_iff_eq_card_lt (runRestrictionEquivMonotone π r β_sub).1).mp
          hf.1 ⟨0, blocksFun_pos (runComposition π) r⟩
        have hemp : (Finset.univ.filter fun j' : Fin ((runComposition π).blocksFun r) ↦
            (runRestrictionEquivMonotone π r β_sub).1 j' <
              (runRestrictionEquivMonotone π r β_sub).1
                ⟨0, blocksFun_pos (runComposition π) r⟩) = ∅ := by
          ext j'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt]
          exact hf.2 (Fin.le_def.mpr (Nat.zero_le _))
        rw [hemp, Finset.card_empty] at hchar
        exact hchar
      rw [hf0, add_zero]
      dsimp only [β_sub]
      omega
    exact congrArg Subtype.val ((runRestrictionEquivMonotone π r).injective heq)
  right_inv f := by
    apply Subtype.ext
    ext j : 1
    rw [Fin.ext_iff]
    dsimp only
    rw [runRestrictionEquivMonotone_apply]
    dsimp only [runRestriction_apply]
    rw [glueRuns_runSlice, glueRuns_runSlice]
    simp only [↓reduceDIte, Fin.cast_eq_self]
    have hf0 : (f.1 ⟨0, blocksFun_pos (runComposition π) r⟩ : ℕ) = 0 := by
      have hchar := (isFubiniRanking_iff_eq_card_lt f.1).mp f.2.1.1
        ⟨0, blocksFun_pos (runComposition π) r⟩
      have hemp : (Finset.univ.filter fun j' : Fin ((runComposition π).blocksFun r) ↦
          f.1 j' < f.1 ⟨0, blocksFun_pos (runComposition π) r⟩) = ∅ := by
        ext j'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]
        exact f.2.2 (Fin.le_def.mpr (Nat.zero_le _))
      rw [hemp, Finset.card_empty] at hchar
      exact hchar
    rw [hf0, add_zero]
    omega

/-- Forward evaluation of `intervalRunRestrictionEquivMonotone`. -/
@[simp]
theorem intervalRunRestrictionEquivMonotone_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length) (ℓ : ℕ)
    (β : {β : Fin ((runComposition π).blocksFun r) → Fin n //
      β ∈ intervalRunRestrictionSet π r ℓ})
    (j : Fin ((runComposition π).blocksFun r)) :
    ((intervalRunRestrictionEquivMonotone π r ℓ β).1 j : ℕ) =
      (β.1 j : ℕ) - (β.1 ⟨0, blocksFun_pos (runComposition π) r⟩ : ℕ) :=
  rfl

/-- Cardinality of the `ℓ`-interval run restriction set `FR_τ(ℓ)`:
`|(intervalRunRestrictionSet π r ℓ)| = pingalaNumber ℓ ((runComposition π).blocksFun r)`. -/
theorem card_intervalRunRestrictionSet {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length) (ℓ : ℕ) :
    (intervalRunRestrictionSet π r ℓ).card = pingalaNumber ℓ ((runComposition π).blocksFun r) := by
  rw [← Fintype.card_coe, Fintype.card_congr (intervalRunRestrictionEquivMonotone π r ℓ),
    Fintype.card_subtype]
  exact card_monotone_intervalFubiniRankings_eq_pingala ((runComposition π).blocksFun r) ℓ

/-! ### Multiset-product and composition formulas (`Theorem 4.2` & `Corollary 4.1`) -/

/-- The multiset `S_π` of run lengths of `π` that are `≤ ℓ + 1`. -/
def smallRunLengths {n : ℕ} (π : Equiv.Perm (Fin n)) (ℓ : ℕ) : Multiset ℕ :=
  (Multiset.ofList (runComposition π).blocks).filter (· ≤ ℓ + 1)

/-- Definitional unfolding of `smallRunLengths`. -/
theorem smallRunLengths_def {n : ℕ} (π : Equiv.Perm (Fin n)) (ℓ : ℕ) :
    smallRunLengths π ℓ = (Multiset.ofList (runComposition π).blocks).filter (· ≤ ℓ + 1) :=
  rfl

/-- Membership characterization for `smallRunLengths`. -/
@[simp, grind =]
theorem mem_smallRunLengths {n ℓ s : ℕ} {π : Equiv.Perm (Fin n)} :
    s ∈ smallRunLengths π ℓ ↔ s ∈ (runComposition π).blocks ∧ s ≤ ℓ + 1 := by
  simp [smallRunLengths_def]

/-- The multiset `B_π` of run lengths of `π` that are strictly larger than `ℓ + 1`. -/
def largeRunLengths {n : ℕ} (π : Equiv.Perm (Fin n)) (ℓ : ℕ) : Multiset ℕ :=
  (Multiset.ofList (runComposition π).blocks).filter (ℓ + 1 < ·)

/-- Definitional unfolding of `largeRunLengths`. -/
theorem largeRunLengths_def {n : ℕ} (π : Equiv.Perm (Fin n)) (ℓ : ℕ) :
    largeRunLengths π ℓ = (Multiset.ofList (runComposition π).blocks).filter (ℓ + 1 < ·) :=
  rfl

/-- Membership characterization for `largeRunLengths`. -/
@[simp, grind =]
theorem mem_largeRunLengths {n ℓ b : ℕ} {π : Equiv.Perm (Fin n)} :
    b ∈ largeRunLengths π ℓ ↔ b ∈ (runComposition π).blocks ∧ ℓ + 1 < b := by
  simp [largeRunLengths_def]

/-- Product-of-Pingala-numbers formula for the number of `ℓ`-interval Fubini rankings with fixed
parking outcome `π`. -/
theorem card_intervalOutcomePreimage_eq_prod_pingala {n : ℕ} (π : Equiv.Perm (Fin n)) (ℓ : ℕ) :
    (intervalOutcomePreimage π ℓ).card =
      ∏ r : Fin (runComposition π).length,
        pingalaNumber ℓ ((runComposition π).blocksFun r) := by
  rw [card_intervalOutcomePreimage_eq_prod π ℓ]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  exact card_monotone_intervalFubiniRankings_eq_pingala ((runComposition π).blocksFun r) ℓ

/-- **Theorem 4.2** (`arXiv:2603.00693v1`, Section 4): for all `n, ℓ : ℕ` (generalizing `ℓ ≥ 1`)
and every `π : Equiv.Perm (Fin n)`,
`|(intervalOutcomePreimage π ℓ)| = (∏ s ∈ S_π, 2 ^ (s - 1)) * (∏ b ∈ B_π, P_b(ℓ))`. -/
theorem card_intervalOutcomePreimage {n : ℕ} (π : Equiv.Perm (Fin n)) (ℓ : ℕ) :
    (intervalOutcomePreimage π ℓ).card =
      ((smallRunLengths π ℓ).map fun s ↦ 2 ^ (s - 1)).prod *
        ((largeRunLengths π ℓ).map fun b ↦ pingalaNumber ℓ b).prod := by
  rw [card_intervalOutcomePreimage_eq_prod_pingala π ℓ]
  have hprod_list :
      (∏ r : Fin (runComposition π).length, pingalaNumber ℓ ((runComposition π).blocksFun r)) =
        ((runComposition π).blocks.map (pingalaNumber ℓ)).prod := by
    rw [← List.prod_ofFn]
    congr 1
    refine List.ext_getElem (by simp [Composition.length]) fun i hi₁ hi₂ ↦ ?_
    simp [Composition.blocksFun]
  rw [hprod_list, ← Multiset.prod_coe, ← Multiset.map_coe]
  have hsplit :
      (Multiset.ofList (runComposition π).blocks) =
        smallRunLengths π ℓ + largeRunLengths π ℓ := by
    ext x
    simp only [smallRunLengths_def, largeRunLengths_def, Multiset.count_add,
      Multiset.count_filter]
    by_cases hx : x ≤ ℓ + 1
    · have hgt : ¬ (ℓ + 1 < x) := by omega
      simp [hx, hgt]
    · have hgt : ℓ + 1 < x := by omega
      simp [hx, hgt]
  conv_lhs => rw [hsplit, Multiset.map_add, Multiset.prod_add]
  congr 1
  congr 1
  refine Multiset.map_congr rfl fun s hs ↦ ?_
  rcases mem_smallRunLengths.mp hs with ⟨hs_mem, hs_le⟩
  exact pingalaNumber_of_le ℓ s ((runComposition π).blocks_pos hs_mem) hs_le

/-- Section 4 worked example (`arXiv:2603.00693v1`, L1203–L1208): for `π = 1342`
(0-indexed `![0, 2, 3, 1]`) and `ℓ = 2`, the runs have lengths `3` and `1` (both `≤ ℓ + 1 = 3`,
so `smallRunLengths π 2 = {3, 1}` and `largeRunLengths π 2 = 0`), and `intervalOutcomePreimage π 2`
consists of the `4` rankings `{(1,4,1,1), (1,4,1,3), (1,4,2,2), (1,4,2,3)}` (0-indexed). -/
theorem intervalOutcomePreimage_witness_1342 :
    let π : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective (![0, 2, 3, 1] : Fin 4 → Fin 4) (by decide)
    smallRunLengths π 2 = ({3, 1} : Multiset ℕ) ∧
      largeRunLengths π 2 = (0 : Multiset ℕ) ∧
      (intervalOutcomePreimage π 2).card = 4 ∧
      intervalOutcomePreimage π 2 =
        {![0, 3, 0, 0], ![0, 3, 0, 2], ![0, 3, 1, 1], ![0, 3, 1, 2]} := by
  intro π
  have hdesc : permDescentIndices π = {⟨2, by decide⟩} := by
    ext j; fin_cases j <;> decide
  have hcomp : runComposition π = ⟨[3, 1], by decide, by decide⟩ := by
    apply Composition.boundaries_injective 4
    ext x
    rw [mem_boundaries_runComposition, hdesc]
    fin_cases x <;> decide
  have hblks : (runComposition π).blocks = [3, 1] := by rw [hcomp]
  have hs : smallRunLengths π 2 = ({3, 1} : Multiset ℕ) := by
    rw [smallRunLengths_def, hblks]
    decide
  have hl : largeRunLengths π 2 = (0 : Multiset ℕ) := by
    rw [largeRunLengths_def, hblks]
    decide
  have hcard : (intervalOutcomePreimage π 2).card = 4 := by
    rw [card_intervalOutcomePreimage π 2, hs, hl]
    decide
  have hsub : {![0, 3, 0, 0], ![0, 3, 0, 2], ![0, 3, 1, 1], ![0, 3, 1, 2]} ⊆
      intervalOutcomePreimage π 2 := by
    let πinv : Equiv.Perm (Fin 4) :=
      Equiv.mk (![0, 3, 1, 2] : Fin 4 → Fin 4) (![0, 2, 3, 1] : Fin 4 → Fin 4)
        (by decide) (by decide)
    have hπ_eq : πinv⁻¹ = π := by
      ext i
      fin_cases i <;> decide
    have hmem : ∀ α : Fin 4 → Fin 4, IsIntervalFubiniRanking α 2 →
        (∀ c : Fin 4, α c ≤ πinv c) →
        (∀ c c' : Fin 4, α c ≤ πinv c' → πinv c' < πinv c → c' < c) →
        α ∈ intervalOutcomePreimage π 2 := fun α hα hle hmin ↦
      mem_intervalOutcomePreimage.mpr
        ⟨hα, (parkingOutcome_eq_of_spec α (isParkingFunction_of_isFubiniRanking hα.1)
          πinv hle hmin).trans hπ_eq⟩
    intro α hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl <;> exact hmem _ (by decide) (by decide) (by decide)
  have heq : intervalOutcomePreimage π 2 =
      {![0, 3, 0, 0], ![0, 3, 0, 2], ![0, 3, 1, 1], ![0, 3, 1, 2]} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)).symm
  exact ⟨hs, hl, hcard, heq⟩

/-- **Corollary 4.1** (`arXiv:2603.00693v1`, Section 4): for every `1 ≤ n` and `ℓ : ℕ`,
the number of `ℓ`-interval Fubini rankings of length `n` equals the composition-weighted sum
of powers of two (for parts `≤ ℓ + 1`) and `ℓ`-Pingala numbers (for parts `> ℓ + 1`). -/
theorem card_intervalFubiniRankings_eq_sum_comp {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    (intervalFubiniRankings n ℓ).card =
      ∑ k ∈ Finset.Icc 1 n,
        ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = k),
          compPermCount n c *
            ((∏ r ∈ Finset.univ.filter (fun r : Fin c.length ↦ c.blocksFun r ≤ ℓ + 1),
                2 ^ (c.blocksFun r - 1)) *
              (∏ r ∈ Finset.univ.filter (fun r : Fin c.length ↦ ℓ + 1 < c.blocksFun r),
                pingalaNumber ℓ (c.blocksFun r))) := by
  rw [card_intervalFubiniRankings_eq_sum_outcome n ℓ]
  have hcongr : ∑ π : Equiv.Perm (Fin n), (intervalOutcomePreimage π ℓ).card =
      ∑ π : Equiv.Perm (Fin n),
        ∏ r : Fin (runComposition π).length,
          pingalaNumber ℓ ((runComposition π).blocksFun r) :=
    Finset.sum_congr rfl fun π _ ↦ card_intervalOutcomePreimage_eq_prod_pingala π ℓ
  rw [hcongr, sum_perm_prod_blocksFun hn (pingalaNumber ℓ)]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin c.length ↦
      c.blocksFun r ≤ ℓ + 1)]
  congr 1
  · refine Finset.prod_congr rfl fun r hr ↦ ?_
    exact pingalaNumber_of_le ℓ (c.blocksFun r) (blocksFun_pos c r)
      (Finset.mem_filter.mp hr).2
  · have hfilt : Finset.univ.filter (fun r : Fin c.length ↦ ¬ c.blocksFun r ≤ ℓ + 1) =
        Finset.univ.filter (fun r : Fin c.length ↦ ℓ + 1 < c.blocksFun r) := by
      ext r; simp [not_le]
    rw [hfilt]

end Papers.arxiv_2603_00693
