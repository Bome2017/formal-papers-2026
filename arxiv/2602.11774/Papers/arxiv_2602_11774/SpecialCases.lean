module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Bradford, "A solution to the Straus
   Erdős Conjecture", arXiv:2602.11774 (v1), https://arxiv.org/abs/2602.11774v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2602_11774.CongruenceFamilies

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Explicit $k = 0$ Congruence Classes and Small-Prime Witnesses (`arXiv:2602.11774v1`)

This module formalizes the opening prime-case observations, all eight explicit `k = 0` Type I and
Type II congruence-class identities, the small-prime witnesses, and the finite non-covering
obstruction from `Perhaps.tex` (`arXiv:2602.11774v1`, lines 77–81
and 123–139), built under standard Lean axioms over `Papers.arxiv_2602_11774.CongruenceFamilies`
and `PaperLib.NumberTheory.Diophantine.ErdosStraus.Basic`.

## Main declarations

- `Papers.arxiv_2602_11774.prime_solution_structure`: opening classification at prime targets
  (`¬ p ∣ x`, `p ∣ z`, Mordell Type I / Type II partition, uniqueness of `(1, 2, 2)` at `p = 2`,
  greedy two-term identity and at least two distinct solutions for `p ≡ 3 (mod 4)`).
- `Papers.arxiv_2602_11774.k0_mod_44_typeI`, `Papers.arxiv_2602_11774.k0_mod_44_typeII`:
  explicit `k = 0`, `l = 1` congruence classes `p % 44 = 29` (Type I) and `p % 44 = 41` (Type II).
- `Papers.arxiv_2602_11774.k0_mod_20_typeI`, `Papers.arxiv_2602_11774.k0_mod_20_typeII`:
  explicit `k = 0`, `l = 2` congruence classes `p % 20 = 13` (Type I) and `p % 20 = 17` (Type II).
- `Papers.arxiv_2602_11774.k0_mod_8_typeI`, `Papers.arxiv_2602_11774.k0_mod_8_typeII`:
  explicit `k = 0`, `l = 4` congruence classes `p % 8 = 5` (both Type I and Type II).
- `Papers.arxiv_2602_11774.k0_mod_140_typeI`, `Papers.arxiv_2602_11774.k0_mod_140_typeII`:
  explicit `k = 0`, `l = 5` congruence classes `p % 140 = 93` (Type I) and `p % 140 = 137`
  (Type II).
- `Papers.arxiv_2602_11774.primes_mod_four_eq_one_lt_30`: exact enumeration of the first four
  primes congruent to `1` modulo `4` (`5, 13, 17, 29`).
- `Papers.arxiv_2602_11774.k0_witness_first_four_primes`,
  `Papers.arxiv_2602_11774.k0_witness_remaining_classes`: concrete prime witnesses inhabiting
  all eight `k = 0` congruence classes (`5, 13, 17, 29, 41, 233, 137`).
- `Papers.arxiv_2602_11774.prime_89_not_covered_by_k0`: witness `p = 89` (`p % 4 = 1`) missing
  all eight `k = 0` congruence classes, showing that the `k = 0` layer alone does not form a
  covering system.
- `Papers.arxiv_2602_11774.not_finite_covering_system_bradford`: no finite subcollection of
  admissible Bradford congruence classes forms a covering system for `{m : ℕ | m % 4 = 1}`.

## Source correspondence

- `Perhaps.tex` (`arXiv:2602.11774v1`):
  - Lines 77–81 (unique solution at `p = 2`, greedy two-term decomposition and multiple solutions
    for `p ≡ 3 (mod 4)`, prime divisibility `p ∤ x`, `p ∣ z`, Type I / Type II nomenclature):
    `Papers.arxiv_2602_11774.prime_solution_structure`.
  - Lines 123–138 (eight `k = 0` congruence classes modulo `44, 20, 8, 140`):
    `Papers.arxiv_2602_11774.k0_mod_44_typeI`,
    `Papers.arxiv_2602_11774.k0_mod_44_typeII`,
    `Papers.arxiv_2602_11774.k0_mod_20_typeI`,
    `Papers.arxiv_2602_11774.k0_mod_20_typeII`,
    `Papers.arxiv_2602_11774.k0_mod_8_typeI`,
    `Papers.arxiv_2602_11774.k0_mod_8_typeII`,
    `Papers.arxiv_2602_11774.k0_mod_140_typeI`,
    `Papers.arxiv_2602_11774.k0_mod_140_typeII`.
  - Line 139 (first four primes `5, 13, 17, 29 ≡ 1 (mod 4)` and covering-system context):
    `Papers.arxiv_2602_11774.primes_mod_four_eq_one_lt_30`,
    `Papers.arxiv_2602_11774.k0_witness_first_four_primes`,
    `Papers.arxiv_2602_11774.k0_witness_remaining_classes`,
    `Papers.arxiv_2602_11774.prime_89_not_covered_by_k0`,
    `Papers.arxiv_2602_11774.not_finite_covering_system_bradford`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_11774

open Nat PaperLib

/-! ### 1. Opening Classification at Prime Targets -/

/-- Opening prime-target classification: for every prime `p` and ordered Erdős–Straus solution
`(x, y, z)` for `p`, we have `¬ p ∣ x`, `p ∣ z`, and `(x, y, z)` is either Type I or Type II;
at `p = 2`, `(1, 2, 2)` is the unique solution; and for every prime `p ≡ 3 (mod 4)`,
`4 / p = 4 / (p + 1) + 4 / (p * (p + 1))` and at least two distinct ordered 3-term solutions
exist. -/
theorem prime_solution_structure :
    (∀ {p x y z : ℕ}, p.Prime → Nat.IsErdosStrausSolution p x y z →
      ¬ p ∣ x ∧ p ∣ z ∧
        (Nat.IsErdosStrausSolution.IsTypeI p x y z ∨
          Nat.IsErdosStrausSolution.IsTypeII p x y z)) ∧
    ((4 : ℚ) / 2 = 1 / 1 + 1 / 2 + 1 / 2 ∧
      Nat.IsErdosStrausSolution 2 1 2 2 ∧
      (∀ x y z : ℕ, Nat.IsErdosStrausSolution 2 x y z → (x, y, z) = (1, 2, 2)) ∧
      ∃! t : ℕ × ℕ × ℕ, Nat.IsErdosStrausSolution 2 t.1 t.2.1 t.2.2) ∧
    (∀ {p : ℕ}, p.Prime → p % 4 = 3 →
      (4 : ℚ) / p = 4 / (p + 1) + 4 / (p * (p + 1)) ∧
      ∃ t₁ t₂ : ℕ × ℕ × ℕ, t₁ ≠ t₂ ∧
        Nat.IsErdosStrausSolution p t₁.1 t₁.2.1 t₁.2.2 ∧
        Nat.IsErdosStrausSolution p t₂.1 t₂.2.1 t₂.2.2) := by
  refine ⟨fun {_ _ _ _} hp hsol ↦
      ⟨hsol.not_dvd_fst hp, hsol.dvd_thd hp, hsol.isTypeI_or_isTypeII⟩,
    ?_, fun {p} _ hmod ↦ ?_⟩
  · obtain ⟨t, _, huniq⟩ := Nat.existsUnique_isErdosStrausSolution_two
    have h122 : Nat.IsErdosStrausSolution 2 1 2 2 :=
      Nat.isErdosStrausSolution_two_iff.mpr ⟨rfl, rfl, rfl⟩
    refine ⟨by norm_num, h122, fun x y z h ↦ ?_, Nat.existsUnique_isErdosStrausSolution_two⟩
    exact (huniq (x, y, z) h).trans (huniq (1, 2, 2) h122).symm
  · have hrat := (Nat.four_div_eq_greedy_of_mod_four_eq_three hmod).1
    push_cast at hrat
    exact ⟨hrat, Nat.exists_two_distinct_isErdosStrausSolution_mod_four_eq_three hmod⟩

/-! ### 2. All Eight Explicit `k = 0` Congruence-Class Identities -/

private lemma k0_typeI_of_params {l a M n p : ℕ} {aQ lQ : ℚ} (hl1 : 1 ≤ l) (hl2 : l ≤ 6)
    (ha : a + l = 12) (haQ : (a : ℚ) = aQ) (hlQ : (l : ℚ) = lQ)
    (hM : bradfordModulus 0 l = M) (hn : (3 : ℤ) * n ≡ -1 [ZMOD M])
    (hp : p.Prime) (hmod : p % M = n) :
    (4 : ℚ) / p = aQ / (3 * p + 1) + lQ / (3 * p + 1) + 4 / (p * (3 * p + 1)) ∧
      Nat.IsErdosStrausSolution.IsTypeI p
        ((3 * p + 1) / a) ((3 * p + 1) / l) (p * (3 * p + 1) / 4) := by
  have hl2' : l ≤ 2 * (4 * 0 + 3) := by omega
  have hn' : ((4 * 0 + 3 : ℤ) * n) ≡ -1 [ZMOD (bradfordModulus 0 l : ℤ)] := by
    rw [hM]
    simpa using hn
  have hpn : p ≡ n [MOD bradfordModulus 0 l] := by
    rw [hM, ← hmod]
    exact (Nat.mod_modEq p M).symm
  have hrat := (lemma_one_rat_eq hl1 hl2' hn' hp hpn).1
  have hI := lemma_one_isTypeI hl1 hl2' hn' hp hpn
  have ha_nat : 4 * (4 * 0 + 3) - l = a := by omega
  have ha_rat : (4 * (4 * ((0 : ℕ) : ℚ) + 3) - (l : ℚ)) = aQ := by
    have ha' : (a : ℚ) + l = 12 := by exact_mod_cast ha
    rw [← haQ]
    norm_num
    linarith
  have h3Q : (4 * ((0 : ℕ) : ℚ) + 3) = 3 := by norm_num
  have h3_nat : 4 * 0 + 3 = 3 := rfl
  rw [ha_rat, hlQ, h3Q] at hrat
  rw [ha_nat, h3_nat] at hI
  exact ⟨hrat, hI⟩

private lemma k0_typeII_of_params {l a M r p : ℕ} {aQ lQ : ℚ} (hl1 : 1 ≤ l) (hl2 : l ≤ 6)
    (ha : a + l = 12) (haQ : (a : ℚ) = aQ) (hlQ : (l : ℚ) = lQ)
    (hM : bradfordModulus 0 l = M) (hr : (r : ℤ) ≡ -3 [ZMOD M])
    (hp : p.Prime) (hmod : p % M = r) :
    (4 : ℚ) / p = 4 / (p + 3) + aQ / (p * (p + 3)) + lQ / (p * (p + 3)) ∧
      Nat.IsErdosStrausSolution.IsTypeII p
        ((p + 3) / 4) (p * (p + 3) / a) (p * (p + 3) / l) := by
  have hl2' : l ≤ 2 * (4 * 0 + 3) := by omega
  have hpmod : (p : ℤ) ≡ -(4 * (0 : ℤ) + 3) [ZMOD (bradfordModulus 0 l : ℤ)] := by
    rw [hM]
    have hp_r : (p : ℤ) ≡ (r : ℤ) [ZMOD (M : ℤ)] := by
      rw [← hmod]
      exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq p M).symm
    simpa using hp_r.trans hr
  have hrat := (lemma_two_rat_eq hl1 hl2' hp hpmod).1
  have hII := lemma_two_isTypeII hl1 hl2' hp hpmod
  have ha_nat : 4 * (4 * 0 + 3) - l = a := by omega
  have ha_rat : (4 * (4 * ((0 : ℕ) : ℚ) + 3) - (l : ℚ)) = aQ := by
    have ha' : (a : ℚ) + l = 12 := by exact_mod_cast ha
    rw [← haQ]
    norm_num
    linarith
  have h3_nat : 4 * 0 + 3 = 3 := rfl
  have h3Q : (4 * ((0 : ℕ) : ℚ) + 3) = 3 := by norm_num
  have hp3Q : ((p + 3 : ℕ) : ℚ) = (p : ℚ) + 3 := by push_cast; rfl
  rw [h3_nat, hp3Q, ha_rat, hlQ, h3Q] at hrat
  rw [ha_nat, h3_nat] at hII
  exact ⟨hrat, hII⟩

/-- Explicit `k = 0`, `l = 1` Type I congruence class: for every prime `p ≡ 29 (mod 44)`,
`4 / p = 11 / (3p + 1) + 1 / (3p + 1) + 4 / (p(3p + 1))` yields a Type I Erdős–Straus
solution. -/
theorem k0_mod_44_typeI {p : ℕ} (hp : p.Prime) (hmod : p % 44 = 29) :
    (4 : ℚ) / p = 11 / (3 * p + 1) + 1 / (3 * p + 1) + 4 / (p * (3 * p + 1)) ∧
      Nat.IsErdosStrausSolution.IsTypeI p
        ((3 * p + 1) / 11) (3 * p + 1) (p * (3 * p + 1) / 4) := by
  have h := k0_typeI_of_params (l := 1) (a := 11) (M := 44) (n := 29) (aQ := 11) (lQ := 1)
    (by omega) (by omega) rfl (by norm_num) (by norm_num)
    (by rw [bradfordModulus_def]; norm_num) (by decide) hp hmod
  rw [Nat.div_one] at h
  exact h

/-- Explicit `k = 0`, `l = 1` Type II congruence class: for every prime `p ≡ 41 (mod 44)`,
`4 / p = 4 / (p + 3) + 11 / (p(p + 3)) + 1 / (p(p + 3))` yields a Type II Erdős–Straus
solution. -/
theorem k0_mod_44_typeII {p : ℕ} (hp : p.Prime) (hmod : p % 44 = 41) :
    (4 : ℚ) / p = 4 / (p + 3) + 11 / (p * (p + 3)) + 1 / (p * (p + 3)) ∧
      Nat.IsErdosStrausSolution.IsTypeII p
        ((p + 3) / 4) (p * (p + 3) / 11) (p * (p + 3)) := by
  have h := k0_typeII_of_params (l := 1) (a := 11) (M := 44) (r := 41) (aQ := 11) (lQ := 1)
    (by omega) (by omega) rfl (by norm_num) (by norm_num)
    (by rw [bradfordModulus_def]; norm_num) (by decide) hp hmod
  rw [Nat.div_one] at h
  exact h

/-- Explicit `k = 0`, `l = 2` Type I congruence class: for every prime `p ≡ 13 (mod 20)`,
`4 / p = 10 / (3p + 1) + 2 / (3p + 1) + 4 / (p(3p + 1))` yields a Type I Erdős–Straus
solution. -/
theorem k0_mod_20_typeI {p : ℕ} (hp : p.Prime) (hmod : p % 20 = 13) :
    (4 : ℚ) / p = 10 / (3 * p + 1) + 2 / (3 * p + 1) + 4 / (p * (3 * p + 1)) ∧
      Nat.IsErdosStrausSolution.IsTypeI p
        ((3 * p + 1) / 10) ((3 * p + 1) / 2) (p * (3 * p + 1) / 4) :=
  k0_typeI_of_params (l := 2) (a := 10) (M := 20) (n := 13) (aQ := 10) (lQ := 2)
    (by omega) (by omega) rfl (by norm_num) (by norm_num)
    (by rw [bradfordModulus_def]; norm_num) (by decide) hp hmod

/-- Explicit `k = 0`, `l = 2` Type II congruence class: for every prime `p ≡ 17 (mod 20)`,
`4 / p = 4 / (p + 3) + 10 / (p(p + 3)) + 2 / (p(p + 3))` yields a Type II Erdős–Straus
solution. -/
theorem k0_mod_20_typeII {p : ℕ} (hp : p.Prime) (hmod : p % 20 = 17) :
    (4 : ℚ) / p = 4 / (p + 3) + 10 / (p * (p + 3)) + 2 / (p * (p + 3)) ∧
      Nat.IsErdosStrausSolution.IsTypeII p
        ((p + 3) / 4) (p * (p + 3) / 10) (p * (p + 3) / 2) :=
  k0_typeII_of_params (l := 2) (a := 10) (M := 20) (r := 17) (aQ := 10) (lQ := 2)
    (by omega) (by omega) rfl (by norm_num) (by norm_num)
    (by rw [bradfordModulus_def]; norm_num) (by decide) hp hmod

/-- Explicit `k = 0`, `l = 4` Type I congruence class: for every prime `p ≡ 5 (mod 8)`,
`4 / p = 8 / (3p + 1) + 4 / (3p + 1) + 4 / (p(3p + 1))` yields a Type I Erdős–Straus
solution. -/
theorem k0_mod_8_typeI {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 5) :
    (4 : ℚ) / p = 8 / (3 * p + 1) + 4 / (3 * p + 1) + 4 / (p * (3 * p + 1)) ∧
      Nat.IsErdosStrausSolution.IsTypeI p
        ((3 * p + 1) / 8) ((3 * p + 1) / 4) (p * (3 * p + 1) / 4) :=
  k0_typeI_of_params (l := 4) (a := 8) (M := 8) (n := 5) (aQ := 8) (lQ := 4)
    (by omega) (by omega) rfl (by norm_num) (by norm_num)
    (by rw [bradfordModulus_def]; norm_num) (by decide) hp hmod

/-- Explicit `k = 0`, `l = 4` Type II congruence class: for every prime `p ≡ 5 (mod 8)`,
`4 / p = 4 / (p + 3) + 8 / (p(p + 3)) + 4 / (p(p + 3))` yields a Type II Erdős–Straus
solution. -/
theorem k0_mod_8_typeII {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 5) :
    (4 : ℚ) / p = 4 / (p + 3) + 8 / (p * (p + 3)) + 4 / (p * (p + 3)) ∧
      Nat.IsErdosStrausSolution.IsTypeII p
        ((p + 3) / 4) (p * (p + 3) / 8) (p * (p + 3) / 4) :=
  k0_typeII_of_params (l := 4) (a := 8) (M := 8) (r := 5) (aQ := 8) (lQ := 4)
    (by omega) (by omega) rfl (by norm_num) (by norm_num)
    (by rw [bradfordModulus_def]; norm_num) (by decide) hp hmod

/-- Explicit `k = 0`, `l = 5` Type I congruence class: for every prime `p ≡ 93 (mod 140)`,
`4 / p = 7 / (3p + 1) + 5 / (3p + 1) + 4 / (p(3p + 1))` yields a Type I Erdős–Straus
solution. -/
theorem k0_mod_140_typeI {p : ℕ} (hp : p.Prime) (hmod : p % 140 = 93) :
    (4 : ℚ) / p = 7 / (3 * p + 1) + 5 / (3 * p + 1) + 4 / (p * (3 * p + 1)) ∧
      Nat.IsErdosStrausSolution.IsTypeI p
        ((3 * p + 1) / 7) ((3 * p + 1) / 5) (p * (3 * p + 1) / 4) :=
  k0_typeI_of_params (l := 5) (a := 7) (M := 140) (n := 93) (aQ := 7) (lQ := 5)
    (by omega) (by omega) rfl (by norm_num) (by norm_num)
    (by rw [bradfordModulus_def]; norm_num) (by decide) hp hmod

/-- Explicit `k = 0`, `l = 5` Type II congruence class: for every prime `p ≡ 137 (mod 140)`,
`4 / p = 4 / (p + 3) + 7 / (p(p + 3)) + 5 / (p(p + 3))` yields a Type II Erdős–Straus
solution. -/
theorem k0_mod_140_typeII {p : ℕ} (hp : p.Prime) (hmod : p % 140 = 137) :
    (4 : ℚ) / p = 4 / (p + 3) + 7 / (p * (p + 3)) + 5 / (p * (p + 3)) ∧
      Nat.IsErdosStrausSolution.IsTypeII p
        ((p + 3) / 4) (p * (p + 3) / 7) (p * (p + 3) / 5) :=
  k0_typeII_of_params (l := 5) (a := 7) (M := 140) (r := 137) (aQ := 7) (lQ := 5)
    (by omega) (by omega) rfl (by norm_num) (by norm_num)
    (by rw [bradfordModulus_def]; norm_num) (by decide) hp hmod

/-! ### 3. First Four Primes `≡ 1 (mod 4)` and Concrete Prime Witnesses -/

/-- Exact enumeration of the first four primes congruent to `1` modulo `4`: below `30`, they are
precisely `5`, `13`, `17`, and `29`. -/
theorem primes_mod_four_eq_one_lt_30 :
    ∀ p < 30, (p.Prime ∧ p % 4 = 1) ↔ p = 5 ∨ p = 13 ∨ p = 17 ∨ p = 29 := by
  decide

/-- Concrete `k = 0` Erdős–Straus witnesses for the first four primes `5, 13, 17, 29 ≡ 1 (mod 4)`
produced directly by `k0_mod_8_typeI`, `k0_mod_8_typeII`, `k0_mod_20_typeI`, `k0_mod_20_typeII`,
and `k0_mod_44_typeI`. -/
theorem k0_witness_first_four_primes :
    ((4 : ℚ) / 5 = 1 / 2 + 1 / 4 + 1 / 20 ∧
      Nat.IsErdosStrausSolution.IsTypeI 5 2 4 20) ∧
    ((4 : ℚ) / 5 = 1 / 2 + 1 / 5 + 1 / 10 ∧
      Nat.IsErdosStrausSolution.IsTypeII 5 2 5 10) ∧
    ((4 : ℚ) / 13 = 1 / 4 + 1 / 20 + 1 / 130 ∧
      Nat.IsErdosStrausSolution.IsTypeI 13 4 20 130) ∧
    ((4 : ℚ) / 17 = 1 / 5 + 1 / 34 + 1 / 170 ∧
      Nat.IsErdosStrausSolution.IsTypeII 17 5 34 170) ∧
    ((4 : ℚ) / 29 = 1 / 8 + 1 / 88 + 1 / 638 ∧
      Nat.IsErdosStrausSolution.IsTypeI 29 8 88 638) := by
  have h5I := k0_mod_8_typeI (by norm_num : Nat.Prime 5) rfl
  have h5II := k0_mod_8_typeII (by norm_num : Nat.Prime 5) rfl
  have h13 := k0_mod_20_typeI (by norm_num : Nat.Prime 13) rfl
  have h17 := k0_mod_20_typeII (by norm_num : Nat.Prime 17) rfl
  have h29 := k0_mod_44_typeI (by norm_num : Nat.Prime 29) rfl
  exact ⟨⟨by rw [← Nat.cast_ofNat (n := 5), h5I.1]; norm_num, h5I.2⟩,
    ⟨by rw [← Nat.cast_ofNat (n := 5), h5II.1]; norm_num, h5II.2⟩,
    ⟨by rw [← Nat.cast_ofNat (n := 13), h13.1]; norm_num, h13.2⟩,
    ⟨by rw [← Nat.cast_ofNat (n := 17), h17.1]; norm_num, h17.2⟩,
    ⟨by rw [← Nat.cast_ofNat (n := 29), h29.1]; norm_num, h29.2⟩⟩

/-- Concrete prime witnesses inhabiting the remaining three `k = 0` congruence classes: `p = 41`
(`mod 44` Type II), `p = 233` (`mod 140` Type I), and `p = 137` (`mod 140` Type II). Together with
`k0_witness_first_four_primes`, all eight `k = 0` congruence classes are inhabited by genuine
primes. -/
theorem k0_witness_remaining_classes :
    (Nat.Prime 41 ∧ (4 : ℚ) / 41 = 1 / 11 + 1 / 164 + 1 / 1804 ∧
      Nat.IsErdosStrausSolution.IsTypeII 41 11 164 1804) ∧
    (Nat.Prime 233 ∧ (4 : ℚ) / 233 = 1 / 100 + 1 / 140 + 1 / 40775 ∧
      Nat.IsErdosStrausSolution.IsTypeI 233 100 140 40775) ∧
    (Nat.Prime 137 ∧ (4 : ℚ) / 137 = 1 / 35 + 1 / 2740 + 1 / 3836 ∧
      Nat.IsErdosStrausSolution.IsTypeII 137 35 2740 3836) := by
  have hp41 : Nat.Prime 41 := by norm_num
  have hp233 : Nat.Prime 233 := by norm_num
  have hp137 : Nat.Prime 137 := by norm_num
  have h41 := k0_mod_44_typeII hp41 rfl
  have h233 := k0_mod_140_typeI hp233 rfl
  have h137 := k0_mod_140_typeII hp137 rfl
  exact ⟨⟨hp41, by rw [← Nat.cast_ofNat (n := 41), h41.1]; norm_num, h41.2⟩,
    ⟨hp233, by rw [← Nat.cast_ofNat (n := 233), h233.1]; norm_num, h233.2⟩,
    ⟨hp137, by rw [← Nat.cast_ofNat (n := 137), h137.1]; norm_num, h137.2⟩⟩

/-- Non-covering witness for the `k = 0` layer: `89` is prime with `89 % 4 = 1`, yet it misses
all eight explicit `k = 0` congruence classes and fails both Bradford congruence conditions at
`k = 0` for every admissible `1 ≤ l ≤ 6` with `Nat.Coprime l 3`. -/
theorem prime_89_not_covered_by_k0 :
    Nat.Prime 89 ∧ 89 % 4 = 1 ∧
      89 % 44 ≠ 29 ∧ 89 % 44 ≠ 41 ∧
      89 % 20 ≠ 13 ∧ 89 % 20 ≠ 17 ∧
      89 % 8 ≠ 5 ∧
      89 % 140 ≠ 93 ∧ 89 % 140 ≠ 137 ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ 6 → Nat.Coprime l 3 →
        ¬ ((3 : ℤ) * 89 ≡ -1 [ZMOD (bradfordModulus 0 l : ℤ)]) ∧
          ¬ ((89 : ℤ) ≡ -3 [ZMOD (bradfordModulus 0 l : ℤ)]) := by
  refine ⟨by norm_num, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, fun l hl1 hl2 hcop ↦ ?_⟩
  interval_cases l
  · rw [show bradfordModulus 0 1 = 44 by rw [bradfordModulus_def]; norm_num]; decide
  · rw [show bradfordModulus 0 2 = 20 by rw [bradfordModulus_def]; norm_num]; decide
  · exact absurd hcop (by decide)
  · rw [show bradfordModulus 0 4 = 8 by rw [bradfordModulus_def]; norm_num]; decide
  · rw [show bradfordModulus 0 5 = 140 by rw [bradfordModulus_def]; norm_num]; decide
  · exact absurd hcop (by decide)

/-- No finite subcollection of admissible Bradford congruence classes forms a covering system for
`{m : ℕ | m % 4 = 1}`: for any finite set `S` of admissible pairs `(k, l)`, there is a positive
multiple `L` of `4` such that every `m ≡ 1 [MOD L]` satisfies `m % 4 = 1` while missing both the
Type I and Type II Bradford congruence classes for all `(k, l) ∈ S`. -/
theorem not_finite_covering_system_bradford (S : Finset (ℕ × ℕ))
    (hS : ∀ x ∈ S, 1 ≤ x.2 ∧ x.2 ≤ 2 * (4 * x.1 + 3)) :
    ∃ L : ℕ, 0 < L ∧ 4 ∣ L ∧ ∀ m : ℕ, m ≡ 1 [MOD L] →
      m % 4 = 1 ∧ ∀ x ∈ S,
        ¬ ((4 * x.1 + 3 : ℤ) * m ≡ -1 [ZMOD (bradfordModulus x.1 x.2 : ℤ)]) ∧
          ¬ ((m : ℤ) ≡ -(4 * (x.1 : ℤ) + 3) [ZMOD (bradfordModulus x.1 x.2 : ℤ)]) := by
  let P : ℕ := ∏ x ∈ S, bradfordModulus x.1 x.2
  have hP_pos : 0 < P :=
    Finset.prod_pos fun x hx ↦ bradfordModulus_pos (hS x hx).1 (hS x hx).2
  refine ⟨4 * P, Nat.mul_pos (by omega) hP_pos, dvd_mul_right 4 P, fun m hm ↦ ?_⟩
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have hm4 : m ≡ 1 [MOD 4] := hm.of_dvd (dvd_mul_right 4 P)
    simpa [Nat.ModEq] using hm4
  · have hMx_dvd : bradfordModulus x.1 x.2 ∣ 4 * P :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun y : ℕ × ℕ ↦ bradfordModulus y.1 y.2) hx) 4
    have hmM : (m : ℤ) ≡ (1 : ℤ) [ZMOD (bradfordModulus x.1 x.2 : ℤ)] := by
      simpa using Int.natCast_modEq_iff.mpr (hm.of_dvd hMx_dvd)
    obtain ⟨h1, h2⟩ := one_not_covered_by_bradford (hS x hx).1 (hS x hx).2
    exact ⟨fun hI ↦ h1 ((Int.ModEq.mul_left _ hmM).symm.trans hI),
      fun hII ↦ h2 (hmM.symm.trans hII)⟩

end Papers.arxiv_2602_11774
