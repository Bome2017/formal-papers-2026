module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikihiro Fujiwara, "Farey Structure in
   Modulo Krinkle Tilings: Mediant Splicing and Generation of Prototiles from a Single Edge",
   arXiv:2609.01270, https://arxiv.org/abs/2609.01270. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_01270.MediantSplicing
public import PaperLib.Combinatorics.Words.StandardFactorization
public import PaperLib.NumberTheory.Sieve.Kloosterman
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unique Decomposition and Spiral Arm Counts

This module formalizes Corollary 4.2, Section 5, and Section 7 of Mikihiro Fujiwara, *Farey
Structure
in Modulo Krinkle Tilings: Mediant Splicing and Generation of Prototiles from a Single Edge*
(`arXiv:2609.01270`), proved under standard Lean axioms.

## Main declarations

- Corollary 4.2: `isLowerChristoffel_lowerChristoffel_of_isReducedParam`,
  `existsUnique_lowerChristoffel_factorization_of_mediant`,
  `existsUnique_carryWord_factorization_of_mediant`.
- Theorem 5.1: `canonicalLeftDen`, `canonicalLeftNum`, `canonicalRightNum`, `canonicalRightDen`,
  `canonical_areFareyAdjacent`, `unique_decomposition_farey_parents`,
  `unique_decomposition_rigidity`, `unique_decomposition`.
- Remark 5.2 & Corollary 7.1: `seed_coreWord_eq`, `fanTwistSplicePath_seed_left`,
  `fanTwistSplicePath_seed_right`, `rem_seeds_*`, `rem_seeds_counterexample_two_of_two_le`,
  `not_rem_seeds_sum_equiv`, `not_rem_seeds_sum_selects_canonical`, `ccwSpiralArms`,
  `cwSpiralArms`, `spiral_arms_farey_parents`, `runningExample_spiralArms`.

## Source correspondence

- `main.tex`: `\label{cor:standard}` (316--329),
  `\label{thm:decompose}` (383--455), `\label{rem:seeds}` (457--464), `\label{obs:arms}`
  (623--642), `\label{fig:tilings}` (80--82).

## Formalization notes

- `main.tex`, `\label{rem:seeds}` (lines 460--463): the
  parenthetical equivalence between Farey adjacency and $m_1' + m_2' = m$ holds for $k \ge 3$
  (`rem_seeds_sum_selects_of_three_le`). At $(m, k) = (1, 2)$, a block with $k_i' = 1$ produces
  the same spliced path under either seed (`fanTwistSplicePath_seed_left`,
  `fanTwistSplicePath_seed_right`), so the swapped seed pair $(1, 1), (0, 1)$ also satisfies
  $1 + 0 = 1$ while failing Farey adjacency (`rem_seeds_counterexample_two`,
  `rem_seeds_counterexample_two_of_two_le`), explicitly refuting both the universal equivalence
  (`not_rem_seeds_sum_equiv`) and universal canonical selection via `m₁' + m₂' = m`
  (`not_rem_seeds_sum_selects_canonical`); requiring Farey adjacency directly selects the
  canonical pair for all $k \ge 2$ (`rem_seeds_farey_selects`).
-/

public section

namespace Papers.arxiv_2609_01270

/-! ### Standard Factorization Uniqueness Synthesis -/

/-- For every reduced `(m, k)`, `lowerChristoffel (k - m) m` is a lower Christoffel word. -/
theorem isLowerChristoffel_lowerChristoffel_of_isReducedParam {m k : ℕ} (h : IsReducedParam m k) :
    List.IsLowerChristoffel (List.lowerChristoffel (k - m) m) := by
  rcases isReducedParam_iff.mp h with ⟨hk, hmk, hcop⟩
  rw [show k = (k - m) + m from (Nat.sub_add_cancel hmk).symm] at hcop
  exact List.IsLowerChristoffel.of_coprime (by omega) (Nat.coprime_add_self_right.mp hcop).symm

/-- Every lower Christoffel word associated to the mediant of Farey-adjacent parameters admits a
unique factorization into two lower Christoffel words. -/
theorem existsUnique_lowerChristoffel_factorization_of_mediant {m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    ∃! uv : List Bool × List Bool,
      List.IsLowerChristoffel uv.1 ∧ List.IsLowerChristoffel uv.2 ∧
        List.lowerChristoffel (k₁ + k₂ - (m₁ + m₂)) (m₁ + m₂) = uv.1 ++ uv.2 := by
  have hmed := h.mediant_isReducedParam; have hm := (isReducedParam_iff.mp hmed).2.1
  have hk₁ := (isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).1).1
  have hk₂ := (isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).2.1).1
  exact List.existsUnique_lowerChristoffel_factorization
    (isLowerChristoffel_lowerChristoffel_of_isReducedParam hmed)
    (by rw [List.length_lowerChristoffel]; omega)
/-- The unique factorization of the mediant lower Christoffel word coincides with the parent lower
Christoffel words `(lowerChristoffel (k₁ - m₁) m₁, lowerChristoffel (k₂ - m₂) m₂)`. -/
theorem lowerChristoffel_factorization_eq_of_mediant {m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) {u v : List Bool}
    (hu : List.IsLowerChristoffel u) (hv : List.IsLowerChristoffel v)
    (heq : List.lowerChristoffel (k₁ + k₂ - (m₁ + m₂)) (m₁ + m₂) = u ++ v) :
    u = List.lowerChristoffel (k₁ - m₁) m₁ ∧ v = List.lowerChristoffel (k₂ - m₂) m₂ :=
  Prod.ext_iff.mp <| (existsUnique_lowerChristoffel_factorization_of_mediant h).unique
    (y₁ := (u, v))
    (y₂ := (List.lowerChristoffel (k₁ - m₁) m₁, List.lowerChristoffel (k₂ - m₂) m₂))
    ⟨hu, hv, heq⟩
    ⟨isLowerChristoffel_lowerChristoffel_of_isReducedParam (areFareyAdjacent_iff.mp h).1,
      isLowerChristoffel_lowerChristoffel_of_isReducedParam (areFareyAdjacent_iff.mp h).2.1,
      lowerChristoffel_mediant_eq_append h⟩

private theorem boolToNat_injective : Function.Injective Bool.toNat := by
  intro a b hab; cases a <;> cases b <;> simp_all
private theorem carryWord_eq_map {m k : ℕ} (h : IsReducedParam m k) :
    carryWord m k = (List.lowerChristoffel (k - m) m).map Bool.toNat :=
  carryWord_eq_map_lowerChristoffel (isReducedParam_iff.mp h).1 (isReducedParam_iff.mp h).2.1

/-- The map `(m, k) ↦ carryWord m k` is injective on `IsReducedParam`. -/
theorem carryWord_inj_of_isReducedParam {m₁ k₁ m₂ k₂ : ℕ}
    (h₁ : IsReducedParam m₁ k₁) (h₂ : IsReducedParam m₂ k₂)
    (heq : carryWord m₁ k₁ = carryWord m₂ k₂) : m₁ = m₂ ∧ k₁ = k₂ := by
  have ha := isReducedParam_iff.mp h₁; have hb := isReducedParam_iff.mp h₂
  rw [carryWord_eq_map h₁, carryWord_eq_map h₂] at heq
  have hinj := List.lowerChristoffel_inj_of_pos (by omega) (by omega)
    (List.map_injective_iff.mpr boolToNat_injective heq)
  exact ⟨hinj.2, by omega⟩
/-- A `List ℕ` is the carry word of a reduced parameter iff it is the `Bool.toNat` image of a
lower Christoffel word. -/
theorem exists_isReducedParam_carryWord_iff_isLowerChristoffel (w : List ℕ) :
    (∃ m k : ℕ, IsReducedParam m k ∧ w = carryWord m k) ↔
      (∃ c : List Bool, List.IsLowerChristoffel c ∧ w = c.map Bool.toNat) := by
  constructor
  · rintro ⟨m, k, hmk, rfl⟩
    exact ⟨_, isLowerChristoffel_lowerChristoffel_of_isReducedParam hmk, carryWord_eq_map hmk⟩
  · rintro ⟨c, hc, rfl⟩; rcases List.isLowerChristoffel_iff.mp hc with ⟨a, b, hpos, hcop, rfl⟩
    refine ⟨b, a + b, isReducedParam_iff.mpr
      ⟨hpos, Nat.le_add_left b a, Nat.coprime_add_self_right.mpr hcop.symm⟩, ?_⟩
    rw [carryWord_eq_map_lowerChristoffel hpos (Nat.le_add_left b a), Nat.add_sub_cancel]
/-- Parameter uniqueness for carry-word factorization of a Farey mediant. -/
theorem carryWord_factorization_eq_of_mediant {m₁ k₁ m₂ k₂ m₁' k₁' m₂' k₂' : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (hm₁' : IsReducedParam m₁' k₁') (hm₂' : IsReducedParam m₂' k₂')
    (heq : carryWord (m₁ + m₂) (k₁ + k₂) = carryWord m₁' k₁' ++ carryWord m₂' k₂') :
    m₁' = m₁ ∧ k₁' = k₁ ∧ m₂' = m₂ ∧ k₂' = k₂ := by
  have h1 := isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).1
  have h2 := isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).2.1
  have h1' := isReducedParam_iff.mp hm₁'; have h2' := isReducedParam_iff.mp hm₂'
  rw [carryWord_eq_map h.mediant_isReducedParam, carryWord_eq_map hm₁', carryWord_eq_map hm₂',
    ← List.map_append] at heq
  have hfac := lowerChristoffel_factorization_eq_of_mediant h
    (isLowerChristoffel_lowerChristoffel_of_isReducedParam hm₁')
    (isLowerChristoffel_lowerChristoffel_of_isReducedParam hm₂')
    (List.map_injective_iff.mpr boolToNat_injective heq)
  have hl := List.lowerChristoffel_inj_of_pos (by omega) (by omega) hfac.1
  have hr := List.lowerChristoffel_inj_of_pos (by omega) (by omega) hfac.2
  exact ⟨hl.2, by omega, hr.2, by omega⟩
/-- Standard factorization uniqueness directly on binary carry words: `carryWord (m₁ + m₂)
(k₁ + k₂)` factors uniquely as a concatenation of two carry words of reduced parameters. -/
theorem existsUnique_carryWord_factorization_of_mediant {m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    ∃! uv : List ℕ × List ℕ,
      (∃ m₁' k₁' : ℕ, IsReducedParam m₁' k₁' ∧ uv.1 = carryWord m₁' k₁') ∧
        (∃ m₂' k₂' : ℕ, IsReducedParam m₂' k₂' ∧ uv.2 = carryWord m₂' k₂') ∧
        carryWord (m₁ + m₂) (k₁ + k₂) = uv.1 ++ uv.2 := by
  refine ⟨(carryWord m₁ k₁, carryWord m₂ k₂), ⟨⟨m₁, k₁, (areFareyAdjacent_iff.mp h).1, rfl⟩,
    ⟨m₂, k₂, (areFareyAdjacent_iff.mp h).2.1, rfl⟩, carryWord_mediant_eq_append h⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨⟨m₁', k₁', hm₁', rfl⟩, ⟨m₂', k₂', hm₂', rfl⟩, heq⟩
  rcases carryWord_factorization_eq_of_mediant h hm₁' hm₂' heq with ⟨rfl, rfl, rfl, rfl⟩; rfl

/-! ### Canonical Farey-Parent Pair -/

/-- Canonical left parent denominator $k_1 = m^{-1} \bmod k$. -/
def canonicalLeftDen (m k : ℕ) : ℕ := Nat.modInvNat m k
/-- Definitional unfolding of `canonicalLeftDen`. -/
theorem canonicalLeftDen_def (m k : ℕ) : canonicalLeftDen m k = Nat.modInvNat m k := by rfl
/-- Evaluation of `canonicalLeftDen`. -/
theorem canonicalLeftDen_apply (m k : ℕ) : canonicalLeftDen m k = Nat.modInvNat m k := by rfl
/-- Canonical left parent numerator $m_1 = (m k_1 - 1) / k$. -/
def canonicalLeftNum (m k : ℕ) : ℕ := (m * canonicalLeftDen m k - 1) / k
/-- Definitional unfolding of `canonicalLeftNum`. -/
theorem canonicalLeftNum_def (m k : ℕ) :
    canonicalLeftNum m k = (m * canonicalLeftDen m k - 1) / k := by rfl
/-- Evaluation of `canonicalLeftNum`. -/
theorem canonicalLeftNum_apply (m k : ℕ) :
    canonicalLeftNum m k = (m * canonicalLeftDen m k - 1) / k := by rfl
/-- Canonical right parent numerator $m_2 = m - m_1$. -/
def canonicalRightNum (m k : ℕ) : ℕ := m - canonicalLeftNum m k
/-- Definitional unfolding of `canonicalRightNum`. -/
theorem canonicalRightNum_def (m k : ℕ) :
    canonicalRightNum m k = m - canonicalLeftNum m k := by rfl
/-- Evaluation of `canonicalRightNum`. -/
theorem canonicalRightNum_apply (m k : ℕ) :
    canonicalRightNum m k = m - canonicalLeftNum m k := by rfl
/-- Canonical right parent denominator $k_2 = k - k_1$. -/
def canonicalRightDen (m k : ℕ) : ℕ := k - canonicalLeftDen m k
/-- Definitional unfolding of `canonicalRightDen`. -/
theorem canonicalRightDen_def (m k : ℕ) :
    canonicalRightDen m k = k - canonicalLeftDen m k := by rfl
/-- Evaluation of `canonicalRightDen`. -/
theorem canonicalRightDen_apply (m k : ℕ) :
    canonicalRightDen m k = k - canonicalLeftDen m k := by rfl

/-- Modular inverse congruence `(m * canonicalLeftDen m k) % k = 1` for $k \ge 2$. -/
theorem mul_canonicalLeftDen_mod_eq_one {m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) :
    (m * canonicalLeftDen m k) % k = 1 := by
  have hmod := Nat.mul_modInvNat_modEq_one (isReducedParam_iff.mp h).2.2
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod; rwa [canonicalLeftDen_def]
/-- Lower bound `1 ≤ canonicalLeftDen m k` for reduced `(m, k)` with $k \ge 2$. -/
theorem one_le_canonicalLeftDen {m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) :
    1 ≤ canonicalLeftDen m k := by
  have hm := mul_canonicalLeftDen_mod_eq_one h hk; by_contra h0
  rw [show canonicalLeftDen m k = 0 by omega, Nat.mul_zero, Nat.zero_mod] at hm; omega
/-- Strict upper bound `canonicalLeftDen m k < k` for $k \ge 2$. -/
theorem canonicalLeftDen_lt (m : ℕ) {k : ℕ} (hk : 2 ≤ k) : canonicalLeftDen m k < k := by
  have : NeZero k := ⟨by omega⟩; rw [canonicalLeftDen_def]; exact Nat.modInvNat_lt m
/-- Exact divisibility `k ∣ m * canonicalLeftDen m k - 1` for reduced `(m, k)` with $k \ge 2$. -/
theorem dvd_mul_canonicalLeftDen_sub_one {m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) :
    k ∣ m * canonicalLeftDen m k - 1 :=
  ⟨(m * canonicalLeftDen m k) / k, by
    have := mul_canonicalLeftDen_mod_eq_one h hk
    have := Nat.div_add_mod (m * canonicalLeftDen m k) k; omega⟩
/-- Cleared-denominator identity `k * canonicalLeftNum m k + 1 = m * canonicalLeftDen m k`. -/
theorem mul_canonicalLeftNum_add_one {m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) :
    k * canonicalLeftNum m k + 1 = m * canonicalLeftDen m k := by
  have := Nat.mul_pos ((isReducedParam_of_two_le_iff hk).mp h).1 (one_le_canonicalLeftDen h hk)
  have := Nat.mul_div_cancel' (dvd_mul_canonicalLeftDen_sub_one h hk)
  rw [canonicalLeftNum_def]; omega
/-- Strict numerator bound `canonicalLeftNum m k < m` for reduced `(m, k)` with $k \ge 2$. -/
theorem canonicalLeftNum_lt {m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) :
    canonicalLeftNum m k < m := by
  have := canonicalLeftDen_lt m hk; have := mul_canonicalLeftNum_add_one h hk
  exact Nat.lt_of_mul_lt_mul_left (by nlinarith : k * canonicalLeftNum m k < k * m)
/-- Lower bound `1 ≤ canonicalRightNum m k` for reduced `(m, k)` with $k \ge 2$. -/
theorem one_le_canonicalRightNum {m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) :
    1 ≤ canonicalRightNum m k := by
  have := canonicalLeftNum_lt h hk; rw [canonicalRightNum_def]; omega
/-- Lower bound `1 ≤ canonicalRightDen m k` for $k \ge 2$. -/
theorem one_le_canonicalRightDen (m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ canonicalRightDen m k := by
  have := canonicalLeftDen_lt m hk; rw [canonicalRightDen_def]; omega
/-- Strict denominator bound `canonicalRightDen m k < k` for reduced `(m, k)` with $k \ge 2$. -/
theorem canonicalRightDen_lt {m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) :
    canonicalRightDen m k < k := by
  have := one_le_canonicalLeftDen h hk; rw [canonicalRightDen_def]; omega
/-- Numerator sum `canonicalLeftNum m k + canonicalRightNum m k = m`. -/
theorem canonicalLeftNum_add_canonicalRightNum {m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) :
    canonicalLeftNum m k + canonicalRightNum m k = m := by
  have := canonicalLeftNum_lt h hk; rw [canonicalRightNum_def]; omega
/-- Denominator sum `canonicalLeftDen m k + canonicalRightDen m k = k`. -/
theorem canonicalLeftDen_add_canonicalRightDen {m k : ℕ} (hk : 2 ≤ k) :
    canonicalLeftDen m k + canonicalRightDen m k = k := by
  have := canonicalLeftDen_lt m hk; rw [canonicalRightDen_def]; omega

private theorem coprime_of_farey_det {m₁ k₁ m₂ k₂ : ℕ} (hdet : m₁ * k₂ + 1 = m₂ * k₁) :
    Nat.Coprime m₁ k₁ ∧ Nat.Coprime m₂ k₂ := by
  rw [← Nat.isCoprime_iff_coprime, ← Nat.isCoprime_iff_coprime]
  have h1 : (m₁ : ℤ) * k₂ + 1 = m₂ * k₁ := by exact_mod_cast hdet
  exact ⟨⟨-(k₂ : ℤ), (m₂ : ℤ), by linarith⟩, ⟨(k₁ : ℤ), -(m₁ : ℤ), by linarith⟩⟩

private theorem eq_canonicalLeftDen_of_mul_mod {m k k₁' : ℕ} (h : IsReducedParam m k)
    (hk : 2 ≤ k) (hk₁' : k₁' < k) (hmod1 : (k₁' * m) % k = 1) :
    k₁' = canonicalLeftDen m k := by
  have hmod2 : (canonicalLeftDen m k * m) % k = 1 :=
    Nat.mul_comm m _ ▸ mul_canonicalLeftDen_mod_eq_one h hk
  have hme := Nat.ModEq.cancel_right_of_coprime (isReducedParam_iff.mp h).2.2.symm
    (hmod1.trans hmod2.symm)
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hk₁', Nat.mod_eq_of_lt (canonicalLeftDen_lt m hk)] at hme

/-! ### Theorem 5.1(1): Farey Parents and Canonical Splice -/

/-- The canonical pair `(canonicalLeftNum m k, canonicalLeftDen m k)` and
`(canonicalRightNum m k, canonicalRightDen m k)` is Farey-adjacent for reduced `(m, k)` with
$k \ge 2$. -/
theorem canonical_areFareyAdjacent {m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) :
    AreFareyAdjacent (canonicalLeftNum m k) (canonicalLeftDen m k)
      (canonicalRightNum m k) (canonicalRightDen m k) := by
  have hmk := ((isReducedParam_of_two_le_iff hk).mp h).2.1
  have hk₁ := one_le_canonicalLeftDen h hk; have hk₂ := one_le_canonicalRightDen m hk
  have hid := mul_canonicalLeftNum_add_one h hk
  have hks := canonicalLeftDen_add_canonicalRightDen (m := m) hk
  have hms := canonicalLeftNum_add_canonicalRightNum h hk
  have hdet : canonicalLeftNum m k * canonicalRightDen m k + 1 =
      canonicalRightNum m k * canonicalLeftDen m k := by nlinarith
  rcases coprime_of_farey_det hdet with ⟨hc₁, hc₂⟩
  exact areFareyAdjacent_iff_nat.mpr
    ⟨isReducedParam_iff.mpr ⟨hk₁, Nat.le_of_mul_le_mul_left (by nlinarith : k * _ ≤ k * _)
      (by omega), hc₁⟩,
    isReducedParam_iff.mpr ⟨hk₂, Nat.le_of_mul_le_mul_left (by nlinarith : k * _ ≤ k * _)
      (by omega), hc₂⟩, hdet⟩

/-- Uniqueness among Farey-adjacent pairs summing to `(m, k)`. -/
theorem eq_canonical_of_areFareyAdjacent_add {m k m₁' k₁' m₂' k₂' : ℕ}
    (hadj : AreFareyAdjacent m₁' k₁' m₂' k₂') (hm : m₁' + m₂' = m) (hk_sum : k₁' + k₂' = k) :
    m₁' = canonicalLeftNum m k ∧ k₁' = canonicalLeftDen m k ∧
      m₂' = canonicalRightNum m k ∧ k₂' = canonicalRightDen m k := by
  have hred : IsReducedParam m k := hm ▸ hk_sum ▸ hadj.mediant_isReducedParam
  have hk₁' := (isReducedParam_iff.mp (areFareyAdjacent_iff.mp hadj).1).1
  have hk₂' := (isReducedParam_iff.mp (areFareyAdjacent_iff.mp hadj).2.1).1
  have hk2 : 2 ≤ k := by omega
  have hstar := hadj.star_det_nat; rw [hm, hk_sum] at hstar
  have hmod1 : (k₁' * m) % k = 1 := by
    rw [← hstar, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hk₁_eq := eq_canonicalLeftDen_of_mul_mod hred hk2 (by omega) hmod1
  have hid := mul_canonicalLeftNum_add_one hred hk2; rw [hk₁_eq] at hstar
  have hm₁_eq := Nat.eq_of_mul_eq_mul_right (by omega : 0 < k)
    (by linarith : m₁' * k = canonicalLeftNum m k * k)
  exact ⟨hm₁_eq, hk₁_eq, by rw [canonicalRightNum_def]; omega,
    by rw [canonicalRightDen_def]; omega⟩
/-- Rational mediant form of canonical Farey-parent uniqueness. -/
theorem eq_canonical_of_areFareyAdjacent_rat_mediant {m k m₁' k₁' m₂' k₂' : ℕ}
    (h : IsReducedParam m k) (hadj : AreFareyAdjacent m₁' k₁' m₂' k₂')
    (hmed : Rat.mediant ((m₁' : ℚ) / (k₁' : ℚ)) ((m₂' : ℚ) / (k₂' : ℚ)) = (m : ℚ) / (k : ℚ)) :
    m₁' = canonicalLeftNum m k ∧ k₁' = canonicalLeftDen m k ∧
      m₂' = canonicalRightNum m k ∧ k₂' = canonicalRightDen m k := by
  rw [hadj.rat_mediant_eq] at hmed; have hmr := hadj.mediant_isReducedParam
  exact eq_canonical_of_areFareyAdjacent_add hadj
    (Int.ofNat.inj (by have := congrArg Rat.num hmed; rwa [hmr.rat_num, h.rat_num] at this))
    (by have := congrArg Rat.den hmed; rwa [hmr.rat_den, h.rat_den] at this)

/-- The rational mediant of the canonical Farey parents equals `(m : ℚ) / (k : ℚ)`. -/
theorem canonical_rat_mediant_eq {m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) :
    Rat.mediant ((canonicalLeftNum m k : ℚ) / (canonicalLeftDen m k : ℚ))
      ((canonicalRightNum m k : ℚ) / (canonicalRightDen m k : ℚ)) = (m : ℚ) / (k : ℚ) := by
  rw [(canonical_areFareyAdjacent h hk).rat_mediant_eq,
    canonicalLeftNum_add_canonicalRightNum h hk, canonicalLeftDen_add_canonicalRightDen hk]
/-- The fan-twist splice of the canonical Farey parents reproduces `coreEdges t m k`. -/
theorem canonical_fanTwistCoreEdges {t m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k)
    (ht : 2 ≤ t) :
    fanTwistCoreEdges t (canonicalLeftNum m k) (canonicalLeftDen m k)
      (canonicalRightNum m k) (canonicalRightDen m k) = coreEdges t m k := by
  have hsp := (coreEdges_mediant_eq_fanTwistCoreEdges (canonical_areFareyAdjacent h hk) ht).symm
  rwa [canonicalLeftNum_add_canonicalRightNum h hk,
    canonicalLeftDen_add_canonicalRightDen hk] at hsp
/-- The fan-twist splice of the canonical Farey parents reproduces `lowerEdges t m k`. -/
theorem canonical_fanTwistSpliceEdges {t m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k)
    (ht : 2 ≤ t) :
    fanTwistSpliceEdges t (canonicalLeftNum m k) (canonicalLeftDen m k)
      (canonicalRightNum m k) (canonicalRightDen m k) = lowerEdges t m k := by
  have hsp := lowerEdges_mediant_eq_fanTwistSpliceEdges (canonical_areFareyAdjacent h hk) ht
  rw [canonicalLeftNum_add_canonicalRightNum h hk,
    canonicalLeftDen_add_canonicalRightDen hk] at hsp; exact hsp.symm
/-- The fan-twist splice of the canonical Farey parents reproduces `lowerPath t m k`. -/
theorem canonical_fanTwistSplicePath {t m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k)
    (ht : 2 ≤ t) :
    fanTwistSplicePath t (canonicalLeftNum m k) (canonicalLeftDen m k)
      (canonicalRightNum m k) (canonicalRightDen m k) = lowerPath t m k := by
  have hsp := (lowerPath_mediant_eq_fanTwistSplicePath (canonical_areFareyAdjacent h hk) ht).symm
  rwa [canonicalLeftNum_add_canonicalRightNum h hk,
    canonicalLeftDen_add_canonicalRightDen hk] at hsp

/-- Part (1) of Theorem 5.1: the canonical pair is Farey-adjacent, is
the unique Farey-adjacent pair with mediant $m/k$, and its fan-twist splice reproduces the core
edges, lower edges, and lower path of `(m, k)`. -/
theorem unique_decomposition_farey_parents {t m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k)
    (ht : 2 ≤ t) :
    AreFareyAdjacent (canonicalLeftNum m k) (canonicalLeftDen m k)
        (canonicalRightNum m k) (canonicalRightDen m k) ∧
      Rat.mediant ((canonicalLeftNum m k : ℚ) / (canonicalLeftDen m k : ℚ))
        ((canonicalRightNum m k : ℚ) / (canonicalRightDen m k : ℚ)) = (m : ℚ) / (k : ℚ) ∧
      (∀ m₁' k₁' m₂' k₂' : ℕ, AreFareyAdjacent m₁' k₁' m₂' k₂' →
        Rat.mediant ((m₁' : ℚ) / (k₁' : ℚ)) ((m₂' : ℚ) / (k₂' : ℚ)) = (m : ℚ) / (k : ℚ) →
        m₁' = canonicalLeftNum m k ∧ k₁' = canonicalLeftDen m k ∧
          m₂' = canonicalRightNum m k ∧ k₂' = canonicalRightDen m k) ∧
      fanTwistSplicePath t (canonicalLeftNum m k) (canonicalLeftDen m k)
        (canonicalRightNum m k) (canonicalRightDen m k) = lowerPath t m k ∧
      fanTwistSpliceEdges t (canonicalLeftNum m k) (canonicalLeftDen m k)
        (canonicalRightNum m k) (canonicalRightDen m k) = lowerEdges t m k ∧
      fanTwistCoreEdges t (canonicalLeftNum m k) (canonicalLeftDen m k)
        (canonicalRightNum m k) (canonicalRightDen m k) = coreEdges t m k :=
  ⟨canonical_areFareyAdjacent h hk, canonical_rat_mediant_eq h hk,
    fun _ _ _ _ hadj hmed ↦ eq_canonical_of_areFareyAdjacent_rat_mediant h hadj hmed,
    canonical_fanTwistSplicePath h hk ht, canonical_fanTwistSpliceEdges h hk ht,
    canonical_fanTwistCoreEdges h hk ht⟩

/-! ### Theorem 5.1(2): Rigidity and Unique Decomposition -/

private theorem eq_of_unitVec_div_nat_eq {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (ha : a < b) (hc : c < d)
    (h : unitVec (2 * Real.pi * (a : ℝ) / (b : ℝ)) =
      unitVec (2 * Real.pi * (c : ℝ) / (d : ℝ))) : a * d = c * b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hang := (unitVec_eq_iff_of_mem_Ico (by positivity)
    (by rw [div_lt_iff₀ hb']; nlinarith [Real.pi_pos, (by exact_mod_cast ha : (a : ℝ) < b)])
    (by positivity)
    (by rw [div_lt_iff₀ hd']; nlinarith [Real.pi_pos, (by exact_mod_cast hc : (c : ℝ) < d)])).mp h
  rw [div_eq_div_iff hb'.ne' hd'.ne'] at hang
  exact_mod_cast (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by linarith) :
    (a : ℝ) * d = c * b)
private theorem cancel_unitVec_dir {k' a t k idx m : ℕ} (hk' : 0 < k') (ht : 0 < t)
    (hk : 0 < k) (ha : a < k' * (t * k)) (hs : dirIndex m k idx < k)
    (h : unitVec (2 * Real.pi * (a : ℝ) / ((k' * (t * k) : ℕ) : ℝ)) =
      unitVec (2 * Real.pi * (dirIndex m k idx : ℝ) / ((t * k : ℕ) : ℝ))) :
    a = k' * dirIndex m k idx := by
  have hc := eq_of_unitVec_div_nat_eq (Nat.mul_pos hk' (Nat.mul_pos ht hk)) (Nat.mul_pos ht hk)
    ha (lt_of_lt_of_le hs (Nat.le_mul_of_pos_left k ht)) h
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ht hk) (by nlinarith)
private theorem getElem?_lowerEdges_of_lt {t m k j : ℕ} (hj : j < k) :
    (lowerEdges t m k)[j]? = some (dirVec (t * k) (dirIndex m k j)) := by
  rw [lowerEdges_def, lowerWord_def, List.map_append,
    List.getElem?_append_left (by simp only [List.length_map, length_coreWord]; exact hj),
    List.getElem?_map, List.getElem?_eq_getElem (by rw [length_coreWord]; exact hj),
    Option.map_some, getElem_coreWord _ _ hj]
private theorem getElem?_fanTwistLeft {t m₁ k₁ m₂ k₂ j : ℕ} (ht : 1 ≤ t) (hj : j < k₁) :
    (fanTwistSpliceEdges t m₁ k₁ m₂ k₂)[j]? = some (unitVec (2 * Real.pi *
      (((k₁ + k₂) * dirIndex m₁ k₁ j + j : ℕ) : ℝ) / ((k₁ * (t * (k₁ + k₂)) : ℕ) : ℝ))) := by
  have hl : j < (fanTwistLeftEdges t k₁ k₂ (coreEdges t m₁ k₁)).length := by simpa using hj
  rw [fanTwistSpliceEdges_def, List.getElem?_append_left (by
      rw [fanTwistCoreEdges_def, fanTwistCoreSplice_def, List.length_append]; omega),
    fanTwistCoreEdges_def, fanTwistCoreSplice_def, List.getElem?_append_left hl,
    List.getElem?_eq_getElem hl, getElem_fanTwistLeftEdges _ _ _ _ (by simpa using hj),
    getElem_coreEdges _ _ _ hj, dirVec_eq_unitVec, planeRot_unitVec]
  have hk₁_pos : 0 < k₁ := by omega
  have hne : (t : ℝ) ≠ 0 ∧ (k₁ : ℝ) ≠ 0 ∧ (k₁ : ℝ) + k₂ ≠ 0 :=
    ⟨by positivity, by positivity, by positivity⟩
  congr 2; push_cast; field_simp [hne.1, hne.2.1, hne.2.2]
private theorem getElem?_fanTwistRight {t m₁ k₁ m₂ k₂ i : ℕ} (ht : 1 ≤ t) (hi : i < k₂) :
    (fanTwistSpliceEdges t m₁ k₁ m₂ k₂)[k₁ + i]? = some (unitVec (2 * Real.pi *
      (((k₁ + k₂) * dirIndex m₂ k₂ i + (k₂ - i) : ℕ) : ℝ) /
        ((k₂ * (t * (k₁ + k₂)) : ℕ) : ℝ))) := by
  have hr : i < (fanTwistRightEdges t k₁ k₂ (coreEdges t m₂ k₂)).length := by simpa using hi
  rw [fanTwistSpliceEdges_def, List.getElem?_append_left
      (by simp [fanTwistCoreEdges_def, fanTwistCoreSplice_def]; omega),
    fanTwistCoreEdges_def, fanTwistCoreSplice_def, List.getElem?_append_right (by simp),
    length_fanTwistLeftEdges, length_coreEdges, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hr, getElem_fanTwistRightEdges _ _ _ _ (by simpa using hi),
    getElem_coreEdges _ _ _ hi, dirVec_eq_unitVec, planeRot_unitVec]
  have hk₂_pos : 0 < k₂ := by omega
  have hne : (t : ℝ) ≠ 0 ∧ (k₂ : ℝ) ≠ 0 ∧ (k₁ : ℝ) + k₂ ≠ 0 :=
    ⟨by positivity, by positivity, by positivity⟩
  congr 2; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hi.le]
  push_cast; field_simp [hne.1, hne.2.1, hne.2.2]
private theorem mul_dir_add_lt {d r k' k t : ℕ} (hk' : 1 ≤ k') (ht : 1 ≤ t)
    (hd : d < k') (hr : r < k) : k * d + r < k' * (t * k) := by
  have : k * d ≤ k * (k' - 1) := Nat.mul_le_mul_left k (by omega)
  have : k * (k' - 1) + k = k * k' := by zify [hk']; ring
  have : k * k' ≤ k' * (t * k) := by
    rw [show k' * (t * k) = t * (k * k') by ring]; exact Nat.le_mul_of_pos_left _ ht
  omega
private theorem rigidity_left_dirIndex {t m k m₁' k₁' m₂' k₂' j : ℕ}
    (hk : 2 ≤ k) (ht : 2 ≤ t) (hk₁' : 1 ≤ k₁') (hk₁'_le : k₁' ≤ k - 1) (hk₂' : k₂' = k - k₁')
    (hj : j < k₁') (hsplice : fanTwistSplicePath t m₁' k₁' m₂' k₂' = lowerPath t m k) :
    k * dirIndex m₁' k₁' j = k₁' * dirIndex m k j - j := by
  have hk_sum : k₁' + k₂' = k := by omega
  have hget := congrArg (·[j]?) (edgePathVertices_injective
    (by simpa [fanTwistSplicePath_def, lowerPath_def] using hsplice))
  rw [getElem?_fanTwistLeft (by omega) hj, getElem?_lowerEdges_of_lt (by omega : j < k),
    Option.some.injEq, hk_sum, dirVec_eq_unitVec] at hget
  have hs₁_lt : dirIndex m₁' k₁' j < k₁' := by rw [dirIndex_apply]; exact Nat.mod_lt _ (by omega)
  have := cancel_unitVec_dir hk₁' (by omega) (by omega)
    (mul_dir_add_lt hk₁' (by omega) hs₁_lt (by omega : j < k))
    (by rw [dirIndex_apply]; exact Nat.mod_lt _ (by omega)) hget
  omega
private theorem rigidity_right_dirIndex {t m k m₁' k₁' m₂' k₂' i : ℕ}
    (hk : 2 ≤ k) (ht : 2 ≤ t) (hk₁' : 1 ≤ k₁') (hk₂' : k₂' = k - k₁')
    (hi : i < k₂') (hsplice : fanTwistSplicePath t m₁' k₁' m₂' k₂' = lowerPath t m k) :
    1 ≤ dirIndex m k (k₁' + i) ∧
      k * dirIndex m₂' k₂' i = k₂' * (dirIndex m k (k₁' + i) - 1) + i := by
  have hk_sum : k₁' + k₂' = k := by omega
  have hk₂_pos : 1 ≤ k₂' := by omega
  have hget := congrArg (·[k₁' + i]?) (edgePathVertices_injective
    (by simpa [fanTwistSplicePath_def, lowerPath_def] using hsplice))
  rw [getElem?_fanTwistRight (by omega) hi, getElem?_lowerEdges_of_lt (by omega : k₁' + i < k),
    Option.some.injEq, hk_sum, dirVec_eq_unitVec] at hget
  have hs₂_lt : dirIndex m₂' k₂' i < k₂' := by rw [dirIndex_apply]; exact Nat.mod_lt _ (by omega)
  have hnat := cancel_unitVec_dir hk₂_pos (by omega) (by omega)
    (mul_dir_add_lt hk₂_pos (by omega) hs₂_lt (by omega : k₂' - i < k))
    (by rw [dirIndex_apply]; exact Nat.mod_lt _ (by omega)) hget
  have hs_pos : 1 ≤ dirIndex m k (k₁' + i) := by
    by_contra h0; rw [show dirIndex m k (k₁' + i) = 0 by omega, Nat.mul_zero] at hnat; omega
  have : k₂' * dirIndex m k (k₁' + i) = k₂' * (dirIndex m k (k₁' + i) - 1) + k₂' := by
    zify [hs_pos]; ring
  exact ⟨hs_pos, by omega⟩
private theorem dirIndex_pred_eq {m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) :
    dirIndex m k (k - 1) = k - m := by
  have hmk := (isReducedParam_of_two_le_iff hk).mp h
  have hmul : (k - 1) * m = (m - 1) * k + (k - m) := by
    zify [hmk.1, hmk.2.1.le, show 1 ≤ k by omega]; ring
  rw [dirIndex_apply, hmul, Nat.mul_comm (m - 1) k, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Part (2) of Theorem 5.1: rigidity of fan-twist splice
decompositions. -/
theorem unique_decomposition_rigidity {t m k m₁' k₁' m₂' k₂' : ℕ}
    (h : IsReducedParam m k) (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hk₁' : 1 ≤ k₁') (hk₁'_le : k₁' ≤ k - 1) (hk₂' : k₂' = k - k₁')
    (hm₁' : IsReducedParam m₁' k₁') (hm₂' : IsReducedParam m₂' k₂')
    (hsplice : fanTwistSplicePath t m₁' k₁' m₂' k₂' = lowerPath t m k) :
    k₁' = canonicalLeftDen m k ∧ k₂' = canonicalRightDen m k ∧
      (2 ≤ k₁' → m₁' = canonicalLeftNum m k) ∧
      (2 ≤ k₂' → m₂' = canonicalRightNum m k) := by
  have hmk := (isReducedParam_of_two_le_iff hk).mp h
  have hk_sum : k₁' + k₂' = k := by omega
  have hright := rigidity_right_dirIndex hk ht hk₁' hk₂' (by omega : k₂' - 1 < k₂') hsplice
  rw [show k₁' + (k₂' - 1) = k - 1 by omega, dirIndex_pred_eq h hk] at hright
  have hcong : k₁' * m + k₂' * k = k * (m + dirIndex m₂' k₂' (k₂' - 1)) + 1 := by
    have := hright.2
    zify [hmk.2.1.le, show 1 ≤ k - m by omega, show 1 ≤ k₂' by omega] at this ⊢
    nlinarith [show (k₁' : ℤ) + k₂' = k from by exact_mod_cast hk_sum]
  have hmod1 : (k₁' * m) % k = 1 := by
    simpa [Nat.add_mul_mod_self_right, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
      using congrArg (· % k) hcong
  have hk₁_eq := eq_canonicalLeftDen_of_mul_mod h hk (by omega) hmod1
  refine ⟨hk₁_eq, by rw [canonicalRightDen_def, hk₂', hk₁_eq], ?_, ?_⟩
  · intro hk₁_ge
    have hleft1 := rigidity_left_dirIndex hk ht hk₁' hk₁'_le hk₂' (by omega : 1 < k₁') hsplice
    simp only [dirIndex_apply, one_mul, Nat.mod_eq_of_lt hmk.2.1,
      Nat.mod_eq_of_lt ((isReducedParam_of_two_le_iff hk₁_ge).mp hm₁').2.1] at hleft1
    have hid := mul_canonicalLeftNum_add_one h hk; rw [← hk₁_eq] at hid
    have := Nat.sub_add_cancel (Nat.mul_pos hk₁' hmk.1)
    exact Nat.eq_of_mul_eq_mul_left (by omega)
      (by linarith [Nat.mul_comm m k₁'] : k * m₁' = k * canonicalLeftNum m k)
  · intro hk₂_ge
    have hm_le : m ≤ k - 2 := by
      by_contra hm_gt
      have hkm1 : k₁' * (k - 1) = (k₁' - 1) * k + (k - k₁') := by
        zify [hk₁', show 1 ≤ k by omega, show k₁' ≤ k by omega]; ring
      rw [show m = k - 1 by omega, hkm1, Nat.mul_comm (k₁' - 1) k, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega : k - k₁' < k)] at hmod1; omega
    have hright1 := (rigidity_right_dirIndex hk ht hk₁' hk₂' (by omega : 1 < k₂') hsplice).2
    have hid := mul_canonicalLeftNum_add_one h hk; rw [← hk₁_eq] at hid
    have hdi_r : dirIndex m k (k₁' + 1) = m + 1 := by
      rw [dirIndex_apply, show (k₁' + 1) * m = canonicalLeftNum m k * k + (m + 1) by linarith,
        Nat.mul_comm (canonicalLeftNum m k) k, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hdi_r, dirIndex_apply, one_mul,
      Nat.mod_eq_of_lt ((isReducedParam_of_two_le_iff hk₂_ge).mp hm₂').2.1,
      Nat.add_sub_cancel] at hright1
    have hsum : k₁' * m + k₂' * m = k * m := by rw [← Nat.add_mul, hk_sum]
    exact Nat.eq_of_mul_eq_mul_left (by omega) (by
      nlinarith [Nat.mul_comm m k₁', canonicalLeftNum_add_canonicalRightNum h hk] :
        k * m₂' = k * canonicalRightNum m k)

/-- Theorem 5.1: unique fan-twist splice decomposition combining Farey
parent existence/uniqueness (Part 1) and geometric rigidity (Part 2). -/
theorem unique_decomposition {t m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) (ht : 2 ≤ t) :
    (AreFareyAdjacent (canonicalLeftNum m k) (canonicalLeftDen m k)
        (canonicalRightNum m k) (canonicalRightDen m k) ∧
      Rat.mediant ((canonicalLeftNum m k : ℚ) / (canonicalLeftDen m k : ℚ))
        ((canonicalRightNum m k : ℚ) / (canonicalRightDen m k : ℚ)) = (m : ℚ) / (k : ℚ) ∧
      (∀ m₁' k₁' m₂' k₂' : ℕ, AreFareyAdjacent m₁' k₁' m₂' k₂' →
        Rat.mediant ((m₁' : ℚ) / (k₁' : ℚ)) ((m₂' : ℚ) / (k₂' : ℚ)) = (m : ℚ) / (k : ℚ) →
        m₁' = canonicalLeftNum m k ∧ k₁' = canonicalLeftDen m k ∧
          m₂' = canonicalRightNum m k ∧ k₂' = canonicalRightDen m k) ∧
      fanTwistSplicePath t (canonicalLeftNum m k) (canonicalLeftDen m k)
        (canonicalRightNum m k) (canonicalRightDen m k) = lowerPath t m k ∧
      fanTwistSpliceEdges t (canonicalLeftNum m k) (canonicalLeftDen m k)
        (canonicalRightNum m k) (canonicalRightDen m k) = lowerEdges t m k ∧
      fanTwistCoreEdges t (canonicalLeftNum m k) (canonicalLeftDen m k)
        (canonicalRightNum m k) (canonicalRightDen m k) = coreEdges t m k) ∧
    (∀ m₁' k₁' m₂' k₂' : ℕ, 1 ≤ k₁' → k₁' ≤ k - 1 → k₂' = k - k₁' →
      IsReducedParam m₁' k₁' → IsReducedParam m₂' k₂' →
      fanTwistSplicePath t m₁' k₁' m₂' k₂' = lowerPath t m k →
      k₁' = canonicalLeftDen m k ∧ k₂' = canonicalRightDen m k ∧
        (2 ≤ k₁' → m₁' = canonicalLeftNum m k) ∧
        (2 ≤ k₂' → m₂' = canonicalRightNum m k)) :=
  ⟨unique_decomposition_farey_parents h hk ht,
    fun _ _ _ _ hk₁' hk₁'_le hk₂' hm₁' hm₂' hsp ↦
      unique_decomposition_rigidity h hk ht hk₁' hk₁'_le hk₂' hm₁' hm₂' hsp⟩
private theorem sum_den_eq_of_splice {t m k m₁' k₁' m₂' k₂' : ℕ}
    (hsplice : fanTwistSplicePath t m₁' k₁' m₂' k₂' = lowerPath t m k) : k₁' + k₂' = k := by
  have hlen := congrArg List.length hsplice
  simp only [fanTwistSplicePath_def, lowerPath_def, length_edgePathVertices,
    fanTwistSpliceEdges_def, fanTwistCoreEdges_def, fanTwistCoreSplice_def, lowerEdges_def,
    List.length_map, length_lowerWord, List.length_append, List.length_singleton,
    length_fanTwistLeftEdges, length_fanTwistRightEdges, length_coreEdges] at hlen; omega

/-- Adjacency corollary for non-seed decompositions (`2 ≤ k₁'` and `2 ≤ k₂'`). -/
theorem areFareyAdjacent_of_fanTwistSplicePath_eq_of_two_le {t m k m₁' k₁' m₂' k₂' : ℕ}
    (h : IsReducedParam m k) (ht : 2 ≤ t) (hk₁' : 2 ≤ k₁') (hk₂' : 2 ≤ k₂')
    (hm₁' : IsReducedParam m₁' k₁') (hm₂' : IsReducedParam m₂' k₂')
    (hsplice : fanTwistSplicePath t m₁' k₁' m₂' k₂' = lowerPath t m k) :
    AreFareyAdjacent m₁' k₁' m₂' k₂' ∧
      m₁' = canonicalLeftNum m k ∧ k₁' = canonicalLeftDen m k ∧
      m₂' = canonicalRightNum m k ∧ k₂' = canonicalRightDen m k := by
  have hk_sum := sum_den_eq_of_splice hsplice
  rcases unique_decomposition_rigidity h (by omega) ht (by omega) (by omega) (by omega)
    hm₁' hm₂' hsplice with ⟨hk₁_eq, hk₂_eq, hm₁_fn, hm₂_fn⟩
  rw [hm₁_fn hk₁', hk₁_eq, hm₂_fn hk₂', hk₂_eq]
  exact ⟨canonical_areFareyAdjacent h (by omega), rfl, rfl, rfl, rfl⟩
/-- Adjacency corollary for `3 ≤ k` and `m₁' + m₂' = m`. -/
theorem areFareyAdjacent_of_fanTwistSplicePath_eq_of_three_le {t m k m₁' k₁' m₂' k₂' : ℕ}
    (h : IsReducedParam m k) (hk : 3 ≤ k) (ht : 2 ≤ t)
    (hm₁' : IsReducedParam m₁' k₁') (hm₂' : IsReducedParam m₂' k₂') (hm_sum : m₁' + m₂' = m)
    (hsplice : fanTwistSplicePath t m₁' k₁' m₂' k₂' = lowerPath t m k) :
    AreFareyAdjacent m₁' k₁' m₂' k₂' ∧
      m₁' = canonicalLeftNum m k ∧ k₁' = canonicalLeftDen m k ∧
      m₂' = canonicalRightNum m k ∧ k₂' = canonicalRightDen m k := by
  have hk_sum := sum_den_eq_of_splice hsplice
  have hk₁' := (isReducedParam_iff.mp hm₁').1; have hk₂' := (isReducedParam_iff.mp hm₂').1
  rcases unique_decomposition_rigidity h (by omega) ht hk₁' (by omega) (by omega)
    hm₁' hm₂' hsplice with ⟨hk₁_eq, hk₂_eq, hm₁_fn, hm₂_fn⟩
  have := canonicalLeftNum_add_canonicalRightNum h (by omega)
  have hm₁_eq : m₁' = canonicalLeftNum m k := by
    by_cases hge : 2 ≤ k₁'
    · exact hm₁_fn hge
    · have := hm₂_fn (by omega); omega
  rw [hm₁_eq, hk₁_eq, show m₂' = canonicalRightNum m k by omega, hk₂_eq]
  exact ⟨canonical_areFareyAdjacent h (by omega), rfl, rfl, rfl, rfl⟩

/-! ### Remark 5.2: Degenerate Seed Blocks -/

/-- Both seeds `(0, 1)` and `(1, 1)` have core direction word `[0]`. -/
theorem seed_coreWord_eq : coreWord 0 1 = [0] ∧ coreWord 1 1 = [0] := by simp [coreWord_def]
/-- Both seeds `(0, 1)` and `(1, 1)` have core edge list `[unitVec 0]`. -/
theorem seed_coreEdges_eq (t : ℕ) :
    coreEdges t 0 1 = [unitVec 0] ∧ coreEdges t 1 1 = [unitVec 0] := by
  simp [coreEdges_def, seed_coreWord_eq.1, seed_coreWord_eq.2]
/-- Both seeds `(0, 1)` and `(1, 1)` have lower boundary word `[0, 1]`. -/
theorem seed_lowerWord_eq : lowerWord 0 1 = [0, 1] ∧ lowerWord 1 1 = [0, 1] := by
  simp [lowerWord_def, seed_coreWord_eq.1, seed_coreWord_eq.2]
/-- Both seeds `(0, 1)` and `(1, 1)` have upper boundary word `[1, 0]`. -/
theorem seed_upperWord_eq : upperWord 0 1 = [1, 0] ∧ upperWord 1 1 = [1, 0] := by
  simp [upperWord_def, seed_coreWord_eq.1, seed_coreWord_eq.2]

/-- A left seed block with $k_1' = 1$ produces the same `fanTwistSplicePath` regardless of
whether the numerator $m_1$ is `0` or `1` (or any natural number), since
`coreEdges t m₁ 1 = [unitVec 0]`. -/
theorem fanTwistSplicePath_seed_left (t m₁ m₁' m₂ k₂ : ℕ) :
    fanTwistSplicePath t m₁ 1 m₂ k₂ = fanTwistSplicePath t m₁' 1 m₂ k₂ := by
  have h (m : ℕ) : coreEdges t m 1 = [unitVec 0] := by simp [coreEdges_def, coreWord_def]
  simp only [fanTwistSplicePath_def, fanTwistSpliceEdges_def, fanTwistCoreEdges_def,
    fanTwistCoreSplice_def, h]

/-- A right seed block with $k_2' = 1$ produces the same `fanTwistSplicePath` regardless of
whether the numerator $m_2$ is `0` or `1` (or any natural number), since
`coreEdges t m₂ 1 = [unitVec 0]`. -/
theorem fanTwistSplicePath_seed_right (t m₁ k₁ m₂ m₂' : ℕ) :
    fanTwistSplicePath t m₁ k₁ m₂ 1 = fanTwistSplicePath t m₁ k₁ m₂' 1 := by
  have h (m : ℕ) : coreEdges t m 1 = [unitVec 0] := by simp [coreEdges_def, coreWord_def]
  simp only [fanTwistSplicePath_def, fanTwistSpliceEdges_def, fanTwistCoreEdges_def,
    fanTwistCoreSplice_def, h]

private theorem lowerPath_eq_forces_num_eq {t m₁ m₂ k : ℕ} (h₁ : IsReducedParam m₁ k)
    (h₂ : IsReducedParam m₂ k) (hk : 2 ≤ k) (ht : 2 ≤ t)
    (heq : lowerPath t m₁ k = lowerPath t m₂ k) : m₁ = m₂ := by
  have hget := congrArg (·[1]?) (edgePathVertices_injective (by simpa [lowerPath_def] using heq))
  rw [getElem?_lowerEdges_of_lt (by omega : 1 < k), getElem?_lowerEdges_of_lt (by omega : 1 < k),
    Option.some.injEq, dirVec_eq_unitVec, dirVec_eq_unitVec] at hget
  have hlt (x : ℕ) : dirIndex x k 1 < t * k := lt_of_lt_of_le
    (by rw [dirIndex_apply]; exact Nat.mod_lt _ (by omega)) (Nat.le_mul_of_pos_left k (by omega))
  have hclear := eq_of_unitVec_div_nat_eq (Nat.mul_pos (by omega) (by omega))
    (Nat.mul_pos (by omega) (by omega)) (hlt m₁) (hlt m₂) hget
  have hdi := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega : 0 < t) (by omega)) hclear
  simpa [dirIndex_apply, Nat.mod_eq_of_lt ((isReducedParam_of_two_le_iff hk).mp h₁).2.1,
    Nat.mod_eq_of_lt ((isReducedParam_of_two_le_iff hk).mp h₂).2.1] using hdi

/-- For all `k ≥ 2`, requiring `AreFareyAdjacent m₁' k₁' m₂' k₂'` under the splice hypothesis
selects the canonical pair. -/
theorem rem_seeds_farey_selects {t m k m₁' k₁' m₂' k₂' : ℕ}
    (h : IsReducedParam m k) (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hsplice : fanTwistSplicePath t m₁' k₁' m₂' k₂' = lowerPath t m k)
    (hadj : AreFareyAdjacent m₁' k₁' m₂' k₂') :
    m₁' = canonicalLeftNum m k ∧ k₁' = canonicalLeftDen m k ∧
      m₂' = canonicalRightNum m k ∧ k₂' = canonicalRightDen m k := by
  have hk_sum := sum_den_eq_of_splice hsplice
  have hpath : lowerPath t (m₁' + m₂') k = lowerPath t m k := by
    rw [← lowerPath_mediant_eq_fanTwistSplicePath hadj ht, hk_sum] at hsplice; exact hsplice
  exact eq_canonical_of_areFareyAdjacent_add hadj
    (lowerPath_eq_forces_num_eq (hk_sum ▸ hadj.mediant_isReducedParam) h hk ht hpath) hk_sum
/-- For `3 ≤ k`, under the splice hypothesis,
`m₁' + m₂' = m ↔ AreFareyAdjacent m₁' k₁' m₂' k₂'`. -/
theorem rem_seeds_sum_selects_of_three_le {t m k m₁' k₁' m₂' k₂' : ℕ}
    (h : IsReducedParam m k) (hk : 3 ≤ k) (ht : 2 ≤ t)
    (hm₁' : IsReducedParam m₁' k₁') (hm₂' : IsReducedParam m₂' k₂')
    (hsplice : fanTwistSplicePath t m₁' k₁' m₂' k₂' = lowerPath t m k) :
    m₁' + m₂' = m ↔ AreFareyAdjacent m₁' k₁' m₂' k₂' := by
  refine ⟨fun hm ↦ (areFareyAdjacent_of_fanTwistSplicePath_eq_of_three_le
    h hk ht hm₁' hm₂' hm hsplice).1, fun hadj ↦ ?_⟩
  have hsel := rem_seeds_farey_selects h (by omega) ht hsplice hadj
  rw [hsel.1, hsel.2.2.1]; exact canonicalLeftNum_add_canonicalRightNum h (by omega)
/-- Counterexample at `k = 2` (`(m, k) = (1, 2)`, `t = 2`): the swapped seed pair `(1, 1)` and
`(0, 1)` satisfies `1 + 0 = 1` and reproduces `lowerPath 2 1 2`, yet is not Farey-adjacent and
differs from the canonical pair `(0, 1), (1, 1)`. -/
theorem rem_seeds_counterexample_two :
    IsReducedParam 1 1 ∧ IsReducedParam 0 1 ∧ 1 + 0 = 1 ∧ 1 + 1 = 2 ∧
      fanTwistSplicePath 2 1 1 0 1 = lowerPath 2 1 2 ∧
      ¬ AreFareyAdjacent 1 1 0 1 ∧ 1 ≠ canonicalLeftNum 1 2 := by
  have h12 : IsReducedParam 1 2 := by rw [isReducedParam_iff]; decide
  have hk₁ : canonicalLeftDen 1 2 = 1 := by
    have := one_le_canonicalLeftDen h12 (by omega)
    have := canonicalLeftDen_lt 1 (by omega : 2 ≤ 2); omega
  have hm₁ : canonicalLeftNum 1 2 = 0 := by rw [canonicalLeftNum_def, hk₁]
  have hcanon := canonical_fanTwistSplicePath h12 (by omega) (by omega : 2 ≤ 2)
  rw [hm₁, hk₁, show canonicalRightNum 1 2 = 1 by rw [canonicalRightNum_def, hm₁],
    show canonicalRightDen 1 2 = 1 by rw [canonicalRightDen_def, hk₁]] at hcanon
  have hswap : fanTwistSplicePath 2 1 1 0 1 = fanTwistSplicePath 2 0 1 1 1 := by
    simp [fanTwistSplicePath_def, fanTwistSpliceEdges_def, fanTwistCoreEdges_def,
      fanTwistCoreSplice_def, (seed_coreEdges_eq 2).1, (seed_coreEdges_eq 2).2]
  exact ⟨isReducedParam_one_one, isReducedParam_zero_one, rfl, rfl, hswap.trans hcanon,
    by rw [areFareyAdjacent_iff_nat]; rintro ⟨_, _, hdet⟩; omega, by omega⟩

/-- Generalization of `rem_seeds_counterexample_two` to every $t \ge 2$: for $(m, k) = (1, 2)$,
the swapped seed pair `(1, 1)` and `(0, 1)` satisfies `1 + 0 = 1`, `1 + 1 = 2`, and reproduces
`lowerPath t 1 2`, yet fails Farey adjacency and differs from the canonical pair `(0, 1)`,
`(1, 1)`. -/
theorem rem_seeds_counterexample_two_of_two_le {t : ℕ} (ht : 2 ≤ t) :
    IsReducedParam 1 1 ∧ IsReducedParam 0 1 ∧ 1 + 0 = 1 ∧ 1 + 1 = 2 ∧
      fanTwistSplicePath t 1 1 0 1 = lowerPath t 1 2 ∧
      ¬ AreFareyAdjacent 1 1 0 1 ∧ 1 ≠ canonicalLeftNum 1 2 := by
  have h12 : IsReducedParam 1 2 := by rw [isReducedParam_iff]; decide
  have hk₁ : canonicalLeftDen 1 2 = 1 := by
    have := one_le_canonicalLeftDen h12 (by omega)
    have := canonicalLeftDen_lt 1 (by omega : 2 ≤ 2); omega
  have hm₁ : canonicalLeftNum 1 2 = 0 := by rw [canonicalLeftNum_def, hk₁]
  have hcanon := canonical_fanTwistSplicePath h12 (by omega) ht
  rw [hm₁, hk₁, show canonicalRightNum 1 2 = 1 by rw [canonicalRightNum_def, hm₁],
    show canonicalRightDen 1 2 = 1 by rw [canonicalRightDen_def, hk₁]] at hcanon
  have hswap : fanTwistSplicePath t 1 1 0 1 = fanTwistSplicePath t 0 1 1 1 :=
    (fanTwistSplicePath_seed_left t 1 0 0 1).trans (fanTwistSplicePath_seed_right t 0 1 0 1)
  exact ⟨isReducedParam_one_one, isReducedParam_zero_one, rfl, rfl, hswap.trans hcanon,
    by rw [areFareyAdjacent_iff_nat]; rintro ⟨_, _, hdet⟩; omega, by omega⟩

/-- Explicit disproof of the universal equivalence between Farey adjacency and `m₁' + m₂' = m`
across all $k \ge 2$: at $t = 2$, $(m, k) = (1, 2)$, $(m_1', k_1') = (1, 1)$,
and $(m_2', k_2') = (0, 1)$, all standing and local assumptions hold and `1 + 0 = 1`, yet
`AreFareyAdjacent 1 1 0 1` fails. -/
theorem not_rem_seeds_sum_equiv :
    ¬ (∀ t m k m₁' k₁' m₂' k₂' : ℕ, 2 ≤ t → IsReducedParam m k → 2 ≤ k →
      IsReducedParam m₁' k₁' → IsReducedParam m₂' k₂' → 1 ≤ k₁' → k₁' ≤ k - 1 →
      k₂' = k - k₁' → fanTwistSplicePath t m₁' k₁' m₂' k₂' = lowerPath t m k →
      (AreFareyAdjacent m₁' k₁' m₂' k₂' ↔ m₁' + m₂' = m)) := by
  intro h
  rcases rem_seeds_counterexample_two with ⟨h11, h01, hsum, _, hsp, hnotadj, _⟩
  have h12 : IsReducedParam 1 2 := by rw [isReducedParam_iff]; decide
  have heq := h 2 1 2 1 1 0 1 (by omega) h12 (by omega) h11 h01 (by omega) (by omega) rfl hsp
  exact hnotadj (heq.mpr hsum)

/-- Explicit disproof that `m₁' + m₂' = m` universally selects `m₁' = canonicalLeftNum m k`
across all $k \ge 2$: at $t = 2$, $(m, k) = (1, 2)$, $(m_1', k_1') = (1, 1)$,
and $(m_2', k_2') = (0, 1)$, all standing and local assumptions hold and `1 + 0 = 1`, yet
`1 ≠ canonicalLeftNum 1 2`. -/
theorem not_rem_seeds_sum_selects_canonical :
    ¬ (∀ t m k m₁' k₁' m₂' k₂' : ℕ, 2 ≤ t → IsReducedParam m k → 2 ≤ k →
      IsReducedParam m₁' k₁' → IsReducedParam m₂' k₂' → 1 ≤ k₁' → k₁' ≤ k - 1 →
      k₂' = k - k₁' → fanTwistSplicePath t m₁' k₁' m₂' k₂' = lowerPath t m k →
      m₁' + m₂' = m → m₁' = canonicalLeftNum m k) := by
  intro h
  rcases rem_seeds_counterexample_two with ⟨h11, h01, hsum, _, hsp, _, hneq⟩
  have h12 : IsReducedParam 1 2 := by rw [isReducedParam_iff]; decide
  exact hneq (h 2 1 2 1 1 0 1 (by omega) h12 (by omega) h11 h01
    (by omega) (by omega) rfl hsp hsum)

/-! ### Corollary 7.1: Spiral Arm Counts -/

/-- Counterclockwise spiral arm count $t \cdot (m^{-1} \bmod k)$ of the offset-free tiling. -/
def ccwSpiralArms (t m k : ℕ) : ℕ := t * canonicalLeftDen m k
/-- Definitional unfolding of `ccwSpiralArms`. -/
theorem ccwSpiralArms_def (t m k : ℕ) : ccwSpiralArms t m k = t * canonicalLeftDen m k := by rfl
/-- Evaluation of `ccwSpiralArms`. -/
@[simp, grind =] theorem ccwSpiralArms_apply (t m k : ℕ) :
    ccwSpiralArms t m k = t * canonicalLeftDen m k := by rfl
/-- Clockwise spiral arm count $t \cdot (k - (m^{-1} \bmod k))$ of the offset-free tiling. -/
def cwSpiralArms (t m k : ℕ) : ℕ := t * (k - canonicalLeftDen m k)
/-- Definitional unfolding of `cwSpiralArms`. -/
theorem cwSpiralArms_def (t m k : ℕ) :
    cwSpiralArms t m k = t * (k - canonicalLeftDen m k) := by rfl
/-- Evaluation of `cwSpiralArms`. -/
@[simp, grind =] theorem cwSpiralArms_apply (t m k : ℕ) :
    cwSpiralArms t m k = t * (k - canonicalLeftDen m k) := by rfl
/-- Identification of `cwSpiralArms` with `t * canonicalRightDen m k`. -/
theorem cwSpiralArms_eq_mul_canonicalRightDen (t m k : ℕ) :
    cwSpiralArms t m k = t * canonicalRightDen m k := by
  rw [cwSpiralArms_apply, canonicalRightDen_def]
/-- Total spiral arm count `ccwSpiralArms t m k + cwSpiralArms t m k = dirCount t k`
($k \ge 2$). -/
theorem ccwSpiralArms_add_cwSpiralArms (t m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ccwSpiralArms t m k + cwSpiralArms t m k = dirCount t k := by
  rw [ccwSpiralArms_apply, cwSpiralArms_eq_mul_canonicalRightDen, ← Nat.mul_add,
    canonicalLeftDen_add_canonicalRightDen hk, dirCount_apply]

/-- Corollary 7.1: for any reduced $(m, k)$ with $k \ge 2$, the
counterclockwise and clockwise spiral arm counts equal $t k_1$ and $t k_2$ for the unique Farey
parents $(m_1, k_1)$ and $(m_2, k_2)$ of $m / k$, and sum to `dirCount t k`. -/
theorem spiral_arms_farey_parents (t : ℕ) {m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k) :
    ccwSpiralArms t m k = t * canonicalLeftDen m k ∧
      cwSpiralArms t m k = t * canonicalRightDen m k ∧
      ccwSpiralArms t m k + cwSpiralArms t m k = dirCount t k ∧
      AreFareyAdjacent (canonicalLeftNum m k) (canonicalLeftDen m k)
        (canonicalRightNum m k) (canonicalRightDen m k) ∧
      (∀ m₁' k₁' m₂' k₂' : ℕ, AreFareyAdjacent m₁' k₁' m₂' k₂' →
        m₁' + m₂' = m → k₁' + k₂' = k →
        ccwSpiralArms t m k = t * k₁' ∧ cwSpiralArms t m k = t * k₂') :=
  ⟨ccwSpiralArms_apply t m k, cwSpiralArms_eq_mul_canonicalRightDen t m k,
    ccwSpiralArms_add_cwSpiralArms t m hk, canonical_areFareyAdjacent h hk,
    fun _ _ _ _ hadj hms hks ↦
      have heq := eq_canonical_of_areFareyAdjacent_add hadj hms hks
      ⟨by rw [ccwSpiralArms_apply, heq.2.1],
        by rw [cwSpiralArms_eq_mul_canonicalRightDen, heq.2.2.2]⟩⟩

/-- Spiral arm counts for the running example $(m, k) = (3, 8)$ and $t = 3$: $9$
counterclockwise and $15$ clockwise spiral arms (`fig:tilings` caption). -/
theorem runningExample_spiralArms :
    ccwSpiralArms 3 3 8 = 9 ∧ cwSpiralArms 3 3 8 = 15 := by
  have heq : 1 = canonicalLeftNum 3 8 ∧ 3 = canonicalLeftDen 3 8 ∧
      2 = canonicalRightNum 3 8 ∧ 5 = canonicalRightDen 3 8 :=
    eq_canonical_of_areFareyAdjacent_add runningExample_areFareyAdjacent rfl rfl
  rw [ccwSpiralArms_apply, cwSpiralArms_eq_mul_canonicalRightDen, ← heq.2.1, ← heq.2.2.2]
  exact ⟨rfl, rfl⟩

end Papers.arxiv_2609_01270
