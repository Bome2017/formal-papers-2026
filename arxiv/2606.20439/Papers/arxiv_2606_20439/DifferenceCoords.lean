module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Chen, Ken Ono, Richard E. Schwartz,
   Dinesh S. Thakur, "Four-digit Kaprekar dynamics in odd bases", arXiv:2606.20439,
   https://arxiv.org/abs/2606.20439. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_20439/README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Difference Coordinates for Four-Digit Kaprekar Dynamics

This module defines the digit-level four-digit Kaprekar map in an arbitrary base `B`, the
difference-coordinate state space `X_B` (`DiffPair B`), the induced difference map `K_B`
(`kaprekarMap B`), the explicit base-`B` subtraction formulas, and the cycle-preserving bijection
between periodic digit strings and periodic difference pairs.

## Main declarations

- `DigitString`, `IsNonconstant`, `NonconstantDigitString`: four-digit base-`B` strings.
- `DiffPair`: the difference-coordinate space `X_B = {(d₁, d₂) | 1 ≤ d₁ < B, 0 ≤ d₂ ≤ d₁}`.
- `diffCoords`, `kaprekarLift`, `kaprekarDigitStep`, `kaprekarMap`: the projection `δ`,
  subtraction lift, digit-level Kaprekar map, and `K_B`.
- `kaprekarDigitStep_eq_kaprekarLift`, `diffCoords_semiconj`: reduction to difference coordinates.
- `kaprekarMap_of_perm`, `kaprekarMap_d2_zero`: explicit sorting and `d₂ = 0` formulas.
- `periodicPtsEquiv`: bijection on periodic points intertwining `kaprekarDigitStep` and
  `kaprekarMap`.

## Source correspondence

- `arXiv:2606.20439`, Section 1.2 (`eq:intro-difference-coordinates`, `eq:X_B`),
  Section 2.1 (`eq:d2positive`, `eq:d2zero`), and Section 2.2 (`eq:zeroformula`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_20439

public section

/-- A four-digit string in base `B`, indexed `0, 1, 2, 3` from most to least significant digit. -/
abbrev DigitString (B : ℕ) : Type := Fin 4 → Fin B

/-- A four-digit string is nonconstant when not all four digits are equal. -/
def IsNonconstant {B : ℕ} (w : DigitString B) : Prop :=
  ¬ ∀ i j : Fin 4, w i = w j

lemma isNonconstant_def {B : ℕ} (w : DigitString B) :
    IsNonconstant w ↔ ¬ ∀ i j : Fin 4, w i = w j := by
  unfold IsNonconstant
  rfl

instance instDecidablePredIsNonconstant (B : ℕ) :
    DecidablePred (IsNonconstant (B := B)) :=
  fun w ↦ decidable_of_iff (¬ ∀ i j : Fin 4, w i = w j) (isNonconstant_def w).symm

/-- Nonconstant four-digit strings in base `B`. -/
abbrev NonconstantDigitString (B : ℕ) : Type :=
  { w : DigitString B // IsNonconstant w }

/-- Base-`B` integer value of a four-digit string. -/
def digitValue (B : ℕ) (w : DigitString B) : ℕ :=
  (w 0).1 * B ^ 3 + (w 1).1 * B ^ 2 + (w 2).1 * B + (w 3).1

lemma digitValue_def (B : ℕ) (w : DigitString B) :
    digitValue B w = (w 0).1 * B ^ 3 + (w 1).1 * B ^ 2 + (w 2).1 * B + (w 3).1 := by
  unfold digitValue
  rfl

lemma digitValue_lt {B : ℕ} (w : DigitString B) : digitValue B w < B ^ 4 := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (w 0).2
  rw [digitValue_def]
  have ha : (w 0).1 ≤ B - 1 := Nat.le_sub_one_of_lt (w 0).2
  have hb : (w 1).1 ≤ B - 1 := Nat.le_sub_one_of_lt (w 1).2
  have hc : (w 2).1 ≤ B - 1 := Nat.le_sub_one_of_lt (w 2).2
  have hd : (w 3).1 ≤ B - 1 := Nat.le_sub_one_of_lt (w 3).2
  have hpow :
      (w 0).1 * B ^ 3 + (w 1).1 * B ^ 2 + (w 2).1 * B + (w 3).1 + 1 ≤
        (B - 1) * B ^ 3 + (B - 1) * B ^ 2 + (B - 1) * B + (B - 1) + 1 := by
    nlinarith [Nat.mul_le_mul_right (B ^ 3) ha, Nat.mul_le_mul_right (B ^ 2) hb,
      Nat.mul_le_mul_right B hc]
  have hid :
      (B - 1) * B ^ 3 + (B - 1) * B ^ 2 + (B - 1) * B + (B - 1) + 1 = B ^ 4 := by
    zify [hB]
    ring
  omega

/-- Four base-`B` digits of a natural number `n < B ^ 4`. -/
def digitsOfNat (B n : ℕ) (hn : n < B ^ 4) : DigitString B :=
  have hB : 0 < B := by
    by_contra h0
    have hB0 : B = 0 := by omega
    subst hB0
    simp at hn
  fun i ↦ match i with
  | 0 => ⟨(n / B ^ 3) % B, Nat.mod_lt _ hB⟩
  | 1 => ⟨(n / B ^ 2) % B, Nat.mod_lt _ hB⟩
  | 2 => ⟨(n / B) % B, Nat.mod_lt _ hB⟩
  | 3 => ⟨n % B, Nat.mod_lt _ hB⟩

@[simp]
lemma digitsOfNat_zero (B n : ℕ) (hn : n < B ^ 4) :
    (digitsOfNat B n hn 0).1 = (n / B ^ 3) % B := by
  unfold digitsOfNat
  rfl

@[simp]
lemma digitsOfNat_one (B n : ℕ) (hn : n < B ^ 4) :
    (digitsOfNat B n hn 1).1 = (n / B ^ 2) % B := by
  unfold digitsOfNat
  rfl

@[simp]
lemma digitsOfNat_two (B n : ℕ) (hn : n < B ^ 4) :
    (digitsOfNat B n hn 2).1 = (n / B) % B := by
  unfold digitsOfNat
  rfl

@[simp]
lemma digitsOfNat_three (B n : ℕ) (hn : n < B ^ 4) :
    (digitsOfNat B n hn 3).1 = n % B := by
  unfold digitsOfNat
  rfl

lemma digitValue_digitsOfNat (B n : ℕ) (hn : n < B ^ 4) :
    digitValue B (digitsOfNat B n hn) = n := by
  have hB : 0 < B := by
    by_contra h0
    have hB0 : B = 0 := by omega
    subst hB0
    simp at hn
  have hq3 : n / B ^ 3 < B := (Nat.div_lt_iff_lt_mul (pow_pos hB 3)).2 (by
    simpa [pow_succ'] using hn)
  rw [digitValue_def, digitsOfNat_zero, digitsOfNat_one, digitsOfNat_two, digitsOfNat_three,
    Nat.mod_eq_of_lt hq3]
  have h1 : n / B ^ 2 = B * (n / B ^ 3) + (n / B ^ 2) % B := by
    have : (n / B ^ 2) / B = n / B ^ 3 := by rw [Nat.div_div_eq_div_mul]; ring_nf
    rw [← this, Nat.div_add_mod]
  have h2 : n / B = B * (n / B ^ 2) + (n / B) % B := by
    have : (n / B) / B = n / B ^ 2 := by rw [Nat.div_div_eq_div_mul]; ring_nf
    rw [← this, Nat.div_add_mod]
  have h3 : n = B * (n / B) + n % B := (Nat.div_add_mod n B).symm
  calc
    (n / B ^ 3) * B ^ 3 + (n / B ^ 2) % B * B ^ 2 + (n / B) % B * B + n % B
        = (B * (n / B ^ 3) + (n / B ^ 2) % B) * B ^ 2 + (n / B) % B * B + n % B := by ring
    _ = (n / B ^ 2) * B ^ 2 + (n / B) % B * B + n % B := by rw [← h1]
    _ = (B * (n / B ^ 2) + (n / B) % B) * B + n % B := by ring
    _ = (n / B) * B + n % B := by rw [← h2]
    _ = B * (n / B) + n % B := by ring
    _ = n := h3.symm

lemma digitValue_injective (B : ℕ) : Function.Injective (digitValue B) := by
  intro u v huv
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (u 0).2
  rw [digitValue_def, digitValue_def] at huv
  have hB3 : (u 0).1 * B ^ 3 + ((u 1).1 * B ^ 2 + (u 2).1 * B + (u 3).1) =
      (v 0).1 * B ^ 3 + ((v 1).1 * B ^ 2 + (v 2).1 * B + (v 3).1) := by linarith
  have hu3 : (u 1).1 * B ^ 2 + (u 2).1 * B + (u 3).1 < B ^ 3 := by
    nlinarith [Nat.le_sub_one_of_lt (u 1).2, Nat.le_sub_one_of_lt (u 2).2,
      Nat.le_sub_one_of_lt (u 3).2, show (B - 1) * B ^ 2 + (B - 1) * B + (B - 1) + 1 = B ^ 3 from
        by zify [hB]; ring]
  have hv3 : (v 1).1 * B ^ 2 + (v 2).1 * B + (v 3).1 < B ^ 3 := by
    nlinarith [Nat.le_sub_one_of_lt (v 1).2, Nat.le_sub_one_of_lt (v 2).2,
      Nat.le_sub_one_of_lt (v 3).2, show (B - 1) * B ^ 2 + (B - 1) * B + (B - 1) + 1 = B ^ 3 from
        by zify [hB]; ring]
  have h0eq : (u 0).1 = (v 0).1 := by
    have := congr_arg (· / B ^ 3) hB3
    rwa [add_comm ((u 0).1 * B ^ 3), add_comm ((v 0).1 * B ^ 3),
      Nat.add_mul_div_right _ _ (pow_pos hB 3), Nat.add_mul_div_right _ _ (pow_pos hB 3),
      Nat.div_eq_of_lt hu3, Nat.div_eq_of_lt hv3, zero_add, zero_add] at this
  have hrem2 : (u 1).1 * B ^ 2 + ((u 2).1 * B + (u 3).1) =
      (v 1).1 * B ^ 2 + ((v 2).1 * B + (v 3).1) := by
    rw [h0eq] at hB3; omega
  have hu2 : (u 2).1 * B + (u 3).1 < B ^ 2 := by
    nlinarith [Nat.le_sub_one_of_lt (u 2).2, Nat.le_sub_one_of_lt (u 3).2,
      show (B - 1) * B + (B - 1) + 1 = B ^ 2 from by zify [hB]; ring]
  have hv2 : (v 2).1 * B + (v 3).1 < B ^ 2 := by
    nlinarith [Nat.le_sub_one_of_lt (v 2).2, Nat.le_sub_one_of_lt (v 3).2,
      show (B - 1) * B + (B - 1) + 1 = B ^ 2 from by zify [hB]; ring]
  have h1eq : (u 1).1 = (v 1).1 := by
    have := congr_arg (· / B ^ 2) hrem2
    rwa [add_comm ((u 1).1 * B ^ 2), add_comm ((v 1).1 * B ^ 2),
      Nat.add_mul_div_right _ _ (pow_pos hB 2), Nat.add_mul_div_right _ _ (pow_pos hB 2),
      Nat.div_eq_of_lt hu2, Nat.div_eq_of_lt hv2, zero_add, zero_add] at this
  have hrem1 : (u 2).1 * B + (u 3).1 = (v 2).1 * B + (v 3).1 := by
    rw [h1eq] at hrem2; omega
  have h2eq : (u 2).1 = (v 2).1 := by
    have := congr_arg (· / B) hrem1
    rwa [add_comm ((u 2).1 * B), add_comm ((v 2).1 * B),
      Nat.add_mul_div_right _ _ hB, Nat.add_mul_div_right _ _ hB,
      Nat.div_eq_of_lt (u 3).2, Nat.div_eq_of_lt (v 3).2, zero_add, zero_add] at this
  have h3eq : (u 3).1 = (v 3).1 := by rw [h2eq] at hrem1; omega
  ext i
  fin_cases i <;> simp [h0eq, h1eq, h2eq, h3eq]

/-- Descending rearrangement of a four-digit string. -/
def sortDescDigits {B : ℕ} (w : DigitString B) : DigitString B :=
  w ∘ Tuple.sortDesc w

/-- Ascending rearrangement of a four-digit string. -/
def sortAscDigits {B : ℕ} (w : DigitString B) : DigitString B :=
  w ∘ Tuple.sort w

lemma sortDescDigits_def {B : ℕ} (w : DigitString B) :
    sortDescDigits w = w ∘ Tuple.sortDesc w := by
  unfold sortDescDigits
  rfl

lemma sortAscDigits_def {B : ℕ} (w : DigitString B) :
    sortAscDigits w = w ∘ Tuple.sort w := by
  unfold sortAscDigits
  rfl

lemma sortDescDigits_antitone {B : ℕ} (w : DigitString B) :
    Antitone (sortDescDigits w) := by
  unfold sortDescDigits
  exact Tuple.antitone_sortDesc w

lemma sortAscDigits_eq_rev {B : ℕ} (w : DigitString B) (i : Fin 4) :
    sortAscDigits w i = sortDescDigits w i.rev := by
  have h := congr_fun (Tuple.comp_sort_comp_rev_eq_comp_sortDesc (f := w)) i.rev
  rw [sortAscDigits_def, sortDescDigits_def]
  simpa [Function.comp_apply, Fin.rev_rev] using h

lemma sortDescDigits_isNonconstant {B : ℕ} (w : NonconstantDigitString B) :
    (sortDescDigits w.1 3).1 < (sortDescDigits w.1 0).1 := by
  have hant : Antitone (sortDescDigits w.1) := sortDescDigits_antitone w.1
  have hle30 : sortDescDigits w.1 3 ≤ sortDescDigits w.1 0 := hant (by decide)
  rcases lt_or_eq_of_le hle30 with hlt | heq
  · exact hlt
  · exfalso
    apply w.2
    have hconst : ∀ i : Fin 4, sortDescDigits w.1 i = sortDescDigits w.1 0 := by
      intro i
      have h1 : sortDescDigits w.1 3 ≤ sortDescDigits w.1 i := hant (Fin.le_last i)
      have h2 : sortDescDigits w.1 i ≤ sortDescDigits w.1 0 := hant (Fin.zero_le i)
      exact le_antisymm h2 (heq.symm ▸ h1)
    intro i j
    have hi := hconst ((Tuple.sortDesc w.1).symm i)
    have hj := hconst ((Tuple.sortDesc w.1).symm j)
    rw [sortDescDigits_def] at hi hj
    simpa [Function.comp_apply] using hi.trans hj.symm

lemma sortDesc_diff_sub_eq {B : ℕ} (w : DigitString B) :
    digitValue B (sortDescDigits w) - digitValue B (sortAscDigits w) =
      ((sortDescDigits w 0).1 - (sortDescDigits w 3).1) * (B ^ 3 - 1) +
        ((sortDescDigits w 1).1 - (sortDescDigits w 2).1) * (B ^ 2 - B) := by
  have hant : Antitone (sortDescDigits w) := sortDescDigits_antitone w
  have h03 : (sortDescDigits w 3).1 ≤ (sortDescDigits w 0).1 := hant (by decide)
  have h12 : (sortDescDigits w 2).1 ≤ (sortDescDigits w 1).1 := hant (by decide)
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (w 0).2
  have hB1 : 1 ≤ B ^ 3 := Nat.one_le_pow 3 B hB
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have hasc0 : sortAscDigits w 0 = sortDescDigits w 3 := sortAscDigits_eq_rev w 0
  have hasc1 : sortAscDigits w 1 = sortDescDigits w 2 := sortAscDigits_eq_rev w 1
  have hasc2 : sortAscDigits w 2 = sortDescDigits w 1 := sortAscDigits_eq_rev w 2
  have hasc3 : sortAscDigits w 3 = sortDescDigits w 0 := sortAscDigits_eq_rev w 3
  rw [digitValue_def, digitValue_def, hasc0, hasc1, hasc2, hasc3]
  have hle : (sortDescDigits w 3).1 * B ^ 3 + (sortDescDigits w 2).1 * B ^ 2 +
      (sortDescDigits w 1).1 * B + (sortDescDigits w 0).1 ≤
      (sortDescDigits w 0).1 * B ^ 3 + (sortDescDigits w 1).1 * B ^ 2 +
      (sortDescDigits w 2).1 * B + (sortDescDigits w 3).1 := by
    have hdiff : 0 ≤ ((sortDescDigits w 0 : ℤ) - (sortDescDigits w 3 : ℤ)) * ((B : ℤ) ^ 3 - 1) +
        ((sortDescDigits w 1 : ℤ) - (sortDescDigits w 2 : ℤ)) * ((B : ℤ) ^ 2 - B) := by
      have h1 : (0 : ℤ) ≤ (sortDescDigits w 0 : ℤ) - (sortDescDigits w 3 : ℤ) := by omega
      have hB1z : (1 : ℤ) ≤ (B : ℤ) ^ 3 := by exact_mod_cast hB1
      have h2 : (0 : ℤ) ≤ (B : ℤ) ^ 3 - 1 := by omega
      have h3 : (0 : ℤ) ≤ (sortDescDigits w 1 : ℤ) - (sortDescDigits w 2 : ℤ) := by omega
      have hB2z : (B : ℤ) ≤ (B : ℤ) ^ 2 := by exact_mod_cast hB2
      have h4 : (0 : ℤ) ≤ (B : ℤ) ^ 2 - B := by omega
      nlinarith
    zify
    linarith
  zify [hle, h03, h12, hB1, hB2]
  ring

/-- Difference-coordinate state space `X_B = {(d₁, d₂) | 1 ≤ d₁ < B, 0 ≤ d₂ ≤ d₁}`. -/
@[ext]
structure DiffPair (B : ℕ) where
  /-- Outer difference `d₁ = a₁ - a₄`. -/
  d₁ : ℕ
  /-- Inner difference `d₂ = a₂ - a₃`. -/
  d₂ : ℕ
  /-- Lower bound `1 ≤ d₁`. -/
  one_le_d₁ : 1 ≤ d₁
  /-- Upper bound `d₁ < B`. -/
  d₁_lt : d₁ < B
  /-- Dominance of outer difference (`d₂ ≤ d₁`). -/
  d₂_le_d₁ : d₂ ≤ d₁
  deriving DecidableEq

lemma DiffPair.d₂_lt {B : ℕ} (p : DiffPair B) : p.d₂ < B :=
  lt_of_le_of_lt p.d₂_le_d₁ p.d₁_lt

lemma DiffPair.base_pos {B : ℕ} (p : DiffPair B) : 0 < B :=
  lt_of_lt_of_le p.one_le_d₁ p.d₁_lt.le

instance instFintypeDiffPair (B : ℕ) : Fintype (DiffPair B) :=
  Fintype.ofEquiv { p : Fin B × Fin B // 1 ≤ p.1.1 ∧ p.2.1 ≤ p.1.1 }
    { toFun := fun p ↦ ⟨p.1.1.1, p.1.2.1, p.2.1, p.1.1.2, p.2.2⟩
      invFun := fun q ↦ ⟨(⟨q.d₁, q.d₁_lt⟩, ⟨q.d₂, q.d₂_lt⟩), ⟨q.one_le_d₁, q.d₂_le_d₁⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }

/-- Difference coordinates `(d₁, d₂) = (a₁ - a₄, a₂ - a₃)` of a nonconstant four-digit string. -/
def diffCoords {B : ℕ} (w : NonconstantDigitString B) : DiffPair B where
  d₁ := (sortDescDigits w.1 0).1 - (sortDescDigits w.1 3).1
  d₂ := (sortDescDigits w.1 1).1 - (sortDescDigits w.1 2).1
  one_le_d₁ := Nat.sub_pos_of_lt (sortDescDigits_isNonconstant w)
  d₁_lt := lt_of_le_of_lt (Nat.sub_le _ _) (sortDescDigits w.1 0).2
  d₂_le_d₁ := by
    have hant := sortDescDigits_antitone w.1
    have h01 : (sortDescDigits w.1 1).1 ≤ (sortDescDigits w.1 0).1 := hant (by decide)
    have h32 : (sortDescDigits w.1 3).1 ≤ (sortDescDigits w.1 2).1 := hant (by decide)
    omega

lemma diffCoords_d₁ {B : ℕ} (w : NonconstantDigitString B) :
    (diffCoords w).d₁ = (sortDescDigits w.1 0).1 - (sortDescDigits w.1 3).1 := by
  unfold diffCoords
  rfl

lemma diffCoords_d₂ {B : ℕ} (w : NonconstantDigitString B) :
    (diffCoords w).d₂ = (sortDescDigits w.1 1).1 - (sortDescDigits w.1 2).1 := by
  unfold diffCoords
  rfl

/-- Unsorted four-digit string produced by base-`B` Kaprekar subtraction from `(d₁, d₂)`. -/
def kaprekarLiftRaw (B : ℕ) (p : DiffPair B) : DigitString B :=
  if 0 < p.d₂ then
    fun i ↦ match i with
    | 0 => ⟨p.d₁, p.d₁_lt⟩
    | 1 => ⟨p.d₂ - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.d₂_lt⟩
    | 2 => ⟨B - p.d₂ - 1, by have := p.d₂_lt; omega⟩
    | 3 => ⟨B - p.d₁, by have := p.one_le_d₁; have := p.d₁_lt; omega⟩
  else
    fun i ↦ match i with
    | 0 => ⟨p.d₁ - 1, by have := p.one_le_d₁; have := p.d₁_lt; omega⟩
    | 1 => ⟨B - 1, by have := p.base_pos; omega⟩
    | 2 => ⟨B - 1, by have := p.base_pos; omega⟩
    | 3 => ⟨B - p.d₁, by have := p.one_le_d₁; have := p.d₁_lt; omega⟩

lemma kaprekarLiftRaw_nonconstant {B : ℕ} (p : DiffPair B) :
    IsNonconstant (kaprekarLiftRaw B p) := by
  intro hconst
  have h01 : (kaprekarLiftRaw B p 0).1 = (kaprekarLiftRaw B p 1).1 :=
    congr_arg Fin.val (hconst 0 1)
  unfold kaprekarLiftRaw at h01
  split_ifs at h01 with hd2
  · dsimp only at h01
    have := p.d₂_le_d₁
    omega
  · dsimp only at h01
    have := p.one_le_d₁
    have := p.d₁_lt
    omega

/-- Lift of a difference pair to a nonconstant four-digit string via Kaprekar subtraction. -/
def kaprekarLift (B : ℕ) (p : DiffPair B) : NonconstantDigitString B :=
  ⟨kaprekarLiftRaw B p, kaprekarLiftRaw_nonconstant p⟩

lemma kaprekarLift_coe_def {B : ℕ} (p : DiffPair B) :
    (kaprekarLift B p).1 = kaprekarLiftRaw B p := by
  unfold kaprekarLift
  rfl

@[simp]
lemma kaprekarLift_pos_digits {B : ℕ} {p : DiffPair B} (hp : 0 < p.d₂) :
    ((kaprekarLift B p).1 0).1 = p.d₁ ∧
      ((kaprekarLift B p).1 1).1 = p.d₂ - 1 ∧
      ((kaprekarLift B p).1 2).1 = B - p.d₂ - 1 ∧
      ((kaprekarLift B p).1 3).1 = B - p.d₁ := by
  rw [kaprekarLift_coe_def]
  unfold kaprekarLiftRaw
  simp [hp]

@[simp]
lemma kaprekarLift_zero_digits {B : ℕ} {p : DiffPair B} (hp : p.d₂ = 0) :
    ((kaprekarLift B p).1 0).1 = p.d₁ - 1 ∧
      ((kaprekarLift B p).1 1).1 = B - 1 ∧
      ((kaprekarLift B p).1 2).1 = B - 1 ∧
      ((kaprekarLift B p).1 3).1 = B - p.d₁ := by
  rw [kaprekarLift_coe_def]
  unfold kaprekarLiftRaw
  simp [hp]

lemma digitValue_kaprekarLift {B : ℕ} (p : DiffPair B) :
    digitValue B (kaprekarLift B p).1 = p.d₁ * (B ^ 3 - 1) + p.d₂ * (B ^ 2 - B) := by
  have hB : 0 < B := p.base_pos
  have hB1 : 1 ≤ B ^ 3 := Nat.one_le_pow 3 B hB
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have hd1 : p.d₁ ≤ B := p.d₁_lt.le
  have hd1_1 : 1 ≤ p.d₁ := p.one_le_d₁
  by_cases hd2 : 0 < p.d₂
  · have hBd2 : 1 ≤ B - p.d₂ := by have := p.d₂_lt; omega
    have hpd2 : p.d₂ ≤ B := p.d₂_lt.le
    obtain ⟨h0, h1, h2, h3⟩ := kaprekarLift_pos_digits hd2
    rw [digitValue_def, h0, h1, h2, h3]
    zify [hd2, hBd2, hpd2, hd1, hB1, hB2]
    ring
  · have hd2_0 : p.d₂ = 0 := by omega
    obtain ⟨h0, h1, h2, h3⟩ := kaprekarLift_zero_digits hd2_0
    rw [digitValue_def, h0, h1, h2, h3, hd2_0, zero_mul, add_zero]
    zify [hd1_1, hd1, hB, hB1]
    ring

private lemma kaprekar_diff_lt {B : ℕ} (w : NonconstantDigitString B) :
    digitValue B (sortDescDigits w.1) - digitValue B (sortAscDigits w.1) < B ^ 4 :=
  lt_of_le_of_lt (Nat.sub_le _ _) (digitValue_lt _)

private lemma kaprekar_diff_eq_lift {B : ℕ} (w : NonconstantDigitString B) :
    digitsOfNat B (digitValue B (sortDescDigits w.1) - digitValue B (sortAscDigits w.1))
        (kaprekar_diff_lt w) =
      (kaprekarLift B (diffCoords w)).1 := by
  apply digitValue_injective B
  rw [digitValue_digitsOfNat, digitValue_kaprekarLift, sortDesc_diff_sub_eq]
  unfold diffCoords
  rfl

private lemma kaprekar_diff_nonconstant {B : ℕ} (w : NonconstantDigitString B) :
    IsNonconstant (digitsOfNat B
      (digitValue B (sortDescDigits w.1) - digitValue B (sortAscDigits w.1))
      (kaprekar_diff_lt w)) := by
  rw [kaprekar_diff_eq_lift]
  exact (kaprekarLift B (diffCoords w)).2

/-- The digit-level four-digit Kaprekar map on nonconstant base-`B` strings. -/
def kaprekarDigitStep (B : ℕ) (w : NonconstantDigitString B) : NonconstantDigitString B :=
  ⟨digitsOfNat B
    (digitValue B (sortDescDigits w.1) - digitValue B (sortAscDigits w.1))
    (kaprekar_diff_lt w),
   kaprekar_diff_nonconstant w⟩

lemma kaprekarDigitStep_eq_kaprekarLift {B : ℕ} (w : NonconstantDigitString B) :
    kaprekarDigitStep B w = kaprekarLift B (diffCoords w) := by
  unfold kaprekarDigitStep
  exact Subtype.ext (kaprekar_diff_eq_lift w)

/-- The induced four-digit Kaprekar map `K_B : X_B → X_B` on difference coordinates. -/
def kaprekarMap (B : ℕ) (p : DiffPair B) : DiffPair B :=
  diffCoords (kaprekarLift B p)

lemma kaprekarMap_def (B : ℕ) (p : DiffPair B) :
    kaprekarMap B p = diffCoords (kaprekarLift B p) := by
  unfold kaprekarMap
  rfl

lemma diffCoords_semiconj (B : ℕ) :
    Function.Semiconj (diffCoords (B := B)) (kaprekarDigitStep B) (kaprekarMap B) := by
  intro w
  rw [kaprekarDigitStep_eq_kaprekarLift, kaprekarMap_def]

lemma diffCoords_iterate_semiconj (B k : ℕ) (w : NonconstantDigitString B) :
    diffCoords ((kaprekarDigitStep B)^[k] w) = (kaprekarMap B)^[k] (diffCoords w) :=
  (diffCoords_semiconj B).iterate_right k w

lemma kaprekarDigitStep_iterate_succ {B : ℕ} (k : ℕ) (w : NonconstantDigitString B) :
    (kaprekarDigitStep B)^[k + 1] w = kaprekarLift B ((kaprekarMap B)^[k] (diffCoords w)) := by
  induction k generalizing w with
  | zero => simp [kaprekarDigitStep_eq_kaprekarLift]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, kaprekarDigitStep_eq_kaprekarLift,
      ← kaprekarMap_def, ← Function.iterate_succ_apply' (kaprekarMap B) k (diffCoords w)]

/-- Computing `diffCoords` of any nonconstant digit string from an explicit descending sorting
permutation `σ`. -/
lemma diffCoords_of_perm {B : ℕ} {w : NonconstantDigitString B} (σ : Equiv.Perm (Fin 4))
    (hanti : Antitone (w.1 ∘ σ)) :
    (diffCoords w).d₁ = (w.1 (σ 0)).1 - (w.1 (σ 3)).1 ∧
      (diffCoords w).d₂ = (w.1 (σ 1)).1 - (w.1 (σ 2)).1 := by
  have huniq : w.1 ∘ σ = sortDescDigits w.1 :=
    Tuple.unique_antitone hanti (sortDescDigits_antitone w.1)
  have h0 : sortDescDigits w.1 0 = w.1 (σ 0) := congr_fun huniq.symm 0
  have h1 : sortDescDigits w.1 1 = w.1 (σ 1) := congr_fun huniq.symm 1
  have h2 : sortDescDigits w.1 2 = w.1 (σ 2) := congr_fun huniq.symm 2
  have h3 : sortDescDigits w.1 3 = w.1 (σ 3) := congr_fun huniq.symm 3
  unfold diffCoords
  simp [h0, h1, h2, h3]

/-- Computing `kaprekarMap B p` from any descending ordering of the four lifted digits of `p`. -/
lemma kaprekarMap_of_perm {B : ℕ} {p : DiffPair B} (σ : Equiv.Perm (Fin 4))
    (hanti : Antitone ((kaprekarLift B p).1 ∘ σ)) :
    (kaprekarMap B p).d₁ = ((kaprekarLift B p).1 (σ 0)).1 - ((kaprekarLift B p).1 (σ 3)).1 ∧
      (kaprekarMap B p).d₂ = ((kaprekarLift B p).1 (σ 1)).1 - ((kaprekarLift B p).1 (σ 2)).1 := by
  rw [kaprekarMap_def]
  exact diffCoords_of_perm σ hanti

/-- Explicit formula for `K_B(d₁, 0)` in terms of `u = d₁ - 1` and `v = B - d₁`. -/
lemma kaprekarMap_d2_zero {B : ℕ} (p : DiffPair B) (hp : p.d₂ = 0) :
    let u := p.d₁ - 1
    let v := B - p.d₁
    (kaprekarMap B p).d₁ = B - 1 - min u v ∧
      (kaprekarMap B p).d₂ = B - 1 - max u v := by
  intro u v
  have hB : 0 < B := p.base_pos
  have hu : u ≤ B - 1 := by have := p.d₁_lt; omega
  have hv : v ≤ B - 1 := by have := p.one_le_d₁; omega
  obtain ⟨h0, h1, h2, h3⟩ := kaprekarLift_zero_digits hp
  rcases le_total u v with huv | hvu
  · let σ : Equiv.Perm (Fin 4) :=
      { toFun := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0
        invFun := fun i ↦ match i with | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2
        left_inv := by decide
        right_inv := by decide }
    have hanti : Antitone ((kaprekarLift B p).1 ∘ σ) := by
      intro i j hij
      change ((kaprekarLift B p).1 (σ j)).1 ≤ ((kaprekarLift B p).1 (σ i)).1
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | (simp only [σ, Equiv.coe_fn_mk, h0, h1, h2, h3]; change _ at huv; omega)
    have hres := kaprekarMap_of_perm σ hanti
    simp only [σ, Equiv.coe_fn_mk] at hres
    rw [h0, h1, h2, h3] at hres
    rw [min_eq_left huv, max_eq_right huv]
    exact hres
  · let σ : Equiv.Perm (Fin 4) :=
      { toFun := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3
        invFun := fun i ↦ match i with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3
        left_inv := by decide
        right_inv := by decide }
    have hanti : Antitone ((kaprekarLift B p).1 ∘ σ) := by
      intro i j hij
      change ((kaprekarLift B p).1 (σ j)).1 ≤ ((kaprekarLift B p).1 (σ i)).1
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | (simp only [σ, Equiv.coe_fn_mk, h0, h1, h2, h3]; change _ at hvu; omega)
    have hres := kaprekarMap_of_perm σ hanti
    simp only [σ, Equiv.coe_fn_mk] at hres
    rw [h0, h1, h2, h3] at hres
    rw [min_eq_right hvu, max_eq_left hvu]
    exact hres

lemma diffCoords_kaprekarLift {B : ℕ} (p : DiffPair B) :
    diffCoords (kaprekarLift B p) = kaprekarMap B p :=
  (kaprekarMap_def B p).symm

lemma periodicPts_lift_mem {B : ℕ} {q : DiffPair B}
    (hq : q ∈ Function.periodicPts (kaprekarMap B)) :
    kaprekarLift B ((kaprekarMap B)^[Function.minimalPeriod (kaprekarMap B) q - 1] q) ∈
      Function.periodicPts (kaprekarDigitStep B) := by
  rcases hq with ⟨k, hkpos, hper⟩
  set m := Function.minimalPeriod (kaprekarMap B) q
  have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts ⟨k, hkpos, hper⟩
  have hm_per : (kaprekarMap B)^[m] q = q :=
    Function.isPeriodicPt_minimalPeriod (kaprekarMap B) q
  have hm_prev : kaprekarMap B ((kaprekarMap B)^[m - 1] q) = q := by
    rw [← Function.iterate_succ_apply' (kaprekarMap B) (m - 1) q, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hm_pos]
    exact hm_per
  set w := kaprekarLift B ((kaprekarMap B)^[m - 1] q)
  refine ⟨m, hm_pos, ?_⟩
  have hw_diff : diffCoords w = q := by
    dsimp [w]
    rw [diffCoords_kaprekarLift, hm_prev]
  calc
    (kaprekarDigitStep B)^[m] w
        = (kaprekarDigitStep B)^[(m - 1) + 1] w := by rw [Nat.sub_add_cancel hm_pos]
    _ = kaprekarLift B ((kaprekarMap B)^[m - 1] (diffCoords w)) :=
      kaprekarDigitStep_iterate_succ (m - 1) w
    _ = kaprekarLift B ((kaprekarMap B)^[m - 1] q) := by rw [hw_diff]
    _ = w := rfl

lemma mem_periodicPts_apply {α : Type*} {f : α → α} {x : α}
    (hx : x ∈ Function.periodicPts f) : f x ∈ Function.periodicPts f := by
  rcases hx with ⟨n, hn, hper⟩
  exact ⟨n, hn, hper.apply⟩

/-- Cycle-preserving bijection between periodic four-digit strings under `kaprekarDigitStep`
and periodic difference pairs under `kaprekarMap`. -/
noncomputable def periodicPtsEquiv (B : ℕ) :
    Function.periodicPts (kaprekarDigitStep B) ≃ Function.periodicPts (kaprekarMap B) where
  toFun w := ⟨diffCoords w.1,
    (diffCoords_semiconj B).mapsTo_periodicPts w.2⟩
  invFun q :=
    ⟨kaprekarLift B ((kaprekarMap B)^[Function.minimalPeriod (kaprekarMap B) q.1 - 1] q.1),
      periodicPts_lift_mem q.2⟩
  left_inv w := by
    ext1
    rcases w with ⟨w, hw⟩
    rcases hw with ⟨k, hkpos, hk⟩
    set q := diffCoords w
    have hq_mem : q ∈ Function.periodicPts (kaprekarMap B) :=
      (diffCoords_semiconj B).mapsTo_periodicPts ⟨k, hkpos, hk⟩
    set m := Function.minimalPeriod (kaprekarMap B) q
    have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hq_mem
    have hq_per : (kaprekarMap B)^[m] q = q := Function.isPeriodicPt_minimalPeriod _ q
    have hq_prev : kaprekarMap B ((kaprekarMap B)^[m - 1] q) = q := by
      rw [← Function.iterate_succ_apply' (kaprekarMap B) (m - 1) q, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hm_pos]
      exact hq_per
    let w' := kaprekarLift B ((kaprekarMap B)^[m - 1] q)
    have hw'_mem : w' ∈ Function.periodicPts (kaprekarDigitStep B) := periodicPts_lift_mem hq_mem
    have hstep_eq : kaprekarDigitStep B w' = kaprekarDigitStep B w := by
      rw [kaprekarDigitStep_eq_kaprekarLift w', kaprekarDigitStep_eq_kaprekarLift w]
      have : diffCoords w' = q := by dsimp [w']; rw [diffCoords_kaprekarLift, hq_prev]
      rw [this]
    rcases hw'_mem with ⟨k', hk'pos, hk'⟩
    exact Function.IsPeriodicPt.eq_of_apply_eq hk' hk hk'pos hkpos hstep_eq
  right_inv q := by
    ext1
    rcases q with ⟨q, hq⟩
    set m := Function.minimalPeriod (kaprekarMap B) q
    have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hq
    have hq_per : (kaprekarMap B)^[m] q = q := Function.isPeriodicPt_minimalPeriod _ q
    have hq_prev : kaprekarMap B ((kaprekarMap B)^[m - 1] q) = q := by
      rw [← Function.iterate_succ_apply' (kaprekarMap B) (m - 1) q, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hm_pos]
      exact hq_per
    simpa [diffCoords_kaprekarLift] using hq_prev

@[simp]
lemma periodicPtsEquiv_apply (B : ℕ) (w : Function.periodicPts (kaprekarDigitStep B)) :
    (periodicPtsEquiv B w).1 = diffCoords w.1 := by
  unfold periodicPtsEquiv
  rfl

/-- `periodicPtsEquiv` intertwines `kaprekarDigitStep` on periodic digit strings with
`kaprekarMap` on periodic difference pairs. -/
lemma periodicPtsEquiv_semiconj (B : ℕ) :
    Function.Semiconj (periodicPtsEquiv B)
      (fun w ↦ ⟨kaprekarDigitStep B w.1, mem_periodicPts_apply w.2⟩)
      (fun q ↦ ⟨kaprekarMap B q.1, mem_periodicPts_apply q.2⟩) := by
  intro w
  ext1
  rw [periodicPtsEquiv_apply]
  dsimp only
  rw [periodicPtsEquiv_apply]
  exact diffCoords_semiconj B w.1

lemma minimalPeriod_diffCoords_eq {B : ℕ}
    {w : NonconstantDigitString B} (hw : w ∈ Function.periodicPts (kaprekarDigitStep B)) :
    Function.minimalPeriod (kaprekarMap B) (diffCoords w) =
      Function.minimalPeriod (kaprekarDigitStep B) w := by
  apply le_antisymm
  · have hper : Function.IsPeriodicPt (kaprekarDigitStep B)
        (Function.minimalPeriod (kaprekarDigitStep B) w) w :=
      Function.isPeriodicPt_minimalPeriod _ _
    have hpos : 0 < Function.minimalPeriod (kaprekarDigitStep B) w :=
      Function.minimalPeriod_pos_of_mem_periodicPts hw
    exact (hper.map (diffCoords_semiconj B)).minimalPeriod_le hpos
  · have hq : diffCoords w ∈ Function.periodicPts (kaprekarMap B) :=
      (diffCoords_semiconj B).mapsTo_periodicPts hw
    set m := Function.minimalPeriod (kaprekarMap B) (diffCoords w)
    have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hq
    have hm_per : Function.IsPeriodicPt (kaprekarMap B) m (diffCoords w) :=
      Function.isPeriodicPt_minimalPeriod _ _
    have hm_digit : Function.IsPeriodicPt (kaprekarDigitStep B) m w := by
      have h1 : (kaprekarDigitStep B)^[m] (kaprekarDigitStep B w) = kaprekarDigitStep B w := by
        rw [← Function.iterate_succ_apply (kaprekarDigitStep B) m w,
          kaprekarDigitStep_iterate_succ, hm_per, ← kaprekarDigitStep_eq_kaprekarLift]
      rcases hw with ⟨k, hkpos, hk⟩
      have hm_it : (kaprekarDigitStep B) ((kaprekarDigitStep B)^[m] w) =
          kaprekarDigitStep B w := by
        rw [← Function.iterate_succ_apply' (kaprekarDigitStep B) m w,
          Function.iterate_succ_apply (kaprekarDigitStep B) m w]
        exact h1
      have hper_it :
          Function.IsPeriodicPt (kaprekarDigitStep B) k ((kaprekarDigitStep B)^[m] w) :=
        hk.apply_iterate m
      exact Function.IsPeriodicPt.eq_of_apply_eq hper_it hk hkpos hkpos hm_it
    exact hm_digit.minimalPeriod_le hm_pos

end

end Papers.arxiv_2606_20439
