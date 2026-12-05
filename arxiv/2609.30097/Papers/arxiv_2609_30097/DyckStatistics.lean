module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril, José L. Ramírez, Samuel
   Ramírez, "Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections",
   arXiv:2609.30097, https://arxiv.org/abs/2609.30097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30097.DyckPolyominoBijection
import Mathlib.Tactic.LinearCombination

/-!
# Closed-Form Dyck-Path Counts and Potential-Level Statistics

This module formalizes the closed-form Dyck-path enumeration formulas and potential-level
statistics used in Section 4 of Jean-Luc Baril, José L. Ramírez, and Samuel Ramírez,
*Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections* (`arXiv:2609.30097`),
under standard Lean axioms. The generating-function proof of Kirkpatrick–Onyeze Theorem 4.1.4,
Deutsch Eq. (6.20), and the Narayana, return-count, and Motzkin marginal identities follow in
`Papers.arxiv_2609_30097.DyckMotzkin`.

## Main declarations
- `Papers.arxiv_2609_30097.intBinom`, `Papers.arxiv_2609_30097.dyckJointR`,
  `Papers.arxiv_2609_30097.dyckReturnB`, `Papers.arxiv_2609_30097.dyckRefinedR`,
  `Papers.arxiv_2609_30097.dyckRefinedR_self`: signed binomial convention and closed-form
  formulas $R(\ell, k, j)$, $B(\ell, j)$, and $R(\ell, k, j, e)$ with exact divisibility and
  boundary evaluations.
- `Papers.arxiv_2609_30097.dyckWordRec`, `Papers.arxiv_2609_30097.dyckPot`,
  `Papers.arxiv_2609_30097.dyckPot_eq_lv_replicate`,
  `Papers.arxiv_2609_30097.dyckPot_eq_card_zeroFactors`,
  `Papers.arxiv_2609_30097.dyckPotIdxSet`,
  `Papers.arxiv_2609_30097.mem_dyckPotIdxSet_bounds`,
  `Papers.arxiv_2609_30097.card_dyckPotIdxSet`,
  `Papers.arxiv_2609_30097.lv_eq_card_filter_dyckPotIdxSet`: first-return induction,
  potential-level statistic, and up-step index set characterizing `LabeledDyckPath.lv`.

## Source correspondence
- `main-2.tex`:
  - Section 4.1 (`lines 1855–1891`): `dyckJointR`, `dyckReturnB`.
  - Section 4.2 (`lines 2016–2046`): `dyckPot`, `dyckPotIdxSet`, `intBinom`, `dyckRefinedR`,
    `dyckRefinedR_self`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30097

section ClosedFormFormulas

/-- Signed-convention binomial coefficient: equals `1` if `n = -1 ∧ k = -1`,
`(n.toNat.choose k.toNat : ℤ)` if `0 ≤ n ∧ 0 ≤ k ∧ k ≤ n`, and `0` otherwise. -/
def intBinom (n k : ℤ) : ℤ :=
  if n = -1 ∧ k = -1 then 1
  else if 0 ≤ n ∧ 0 ≤ k ∧ k ≤ n then (n.toNat.choose k.toNat : ℤ)
  else 0

/-- Definitional unfolding of `intBinom`. -/
lemma intBinom_def (n k : ℤ) :
    intBinom n k =
      if n = -1 ∧ k = -1 then 1
      else if 0 ≤ n ∧ 0 ≤ k ∧ k ≤ n then (n.toNat.choose k.toNat : ℤ)
      else 0 := rfl

/-- Evaluation `intBinom (-1) (-1) = 1`. -/
@[simp, grind =] lemma intBinom_neg_one_neg_one : intBinom (-1) (-1) = 1 := rfl

/-- On natural-number inputs, `intBinom` agrees with `Nat.choose`. -/
@[simp, grind =] lemma intBinom_natCast (a b : ℕ) :
    intBinom (a : ℤ) (b : ℤ) = (a.choose b : ℤ) := by
  rw [intBinom_def, ite_eq_right_iff.mpr (by omega)]
  split_ifs with h
  · simp
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- `intBinom n k = 0` whenever `n < k`. -/
lemma intBinom_eq_zero_of_lt {n k : ℤ} (h : n < k) : intBinom n k = 0 := by
  rw [intBinom_def]
  have h1 : ¬ (n = -1 ∧ k = -1) := by omega
  have h2 : ¬ (0 ≤ n ∧ 0 ≤ k ∧ k ≤ n) := by omega
  simp [h1, h2]

/-- `intBinom (-1) k = if k = -1 then 1 else 0`. -/
lemma intBinom_neg_one_left (k : ℤ) : intBinom (-1) k = if k = -1 then 1 else 0 := by
  rw [intBinom_def]; split_ifs <;> omega

/-- `intBinom n (-1) = if n = -1 then 1 else 0`. -/
lemma intBinom_neg_one_right (n : ℤ) : intBinom n (-1) = if n = -1 then 1 else 0 := by
  rw [intBinom_def]; split_ifs <;> omega

/-- Every value of `intBinom` is nonnegative. -/
lemma intBinom_nonneg (n k : ℤ) : 0 ≤ intBinom n k := by
  rw [intBinom_def]; split_ifs <;> positivity

private lemma succ_mul_choose_sub_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    b * a.choose b = a * (a - 1).choose (b - 1) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  simpa [mul_comm] using (Nat.add_one_mul_choose_eq a' b').symm

private lemma sub_mul_choose_eq {a b : ℕ} (hb : b < a) :
    (a - b) * a.choose b = a * (a - 1).choose b := by
  have h := succ_mul_choose_sub_one (show 1 ≤ a by omega) (show 1 ≤ a - b by omega)
  rw [Nat.choose_symm hb.le, show a - b - 1 = a - 1 - b by omega,
    Nat.choose_symm (by omega : b ≤ a - 1)] at h
  exact h

/-- Joint peak-return count $R(\ell, k, j)$: for $1 \le j \le k \le \ell$ with $j < \ell$,
equals $(j / \ell) \binom{\ell}{k} \binom{\ell - j - 1}{k - j}$; for $1 \le \ell$ and
$k = j = \ell$, equals $1$; and $0$ otherwise. -/
def dyckJointR (ℓ k j : ℕ) : ℕ :=
  if 1 ≤ j ∧ j ≤ k ∧ k ≤ ℓ ∧ j < ℓ then
    j * ℓ.choose k * (ℓ - j - 1).choose (k - j) / ℓ
  else if 1 ≤ ℓ ∧ k = ℓ ∧ j = ℓ then 1
  else 0

/-- Definitional unfolding of `dyckJointR`. -/
lemma dyckJointR_def (ℓ k j : ℕ) :
    dyckJointR ℓ k j =
      if 1 ≤ j ∧ j ≤ k ∧ k ≤ ℓ ∧ j < ℓ then
        j * ℓ.choose k * (ℓ - j - 1).choose (k - j) / ℓ
      else if 1 ≤ ℓ ∧ k = ℓ ∧ j = ℓ then 1
      else 0 := rfl

/-- Boundary evaluation $R(\ell, \ell, \ell) = 1$ for $1 \le \ell$. -/
@[simp] lemma dyckJointR_self {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : dyckJointR ℓ ℓ ℓ = 1 := by
  rw [dyckJointR_def]; split_ifs <;> omega

/-- `dyckJointR ℓ k 0 = 0`. -/
@[simp] lemma dyckJointR_eq_zero_of_zero {ℓ k : ℕ} : dyckJointR ℓ k 0 = 0 := by
  rw [dyckJointR_def]; split_ifs <;> omega

/-- `dyckJointR ℓ k j = 0` when `k < j`. -/
lemma dyckJointR_eq_zero_of_lt_left {ℓ k j : ℕ} (h : k < j) : dyckJointR ℓ k j = 0 := by
  rw [dyckJointR_def]; split_ifs <;> omega

/-- `dyckJointR ℓ k j = 0` when `ℓ < k`. -/
lemma dyckJointR_eq_zero_of_lt_right {ℓ k j : ℕ} (h : ℓ < k) : dyckJointR ℓ k j = 0 := by
  rw [dyckJointR_def]; split_ifs <;> omega

/-- `dyckJointR 0 k j = 0`. -/
@[simp] lemma dyckJointR_zero_left (k j : ℕ) : dyckJointR 0 k j = 0 := by
  rw [dyckJointR_def]; split_ifs <;> omega

private lemma int_mul_dyckJointR_eq {ℓ k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hkℓ : k < ℓ) :
    (j : ℤ) * (ℓ.choose k : ℤ) * ((ℓ - j - 1).choose (k - j) : ℤ) =
      (ℓ : ℤ) * (((ℓ - 1).choose (k - 1) : ℤ) * ((ℓ - j - 1).choose (k - j) : ℤ) -
        if k = j then 0
        else ((ℓ - 1).choose k : ℤ) * ((ℓ - j - 1).choose (k - j - 1) : ℤ)) := by
  have h1 : (k : ℤ) * (ℓ.choose k : ℤ) = (ℓ : ℤ) * ((ℓ - 1).choose (k - 1) : ℤ) := by
    exact_mod_cast succ_mul_choose_sub_one (by omega) (by omega)
  by_cases hkj : k = j
  · rw [hkj, ite_eq_left rfl, sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
      mul_one]
    rw [hkj] at h1; simpa using h1
  · rw [ite_eq_right hkj]
    have h2 : ((ℓ - k : ℕ) : ℤ) * (ℓ.choose k : ℤ) = (ℓ : ℤ) * ((ℓ - 1).choose k : ℤ) := by
      exact_mod_cast sub_mul_choose_eq hkℓ
    have h3 : ((k - j : ℕ) : ℤ) * ((ℓ - j - 1).choose (k - j) : ℤ) =
        ((ℓ - k : ℕ) : ℤ) * ((ℓ - j - 1).choose (k - j - 1) : ℤ) := by
      have hsucc := succ_mul_choose_sub_one (a := ℓ - j - 1) (b := k - j) (by omega) (by omega)
      have hsymm := sub_mul_choose_eq (a := ℓ - j - 1) (b := k - j - 1) (by omega)
      rw [show (ℓ - j - 1) - (k - j - 1) = ℓ - k by omega] at hsymm
      exact_mod_cast hsucc.trans hsymm.symm
    have hj_eq : (j : ℤ) = (k : ℤ) - ((k - j : ℕ) : ℤ) := by omega
    rw [hj_eq]
    linear_combination ((ℓ - j - 1).choose (k - j) : ℤ) * h1 -
      (ℓ.choose k : ℤ) * h3 - ((ℓ - j - 1).choose (k - j - 1) : ℤ) * h2

/-- Exact divisibility of the numerator of `dyckJointR ℓ k j` by `ℓ`. -/
lemma dvd_mul_dyckJointR {ℓ k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (hjℓ : j < ℓ) :
    ℓ ∣ j * ℓ.choose k * (ℓ - j - 1).choose (k - j) := by
  by_cases hkl : k = ℓ
  · rw [hkl, Nat.choose_self, mul_one,
      Nat.choose_eq_zero_of_lt (n := ℓ - j - 1) (by omega), mul_zero]
    exact dvd_zero _
  · have hklt : k < ℓ := lt_of_le_of_ne hkℓ hkl
    refine Int.natCast_dvd_natCast.mp ⟨((ℓ - 1).choose (k - 1) : ℤ) *
        ((ℓ - j - 1).choose (k - j) : ℤ) -
      if k = j then 0 else ((ℓ - 1).choose k : ℤ) * ((ℓ - j - 1).choose (k - j - 1) : ℤ), ?_⟩
    exact_mod_cast int_mul_dyckJointR_eq hj hjk hklt

/-- Division-free characterization `ℓ * dyckJointR ℓ k j` for `1 ≤ j ≤ k ≤ ℓ` with `j < ℓ`. -/
lemma mul_dyckJointR {ℓ k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (hjℓ : j < ℓ) :
    ℓ * dyckJointR ℓ k j = j * ℓ.choose k * (ℓ - j - 1).choose (k - j) := by
  rw [dyckJointR_def, ite_eq_left ⟨hj, hjk, hkℓ, hjℓ⟩]
  exact Nat.mul_div_cancel' (dvd_mul_dyckJointR hj hjk hkℓ hjℓ)

/-- Integer difference-of-products formula for `dyckJointR ℓ k j` when `1 ≤ j ≤ k < ℓ`. -/
lemma intCast_dyckJointR_eq_sub {ℓ k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hkℓ : k < ℓ) :
    (dyckJointR ℓ k j : ℤ) =
      ((ℓ - 1).choose (k - 1) : ℤ) * ((ℓ - j - 1).choose (k - j) : ℤ) -
        if k = j then 0 else ((ℓ - 1).choose k : ℤ) * ((ℓ - j - 1).choose (k - j - 1) : ℤ) := by
  have hmul : (ℓ : ℤ) * (dyckJointR ℓ k j : ℤ) =
      (ℓ : ℤ) * (((ℓ - 1).choose (k - 1) : ℤ) * ((ℓ - j - 1).choose (k - j) : ℤ) -
        if k = j then 0
        else ((ℓ - 1).choose k : ℤ) * ((ℓ - j - 1).choose (k - j - 1) : ℤ)) := by
    rw [← int_mul_dyckJointR_eq hj hjk hkℓ]
    exact_mod_cast mul_dyckJointR hj hjk hkℓ.le (by omega)
  exact mul_left_cancel₀ (by omega : (ℓ : ℤ) ≠ 0) hmul

/-- Return-count formula $B(\ell, j) = \frac{j}{2\ell - j} \binom{2\ell - j}{\ell}$, with
$B(0, 0) = 1$ and $0$ outside $1 \le j \le \ell$. -/
def dyckReturnB (ℓ j : ℕ) : ℕ :=
  if ℓ = 0 ∧ j = 0 then 1
  else if 1 ≤ j ∧ j ≤ ℓ then j * (2 * ℓ - j).choose ℓ / (2 * ℓ - j)
  else 0

/-- Definitional unfolding of `dyckReturnB`. -/
lemma dyckReturnB_def (ℓ j : ℕ) :
    dyckReturnB ℓ j =
      if ℓ = 0 ∧ j = 0 then 1
      else if 1 ≤ j ∧ j ≤ ℓ then j * (2 * ℓ - j).choose ℓ / (2 * ℓ - j)
      else 0 := rfl

/-- Evaluation `dyckReturnB 0 0 = 1`. -/
@[simp, grind =] lemma dyckReturnB_zero_zero : dyckReturnB 0 0 = 1 := rfl

/-- `dyckReturnB ℓ 0 = 0` for `ℓ ≥ 1`. -/
lemma dyckReturnB_eq_zero_of_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : dyckReturnB ℓ 0 = 0 := by
  rw [dyckReturnB_def]; split_ifs <;> omega

/-- `dyckReturnB ℓ j = 0` when `ℓ < j`. -/
lemma dyckReturnB_eq_zero_of_lt {ℓ j : ℕ} (h : ℓ < j) : dyckReturnB ℓ j = 0 := by
  rw [dyckReturnB_def]; split_ifs <;> omega

/-- Exact divisibility of the numerator of `dyckReturnB ℓ j` by `2 * ℓ - j`. -/
lemma dvd_mul_dyckReturnB {ℓ j : ℕ} (hj : 1 ≤ j) (hjℓ : j ≤ ℓ) :
    (2 * ℓ - j) ∣ j * (2 * ℓ - j).choose ℓ := by
  have h1 : ℓ * (2 * ℓ - j).choose ℓ = (2 * ℓ - j) * (2 * ℓ - j - 1).choose (ℓ - 1) :=
    succ_mul_choose_sub_one (by omega) (by omega)
  have h2 : ((ℓ - j : ℕ) : ℤ) * ((2 * ℓ - j).choose ℓ : ℤ) =
      ((2 * ℓ - j : ℕ) : ℤ) * ((2 * ℓ - j - 1).choose ℓ : ℤ) := by
    by_cases hjl : j = ℓ
    · rw [hjl, Nat.sub_self, show 2 * ℓ - ℓ - 1 = ℓ - 1 by omega,
        Nat.choose_eq_zero_of_lt (n := ℓ - 1) (k := ℓ) (by omega)]
      simp
    · have hsub := sub_mul_choose_eq (a := 2 * ℓ - j) (b := ℓ) (by omega)
      rw [show 2 * ℓ - j - ℓ = ℓ - j by omega] at hsub; exact_mod_cast hsub
  have hz : ((j * (2 * ℓ - j).choose ℓ : ℕ) : ℤ) = ((2 * ℓ - j : ℕ) : ℤ) *
      (((2 * ℓ - j - 1).choose (ℓ - 1) : ℤ) - ((2 * ℓ - j - 1).choose ℓ : ℤ)) := by
    have h1z : (ℓ : ℤ) * ((2 * ℓ - j).choose ℓ : ℤ) =
        ((2 * ℓ - j : ℕ) : ℤ) * ((2 * ℓ - j - 1).choose (ℓ - 1) : ℤ) := by exact_mod_cast h1
    have hj_eq : (j : ℤ) = (ℓ : ℤ) - ((ℓ - j : ℕ) : ℤ) := by omega
    rw [Nat.cast_mul, hj_eq]; linear_combination h1z - h2
  exact Int.natCast_dvd_natCast.mp ⟨_, hz⟩

/-- Division-free characterization `(2 * ℓ - j) * dyckReturnB ℓ j = j * C(2 * ℓ - j, ℓ)`
for `1 ≤ j ≤ ℓ`. -/
lemma mul_dyckReturnB {ℓ j : ℕ} (hj : 1 ≤ j) (hjℓ : j ≤ ℓ) :
    (2 * ℓ - j) * dyckReturnB ℓ j = j * (2 * ℓ - j).choose ℓ := by
  rw [dyckReturnB_def, ite_eq_right_iff.mpr (by omega), ite_eq_left ⟨hj, hjℓ⟩]
  exact Nat.mul_div_cancel' (dvd_mul_dyckReturnB hj hjℓ)

/-- Shifted relation `ℓ * dyckReturnB ℓ j = j * C(2 * ℓ - j - 1, ℓ - 1)` for `1 ≤ j ≤ ℓ`. -/
lemma mul_dyckReturnB_left {ℓ j : ℕ} (hj : 1 ≤ j) (hjℓ : j ≤ ℓ) :
    ℓ * dyckReturnB ℓ j = j * (2 * ℓ - j - 1).choose (ℓ - 1) := by
  have h1 : ℓ * (2 * ℓ - j).choose ℓ = (2 * ℓ - j) * (2 * ℓ - j - 1).choose (ℓ - 1) :=
    succ_mul_choose_sub_one (by omega) (by omega)
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * ℓ - j)
  calc (2 * ℓ - j) * (ℓ * dyckReturnB ℓ j)
      = ℓ * ((2 * ℓ - j) * dyckReturnB ℓ j) := by ring
    _ = j * (ℓ * (2 * ℓ - j).choose ℓ) := by rw [mul_dyckReturnB hj hjℓ]; ring
    _ = (2 * ℓ - j) * (j * (2 * ℓ - j - 1).choose (ℓ - 1)) := by rw [h1]; ring

/-- Boundary evaluation $B(\ell, \ell) = 1$ for $1 \le \ell$. -/
@[simp] lemma dyckReturnB_self {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : dyckReturnB ℓ ℓ = 1 := by
  have h := mul_dyckReturnB hℓ le_rfl
  rw [show 2 * ℓ - ℓ = ℓ by omega, Nat.choose_self, mul_one] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < ℓ) (by simpa using h)

/-- Refined Dyck-path count $R(\ell, k, j, e)$: number of Dyck paths of semilength `ℓ` with `k`
peaks, `j` returns, and `e` potential levels. -/
def dyckRefinedR (ℓ k j e : ℕ) : ℕ :=
  if 1 ≤ j ∧ j ≤ k ∧ k ≤ ℓ then
    ((j : ℤ) * (ℓ.choose k : ℤ) * ((ℓ - k).choose e : ℤ) *
      intBinom ((k : ℤ) - (j : ℤ) - 1) ((ℓ : ℤ) - (k : ℤ) - (e : ℤ) - 1) / (ℓ : ℤ)).toNat
  else 0

/-- Definitional unfolding of `dyckRefinedR`. -/
lemma dyckRefinedR_def (ℓ k j e : ℕ) :
    dyckRefinedR ℓ k j e =
      if 1 ≤ j ∧ j ≤ k ∧ k ≤ ℓ then
        ((j : ℤ) * (ℓ.choose k : ℤ) * ((ℓ - k).choose e : ℤ) *
          intBinom ((k : ℤ) - (j : ℤ) - 1) ((ℓ : ℤ) - (k : ℤ) - (e : ℤ) - 1) / (ℓ : ℤ)).toNat
      else 0 := rfl

/-- Exact integer divisibility of the numerator of `dyckRefinedR ℓ k j e` by `ℓ`. -/
lemma dvd_mul_dyckRefinedR {ℓ k j e : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hkℓ : k ≤ ℓ) :
    (ℓ : ℤ) ∣ (j : ℤ) * (ℓ.choose k : ℤ) * ((ℓ - k).choose e : ℤ) *
      intBinom ((k : ℤ) - (j : ℤ) - 1) ((ℓ : ℤ) - (k : ℤ) - (e : ℤ) - 1) := by
  by_cases he : ℓ - k < e
  · rw [Nat.choose_eq_zero_of_lt he, Nat.cast_zero, mul_zero, zero_mul]; exact dvd_zero _
  · by_cases he_eq : e = ℓ - k
    · rw [he_eq, show (ℓ : ℤ) - (k : ℤ) - ((ℓ - k : ℕ) : ℤ) - 1 = -1 by omega,
        intBinom_neg_one_right]
      by_cases hkj : k = j
      · have h1 : (j : ℤ) * (ℓ.choose j : ℤ) = (ℓ : ℤ) * ((ℓ - 1).choose (j - 1) : ℤ) := by
          exact_mod_cast succ_mul_choose_sub_one (by omega) hj
        rw [hkj, show (j : ℤ) - (j : ℤ) - 1 = -1 by omega, ite_eq_left rfl, mul_one]
        exact ⟨((ℓ - j).choose (ℓ - j) : ℤ) * ((ℓ - 1).choose (j - 1) : ℤ), by
          linear_combination ((ℓ - j).choose (ℓ - j) : ℤ) * h1⟩
      · rw [ite_eq_right (by omega : ¬ ((k : ℤ) - (j : ℤ) - 1 = -1)), mul_zero]
        exact dvd_zero _
    · have hb : 1 ≤ ℓ - k - e := by omega
      by_cases hkj : k = j
      · rw [hkj, show (j : ℤ) - (j : ℤ) - 1 = -1 by omega, intBinom_neg_one_left,
          ite_eq_right (by omega), mul_zero]
        exact dvd_zero _
      · have hkl : k < ℓ := by omega
        let b := ℓ - k - e
        have hcast : intBinom ((k : ℤ) - (j : ℤ) - 1) ((ℓ : ℤ) - (k : ℤ) - (e : ℤ) - 1) =
            ((k - j - 1).choose (b - 1) : ℤ) := by
          rw [show (k : ℤ) - (j : ℤ) - 1 = ((k - j - 1 : ℕ) : ℤ) by omega,
            show (ℓ : ℤ) - (k : ℤ) - (e : ℤ) - 1 = ((b - 1 : ℕ) : ℤ) by omega, intBinom_natCast]
        have h1 : (k : ℤ) * (ℓ.choose k : ℤ) = (ℓ : ℤ) * ((ℓ - 1).choose (k - 1) : ℤ) := by
          exact_mod_cast succ_mul_choose_sub_one (by omega) (by omega)
        have h2 : ((ℓ - k : ℕ) : ℤ) * (ℓ.choose k : ℤ) = (ℓ : ℤ) * ((ℓ - 1).choose k : ℤ) := by
          exact_mod_cast sub_mul_choose_eq hkl
        have h3 : ((k - j : ℕ) : ℤ) * ((k - j - 1).choose (b - 1) : ℤ) =
            (b : ℤ) * ((k - j).choose b : ℤ) := by
          exact_mod_cast (succ_mul_choose_sub_one (a := k - j) (b := b) (by omega) hb).symm
        have h4 : (b : ℤ) * ((ℓ - k).choose e : ℤ) =
            ((ℓ - k : ℕ) : ℤ) * ((ℓ - k - 1).choose e : ℤ) := by
          exact_mod_cast sub_mul_choose_eq (a := ℓ - k) (b := e) (by omega)
        have hj_eq : (j : ℤ) = (k : ℤ) - ((k - j : ℕ) : ℤ) := by omega
        rw [hcast, hj_eq]
        refine ⟨((ℓ - 1).choose (k - 1) : ℤ) * ((ℓ - k).choose e : ℤ) *
            ((k - j - 1).choose (b - 1) : ℤ) -
          ((ℓ - 1).choose k : ℤ) * ((ℓ - k - 1).choose e : ℤ) * ((k - j).choose b : ℤ), ?_⟩
        linear_combination ((ℓ - k).choose e : ℤ) * ((k - j - 1).choose (b - 1) : ℤ) * h1 -
          (ℓ.choose k : ℤ) * ((ℓ - k).choose e : ℤ) * h3 -
          (ℓ.choose k : ℤ) * ((k - j).choose b : ℤ) * h4 -
          ((ℓ - k - 1).choose e : ℤ) * ((k - j).choose b : ℤ) * h2

/-- Division-free characterization of `dyckRefinedR ℓ k j e` in `ℤ`. -/
lemma mul_dyckRefinedR {ℓ k j e : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hkℓ : k ≤ ℓ) :
    (ℓ : ℤ) * (dyckRefinedR ℓ k j e : ℤ) = (j : ℤ) * (ℓ.choose k : ℤ) *
      ((ℓ - k).choose e : ℤ) *
      intBinom ((k : ℤ) - (j : ℤ) - 1) ((ℓ : ℤ) - (k : ℤ) - (e : ℤ) - 1) := by
  rw [dyckRefinedR_def, ite_eq_left ⟨hj, hjk, hkℓ⟩]
  have hdvd := dvd_mul_dyckRefinedR (e := e) hj hjk hkℓ
  have hnonneg : 0 ≤ (j : ℤ) * (ℓ.choose k : ℤ) * ((ℓ - k).choose e : ℤ) *
      intBinom ((k : ℤ) - (j : ℤ) - 1) ((ℓ : ℤ) - (k : ℤ) - (e : ℤ) - 1) / (ℓ : ℤ) :=
    Int.ediv_nonneg (mul_nonneg (by positivity) (intBinom_nonneg _ _)) (by positivity)
  rw [Int.toNat_of_nonneg hnonneg, Int.mul_ediv_cancel' hdvd]

/-- `dyckRefinedR ℓ k 0 e = 0`. -/
@[simp] lemma dyckRefinedR_eq_zero_of_zero_return {ℓ k e : ℕ} : dyckRefinedR ℓ k 0 e = 0 := by
  rw [dyckRefinedR_def, ite_eq_right (by omega)]

/-- `dyckRefinedR ℓ k j e = 0` when `k < j`. -/
lemma dyckRefinedR_eq_zero_of_k_lt_j {ℓ k j e : ℕ} (h : k < j) : dyckRefinedR ℓ k j e = 0 := by
  rw [dyckRefinedR_def, ite_eq_right (by omega)]

/-- `dyckRefinedR ℓ k j e = 0` when `ℓ < k`. -/
lemma dyckRefinedR_eq_zero_of_ℓ_lt_k {ℓ k j e : ℕ} (h : ℓ < k) : dyckRefinedR ℓ k j e = 0 := by
  rw [dyckRefinedR_def, ite_eq_right (by omega)]

/-- `dyckRefinedR ℓ k j e = 0` when `ℓ - k < e`. -/
lemma dyckRefinedR_eq_zero_of_sub_lt_e {ℓ k j e : ℕ} (h : ℓ - k < e) :
    dyckRefinedR ℓ k j e = 0 := by
  rw [dyckRefinedR_def]; split_ifs
  · simp [Nat.choose_eq_zero_of_lt h]
  · rfl

/-- `dyckRefinedR ℓ k j e = 0` when `ℓ ≤ e`. -/
lemma dyckRefinedR_eq_zero_of_le_e {ℓ k j e : ℕ} (h : ℓ ≤ e) : dyckRefinedR ℓ k j e = 0 := by
  rw [dyckRefinedR_def]; split_ifs with hc
  · rw [Nat.choose_eq_zero_of_lt (n := ℓ - k) (k := e) (by omega)]; simp
  · rfl

/-- Boundary case $\ell - e = k = j$: $R(\ell, j, j, \ell - j) = \binom{\ell - 1}{j - 1}$. -/
lemma dyckRefinedR_self {ℓ k j e : ℕ} (hj : 1 ≤ j) (hk : k = j) (he : ℓ - e = k) :
    dyckRefinedR ℓ k j e = (ℓ - 1).choose (j - 1) := by
  have he_eq : e = ℓ - j := by omega
  have hmul := mul_dyckRefinedR (ℓ := ℓ) (k := j) (j := j) (e := e) hj le_rfl (by omega)
  rw [show (ℓ - j).choose e = 1 by rw [he_eq, Nat.choose_self],
    show (j : ℤ) - (j : ℤ) - 1 = -1 by omega,
    show (ℓ : ℤ) - (j : ℤ) - (e : ℤ) - 1 = -1 by omega,
    intBinom_neg_one_neg_one, Nat.cast_one, mul_one, mul_one] at hmul
  have h1 : (j : ℤ) * (ℓ.choose j : ℤ) = (ℓ : ℤ) * ((ℓ - 1).choose (j - 1) : ℤ) := by
    exact_mod_cast succ_mul_choose_sub_one (by omega) hj
  rw [h1] at hmul
  rw [hk]
  exact_mod_cast mul_left_cancel₀ (by omega : (ℓ : ℤ) ≠ 0) hmul

end ClosedFormFormulas

section PotentialLevelStatistics

open DyckStep

/-- Structural induction principle for `DyckWord` along the first-return decomposition
`p = p.insidePart.nest + p.outsidePart`. -/
lemma dyckWordRec {P : DyckWord → Prop} (hzero : P 0)
    (hstep : ∀ pL pR : DyckWord, P pL → P pR → P (pL.nest + pR)) : ∀ p : DyckWord, P p := by
  intro p
  by_cases hp : p = 0
  · exact hp ▸ hzero
  · rw [← DyckWord.nest_insidePart_add_outsidePart hp]
    exact hstep _ _ (dyckWordRec hzero hstep p.insidePart) (dyckWordRec hzero hstep p.outsidePart)
termination_by p => p.semilength
decreasing_by exacts [DyckWord.semilength_insidePart_lt hp, DyckWord.semilength_outsidePart_lt hp]

/-- A Dyck path has semilength `0` if and only if it is the empty Dyck path `0`. -/
lemma dyckWord_semilength_eq_zero_iff (p : DyckWord) : p.semilength = 0 ↔ p = 0 := by
  constructor
  · intro h
    have hlen := p.two_mul_semilength_eq_length; rw [h, mul_zero] at hlen
    exact DyckWord.toList_eq_nil.mp (List.length_eq_zero_iff.mp hlen.symm)
  · rintro rfl; exact DyckWord.semilength_zero

/-- Additivity of `dyckPeaks`: `dyckPeaks (p + q) = dyckPeaks p + dyckPeaks q`. -/
lemma dyckPeaks_add (p q : DyckWord) : dyckPeaks (p + q) = dyckPeaks p + dyckPeaks q := by
  induction p using dyckWordRec with
  | hzero => simp
  | hstep pL pR _ ihR =>
    rw [add_assoc, dyckPeaks_nest_add, dyckPeaks_nest_add, ihR]; omega

/-- Additivity of `dyckReturns`: `dyckReturns (p + q) = dyckReturns p + dyckReturns q`. -/
lemma dyckReturns_add (p q : DyckWord) : dyckReturns (p + q) = dyckReturns p + dyckReturns q := by
  induction p using dyckWordRec with
  | hzero => simp
  | hstep pL pR _ ihR =>
    rw [add_assoc, dyckReturns_nest_add, dyckReturns_nest_add, ihR]; omega

/-- Every nonempty Dyck path has at least one peak. -/
lemma one_le_dyckPeaks_of_ne_zero {p : DyckWord} (hp : p ≠ 0) : 1 ≤ dyckPeaks p := by
  induction p using dyckWordRec with
  | hzero => exact absurd rfl hp
  | hstep pL pR ihL _ =>
    rw [dyckPeaks_nest_add]
    by_cases hL : pL = 0
    · simp [hL]
    · have := ihL hL; omega

/-- Every nonempty Dyck path has at least one return. -/
lemma one_le_dyckReturns_of_ne_zero {p : DyckWord} (hp : p ≠ 0) : 1 ≤ dyckReturns p := by
  rw [dyckReturns_eq_one_add_outsidePart hp]; omega

/-- `dyckReturns p ≤ dyckPeaks p` for every Dyck path `p`. -/
lemma dyckReturns_le_dyckPeaks (p : DyckWord) : dyckReturns p ≤ dyckPeaks p := by
  induction p using dyckWordRec with
  | hzero => simp
  | hstep pL pR _ ihR =>
    rw [dyckReturns_nest_add, dyckPeaks_nest_add]
    by_cases hL : pL = 0
    · simp [hL]; omega
    · have := one_le_dyckPeaks_of_ne_zero hL; omega

/-- `dyckPeaks p ≤ p.semilength` for every Dyck path `p`. -/
lemma dyckPeaks_le_semilength (p : DyckWord) : dyckPeaks p ≤ p.semilength := by
  induction p using dyckWordRec with
  | hzero => simp
  | hstep pL pR ihL ihR =>
    rw [dyckPeaks_nest_add, DyckWord.semilength_add, DyckWord.semilength_nest]
    split_ifs <;> omega

/-- `dyckReturns p ≤ p.semilength` for every Dyck path `p`. -/
lemma dyckReturns_le_semilength (p : DyckWord) : dyckReturns p ≤ p.semilength :=
  (dyckReturns_le_dyckPeaks p).trans (dyckPeaks_le_semilength p)

/-- Number of potential levels $\mathrm{pot}(p)$ of a Dyck path `p`: count of factors
$U U \sigma D D$ with $\sigma$ a possibly empty Dyck path. -/
def dyckPot (p : DyckWord) : ℕ :=
  if p = 0 then 0
  else dyckPot p.insidePart + dyckPot p.outsidePart +
    if IsPrimitiveDyck p.insidePart then 1 else 0
termination_by p.semilength
decreasing_by
  · exact DyckWord.semilength_insidePart_lt ‹_›
  · exact DyckWord.semilength_outsidePart_lt ‹_›

/-- The empty Dyck path has zero potential levels. -/
@[simp, grind =] lemma dyckPot_zero : dyckPot 0 = 0 := by rw [dyckPot, ite_eq_left rfl]

/-- First-return recurrence for `dyckPot`:
`dyckPot (pL.nest + pR) = dyckPot pL + dyckPot pR + if IsPrimitiveDyck pL then 1 else 0`. -/
@[simp, grind =] lemma dyckPot_nest_add (pL pR : DyckWord) :
    dyckPot (pL.nest + pR) =
      dyckPot pL + dyckPot pR + if IsPrimitiveDyck pL then 1 else 0 := by
  have hne : pL.nest + pR ≠ 0 := fun h ↦ by
    have := congrArg DyckWord.semilength h; simp at this
  rw [dyckPot, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest,
    DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_nest, zero_add]

/-- Additivity of `dyckPot`: `dyckPot (p + q) = dyckPot p + dyckPot q`. -/
lemma dyckPot_add (p q : DyckWord) : dyckPot (p + q) = dyckPot p + dyckPot q := by
  induction p using dyckWordRec with
  | hzero => simp
  | hstep pL pR _ ihR => rw [add_assoc, dyckPot_nest_add, dyckPot_nest_add, ihR]; omega

/-- For nonempty `p`, `dyckPot p < p.semilength`. -/
lemma dyckPot_lt_semilength {p : DyckWord} (hp : p ≠ 0) : dyckPot p < p.semilength := by
  induction p using dyckWordRec with
  | hzero => exact absurd rfl hp
  | hstep pL pR ihL ihR =>
    rw [dyckPot_nest_add, DyckWord.semilength_add, DyckWord.semilength_nest]
    have hL : dyckPot pL + (if IsPrimitiveDyck pL then 1 else 0) ≤ pL.semilength := by
      by_cases h0 : pL = 0
      · simp [h0, isPrimitiveDyck_def]
      · have := ihL h0; split_ifs <;> omega
    have hR : dyckPot pR ≤ pR.semilength := by
      by_cases h0 : pR = 0
      · simp [h0]
      · exact (ihR h0).le
    omega

/-- `dyckPot p` agrees with `LabeledDyckPath.lv` on the all-zero labeled path over `p`. -/
theorem dyckPot_eq_lv_replicate (p : DyckWord) :
    dyckPot p =
      (⟨p, List.replicate p.semilength 0, List.length_replicate⟩ : LabeledDyckPath).lv := by
  induction p using dyckWordRec with
  | hzero =>
    have h : (⟨0, List.replicate (0 : DyckWord).semilength 0, List.length_replicate⟩ :
        LabeledDyckPath) = LabeledDyckPath.empty :=
      LabeledDyckPath.ext LabeledDyckPath.path_empty.symm (by simp [LabeledDyckPath.labels_empty])
    rw [h, LabeledDyckPath.lv_empty, dyckPot_zero]
  | hstep pL pR ihL ihR =>
    let dL : LabeledDyckPath := ⟨pL, List.replicate pL.semilength 0, List.length_replicate⟩
    let dR : LabeledDyckPath := ⟨pR, List.replicate pR.semilength 0, List.length_replicate⟩
    have hnest : (⟨pL.nest + pR, List.replicate (pL.nest + pR).semilength 0,
        List.length_replicate⟩ : LabeledDyckPath) = LabeledDyckPath.nestAdd 0 dL dR := by
      refine LabeledDyckPath.ext rfl ?_
      change List.replicate (pL.nest + pR).semilength 0 = 0 :: (dL.labels ++ dR.labels)
      rw [DyckWord.semilength_add, DyckWord.semilength_nest, add_right_comm, List.replicate_succ,
        List.replicate_add]
    have hδ : deltaLabel dL = if IsPrimitiveDyck pL then 1 else 0 := by
      rw [deltaLabel_def]
      by_cases hpL : IsPrimitiveDyck pL
      · have hpos : 0 < pL.semilength := by
          have hne := hpL.1; by_contra h0
          exact hne ((dyckWord_semilength_eq_zero_iff pL).mp (by omega))
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
        have hhead : dL.labels.headD 1 = 0 := by
          change (List.replicate pL.semilength 0).headD 1 = 0
          rw [hm, List.replicate_succ]; rfl
        rw [ite_eq_left ⟨hpL, hhead⟩, ite_eq_left hpL]
      · simp [dL, hpL]
    rw [hnest, LabeledDyckPath.lv_nestAdd, dyckPot_nest_add, ihL, ihR, hδ]

/-- `dyckPot p` equals the cardinality of `zeroFactorPositions` for the all-zero labeled path. -/
theorem dyckPot_eq_card_zeroFactors (p : DyckWord) :
    dyckPot p = (⟨p, List.replicate p.semilength 0,
      List.length_replicate⟩ : LabeledDyckPath).zeroFactorPositions.card :=
  (dyckPot_eq_lv_replicate p).trans (LabeledDyckPath.lv_eq_card_zeroFactors _)

/-- Recursive set of 0-based up-step indices `i < p.semilength` corresponding to the second `U` of
each `U U σ D D` factor of `p`. -/
def dyckPotIdxSet (p : DyckWord) : Finset ℕ :=
  if p = 0 then ∅
  else (if IsPrimitiveDyck p.insidePart then {1} else ∅) ∪
    ((dyckPotIdxSet p.insidePart).image (· + 1)) ∪
    ((dyckPotIdxSet p.outsidePart).image (p.insidePart.semilength + 1 + ·))
termination_by p.semilength
decreasing_by
  · exact DyckWord.semilength_insidePart_lt ‹_›
  · exact DyckWord.semilength_outsidePart_lt ‹_›

/-- `dyckPotIdxSet 0` is empty. -/
@[simp, grind =] lemma dyckPotIdxSet_zero : dyckPotIdxSet 0 = ∅ := by
  rw [dyckPotIdxSet, ite_eq_left rfl]

/-- First-return recurrence for `dyckPotIdxSet`. -/
lemma dyckPotIdxSet_nest_add (pL pR : DyckWord) :
    dyckPotIdxSet (pL.nest + pR) =
      (if IsPrimitiveDyck pL then {1} else ∅) ∪
        ((dyckPotIdxSet pL).image (· + 1)) ∪
        ((dyckPotIdxSet pR).image (pL.semilength + 1 + ·)) := by
  have hne : pL.nest + pR ≠ 0 := fun h ↦ by
    have := congrArg DyckWord.semilength h; simp at this
  rw [dyckPotIdxSet, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest,
    DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_nest, zero_add]

/-- Every index in `dyckPotIdxSet p` satisfies `1 ≤ i ∧ i < p.semilength`. -/
theorem mem_dyckPotIdxSet_bounds {p : DyckWord} {i : ℕ} (hi : i ∈ dyckPotIdxSet p) :
    1 ≤ i ∧ i < p.semilength := by
  induction p using dyckWordRec generalizing i with
  | hzero => simp at hi
  | hstep pL pR ihL ihR =>
    rw [dyckPotIdxSet_nest_add, Finset.mem_union, Finset.mem_union] at hi
    rw [DyckWord.semilength_add, DyckWord.semilength_nest]
    rcases hi with (h1 | h2) | h3
    · split_ifs at h1 with hprim
      · rw [Finset.mem_singleton] at h1; subst h1
        have hne := hprim.1
        have hpos : 1 ≤ pL.semilength := by
          by_contra h0; exact hne ((dyckWord_semilength_eq_zero_iff pL).mp (by omega))
        omega
      · simp at h1
    · rw [Finset.mem_image] at h2; obtain ⟨j, hj, rfl⟩ := h2; have := ihL hj; omega
    · rw [Finset.mem_image] at h3; obtain ⟨j, hj, rfl⟩ := h3; have := ihR hj; omega

private lemma dyckPotIdxSet_disjoint_parts (pL pR : DyckWord) :
    Disjoint (if IsPrimitiveDyck pL then ({1} : Finset ℕ) else ∅)
      ((dyckPotIdxSet pL).image (· + 1)) ∧
    Disjoint ((if IsPrimitiveDyck pL then ({1} : Finset ℕ) else ∅) ∪
        ((dyckPotIdxSet pL).image (· + 1)))
      ((dyckPotIdxSet pR).image (pL.semilength + 1 + ·)) := by
  refine ⟨Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_,
    Finset.disjoint_left.mpr fun i hi12 hi3 ↦ ?_⟩
  · rw [Finset.mem_image] at hi2; obtain ⟨j, hj, rfl⟩ := hi2
    have := mem_dyckPotIdxSet_bounds hj
    split_ifs at hi1
    · rw [Finset.mem_singleton] at hi1; omega
    · exact absurd hi1 (Finset.notMem_empty _)
  · rw [Finset.mem_image] at hi3; obtain ⟨j, hj, rfl⟩ := hi3
    have hjB := mem_dyckPotIdxSet_bounds hj
    rw [Finset.mem_union] at hi12
    rcases hi12 with h1 | h2
    · split_ifs at h1
      · rw [Finset.mem_singleton] at h1; omega
      · exact absurd h1 (Finset.notMem_empty _)
    · rw [Finset.mem_image] at h2; obtain ⟨k, hk, hkeq⟩ := h2
      have hkB := mem_dyckPotIdxSet_bounds hk; omega

/-- Cardinality of `dyckPotIdxSet p` equals `dyckPot p`. -/
theorem card_dyckPotIdxSet (p : DyckWord) : (dyckPotIdxSet p).card = dyckPot p := by
  induction p using dyckWordRec with
  | hzero => simp
  | hstep pL pR ihL ihR =>
    obtain ⟨hd1, hd2⟩ := dyckPotIdxSet_disjoint_parts pL pR
    rw [dyckPotIdxSet_nest_add, dyckPot_nest_add, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), ihL, ihR]
    split_ifs <;> simp; omega

private lemma list_getD_eq_getElem_nat_1 :
    ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length), l.getD k 1 = l[k]
  | _ :: _, 0, _ => rfl
  | _ :: t, k + 1, hk => list_getD_eq_getElem_nat_1 t k (by simpa using hk)

/-- For every labeled Dyck path `d`, `d.lv` counts indices in `dyckPotIdxSet d.path` whose
up-step label is `0`. -/
theorem lv_eq_card_filter_dyckPotIdxSet (d : LabeledDyckPath) :
    d.lv = ((dyckPotIdxSet d.path).filter fun i ↦ d.labels.getD i 1 = 0).card := by
  induction d using labeledDyckRec with
  | hempty => simp
  | hstep ρ dL dR ihL ihR =>
    let d' := LabeledDyckPath.nestAdd ρ dL dR
    let P (i : ℕ) : Prop := d'.labels.getD i 1 = 0
    have hdL_len : dL.labels.length = dL.path.semilength := dL.length_labels
    have hdR_len : dR.labels.length = dR.path.semilength := dR.length_labels
    obtain ⟨hd1, hd2⟩ := dyckPotIdxSet_disjoint_parts dL.path dR.path
    have h2 : ∀ j ∈ dyckPotIdxSet dL.path, (P (j + 1) ↔ dL.labels.getD j 1 = 0) := by
      intro j hj; have hjB := mem_dyckPotIdxSet_bounds hj
      dsimp only [P, d']; rw [LabeledDyckPath.labels_nestAdd, List.getD_cons_succ,
        list_getD_eq_getElem_nat_1 _ j (by simp [hdL_len]; omega),
        List.getElem_append_left (by omega : j < dL.labels.length),
        ← list_getD_eq_getElem_nat_1 dL.labels j (by omega)]
    have h3 : ∀ j ∈ dyckPotIdxSet dR.path,
        (P (dL.path.semilength + 1 + j) ↔ dR.labels.getD j 1 = 0) := by
      intro j hj; have hjB := mem_dyckPotIdxSet_bounds hj
      dsimp only [P, d']; rw [LabeledDyckPath.labels_nestAdd,
        show dL.path.semilength + 1 + j = (dL.path.semilength + j) + 1 by omega,
        List.getD_cons_succ,
        list_getD_eq_getElem_nat_1 _ (dL.path.semilength + j) (by simp [hdL_len, hdR_len]; omega),
        List.getElem_append_right (by omega : dL.labels.length ≤ dL.path.semilength + j)]
      simp only [hdL_len, Nat.add_sub_cancel_left]
      rw [← list_getD_eq_getElem_nat_1 dR.labels j (by omega)]
    have h1 : (if IsPrimitiveDyck dL.path then ({1} : Finset ℕ) else ∅).filter P =
        if IsPrimitiveDyck dL.path ∧ dL.labels.headD 1 = 0 then {1} else ∅ := by
      by_cases hprim : IsPrimitiveDyck dL.path
      · have hpos : 0 < dL.labels.length := by
          rw [hdL_len]; by_contra h0
          exact hprim.1 ((dyckWord_semilength_eq_zero_iff dL.path).mp (by omega))
        have hP1 : P 1 ↔ dL.labels.headD 1 = 0 := by
          cases hlab : dL.labels with
          | nil => simp [hlab] at hpos
          | cons _ _ => simp [P, d', LabeledDyckPath.labels_nestAdd, hlab]
        rw [ite_eq_left hprim, Finset.filter_singleton]
        split_ifs with h0 h0' h0'
        exacts [rfl, absurd ⟨hprim, hP1.mp h0⟩ h0', absurd (hP1.mpr h0'.2) h0, rfl]
      · simp [hprim]
    have hfilt2 : ((dyckPotIdxSet dL.path).image (· + 1)).filter P =
        ((dyckPotIdxSet dL.path).filter fun j ↦ dL.labels.getD j 1 = 0).image (· + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨by rintro ⟨⟨j, hj, rfl⟩, hP⟩; exact ⟨j, ⟨hj, (h2 j hj).mp hP⟩, rfl⟩,
        by rintro ⟨j, ⟨hj, hL⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, (h2 j hj).mpr hL⟩⟩
    have hfilt3 : ((dyckPotIdxSet dR.path).image (dL.path.semilength + 1 + ·)).filter P =
        ((dyckPotIdxSet dR.path).filter fun j ↦ dR.labels.getD j 1 = 0).image
          (dL.path.semilength + 1 + ·) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨by rintro ⟨⟨j, hj, rfl⟩, hP⟩; exact ⟨j, ⟨hj, (h3 j hj).mp hP⟩, rfl⟩,
        by rintro ⟨j, ⟨hj, hR⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, (h3 j hj).mpr hR⟩⟩
    rw [LabeledDyckPath.lv_nestAdd, ihL, ihR, deltaLabel_def]
    change _ = ((dyckPotIdxSet d'.path).filter P).card
    rw [show d'.path = dL.path.nest + dR.path from rfl, dyckPotIdxSet_nest_add,
      Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2),
      Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1),
      h1, hfilt2, hfilt3,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
    split_ifs <;> simp; omega

end PotentialLevelStatistics

end Papers.arxiv_2609_30097
