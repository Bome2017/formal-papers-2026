

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haowei Lin, Shanda Li, "Settling the
   Optimal Exponent Relating Sumsets and Difference Sets", arXiv:2607.27199,
   https://arxiv.org/abs/2607.27199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2607_27199.DigitGadget

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

/-!
# Balanced Base-12 Carry Automaton and Difference-Set Recurrence

This module formalizes the balanced base-12 carry automaton, linear recurrence, closed-form
expression, and numerical bounds for the modular difference-set cardinality
`t_j = |(Y_j - Y_j) mod 12^j|` from Section 2.1 of Haowei Lin and Shanda Li,
*Settling the Optimal Exponent Relating Sumsets and Difference Sets*.

Every residue modulo `12^j` has a unique balanced base-12 representation with digits in
`E = {-6, -5, ..., 5}`. Membership of such a residue in `(Y_j - Y_j) mod 12^j` is equivalent to
the existence of bounded carries `c_i ∈ {-1, 0, 1}` with `c_0 = 0` solving
`ε_i + c_i - 12 c_{i+1} ∈ Δ`. Tracking the nonempty subsets of reachable carries yields a
three-state deterministic automaton over `X_0 = {0}`, `X_1 = {-1, 0}`, `X_2 = {0, 1}` with
`3 × 3` transition matrix `M`, giving `t_j = e₁ᵀ M^j 1`, the recurrence
`t_{j+2} = 13 t_{j+1} - 16 t_j`, the closed form in terms of `λ = (13 + √105)/2` and
`μ = (13 - √105)/2`, and the upper bounds `t_j < λ^j` (`j ≥ 1`), `λ / 12 < 31 / 32`, and
`(31 / 32)^22 < 1 / 2`.

## Main declarations

- `Additive.SumDiff.balDigits`, `Additive.SumDiff.carryRange`,
  `Additive.SumDiff.balDigitStrings`, `Additive.SumDiff.card_balDigits`,
  `Additive.SumDiff.card_balDigitStrings`, `Additive.SumDiff.balDigitStrings_injOn_zmod`,
  `Additive.SumDiff.balDigitStrings_image_zmod_eq_univ`:
  balanced base-12 digits `E = [-6, 5]` and unique representation of residues modulo `12^j`.
- `Additive.SumDiff.mem_zmod_sub_gadgetSet_iff_exists_carries`:
  characterization of `(Y_j - Y_j) mod 12^j` via bounded carries solving
  `ε_i + c_i - 12 c_{i+1} ∈ Δ`.
- `Additive.SumDiff.carryStates`, `Additive.SumDiff.phiStep`, `Additive.SumDiff.transMat`,
  `Additive.SumDiff.card_balDigits_filter_phiStep`,
  `Additive.SumDiff.phiStep_carryStates_eq_empty_or_exists`,
  `Additive.SumDiff.gadgetDiffCount_eq_matrix_sum`,
  `Additive.SumDiff.gadgetDiffCount_eq_dotProduct`:
  the three-state carry automaton, verified transition counts, and matrix-power formula for `t_j`.
- `Additive.SumDiff.gadgetDiffCount_recurrence_int`,
  `Additive.SumDiff.gadgetDiffCount_recurrence`, `Additive.SumDiff.lambdaRoot`,
  `Additive.SumDiff.muRoot`, `Additive.SumDiff.lambdaRoot_pos`, `Additive.SumDiff.muRoot_pos`,
  `Additive.SumDiff.muRoot_lt_lambdaRoot`, `Additive.SumDiff.lambdaRoot_sq`,
  `Additive.SumDiff.muRoot_sq`, `Additive.SumDiff.gadgetDiffCount_closed_form`,
  `Additive.SumDiff.gadgetDiffCount_lt_lambdaRoot_pow`:
  second-order linear recurrence, closed form, and upper bound `t_j < λ^j`.
- `Additive.SumDiff.lambdaRoot_div_twelve_lt`,
  `Additive.SumDiff.thirtyone_div_thirtytwo_pow_22_lt_half`:
  numerical bounds `λ / 12 < 31 / 32` and `(31 / 32)^22 < 1 / 2`.

## Source correspondence

From `main.tex` (`arXiv:2607.27199`, lines 238–368):
- Unique balanced base-12 representation and `\label{eq:carry-equation}`:
  `Additive.SumDiff.balDigits`, `Additive.SumDiff.carryRange`, `Additive.SumDiff.balDigitStrings`,
  `Additive.SumDiff.card_balDigits`, `Additive.SumDiff.card_balDigitStrings`,
  `Additive.SumDiff.balDigitStrings_injOn_zmod`,
  `Additive.SumDiff.balDigitStrings_image_zmod_eq_univ`,
  `Additive.SumDiff.mem_zmod_sub_gadgetSet_iff_exists_carries`.
- Three-state carry automaton and `\label{eq:transition-table}`:
  `Additive.SumDiff.carryStates`, `Additive.SumDiff.phiStep`, `Additive.SumDiff.transMat`,
  `Additive.SumDiff.card_balDigits_filter_phiStep`,
  `Additive.SumDiff.phiStep_carryStates_eq_empty_or_exists`,
  `Additive.SumDiff.gadgetDiffCount_eq_matrix_sum`,
  `Additive.SumDiff.gadgetDiffCount_eq_dotProduct`.
- `\label{lem:difference-recurrence}` and `\label{eq:t-closed}`:
  `Additive.SumDiff.gadgetDiffCount_recurrence_int`,
  `Additive.SumDiff.gadgetDiffCount_recurrence`, `Additive.SumDiff.lambdaRoot`,
  `Additive.SumDiff.muRoot`, `Additive.SumDiff.lambdaRoot_pos`, `Additive.SumDiff.muRoot_pos`,
  `Additive.SumDiff.muRoot_lt_lambdaRoot`, `Additive.SumDiff.lambdaRoot_sq`,
  `Additive.SumDiff.muRoot_sq`, `Additive.SumDiff.gadgetDiffCount_closed_form`,
  `Additive.SumDiff.gadgetDiffCount_lt_lambdaRoot_pow`.
- `\label{lem:lambda-bound}`:
  `Additive.SumDiff.lambdaRoot_div_twelve_lt`,
  `Additive.SumDiff.thirtyone_div_thirtytwo_pow_22_lt_half`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise Matrix

namespace Additive.SumDiff

/-! ### Balanced base-12 digits and carry characterization -/

/-- The balanced base-12 digit set `E = {-6, -5, ..., 5}`. -/
def balDigits : Finset ℤ :=
  Finset.Icc (-6) 5

/-- Definitional unfolding of `Additive.SumDiff.balDigits`. -/
theorem balDigits_def : balDigits = Finset.Icc (-6) 5 :=
  rfl

/-- Membership characterization for `balDigits`. -/
@[simp]
theorem mem_balDigits {ε : ℤ} : ε ∈ balDigits ↔ -6 ≤ ε ∧ ε ≤ 5 := by
  rw [balDigits_def, Finset.mem_Icc]

private lemma balDigits_eq_enum :
    balDigits = {-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5} := by
  ext ε
  simp only [mem_balDigits, mem_insert, mem_singleton]
  omega

/-- The balanced digit set `E` has cardinality `12`. -/
theorem card_balDigits : #balDigits = 12 := by
  rw [balDigits_eq_enum]
  decide

/-- The set of allowed carries `{-1, 0, 1}`. -/
def carryRange : Finset ℤ :=
  {-1, 0, 1}

/-- Definitional unfolding of `Additive.SumDiff.carryRange`. -/
theorem carryRange_def : carryRange = {-1, 0, 1} :=
  rfl

/-- Membership characterization for `carryRange`. -/
@[simp]
theorem mem_carryRange {c : ℤ} : c ∈ carryRange ↔ c = -1 ∨ c = 0 ∨ c = 1 := by
  simp [carryRange_def]

/-- Zero belongs to `carryRange`. -/
theorem zero_mem_carryRange : (0 : ℤ) ∈ carryRange := by
  decide

/-- The set of `j`-tuples of balanced base-12 digits `E ^ j`. -/
def balDigitStrings (j : ℕ) : Finset (Fin j → ℤ) :=
  Fintype.piFinset fun _ : Fin j ↦ balDigits

/-- Definitional unfolding of `Additive.SumDiff.balDigitStrings`. -/
theorem balDigitStrings_def (j : ℕ) :
    balDigitStrings j = Fintype.piFinset fun _ : Fin j ↦ balDigits :=
  rfl

/-- Membership characterization for `balDigitStrings j`. -/
@[simp]
theorem mem_balDigitStrings {j : ℕ} {ε : Fin j → ℤ} :
    ε ∈ balDigitStrings j ↔ ∀ i, ε i ∈ balDigits :=
  Fintype.mem_piFinset

/-- There are `12 ^ j` balanced base-12 digit strings of length `j`. -/
theorem card_balDigitStrings (j : ℕ) : #(balDigitStrings j) = 12 ^ j := by
  rw [balDigitStrings_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_balDigits]

/-- Balanced base-12 digit strings of length `j` represent distinct residues modulo `12 ^ j`. -/
theorem balDigitStrings_injOn_zmod (j : ℕ) :
    Set.InjOn (fun ε ↦ ((digitEval j ε : ℤ) : ZMod (gadgetMod j))) (balDigitStrings j) := by
  induction j with
  | zero =>
    intro ε₁ _ ε₂ _ _
    exact Subsingleton.elim ε₁ ε₂
  | succ j ih =>
    intro ε₁ hε₁ ε₂ hε₂ hEq
    simp only [mem_coe, mem_balDigitStrings, mem_balDigits] at hε₁ hε₂
    have hcons₁ : Fin.cons (ε₁ 0) (fun i : Fin j ↦ ε₁ i.succ) = ε₁ := by
      ext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    have hcons₂ : Fin.cons (ε₂ 0) (fun i : Fin j ↦ ε₂ i.succ) = ε₂ := by
      ext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    have hdvd : ((gadgetMod (j + 1) : ℕ) : ℤ) ∣
        digitEval (j + 1) ε₁ - digitEval (j + 1) ε₂ := by
      dsimp only at hEq
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hEq, sub_self]
    rw [← hcons₁, ← hcons₂, digitEval_cons, digitEval_cons, gadgetMod_succ,
      Nat.cast_mul, Nat.cast_ofNat] at hdvd
    have hdvd12 : (12 : ℤ) ∣ (ε₁ 0 - ε₂ 0) + 12 * (digitEval j (fun i ↦ ε₁ i.succ) -
        digitEval j (fun i ↦ ε₂ i.succ)) := by
      refine dvd_trans (dvd_mul_right 12 (gadgetMod j : ℤ)) ?_
      convert hdvd using 1
      ring
    have h0_dvd : (12 : ℤ) ∣ ε₁ 0 - ε₂ 0 := (dvd_add_left (dvd_mul_right 12 _)).mp hdvd12
    have h0_eq : ε₁ 0 = ε₂ 0 := by
      obtain ⟨k, hk⟩ := h0_dvd
      have h1 := hε₁ 0
      have h2 := hε₂ 0
      omega
    have hdvd_tail : ((gadgetMod j : ℕ) : ℤ) ∣
        digitEval j (fun i ↦ ε₁ i.succ) - digitEval j (fun i ↦ ε₂ i.succ) := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      have hmul : 12 * (digitEval j (fun i ↦ ε₁ i.succ) - digitEval j (fun i ↦ ε₂ i.succ)) =
          12 * ((gadgetMod j : ℤ) * q) := by
        linarith [h0_eq, hq]
      exact mul_left_cancel₀ (by norm_num) hmul
    have htail_zmod : ((digitEval j (fun i ↦ ε₁ i.succ) : ℤ) : ZMod (gadgetMod j)) =
        ((digitEval j (fun i ↦ ε₂ i.succ) : ℤ) : ZMod (gadgetMod j)) := by
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd_tail
    have htail_eq : (fun i : Fin j ↦ ε₁ i.succ) = (fun i : Fin j ↦ ε₂ i.succ) :=
      ih (mem_coe.mpr (mem_balDigitStrings.mpr fun i ↦ mem_balDigits.mpr (hε₁ i.succ)))
        (mem_coe.mpr (mem_balDigitStrings.mpr fun i ↦ mem_balDigits.mpr (hε₂ i.succ)))
        htail_zmod
    rw [← hcons₁, ← hcons₂, h0_eq, htail_eq]

/-- Every residue modulo `12 ^ j` is represented by a balanced base-12 digit string. -/
theorem balDigitStrings_image_zmod_eq_univ (j : ℕ) :
    (balDigitStrings j).image (fun ε ↦ ((digitEval j ε : ℤ) : ZMod (gadgetMod j))) =
      Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [card_image_of_injOn (balDigitStrings_injOn_zmod j), card_balDigitStrings,
    ZMod.card, gadgetMod_def]

private lemma sum_carry_step_mul_pow (j : ℕ) (c : Fin (j + 1) → ℤ) :
    ∑ i : Fin j, (c i.castSucc - 12 * c i.succ) * (12 : ℤ) ^ (i : ℕ) =
      c 0 - c (Fin.last j) * (12 : ℤ) ^ j := by
  induction j with
  | zero =>
    simp [Fin.last]
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin j,
        (c i.castSucc.castSucc - 12 * c i.castSucc.succ) * (12 : ℤ) ^ (i : ℕ) =
        c 0 - c (Fin.last j).castSucc * (12 : ℤ) ^ j := by
      have ih' := ih (fun k ↦ c k.castSucc)
      simpa only [Fin.castSucc_zero, Fin.succ_castSucc] using ih'
    have hlast : ((Fin.last j : Fin (j + 1)) : ℕ) = j := Fin.val_last j
    have hsucc_last : (Fin.last j).succ = Fin.last (j + 1) := Fin.succ_last j
    simp only [Fin.val_castSucc, hlast, hsucc_last]
    rw [hprev, pow_succ']
    ring

private lemma prefix_sum_step {j : ℕ} (f : Fin j → ℤ) (k : ℕ) (hk : k < j) :
    (∑ i : Fin j, if (i : ℕ) < k + 1 then f i else 0) =
      (∑ i : Fin j, if (i : ℕ) < k then f i else 0) + f ⟨k, hk⟩ := by
  have hsplit : ∀ i : Fin j,
      (if (i : ℕ) < k + 1 then f i else 0) =
        (if (i : ℕ) < k then f i else 0) + (if i = ⟨k, hk⟩ then f i else 0) := by
    intro i
    by_cases hi : i = ⟨k, hk⟩
    · subst hi
      simp
    · have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
      have hlt : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
      simp [hi, hlt]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma prefix_sum_const_ge {j : ℕ} (f : Fin j → ℤ) {k : ℕ} (hk : j ≤ k) :
    (∑ i : Fin j, if (i : ℕ) < k + 1 then f i else 0) =
      ∑ i : Fin j, if (i : ℕ) < k then f i else 0 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (i : ℕ) < j := i.isLt
  have h1 : (i : ℕ) < k + 1 := by omega
  have h2 : (i : ℕ) < k := by omega
  simp [h1, h2]

/-- A balanced base-12 string `ε ∈ balDigitStrings j` represents a residue in
`(Y_j - Y_j) mod 12 ^ j` if and only if there exist carries `c_0 = 0`, `c_i ∈ {-1, 0, 1}`
satisfying `ε_i + c_i - 12 c_{i+1} ∈ Δ` for every `i < j`. -/
theorem mem_zmod_sub_gadgetSet_iff_exists_carries {j : ℕ} {ε : Fin j → ℤ}
    (hε : ε ∈ balDigitStrings j) :
    ((digitEval j ε : ℤ) : ZMod (gadgetMod j)) ∈
        (gadgetSet j - gadgetSet j).image ((↑) : ℤ → ZMod (gadgetMod j)) ↔
      ∃ c : Fin (j + 1) → ℤ, c 0 = 0 ∧ (∀ i, c i ∈ carryRange) ∧
        ∀ i : Fin j, ε i + c i.castSucc - 12 * c i.succ ∈ seedDiffSet := by
  classical
  constructor
  · intro hmem
    obtain ⟨d, hd, hdEq⟩ := mem_image.mp hmem
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := mem_sub.mp hd
    obtain ⟨w₁, hw₁, rfl⟩ := mem_gadgetSet.mp hy₁
    obtain ⟨w₂, hw₂, rfl⟩ := mem_gadgetSet.mp hy₂
    let δ : Fin j → ℤ := fun i ↦ w₁ i - w₂ i
    have hδ_mem : ∀ i : Fin j, δ i ∈ seedDiffSet := fun i ↦ by
      rw [seedDiffSet_def]
      exact sub_mem_sub (hw₁ i) (hw₂ i)
    have hδ_bd : ∀ i : Fin j, -9 ≤ δ i ∧ δ i ≤ 9 := fun i ↦ by
      have h := (mem_seedDiffSet_iff_bounds_ne.mp (hδ_mem i))
      exact ⟨h.1, h.2.1⟩
    have hε_bd : ∀ i : Fin j, -6 ≤ ε i ∧ ε i ≤ 5 := fun i ↦
      mem_balDigits.mp (mem_balDigitStrings.mp hε i)
    have hdvd_full : ((12 : ℤ) ^ j) ∣ ∑ i : Fin j, (δ i - ε i) * (12 : ℤ) ^ (i : ℕ) := by
      have hdvd_raw :
          ((gadgetMod j : ℕ) : ℤ) ∣ digitEval j w₁ - digitEval j w₂ - digitEval j ε := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hdEq, sub_self]
      rw [gadgetMod_def, Nat.cast_pow, Nat.cast_ofNat] at hdvd_raw
      have hsum_eq : digitEval j w₁ - digitEval j w₂ - digitEval j ε =
          ∑ i : Fin j, (δ i - ε i) * (12 : ℤ) ^ (i : ℕ) := by
        rw [digitEval_def, digitEval_def, digitEval_def, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [δ]
        ring
      rwa [← hsum_eq]
    let S : ℕ → ℤ := fun k ↦
      ∑ i : Fin j, if (i : ℕ) < k then (δ i - ε i) * (12 : ℤ) ^ (i : ℕ) else 0
    have hS_zero : S 0 = 0 := by
      simp [S]
    have hS_full : S j = ∑ i : Fin j, (δ i - ε i) * (12 : ℤ) ^ (i : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.isLt]
    have hS_dvd : ∀ k : ℕ, k ≤ j → ((12 : ℤ) ^ k) ∣ S k := by
      intro k hk
      have htail_dvd : ((12 : ℤ) ^ k) ∣ S j - S k := by
        have hdiff : S j - S k = ∑ i : Fin j,
            if k ≤ (i : ℕ) then (δ i - ε i) * (12 : ℤ) ^ (i : ℕ) else 0 := by
          rw [hS_full]
          dsimp [S]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hlt : (i : ℕ) < k
          · have hge : ¬(k ≤ (i : ℕ)) := by omega
            simp [hlt, hge]
          · have hge : k ≤ (i : ℕ) := by omega
            simp [hlt, hge]
        rw [hdiff]
        refine Finset.dvd_sum fun i _ ↦ ?_
        split_ifs with hki
        · exact dvd_mul_of_dvd_right (pow_dvd_pow (12 : ℤ) hki) _
        · exact dvd_zero _
      have hpow_dvd : ((12 : ℤ) ^ k) ∣ S j :=
        dvd_trans (pow_dvd_pow (12 : ℤ) hk) (hS_full ▸ hdvd_full)
      exact (dvd_sub_right hpow_dvd).mp htail_dvd
    have hS_bd : ∀ k : ℕ, -15 * ((12 : ℤ) ^ k - 1) ≤ 11 * S k ∧
        11 * S k ≤ 15 * ((12 : ℤ) ^ k - 1) := by
      intro k
      induction k with
      | zero =>
        simp [hS_zero]
      | succ k ih =>
        by_cases hk : k < j
        · have hstep : S (k + 1) = S k + (δ ⟨k, hk⟩ - ε ⟨k, hk⟩) * (12 : ℤ) ^ k :=
            prefix_sum_step (fun i ↦ (δ i - ε i) * (12 : ℤ) ^ (i : ℕ)) k hk
          have h1 := hδ_bd ⟨k, hk⟩
          have h2 := hε_bd ⟨k, hk⟩
          have hpow_nonneg : (0 : ℤ) ≤ (12 : ℤ) ^ k := pow_nonneg (by norm_num) k
          have hterm_lo : -15 * (12 : ℤ) ^ k ≤ (δ ⟨k, hk⟩ - ε ⟨k, hk⟩) * (12 : ℤ) ^ k := by
            nlinarith
          have hterm_hi : (δ ⟨k, hk⟩ - ε ⟨k, hk⟩) * (12 : ℤ) ^ k ≤ 15 * (12 : ℤ) ^ k := by
            nlinarith
          rw [hstep, pow_succ']
          constructor <;> linarith [ih.1, ih.2]
        · have hk_ge : j ≤ k := by omega
          have hconst : S (k + 1) = S k :=
            prefix_sum_const_ge (fun i ↦ (δ i - ε i) * (12 : ℤ) ^ (i : ℕ)) hk_ge
          have hpow_nonneg : (0 : ℤ) ≤ (12 : ℤ) ^ k := pow_nonneg (by norm_num) k
          rw [hconst, pow_succ']
          constructor <;> nlinarith [ih.1, ih.2]
    let c : Fin (j + 1) → ℤ := fun k ↦ -(S (k : ℕ) / (12 : ℤ) ^ (k : ℕ))
    have hc_mul : ∀ k : Fin (j + 1), S (k : ℕ) = -c k * (12 : ℤ) ^ (k : ℕ) := fun k ↦ by
      have hdvd_k := hS_dvd (k : ℕ) (Nat.le_of_lt_succ k.isLt)
      dsimp [c]
      rw [neg_neg, Int.ediv_mul_cancel hdvd_k]
    refine ⟨c, ?_, ?_, ?_⟩
    · simp [c, hS_zero]
    · intro k
      have hpow_pos : (0 : ℤ) < (12 : ℤ) ^ (k : ℕ) := pow_pos (by norm_num) _
      have hbd := hS_bd (k : ℕ)
      rw [hc_mul k] at hbd
      have h1 : -22 * (12 : ℤ) ^ (k : ℕ) < 11 * (-c k * (12 : ℤ) ^ (k : ℕ)) := by linarith
      have h2 : 11 * (-c k * (12 : ℤ) ^ (k : ℕ)) < 22 * (12 : ℤ) ^ (k : ℕ) := by linarith
      have hc_gt : -2 < c k := by nlinarith
      have hc_lt : c k < 2 := by nlinarith
      rw [mem_carryRange]
      omega
    · intro i
      have hstep : S ((i : ℕ) + 1) = S (i : ℕ) + (δ i - ε i) * (12 : ℤ) ^ (i : ℕ) := by
        have h := prefix_sum_step (fun t ↦ (δ t - ε t) * (12 : ℤ) ^ (t : ℕ)) (i : ℕ) i.isLt
        simpa only [Fin.eta] using h
      have hi1 := hc_mul i.castSucc
      have hi2 := hc_mul i.succ
      simp only [Fin.val_castSucc, Fin.val_succ] at hi1 hi2
      rw [hi1, hi2, pow_succ'] at hstep
      have hpow_pos : (0 : ℤ) < (12 : ℤ) ^ (i : ℕ) := pow_pos (by norm_num) _
      have hlin : (ε i + c i.castSucc - 12 * c i.succ) * (12 : ℤ) ^ (i : ℕ) =
          δ i * (12 : ℤ) ^ (i : ℕ) := by
        linarith
      have hEq : ε i + c i.castSucc - 12 * c i.succ = δ i :=
        mul_right_cancel₀ hpow_pos.ne' hlin
      rw [hEq]
      exact hδ_mem i
  · rintro ⟨c, hc0, _, hstep⟩
    have hw : ∀ i : Fin j, ∃ a ∈ seedSet, ∃ b ∈ seedSet,
        a - b = ε i + c i.castSucc - 12 * c i.succ := fun i ↦ by
      have hmem := hstep i
      rw [seedDiffSet_def] at hmem
      exact mem_sub.mp hmem
    let w₁ : Fin j → ℤ := fun i ↦ (hw i).choose
    let w₂ : Fin j → ℤ := fun i ↦ (hw i).choose_spec.2.choose
    have hw₁ : ∀ i : Fin j, w₁ i ∈ seedSet := fun i ↦ (hw i).choose_spec.1
    have hw₂ : ∀ i : Fin j, w₂ i ∈ seedSet := fun i ↦ (hw i).choose_spec.2.choose_spec.1
    have hw_sub : ∀ i : Fin j, w₁ i - w₂ i = ε i + c i.castSucc - 12 * c i.succ :=
      fun i ↦ (hw i).choose_spec.2.choose_spec.2
    have hy₁ : digitEval j w₁ ∈ gadgetSet j := mem_gadgetSet.mpr ⟨w₁, hw₁, rfl⟩
    have hy₂ : digitEval j w₂ ∈ gadgetSet j := mem_gadgetSet.mpr ⟨w₂, hw₂, rfl⟩
    refine mem_image.mpr ⟨digitEval j w₁ - digitEval j w₂, sub_mem_sub hy₁ hy₂, ?_⟩
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨c (Fin.last j), ?_⟩
    have hdiff : digitEval j ε - (digitEval j w₁ - digitEval j w₂) =
        -(∑ i : Fin j, (c i.castSucc - 12 * c i.succ) * (12 : ℤ) ^ (i : ℕ)) := by
      rw [digitEval_def, digitEval_def, digitEval_def, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        ε i * (12 : ℤ) ^ (i : ℕ) - (w₁ i * (12 : ℤ) ^ (i : ℕ) - w₂ i * (12 : ℤ) ^ (i : ℕ))
          = (ε i - (w₁ i - w₂ i)) * (12 : ℤ) ^ (i : ℕ) := by ring
        _ = -((c i.castSucc - 12 * c i.succ) * (12 : ℤ) ^ (i : ℕ)) := by
          rw [hw_sub i]
          ring
    rw [hdiff, sum_carry_step_mul_pow, hc0, zero_sub, gadgetMod_def, Nat.cast_pow, Nat.cast_ofNat]
    ring

/-! ### Three-state carry automaton and transition matrix -/

/-- The three nonempty carry states `X_0 = {0}`, `X_1 = {-1, 0}`, `X_2 = {0, 1}`. -/
def carryStates : Fin 3 → Finset ℤ
  | 0 => {0}
  | 1 => {-1, 0}
  | 2 => {0, 1}

/-- Explicit value of `carryStates 0`. -/
@[simp]
theorem carryStates_zero : carryStates 0 = {0} := rfl

/-- Explicit value of `carryStates 1`. -/
@[simp]
theorem carryStates_one : carryStates 1 = {-1, 0} := rfl

/-- Explicit value of `carryStates 2`. -/
@[simp]
theorem carryStates_two : carryStates 2 = {0, 1} := rfl

/-- The three carry states `X_0`, `X_1`, `X_2` are pairwise distinct. -/
theorem carryStates_injective : Function.Injective carryStates := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- Every state `carryStates i` contains `0` and is therefore nonempty. -/
theorem zero_mem_carryStates (i : Fin 3) : (0 : ℤ) ∈ carryStates i := by
  fin_cases i <;> decide

/-- Every state `carryStates i` is nonempty. -/
theorem carryStates_nonempty (i : Fin 3) : (carryStates i).Nonempty :=
  ⟨0, zero_mem_carryStates i⟩

/-- One step `Φ_ε(X)` of the carry automaton over `carryRange = {-1, 0, 1}`. -/
def phiStep (ε : ℤ) (X : Finset ℤ) : Finset ℤ :=
  carryRange.filter fun c' ↦ ∃ c ∈ X, ε + c - 12 * c' ∈ seedDiffSet

/-- Definitional unfolding of `Additive.SumDiff.phiStep`. -/
theorem phiStep_def (ε : ℤ) (X : Finset ℤ) :
    phiStep ε X = carryRange.filter fun c' ↦ ∃ c ∈ X, ε + c - 12 * c' ∈ seedDiffSet :=
  rfl

/-- Membership characterization for `phiStep ε X`. -/
@[simp]
theorem mem_phiStep {ε : ℤ} {X : Finset ℤ} {c' : ℤ} :
    c' ∈ phiStep ε X ↔ c' ∈ carryRange ∧ ∃ c ∈ X, ε + c - 12 * c' ∈ seedDiffSet :=
  Finset.mem_filter

/-- Advancing the empty carry state always produces the empty set. -/
@[simp]
theorem phiStep_empty (ε : ℤ) : phiStep ε ∅ = ∅ := by
  simp [phiStep_def]

/-- The `3 × 3` transition count matrix `M` of the carry automaton over `balDigits`. -/
def transMat : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 5
    | 0, 1 => 3
    | 0, 2 => 3
    | 1, 0 => 4
    | 1, 1 => 5
    | 1, 2 => 3
    | 2, 0 => 4
    | 2, 1 => 4
    | 2, 2 => 4

/-- Definitional unfolding of `Additive.SumDiff.transMat`. -/
theorem transMat_def :
    transMat =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 5
        | 0, 1 => 3
        | 0, 2 => 3
        | 1, 0 => 4
        | 1, 1 => 5
        | 1, 2 => 3
        | 2, 0 => 4
        | 2, 1 => 4
        | 2, 2 => 4 :=
  rfl

private def phiStepDec (ε : ℤ) (X : Finset ℤ) : Finset ℤ :=
  carryRange.filter fun c' ↦
    ∃ c ∈ X, -9 ≤ ε + c - 12 * c' ∧ ε + c - 12 * c' ≤ 9 ∧
      ε + c - 12 * c' ≠ -6 ∧ ε + c - 12 * c' ≠ 6

private lemma phiStep_eq_phiStepDec (ε : ℤ) (X : Finset ℤ) :
    phiStep ε X = phiStepDec ε X := by
  ext c'
  simp only [phiStep_def, phiStepDec, mem_filter, mem_seedDiffSet_iff_bounds_ne]

/-- Exact transition counts between the three carry states over the `12` balanced digits. -/
theorem card_balDigits_filter_phiStep (i j : Fin 3) :
    #{ε ∈ balDigits | phiStep ε (carryStates i) = carryStates j} = transMat i j := by
  rw [balDigits_eq_enum]
  simp only [phiStep_eq_phiStepDec]
  fin_cases i <;> fin_cases j <;> decide

/-- From any state `carryStates i` and balanced digit `ε ∈ balDigits`, `phiStep ε (carryStates i)`
is either empty or another state in `{X_0, X_1, X_2}`. -/
theorem phiStep_carryStates_eq_empty_or_exists (i : Fin 3) {ε : ℤ} (hε : ε ∈ balDigits) :
    phiStep ε (carryStates i) = ∅ ∨ ∃ j : Fin 3, phiStep ε (carryStates i) = carryStates j := by
  rw [balDigits_eq_enum] at hε
  have h : ∀ i : Fin 3, ∀ ε ∈ ({-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5} : Finset ℤ),
      phiStepDec ε (carryStates i) = ∅ ∨
        ∃ j : Fin 3, phiStepDec ε (carryStates i) = carryStates j := by
    decide
  simpa only [phiStep_eq_phiStepDec] using h i ε hε

private def reachState : ∀ j : ℕ, (Fin j → ℤ) → Finset ℤ
  | 0, _ => carryStates 0
  | j + 1, ε => phiStep (ε (Fin.last j)) (reachState j (Fin.init ε))

private lemma mem_reachState_iff {j : ℕ} {ε : Fin j → ℤ} {cEnd : ℤ} :
    cEnd ∈ reachState j ε ↔
      ∃ c : Fin (j + 1) → ℤ, c 0 = 0 ∧ (∀ i, c i ∈ carryRange) ∧
        (∀ i : Fin j, ε i + c i.castSucc - 12 * c i.succ ∈ seedDiffSet) ∧
        c (Fin.last j) = cEnd := by
  induction j generalizing cEnd with
  | zero =>
    simp only [reachState, carryStates_zero, mem_singleton]
    constructor
    · rintro rfl
      refine ⟨fun _ ↦ 0, rfl, fun _ ↦ zero_mem_carryRange, fun i ↦ Fin.elim0 i, rfl⟩
    · rintro ⟨c, hc0, -, -, hcLast⟩
      rw [← hcLast, Fin.last_zero, hc0]
  | succ j ih =>
    rw [reachState, mem_phiStep]
    constructor
    · rintro ⟨hcEnd, cMid, hcMid, hlast⟩
      obtain ⟨cPrev, hcPrev0, hcPrevRng, hcPrevStep, hcPrevLast⟩ := (ih (cEnd := cMid)).mp hcMid
      refine ⟨Fin.snoc (α := fun _ ↦ ℤ) cPrev cEnd, ?_, ?_, ?_, ?_⟩
      · change Fin.snoc (α := fun _ ↦ ℤ) cPrev cEnd (0 : Fin (j + 1)).castSucc = 0
        rw [Fin.snoc_castSucc, hcPrev0]
      · refine Fin.lastCases ?_ ?_
        · rw [Fin.snoc_last]
          exact hcEnd
        · intro k
          rw [Fin.snoc_castSucc]
          exact hcPrevRng k
      · refine Fin.lastCases ?_ ?_
        · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hcPrevLast]
          exact hlast
        · intro i
          rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hcPrevStep i
      · exact Fin.snoc_last (α := fun _ ↦ ℤ) cEnd cPrev
    · rintro ⟨c, hc0, hcRng, hcStep, hcLast⟩
      refine ⟨hcLast ▸ hcRng (Fin.last (j + 1)), c (Fin.last j).castSucc, ?_, ?_⟩
      · refine (ih (cEnd := c (Fin.last j).castSucc)).mpr ⟨fun k ↦ c k.castSucc, ?_, ?_, ?_, rfl⟩
        · simpa only [Fin.castSucc_zero] using hc0
        · intro k
          exact hcRng k.castSucc
        · intro i
          dsimp only
          rw [← Fin.succ_castSucc]
          exact hcStep i.castSucc
      · have h := hcStep (Fin.last j)
        rwa [Fin.succ_last, hcLast] at h

private lemma mem_zmod_sub_gadgetSet_iff_nonempty_reachState {j : ℕ} {ε : Fin j → ℤ}
    (hε : ε ∈ balDigitStrings j) :
    ((digitEval j ε : ℤ) : ZMod (gadgetMod j)) ∈
        (gadgetSet j - gadgetSet j).image ((↑) : ℤ → ZMod (gadgetMod j)) ↔
      (reachState j ε).Nonempty := by
  rw [mem_zmod_sub_gadgetSet_iff_exists_carries hε]
  constructor
  · rintro ⟨c, hc0, hcRng, hstep⟩
    exact ⟨c (Fin.last j), mem_reachState_iff.mpr ⟨c, hc0, hcRng, hstep, rfl⟩⟩
  · rintro ⟨cEnd, hcEnd⟩
    obtain ⟨c, hc0, hcRng, hstep, -⟩ := mem_reachState_iff.mp hcEnd
    exact ⟨c, hc0, hcRng, hstep⟩

private lemma reachState_eq_empty_or_exists {j : ℕ} {ε : Fin j → ℤ} (hε : ε ∈ balDigitStrings j) :
    reachState j ε = ∅ ∨ ∃ i : Fin 3, reachState j ε = carryStates i := by
  induction j with
  | zero =>
    exact Or.inr ⟨0, rfl⟩
  | succ j ih =>
    rw [balDigitStrings_def, Fintype.mem_piFinset] at hε
    have hinit : Fin.init ε ∈ balDigitStrings j :=
      mem_balDigitStrings.mpr fun i ↦ hε i.castSucc
    rw [reachState]
    rcases ih hinit with hemp | ⟨i, hi⟩
    · rw [hemp, phiStep_empty]
      exact Or.inl rfl
    · rw [hi]
      exact phiStep_carryStates_eq_empty_or_exists i (hε (Fin.last j))

private lemma card_balDigitStrings_filter_reachState (j : ℕ) (k : Fin 3) :
    #{ε ∈ balDigitStrings j | reachState j ε = carryStates k} = (transMat ^ j) 0 k := by
  induction j generalizing k with
  | zero =>
    have hbal0 : balDigitStrings 0 = {finZeroElim} := by
      ext ε
      simp only [mem_balDigitStrings, mem_singleton]
      constructor
      · intro _
        exact Subsingleton.elim ε finZeroElim
      · rintro rfl i
        exact Fin.elim0 i
    rw [hbal0, pow_zero]
    fin_cases k
    · simp [reachState, Matrix.one_apply]
    · have hne : ({0} : Finset ℤ) ≠ {-1, 0} := by decide
      simp [reachState, hne]
    · have hne : ({0} : Finset ℤ) ≠ {0, 1} := by decide
      simp [reachState, hne]
  | succ j ih =>
    let lhs := (balDigitStrings (j + 1)).filter fun ε ↦ reachState (j + 1) ε = carryStates k
    let mid := (balDigitStrings j ×ˢ balDigits).filter fun p ↦
      phiStep p.2 (reachState j p.1) = carryStates k
    let rhs := (Finset.univ : Finset (Fin 3)).biUnion fun i ↦
      ({ε' ∈ balDigitStrings j | reachState j ε' = carryStates i} ×ˢ
        {d ∈ balDigits | phiStep d (carryStates i) = carryStates k})
    have hcard_lm : #lhs = #mid := by
      refine Finset.card_bij (fun ε _ ↦ (Fin.init ε, ε (Fin.last j))) ?_ ?_ ?_
      · intro ε hε
        simp only [lhs, mid, mem_filter, mem_product, mem_balDigitStrings] at hε ⊢
        refine ⟨⟨fun i ↦ hε.1 i.castSucc, hε.1 (Fin.last j)⟩, ?_⟩
        simpa [reachState] using hε.2
      · intro ε₁ _ ε₂ _ hEq
        have hinit : Fin.init ε₁ = Fin.init ε₂ := congrArg Prod.fst hEq
        have hlast : ε₁ (Fin.last j) = ε₂ (Fin.last j) := congrArg Prod.snd hEq
        rw [← Fin.snoc_init_self ε₁, ← Fin.snoc_init_self ε₂, hinit, hlast]
      · rintro ⟨ε', d⟩ hp
        simp only [mid, mem_filter, mem_product, mem_balDigitStrings] at hp
        refine ⟨Fin.snoc (α := fun _ ↦ ℤ) ε' d, ?_, ?_⟩
        · simp only [lhs, mem_filter, mem_balDigitStrings]
          refine ⟨?_, ?_⟩
          · refine Fin.lastCases ?_ ?_
            · rw [Fin.snoc_last]
              exact hp.1.2
            · intro i
              rw [Fin.snoc_castSucc]
              exact hp.1.1 i
          · simpa [reachState, Fin.init_snoc (α := fun _ ↦ ℤ),
              Fin.snoc_last (α := fun _ ↦ ℤ)] using hp.2
        · ext1
          · exact Fin.init_snoc (α := fun _ ↦ ℤ) d ε'
          · exact Fin.snoc_last (α := fun _ ↦ ℤ) d ε'
    have hmid_eq_rhs : mid = rhs := by
      ext ⟨ε', d⟩
      simp only [mid, rhs, mem_filter, mem_product, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hε', hd⟩, hphi⟩
        rcases reachState_eq_empty_or_exists hε' with hemp | ⟨i, hi⟩
        · rw [hemp, phiStep_empty] at hphi
          exact absurd hphi (carryStates_nonempty k).ne_empty.symm
        · exact ⟨i, ⟨hε', hi⟩, ⟨hd, hi ▸ hphi⟩⟩
      · rintro ⟨i, ⟨hε', hi⟩, ⟨hd, hphi⟩⟩
        exact ⟨⟨hε', hd⟩, hi ▸ hphi⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 3)) fun i ↦
        ({ε' ∈ balDigitStrings j | reachState j ε' = carryStates i} ×ˢ
          {d ∈ balDigits | phiStep d (carryStates i) = carryStates k}) := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨ε', d⟩ h1 h2
      simp only [mem_product, mem_filter] at h1 h2
      exact hne (carryStates_injective (h1.1.2.symm.trans h2.1.2))
    rw [hcard_lm, hmid_eq_rhs, Finset.card_biUnion hdisj]
    calc
      ∑ i : Fin 3, #({ε' ∈ balDigitStrings j | reachState j ε' = carryStates i} ×ˢ
          {d ∈ balDigits | phiStep d (carryStates i) = carryStates k})
        = ∑ i : Fin 3, #{ε' ∈ balDigitStrings j | reachState j ε' = carryStates i} *
            #{d ∈ balDigits | phiStep d (carryStates i) = carryStates k} := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.card_product _ _
      _ = ∑ i : Fin 3, (transMat ^ j) 0 i * transMat i k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ih i, card_balDigits_filter_phiStep i k]
      _ = (transMat ^ j * transMat) 0 k :=
          (Matrix.mul_apply (M := transMat ^ j) (N := transMat) (i := 0) (k := k)).symm
      _ = (transMat ^ (j + 1)) 0 k := by rw [pow_succ]

/-- The modular difference-set size `t_j = |(Y_j - Y_j) mod 12 ^ j|` equals the sum of row `0`
of `transMat ^ j`. -/
theorem gadgetDiffCount_eq_matrix_sum (j : ℕ) :
    gadgetDiffCount j = ∑ k : Fin 3, (transMat ^ j) 0 k := by
  rw [gadgetDiffCount_def]
  let f : (Fin j → ℤ) → ZMod (gadgetMod j) := fun ε ↦ ((digitEval j ε : ℤ) : ZMod (gadgetMod j))
  let S : Finset (Fin j → ℤ) := (balDigitStrings j).filter fun ε ↦ (reachState j ε).Nonempty
  have hT : (gadgetSet j - gadgetSet j).image ((↑) : ℤ → ZMod (gadgetMod j)) = S.image f := by
    ext x
    constructor
    · intro hx
      have hx_univ : x ∈ (balDigitStrings j).image f := by
        rw [balDigitStrings_image_zmod_eq_univ]
        exact mem_univ x
      obtain ⟨ε, hε, rfl⟩ := mem_image.mp hx_univ
      refine mem_image.mpr ⟨ε, mem_filter.mpr ⟨hε, ?_⟩, rfl⟩
      exact (mem_zmod_sub_gadgetSet_iff_nonempty_reachState hε).mp hx
    · intro hx
      obtain ⟨ε, hεS, rfl⟩ := mem_image.mp hx
      obtain ⟨hε, hne⟩ := mem_filter.mp hεS
      exact (mem_zmod_sub_gadgetSet_iff_nonempty_reachState hε).mpr hne
  have hinj : Set.InjOn f ↑S :=
    (balDigitStrings_injOn_zmod j).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hS_eq : S = (Finset.univ : Finset (Fin 3)).biUnion
      fun k ↦ (balDigitStrings j).filter fun ε ↦ reachState j ε = carryStates k := by
    ext ε
    simp only [S, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨hε, hne⟩
      rcases reachState_eq_empty_or_exists hε with hemp | ⟨k, hk⟩
      · exact absurd hemp hne.ne_empty
      · exact ⟨k, hε, hk⟩
    · rintro ⟨k, hε, hk⟩
      exact ⟨hε, hk ▸ carryStates_nonempty k⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 3))
      fun k ↦ (balDigitStrings j).filter fun ε ↦ reachState j ε = carryStates k := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ε h1 h2
    simp only [mem_filter] at h1 h2
    exact hne (carryStates_injective (h1.2.symm.trans h2.2))
  rw [hT, card_image_of_injOn hinj, hS_eq, card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ card_balDigitStrings_filter_reachState j k

/-- Vector-matrix-vector formula `t_j = e₁ᵀ M^j 1` for the modular difference count. -/
theorem gadgetDiffCount_eq_dotProduct (j : ℕ) :
    gadgetDiffCount j = (Pi.single 0 1 : Fin 3 → ℕ) ⬝ᵥ ((transMat ^ j) *ᵥ (1 : Fin 3 → ℕ)) := by
  rw [gadgetDiffCount_eq_matrix_sum, single_one_dotProduct, Matrix.mulVec_apply_eq_sum]
  simp

/-! ### Linear recurrence, closed form, and upper bound `t_j < λ^j` -/

private lemma transMat_sq_mulVec_one :
    (transMat ^ 2) *ᵥ (1 : Fin 3 → ℕ) + 16 • (1 : Fin 3 → ℕ) =
      13 • (transMat *ᵥ (1 : Fin 3 → ℕ)) := by
  ext i
  fin_cases i <;> decide

private lemma transMat_pow_add_two_mulVec_one (j : ℕ) :
    ((transMat ^ (j + 2)) *ᵥ (1 : Fin 3 → ℕ)) + 16 • ((transMat ^ j) *ᵥ (1 : Fin 3 → ℕ)) =
      13 • ((transMat ^ (j + 1)) *ᵥ (1 : Fin 3 → ℕ)) := by
  calc
    (transMat ^ (j + 2)) *ᵥ (1 : Fin 3 → ℕ) + 16 • ((transMat ^ j) *ᵥ (1 : Fin 3 → ℕ))
      = (transMat ^ j * transMat ^ 2) *ᵥ (1 : Fin 3 → ℕ) +
          (transMat ^ j) *ᵥ (16 • (1 : Fin 3 → ℕ)) := by
        rw [pow_add, Matrix.mulVec_smul]
    _ = (transMat ^ j) *ᵥ ((transMat ^ 2) *ᵥ (1 : Fin 3 → ℕ) + 16 • (1 : Fin 3 → ℕ)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
    _ = (transMat ^ j) *ᵥ (13 • (transMat *ᵥ (1 : Fin 3 → ℕ))) := by
        rw [transMat_sq_mulVec_one]
    _ = 13 • ((transMat ^ (j + 1)) *ᵥ (1 : Fin 3 → ℕ)) := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ]

/-- Second-order linear recurrence `t_{j+2} + 16 t_j = 13 t_{j+1}` over `ℕ`. -/
theorem gadgetDiffCount_recurrence (j : ℕ) :
    gadgetDiffCount (j + 2) + 16 * gadgetDiffCount j = 13 * gadgetDiffCount (j + 1) := by
  have h0 := congrFun (transMat_pow_add_two_mulVec_one j) 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
  rw [gadgetDiffCount_eq_dotProduct (j + 2), gadgetDiffCount_eq_dotProduct j,
    gadgetDiffCount_eq_dotProduct (j + 1), single_one_dotProduct, single_one_dotProduct,
    single_one_dotProduct]
  exact h0

/-- Second-order linear recurrence `t_{j+2} = 13 t_{j+1} - 16 t_j` over `ℤ`. -/
theorem gadgetDiffCount_recurrence_int (j : ℕ) :
    (gadgetDiffCount (j + 2) : ℤ) = 13 * gadgetDiffCount (j + 1) - 16 * gadgetDiffCount j := by
  have h := gadgetDiffCount_recurrence j
  omega

/-- Dominant characteristic root `λ = (13 + √105) / 2` of `x^2 - 13x + 16 = 0`. -/
noncomputable def lambdaRoot : ℝ :=
  (13 + Real.sqrt 105) / 2

/-- Definitional unfolding of `Additive.SumDiff.lambdaRoot`. -/
theorem lambdaRoot_def : lambdaRoot = (13 + Real.sqrt 105) / 2 :=
  rfl

/-- Secondary characteristic root `μ = (13 - √105) / 2` of `x^2 - 13x + 16 = 0`. -/
noncomputable def muRoot : ℝ :=
  (13 - Real.sqrt 105) / 2

/-- Definitional unfolding of `Additive.SumDiff.muRoot`. -/
theorem muRoot_def : muRoot = (13 - Real.sqrt 105) / 2 :=
  rfl

/-- The dominant root `λ` is strictly positive. -/
theorem lambdaRoot_pos : 0 < lambdaRoot := by
  rw [lambdaRoot_def]
  have hsqrt : 0 < Real.sqrt 105 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- The secondary root `μ` is strictly positive. -/
theorem muRoot_pos : 0 < muRoot := by
  rw [muRoot_def]
  have hsqrt : Real.sqrt 105 < 13 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Strict ordering `μ < λ` between the two characteristic roots. -/
theorem muRoot_lt_lambdaRoot : muRoot < lambdaRoot := by
  rw [muRoot_def, lambdaRoot_def]
  have hsqrt : 0 < Real.sqrt 105 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Quadratic relation `λ^2 = 13 λ - 16`. -/
theorem lambdaRoot_sq : lambdaRoot ^ 2 = 13 * lambdaRoot - 16 := by
  rw [lambdaRoot_def]
  have hsq : Real.sqrt 105 ^ 2 = 105 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hsq]
  ring

/-- Quadratic relation `μ^2 = 13 μ - 16`. -/
theorem muRoot_sq : muRoot ^ 2 = 13 * muRoot - 16 := by
  rw [muRoot_def]
  have hsq : Real.sqrt 105 ^ 2 = 105 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hsq]
  ring

/-- Closed-form expression for the modular difference-set count `t_j`. -/
theorem gadgetDiffCount_closed_form (j : ℕ) :
    (gadgetDiffCount j : ℝ) =
      ((Real.sqrt 105 + 9) / (2 * Real.sqrt 105)) * lambdaRoot ^ j +
        ((Real.sqrt 105 - 9) / (2 * Real.sqrt 105)) * muRoot ^ j := by
  let A : ℝ := (Real.sqrt 105 + 9) / (2 * Real.sqrt 105)
  let B : ℝ := (Real.sqrt 105 - 9) / (2 * Real.sqrt 105)
  have hpair : ∀ k : ℕ,
      (gadgetDiffCount k : ℝ) = A * lambdaRoot ^ k + B * muRoot ^ k ∧
        (gadgetDiffCount (k + 1) : ℝ) = A * lambdaRoot ^ (k + 1) + B * muRoot ^ (k + 1) := by
    intro k
    have hsqrt_ne : Real.sqrt 105 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : Real.sqrt 105 ^ 2 = 105 := Real.sq_sqrt (by norm_num)
    induction k with
    | zero =>
      constructor
      · rw [gadgetDiffCount_zero, Nat.cast_one, pow_zero, pow_zero, mul_one, mul_one]
        dsimp [A, B]
        field_simp [hsqrt_ne]
        ring
      · rw [gadgetDiffCount_one, zero_add, pow_one, pow_one]
        dsimp [A, B]
        rw [lambdaRoot_def, muRoot_def]
        field_simp [hsqrt_ne]
        nlinarith [hsq]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : (gadgetDiffCount (k + 2) : ℝ) =
          13 * (gadgetDiffCount (k + 1) : ℝ) - 16 * (gadgetDiffCount k : ℝ) := by
        have hnat := gadgetDiffCount_recurrence k
        have hcast : ((gadgetDiffCount (k + 2) + 16 * gadgetDiffCount k : ℕ) : ℝ) =
            ((13 * gadgetDiffCount (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast
        linarith
      rw [hrec, ih.1, ih.2]
      have hlam : lambdaRoot ^ (k + 2) = (13 * lambdaRoot - 16) * lambdaRoot ^ k := by
        rw [pow_add, mul_comm (lambdaRoot ^ k), lambdaRoot_sq]
      have hmu : muRoot ^ (k + 2) = (13 * muRoot - 16) * muRoot ^ k := by
        rw [pow_add, mul_comm (muRoot ^ k), muRoot_sq]
      rw [hlam, hmu]
      ring
  exact (hpair j).1

/-- For every `j ≥ 1`, the modular difference-set count satisfies `t_j < λ^j`. -/
theorem gadgetDiffCount_lt_lambdaRoot_pow {j : ℕ} (hj : 1 ≤ j) :
    (gadgetDiffCount j : ℝ) < lambdaRoot ^ j := by
  rw [gadgetDiffCount_closed_form]
  have hsqrt_gt : 9 < Real.sqrt 105 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_pos : 0 < Real.sqrt 105 := by linarith
  have hB_pos : 0 < (Real.sqrt 105 - 9) / (2 * Real.sqrt 105) := by positivity
  have hsum : (Real.sqrt 105 + 9) / (2 * Real.sqrt 105) +
      (Real.sqrt 105 - 9) / (2 * Real.sqrt 105) = 1 := by
    field_simp [hsqrt_pos.ne']
    ring
  have hpow : muRoot ^ j < lambdaRoot ^ j :=
    pow_lt_pow_left₀ muRoot_lt_lambdaRoot muRoot_pos.le (by omega)
  calc
    ((Real.sqrt 105 + 9) / (2 * Real.sqrt 105)) * lambdaRoot ^ j +
        ((Real.sqrt 105 - 9) / (2 * Real.sqrt 105)) * muRoot ^ j
      < ((Real.sqrt 105 + 9) / (2 * Real.sqrt 105)) * lambdaRoot ^ j +
          ((Real.sqrt 105 - 9) / (2 * Real.sqrt 105)) * lambdaRoot ^ j := by
        gcongr
    _ = ((Real.sqrt 105 + 9) / (2 * Real.sqrt 105) +
          (Real.sqrt 105 - 9) / (2 * Real.sqrt 105)) * lambdaRoot ^ j := by ring
    _ = lambdaRoot ^ j := by rw [hsum, one_mul]

/-! ### Numerical estimates -/

/-- The ratio `λ / 12` satisfies `λ / 12 < 31 / 32`. -/
theorem lambdaRoot_div_twelve_lt : lambdaRoot / 12 < 31 / 32 := by
  rw [lambdaRoot_def]
  have hsqrt : Real.sqrt 105 < 41 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Numerical bound `(31 / 32) ^ 22 < 1 / 2`. -/
theorem thirtyone_div_thirtytwo_pow_22_lt_half : (31 / 32 : ℝ) ^ 22 < 1 / 2 := by
  norm_num

end Additive.SumDiff

end
