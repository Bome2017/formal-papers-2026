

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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic

/-!
# Base-12 Digit Gadget for Sumset–Difference Separation

This file formalizes the base-12 digit gadget from Section 2.1 ("A base-12 digit gadget") of
Haowei Lin and Shanda Li, *Settling the Optimal Exponent Relating Sumsets and Difference Sets*.
Starting from the 6-element seed set `W = {0, 1, 2, 4, 5, 9} ⊂ ℤ`, we verify its integer
difference set `Δ = W - W` and its modular sumset and difference-set images modulo `12`, then
construct the base-12 `j`-digit sets `Y_j ⊆ {0, 1, ..., 12^j - 1}` of size `6^j` and prove
that `Y_j + Y_j` covers all residue classes modulo `12^j` for every `j ≥ 1`.

## Main declarations

- `Additive.SumDiff.seedSet`, `Additive.SumDiff.seedSet_card`,
  `Additive.SumDiff.zero_mem_seedSet`, `Additive.SumDiff.seedSet_subset_Ico`:
  the 6-element seed digit set `W = {0, 1, 2, 4, 5, 9}` inside `[0, 12)`.
- `Additive.SumDiff.seedDiffSet`, `Additive.SumDiff.seedDiffSet_eq`,
  `Additive.SumDiff.mem_seedDiffSet_iff_bounds_ne`:
  the 17-element integer difference set `Δ = W - W` avoiding `-6` and `6`.
- `Additive.SumDiff.zmod_twelve_add_seedSet`, `Additive.SumDiff.zmod_twelve_sub_seedSet`:
  `(W + W) mod 12 = ℤ/12ℤ` and `(W - W) mod 12 = (ℤ/12ℤ) \ {6}`.
- `Additive.SumDiff.gadgetMod`, `Additive.SumDiff.gadgetMod_zero`,
  `Additive.SumDiff.gadgetMod_succ`, `Additive.SumDiff.gadgetMod_pos`:
  the modulus `n_j = 12^j`.
- `Additive.SumDiff.digitEval`, `Additive.SumDiff.gadgetSet`, `Additive.SumDiff.gadgetSet_zero`,
  `Additive.SumDiff.gadgetSet_succ`, `Additive.SumDiff.zero_mem_gadgetSet`,
  `Additive.SumDiff.gadgetSet_nonempty`, `Additive.SumDiff.gadgetSet_bounds`,
  `Additive.SumDiff.card_gadgetSet`:
  base-12 evaluation and the digit gadget `Y_j` of cardinality `6^j`.
- `Additive.SumDiff.zmod_add_gadgetSet_eq_univ`:
  full modular sumset coverage `(Y_j + Y_j) mod n_j = ℤ/n_jℤ` for `j ≥ 1`.
- `Additive.SumDiff.gadgetDiffCount`, `Additive.SumDiff.gadgetDiffCount_zero`,
  `Additive.SumDiff.gadgetDiffCount_one`:
  modular difference-set size `t_j = |(Y_j - Y_j) mod n_j|` with `t_0 = 1` and `t_1 = 11`.

## Source correspondence

From `main.tex` (`arXiv:2607.27199`, lines 189–241):
- Seed set `W` and difference set `Δ`: `Additive.SumDiff.seedSet`,
  `Additive.SumDiff.seedDiffSet`, `Additive.SumDiff.seedDiffSet_eq`,
  `Additive.SumDiff.mem_seedDiffSet_iff_bounds_ne`.
- `\label{eq:seed}`: `Additive.SumDiff.zmod_twelve_add_seedSet`,
  `Additive.SumDiff.zmod_twelve_sub_seedSet`.
- Modulus `n_j` and gadget `Y_j`: `Additive.SumDiff.gadgetMod`, `Additive.SumDiff.digitEval`,
  `Additive.SumDiff.gadgetSet`, `Additive.SumDiff.gadgetSet_zero`,
  `Additive.SumDiff.gadgetSet_succ`, `Additive.SumDiff.gadgetSet_bounds`.
- `\label{eq:Ysize}`: `Additive.SumDiff.card_gadgetSet`.
- `\label{lem:full-sum}`: `Additive.SumDiff.zmod_add_gadgetSet_eq_univ`.
- Modular difference count `t_j`: `Additive.SumDiff.gadgetDiffCount`,
  `Additive.SumDiff.gadgetDiffCount_zero`, `Additive.SumDiff.gadgetDiffCount_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Additive.SumDiff

/-! ### Seed digit set `W` and difference set `Δ` -/

/-- The 6-element base-12 seed digit set `W = {0, 1, 2, 4, 5, 9} ⊂ ℤ`. -/
def seedSet : Finset ℤ := {0, 1, 2, 4, 5, 9}

/-- Definitional unfolding of `Additive.SumDiff.seedSet`. -/
theorem seedSet_def : seedSet = {0, 1, 2, 4, 5, 9} := rfl

/-- The seed digit set has cardinality `6`. -/
theorem seedSet_card : #seedSet = 6 := by decide

/-- Zero belongs to the seed digit set. -/
theorem zero_mem_seedSet : (0 : ℤ) ∈ seedSet := by decide

/-- Every element of `seedSet` lies in `[0, 12)`. -/
theorem seedSet_subset_Ico : ∀ w ∈ seedSet, 0 ≤ w ∧ w < 12 := by decide

/-- The integer difference set `Δ = W - W` of the seed digit set. -/
def seedDiffSet : Finset ℤ := seedSet - seedSet

/-- Definitional unfolding of `Additive.SumDiff.seedDiffSet`. -/
theorem seedDiffSet_def : seedDiffSet = seedSet - seedSet := rfl

/-- Explicit enumeration of the 17-element difference set `Δ = W - W`. -/
theorem seedDiffSet_eq :
    seedDiffSet = {-9, -8, -7, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9} := by
  decide

/-- Membership in `seedDiffSet` is equivalent to lying in `[-9, 9]` and avoiding `-6` and `6`. -/
theorem mem_seedDiffSet_iff_bounds_ne {x : ℤ} :
    x ∈ seedDiffSet ↔ -9 ≤ x ∧ x ≤ 9 ∧ x ≠ -6 ∧ x ≠ 6 := by
  rw [seedDiffSet_eq]
  simp only [mem_insert, mem_singleton]
  omega

/-- The sumset `W + W` covers every residue class modulo `12`. -/
theorem zmod_twelve_add_seedSet :
    (seedSet + seedSet).image ((↑) : ℤ → ZMod 12) = Finset.univ := by
  decide

/-- The difference set `W - W` covers every residue class modulo `12` except `6`. -/
theorem zmod_twelve_sub_seedSet :
    (seedSet - seedSet).image ((↑) : ℤ → ZMod 12) = Finset.univ.erase 6 := by
  decide

/-! ### Base-12 modulus `n_j`, evaluation map, and digit gadget `Y_j` -/

/-- The base-12 modulus `n_j = 12 ^ j`. -/
def gadgetMod (j : ℕ) : ℕ := 12 ^ j

/-- Definitional unfolding of `Additive.SumDiff.gadgetMod`. -/
theorem gadgetMod_def (j : ℕ) : gadgetMod j = 12 ^ j := rfl

/-- At `j = 0`, the gadget modulus equals `1`. -/
@[simp]
theorem gadgetMod_zero : gadgetMod 0 = 1 := rfl

/-- At `j = 1`, the gadget modulus equals `12`. -/
theorem gadgetMod_one : gadgetMod 1 = 12 := rfl

/-- Recurrence `n_{j + 1} = 12 * n_j` for the base-12 modulus. -/
theorem gadgetMod_succ (j : ℕ) : gadgetMod (j + 1) = 12 * gadgetMod j := by
  rw [gadgetMod, pow_succ', gadgetMod]

/-- The gadget modulus `12 ^ j` is strictly positive for all `j : ℕ`. -/
theorem gadgetMod_pos (j : ℕ) : 0 < gadgetMod j := by
  rw [gadgetMod]
  exact Nat.pow_pos (by decide)

/-- The gadget modulus `gadgetMod j` is nonzero for every `j : ℕ`. -/
instance instNeZeroGadgetMod (j : ℕ) : NeZero (gadgetMod j) :=
  ⟨(gadgetMod_pos j).ne'⟩

/-- Base-12 integer evaluation of a `j`-tuple of digits `w : Fin j → ℤ`. -/
def digitEval (j : ℕ) (w : Fin j → ℤ) : ℤ :=
  ∑ i : Fin j, w i * 12 ^ (i : ℕ)

/-- Definitional unfolding of `Additive.SumDiff.digitEval`. -/
theorem digitEval_def (j : ℕ) (w : Fin j → ℤ) :
    digitEval j w = ∑ i : Fin j, w i * 12 ^ (i : ℕ) := rfl

/-- Evaluating a `0`-tuple of digits yields `0`. -/
@[simp]
theorem digitEval_zero (w : Fin 0 → ℤ) : digitEval 0 w = 0 := by
  simp [digitEval]

/-- Prepending a least-significant digit `a` to `w` shifts `digitEval` by `a + 12 * ·`. -/
theorem digitEval_cons {j : ℕ} (a : ℤ) (w : Fin j → ℤ) :
    digitEval (j + 1) (Fin.cons a w) = a + 12 * digitEval j w := by
  rw [digitEval, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one]
  congr 1
  rw [digitEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.cons_succ, Fin.val_succ, pow_succ', mul_left_comm]

/-- The base-12 `j`-digit gadget `Y_j = { ∑_{i=0}^{j-1} w_i 12^i : w_i ∈ W }`. -/
def gadgetSet (j : ℕ) : Finset ℤ :=
  (Fintype.piFinset fun _ : Fin j ↦ seedSet).image (digitEval j)

/-- Definitional unfolding of `Additive.SumDiff.gadgetSet`. -/
theorem gadgetSet_def (j : ℕ) :
    gadgetSet j = (Fintype.piFinset fun _ : Fin j ↦ seedSet).image (digitEval j) := rfl

/-- Characterization of membership in `gadgetSet j` via base-12 `seedSet` digit tuples. -/
theorem mem_gadgetSet {j : ℕ} {y : ℤ} :
    y ∈ gadgetSet j ↔ ∃ w : Fin j → ℤ, (∀ i, w i ∈ seedSet) ∧ digitEval j w = y := by
  simp only [gadgetSet, mem_image, Fintype.mem_piFinset]

/-- At `j = 0`, the gadget set is the singleton `{0}`. -/
@[simp]
theorem gadgetSet_zero : gadgetSet 0 = {0} := by
  ext y
  simp only [gadgetSet, mem_image, Fintype.mem_piFinset, digitEval_zero, mem_singleton]
  constructor
  · rintro ⟨w, -, rfl⟩
    rfl
  · rintro rfl
    exact ⟨finZeroElim, fun i ↦ Fin.elim0 i, rfl⟩

/-- Recursive base-12 decomposition `Y_{j + 1} = W + 12 * Y_j`. -/
theorem gadgetSet_succ (j : ℕ) :
    gadgetSet (j + 1) = seedSet + (gadgetSet j).image (12 * ·) := by
  ext y
  simp only [gadgetSet, mem_image, Fintype.mem_piFinset, mem_add]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w 0, hw 0, 12 * digitEval j (fun i ↦ w i.succ),
      ⟨digitEval j (fun i ↦ w i.succ), ⟨fun i ↦ w i.succ, fun i ↦ hw i.succ, rfl⟩, rfl⟩, ?_⟩
    have hcons : Fin.cons (w 0) (fun i ↦ w i.succ) = w := by
      ext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    simpa [hcons] using (digitEval_cons (w 0) (fun i ↦ w i.succ)).symm
  · rintro ⟨a, ha, t, ⟨z, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    refine ⟨Fin.cons a u, fun i ↦ Fin.cases ha hu i, ?_⟩
    exact digitEval_cons a u

/-- At `j = 1`, the gadget set coincides with the seed set `W`. -/
theorem gadgetSet_one : gadgetSet 1 = seedSet := by
  rw [gadgetSet_succ, gadgetSet_zero, image_singleton, mul_zero, singleton_zero, add_zero]

/-- Zero belongs to `gadgetSet j` for every `j : ℕ`. -/
theorem zero_mem_gadgetSet (j : ℕ) : (0 : ℤ) ∈ gadgetSet j := by
  refine mem_image.mpr ⟨fun _ ↦ 0, Fintype.mem_piFinset.mpr fun _ ↦ zero_mem_seedSet, ?_⟩
  simp [digitEval]

/-- The gadget set `gadgetSet j` is nonempty for every `j : ℕ`. -/
theorem gadgetSet_nonempty (j : ℕ) : (gadgetSet j).Nonempty :=
  ⟨0, zero_mem_gadgetSet j⟩

/-- Every element of `gadgetSet j` lies in `[0, n_j)`. -/
theorem gadgetSet_bounds {j : ℕ} {y : ℤ} (hy : y ∈ gadgetSet j) :
    0 ≤ y ∧ y < (gadgetMod j : ℤ) := by
  induction j generalizing y with
  | zero =>
    rw [gadgetSet_zero, mem_singleton] at hy
    subst hy
    simp [gadgetMod_zero]
  | succ j ih =>
    rw [gadgetSet_succ, mem_add] at hy
    obtain ⟨w, hw, t, ht, rfl⟩ := hy
    rw [mem_image] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    have hw' := seedSet_subset_Ico w hw
    have hu' := ih hu
    rw [gadgetMod_succ, Nat.cast_mul, Nat.cast_ofNat]
    omega

/-- The gadget set `Y_j` has exact cardinality `6 ^ j`. -/
theorem card_gadgetSet (j : ℕ) : #(gadgetSet j) = 6 ^ j := by
  induction j with
  | zero =>
    rw [gadgetSet_zero, card_singleton, pow_zero]
  | succ j ih =>
    have himg : gadgetSet (j + 1) = (seedSet ×ˢ gadgetSet j).image fun p ↦ p.1 + 12 * p.2 := by
      rw [gadgetSet_succ]
      ext y
      simp only [mem_add, mem_image, mem_product, Prod.exists]
      constructor
      · rintro ⟨a, ha, t, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨a, u, ⟨ha, hu⟩, rfl⟩
      · rintro ⟨a, u, ⟨ha, hu⟩, rfl⟩
        exact ⟨a, ha, 12 * u, ⟨u, hu, rfl⟩, rfl⟩
    have hinj : Set.InjOn (fun p : ℤ × ℤ ↦ p.1 + 12 * p.2) ↑(seedSet ×ˢ gadgetSet j) := by
      rintro ⟨a₁, u₁⟩ h₁ ⟨a₂, u₂⟩ h₂ hEq
      dsimp only at hEq
      simp only [coe_product, Set.mem_prod, mem_coe] at h₁ h₂
      have ha₁ := seedSet_subset_Ico a₁ h₁.1
      have ha₂ := seedSet_subset_Ico a₂ h₂.1
      ext <;> omega
    rw [himg, card_image_of_injOn hinj, card_product, seedSet_card, ih, pow_succ']

/-! ### Full modular sumset coverage and difference-set counts -/

/-- For every `j ≥ 1`, `Y_j + Y_j` covers every residue class modulo `n_j = 12 ^ j`. -/
theorem zmod_add_gadgetSet_eq_univ {j : ℕ} (hj : 1 ≤ j) :
    (gadgetSet j + gadgetSet j).image ((↑) : ℤ → ZMod (gadgetMod j)) = Finset.univ := by
  induction j, hj using Nat.le_induction with
  | base =>
    change (gadgetSet 1 + gadgetSet 1).image ((↑) : ℤ → ZMod 12) = Finset.univ
    rw [gadgetSet_one]
    exact zmod_twelve_add_seedSet
  | succ j hj ih =>
    rw [eq_univ_iff_forall]
    intro x
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective x
    have hc12 : (c : ZMod 12) ∈ (seedSet + seedSet).image ((↑) : ℤ → ZMod 12) := by
      rw [zmod_twelve_add_seedSet]
      exact mem_univ _
    rw [mem_image] at hc12
    obtain ⟨s, hs, hsc⟩ := hc12
    rw [mem_add] at hs
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hsc
    obtain ⟨q, hq⟩ := hsc
    have hq_mod : (q : ZMod (gadgetMod j)) ∈
        (gadgetSet j + gadgetSet j).image ((↑) : ℤ → ZMod (gadgetMod j)) := by
      rw [ih]
      exact mem_univ _
    rw [mem_image] at hq_mod
    obtain ⟨t, ht, htq⟩ := hq_mod
    rw [mem_add] at ht
    obtain ⟨u, hu, v, hv, rfl⟩ := ht
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at htq
    obtain ⟨r, hr⟩ := htq
    have hy₁ : a + 12 * u ∈ gadgetSet (j + 1) := by
      rw [gadgetSet_succ]
      exact mem_add.mpr ⟨a, ha, 12 * u, mem_image_of_mem _ hu, rfl⟩
    have hy₂ : b + 12 * v ∈ gadgetSet (j + 1) := by
      rw [gadgetSet_succ]
      exact mem_add.mpr ⟨b, hb, 12 * v, mem_image_of_mem _ hv, rfl⟩
    refine mem_image.mpr ⟨(a + 12 * u) + (b + 12 * v), add_mem_add hy₁ hy₂, ?_⟩
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨r, ?_⟩
    rw [gadgetMod_succ, Nat.cast_mul, Nat.cast_ofNat]
    change c - (a + b) = 12 * q at hq
    have hc_eq : c = a + b + 12 * q := by omega
    have hq_eq : q = u + v + (gadgetMod j : ℤ) * r := by omega
    rw [hc_eq, hq_eq, mul_add, mul_add, ← mul_assoc]
    omega

/-- The modular difference-set size `t_j = |(Y_j - Y_j) mod n_j|`. -/
def gadgetDiffCount (j : ℕ) : ℕ :=
  #((gadgetSet j - gadgetSet j).image ((↑) : ℤ → ZMod (gadgetMod j)))

/-- Definitional unfolding of `Additive.SumDiff.gadgetDiffCount`. -/
theorem gadgetDiffCount_def (j : ℕ) :
    gadgetDiffCount j = #((gadgetSet j - gadgetSet j).image ((↑) : ℤ → ZMod (gadgetMod j))) :=
  rfl

/-- At `j = 0`, the modular difference count equals `1`. -/
theorem gadgetDiffCount_zero : gadgetDiffCount 0 = 1 := by
  rw [gadgetDiffCount, gadgetSet_zero, singleton_sub_singleton, sub_self, image_singleton,
    Int.cast_zero, card_singleton]

/-- At `j = 1`, the modular difference count equals `11`. -/
theorem gadgetDiffCount_one : gadgetDiffCount 1 = 11 := by
  rw [gadgetDiffCount]
  change #((gadgetSet 1 - gadgetSet 1).image ((↑) : ℤ → ZMod 12)) = 11
  rw [gadgetSet_one, zmod_twelve_sub_seedSet, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]

end Additive.SumDiff
