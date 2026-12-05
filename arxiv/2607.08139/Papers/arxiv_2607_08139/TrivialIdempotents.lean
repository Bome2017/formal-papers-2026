module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Bhabani Lama, Suhas B N,
   "Invertibility of Anticommutator and Commutators of Higher Degree of n-potent Elements",
   arXiv:2607.08139 (2026-07-09), https://arxiv.org/abs/2607.08139. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2607_08139.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Rings with Only Trivial Idempotents and 2x2 Matrix Rings

This module formalizes Section 2, part 2 of `arXiv:2607.08139`, studying `n`-potent elements,
higher-degree anticommutators, and higher-degree commutators over rings with only trivial
idempotents and over `2 × 2` matrix rings over commutative rings with only trivial idempotents.

## Main declarations

- `Papers.arxiv_2607_08139.eq_zero_or_isUnit_of_isNPotent`: in a ring with only trivial idempotents,
  every `n`-potent element (`2 ≤ n`) is either `0` or a unit.
- `Papers.arxiv_2607_08139.hasNoGenuineTripotents_of_onlyTrivialIdempotents`: a ring with only
  trivial idempotents has no genuine tripotents.
- `Papers.arxiv_2607_08139.not_isUnit_higherAnticommutator_one_tripotent`,
  `Papers.arxiv_2607_08139.not_isUnit_higherAnticommutator_one_of_pow_pred_ne_one`,
  `Papers.arxiv_2607_08139.isUnit_higherAnticommutator_one_iff`: invertibility criteria for
  higher-degree anticommutators involving `1`.
- `Papers.arxiv_2607_08139.higherAnticommutator_eq_zero_not_isUnit`,
  `Papers.arxiv_2607_08139.higherAnticommutator_one_one_iff`,
  `Papers.arxiv_2607_08139.higherAnticommutator_neg_one_neg_one_iff`,
  `Papers.arxiv_2607_08139.higherAnticommutator_neg_one_one_not_isUnit`,
  `Papers.arxiv_2607_08139.higherAnticommutator_units_iff`: five-case
  invertibility classification of `higherAnticommutator a b n` (stated in the source over rings
  with only trivial idempotents and generalized here to arbitrary rings).
- `Papers.arxiv_2607_08139.det_eq_zero_or_isUnit_of_isNPotent_matrix`,
  `Papers.arxiv_2607_08139.det_eq_zero_or_isUnit_of_isNPotent_matrix_fin_two`: determinants of
  `n`-potent matrices over a commutative ring with only trivial idempotents are `0` or units.
- `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_zero_iff`,
  `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_unit_equiv`,
  `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_both_unit_equiv`,
  `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_zero_unit_equiv`,
  `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_unit_zero_part_a`,
  `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_unit_zero_part_b`,
  `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_unit_zero_part_b_counterexample`:
  invertibility criteria relating `<A, B>_3`, `[A, B]_3^R`, and `[A, B]_3^L` for tripotents in
  `Matrix (Fin 2) (Fin 2) S`, including the repaired part (4)(b) and a `ZMod 3` counterexample to
  the literal `-B ^ 3` wording.
- `Papers.arxiv_2607_08139.witness_zmod_thirteen_part_five`,
  `Papers.arxiv_2607_08139.witness_zmod_six_not_pow_pred_one`,
  `Papers.arxiv_2607_08139.witness_zmod_thirteen_unity_isUnit`,
  `Papers.arxiv_2607_08139.witness_matrix_fin_two_rat_det_zero_units`,
  `Papers.arxiv_2607_08139.witness_matrix_fin_two_rat_det_both_units`,
  `Papers.arxiv_2607_08139.witness_matrix_fin_two_rat_det_zero_unit`: non-vacuity witnesses on
  concrete finite rings, `ℚ`, and `Matrix (Fin 2) (Fin 2) ℚ`.

## Source correspondence

- `main.tex` (`arXiv:2607.08139`):
  - `\label{LEM: n-potents in rings with only trivial idempotents}`:
    `Papers.arxiv_2607_08139.eq_zero_or_isUnit_of_isNPotent`.
  - `\label{Cor: Ring with only trivial idempotents has no genuine tripotents}`:
    `Papers.arxiv_2607_08139.hasNoGenuineTripotents_of_onlyTrivialIdempotents`.
  - `\label{LEM: Commutators and Anticommutators that include Unity}`:
    `Papers.arxiv_2607_08139.not_isUnit_higherAnticommutator_one_tripotent`,
    `Papers.arxiv_2607_08139.not_isUnit_higherAnticommutator_one_of_pow_pred_ne_one`,
    `Papers.arxiv_2607_08139.isUnit_higherAnticommutator_one_iff`.
  - `\label{THM: Commutators and Anticommutators in Rings with only trivial idempotents}`:
    `Papers.arxiv_2607_08139.higherAnticommutator_eq_zero_not_isUnit`,
    `Papers.arxiv_2607_08139.higherAnticommutator_one_one_iff`,
    `Papers.arxiv_2607_08139.higherAnticommutator_neg_one_neg_one_iff`,
    `Papers.arxiv_2607_08139.higherAnticommutator_neg_one_one_not_isUnit`,
    `Papers.arxiv_2607_08139.higherAnticommutator_units_iff` (generalized by dropping hypotheses
    unused in the proof, notably `OnlyTrivialIdempotents S` and `a, b ≠ ±1` in part (5)).
  - `\label{THM: Commutators and Anticommutators in matrix rings over Rings with only trivial`
    `idempotents}` (see `README.md#formalization-notes` for details on Theorem 2.17):
    `Papers.arxiv_2607_08139.det_eq_zero_or_isUnit_of_isNPotent_matrix`,
    `Papers.arxiv_2607_08139.det_eq_zero_or_isUnit_of_isNPotent_matrix_fin_two`,
    `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_zero_iff`,
    `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_unit_equiv`,
    `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_both_unit_equiv`,
    `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_zero_unit_equiv`,
    `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_unit_zero_part_a`,
    `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_unit_zero_part_b`,
    `Papers.arxiv_2607_08139.matrix_fin_two_tripotent_det_unit_zero_part_b_counterexample`.
-/

public section

namespace Papers.arxiv_2607_08139

/-! ### `n`-Potents and Genuine Tripotents in Rings with Only Trivial Idempotents -/

/-- In a ring with only trivial idempotents, every `n`-potent element (`2 ≤ n`) is either `0`
or a unit. -/
theorem eq_zero_or_isUnit_of_isNPotent {S : Type*} [Ring S] (hS : OnlyTrivialIdempotents S)
    {x : S} {n : ℕ} (hn : 2 ≤ n) (hx : IsNPotent x n) : x = 0 ∨ IsUnit x := by
  rcases (onlyTrivialIdempotents_iff S).mp hS (x ^ (n - 1))
      (hx.pow_pred_isIdempotentElem hn) with h0 | h1
  · left
    rw [← hx.pow_pred_mul_self (by omega), h0, zero_mul]
  · right
    refine ⟨⟨x, x ^ (n - 2), ?_, ?_⟩, rfl⟩
    · rw [← pow_succ', show n - 2 + 1 = n - 1 by omega, h1]
    · rw [← pow_succ, show n - 2 + 1 = n - 1 by omega, h1]

/-- Any ring with only trivial idempotents has no genuine tripotents. -/
theorem hasNoGenuineTripotents_of_onlyTrivialIdempotents {S : Type*} [Ring S]
    (hS : OnlyTrivialIdempotents S) : HasNoGenuineTripotents S := by
  rw [hasNoGenuineTripotents_iff]
  intro r hr
  rw [isGenuineTripotent_iff] at hr
  rcases hr with ⟨hr3, hr_idem, _, hr2⟩
  have hnt : IsNPotent r 3 := (isNPotent_iff r 3).mpr hr3
  rcases eq_zero_or_isUnit_of_isNPotent hS (by omega) hnt with rfl | hu
  · exact hr_idem IsIdempotentElem.zero
  · exact hr2 (hnt.pow_pred_eq_one_of_isUnit (by omega) hu)

/-! ### Anticommutators Involving Unity -/

private lemma isUnit_higherAnticommutator_one_iff_of_two_le {S : Type*} [Ring S] {n : ℕ}
    (hn : 2 ≤ n) {x : S} (hx : IsNPotent x n) :
    IsUnit (higherAnticommutator 1 x n) ↔
      IsUnit x ∧ IsUnit (1 + x) ∧ IsUnit (∑ k ∈ Finset.range (n - 1), (1 + x) ^ k) := by
  rw [higherAnticommutator_eq_factor_geomSum hn (IsNPotent.one n) hx, add_sub_cancel_left]
  have hcomm1 : Commute (1 + x) x := (Commute.one_left x).add_left (Commute.refl x)
  have hcomm2 : Commute ((1 + x) * x) (∑ k ∈ Finset.range (n - 1), (1 + x) ^ k) :=
    (Commute.sum_right _ _ _ fun k _ ↦ (Commute.refl (1 + x)).pow_right k).mul_left
      (Commute.sum_right _ _ _ fun k _ ↦ (hcomm1.symm).pow_right k)
  rw [hcomm2.isUnit_mul_iff, hcomm1.isUnit_mul_iff]
  tauto

/-- If `x ≠ 1` is tripotent in a ring `S`, then `higherAnticommutator 1 x 3` is not a unit. -/
theorem not_isUnit_higherAnticommutator_one_tripotent {S : Type*} [Ring S] {x : S}
    (hx : IsNPotent x 3) (hx1 : x ≠ 1) : ¬ IsUnit (higherAnticommutator 1 x 3) := by
  intro hu
  obtain ⟨hux, hu1x, _⟩ := (isUnit_higherAnticommutator_one_iff_of_two_le (by omega) hx).mp hu
  have hzero : x * ((x - 1) * (1 + x)) = 0 := by
    have hx3 : x ^ 3 = x := hx.eq
    calc
      x * ((x - 1) * (1 + x)) = x ^ 3 - x := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hx3
  have h1 : (x - 1) * (1 + x) = 0 := hux.mul_right_eq_zero.mp hzero
  have h2 : x - 1 = 0 := hu1x.mul_left_eq_zero.mp h1
  exact hx1 (sub_eq_zero.mp h2)

/-- If `4 ≤ n` and `x` is `n`-potent with `x ^ (n - 1) ≠ 1`, then `higherAnticommutator 1 x n` is
not a unit. -/
theorem not_isUnit_higherAnticommutator_one_of_pow_pred_ne_one {S : Type*} [Ring S] {n : ℕ}
    (hn : 4 ≤ n) {x : S} (hx : IsNPotent x n) (hxpow : x ^ (n - 1) ≠ 1) :
    ¬ IsUnit (higherAnticommutator 1 x n) := by
  intro hu
  obtain ⟨hux, _, _⟩ := (isUnit_higherAnticommutator_one_iff_of_two_le (by omega) hx).mp hu
  exact hxpow (hx.pow_pred_eq_one_of_isUnit (by omega) hux)

/-- For `4 ≤ n` and an `n`-potent `x`, `higherAnticommutator 1 x n` is a unit if and only if
`x`, `1 + x`, and `∑ k ∈ Finset.range (n - 1), (1 + x) ^ k` are units. -/
theorem isUnit_higherAnticommutator_one_iff {S : Type*} [Ring S] {n : ℕ} (hn : 4 ≤ n)
    {x : S} (hx : IsNPotent x n) :
    IsUnit (higherAnticommutator 1 x n) ↔
      IsUnit x ∧ IsUnit (1 + x) ∧ IsUnit (∑ k ∈ Finset.range (n - 1), (1 + x) ^ k) :=
  isUnit_higherAnticommutator_one_iff_of_two_le (by omega) hx

/-! ### Higher Anticommutators in General Rings (Five-Case Classification) -/

/-- In a nontrivial ring `S`, if `a = 0 ∨ b = 0` and `2 ≤ n`, then
`higherAnticommutator a b n = 0` and is not a unit. -/
theorem higherAnticommutator_eq_zero_not_isUnit {S : Type*} [Ring S] [Nontrivial S]
    {n : ℕ} (hn : 2 ≤ n) {a b : S} (hab : a = 0 ∨ b = 0) :
    higherAnticommutator a b n = 0 ∧ ¬ IsUnit (higherAnticommutator a b n) := by
  have h0 : higherAnticommutator a b n = 0 := by
    rcases hab with rfl | rfl
    · exact higherAnticommutator_zero_left b (by omega)
    · exact higherAnticommutator_zero_right a (by omega)
  exact ⟨h0, by rw [h0]; exact not_isUnit_zero⟩

/-- In any ring `S`, if `a = 1` and `b = 1`, then `higherAnticommutator a b n` is a unit if and
only if `(2 ^ n - 2 : ℤ)` is a unit in `S`. -/
theorem higherAnticommutator_one_one_iff {S : Type*} [Ring S] {n : ℕ} {a b : S}
    (ha1 : a = 1) (hb1 : b = 1) :
    IsUnit (higherAnticommutator a b n) ↔ IsUnit ((2 ^ n - 2 : ℤ) : S) := by
  subst ha1 hb1
  have hval : higherAnticommutator (1 : S) 1 n = ((2 ^ n - 2 : ℤ) : S) := by
    rw [higherAnticommutator_def, one_pow, one_add_one_eq_two]
    push_cast
    rw [sub_sub, one_add_one_eq_two]
  rw [hval]

/-- In any ring `S`, for `2 ≤ n`, `a` `n`-potent with `a = -1`, and `b = -1`,
`higherAnticommutator a b n` is a unit if and only if `(2 - 2 ^ n : ℤ)` is a unit when `Odd n`,
and `(2 ^ n + 2 : ℕ)` is a unit when `Even n`. -/
theorem higherAnticommutator_neg_one_neg_one_iff {S : Type*} [Ring S] {n : ℕ} (hn : 2 ≤ n)
    {a b : S} (ha : IsNPotent a n) (ha1 : a = -1) (hb1 : b = -1) :
    IsUnit (higherAnticommutator a b n) ↔
      if Odd n then IsUnit ((2 - 2 ^ n : ℤ) : S) else IsUnit ((2 ^ n + 2 : ℕ) : S) := by
  subst ha1 hb1
  split_ifs with hodd
  · have hval : higherAnticommutator (-1 : S) (-1) n = ((2 - 2 ^ n : ℤ) : S) := by
      rw [higherAnticommutator_def, hodd.neg_one_pow,
        show (-1 + -1 : S) = -(2 : S) by rw [← neg_add, one_add_one_eq_two], hodd.neg_pow]
      push_cast
      rw [sub_neg_eq_add, sub_neg_eq_add, add_assoc, one_add_one_eq_two, add_comm,
        ← sub_eq_add_neg]
    rw [hval]
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    have hneg1 : (-1 : S) = 1 := by
      rw [← ha.eq, heven.neg_one_pow]
    have h2zero : (2 : S) = 0 := by
      calc
        (2 : S) = 1 + 1 := (one_add_one_eq_two).symm
        _ = 1 + -1 := by rw [hneg1]
        _ = 0 := add_neg_cancel 1
    have h2pow : (2 : S) ^ n = 0 := by
      rw [h2zero, zero_pow (by omega)]
    have hval : higherAnticommutator (-1 : S) (-1) n = 0 := by
      rw [higherAnticommutator_def, heven.neg_one_pow,
        show (-1 + -1 : S) = -(2 : S) by rw [← neg_add, one_add_one_eq_two],
        heven.neg_pow, h2pow, zero_sub]
      calc
        -(1 : S) - 1 = -(1 + 1) := by abel
        _ = -(2 : S) := by rw [one_add_one_eq_two]
        _ = 0 := by rw [h2zero, neg_zero]
    have hrhs : ((2 ^ n + 2 : ℕ) : S) = 0 := by
      push_cast
      rw [h2pow, h2zero, add_zero]
    rw [hval, hrhs]

/-- In a nontrivial ring `S`, if `2 ≤ n` and `a, b` are `n`-potent with
`(a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = -1)`, then `higherAnticommutator a b n = 0` and is not a
unit. -/
theorem higherAnticommutator_neg_one_one_not_isUnit {S : Type*} [Ring S] [Nontrivial S]
    {n : ℕ} (hn : 2 ≤ n) {a b : S} (ha : IsNPotent a n) (hb : IsNPotent b n)
    (hab : (a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = -1)) :
    higherAnticommutator a b n = 0 ∧ ¬ IsUnit (higherAnticommutator a b n) := by
  have hadd : a + b = 0 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact neg_add_cancel 1
    · exact add_neg_cancel 1
  have h0 : higherAnticommutator a b n = 0 := by
    rw [higherAnticommutator_eq_of_isNPotent hn ha hb, hadd, zero_mul]
  exact ⟨h0, by rw [h0]; exact not_isUnit_zero⟩

/-- In any ring `S`, if `a` and `b` are `n`-potent units (`2 ≤ n`), then
`higherAnticommutator a b n` is a unit if and only if `a + b` and
`1 + higherAnticommutator a b (n - 1)` are units. -/
theorem higherAnticommutator_units_iff {S : Type*} [Ring S] {n : ℕ} (hn : 2 ≤ n) {a b : S}
    (ha : IsNPotent a n) (hb : IsNPotent b n) (hua : IsUnit a) (hub : IsUnit b) :
    IsUnit (higherAnticommutator a b n) ↔
      IsUnit (a + b) ∧ IsUnit (1 + higherAnticommutator a b (n - 1)) := by
  have hap : a ^ (n - 1) = 1 := ha.pow_pred_eq_one_of_isUnit (by omega) hua
  have hbp : b ^ (n - 1) = 1 := hb.pow_pred_eq_one_of_isUnit (by omega) hub
  have hid : 1 + higherAnticommutator a b (n - 1) = (a + b) ^ (n - 1) - 1 := by
    rw [higherAnticommutator_def, hap, hbp]
    abel
  rw [higherAnticommutator_eq_of_isNPotent hn ha hb, hid]
  have hcomm : Commute (a + b) ((a + b) ^ (n - 1) - 1) :=
    (Commute.refl (a + b)).pow_right (n - 1) |>.sub_right (Commute.one_right _)
  exact hcomm.isUnit_mul_iff

/-! ### `2 × 2` Matrix Rings over Commutative Rings with Only Trivial Idempotents -/

private lemma isUnit_and_isUnit_of_isUnit_mul {M : Type*} [Monoid M] {x y : M}
    (h1 : IsUnit (x * y)) (h2 : IsUnit (y * x)) : IsUnit x ∧ IsUnit y := by
  obtain ⟨u, hu⟩ := h1.exists_right_inv
  obtain ⟨v, hv⟩ := h2.exists_left_inv
  obtain ⟨w, hw⟩ := h2.exists_right_inv
  obtain ⟨z, hz⟩ := h1.exists_left_inv
  exact
    ⟨isUnit_iff_exists_and_exists.mpr
      ⟨⟨y * u, by rw [← mul_assoc, hu]⟩, ⟨v * y, by rw [mul_assoc, hv]⟩⟩,
    isUnit_iff_exists_and_exists.mpr
      ⟨⟨x * w, by rw [← mul_assoc, hw]⟩, ⟨z * x, by rw [mul_assoc, hz]⟩⟩⟩

private lemma isUnit_higherAnticommutator_iff_of_isUnit_add_iff_sub {S : Type*} [Ring S]
    {n : ℕ} (hn : 2 ≤ n) {a b : S} (ha : IsNPotent a n) (hb : IsNPotent b n)
    (hadd : IsUnit (a + b) ↔ IsUnit (a - b)) :
    IsUnit (higherAnticommutator a b n) ↔
      IsUnit (higherRightCommutator a b n) ∧ IsUnit (higherLeftCommutator a b n) := by
  rw [higherAnticommutator_eq_of_isNPotent hn ha hb,
    higherRightCommutator_eq_of_isNPotent ha hb,
    higherLeftCommutator_eq_of_isNPotent ha hb]
  have hcomm : Commute (a + b) ((a + b) ^ (n - 1) - 1) :=
    (Commute.refl (a + b)).pow_right (n - 1) |>.sub_right (Commute.one_right _)
  rw [hcomm.isUnit_mul_iff]
  constructor
  · rintro ⟨hu_add, hu_c⟩
    have hu_sub : IsUnit (a - b) := hadd.mp hu_add
    exact ⟨hu_c.mul hu_sub, hu_sub.mul hu_c⟩
  · rintro ⟨hR, hL⟩
    obtain ⟨hu_sub, hu_c⟩ := isUnit_and_isUnit_of_isUnit_mul hL hR
    exact ⟨hadd.mpr hu_sub, hu_c⟩

private lemma higher_equiv_and_not_of_add_sub_eq {S : Type*} [Ring S] {n : ℕ} (hn : 2 ≤ n)
    {a b X Y : S} (ha : IsNPotent a n) (hb : IsNPotent b n)
    (h1 : (a + b) * (a - b) = X) (h2 : (a - b) * (a + b) = Y) :
    (IsUnit X → IsUnit Y →
      (IsUnit (higherAnticommutator a b n) ↔
        IsUnit (higherRightCommutator a b n) ∧ IsUnit (higherLeftCommutator a b n))) ∧
    (¬ IsUnit X ∨ ¬ IsUnit Y →
      ¬ IsUnit (higherAnticommutator a b n) ∨
        ¬ (IsUnit (higherRightCommutator a b n) ∧ IsUnit (higherLeftCommutator a b n))) := by
  constructor
  · intro hX hY
    obtain ⟨hu_add, hu_sub⟩ := isUnit_and_isUnit_of_isUnit_mul (h1 ▸ hX) (h2 ▸ hY)
    exact isUnit_higherAnticommutator_iff_of_isUnit_add_iff_sub hn ha hb (iff_of_true hu_add hu_sub)
  · intro hXY
    have hnot : ¬ (IsUnit (a + b) ∧ IsUnit (a - b)) := by
      rintro ⟨hu_add, hu_sub⟩
      rcases hXY with hnX | hnY
      · exact hnX (h1 ▸ hu_add.mul hu_sub)
      · exact hnY (h2 ▸ hu_sub.mul hu_add)
    rcases not_and_or.mp hnot with hn_add | hn_sub
    · left
      rw [higherAnticommutator_eq_of_isNPotent hn ha hb]
      have hcomm : Commute (a + b) ((a + b) ^ (n - 1) - 1) :=
        (Commute.refl (a + b)).pow_right (n - 1) |>.sub_right (Commute.one_right _)
      rw [hcomm.isUnit_mul_iff]
      exact fun ⟨h, _⟩ ↦ hn_add h
    · right
      rintro ⟨hR, hL⟩
      rw [higherRightCommutator_eq_of_isNPotent ha hb] at hR
      rw [higherLeftCommutator_eq_of_isNPotent ha hb] at hL
      exact hn_sub (isUnit_and_isUnit_of_isUnit_mul hL hR).1

private lemma det_add_add_det_sub_fin_two {S : Type*} [CommRing S]
    (A B : Matrix (Fin 2) (Fin 2) S) :
    (A + B).det + (A - B).det = 2 * (A.det + B.det) := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.sub_apply]
  ring

private lemma matrix_fin_two_sq_of_det_zero {S : Type*} [CommRing S]
    {B : Matrix (Fin 2) (Fin 2) S} (hdetB : B.det = 0) :
    B ^ 2 = (B 0 0 + B 1 1) • B := by
  rw [Matrix.det_fin_two] at hdetB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  · linear_combination -hdetB
  · ring
  · ring
  · linear_combination -hdetB

private lemma matrix_fin_two_det_add_mul_sub_identity {S : Type*} [CommRing S]
    (A B : Matrix (Fin 2) (Fin 2) S) (hAtr : A 1 1 = -A 0 0) :
    (A + B).det * (A - B).det - (A * B - B * A).det =
      (A.det - B.det) ^ 2 + A.det * (B 0 0 + B 1 1) ^ 2 := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.isValue, hAtr]
  ring

private lemma matrix_fin_two_field_det_unit_zero {k : Type*} [Field k]
    {A B : Matrix (Fin 2) (Fin 2) k} (hA : A ^ 2 = 1) (hB : IsNPotent B 3) (hdetB : B.det = 0) :
    (IsUnit (higherLeftCommutator A B 2) → IsUnit (A + B) ∧ IsUnit (A - B)) ∧
    (¬ IsUnit (higherLeftCommutator A B 2) →
      ¬ IsUnit (higherAnticommutator A B 3) ∨
        ¬ (IsUnit (higherRightCommutator A B 3) ∧ IsUnit (higherLeftCommutator A B 3))) := by
  have hA3 : IsNPotent A 3 := by
    rw [isNPotent_iff, pow_succ, hA, one_mul]
  have h00 : A 0 0 * A 0 0 + A 0 1 * A 1 0 = 1 := by
    simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hA 0) 0
  have h01 : A 0 1 * (A 0 0 + A 1 1) = 0 := by
    have h := congr_fun (congr_fun hA 0) 1
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, not_false_eq_true] at h
    linear_combination h
  have h10 : A 1 0 * (A 0 0 + A 1 1) = 0 := by
    have h := congr_fun (congr_fun hA 1) 0
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.one_apply_ne,
      ne_eq, one_ne_zero, not_false_eq_true] at h
    linear_combination h
  have h11 : A 1 0 * A 0 1 + A 1 1 * A 1 1 = 1 := by
    simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hA 1) 1
  by_cases htr : A 0 0 + A 1 1 = 0
  · have hAtr : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right htr
    have hAdet : A.det = -1 := by
      rw [Matrix.det_fin_two, hAtr]
      linear_combination -h00
    by_cases hB0 : B = 0
    · subst hB0
      have hc0 : higherLeftCommutator A 0 2 = 0 := by
        rw [higherLeftCommutator_two, mul_zero, zero_mul, sub_zero]
      have ha0 : higherAnticommutator A 0 3 = 0 := higherAnticommutator_zero_right A (by omega)
      refine ⟨fun hu ↦ by exfalso; rw [hc0] at hu; exact not_isUnit_zero hu, fun _ ↦ ?_⟩
      left
      rw [ha0]
      exact not_isUnit_zero
    · have hB2 : B ^ 2 = (B 0 0 + B 1 1) • B := matrix_fin_two_sq_of_det_zero hdetB
      have hB3 : B ^ 3 = (B 0 0 + B 1 1) ^ 2 • B := by
        rw [pow_succ, hB2, smul_mul_assoc, ← pow_two, hB2, smul_smul, ← pow_two]
      have hBtr_smul : ((B 0 0 + B 1 1) ^ 2 - 1) • B = 0 := by
        rw [sub_smul, one_smul, ← hB3, hB.eq, sub_self]
      have hBtr : (B 0 0 + B 1 1) ^ 2 = 1 := by
        have hij : ∃ i j : Fin 2, B i j ≠ 0 := by
          by_contra h
          push Not at h
          apply hB0
          ext i j
          exact h i j
        obtain ⟨i, j, hij⟩ := hij
        have hcomp : ((B 0 0 + B 1 1) ^ 2 - 1) * B i j = 0 := by
          simpa [Matrix.smul_apply, smul_eq_mul] using congr_fun (congr_fun hBtr_smul i) j
        exact sub_eq_zero.mp ((mul_eq_zero.mp hcomp).resolve_right hij)
      have hdet_eq : (A + B).det * (A - B).det = (higherLeftCommutator A B 2).det := by
        rw [higherLeftCommutator_two]
        have hid := matrix_fin_two_det_add_mul_sub_identity A B hAtr
        rw [hAdet, hdetB, hBtr] at hid
        linear_combination hid
      constructor
      · intro hu
        have hne : (higherLeftCommutator A B 2).det ≠ 0 :=
          (Matrix.isUnit_iff_isUnit_det _ |>.mp hu).ne_zero
        rw [← hdet_eq] at hne
        exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (left_ne_zero_of_mul hne)),
          (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (right_ne_zero_of_mul hne))⟩
      · intro hnu
        have hzero : (higherLeftCommutator A B 2).det = 0 := by
          by_contra hne
          exact hnu ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
        rw [← hdet_eq] at hzero
        rcases mul_eq_zero.mp hzero with hdet_add | hdet_sub
        · left
          rw [higherAnticommutator_eq_of_isNPotent (by omega) hA3 hB, Matrix.isUnit_iff_isUnit_det,
            Matrix.det_mul, hdet_add, zero_mul]
          exact not_isUnit_zero
        · right
          rintro ⟨hR, hL⟩
          rw [higherRightCommutator_eq_of_isNPotent hA3 hB] at hR
          rw [higherLeftCommutator_eq_of_isNPotent hA3 hB] at hL
          have hu_sub := (isUnit_and_isUnit_of_isUnit_mul hL hR).1
          exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hu_sub).ne_zero hdet_sub
  · have h01' : A 0 1 = 0 := (mul_eq_zero.mp h01).resolve_right htr
    have h10' : A 1 0 = 0 := (mul_eq_zero.mp h10).resolve_right htr
    have hdiag : A 0 0 = A 1 1 := by
      have hdiff : (A 0 0 - A 1 1) * (A 0 0 + A 1 1) = 0 := by linear_combination h00 - h11
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right htr)
    have hsq : A 0 0 ^ 2 = 1 := by
      rw [pow_two, ← h00, h01', zero_mul, add_zero]
    have hA_scalar : A = 1 ∨ A = -1 := by
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · left
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01', h10', ← hdiag, h1]
      · right
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01', h10', ← hdiag, hm1]
    have hcomm0 : higherLeftCommutator A B 2 = 0 := by
      rw [higherLeftCommutator_two]
      rcases hA_scalar with rfl | rfl <;> simp
    have hdet_anti : (higherAnticommutator A B 3).det = 0 := by
      have hsqB : ((A + B) ^ 2 - 1).det = 0 := by
        have hB2 := matrix_fin_two_sq_of_det_zero hdetB
        rcases hA_scalar with rfl | rfl
        · have hfac : (1 + B) ^ 2 - 1 = (B 0 0 + B 1 1 + 2) • B := by
            calc
              (1 + B) ^ 2 - 1 = B ^ 2 + (B + B) := by noncomm_ring
              _ = (B 0 0 + B 1 1) • B + (2 : k) • B := by rw [hB2, two_smul]
              _ = (B 0 0 + B 1 1 + 2) • B := by rw [← add_smul]
          rw [hfac, Matrix.det_smul, hdetB, mul_zero]
        · have hfac : (-1 + B) ^ 2 - 1 = (B 0 0 + B 1 1 - 2) • B := by
            calc
              (-1 + B) ^ 2 - 1 = B ^ 2 - (B + B) := by noncomm_ring
              _ = (B 0 0 + B 1 1) • B - (2 : k) • B := by rw [hB2, two_smul]
              _ = (B 0 0 + B 1 1 - 2) • B := by rw [← sub_smul]
          rw [hfac, Matrix.det_smul, hdetB, mul_zero]
      rw [higherAnticommutator_eq_of_isNPotent (by omega) hA3 hB, Matrix.det_mul, hsqB, mul_zero]
    refine ⟨fun hu ↦ by exfalso; rw [hcomm0] at hu; exact not_isUnit_zero hu, fun _ ↦ ?_⟩
    left
    rw [Matrix.isUnit_iff_isUnit_det, hdet_anti]
    exact not_isUnit_zero

private lemma isUnit_iff_forall_not_mem_maximal {S : Type*} [CommRing S] {d : S} :
    IsUnit d ↔ ∀ M : Ideal S, M.IsMaximal → d ∉ M :=
  ⟨fun hd _ hM hdM ↦ hM.ne_top (Ideal.eq_top_of_isUnit_mem _ hdM hd),
    fun h ↦ by_contra fun hd ↦
      let ⟨M, hM, hdM⟩ := exists_max_ideal_of_mem_nonunits hd
      h M hM hdM⟩

/-- Over a commutative ring `S` with only trivial idempotents, the determinant of any `n`-potent
`m × m` matrix (`2 ≤ n`) is either `0` or a unit in `S`. -/
theorem det_eq_zero_or_isUnit_of_isNPotent_matrix {S : Type*} [CommRing S]
    (hS : OnlyTrivialIdempotents S) {m n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin m) (Fin m) S} (hA : IsNPotent A n) : A.det = 0 ∨ IsUnit A.det := by
  have hdet : IsNPotent A.det n := by
    rw [isNPotent_iff, ← Matrix.det_pow, hA.eq]
  exact eq_zero_or_isUnit_of_isNPotent hS hn hdet

/-- Specialization of `det_eq_zero_or_isUnit_of_isNPotent_matrix` to `2 × 2` matrices. -/
theorem det_eq_zero_or_isUnit_of_isNPotent_matrix_fin_two {S : Type*} [CommRing S]
    (hS : OnlyTrivialIdempotents S) {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin 2) (Fin 2) S} (hA : IsNPotent A n) : A.det = 0 ∨ IsUnit A.det :=
  det_eq_zero_or_isUnit_of_isNPotent_matrix hS hn hA

/-- Part (1): if `A, B : Matrix (Fin 2) (Fin 2) S` are tripotents with `A.det = 0` and `B.det = 0`,
then `higherAnticommutator A B 3` is a unit iff `higherRightCommutator A B 3` and
`higherLeftCommutator A B 3` are units. -/
theorem matrix_fin_two_tripotent_det_zero_iff {S : Type*} [CommRing S]
    {A B : Matrix (Fin 2) (Fin 2) S} (hA : IsNPotent A 3) (hB : IsNPotent B 3)
    (hdetA : A.det = 0) (hdetB : B.det = 0) :
    IsUnit (higherAnticommutator A B 3) ↔
      IsUnit (higherRightCommutator A B 3) ∧ IsUnit (higherLeftCommutator A B 3) := by
  have hdet_eq : (A - B).det = -(A + B).det := by
    have hsum := det_add_add_det_sub_fin_two A B
    rw [hdetA, hdetB, add_zero, mul_zero] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  have hadd : IsUnit (A + B) ↔ IsUnit (A - B) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hdet_eq, IsUnit.neg_iff]
  exact isUnit_higherAnticommutator_iff_of_isUnit_add_iff_sub (by omega) hA hB hadd

/-- Part (2) when both `A.det` and `B.det` are units in `S` (valid over any commutative ring
`S`). -/
theorem matrix_fin_two_tripotent_det_both_unit_equiv {S : Type*} [CommRing S]
    {A B : Matrix (Fin 2) (Fin 2) S} (hA : IsNPotent A 3) (hB : IsNPotent B 3)
    (hdetA : IsUnit A.det) (hdetB : IsUnit B.det) :
    (IsUnit (higherLeftCommutator A B 2) →
      (IsUnit (higherAnticommutator A B 3) ↔
        IsUnit (higherRightCommutator A B 3) ∧ IsUnit (higherLeftCommutator A B 3))) ∧
    (¬ IsUnit (higherLeftCommutator A B 2) →
      ¬ IsUnit (higherAnticommutator A B 3) ∨
        ¬ (IsUnit (higherRightCommutator A B 3) ∧ IsUnit (higherLeftCommutator A B 3))) := by
  have huA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdetA
  have huB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr hdetB
  have hA2 : A ^ 2 = 1 := hA.pow_pred_eq_one_of_isUnit (by omega) huA
  have hB2 : B ^ 2 = 1 := hB.pow_pred_eq_one_of_isUnit (by omega) huB
  have h1 : (A + B) * (A - B) = -higherLeftCommutator A B 2 := by
    rw [higherLeftCommutator_two]
    calc
      (A + B) * (A - B) = A ^ 2 - A * B + B * A - B ^ 2 := by noncomm_ring
      _ = 1 - A * B + B * A - 1 := by rw [hA2, hB2]
      _ = -(A * B - B * A) := by abel
  have h2 : (A - B) * (A + B) = higherLeftCommutator A B 2 := by
    rw [higherLeftCommutator_two]
    calc
      (A - B) * (A + B) = A ^ 2 + A * B - B * A - B ^ 2 := by noncomm_ring
      _ = 1 + A * B - B * A - 1 := by rw [hA2, hB2]
      _ = A * B - B * A := by abel
  have hgen := higher_equiv_and_not_of_add_sub_eq (by omega) hA hB h1 h2
  refine ⟨fun h ↦ hgen.1 ((IsUnit.neg_iff _).mpr h) h, fun h ↦ hgen.2 (Or.inr h)⟩

/-- Part (2): over a commutative ring `S` with only trivial idempotents, if `A, B` are tripotents
in `Matrix (Fin 2) (Fin 2) S` and `A.det` is a unit in `S`, then both subclaims (2)(a) and (2)(b)
hold (without needing to assume `IsUnit B.det`). -/
theorem matrix_fin_two_tripotent_det_unit_equiv {S : Type*} [CommRing S]
    (hS : OnlyTrivialIdempotents S) {A B : Matrix (Fin 2) (Fin 2) S}
    (hA : IsNPotent A 3) (hB : IsNPotent B 3) (hdetA : IsUnit A.det) :
    (IsUnit (higherLeftCommutator A B 2) →
      (IsUnit (higherAnticommutator A B 3) ↔
        IsUnit (higherRightCommutator A B 3) ∧ IsUnit (higherLeftCommutator A B 3))) ∧
    (¬ IsUnit (higherLeftCommutator A B 2) →
      ¬ IsUnit (higherAnticommutator A B 3) ∨
        ¬ (IsUnit (higherRightCommutator A B 3) ∧ IsUnit (higherLeftCommutator A B 3))) := by
  rcases det_eq_zero_or_isUnit_of_isNPotent_matrix_fin_two hS (by omega) hB with hdetB0 | hdetBu
  · have huA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdetA
    have hA2 : A ^ 2 = 1 := hA.pow_pred_eq_one_of_isUnit (by omega) huA
    constructor
    · intro hcomm
      have hfield : ∀ M : Ideal S, M.IsMaximal →
          (A + B).det ∉ M ∧ (A - B).det ∉ M := by
        intro M hM
        let := Ideal.Quotient.field M
        let f := Ideal.Quotient.mk M
        let F := f.mapMatrix (m := Fin 2)
        have hFA2 : F A ^ 2 = 1 := by rw [← map_pow, hA2, map_one]
        have hFB3 : IsNPotent (F B) 3 := hB.map F
        have hFBdet : (F B).det = 0 := by
          change (f.mapMatrix B).det = 0
          rw [← f.map_det, hdetB0, map_zero]
        have hFcomm : IsUnit (higherLeftCommutator (F A) (F B) 2) := by
          rw [← map_higherLeftCommutator]
          exact hcomm.map F
        obtain ⟨hu_add, hu_sub⟩ := (matrix_fin_two_field_det_unit_zero hFA2 hFB3 hFBdet).1 hFcomm
        have hdet_add_ne : f (A + B).det ≠ 0 := by
          rw [f.map_det]
          change (F (A + B)).det ≠ 0
          rw [map_add]
          exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hu_add).ne_zero
        have hdet_sub_ne : f (A - B).det ≠ 0 := by
          rw [f.map_det]
          change (F (A - B)).det ≠ 0
          rw [map_sub]
          exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hu_sub).ne_zero
        exact ⟨mt Ideal.Quotient.eq_zero_iff_mem.mpr hdet_add_ne,
          mt Ideal.Quotient.eq_zero_iff_mem.mpr hdet_sub_ne⟩
      have hu_add : IsUnit (A + B) := (Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_forall_not_mem_maximal.mpr fun M hM ↦ (hfield M hM).1)
      have hu_sub : IsUnit (A - B) := (Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_forall_not_mem_maximal.mpr fun M hM ↦ (hfield M hM).2)
      exact isUnit_higherAnticommutator_iff_of_isUnit_add_iff_sub (by omega) hA hB
        (iff_of_true hu_add hu_sub)
    · intro hncomm
      have hndet : ¬ IsUnit (higherLeftCommutator A B 2).det :=
        mt (Matrix.isUnit_iff_isUnit_det _).mpr hncomm
      obtain ⟨M, hM, hmem⟩ := exists_max_ideal_of_mem_nonunits hndet
      let := Ideal.Quotient.field M
      let f := Ideal.Quotient.mk M
      let F := f.mapMatrix (m := Fin 2)
      have hFA2 : F A ^ 2 = 1 := by rw [← map_pow, hA2, map_one]
      have hFB3 : IsNPotent (F B) 3 := hB.map F
      have hFBdet : (F B).det = 0 := by
        change (f.mapMatrix B).det = 0
        rw [← f.map_det, hdetB0, map_zero]
      have hFcomm_det : (higherLeftCommutator (F A) (F B) 2).det = 0 := by
        rw [← map_higherLeftCommutator]
        change (f.mapMatrix _).det = 0
        rw [← f.map_det]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      have hFncomm : ¬ IsUnit (higherLeftCommutator (F A) (F B) 2) := by
        rw [Matrix.isUnit_iff_isUnit_det, hFcomm_det]
        exact not_isUnit_zero
      rcases (matrix_fin_two_field_det_unit_zero hFA2 hFB3 hFBdet).2 hFncomm with hn_anti | hn_LR
      · left
        intro hu
        rw [← map_higherAnticommutator] at hn_anti
        exact hn_anti (hu.map F)
      · right
        rintro ⟨hR, hL⟩
        apply hn_LR
        rw [← map_higherRightCommutator, ← map_higherLeftCommutator]
        exact ⟨hR.map F, hL.map F⟩
  · exact matrix_fin_two_tripotent_det_both_unit_equiv hA hB hdetA hdetBu

/-- Part (3): for tripotents `A, B : Matrix (Fin 2) (Fin 2) S` over any commutative ring `S`
with `IsUnit B.det`, (3)(a) and (3)(b) hold in terms of `A ^ 2 - 1 - higherLeftCommutator A B 2`
and `A ^ 2 - 1 - higherRightCommutator A B 2`. -/
theorem matrix_fin_two_tripotent_det_zero_unit_equiv {S : Type*} [CommRing S]
    {A B : Matrix (Fin 2) (Fin 2) S} (hA : IsNPotent A 3) (hB : IsNPotent B 3)
    (hdetB : IsUnit B.det) :
    (IsUnit (A ^ 2 - 1 - higherLeftCommutator A B 2) →
      IsUnit (A ^ 2 - 1 - higherRightCommutator A B 2) →
      (IsUnit (higherAnticommutator A B 3) ↔
        IsUnit (higherRightCommutator A B 3) ∧ IsUnit (higherLeftCommutator A B 3))) ∧
    (¬ IsUnit (A ^ 2 - 1 - higherLeftCommutator A B 2) ∨
      ¬ IsUnit (A ^ 2 - 1 - higherRightCommutator A B 2) →
      ¬ IsUnit (higherAnticommutator A B 3) ∨
        ¬ (IsUnit (higherRightCommutator A B 3) ∧ IsUnit (higherLeftCommutator A B 3))) := by
  have huB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr hdetB
  have hB2 : B ^ 2 = 1 := hB.pow_pred_eq_one_of_isUnit (by omega) huB
  have h1 : (A + B) * (A - B) = A ^ 2 - 1 - higherLeftCommutator A B 2 := by
    rw [higherLeftCommutator_two]
    calc
      (A + B) * (A - B) = A ^ 2 - A * B + B * A - B ^ 2 := by noncomm_ring
      _ = A ^ 2 - A * B + B * A - 1 := by rw [hB2]
      _ = A ^ 2 - 1 - (A * B - B * A) := by abel
  have h2 : (A - B) * (A + B) = A ^ 2 - 1 - higherRightCommutator A B 2 := by
    rw [higherRightCommutator_two]
    calc
      (A - B) * (A + B) = A ^ 2 + A * B - B * A - B ^ 2 := by noncomm_ring
      _ = A ^ 2 + A * B - B * A - 1 := by rw [hB2]
      _ = A ^ 2 - 1 - (B * A - A * B) := by abel
  exact higher_equiv_and_not_of_add_sub_eq (by omega) hA hB h1 h2

private lemma matrix_fin_two_det_unit_zero_mul_identities {S : Type*} [CommRing S]
    {A B : Matrix (Fin 2) (Fin 2) S} (hA : IsNPotent A 3) (hdetA : IsUnit A.det) :
    (A + B) * (A - B) = -B ^ 2 + 1 - higherLeftCommutator A B 2 ∧
      (A - B) * (A + B) = -B ^ 2 + 1 - higherRightCommutator A B 2 := by
  have huA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdetA
  have hA2 : A ^ 2 = 1 := hA.pow_pred_eq_one_of_isUnit (by omega) huA
  constructor
  · rw [higherLeftCommutator_two]
    calc
      (A + B) * (A - B) = A ^ 2 - A * B + B * A - B ^ 2 := by noncomm_ring
      _ = 1 - A * B + B * A - B ^ 2 := by rw [hA2]
      _ = -B ^ 2 + 1 - (A * B - B * A) := by abel
  · rw [higherRightCommutator_two]
    calc
      (A - B) * (A + B) = A ^ 2 + A * B - B * A - B ^ 2 := by noncomm_ring
      _ = 1 + A * B - B * A - B ^ 2 := by rw [hA2]
      _ = -B ^ 2 + 1 - (B * A - A * B) := by abel

/-- Part (4)(a): for tripotents `A, B : Matrix (Fin 2) (Fin 2) S` over any commutative ring `S`
with `IsUnit A.det`, if both `-B ^ 2 + 1 - higherLeftCommutator A B 2` and
`-B ^ 2 + 1 - higherRightCommutator A B 2` are units, then `higherAnticommutator A B 3` is a
unit iff `higherRightCommutator A B 3` and `higherLeftCommutator A B 3` are units. -/
theorem matrix_fin_two_tripotent_det_unit_zero_part_a {S : Type*} [CommRing S]
    {A B : Matrix (Fin 2) (Fin 2) S} (hA : IsNPotent A 3) (hB : IsNPotent B 3)
    (hdetA : IsUnit A.det) (hL2 : IsUnit (-B ^ 2 + 1 - higherLeftCommutator A B 2))
    (hR2 : IsUnit (-B ^ 2 + 1 - higherRightCommutator A B 2)) :
    IsUnit (higherAnticommutator A B 3) ↔
      IsUnit (higherRightCommutator A B 3) ∧ IsUnit (higherLeftCommutator A B 3) := by
  obtain ⟨h1, h2⟩ := matrix_fin_two_det_unit_zero_mul_identities (B := B) hA hdetA
  exact (higher_equiv_and_not_of_add_sub_eq (by omega) hA hB h1 h2).1 hL2 hR2

/-- Repaired Part (4)(b): for tripotents `A, B : Matrix (Fin 2) (Fin 2) S` over any commutative
ring `S` with `IsUnit A.det`, if either `-B ^ 2 + 1 - higherLeftCommutator A B 2` or
`-B ^ 2 + 1 - higherRightCommutator A B 2` is not a unit, then either `higherAnticommutator A B 3`
is not a unit or not both `higherRightCommutator A B 3` and `higherLeftCommutator A B 3` are
units. -/
theorem matrix_fin_two_tripotent_det_unit_zero_part_b {S : Type*} [CommRing S]
    {A B : Matrix (Fin 2) (Fin 2) S} (hA : IsNPotent A 3) (hB : IsNPotent B 3)
    (hdetA : IsUnit A.det)
    (hLR2 : ¬ IsUnit (-B ^ 2 + 1 - higherLeftCommutator A B 2) ∨
      ¬ IsUnit (-B ^ 2 + 1 - higherRightCommutator A B 2)) :
    ¬ IsUnit (higherAnticommutator A B 3) ∨
      ¬ (IsUnit (higherRightCommutator A B 3) ∧ IsUnit (higherLeftCommutator A B 3)) := by
  obtain ⟨h1, h2⟩ := matrix_fin_two_det_unit_zero_mul_identities (B := B) hA hdetA
  exact (higher_equiv_and_not_of_add_sub_eq (by omega) hA hB h1 h2).2 hLR2

/-! ### Explicit `2 × 2` Matrix Helpers and Counterexample to Part (4)(b) -/

private def mat2 {S : Type*} (a b c d : S) : Matrix (Fin 2) (Fin 2) S :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

private lemma mat2_add {S : Type*} [Add S] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : S) :
    mat2 a₁ b₁ c₁ d₁ + mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_sub {S : Type*} [Sub S] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : S) :
    mat2 a₁ b₁ c₁ d₁ - mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_neg {S : Type*} [Neg S] (a b c d : S) :
    -mat2 a b c d = mat2 (-a) (-b) (-c) (-d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_one {S : Type*} [Zero S] [One S] :
    (1 : Matrix (Fin 2) (Fin 2) S) = mat2 1 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma mat2_mul {S : Type*} [NonUnitalNonAssocSemiring S] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : S) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_det {S : Type*} [CommRing S] (a b c d : S) :
    (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]
  rfl

/-- Counterexample in `Matrix (Fin 2) (Fin 2) (ZMod 3)` showing that the literal `-B ^ 3`
formulation of Part (4)(b) fails: `A = [[0, 1], [1, 0]]` and `B = [[0, 0], [0, -1]]` are
tripotents with `B.det = 0` and `IsUnit A.det`, neither `-B ^ 3 + 1 - higherLeftCommutator A B 2`
nor `-B ^ 3 + 1 - higherRightCommutator A B 2` is a unit, yet all three of
`higherAnticommutator A B 3`, `higherLeftCommutator A B 3`, and `higherRightCommutator A B 3`
are units. -/
theorem matrix_fin_two_tripotent_det_unit_zero_part_b_counterexample :
    OnlyTrivialIdempotents (ZMod 3) ∧ Nontrivial (ZMod 3) ∧
      ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 3),
        IsNPotent A 3 ∧ IsNPotent B 3 ∧ B.det = 0 ∧ IsUnit A.det ∧
        ¬ IsUnit (-B ^ 3 + 1 - higherLeftCommutator A B 2) ∧
        ¬ IsUnit (-B ^ 3 + 1 - higherRightCommutator A B 2) ∧
        IsUnit (higherAnticommutator A B 3) ∧
        IsUnit (higherLeftCommutator A B 3) ∧
        IsUnit (higherRightCommutator A B 3) := by
  refine ⟨onlyTrivialIdempotents_zmod_three, inferInstance,
    mat2 (0 : ZMod 3) 1 1 0, mat2 (0 : ZMod 3) 0 0 (-1), ?_⟩
  have hA3 : IsNPotent (mat2 (0 : ZMod 3) 1 1 0) 3 := by
    rw [isNPotent_iff, pow_succ, pow_two, mat2_mul, mat2_mul]; decide
  have hB3 : IsNPotent (mat2 (0 : ZMod 3) 0 0 (-1)) 3 := by
    rw [isNPotent_iff, pow_succ, pow_two, mat2_mul, mat2_mul]; decide
  have hBdet : (mat2 (0 : ZMod 3) 0 0 (-1)).det = 0 := by rw [mat2_det]; decide
  have hAdet : IsUnit (mat2 (0 : ZMod 3) 1 1 0).det := by
    rw [mat2_det]
    exact ⟨⟨2, 2, by decide, by decide⟩, by decide⟩
  have hnotL2 :
      ¬ IsUnit (-mat2 (0 : ZMod 3) 0 0 (-1) ^ 3 + 1 -
        higherLeftCommutator (mat2 0 1 1 0) (mat2 0 0 0 (-1)) 2) := by
    rw [Matrix.isUnit_iff_isUnit_det, hB3.eq, higherLeftCommutator_two]
    simp only [mat2_neg, mat2_one, mat2_mul, mat2_add, mat2_sub, mat2_det]
    decide
  have hnotR2 :
      ¬ IsUnit (-mat2 (0 : ZMod 3) 0 0 (-1) ^ 3 + 1 -
        higherRightCommutator (mat2 0 1 1 0) (mat2 0 0 0 (-1)) 2) := by
    rw [Matrix.isUnit_iff_isUnit_det, hB3.eq, higherRightCommutator_two]
    simp only [mat2_neg, mat2_one, mat2_mul, mat2_add, mat2_sub, mat2_det]
    decide
  have hanti :
      IsUnit (higherAnticommutator (mat2 (0 : ZMod 3) 1 1 0) (mat2 0 0 0 (-1)) 3) := by
    rw [Matrix.isUnit_iff_isUnit_det, higherAnticommutator_def, hA3.eq, hB3.eq, pow_succ, pow_two]
    simp only [mat2_add, mat2_mul, mat2_sub, mat2_det]
    exact ⟨⟨1, 1, by decide, by decide⟩, by decide⟩
  have hL3 :
      IsUnit (higherLeftCommutator (mat2 (0 : ZMod 3) 1 1 0) (mat2 0 0 0 (-1)) 3) := by
    rw [Matrix.isUnit_iff_isUnit_det, higherLeftCommutator_def, hA3.eq, hB3.eq, pow_two]
    simp only [mat2_add, mat2_sub, mat2_mul, mat2_det]
    exact ⟨⟨1, 1, by decide, by decide⟩, by decide⟩
  have hR3 :
      IsUnit (higherRightCommutator (mat2 (0 : ZMod 3) 1 1 0) (mat2 0 0 0 (-1)) 3) := by
    rw [Matrix.isUnit_iff_isUnit_det, higherRightCommutator_def, hA3.eq, hB3.eq, pow_two]
    simp only [mat2_add, mat2_sub, mat2_mul, mat2_det]
    exact ⟨⟨1, 1, by decide, by decide⟩, by decide⟩
  exact ⟨hA3, hB3, hBdet, hAdet, hnotL2, hnotR2, hanti, hL3, hR3⟩

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `higherAnticommutator_units_iff`: in `ZMod 13`, `a = 5` and `b = 5`
are `5`-potent units distinct from `±1` whose degree-`5` anticommutator is a unit. -/
theorem witness_zmod_thirteen_part_five :
    OnlyTrivialIdempotents (ZMod 13) ∧
      ∃ a b : ZMod 13, IsNPotent a 5 ∧ IsNPotent b 5 ∧ IsUnit a ∧ IsUnit b ∧
        a ≠ 1 ∧ a ≠ -1 ∧ b ≠ 1 ∧ b ≠ -1 ∧
        IsUnit (a + b) ∧ IsUnit (1 + higherAnticommutator a b 4) ∧
        IsUnit (higherAnticommutator a b 5) := by
  have hS : OnlyTrivialIdempotents (ZMod 13) := by
    rw [onlyTrivialIdempotents_iff]
    simp_rw [isIdempotentElem_iff]
    decide
  refine ⟨hS, (5 : ZMod 13), (5 : ZMod 13), ?_⟩
  have ha5 : IsNPotent (5 : ZMod 13) 5 := by rw [isNPotent_iff]; decide
  have hua : IsUnit (5 : ZMod 13) := ⟨⟨5, 8, by decide, by decide⟩, rfl⟩
  have hu_add : IsUnit ((5 : ZMod 13) + 5) := ⟨⟨10, 4, by decide, by decide⟩, rfl⟩
  have hu_1anti : IsUnit (1 + higherAnticommutator (5 : ZMod 13) 5 4) := by
    rw [higherAnticommutator_def]
    exact ⟨⟨2, 7, by decide, by decide⟩, by decide⟩
  have hu_anti5 : IsUnit (higherAnticommutator (5 : ZMod 13) 5 5) :=
    (higherAnticommutator_units_iff (by omega) ha5 ha5 hua hua).mpr ⟨hu_add, hu_1anti⟩
  exact ⟨ha5, ha5, hua, hua, by decide, by decide, by decide, by decide, hu_add, hu_1anti, hu_anti5⟩

/-- Non-vacuity witness for `not_isUnit_higherAnticommutator_one_of_pow_pred_ne_one`: in
`ZMod 6`, `x = 3` is a nonzero `4`-potent with `x ^ 3 ≠ 1`, and `higherAnticommutator 1 3 4`
is not a unit. -/
theorem witness_zmod_six_not_pow_pred_one :
    ∃ x : ZMod 6, x ≠ 0 ∧ IsNPotent x 4 ∧ x ^ 3 ≠ 1 ∧
      ¬ IsUnit (higherAnticommutator 1 x 4) := by
  refine ⟨(3 : ZMod 6), by decide, by rw [isNPotent_iff]; decide, by decide, ?_⟩
  exact not_isUnit_higherAnticommutator_one_of_pow_pred_ne_one (by omega)
    (by rw [isNPotent_iff]; decide) (by decide)

/-- Non-vacuity witness for `isUnit_higherAnticommutator_one_iff`: in `ZMod 13`, `x = 5` is
`5`-potent and `higherAnticommutator 1 5 5` is a unit. -/
theorem witness_zmod_thirteen_unity_isUnit :
    ∃ x : ZMod 13, IsNPotent x 5 ∧ IsUnit x ∧ IsUnit (1 + x) ∧
      IsUnit (∑ k ∈ Finset.range 4, (1 + x) ^ k) ∧
      IsUnit (higherAnticommutator 1 x 5) := by
  have h5 : IsNPotent (5 : ZMod 13) 5 := by rw [isNPotent_iff]; decide
  have hux : IsUnit (5 : ZMod 13) := ⟨⟨5, 8, by decide, by decide⟩, rfl⟩
  have hu1x : IsUnit (1 + (5 : ZMod 13)) := ⟨⟨6, 11, by decide, by decide⟩, rfl⟩
  have husum : IsUnit (∑ k ∈ Finset.range 4, (1 + (5 : ZMod 13)) ^ k) :=
    ⟨⟨12, 12, by decide, by decide⟩, by decide⟩
  have huanti : IsUnit (higherAnticommutator 1 (5 : ZMod 13) 5) :=
    (isUnit_higherAnticommutator_one_iff (by omega) h5).mpr ⟨hux, hu1x, husum⟩
  exact ⟨5, h5, hux, hu1x, husum, huanti⟩

/-- Non-vacuity witness for `matrix_fin_two_tripotent_det_zero_iff` over `ℚ`: `A = [[1, 1], [0, 0]]`
and `B = [[0, 0], [1, -1]]` are singular tripotents in `Matrix (Fin 2) (Fin 2) ℚ` whose
degree-`3` anticommutator and commutators are units. -/
theorem witness_matrix_fin_two_rat_det_zero_units :
    OnlyTrivialIdempotents ℚ ∧
      ∃ A B : Matrix (Fin 2) (Fin 2) ℚ,
        IsNPotent A 3 ∧ IsNPotent B 3 ∧ A.det = 0 ∧ B.det = 0 ∧
        IsUnit (higherAnticommutator A B 3) ∧
        IsUnit (higherRightCommutator A B 3) ∧
        IsUnit (higherLeftCommutator A B 3) := by
  refine ⟨onlyTrivialIdempotents_rat, mat2 (1 : ℚ) 1 0 0, mat2 (0 : ℚ) 0 1 (-1), ?_⟩
  have hA3 : IsNPotent (mat2 (1 : ℚ) 1 0 0) 3 := by
    rw [isNPotent_iff, pow_succ, pow_two, mat2_mul, mat2_mul]
    norm_num
  have hB3 : IsNPotent (mat2 (0 : ℚ) 0 1 (-1)) 3 := by
    rw [isNPotent_iff, pow_succ, pow_two, mat2_mul, mat2_mul]
    norm_num
  have hAdet : (mat2 (1 : ℚ) 1 0 0).det = 0 := by rw [mat2_det]; norm_num
  have hBdet : (mat2 (0 : ℚ) 0 1 (-1)).det = 0 := by rw [mat2_det]; norm_num
  have hanti :
      IsUnit (higherAnticommutator (mat2 (1 : ℚ) 1 0 0) (mat2 0 0 1 (-1)) 3) := by
    rw [Matrix.isUnit_iff_isUnit_det, higherAnticommutator_def, hA3.eq, hB3.eq, mat2_add,
      pow_succ, pow_two, mat2_mul, mat2_mul, mat2_sub, mat2_sub, mat2_det]
    norm_num
  obtain ⟨hR3, hL3⟩ := (matrix_fin_two_tripotent_det_zero_iff hA3 hB3 hAdet hBdet).mp hanti
  exact ⟨hA3, hB3, hAdet, hBdet, hanti, hR3, hL3⟩

/-- Non-vacuity witness for `matrix_fin_two_tripotent_det_both_unit_equiv` over `ℚ`:
`A = [[1, 0], [0, -1]]` and `B = [[0, 1], [1, 0]]` are nonsingular tripotents with
`IsUnit (higherLeftCommutator A B 2)` and invertible degree-`3` anticommutator and
commutators. -/
theorem witness_matrix_fin_two_rat_det_both_units :
    OnlyTrivialIdempotents ℚ ∧
      ∃ A B : Matrix (Fin 2) (Fin 2) ℚ,
        IsNPotent A 3 ∧ IsNPotent B 3 ∧ IsUnit A.det ∧ IsUnit B.det ∧
        IsUnit (higherLeftCommutator A B 2) ∧
        IsUnit (higherAnticommutator A B 3) ∧
        IsUnit (higherRightCommutator A B 3) ∧
        IsUnit (higherLeftCommutator A B 3) := by
  refine ⟨onlyTrivialIdempotents_rat, mat2 (1 : ℚ) 0 0 (-1), mat2 (0 : ℚ) 1 1 0, ?_⟩
  have hA3 : IsNPotent (mat2 (1 : ℚ) 0 0 (-1)) 3 := by
    rw [isNPotent_iff, pow_succ, pow_two, mat2_mul, mat2_mul]
    norm_num
  have hB3 : IsNPotent (mat2 (0 : ℚ) 1 1 0) 3 := by
    rw [isNPotent_iff, pow_succ, pow_two, mat2_mul, mat2_mul]
    norm_num
  have hAdet : IsUnit (mat2 (1 : ℚ) 0 0 (-1)).det := by rw [mat2_det]; norm_num
  have hBdet : IsUnit (mat2 (0 : ℚ) 1 1 0).det := by rw [mat2_det]; norm_num
  have hL2 :
      IsUnit (higherLeftCommutator (mat2 (1 : ℚ) 0 0 (-1)) (mat2 0 1 1 0) 2) := by
    rw [Matrix.isUnit_iff_isUnit_det, higherLeftCommutator_two, mat2_mul, mat2_mul, mat2_sub,
      mat2_det]
    norm_num
  have hanti :
      IsUnit (higherAnticommutator (mat2 (1 : ℚ) 0 0 (-1)) (mat2 0 1 1 0) 3) := by
    rw [Matrix.isUnit_iff_isUnit_det, higherAnticommutator_def, hA3.eq, hB3.eq, mat2_add,
      pow_succ, pow_two, mat2_mul, mat2_mul, mat2_sub, mat2_sub, mat2_det]
    norm_num
  obtain ⟨hR3, hL3⟩ :=
    ((matrix_fin_two_tripotent_det_both_unit_equiv hA3 hB3 hAdet hBdet).1 hL2).mp hanti
  exact ⟨hA3, hB3, hAdet, hBdet, hL2, hanti, hR3, hL3⟩

/-- Non-vacuity witness for `matrix_fin_two_tripotent_det_zero_unit_equiv` over `ℚ`:
`A = [[1, 0], [0, 0]]` and `B = [[0, 1], [1, 0]]` satisfy `A.det = 0`, `IsUnit B.det`,
invertible `A ^ 2 - 1 - [A, B]_2^L` and `A ^ 2 - 1 - [A, B]_2^R`, and invertible degree-`3`
anticommutator and commutators. -/
theorem witness_matrix_fin_two_rat_det_zero_unit :
    OnlyTrivialIdempotents ℚ ∧
      ∃ A B : Matrix (Fin 2) (Fin 2) ℚ,
        IsNPotent A 3 ∧ IsNPotent B 3 ∧ A.det = 0 ∧ IsUnit B.det ∧
        IsUnit (A ^ 2 - 1 - higherLeftCommutator A B 2) ∧
        IsUnit (A ^ 2 - 1 - higherRightCommutator A B 2) ∧
        IsUnit (higherAnticommutator A B 3) ∧
        IsUnit (higherRightCommutator A B 3) ∧
        IsUnit (higherLeftCommutator A B 3) := by
  refine ⟨onlyTrivialIdempotents_rat, mat2 (1 : ℚ) 0 0 0, mat2 (0 : ℚ) 1 1 0, ?_⟩
  have hA3 : IsNPotent (mat2 (1 : ℚ) 0 0 0) 3 := by
    rw [isNPotent_iff, pow_succ, pow_two, mat2_mul, mat2_mul]
    norm_num
  have hB3 : IsNPotent (mat2 (0 : ℚ) 1 1 0) 3 := by
    rw [isNPotent_iff, pow_succ, pow_two, mat2_mul, mat2_mul]
    norm_num
  have hAdet : (mat2 (1 : ℚ) 0 0 0).det = 0 := by rw [mat2_det]; norm_num
  have hBdet : IsUnit (mat2 (0 : ℚ) 1 1 0).det := by rw [mat2_det]; norm_num
  have hL2 :
      IsUnit (mat2 (1 : ℚ) 0 0 0 ^ 2 - 1 -
        higherLeftCommutator (mat2 1 0 0 0) (mat2 0 1 1 0) 2) := by
    rw [Matrix.isUnit_iff_isUnit_det, higherLeftCommutator_two, pow_two, mat2_mul, mat2_one,
      mat2_mul, mat2_mul, mat2_sub, mat2_sub, mat2_sub, mat2_det]
    norm_num
  have hR2 :
      IsUnit (mat2 (1 : ℚ) 0 0 0 ^ 2 - 1 -
        higherRightCommutator (mat2 1 0 0 0) (mat2 0 1 1 0) 2) := by
    rw [Matrix.isUnit_iff_isUnit_det, higherRightCommutator_two, pow_two, mat2_mul, mat2_one,
      mat2_mul, mat2_mul, mat2_sub, mat2_sub, mat2_sub, mat2_det]
    norm_num
  have hanti :
      IsUnit (higherAnticommutator (mat2 (1 : ℚ) 0 0 0) (mat2 0 1 1 0) 3) := by
    rw [Matrix.isUnit_iff_isUnit_det, higherAnticommutator_def, hA3.eq, hB3.eq, mat2_add,
      pow_succ, pow_two, mat2_mul, mat2_mul, mat2_sub, mat2_sub, mat2_det]
    norm_num
  obtain ⟨hR3, hL3⟩ :=
    ((matrix_fin_two_tripotent_det_zero_unit_equiv hA3 hB3 hBdet).1 hL2 hR2).mp hanti
  exact ⟨hA3, hB3, hAdet, hBdet, hL2, hR2, hanti, hR3, hL3⟩

end Papers.arxiv_2607_08139
