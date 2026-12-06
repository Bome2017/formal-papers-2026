module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Bhabani Lama, Suhas B N,
   "Invertibility of Anticommutator and Commutators of Higher Degree of n-potent Elements",
   arXiv:2607.08139v1 (2026-07-09), https://arxiv.org/abs/2607.08139. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.LocalRing.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Core Definitions for Higher-Degree Anticommutators, Commutators, and n-Potent Elements

This module introduces the core algebraic and combinatorial definitions for higher-degree
anticommutators, higher-degree left and right commutators, `n`-potent elements, word products
and word sums, rings with only trivial idempotents, genuine tripotents, and Properties `K_n` and
`\overline{K_n}`, together with their basic defining and factorization APIs.

## Main declarations

- `Papers.arxiv_2607_08139.IsNPotent`, `Papers.arxiv_2607_08139.isNPotent_def`,
  `Papers.arxiv_2607_08139.isNPotent_iff`, `Papers.arxiv_2607_08139.isNPotent_zero`,
  `Papers.arxiv_2607_08139.isNPotent_one`,
  `Papers.arxiv_2607_08139.isNPotent_two_iff_isIdempotentElem`,
  `Papers.arxiv_2607_08139.IsNPotent.map`,
  `Papers.arxiv_2607_08139.IsNPotent.pow_pred_isIdempotentElem`,
  `Papers.arxiv_2607_08139.IsNPotent.pow_pred_mul_self`,
  `Papers.arxiv_2607_08139.IsNPotent.pow_pred_eq_one_of_isUnit`: `n`-potent elements in a monoid.
- `Papers.arxiv_2607_08139.pow_sub_one_eq_sub_one_mul_sum_range`,
  `Papers.arxiv_2607_08139.pow_sub_one_eq_sum_range_mul_sub_one`,
  `Papers.arxiv_2607_08139.commute_sub_one_sum_range`: noncommutative geometric sum factorizations
  for `x ^ m - 1`.
- `Papers.arxiv_2607_08139.higherAnticommutator`,
  `Papers.arxiv_2607_08139.higherAnticommutator_def`,
  `Papers.arxiv_2607_08139.higherAnticommutator_two`,
  `Papers.arxiv_2607_08139.higherAnticommutator_zero_left`,
  `Papers.arxiv_2607_08139.higherAnticommutator_zero_right`,
  `Papers.arxiv_2607_08139.map_higherAnticommutator`,
  `Papers.arxiv_2607_08139.higherAnticommutator_eq_of_isNPotent`,
  `Papers.arxiv_2607_08139.higherAnticommutator_eq_factor_geomSum`: higher-degree anticommutator.
- `Papers.arxiv_2607_08139.higherLeftCommutator`, `Papers.arxiv_2607_08139.higherRightCommutator`,
  `Papers.arxiv_2607_08139.higherLeftCommutator_def`,
  `Papers.arxiv_2607_08139.higherRightCommutator_def`,
  `Papers.arxiv_2607_08139.higherLeftCommutator_two`,
  `Papers.arxiv_2607_08139.higherRightCommutator_two`,
  `Papers.arxiv_2607_08139.higherRightCommutator_two_eq_neg_higherLeftCommutator_two`,
  `Papers.arxiv_2607_08139.map_higherLeftCommutator`,
  `Papers.arxiv_2607_08139.map_higherRightCommutator`,
  `Papers.arxiv_2607_08139.higherLeftCommutator_eq_of_isNPotent`,
  `Papers.arxiv_2607_08139.higherRightCommutator_eq_of_isNPotent`,
  `Papers.arxiv_2607_08139.higherLeftCommutator_eq_factor_geomSum`,
  `Papers.arxiv_2607_08139.higherRightCommutator_eq_factor_geomSum`: higher-degree left and right
  commutators.
- `Papers.arxiv_2607_08139.wordProd`, `Papers.arxiv_2607_08139.wordProd_def`,
  `Papers.arxiv_2607_08139.wordProd_zero`, `Papers.arxiv_2607_08139.wordProd_succ_cons`,
  `Papers.arxiv_2607_08139.wordProd_succ_snoc`, `Papers.arxiv_2607_08139.wordProd_const_true`,
  `Papers.arxiv_2607_08139.wordProd_const_false`,
  `Papers.arxiv_2607_08139.add_pow_eq_sum_wordProd`,
  `Papers.arxiv_2607_08139.mul_sum_wordProd`, `Papers.arxiv_2607_08139.sum_wordProd_mul`,
  `Papers.arxiv_2607_08139.wordSumAnticomm`, `Papers.arxiv_2607_08139.wordSumLeftCommA`,
  `Papers.arxiv_2607_08139.wordSumLeftCommB`, `Papers.arxiv_2607_08139.wordSumRightCommA`,
  `Papers.arxiv_2607_08139.wordSumRightCommB` (and their `_def` lemmas): noncommutative word
  products and word sums.
- `Papers.arxiv_2607_08139.OnlyTrivialIdempotents`,
  `Papers.arxiv_2607_08139.onlyTrivialIdempotents_def`,
  `Papers.arxiv_2607_08139.onlyTrivialIdempotents_iff`,
  `Papers.arxiv_2607_08139.onlyTrivialIdempotents_of_isCancelMulZero`,
  `Papers.arxiv_2607_08139.onlyTrivialIdempotents_of_isLocalRing`,
  `Papers.arxiv_2607_08139.onlyTrivialIdempotents_int`,
  `Papers.arxiv_2607_08139.onlyTrivialIdempotents_rat`,
  `Papers.arxiv_2607_08139.onlyTrivialIdempotents_zmod_three`,
  `Papers.arxiv_2607_08139.onlyTrivialIdempotents_zmod_four`: rings with only trivial idempotents.
- `Papers.arxiv_2607_08139.IsGenuineTripotent`, `Papers.arxiv_2607_08139.HasNoGenuineTripotents`
  (with `_def` and `_iff` lemmas): genuine tripotents.
- `Papers.arxiv_2607_08139.PropertyK`, `Papers.arxiv_2607_08139.PropertyKBar`,
  `Papers.arxiv_2607_08139.PropertyK.map`, `Papers.arxiv_2607_08139.PropertyKBar.map` (with `_def`
  and `_iff` lemmas): Properties `K_n` and `\overline{K_n}`.

## Source correspondence

- `main.tex` (`arXiv:2607.08139v1`):
  - Section 1 (`main.tex:267`, `n`-potent elements): `Papers.arxiv_2607_08139.IsNPotent`.
  - Definition 2.1 (`main.tex:305–308`): `Papers.arxiv_2607_08139.higherAnticommutator`.
  - Remark 2.2 (`main.tex:309–323`): `Papers.arxiv_2607_08139.wordSumAnticomm` (with
    `Papers.arxiv_2607_08139.wordProd`), `Papers.arxiv_2607_08139.higherAnticommutator_two`,
    `Papers.arxiv_2607_08139.higherAnticommutator_eq_of_isNPotent`,
    `Papers.arxiv_2607_08139.higherAnticommutator_eq_factor_geomSum`.
  - Definition 2.3 (`main.tex:327–337`): `Papers.arxiv_2607_08139.higherLeftCommutator`,
    `Papers.arxiv_2607_08139.higherRightCommutator`.
  - Remark 2.4 (`main.tex:339–350`): `Papers.arxiv_2607_08139.wordSumLeftCommA`,
    `Papers.arxiv_2607_08139.wordSumLeftCommB`, `Papers.arxiv_2607_08139.wordSumRightCommA`,
    `Papers.arxiv_2607_08139.wordSumRightCommB`, `Papers.arxiv_2607_08139.higherLeftCommutator_two`,
    `Papers.arxiv_2607_08139.higherRightCommutator_two`,
    `Papers.arxiv_2607_08139.higherRightCommutator_two_eq_neg_higherLeftCommutator_two`.
  - Definition 2.11 (`main.tex:468–470`): `Papers.arxiv_2607_08139.OnlyTrivialIdempotents`.
  - Definition 2.13 (`main.tex:481–488`): `Papers.arxiv_2607_08139.IsGenuineTripotent`,
    `Papers.arxiv_2607_08139.HasNoGenuineTripotents`.
  - Definition 3.1 (`main.tex:590–592`): `Papers.arxiv_2607_08139.PropertyK`.
  - Definition 3.2 (`main.tex:593–595`): `Papers.arxiv_2607_08139.PropertyKBar`.
-/

public section

namespace Papers.arxiv_2607_08139

/-! ### `n`-Potent Elements -/

/-- An element `x` of a monoid `S` is `n`-potent if `x ^ n = x`. -/
def IsNPotent {S : Type*} [Monoid S] (x : S) (n : ℕ) : Prop :=
  x ^ n = x

/-- Unfolding lemma for `Papers.arxiv_2607_08139.IsNPotent`. -/
theorem isNPotent_def {S : Type*} [Monoid S] (x : S) (n : ℕ) :
    IsNPotent x n ↔ x ^ n = x := by
  rfl

/-- Characterization of `Papers.arxiv_2607_08139.IsNPotent` as `x ^ n = x`. -/
@[simp, grind =]
theorem isNPotent_iff {S : Type*} [Monoid S] (x : S) (n : ℕ) :
    IsNPotent x n ↔ x ^ n = x := by
  rfl

/-- An element `x` of a monoid is `0`-potent if and only if `x = 1`. -/
theorem isNPotent_zero {S : Type*} [Monoid S] (x : S) : IsNPotent x 0 ↔ x = 1 := by
  rw [isNPotent_iff, pow_zero, eq_comm]

/-- Every element `x` of a monoid is `1`-potent. -/
theorem isNPotent_one {S : Type*} [Monoid S] (x : S) : IsNPotent x 1 := by
  rw [isNPotent_iff, pow_one]

/-- An element of a monoid is `2`-potent if and only if it is idempotent. -/
theorem isNPotent_two_iff_isIdempotentElem {S : Type*} [Monoid S] (x : S) :
    IsNPotent x 2 ↔ IsIdempotentElem x := by
  rw [isNPotent_iff, IsIdempotentElem, pow_two]

namespace IsNPotent

/-- Unpacks `IsNPotent x n` into the equality `x ^ n = x`. -/
theorem eq {S : Type*} [Monoid S] {x : S} {n : ℕ} (hx : IsNPotent x n) : x ^ n = x := by
  rwa [← isNPotent_iff]

/-- Zero is `n`-potent in any monoid with zero for every `1 ≤ n`. -/
theorem zero {S : Type*} [MonoidWithZero S] {n : ℕ} (hn : 1 ≤ n) : IsNPotent (0 : S) n := by
  rw [isNPotent_iff]
  exact zero_pow (Nat.one_le_iff_ne_zero.mp hn)

/-- The multiplicative identity `1` is `n`-potent for every `n`. -/
theorem one {S : Type*} [Monoid S] (n : ℕ) : IsNPotent (1 : S) n := by
  rw [isNPotent_iff, one_pow]

/-- In any ring, `-1` is `n`-potent when `n` is odd. -/
theorem neg_one {S : Type*} [Ring S] {n : ℕ} (hn : Odd n) : IsNPotent (-1 : S) n := by
  rw [isNPotent_iff]
  exact hn.neg_one_pow

/-- Monoid homomorphisms preserve `n`-potency. -/
theorem map {R S F : Type*} [Monoid R] [Monoid S] [FunLike F R S] [MonoidHomClass F R S]
    {x : R} {n : ℕ} (hx : IsNPotent x n) (f : F) : IsNPotent (f x) n := by
  rw [isNPotent_iff, ← map_pow, hx.eq]

/-- If `x` is `n`-potent with `2 ≤ n`, then `x ^ (n - 1)` is idempotent. -/
theorem pow_pred_isIdempotentElem {S : Type*} [Monoid S] {x : S} {n : ℕ}
    (hx : IsNPotent x n) (hn : 2 ≤ n) : IsIdempotentElem (x ^ (n - 1)) := by
  rw [IsIdempotentElem, ← pow_add, show n - 1 + (n - 1) = n + (n - 2) by omega,
    pow_add, hx.eq, ← pow_succ', show n - 2 + 1 = n - 1 by omega]

/-- If `x` is `n`-potent with `1 ≤ n`, then `x ^ (n - 1) * x = x`. -/
theorem pow_pred_mul_self {S : Type*} [Monoid S] {x : S} {n : ℕ}
    (hx : IsNPotent x n) (hn : 1 ≤ n) : x ^ (n - 1) * x = x := by
  rw [← pow_succ, Nat.sub_add_cancel hn, hx.eq]

/-- If `x` is `n`-potent with `1 ≤ n`, then `x * x ^ (n - 1) = x`. -/
theorem self_mul_pow_pred {S : Type*} [Monoid S] {x : S} {n : ℕ}
    (hx : IsNPotent x n) (hn : 1 ≤ n) : x * x ^ (n - 1) = x := by
  rw [← pow_succ', Nat.sub_add_cancel hn, hx.eq]

/-- If an `n`-potent element `x` (`1 ≤ n`) is a unit, then `x ^ (n - 1) = 1`. -/
theorem pow_pred_eq_one_of_isUnit {S : Type*} [Monoid S] {x : S} {n : ℕ}
    (hx : IsNPotent x n) (hn : 1 ≤ n) (hu : IsUnit x) : x ^ (n - 1) = 1 :=
  hu.mul_left_inj.mp (by rw [one_mul]; exact hx.pow_pred_mul_self hn)

end IsNPotent

/-! ### Geometric Sum Factorizations -/

/-- Noncommutative geometric sum factorization `x ^ m - 1 = (x - 1) * ∑ k ∈ range m, x ^ k`. -/
theorem pow_sub_one_eq_sub_one_mul_sum_range {S : Type*} [Ring S] (x : S) (m : ℕ) :
    x ^ m - 1 = (x - 1) * ∑ k ∈ Finset.range m, x ^ k :=
  (mul_geom_sum x m).symm

/-- Noncommutative geometric sum factorization `x ^ m - 1 = (∑ k ∈ range m, x ^ k) * (x - 1)`. -/
theorem pow_sub_one_eq_sum_range_mul_sub_one {S : Type*} [Ring S] (x : S) (m : ℕ) :
    x ^ m - 1 = (∑ k ∈ Finset.range m, x ^ k) * (x - 1) :=
  (geom_sum_mul x m).symm

/-- In any ring, `x - 1` commutes with `∑ k ∈ Finset.range m, x ^ k`. -/
theorem commute_sub_one_sum_range {S : Type*} [Ring S] (x : S) (m : ℕ) :
    Commute (x - 1) (∑ k ∈ Finset.range m, x ^ k) :=
  Commute.sum_right _ _ _ fun k _ ↦ ((Commute.refl x).sub_left (Commute.one_left _)).pow_right k

/-! ### Higher-Degree Anticommutator and Commutators -/

/-- The anticommutator of degree `n` of two ring elements `a` and `b`, defined by
`(a + b) ^ n - a ^ n - b ^ n`. -/
def higherAnticommutator {S : Type*} [Ring S] (a b : S) (n : ℕ) : S :=
  (a + b) ^ n - a ^ n - b ^ n

/-- Unfolding lemma for `Papers.arxiv_2607_08139.higherAnticommutator`. -/
theorem higherAnticommutator_def {S : Type*} [Ring S] (a b : S) (n : ℕ) :
    higherAnticommutator a b n = (a + b) ^ n - a ^ n - b ^ n := by
  rfl

/-- At degree `2`, the higher anticommutator reduces to `a * b + b * a`. -/
@[simp, grind =]
theorem higherAnticommutator_two {S : Type*} [Ring S] (a b : S) :
    higherAnticommutator a b 2 = a * b + b * a := by
  rw [higherAnticommutator_def]
  noncomm_ring

/-- For `1 ≤ n`, the degree-`n` anticommutator with `0` on the left vanishes. -/
theorem higherAnticommutator_zero_left {S : Type*} [Ring S] (b : S) {n : ℕ} (hn : 1 ≤ n) :
    higherAnticommutator 0 b n = 0 := by
  rw [higherAnticommutator_def, zero_add, zero_pow (Nat.one_le_iff_ne_zero.mp hn), sub_zero,
    sub_self]

/-- For `1 ≤ n`, the degree-`n` anticommutator with `0` on the right vanishes. -/
theorem higherAnticommutator_zero_right {S : Type*} [Ring S] (a : S) {n : ℕ} (hn : 1 ≤ n) :
    higherAnticommutator a 0 n = 0 := by
  rw [higherAnticommutator_def, add_zero, zero_pow (Nat.one_le_iff_ne_zero.mp hn), sub_self,
    sub_zero]

/-- Ring homomorphisms preserve the degree-`n` anticommutator. -/
@[simp]
theorem map_higherAnticommutator {R S F : Type*} [Ring R] [Ring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (a b : R) (n : ℕ) :
    f (higherAnticommutator a b n) = higherAnticommutator (f a) (f b) n := by
  simp [higherAnticommutator_def]

/-- Factorization of the degree-`n` anticommutator of two `n`-potent elements (`2 ≤ n`) as
`(a + b) * ((a + b) ^ (n - 1) - 1)`. -/
theorem higherAnticommutator_eq_of_isNPotent {S : Type*} [Ring S] {a b : S} {n : ℕ}
    (hn : 2 ≤ n) (ha : IsNPotent a n) (hb : IsNPotent b n) :
    higherAnticommutator a b n = (a + b) * ((a + b) ^ (n - 1) - 1) := by
  have hn1 : 1 ≤ n := by omega
  rw [higherAnticommutator_def, ha.eq, hb.eq, sub_sub]
  conv_lhs =>
    lhs
    rw [← Nat.sub_add_cancel hn1, pow_succ']
  rw [mul_sub_one]

/-- Geometric-sum factorization of the degree-`n` anticommutator of two `n`-potent elements
(`2 ≤ n`). -/
theorem higherAnticommutator_eq_factor_geomSum {S : Type*} [Ring S] {a b : S} {n : ℕ}
    (hn : 2 ≤ n) (ha : IsNPotent a n) (hb : IsNPotent b n) :
    higherAnticommutator a b n =
      (a + b) * (a + b - 1) * ∑ k ∈ Finset.range (n - 1), (a + b) ^ k := by
  rw [higherAnticommutator_eq_of_isNPotent hn ha hb,
    pow_sub_one_eq_sub_one_mul_sum_range (a + b) (n - 1), mul_assoc]

/-- The left commutator of degree `n` of two ring elements `a` and `b`, defined by
`(a - b) * (a + b) ^ (n - 1) - (a ^ n - b ^ n)`. -/
def higherLeftCommutator {S : Type*} [Ring S] (a b : S) (n : ℕ) : S :=
  (a - b) * (a + b) ^ (n - 1) - (a ^ n - b ^ n)

/-- The right commutator of degree `n` of two ring elements `a` and `b`, defined by
`(a + b) ^ (n - 1) * (a - b) - (a ^ n - b ^ n)`. -/
def higherRightCommutator {S : Type*} [Ring S] (a b : S) (n : ℕ) : S :=
  (a + b) ^ (n - 1) * (a - b) - (a ^ n - b ^ n)

/-- Unfolding lemma for `Papers.arxiv_2607_08139.higherLeftCommutator`. -/
theorem higherLeftCommutator_def {S : Type*} [Ring S] (a b : S) (n : ℕ) :
    higherLeftCommutator a b n = (a - b) * (a + b) ^ (n - 1) - (a ^ n - b ^ n) := by
  rfl

/-- Unfolding lemma for `Papers.arxiv_2607_08139.higherRightCommutator`. -/
theorem higherRightCommutator_def {S : Type*} [Ring S] (a b : S) (n : ℕ) :
    higherRightCommutator a b n = (a + b) ^ (n - 1) * (a - b) - (a ^ n - b ^ n) := by
  rfl

/-- At degree `2`, the higher left commutator reduces to `a * b - b * a`. -/
@[simp, grind =]
theorem higherLeftCommutator_two {S : Type*} [Ring S] (a b : S) :
    higherLeftCommutator a b 2 = a * b - b * a := by
  rw [higherLeftCommutator_def]
  noncomm_ring

/-- At degree `2`, the higher right commutator reduces to `b * a - a * b`. -/
@[simp, grind =]
theorem higherRightCommutator_two {S : Type*} [Ring S] (a b : S) :
    higherRightCommutator a b 2 = b * a - a * b := by
  rw [higherRightCommutator_def]
  noncomm_ring

/-- At degree `2`, the higher right commutator is the negation of the higher left commutator. -/
theorem higherRightCommutator_two_eq_neg_higherLeftCommutator_two {S : Type*} [Ring S] (a b : S) :
    higherRightCommutator a b 2 = -higherLeftCommutator a b 2 := by
  rw [higherRightCommutator_two, higherLeftCommutator_two, neg_sub]

/-- Ring homomorphisms preserve the degree-`n` left commutator. -/
@[simp]
theorem map_higherLeftCommutator {R S F : Type*} [Ring R] [Ring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (a b : R) (n : ℕ) :
    f (higherLeftCommutator a b n) = higherLeftCommutator (f a) (f b) n := by
  simp [higherLeftCommutator_def]

/-- Ring homomorphisms preserve the degree-`n` right commutator. -/
@[simp]
theorem map_higherRightCommutator {R S F : Type*} [Ring R] [Ring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (a b : R) (n : ℕ) :
    f (higherRightCommutator a b n) = higherRightCommutator (f a) (f b) n := by
  simp [higherRightCommutator_def]

/-- Factorization of the degree-`n` left commutator of two `n`-potent elements as
`(a - b) * ((a + b) ^ (n - 1) - 1)`. -/
theorem higherLeftCommutator_eq_of_isNPotent {S : Type*} [Ring S] {a b : S} {n : ℕ}
    (ha : IsNPotent a n) (hb : IsNPotent b n) :
    higherLeftCommutator a b n = (a - b) * ((a + b) ^ (n - 1) - 1) := by
  rw [higherLeftCommutator_def, ha.eq, hb.eq, mul_sub_one]

/-- Factorization of the degree-`n` right commutator of two `n`-potent elements as
`((a + b) ^ (n - 1) - 1) * (a - b)`. -/
theorem higherRightCommutator_eq_of_isNPotent {S : Type*} [Ring S] {a b : S} {n : ℕ}
    (ha : IsNPotent a n) (hb : IsNPotent b n) :
    higherRightCommutator a b n = ((a + b) ^ (n - 1) - 1) * (a - b) := by
  rw [higherRightCommutator_def, ha.eq, hb.eq, sub_one_mul]

/-- Geometric-sum factorization of the degree-`n` left commutator of two `n`-potent elements. -/
theorem higherLeftCommutator_eq_factor_geomSum {S : Type*} [Ring S] {a b : S} {n : ℕ}
    (ha : IsNPotent a n) (hb : IsNPotent b n) :
    higherLeftCommutator a b n =
      (a - b) * ((a + b - 1) * ∑ k ∈ Finset.range (n - 1), (a + b) ^ k) := by
  rw [higherLeftCommutator_eq_of_isNPotent ha hb,
    pow_sub_one_eq_sub_one_mul_sum_range (a + b) (n - 1)]

/-- Geometric-sum factorization of the degree-`n` right commutator of two `n`-potent elements. -/
theorem higherRightCommutator_eq_factor_geomSum {S : Type*} [Ring S] {a b : S} {n : ℕ}
    (ha : IsNPotent a n) (hb : IsNPotent b n) :
    higherRightCommutator a b n =
      ((a + b - 1) * ∑ k ∈ Finset.range (n - 1), (a + b) ^ k) * (a - b) := by
  rw [higherRightCommutator_eq_of_isNPotent ha hb,
    pow_sub_one_eq_sub_one_mul_sum_range (a + b) (n - 1)]

/-! ### Noncommutative Word Products and Word Sums -/

/-- The noncommutative product of a word of length `n` in generators `a` (at `true`) and `b`
(at `false`), indexed by `w : Fin n → Bool`. -/
def wordProd {S : Type*} [Monoid S] (a b : S) {n : ℕ} (w : Fin n → Bool) : S :=
  (List.ofFn fun i ↦ if w i then a else b).prod

/-- Unfolding lemma for `Papers.arxiv_2607_08139.wordProd`. -/
theorem wordProd_def {S : Type*} [Monoid S] (a b : S) {n : ℕ} (w : Fin n → Bool) :
    wordProd a b w = (List.ofFn fun i ↦ if w i then a else b).prod := by
  rfl

/-- The empty word product equals `1`. -/
@[simp]
theorem wordProd_zero {S : Type*} [Monoid S] (a b : S) (w : Fin 0 → Bool) :
    wordProd a b w = 1 := by
  rw [wordProd_def, List.ofFn_zero, List.prod_nil]

/-- Prepending `c : Bool` via `Fin.cons` multiplies `wordProd` on the left by `a` or `b`. -/
theorem wordProd_succ_cons {S : Type*} [Monoid S] (a b : S) {n : ℕ} (c : Bool)
    (w : Fin n → Bool) :
    wordProd a b (Fin.cons c w) = (if c then a else b) * wordProd a b w := by
  rw [wordProd_def, wordProd_def]
  have hcomp : (fun i : Fin (n + 1) ↦
      if (Fin.cons c w : Fin (n + 1) → Bool) i = true then a else b) =
      Fin.cons (if c = true then a else b) (fun i : Fin n ↦ if w i = true then a else b) := by
    ext i
    cases i using Fin.cases <;> simp
  rw [hcomp, List.ofFn_cons, List.prod_cons]

/-- Appending `c : Bool` via `Fin.snoc` multiplies `wordProd` on the right by `a` or `b`. -/
theorem wordProd_succ_snoc {S : Type*} [Monoid S] (a b : S) {n : ℕ} (w : Fin n → Bool)
    (c : Bool) :
    wordProd a b (Fin.snoc w c) = wordProd a b w * (if c then a else b) := by
  rw [wordProd_def, wordProd_def]
  have hcomp : (fun i : Fin (n + 1) ↦
      if (Fin.snoc w c : Fin (n + 1) → Bool) i = true then a else b) =
      Fin.snoc (fun i : Fin n ↦ if w i = true then a else b) (if c = true then a else b) := by
    ext i
    cases i using Fin.lastCases <;> simp
  rw [hcomp, List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one]

/-- The word product of the all-`true` word of length `n` is `a ^ n`. -/
theorem wordProd_const_true {S : Type*} [Monoid S] (a b : S) (n : ℕ) :
    wordProd a b (fun _ : Fin n ↦ true) = a ^ n := by
  rw [wordProd_def]
  simp only [↓reduceIte, List.ofFn_const, List.prod_replicate]

/-- The word product of the all-`false` word of length `n` is `b ^ n`. -/
theorem wordProd_const_false {S : Type*} [Monoid S] (a b : S) (n : ℕ) :
    wordProd a b (fun _ : Fin n ↦ false) = b ^ n := by
  rw [wordProd_def]
  simp only [Bool.false_eq_true, ↓reduceIte, List.ofFn_const, List.prod_replicate]

/-- Left multiplication by `a` (`c = true`) or `b` (`c = false`) turns the sum of all
length-`n` word products into the sum over `Fin.cons c w`. -/
theorem mul_sum_wordProd {S : Type*} [Semiring S] (a b : S) (n : ℕ) (c : Bool) :
    (if c then a else b) * ∑ w : Fin n → Bool, wordProd a b w =
      ∑ w : Fin n → Bool, wordProd a b (Fin.cons c w) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [wordProd_succ_cons]

/-- Right multiplication by `a` (`c = true`) or `b` (`c = false`) turns the sum of all
length-`n` word products into the sum over `Fin.snoc w c`. -/
theorem sum_wordProd_mul {S : Type*} [Semiring S] (a b : S) (n : ℕ) (c : Bool) :
    (∑ w : Fin n → Bool, wordProd a b w) * (if c then a else b) =
      ∑ w : Fin n → Bool, wordProd a b (Fin.snoc w c) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [wordProd_succ_snoc]

/-- Noncommutative expansion of `(a + b) ^ n` as the sum of all `wordProd a b w` over
`w : Fin n → Bool`. -/
theorem add_pow_eq_sum_wordProd {S : Type*} [Semiring S] (a b : S) (n : ℕ) :
    (a + b) ^ n = ∑ w : Fin n → Bool, wordProd a b w := by
  induction n with
  | zero =>
    rw [pow_zero, Fintype.sum_unique]
    exact (wordProd_zero a b default).symm
  | succ n ih =>
    rw [pow_succ', ih, add_mul]
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool)
      (fun p ↦ wordProd a b (Fin.cons p.1 p.2)) (fun w ↦ wordProd a b w) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [← mul_sum_wordProd a b n true, ← mul_sum_wordProd a b n false]
    simp only [↓reduceIte, Bool.false_eq_true]

/-- Sum of `wordProd a b (Fin.cons c w)` equals the filtered sum over length-`(n + 1)` words
starting with `c`. -/
theorem sum_wordProd_cons_eq_filter {S : Type*} [Semiring S] (a b : S) (n : ℕ) (c : Bool) :
    ∑ w : Fin n → Bool, wordProd a b (Fin.cons c w) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) → Bool ↦ w 0 = c), wordProd a b w := by
  refine Finset.sum_bij (fun w _ ↦ Fin.cons c w)
    (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun _ _ _ _ h ↦ (Fin.cons_inj.mp h).2)
    (fun w hw ↦ ⟨Fin.tail w, Finset.mem_univ _,
      by rw [← (Finset.mem_filter.mp hw).2, Fin.cons_self_tail]⟩)
    (fun _ _ ↦ rfl)

/-- Sum of `wordProd a b (Fin.snoc w c)` equals the filtered sum over length-`(n + 1)` words
ending with `c`. -/
theorem sum_wordProd_snoc_eq_filter {S : Type*} [Semiring S] (a b : S) (n : ℕ) (c : Bool) :
    ∑ w : Fin n → Bool, wordProd a b (Fin.snoc w c) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) → Bool ↦ w (Fin.last n) = c),
        wordProd a b w := by
  refine Finset.sum_bij (fun w _ ↦ Fin.snoc w c)
    (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun _ _ _ _ h ↦ (Fin.snoc_inj.mp h).1)
    (fun w hw ↦ ⟨Fin.init w, Finset.mem_univ _,
      by rw [← (Finset.mem_filter.mp hw).2, Fin.snoc_init_self]⟩)
    (fun _ _ ↦ rfl)

/-- Sum `W_{n,k}(a, b)` of all words of length `n` in `a` and `b` in which `a` occurs `k` times. -/
def wordSumAnticomm {S : Type*} [Semiring S] (a b : S) (n k : ℕ) : S :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦
    (Finset.univ.filter fun i ↦ w i = true).card = k), wordProd a b w

/-- Unfolding lemma for `Papers.arxiv_2607_08139.wordSumAnticomm`. -/
theorem wordSumAnticomm_def {S : Type*} [Semiring S] (a b : S) (n k : ℕ) :
    wordSumAnticomm a b n k =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦
        (Finset.univ.filter fun i ↦ w i = true).card = k), wordProd a b w := by
  rfl

/-- Sum `U_{n,k}(a, b)` of all words of length `n` beginning with `a` in which `a` occurs `k`
times. Evaluates to `0` when `n = 0`. -/
def wordSumLeftCommA {S : Type*} [Semiring S] (a b : S) (n k : ℕ) : S :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦
    (∃ h : 0 < n, w ⟨0, h⟩ = true) ∧
      (Finset.univ.filter fun i ↦ w i = true).card = k), wordProd a b w

/-- Unfolding lemma for `Papers.arxiv_2607_08139.wordSumLeftCommA`. -/
theorem wordSumLeftCommA_def {S : Type*} [Semiring S] (a b : S) (n k : ℕ) :
    wordSumLeftCommA a b n k =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦
        (∃ h : 0 < n, w ⟨0, h⟩ = true) ∧
          (Finset.univ.filter fun i ↦ w i = true).card = k), wordProd a b w := by
  rfl

/-- Sum `V_{n,k}(a, b)` of all words of length `n` beginning with `b` in which `b` occurs `k`
times. Evaluates to `0` when `n = 0`. -/
def wordSumLeftCommB {S : Type*} [Semiring S] (a b : S) (n k : ℕ) : S :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦
    (∃ h : 0 < n, w ⟨0, h⟩ = false) ∧
      (Finset.univ.filter fun i ↦ w i = false).card = k), wordProd a b w

/-- Unfolding lemma for `Papers.arxiv_2607_08139.wordSumLeftCommB`. -/
theorem wordSumLeftCommB_def {S : Type*} [Semiring S] (a b : S) (n k : ℕ) :
    wordSumLeftCommB a b n k =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦
        (∃ h : 0 < n, w ⟨0, h⟩ = false) ∧
          (Finset.univ.filter fun i ↦ w i = false).card = k), wordProd a b w := by
  rfl

/-- Sum `\widetilde{U_{n,k}}(a, b)` of all words of length `n` ending with `a` in which `a`
occurs `k` times. Evaluates to `0` when `n = 0`. -/
def wordSumRightCommA {S : Type*} [Semiring S] (a b : S) (n k : ℕ) : S :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦
    (∃ h : 0 < n, w ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ = true) ∧
      (Finset.univ.filter fun i ↦ w i = true).card = k), wordProd a b w

/-- Unfolding lemma for `Papers.arxiv_2607_08139.wordSumRightCommA`. -/
theorem wordSumRightCommA_def {S : Type*} [Semiring S] (a b : S) (n k : ℕ) :
    wordSumRightCommA a b n k =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦
        (∃ h : 0 < n, w ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ = true) ∧
          (Finset.univ.filter fun i ↦ w i = true).card = k), wordProd a b w := by
  rfl

/-- Sum `\widetilde{V_{n,k}}(a, b)` of all words of length `n` ending with `b` in which `b`
occurs `k` times. Evaluates to `0` when `n = 0`. -/
def wordSumRightCommB {S : Type*} [Semiring S] (a b : S) (n k : ℕ) : S :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦
    (∃ h : 0 < n, w ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ = false) ∧
      (Finset.univ.filter fun i ↦ w i = false).card = k), wordProd a b w

/-- Unfolding lemma for `Papers.arxiv_2607_08139.wordSumRightCommB`. -/
theorem wordSumRightCommB_def {S : Type*} [Semiring S] (a b : S) (n k : ℕ) :
    wordSumRightCommB a b n k =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦
        (∃ h : 0 < n, w ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ = false) ∧
          (Finset.univ.filter fun i ↦ w i = false).card = k), wordProd a b w := by
  rfl

/-! ### Rings with Only Trivial Idempotents -/

/-- A semiring `S` has only trivial idempotents if every idempotent element of `S` equals `0`
or `1`. -/
def OnlyTrivialIdempotents (S : Type*) [Semiring S] : Prop :=
  ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1

/-- Unfolding lemma for `Papers.arxiv_2607_08139.OnlyTrivialIdempotents`. -/
theorem onlyTrivialIdempotents_def (S : Type*) [Semiring S] :
    OnlyTrivialIdempotents S ↔ ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rfl

/-- Characterization of `Papers.arxiv_2607_08139.OnlyTrivialIdempotents`. -/
@[simp, grind =]
theorem onlyTrivialIdempotents_iff (S : Type*) [Semiring S] :
    OnlyTrivialIdempotents S ↔ ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rfl

/-- Any semiring with nonzero cancellation has only trivial idempotents. -/
theorem onlyTrivialIdempotents_of_isCancelMulZero (S : Type*) [Semiring S] [IsCancelMulZero S] :
    OnlyTrivialIdempotents S :=
  fun _ he ↦ IsIdempotentElem.iff_eq_zero_or_one.mp he

/-- Any possibly noncommutative local ring has only trivial idempotents. -/
theorem onlyTrivialIdempotents_of_isLocalRing (S : Type*) [Ring S] [IsLocalRing S] :
    OnlyTrivialIdempotents S :=
  fun _ he ↦ he.eq_zero_or_eq_one_of_isLocalRing

/-- The ring of integers `ℤ` has only trivial idempotents. -/
theorem onlyTrivialIdempotents_int : OnlyTrivialIdempotents ℤ :=
  onlyTrivialIdempotents_of_isCancelMulZero ℤ

/-- The field of rationals `ℚ` has only trivial idempotents. -/
theorem onlyTrivialIdempotents_rat : OnlyTrivialIdempotents ℚ :=
  onlyTrivialIdempotents_of_isCancelMulZero ℚ

/-- `ZMod 3` has only trivial idempotents. -/
theorem onlyTrivialIdempotents_zmod_three : OnlyTrivialIdempotents (ZMod 3) := by
  rw [onlyTrivialIdempotents_iff]
  simp_rw [isIdempotentElem_iff]
  decide

/-- `ZMod 4` has only trivial idempotents. -/
theorem onlyTrivialIdempotents_zmod_four : OnlyTrivialIdempotents (ZMod 4) := by
  rw [onlyTrivialIdempotents_iff]
  simp_rw [isIdempotentElem_iff]
  decide

/-- `ZMod 6` does not have only trivial idempotents (witnessed by `3`). -/
theorem not_onlyTrivialIdempotents_zmod_six : ¬ OnlyTrivialIdempotents (ZMod 6) := by
  rw [onlyTrivialIdempotents_iff]
  simp_rw [isIdempotentElem_iff]
  decide

/-! ### Genuine Tripotents -/

/-- An element `r` of a ring `S` is a genuine tripotent if `r ^ 3 = r`, neither `r` nor `-r` is
idempotent, and `r ^ 2 ≠ 1`. -/
def IsGenuineTripotent {S : Type*} [Ring S] (r : S) : Prop :=
  r ^ 3 = r ∧ ¬ IsIdempotentElem r ∧ ¬ IsIdempotentElem (-r) ∧ r ^ 2 ≠ 1

/-- Unfolding lemma for `Papers.arxiv_2607_08139.IsGenuineTripotent`. -/
theorem isGenuineTripotent_def {S : Type*} [Ring S] (r : S) :
    IsGenuineTripotent r ↔
      r ^ 3 = r ∧ ¬ IsIdempotentElem r ∧ ¬ IsIdempotentElem (-r) ∧ r ^ 2 ≠ 1 := by
  rfl

/-- Characterization of `Papers.arxiv_2607_08139.IsGenuineTripotent`. -/
@[simp, grind =]
theorem isGenuineTripotent_iff {S : Type*} [Ring S] (r : S) :
    IsGenuineTripotent r ↔
      r ^ 3 = r ∧ ¬ IsIdempotentElem r ∧ ¬ IsIdempotentElem (-r) ∧ r ^ 2 ≠ 1 := by
  rfl

/-- A ring `S` has no genuine tripotents if no element of `S` satisfies
`Papers.arxiv_2607_08139.IsGenuineTripotent`. -/
def HasNoGenuineTripotents (S : Type*) [Ring S] : Prop :=
  ∀ r : S, ¬ IsGenuineTripotent r

/-- Unfolding lemma for `Papers.arxiv_2607_08139.HasNoGenuineTripotents`. -/
theorem hasNoGenuineTripotents_def (S : Type*) [Ring S] :
    HasNoGenuineTripotents S ↔ ∀ r : S, ¬ IsGenuineTripotent r := by
  rfl

/-- Characterization of `Papers.arxiv_2607_08139.HasNoGenuineTripotents`. -/
@[simp, grind =]
theorem hasNoGenuineTripotents_iff (S : Type*) [Ring S] :
    HasNoGenuineTripotents S ↔ ∀ r : S, ¬ IsGenuineTripotent r := by
  rfl

/-! ### Properties `K_n` and `\overline{K_n}` -/

/-- A ring `S` satisfies Property `K_n` if there exist `n`-potent elements `a, b : S` such that
both `higherLeftCommutator a b n` and `higherRightCommutator a b n` are units in `S`. -/
def PropertyK (S : Type*) [Ring S] (n : ℕ) : Prop :=
  ∃ a b : S, IsNPotent a n ∧ IsNPotent b n ∧
    IsUnit (higherLeftCommutator a b n) ∧ IsUnit (higherRightCommutator a b n)

/-- Unfolding lemma for `Papers.arxiv_2607_08139.PropertyK`. -/
theorem propertyK_def (S : Type*) [Ring S] (n : ℕ) :
    PropertyK S n ↔ ∃ a b : S, IsNPotent a n ∧ IsNPotent b n ∧
      IsUnit (higherLeftCommutator a b n) ∧ IsUnit (higherRightCommutator a b n) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_08139.PropertyK`. -/
@[simp, grind =]
theorem propertyK_iff (S : Type*) [Ring S] (n : ℕ) :
    PropertyK S n ↔ ∃ a b : S, IsNPotent a n ∧ IsNPotent b n ∧
      IsUnit (higherLeftCommutator a b n) ∧ IsUnit (higherRightCommutator a b n) := by
  rfl

/-- Ring homomorphisms push forward `Papers.arxiv_2607_08139.PropertyK`. -/
theorem PropertyK.map {R S F : Type*} [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S]
    {n : ℕ} (h : PropertyK R n) (f : F) : PropertyK S n := by
  obtain ⟨a, b, ha, hb, hL, hR⟩ := h
  exact ⟨f a, f b, ha.map f, hb.map f,
    by simpa [map_higherLeftCommutator] using hL.map f,
    by simpa [map_higherRightCommutator] using hR.map f⟩

/-- A ring `S` satisfies Property `\overline{K_n}` if there exist `n`-potent elements `a, b : S`
such that `higherAnticommutator a b n` is a unit in `S`. -/
def PropertyKBar (S : Type*) [Ring S] (n : ℕ) : Prop :=
  ∃ a b : S, IsNPotent a n ∧ IsNPotent b n ∧ IsUnit (higherAnticommutator a b n)

/-- Unfolding lemma for `Papers.arxiv_2607_08139.PropertyKBar`. -/
theorem propertyKBar_def (S : Type*) [Ring S] (n : ℕ) :
    PropertyKBar S n ↔
      ∃ a b : S, IsNPotent a n ∧ IsNPotent b n ∧ IsUnit (higherAnticommutator a b n) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_08139.PropertyKBar`. -/
@[simp, grind =]
theorem propertyKBar_iff (S : Type*) [Ring S] (n : ℕ) :
    PropertyKBar S n ↔
      ∃ a b : S, IsNPotent a n ∧ IsNPotent b n ∧ IsUnit (higherAnticommutator a b n) := by
  rfl

/-- Ring homomorphisms push forward `Papers.arxiv_2607_08139.PropertyKBar`. -/
theorem PropertyKBar.map {R S F : Type*} [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S]
    {n : ℕ} (h : PropertyKBar R n) (f : F) : PropertyKBar S n := by
  obtain ⟨a, b, ha, hb, hA⟩ := h
  exact ⟨f a, f b, ha.map f, hb.map f,
    by simpa [map_higherAnticommutator] using hA.map f⟩

end Papers.arxiv_2607_08139
