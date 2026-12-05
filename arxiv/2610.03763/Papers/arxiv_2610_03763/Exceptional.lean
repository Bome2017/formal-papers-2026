module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Arc-disjoint Hamiltonian
   paths in Cayley digraphs with a normal difference subgroup", arXiv:2610.03763 (v1),
   https://arxiv.org/abs/2610.03763v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exceptional Return Residues and Unit Avoidance

This module defines the set of exceptional return residues $\mathcal{F}(q, B) \subseteq
\mathbb{Z}/q\mathbb{Z}$ and establishes its structural properties: integer-lift gcd equivalence,
cardinality bounds for even and odd moduli together with sharp attainability witnesses, involution
and reflection symmetries, avoidance of three consecutive residues, and avoidance of three-term
unit combinations fixing $B$.

Main declarations:
- `exceptionalSet`, `exceptionalSet_def`, `mem_exceptionalSet_iff`
- `gcd_val_eq_int_gcd`, `mem_exceptionalSet_iff_int`
- `exceptionalSet_one`, `exceptionalSet_two`
- `card_exceptionalSet_le_four_of_even`, `card_exceptionalSet_le_six_of_odd`,
  `card_exceptionalSet_le_six`
- `exceptionalSet_twelve_five`, `card_exceptionalSet_twelve_five`
- `exceptionalSet_oneHundredFive_four`, `card_exceptionalSet_oneHundredFive_four`
- `sub_one_sub_mem_exceptionalSet_iff`, `neg_sub_one_mem_exceptionalSet_neg_iff`
- `not_all_three_consecutive_mem_exceptionalSet`, `exists_add_three_notMem_exceptionalSet`,
  `not_all_three_consecutive_mem_exceptionalSet_of_neZero`
- `exists_unit_comb_notMem_exceptionalSet`

## Source correspondence

`main.tex` (`arXiv:2610.03763v1`):
- `\label{eq:Fminus}`, `\label{eq:Fcentral}`: `exceptionalSet`
- Section `\label{sec:failure}` (attainability and symmetries): `exceptionalSet_twelve_five`,
  `exceptionalSet_oneHundredFive_four`, `sub_one_sub_mem_exceptionalSet_iff`,
  `neg_sub_one_mem_exceptionalSet_neg_iff`
- `\label{lem:three}`: `not_all_three_consecutive_mem_exceptionalSet`,
  `exists_add_three_notMem_exceptionalSet`
- `\label{lem:B-units}`: `exists_unit_comb_notMem_exceptionalSet`

Source discrepancies:
None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03763

/-! ### Definition and integer-lift API -/

/-- The exceptional set $\mathcal{F}(q, B) \subseteq \mathbb{Z}/q\mathbb{Z}$ of return residues
that obstruct extension of complementary coset choices. -/
def exceptionalSet (q : ℕ) [NeZero q] (B : ZMod q) : Finset (ZMod q) :=
  let val : ZMod q → ℕ := fun x ↦ (ZMod.finEquiv q).symm x
  (if 2 < Nat.gcd q (val (B - 1)) then ({0, B - 1} : Finset (ZMod q)) else ∅) ∪
  (if 2 < Nat.gcd q (val (B + 1)) then ({-1, B} : Finset (ZMod q)) else ∅) ∪
  (if Odd q ∧ 1 < Nat.gcd q (val (2 * B - 1)) ∧ 1 < Nat.gcd q (val (2 * B + 1)) then
    ({(((q - 1) / 2 : ℕ) : ZMod q), B + (((q - 1) / 2 : ℕ) : ZMod q)} : Finset (ZMod q))
  else ∅)

/-- Definitional expansion of `exceptionalSet`. -/
theorem exceptionalSet_def (q : ℕ) [NeZero q] (B : ZMod q) :
    exceptionalSet q B =
      (if 2 < Nat.gcd q (B - 1).val then ({0, B - 1} : Finset (ZMod q)) else ∅) ∪
      (if 2 < Nat.gcd q (B + 1).val then ({-1, B} : Finset (ZMod q)) else ∅) ∪
      (if Odd q ∧ 1 < Nat.gcd q (2 * B - 1).val ∧ 1 < Nat.gcd q (2 * B + 1).val then
        ({(((q - 1) / 2 : ℕ) : ZMod q), B + (((q - 1) / 2 : ℕ) : ZMod q)} : Finset (ZMod q))
      else ∅) := by
  rcases q with _ | q
  · exact (NeZero.ne 0 rfl).elim
  · rfl

/-- Membership characterization for `exceptionalSet`. -/
@[simp]
theorem mem_exceptionalSet_iff {q : ℕ} [NeZero q] {B u : ZMod q} :
    u ∈ exceptionalSet q B ↔
      (2 < Nat.gcd q (B - 1).val ∧ (u = 0 ∨ u = B - 1)) ∨
      (2 < Nat.gcd q (B + 1).val ∧ (u = -1 ∨ u = B)) ∨
      (Odd q ∧ 1 < Nat.gcd q (2 * B - 1).val ∧ 1 < Nat.gcd q (2 * B + 1).val ∧
        (u = (((q - 1) / 2 : ℕ) : ZMod q) ∨ u = B + (((q - 1) / 2 : ℕ) : ZMod q))) := by
  simp only [exceptionalSet_def, Finset.mem_union]
  constructor
  · rintro ((h | h) | h)
    · split_ifs at h with hg
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        exact Or.inl ⟨hg, h⟩
      · simp at h
    · split_ifs at h with hg
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        exact Or.inr (Or.inl ⟨hg, h⟩)
      · simp at h
    · split_ifs at h with hg
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        exact Or.inr (Or.inr ⟨hg.1, hg.2.1, hg.2.2, h⟩)
      · simp at h
  · rintro (⟨hg, hu⟩ | ⟨hg, hu⟩ | ⟨ho, hg1, hg2, hu⟩)
    · left; left; split_ifs; · simpa using hu
    · left; right; split_ifs; · simpa using hu
    · right; split_ifs with hcond
      · simpa using hu
      · exact absurd ⟨ho, hg1, hg2⟩ hcond

/-- The gcd of `q` with `a.val` agrees with the integer gcd of `q` with any integer
representative of `a`. -/
theorem gcd_val_eq_int_gcd {q : ℕ} [NeZero q] {a : ZMod q} {k : ℤ} (hk : (k : ZMod q) = a) :
    Nat.gcd q a.val = Int.gcd q k := by
  rw [← hk, Nat.gcd_comm, ← Int.gcd_natCast_natCast, ZMod.val_intCast, Int.gcd_emod,
    Int.gcd_comm]

/-- Specialization of `gcd_val_eq_int_gcd` to `B - 1`. -/
theorem gcd_val_sub_one_eq_int_gcd {q : ℕ} [NeZero q] {B : ZMod q} {b : ℤ}
    (hb : (b : ZMod q) = B) : Nat.gcd q (B - 1).val = Int.gcd q (b - 1) :=
  gcd_val_eq_int_gcd (by push_cast; rw [hb])

/-- Specialization of `gcd_val_eq_int_gcd` to `B + 1`. -/
theorem gcd_val_add_one_eq_int_gcd {q : ℕ} [NeZero q] {B : ZMod q} {b : ℤ}
    (hb : (b : ZMod q) = B) : Nat.gcd q (B + 1).val = Int.gcd q (b + 1) :=
  gcd_val_eq_int_gcd (by push_cast; rw [hb])

/-- Specialization of `gcd_val_eq_int_gcd` to `2 * B - 1`. -/
theorem gcd_val_two_mul_sub_one_eq_int_gcd {q : ℕ} [NeZero q] {B : ZMod q} {b : ℤ}
    (hb : (b : ZMod q) = B) : Nat.gcd q (2 * B - 1).val = Int.gcd q (2 * b - 1) :=
  gcd_val_eq_int_gcd (by push_cast; rw [hb])

/-- Specialization of `gcd_val_eq_int_gcd` to `2 * B + 1`. -/
theorem gcd_val_two_mul_add_one_eq_int_gcd {q : ℕ} [NeZero q] {B : ZMod q} {b : ℤ}
    (hb : (b : ZMod q) = B) : Nat.gcd q (2 * B + 1).val = Int.gcd q (2 * b + 1) :=
  gcd_val_eq_int_gcd (by push_cast; rw [hb])

/-- Membership in `exceptionalSet q B` expressed via integer gcds for any lift `b : ℤ` of `B`. -/
theorem mem_exceptionalSet_iff_int {q : ℕ} [NeZero q] {B u : ZMod q} {b : ℤ}
    (hb : (b : ZMod q) = B) :
    u ∈ exceptionalSet q B ↔
      (2 < Int.gcd q (b - 1) ∧ (u = 0 ∨ u = B - 1)) ∨
      (2 < Int.gcd q (b + 1) ∧ (u = -1 ∨ u = B)) ∨
      (Odd q ∧ 1 < Int.gcd q (2 * b - 1) ∧ 1 < Int.gcd q (2 * b + 1) ∧
        (u = (((q - 1) / 2 : ℕ) : ZMod q) ∨ u = B + (((q - 1) / 2 : ℕ) : ZMod q))) := by
  rw [mem_exceptionalSet_iff, gcd_val_sub_one_eq_int_gcd hb, gcd_val_add_one_eq_int_gcd hb,
    gcd_val_two_mul_sub_one_eq_int_gcd hb, gcd_val_two_mul_add_one_eq_int_gcd hb]

/-- The exceptional set modulo `1` is empty. -/
@[simp]
theorem exceptionalSet_one (B : ZMod 1) : exceptionalSet 1 B = ∅ := by
  ext u
  simp [mem_exceptionalSet_iff]

/-- The exceptional set modulo `2` is empty. -/
@[simp]
theorem exceptionalSet_two (B : ZMod 2) : exceptionalSet 2 B = ∅ := by
  ext u
  simp only [mem_exceptionalSet_iff, Finset.notMem_empty, iff_false]
  rintro (⟨hg, _⟩ | ⟨hg, _⟩ | ⟨ho, _⟩)
  · have : Nat.gcd 2 (B - 1).val ≤ 2 := Nat.gcd_le_left _ (by omega)
    omega
  · have : Nat.gcd 2 (B + 1).val ≤ 2 := Nat.gcd_le_left _ (by omega)
    omega
  · exact (by decide : ¬ Odd 2) ho

/-! ### Cardinality bounds and sharp attainability -/

private theorem card_ite_pair_le_two {q : ℕ} (P : Prop) [Decidable P] (a b : ZMod q) :
    (if P then ({a, b} : Finset (ZMod q)) else ∅).card ≤ 2 := by
  split_ifs
  · exact Finset.card_le_two
  · simp

/-- For even `q`, the exceptional set has at most `4` elements. -/
theorem card_exceptionalSet_le_four_of_even {q : ℕ} [NeZero q] (hq : Even q) (B : ZMod q) :
    (exceptionalSet q B).card ≤ 4 := by
  have hno : ¬ Odd q := Nat.not_odd_iff_even.mpr hq
  rw [exceptionalSet_def]
  have h1 := card_ite_pair_le_two (2 < Nat.gcd q (B - 1).val) (0 : ZMod q) (B - 1)
  have h2 := card_ite_pair_le_two (2 < Nat.gcd q (B + 1).val) (-1 : ZMod q) B
  have h3 : (if Odd q ∧ 1 < Nat.gcd q (2 * B - 1).val ∧ 1 < Nat.gcd q (2 * B + 1).val then
      ({(((q - 1) / 2 : ℕ) : ZMod q), B + (((q - 1) / 2 : ℕ) : ZMod q)} : Finset (ZMod q))
      else ∅).card = 0 := by
    simp [hno]
  have hu1 :
      ((if 2 < Nat.gcd q (B - 1).val then ({0, B - 1} : Finset (ZMod q)) else ∅) ∪
        (if 2 < Nat.gcd q (B + 1).val then ({-1, B} : Finset (ZMod q)) else ∅)).card ≤ 4 :=
    (Finset.card_union_le _ _).trans (by omega)
  exact (Finset.card_union_le _ _).trans (by omega)

/-- For odd `q`, the exceptional set has at most `6` elements. -/
theorem card_exceptionalSet_le_six_of_odd {q : ℕ} [NeZero q] (hq : Odd q) (B : ZMod q) :
    (exceptionalSet q B).card ≤ 6 := by
  rw [exceptionalSet_def]
  have h1 := card_ite_pair_le_two (2 < Nat.gcd q (B - 1).val) (0 : ZMod q) (B - 1)
  have h2 := card_ite_pair_le_two (2 < Nat.gcd q (B + 1).val) (-1 : ZMod q) B
  have h3 := card_ite_pair_le_two
    (Odd q ∧ 1 < Nat.gcd q (2 * B - 1).val ∧ 1 < Nat.gcd q (2 * B + 1).val)
    (((q - 1) / 2 : ℕ) : ZMod q) (B + (((q - 1) / 2 : ℕ) : ZMod q))
  simp only [hq, true_and] at h3 ⊢
  have hu1 :
      ((if 2 < Nat.gcd q (B - 1).val then ({0, B - 1} : Finset (ZMod q)) else ∅) ∪
        (if 2 < Nat.gcd q (B + 1).val then ({-1, B} : Finset (ZMod q)) else ∅)).card ≤ 4 :=
    (Finset.card_union_le _ _).trans (by omega)
  exact (Finset.card_union_le _ _).trans (by omega)

/-- For every modulus `q ≥ 1`, the exceptional set has at most `6` elements. -/
theorem card_exceptionalSet_le_six {q : ℕ} [NeZero q] (B : ZMod q) :
    (exceptionalSet q B).card ≤ 6 := by
  rcases Nat.even_or_odd q with hq | hq
  · exact (card_exceptionalSet_le_four_of_even hq B).trans (by omega)
  · exact card_exceptionalSet_le_six_of_odd hq B

/-- Explicit calculation showing $\mathcal{F}(12, 5) = \{0, 4, 5, 11\}$. -/
theorem exceptionalSet_twelve_five :
    exceptionalSet 12 5 = ({0, 4, 5, 11} : Finset (ZMod 12)) := by decide

/-- The bound `4` for even moduli is attained at `(q, B) = (12, 5)`. -/
theorem card_exceptionalSet_twelve_five : (exceptionalSet 12 5).card = 4 := by decide

/-- Explicit calculation showing $\mathcal{F}(105, 4) = \{0, 3, 4, 52, 56, 104\}$. -/
theorem exceptionalSet_oneHundredFive_four :
    exceptionalSet 105 4 = ({0, 3, 4, 52, 56, 104} : Finset (ZMod 105)) := by decide

/-- The bound `6` for odd moduli is attained at `(q, B) = (105, 4)`. -/
theorem card_exceptionalSet_oneHundredFive_four : (exceptionalSet 105 4).card = 6 := by decide

/-! ### Symmetries of the exceptional set -/

private theorem two_mul_half_pred {q : ℕ} (hq : Odd q) :
    (2 : ZMod q) * (((q - 1) / 2 : ℕ) : ZMod q) = -1 := by
  obtain ⟨k, rfl⟩ := hq
  have hk : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hk]
  have h0 : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self _
  push_cast at h0 ⊢
  exact eq_neg_of_add_eq_zero_left h0

private theorem gcd_val_neg {q : ℕ} [NeZero q] (a : ZMod q) :
    Nat.gcd q (-a).val = Nat.gcd q a.val := by
  have h1 : Nat.gcd q a.val = Int.gcd q (a.val : ℤ) := gcd_val_eq_int_gcd (by simp)
  have h2 : Nat.gcd q (-a).val = Int.gcd q (-(a.val : ℤ)) := gcd_val_eq_int_gcd (by simp)
  rw [h1, h2, Int.gcd_neg]

private theorem mem_exceptionalSet_of_sub_one_sub {q : ℕ} [NeZero q] (B u : ZMod q)
    (hu : u ∈ exceptionalSet q B) : B - 1 - u ∈ exceptionalSet q B := by
  simp only [mem_exceptionalSet_iff] at hu ⊢
  rcases hu with ⟨hg, rfl | rfl⟩ | ⟨hg, rfl | rfl⟩ | ⟨ho, hg1, hg2, rfl | rfl⟩
  · left; exact ⟨hg, Or.inr (by ring)⟩
  · left; exact ⟨hg, Or.inl (by ring)⟩
  · right; left; exact ⟨hg, Or.inr (by ring)⟩
  · right; left; exact ⟨hg, Or.inl (by ring)⟩
  · have hc : -1 - (((q - 1) / 2 : ℕ) : ZMod q) = (((q - 1) / 2 : ℕ) : ZMod q) := by
      rw [← two_mul_half_pred ho]; ring
    right; right; refine ⟨ho, hg1, hg2, Or.inr ?_⟩
    calc B - 1 - (((q - 1) / 2 : ℕ) : ZMod q)
        = B + (-1 - (((q - 1) / 2 : ℕ) : ZMod q)) := by ring
      _ = B + (((q - 1) / 2 : ℕ) : ZMod q) := by rw [hc]
  · have hc : -1 - (((q - 1) / 2 : ℕ) : ZMod q) = (((q - 1) / 2 : ℕ) : ZMod q) := by
      rw [← two_mul_half_pred ho]; ring
    right; right; refine ⟨ho, hg1, hg2, Or.inl ?_⟩
    calc B - 1 - (B + (((q - 1) / 2 : ℕ) : ZMod q))
        = -1 - (((q - 1) / 2 : ℕ) : ZMod q) := by ring
      _ = (((q - 1) / 2 : ℕ) : ZMod q) := hc

/-- The involution `u ↦ B - 1 - u` preserves `exceptionalSet q B`. -/
theorem sub_one_sub_mem_exceptionalSet_iff {q : ℕ} [NeZero q] (B u : ZMod q) :
    B - 1 - u ∈ exceptionalSet q B ↔ u ∈ exceptionalSet q B :=
  ⟨fun h ↦ by
      have h' := mem_exceptionalSet_of_sub_one_sub B (B - 1 - u) h
      rwa [show B - 1 - (B - 1 - u) = u by ring] at h',
    mem_exceptionalSet_of_sub_one_sub B u⟩

private theorem neg_sub_one_mem_exceptionalSet_neg {q : ℕ} [NeZero q] (B u : ZMod q)
    (hu : u ∈ exceptionalSet q B) : -u - 1 ∈ exceptionalSet q (-B) := by
  have hg1 : Nat.gcd q (-B - 1).val = Nat.gcd q (B + 1).val := by
    rw [show -B - 1 = -(B + 1) by ring, gcd_val_neg]
  have hg2 : Nat.gcd q (-B + 1).val = Nat.gcd q (B - 1).val := by
    rw [show -B + 1 = -(B - 1) by ring, gcd_val_neg]
  have hg3 : Nat.gcd q (2 * (-B) - 1).val = Nat.gcd q (2 * B + 1).val := by
    rw [show 2 * (-B) - 1 = -(2 * B + 1) by ring, gcd_val_neg]
  have hg4 : Nat.gcd q (2 * (-B) + 1).val = Nat.gcd q (2 * B - 1).val := by
    rw [show 2 * (-B) + 1 = -(2 * B - 1) by ring, gcd_val_neg]
  simp only [mem_exceptionalSet_iff, hg1, hg2, hg3, hg4] at hu ⊢
  rcases hu with ⟨hg, rfl | rfl⟩ | ⟨hg, rfl | rfl⟩ | ⟨ho, hga, hgb, rfl | rfl⟩
  · right; left; exact ⟨hg, Or.inl (by ring)⟩
  · right; left; exact ⟨hg, Or.inr (by ring)⟩
  · left; exact ⟨hg, Or.inl (by ring)⟩
  · left; exact ⟨hg, Or.inr (by ring)⟩
  · have hc : -(((q - 1) / 2 : ℕ) : ZMod q) - 1 = (((q - 1) / 2 : ℕ) : ZMod q) := by
      rw [sub_eq_add_neg, ← two_mul_half_pred ho]; ring
    right; right; exact ⟨ho, hgb, hga, Or.inl hc⟩
  · have hc : -(((q - 1) / 2 : ℕ) : ZMod q) - 1 = (((q - 1) / 2 : ℕ) : ZMod q) := by
      rw [sub_eq_add_neg, ← two_mul_half_pred ho]; ring
    right; right; refine ⟨ho, hgb, hga, Or.inr ?_⟩
    calc -(B + (((q - 1) / 2 : ℕ) : ZMod q)) - 1
        = -B + (-(((q - 1) / 2 : ℕ) : ZMod q) - 1) := by ring
      _ = -B + (((q - 1) / 2 : ℕ) : ZMod q) := by rw [hc]

/-- The reflection `u ↦ -u - 1` maps `exceptionalSet q B` onto `exceptionalSet q (-B)`. -/
theorem neg_sub_one_mem_exceptionalSet_neg_iff {q : ℕ} [NeZero q] (B u : ZMod q) :
    -u - 1 ∈ exceptionalSet q (-B) ↔ u ∈ exceptionalSet q B :=
  ⟨fun h ↦ by
      have h' := neg_sub_one_mem_exceptionalSet_neg (-B) (-u - 1) h
      rwa [show -(-u - 1) - 1 = u by ring, neg_neg] at h',
    neg_sub_one_mem_exceptionalSet_neg B u⟩

/-! ### Three consecutive residues -/

private theorem cast_ne_zero {q : ℕ} (k : ℕ) (hk0 : 0 < k) (hkq : k < q) :
    (k : ZMod q) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact Nat.not_dvd_of_pos_of_lt hk0 hkq h

private theorem false_of_diff_natCast {q : ℕ} (k : ℕ) (hk0 : 0 < k) (hkq : k < q)
    {a b : ZMod q} (hab : a = b) (hd : a - b = (k : ZMod q)) : False :=
  cast_ne_zero k hk0 hkq (by rw [← hd, hab, sub_self])

private theorem not_three_consec_in_pair {q : ℕ} (hq : 3 ≤ q) (a b u : ZMod q)
    (h0 : u = a ∨ u = b) (h1 : u + 1 = a ∨ u + 1 = b) (h2 : u + 2 = a ∨ u + 2 = b) :
    False := by
  rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
  · exact false_of_diff_natCast 1 (by omega) (by omega) (e1.trans e0.symm) (by push_cast; ring)
  · exact false_of_diff_natCast 1 (by omega) (by omega) (e1.trans e0.symm) (by push_cast; ring)
  · exact false_of_diff_natCast 2 (by omega) (by omega) (e2.trans e0.symm) (by push_cast; ring)
  · exact false_of_diff_natCast 1 (by omega) (by omega) (e2.trans e1.symm) (by push_cast; ring)
  · exact false_of_diff_natCast 1 (by omega) (by omega) (e2.trans e1.symm) (by push_cast; ring)
  · exact false_of_diff_natCast 2 (by omega) (by omega) (e2.trans e0.symm) (by push_cast; ring)
  · exact false_of_diff_natCast 1 (by omega) (by omega) (e1.trans e0.symm) (by push_cast; ring)
  · exact false_of_diff_natCast 1 (by omega) (by omega) (e1.trans e0.symm) (by push_cast; ring)

private theorem not_all_three_even_ge_eight {q : ℕ} [NeZero q] (hq8 : 8 ≤ q) (hq : Even q)
    (B u : ZMod q) :
    u ∉ exceptionalSet q B ∨ u + 1 ∉ exceptionalSet q B ∨ u + 2 ∉ exceptionalSet q B := by
  by_contra! h
  rcases h with ⟨hu0, hu1, hu2⟩
  have hno : ¬ Odd q := Nat.not_odd_iff_even.mpr hq
  have hsub : ∀ x ∈ exceptionalSet q B, (x = -1 ∨ x = 0) ∨ (x = B - 1 ∨ x = B) := by
    intro x hx
    rw [mem_exceptionalSet_iff] at hx
    rcases hx with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨ho, _⟩
    · left; right; rfl
    · right; left; rfl
    · left; left; rfl
    · right; right; rfl
    · exact absurd ho hno
  have not_A2 : ∀ x : ZMod q, ¬ ((x = -1 ∨ x = 0) ∧ (x + 2 = -1 ∨ x + 2 = 0)) := by
    intro x ⟨hx, hx2⟩
    rcases hx with rfl | rfl <;> rcases hx2 with h | h
    · exact false_of_diff_natCast 2 (by omega) (by omega) h (by push_cast; ring)
    · exact false_of_diff_natCast 1 (by omega) (by omega) h (by push_cast; ring)
    · exact false_of_diff_natCast 3 (by omega) (by omega) h (by push_cast; ring)
    · exact false_of_diff_natCast 2 (by omega) (by omega) h (by push_cast; ring)
  have not_C2 : ∀ x : ZMod q, ¬ ((x = B - 1 ∨ x = B) ∧ (x + 2 = B - 1 ∨ x + 2 = B)) := by
    intro x ⟨hx, hx2⟩
    rcases hx with rfl | rfl <;> rcases hx2 with h | h
    · exact false_of_diff_natCast 2 (by omega) (by omega) h (by push_cast; ring)
    · exact false_of_diff_natCast 1 (by omega) (by omega) h (by push_cast; ring)
    · exact false_of_diff_natCast 3 (by omega) (by omega) h (by push_cast; ring)
    · exact false_of_diff_natCast 2 (by omega) (by omega) h (by push_cast; ring)
  have hA1 : ∀ x : ZMod q, (x = -1 ∨ x = 0) → (x + 1 = -1 ∨ x + 1 = 0) → x = -1 := by
    intro x hx hx1
    rcases hx with rfl | rfl
    · rfl
    · exfalso
      rcases hx1 with h | h
      · exact false_of_diff_natCast 2 (by omega) (by omega) h (by push_cast; ring)
      · exact false_of_diff_natCast 1 (by omega) (by omega) h (by push_cast; ring)
  have hC1 : ∀ x : ZMod q, (x = B - 1 ∨ x = B) → (x + 1 = B - 1 ∨ x + 1 = B) → x = B - 1 := by
    intro x hx hx1
    rcases hx with rfl | rfl
    · rfl
    · exfalso
      rcases hx1 with h | h
      · exact false_of_diff_natCast 2 (by omega) (by omega) h (by push_cast; ring)
      · exact false_of_diff_natCast 1 (by omega) (by omega) h (by push_cast; ring)
  have hB : B = 1 ∨ B = -1 ∨ B = 2 ∨ B = -2 := by
    rcases hsub u hu0 with hA0 | hC0 <;>
    rcases hsub (u + 1) hu1 with hA1' | hC1' <;>
    rcases hsub (u + 2) hu2 with hA2' | hC2'
    · exact absurd ⟨hA0, hA2'⟩ (not_A2 u)
    · have hu_eq : u = -1 := hA1 u hA0 hA1'
      rw [hu_eq] at hC2'
      rcases hC2' with h | h
      · right; right; left; calc B = (B - 1) + 1 := by ring
          _ = (-1 + 2) + 1 := by rw [h]
          _ = 2 := by ring
      · left; calc B = -1 + 2 := h.symm
          _ = 1 := by ring
    · exact absurd ⟨hA0, hA2'⟩ (not_A2 u)
    · have hC2'' : (u + 1) + 1 = B - 1 ∨ (u + 1) + 1 = B := by
        rwa [show u + 1 + 1 = u + 2 by ring]
      have hc1 : u + 1 = B - 1 := hC1 (u + 1) hC1' hC2''
      have hu_eq : u = B - 2 := eq_sub_of_add_eq (calc u + 2 = (u + 1) + 1 := by ring
        _ = (B - 1) + 1 := by rw [hc1]
        _ = B := by ring)
      rw [hu_eq] at hA0
      rcases hA0 with h | h
      · left; calc B = (B - 2) + 2 := by ring
          _ = -1 + 2 := by rw [h]
          _ = 1 := by ring
      · right; right; left; calc B = (B - 2) + 2 := by ring
          _ = 0 + 2 := by rw [h]
          _ = 2 := by ring
    · have hA2'' : (u + 1) + 1 = -1 ∨ (u + 1) + 1 = 0 := by
        rwa [show u + 1 + 1 = u + 2 by ring]
      have ha1 : u + 1 = -1 := hA1 (u + 1) hA1' hA2''
      have hu_eq : u = -2 := eq_neg_of_add_eq_zero_left (calc u + 2 = (u + 1) + 1 := by ring
        _ = -1 + 1 := by rw [ha1]
        _ = 0 := by ring)
      rw [hu_eq] at hC0
      rcases hC0 with h | h
      · right; left; calc B = (B - 1) + 1 := by ring
          _ = -2 + 1 := by rw [← h]
          _ = -1 := by ring
      · right; right; right; exact h.symm
    · exact absurd ⟨hC0, hC2'⟩ (not_C2 u)
    · have hc0 : u = B - 1 := hC1 u hC0 hC1'
      rw [hc0] at hA2'
      rcases hA2' with h | h
      · right; right; right; calc B = (B - 1 + 2) - 1 := by ring
          _ = -1 - 1 := by rw [h]
          _ = -2 := by ring
      · right; left; calc B = (B - 1 + 2) - 1 := by ring
          _ = 0 - 1 := by rw [h]
          _ = -1 := by ring
    · exact absurd ⟨hC0, hC2'⟩ (not_C2 u)
  rcases hB with rfl | rfl | rfl | rfl
  · have hg : Nat.gcd q ((1 : ZMod q) + 1).val ≤ 2 := by
      rw [gcd_val_eq_int_gcd (k := 2) (by norm_num)]
      norm_cast
      exact Nat.gcd_le_right q (by omega)
    have h0 : ∀ x ∈ exceptionalSet q 1, x = 0 := by
      intro x hx
      rw [mem_exceptionalSet_iff] at hx
      rcases hx with ⟨_, rfl | h⟩ | ⟨hg', _⟩ | ⟨ho, _⟩
      · rfl
      · simpa using h
      · omega
      · exact absurd ho hno
    exact false_of_diff_natCast 1 (by omega) (by omega)
      ((h0 (u + 1) hu1).trans (h0 u hu0).symm) (by push_cast; ring)
  · have hg : Nat.gcd q ((-1 : ZMod q) - 1).val ≤ 2 := by
      rw [gcd_val_eq_int_gcd (k := -2) (by norm_num), Int.gcd_neg]
      norm_cast
      exact Nat.gcd_le_right q (by omega)
    have h0 : ∀ x ∈ exceptionalSet q (-1), x = -1 := by
      intro x hx
      rw [mem_exceptionalSet_iff] at hx
      rcases hx with ⟨hg', _⟩ | ⟨_, rfl | rfl⟩ | ⟨ho, _⟩
      · omega
      · rfl
      · rfl
      · exact absurd ho hno
    exact false_of_diff_natCast 1 (by omega) (by omega)
      ((h0 (u + 1) hu1).trans (h0 u hu0).symm) (by push_cast; ring)
  · have hg : Nat.gcd q ((2 : ZMod q) - 1).val ≤ 2 := by
      rw [gcd_val_eq_int_gcd (k := 1) (by norm_num)]
      simp
    have h0 : ∀ x ∈ exceptionalSet q 2, x = -1 ∨ x = 2 := by
      intro x hx
      rw [mem_exceptionalSet_iff] at hx
      rcases hx with ⟨hg', _⟩ | ⟨_, hx⟩ | ⟨ho, _⟩
      · omega
      · exact hx
      · exact absurd ho hno
    exact not_three_consec_in_pair (by omega) (-1) 2 u (h0 u hu0) (h0 (u + 1) hu1) (h0 (u + 2) hu2)
  · have hg : Nat.gcd q ((-2 : ZMod q) + 1).val ≤ 2 := by
      rw [gcd_val_eq_int_gcd (k := -1) (by norm_num), Int.gcd_neg]
      simp
    have h0 : ∀ x ∈ exceptionalSet q (-2), x = 0 ∨ x = -3 := by
      intro x hx
      rw [mem_exceptionalSet_iff] at hx
      rcases hx with ⟨_, hx⟩ | ⟨hg', _⟩ | ⟨ho, _⟩
      · rcases hx with rfl | rfl
        · left; rfl
        · right; ring
      · omega
      · exact absurd ho hno
    exact not_three_consec_in_pair (by omega) 0 (-3) u (h0 u hu0) (h0 (u + 1) hu1) (h0 (u + 2) hu2)

private theorem odd_ge_seven_pos_cases {q : ℕ} [NeZero q] (hq7 : 7 ≤ q) (hq : Odd q)
    {B u : ZMod q} (h2B : 2 * B = 2 ∨ 2 * B = 3 ∨ 2 * B = 4)
    (hu0 : u ∈ exceptionalSet q B) (hu1 : u + 1 ∈ exceptionalSet q B)
    (hu2 : u + 2 ∈ exceptionalSet q B) : False := by
  have h8 : (8 : ZMod q) ≠ 0 := by
    intro h
    rw [show (8 : ZMod q) = ((8 : ℕ) : ZMod q) by norm_num, ZMod.natCast_eq_zero_iff] at h
    have hle : q ≤ 8 := Nat.le_of_dvd (by omega) h
    have hq78 : q = 7 ∨ q = 8 := by omega
    rcases hq78 with h7 | h8'
    · rw [h7] at h; exact (by decide : ¬ 7 ∣ 8) h
    · rw [h8'] at hq; exact (by decide : ¬ Odd 8) hq
  have h2c : (2 : ZMod q) * (((q - 1) / 2 : ℕ) : ZMod q) = -1 := two_mul_half_pred hq
  have hu2_unit : IsUnit (2 : ZMod q) :=
    IsUnit.of_mul_eq_one (-(((q - 1) / 2 : ℕ) : ZMod q)) (by rw [mul_neg, h2c, neg_neg])
  have hgcd2 : Nat.gcd q (2 : ZMod q).val = 1 := by
    rw [gcd_val_eq_int_gcd (k := 2) (by norm_num)]
    norm_cast
    have hodd : ¬ 2 ∣ q := fun hd ↦ (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hd)) hq
    have hle : Nat.gcd q 2 ≤ 2 := Nat.gcd_le_right q (by omega)
    have hpos : 0 < Nat.gcd q 2 := Nat.gcd_pos_of_pos_right q (by omega)
    interval_cases h : Nat.gcd q 2
    · rfl
    · exfalso; exact hodd (h ▸ Nat.gcd_dvd_left q 2)
  rcases h2B with h2B | h2B | h2B
  · have hB1 : B = 1 := hu2_unit.mul_left_cancel (by rw [h2B, mul_one])
    subst hB1
    have hg2 : Nat.gcd q ((1 : ZMod q) + 1).val ≤ 2 := by
      have : ((1 : ZMod q) + 1) = 2 := by ring
      rw [this, hgcd2]; omega
    have hg3 : Nat.gcd q (2 * (1 : ZMod q) - 1).val = 1 := by
      have : 2 * (1 : ZMod q) - 1 = 1 := by ring
      rw [this, gcd_val_eq_int_gcd (k := 1) (by norm_num)]
      simp
    have h0 : ∀ x ∈ exceptionalSet q 1, x = 0 := by
      intro x hx
      rw [mem_exceptionalSet_iff] at hx
      rcases hx with ⟨_, rfl | h⟩ | ⟨hg, _⟩ | ⟨_, hg, _⟩
      · rfl
      · simpa using h
      · omega
      · omega
    exact false_of_diff_natCast 1 (by omega) (by omega)
      ((h0 (u + 1) hu1).trans (h0 u hu0).symm) (by push_cast; ring)
  · have hg3 : Nat.gcd q (2 * B - 1).val = 1 := by
      have : 2 * B - 1 = 2 := by rw [h2B]; ring
      rw [this, hgcd2]
    have hBm1_unit : IsUnit (B - 1) := by
      refine IsUnit.of_mul_eq_one 2 ?_
      calc (B - 1) * 2 = 2 * B - 2 := by ring
        _ = 3 - 2 := by rw [h2B]
        _ = 1 := by ring
    have hg1 : Nat.gcd q (B - 1).val = 1 := by
      have hcop : Nat.Coprime (B - 1).val q := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact hBm1_unit
      rw [Nat.gcd_comm]
      exact hcop.gcd_eq_one
    have h0 : ∀ x ∈ exceptionalSet q B, x = -1 ∨ x = B := by
      intro x hx
      rw [mem_exceptionalSet_iff] at hx
      rcases hx with ⟨hg, _⟩ | ⟨_, hx⟩ | ⟨_, hg, _⟩
      · omega
      · exact hx
      · omega
    exact not_three_consec_in_pair (by omega) (-1) B u (h0 u hu0) (h0 (u + 1) hu1) (h0 (u + 2) hu2)
  · have hB2 : B = 2 := hu2_unit.mul_left_cancel (by rw [h2B]; ring)
    subst hB2
    have hg1 : Nat.gcd q ((2 : ZMod q) - 1).val = 1 := by
      have : (2 : ZMod q) - 1 = 1 := by ring
      rw [this, gcd_val_eq_int_gcd (k := 1) (by norm_num)]
      simp
    have hmem : ∀ x ∈ exceptionalSet q 2,
        2 * x = -2 ∨ 2 * x = 4 ∨ 2 * x = -1 ∨ 2 * x = 3 := by
      intro x hx
      rw [mem_exceptionalSet_iff] at hx
      rcases hx with ⟨hg, _⟩ | ⟨_, rfl | rfl⟩ | ⟨_, _, _, rfl | rfl⟩
      · omega
      · left; ring
      · right; left; ring
      · right; right; left; exact h2c
      · right; right; right
        calc 2 * (2 + (((q - 1) / 2 : ℕ) : ZMod q))
            = 4 + 2 * (((q - 1) / 2 : ℕ) : ZMod q) := by ring
          _ = 4 + (-1) := by rw [h2c]
          _ = 3 := by ring
    have hne0 : ∀ x ∈ exceptionalSet q 2, x ≠ 0 := by
      intro x hx hx0
      rcases hmem x hx with h | h | h | h <;> rw [hx0, mul_zero] at h
      · exact false_of_diff_natCast 2 (by omega) (by omega) h (by push_cast; ring)
      · exact false_of_diff_natCast 4 (by omega) (by omega) h.symm (by push_cast; ring)
      · exact false_of_diff_natCast 1 (by omega) (by omega) h (by push_cast; ring)
      · exact false_of_diff_natCast 3 (by omega) (by omega) h.symm (by push_cast; ring)
    have hmul2 : ∀ x : ZMod q, 2 * x = 0 → x = 0 := fun x hx ↦
      hu2_unit.mul_left_cancel (by rw [hx, mul_zero])
    have hv0 := hmem u hu0
    have hv1 := hmem (u + 1) hu1
    have hv2 := hmem (u + 2) hu2
    have e1 : 2 * (u + 1) = 2 * u + 2 := by ring
    have e2 : 2 * (u + 2) = 2 * u + 4 := by ring
    rw [e1] at hv1
    rw [e2] at hv2
    rcases hv0 with h | h | h | h <;> rw [h] at hv1 hv2
    · exact hne0 (u + 1) hu1 (hmul2 (u + 1) (by rw [e1, h]; ring))
    · rcases hv1 with h' | h' | h' | h'
      · exact h8 (by calc (8 : ZMod q) = (4 + 2) - (-2) := by ring
          _ = -2 - (-2) := by rw [h']
          _ = 0 := by ring)
      · exact false_of_diff_natCast 2 (by omega) (by omega) h' (by push_cast; ring)
      · have h7 : (7 : ZMod q) = 0 := by
          calc (7 : ZMod q) = (4 + 2) - (-1) := by ring
            _ = -1 - (-1) := by rw [h']
            _ = 0 := by ring
        have hv2' : (1 : ZMod q) = -2 ∨ (1 : ZMod q) = 4 ∨
            (1 : ZMod q) = -1 ∨ (1 : ZMod q) = 3 := by
          have h44 : (4 + 4 : ZMod q) = 1 := by
            calc (4 + 4 : ZMod q) = 7 + 1 := by ring
              _ = 0 + 1 := by rw [h7]
              _ = 1 := by ring
          rwa [h44] at hv2
        rcases hv2' with k | k | k | k
        · exact false_of_diff_natCast 3 (by omega) (by omega) k (by push_cast; ring)
        · exact false_of_diff_natCast 3 (by omega) (by omega) k.symm (by push_cast; ring)
        · exact false_of_diff_natCast 2 (by omega) (by omega) k (by push_cast; ring)
        · exact false_of_diff_natCast 2 (by omega) (by omega) k.symm (by push_cast; ring)
      · exact false_of_diff_natCast 3 (by omega) (by omega) h' (by push_cast; ring)
    · rcases hv1 with h' | h' | h' | h'
      · exact false_of_diff_natCast 3 (by omega) (by omega) h' (by push_cast; ring)
      · exact false_of_diff_natCast 3 (by omega) (by omega) h'.symm (by push_cast; ring)
      · exact false_of_diff_natCast 2 (by omega) (by omega) h' (by push_cast; ring)
      · exact false_of_diff_natCast 2 (by omega) (by omega) h'.symm (by push_cast; ring)
    · rcases hv1 with h' | h' | h' | h'
      · exact hne0 (u + 2) hu2 (hmul2 (u + 2) (by
          rw [e2, h]
          calc (3 : ZMod q) + 4 = (3 + 2) + 2 := by ring
            _ = -2 + 2 := by rw [h']
            _ = 0 := by ring))
      · exact false_of_diff_natCast 1 (by omega) (by omega) h' (by push_cast; ring)
      · exact false_of_diff_natCast 6 (by omega) (by omega) h' (by push_cast; ring)
      · exact false_of_diff_natCast 2 (by omega) (by omega) h' (by push_cast; ring)

private theorem not_all_three_odd_ge_seven {q : ℕ} [NeZero q] (hq7 : 7 ≤ q) (hq : Odd q)
    (B u : ZMod q) :
    u ∉ exceptionalSet q B ∨ u + 1 ∉ exceptionalSet q B ∨ u + 2 ∉ exceptionalSet q B := by
  by_contra! h
  rcases h with ⟨hu0, hu1, hu2⟩
  have h2c : (2 : ZMod q) * (((q - 1) / 2 : ℕ) : ZMod q) = -1 := two_mul_half_pred hq
  let I : ZMod q → Prop := fun y ↦ y = -2 ∨ y = -1 ∨ y = 0
  let J : ZMod q → Prop := fun y ↦ y = 2 * B - 2 ∨ y = 2 * B - 1 ∨ y = 2 * B
  have hIJ : ∀ x ∈ exceptionalSet q B, I (2 * x) ∨ J (2 * x) := by
    intro x hx
    rw [mem_exceptionalSet_iff] at hx
    rcases hx with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, _, _, rfl | rfl⟩
    · left; right; right; ring
    · right; left; ring
    · left; left; ring
    · right; right; right; rfl
    · left; right; left; exact h2c
    · right; right; left
      calc 2 * (B + (((q - 1) / 2 : ℕ) : ZMod q))
          = 2 * B + 2 * (((q - 1) / 2 : ℕ) : ZMod q) := by ring
        _ = 2 * B + (-1) := by rw [h2c]
        _ = 2 * B - 1 := by ring
  have not_I4 : ∀ y : ZMod q, ¬ (I y ∧ I (y + 4)) := by
    intro y ⟨hy, hy4⟩
    rcases hy with rfl | rfl | rfl <;> rcases hy4 with h | h | h
    · exact false_of_diff_natCast 4 (by omega) (by omega) h (by push_cast; ring)
    · exact false_of_diff_natCast 3 (by omega) (by omega) h (by push_cast; ring)
    · exact false_of_diff_natCast 2 (by omega) (by omega) h (by push_cast; ring)
    · exact false_of_diff_natCast 5 (by omega) (by omega) h (by push_cast; ring)
    · exact false_of_diff_natCast 4 (by omega) (by omega) h (by push_cast; ring)
    · exact false_of_diff_natCast 3 (by omega) (by omega) h (by push_cast; ring)
    · exact false_of_diff_natCast 6 (by omega) (by omega) h (by push_cast; ring)
    · exact false_of_diff_natCast 5 (by omega) (by omega) h (by push_cast; ring)
    · exact false_of_diff_natCast 4 (by omega) (by omega) h (by push_cast; ring)
  have hJ_iff : ∀ y : ZMod q, J y ↔ I (y - 2 * B) := by
    intro y
    simp only [I, J]
    constructor <;> rintro (h | h | h)
    · left; rw [h]; ring
    · right; left; rw [h]; ring
    · right; right; rw [h]; ring
    · left; exact (eq_add_of_sub_eq h).trans (by ring)
    · right; left; exact (eq_add_of_sub_eq h).trans (by ring)
    · right; right; exact (eq_add_of_sub_eq h).trans (by ring)
  have not_J4 : ∀ y : ZMod q, ¬ (J y ∧ J (y + 4)) := by
    intro y ⟨hy, hy4⟩
    rw [hJ_iff] at hy hy4
    have hshift : y + 4 - 2 * B = (y - 2 * B) + 4 := by ring
    rw [hshift] at hy4
    exact not_I4 (y - 2 * B) ⟨hy, hy4⟩
  have hI2 : ∀ y : ZMod q, I y → I (y + 2) → y = -2 := by
    intro y hy hy2
    rcases hy with rfl | rfl | rfl
    · rfl
    · exfalso; rcases hy2 with h | h | h
      · exact false_of_diff_natCast 3 (by omega) (by omega) h (by push_cast; ring)
      · exact false_of_diff_natCast 2 (by omega) (by omega) h (by push_cast; ring)
      · exact false_of_diff_natCast 1 (by omega) (by omega) h (by push_cast; ring)
    · exfalso; rcases hy2 with h | h | h
      · exact false_of_diff_natCast 4 (by omega) (by omega) h (by push_cast; ring)
      · exact false_of_diff_natCast 3 (by omega) (by omega) h (by push_cast; ring)
      · exact false_of_diff_natCast 2 (by omega) (by omega) h (by push_cast; ring)
  have hJ2 : ∀ y : ZMod q, J y → J (y + 2) → y = 2 * B - 2 := by
    intro y hy hy2
    rw [hJ_iff] at hy hy2
    have hshift : y + 2 - 2 * B = (y - 2 * B) + 2 := by ring
    rw [hshift] at hy2
    have h0 := hI2 (y - 2 * B) hy hy2
    calc y = (y - 2 * B) + 2 * B := by ring
      _ = -2 + 2 * B := by rw [h0]
      _ = 2 * B - 2 := by ring
  set v : ZMod q := 2 * u
  have hv0 : I v ∨ J v := hIJ u hu0
  have hv1 : I (v + 2) ∨ J (v + 2) := by
    have : 2 * (u + 1) = v + 2 := by ring
    rw [← this]; exact hIJ (u + 1) hu1
  have hv2 : I (v + 4) ∨ J (v + 4) := by
    have : 2 * (u + 2) = v + 4 := by ring
    rw [← this]; exact hIJ (u + 2) hu2
  have h2B_cases :
      (2 * B = 2 ∨ 2 * B = 3 ∨ 2 * B = 4) ∨
      (2 * (-B) = 2 ∨ 2 * (-B) = 3 ∨ 2 * (-B) = 4) := by
    rcases hv0 with h0 | h0 <;> rcases hv1 with h1' | h1' <;> rcases hv2 with h2' | h2'
    · exact absurd ⟨h0, h2'⟩ (not_I4 v)
    · have hv_eq : v = -2 := hI2 v h0 h1'
      rw [hv_eq] at h2'
      rcases h2' with h2' | h2' | h2'
      · left; right; right; calc 2 * B = (2 * B - 2) + 2 := by ring
          _ = (-2 + 4) + 2 := by rw [h2']
          _ = 4 := by ring
      · left; right; left; calc 2 * B = (2 * B - 1) + 1 := by ring
          _ = (-2 + 4) + 1 := by rw [h2']
          _ = 3 := by ring
      · left; left; calc 2 * B = -2 + 4 := h2'.symm
          _ = 2 := by ring
    · exact absurd ⟨h0, h2'⟩ (not_I4 v)
    · have h2'' : J ((v + 2) + 2) := by rwa [show v + 2 + 2 = v + 4 by ring]
      have hv1_eq : v + 2 = 2 * B - 2 := hJ2 (v + 2) h1' h2''
      have hv_eq : v = 2 * B - 4 := eq_sub_of_add_eq (calc v + 4 = (v + 2) + 2 := by ring
        _ = (2 * B - 2) + 2 := by rw [hv1_eq]
        _ = 2 * B := by ring)
      rw [hv_eq] at h0
      rcases h0 with h0 | h0 | h0
      · left; left; calc 2 * B = (2 * B - 4) + 4 := by ring
          _ = -2 + 4 := by rw [h0]
          _ = 2 := by ring
      · left; right; left; calc 2 * B = (2 * B - 4) + 4 := by ring
          _ = -1 + 4 := by rw [h0]
          _ = 3 := by ring
      · left; right; right; calc 2 * B = (2 * B - 4) + 4 := by ring
          _ = 0 + 4 := by rw [h0]
          _ = 4 := by ring
    · have h2'' : I ((v + 2) + 2) := by rwa [show v + 2 + 2 = v + 4 by ring]
      have hv1_eq : v + 2 = -2 := hI2 (v + 2) h1' h2''
      have hv_eq : v = -4 := eq_neg_of_add_eq_zero_left (calc v + 4 = (v + 2) + 2 := by ring
        _ = -2 + 2 := by rw [hv1_eq]
        _ = 0 := by ring)
      rw [hv_eq] at h0
      rcases h0 with h0 | h0 | h0
      · right; left; calc 2 * (-B) = -(2 * B - 2) - 2 := by ring
          _ = -(-4) - 2 := by rw [← h0]
          _ = 2 := by ring
      · right; right; left; calc 2 * (-B) = -(2 * B - 1) - 1 := by ring
          _ = -(-4) - 1 := by rw [← h0]
          _ = 3 := by ring
      · right; right; right; calc 2 * (-B) = -(2 * B) := by ring
          _ = -(-4) := by rw [← h0]
          _ = 4 := by ring
    · exact absurd ⟨h0, h2'⟩ (not_J4 v)
    · have hv_eq : v = 2 * B - 2 := hJ2 v h0 h1'
      rw [hv_eq] at h2'
      rcases h2' with h2' | h2' | h2'
      · right; right; right; calc 2 * (-B) = -((2 * B - 2 + 4) - 2) := by ring
          _ = -(-2 - 2) := by rw [h2']
          _ = 4 := by ring
      · right; right; left; calc 2 * (-B) = -((2 * B - 2 + 4) - 2) := by ring
          _ = -(-1 - 2) := by rw [h2']
          _ = 3 := by ring
      · right; left; calc 2 * (-B) = -((2 * B - 2 + 4) - 2) := by ring
          _ = -(0 - 2) := by rw [h2']
          _ = 2 := by ring
    · exact absurd ⟨h0, h2'⟩ (not_J4 v)
  rcases h2B_cases with hpos | hneg
  · exact odd_ge_seven_pos_cases hq7 hq hpos hu0 hu1 hu2
  · have hr0 : -u - 3 ∈ exceptionalSet q (-B) := by
      have : -u - 3 = -(u + 2) - 1 := by ring
      rw [this, neg_sub_one_mem_exceptionalSet_neg_iff]
      exact hu2
    have hr1 : (-u - 3) + 1 ∈ exceptionalSet q (-B) := by
      have : (-u - 3) + 1 = -(u + 1) - 1 := by ring
      rw [this, neg_sub_one_mem_exceptionalSet_neg_iff]
      exact hu1
    have hr2 : (-u - 3) + 2 ∈ exceptionalSet q (-B) := by
      have : (-u - 3) + 2 = -u - 1 := by ring
      rw [this, neg_sub_one_mem_exceptionalSet_neg_iff]
      exact hu0
    exact odd_ge_seven_pos_cases hq7 hq hneg hr0 hr1 hr2

private theorem not_all_three_mod3 : ∀ B u : ZMod 3,
    u ∉ exceptionalSet 3 B ∨ u + 1 ∉ exceptionalSet 3 B ∨ u + 2 ∉ exceptionalSet 3 B := by
  decide

private theorem not_all_three_mod4 : ∀ B u : ZMod 4,
    u ∉ exceptionalSet 4 B ∨ u + 1 ∉ exceptionalSet 4 B ∨ u + 2 ∉ exceptionalSet 4 B := by
  decide

private theorem not_all_three_mod5 : ∀ B u : ZMod 5,
    u ∉ exceptionalSet 5 B ∨ u + 1 ∉ exceptionalSet 5 B ∨ u + 2 ∉ exceptionalSet 5 B := by
  decide

private theorem not_all_three_mod6 : ∀ B u : ZMod 6,
    u ∉ exceptionalSet 6 B ∨ u + 1 ∉ exceptionalSet 6 B ∨ u + 2 ∉ exceptionalSet 6 B := by
  decide

/-- For every modulus `q ≥ 2`, no three consecutive residues modulo `q` all belong to
`exceptionalSet q B`. -/
theorem not_all_three_consecutive_mem_exceptionalSet {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (B u : ZMod q) :
    u ∉ exceptionalSet q B ∨ u + 1 ∉ exceptionalSet q B ∨ u + 2 ∉ exceptionalSet q B := by
  by_cases hq6 : q ≤ 6
  · interval_cases q
    · simp
    · exact not_all_three_mod3 B u
    · exact not_all_three_mod4 B u
    · exact not_all_three_mod5 B u
    · exact not_all_three_mod6 B u
  · have hq7 : 7 ≤ q := by omega
    rcases Nat.even_or_odd q with hev | hod
    · have hq8 : 8 ≤ q := by
        rcases hev with ⟨k, rfl⟩
        omega
      exact not_all_three_even_ge_eight hq8 hev B u
    · exact not_all_three_odd_ge_seven hq7 hod B u

/-- Existential form of `not_all_three_consecutive_mem_exceptionalSet`. -/
theorem exists_add_three_notMem_exceptionalSet {q : ℕ} [NeZero q] (hq : 2 ≤ q) (B u : ZMod q) :
    ∃ k : Fin 3, u + (k : ZMod q) ∉ exceptionalSet q B := by
  rcases not_all_three_consecutive_mem_exceptionalSet hq B u with h0 | h1 | h2
  · exact ⟨0, by simpa using h0⟩
  · exact ⟨1, by simpa using h1⟩
  · exact ⟨2, by simpa using h2⟩

/-- For every modulus `q ≥ 1`, no three consecutive residues modulo `q` all belong to
`exceptionalSet q B`. -/
theorem not_all_three_consecutive_mem_exceptionalSet_of_neZero {q : ℕ} [NeZero q] (B u : ZMod q) :
    u ∉ exceptionalSet q B ∨ u + 1 ∉ exceptionalSet q B ∨ u + 2 ∉ exceptionalSet q B := by
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · have hq_eq : q = 1 := by have := NeZero.pos q; omega
    subst hq_eq
    left; simp
  · exact not_all_three_consecutive_mem_exceptionalSet hq2 B u

/-! ### Unit-avoidance lemma -/

private theorem cast_half_pred {q q0 : ℕ} (hdvd : q0 ∣ q) (hq : Odd q) :
    ZMod.castHom hdvd (ZMod q0) (((q - 1) / 2 : ℕ) : ZMod q) =
      (((q0 - 1) / 2 : ℕ) : ZMod q0) := by
  have ho0 : Odd q0 := hq.of_dvd_nat hdvd
  have h2c : ((2 : ℕ) : ZMod q) * (((q - 1) / 2 : ℕ) : ZMod q) = -1 := by
    simpa using two_mul_half_pred hq
  have h2c0 : (2 : ZMod q0) * (((q0 - 1) / 2 : ℕ) : ZMod q0) = -1 := two_mul_half_pred ho0
  have hu2 : IsUnit (2 : ZMod q0) :=
    IsUnit.of_mul_eq_one (-(((q0 - 1) / 2 : ℕ) : ZMod q0)) (by rw [mul_neg, h2c0, neg_neg])
  apply hu2.mul_left_cancel
  have hmap := congrArg (ZMod.castHom hdvd (ZMod q0)) h2c
  rw [map_mul, map_natCast, map_neg, map_one] at hmap
  simpa [h2c0] using hmap

private theorem cast_exceptionalSet_mem {q q0 : ℕ} [NeZero q] [NeZero q0]
    (hdvd : q0 ∣ q) {B : ZMod q}
    (hg_sub : Nat.gcd q (B - 1).val = Nat.gcd q0 ((ZMod.castHom hdvd (ZMod q0) B) - 1).val)
    (hg_add : Nat.gcd q (B + 1).val = Nat.gcd q0 ((ZMod.castHom hdvd (ZMod q0) B) + 1).val)
    (hg_2sub :
      Nat.gcd q (2 * B - 1).val = Nat.gcd q0 (2 * (ZMod.castHom hdvd (ZMod q0) B) - 1).val)
    (hg_2add :
      Nat.gcd q (2 * B + 1).val = Nat.gcd q0 (2 * (ZMod.castHom hdvd (ZMod q0) B) + 1).val)
    {y : ZMod q} (hy : y ∈ exceptionalSet q B) :
    ZMod.castHom hdvd (ZMod q0) y ∈ exceptionalSet q0 (ZMod.castHom hdvd (ZMod q0) B) := by
  set π := ZMod.castHom hdvd (ZMod q0)
  rw [mem_exceptionalSet_iff] at hy ⊢
  rcases hy with ⟨hg, rfl | rfl⟩ | ⟨hg, rfl | rfl⟩ | ⟨ho, hg1, hg2, rfl | rfl⟩
  · left; exact ⟨hg_sub ▸ hg, Or.inl (map_zero π)⟩
  · left; exact ⟨hg_sub ▸ hg, Or.inr (by simp)⟩
  · right; left; exact ⟨hg_add ▸ hg, Or.inl (by simp)⟩
  · right; left; exact ⟨hg_add ▸ hg, Or.inr rfl⟩
  · right; right
    exact ⟨ho.of_dvd_nat hdvd, hg_2sub ▸ hg1, hg_2add ▸ hg2, Or.inl (cast_half_pred hdvd ho)⟩
  · right; right
    exact ⟨ho.of_dvd_nat hdvd, hg_2sub ▸ hg1, hg_2add ▸ hg2,
      Or.inr (by rw [map_add, cast_half_pred hdvd ho])⟩

/-- For `q ≥ 2` and units `w, z` modulo `q` fixing `B`, at least one of `u, u + w, u + w + z`
lies outside `exceptionalSet q B`. -/
theorem exists_unit_comb_notMem_exceptionalSet {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (B u w z : ZMod q) (hw : IsUnit w) (hz : IsUnit z) (hwB : w * B = B) (hzB : z * B = B) :
    u ∉ exceptionalSet q B ∨ u + w ∉ exceptionalSet q B ∨ u + w + z ∉ exceptionalSet q B := by
  rcases Nat.eq_or_lt_of_le hq with rfl | hq3
  · left; simp
  let S : Finset ℕ := q.primeFactors.filter (fun p ↦ ¬ p ∣ B.val)
  let T : Finset ℕ := q.primeFactors.filter (fun p ↦ p ∣ B.val)
  let q0 : ℕ := ∏ p ∈ S, p ^ (q.factorization p)
  let q1 : ℕ := ∏ p ∈ T, p ^ (q.factorization p)
  have hq0_pos : 0 < q0 := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)
  have hq0_mul : q0 * q1 = q := by
    have hprod := Finset.prod_filter_mul_prod_filter_not q.primeFactors
      (fun p ↦ p ∣ B.val) (fun p ↦ p ^ (q.factorization p))
    change q1 * q0 = ∏ p ∈ q.primeFactors, p ^ (q.factorization p) at hprod
    rw [mul_comm, hprod, ← Nat.prod_factorization_eq_prod_primeFactors,
      Nat.prod_factorization_pow_eq_self (by omega)]
  have hq0_dvd : q0 ∣ q := ⟨q1, hq0_mul.symm⟩
  have hq0_coprime : Nat.Coprime q0 B.val := by
    refine Nat.coprime_of_dvd fun p hp hp0 hpB ↦ ?_
    obtain ⟨r, hrS, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp0
    have hr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrS).1
    have hpr' : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpr)
    exact (Finset.mem_filter.mp hrS).2 (hpr' ▸ hpB)
  have hdvd_q0 : ∀ {d : ℕ}, d ∣ q → Nat.Coprime d B.val → d ∣ q0 := by
    intro d hdq hdB
    have hdq1 : Nat.Coprime d q1 := by
      refine Nat.coprime_of_dvd fun p hp hpd hp1 ↦ ?_
      obtain ⟨r, hrT, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp1
      have hr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrT).1
      have hpr' : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpr)
      have hpB : p ∣ B.val := hpr' ▸ (Finset.mem_filter.mp hrT).2
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpd, hpB⟩ hdB
    exact hdq1.dvd_of_dvd_mul_right (hq0_mul.symm ▸ hdq)
  have hgcd_eq : ∀ x : ℤ, (∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → ¬ p ∣ B.val) →
      Int.gcd q x = Int.gcd q0 x := by
    intro x hx
    have hdq : Int.gcd q x ∣ q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left q x)
    have hdx : (Int.gcd q x : ℤ) ∣ x := Int.gcd_dvd_right q x
    have hdcop : Nat.Coprime (Int.gcd q x) B.val := by
      refine Nat.coprime_of_dvd fun p hp hpd hpB ↦ ?_
      exact hx p hp ((Int.natCast_dvd_natCast.mpr hpd).trans hdx) hpB
    have h1 : Int.gcd q x ∣ Int.gcd q0 x :=
      Int.dvd_gcd (Int.natCast_dvd_natCast.mpr (hdvd_q0 hdq hdcop)) hdx
    have h2 : Int.gcd q0 x ∣ Int.gcd q x :=
      Int.dvd_gcd
        ((Int.gcd_dvd_left q0 x).trans (Int.natCast_dvd_natCast.mpr hq0_dvd))
        (Int.gcd_dvd_right q0 x)
    exact Nat.dvd_antisymm h1 h2
  have : NeZero q0 := ⟨hq0_pos.ne'⟩
  set π := ZMod.castHom hq0_dvd (ZMod q0)
  have hb_cast : ((B.val : ℤ) : ZMod q) = B := by simp
  have hb_cast0 : ((B.val : ℤ) : ZMod q0) = π B := by
    have h := congrArg π hb_cast
    simp only [map_intCast] at h
    exact h
  have not_dvd_one : ∀ {p : ℕ} {x y : ℤ}, p.Prime → (p : ℤ) ∣ x → (p : ℤ) ∣ y →
      x - y = (1 : ℕ) → False :=
    fun hp hx hy hxy ↦ hp.not_dvd_one (Int.natCast_dvd_natCast.mp (hxy ▸ dvd_sub hx hy))
  have hg_sub : Nat.gcd q (B - 1).val = Nat.gcd q0 (π B - 1).val := by
    rw [gcd_val_sub_one_eq_int_gcd hb_cast, gcd_val_sub_one_eq_int_gcd hb_cast0]
    refine hgcd_eq _ fun p hp hpx hpB ↦
      not_dvd_one hp (Int.natCast_dvd_natCast.mpr hpB) hpx (by push_cast; ring)
  have hg_add : Nat.gcd q (B + 1).val = Nat.gcd q0 (π B + 1).val := by
    rw [gcd_val_add_one_eq_int_gcd hb_cast, gcd_val_add_one_eq_int_gcd hb_cast0]
    refine hgcd_eq _ fun p hp hpx hpB ↦
      not_dvd_one hp hpx (Int.natCast_dvd_natCast.mpr hpB) (by push_cast; ring)
  have hg_2sub : Nat.gcd q (2 * B - 1).val = Nat.gcd q0 (2 * π B - 1).val := by
    rw [gcd_val_two_mul_sub_one_eq_int_gcd hb_cast, gcd_val_two_mul_sub_one_eq_int_gcd hb_cast0]
    refine hgcd_eq _ fun p hp hpx hpB ↦
      not_dvd_one hp (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpB) 2) hpx
        (by push_cast; ring)
  have hg_2add : Nat.gcd q (2 * B + 1).val = Nat.gcd q0 (2 * π B + 1).val := by
    rw [gcd_val_two_mul_add_one_eq_int_gcd hb_cast, gcd_val_two_mul_add_one_eq_int_gcd hb_cast0]
    refine hgcd_eq _ fun p hp hpx hpB ↦
      not_dvd_one hp hpx (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpB) 2)
        (by push_cast; ring)
  have hcast : ∀ y : ZMod q, y ∈ exceptionalSet q B → π y ∈ exceptionalSet q0 (π B) :=
    fun y hy ↦ cast_exceptionalSet_mem hq0_dvd hg_sub hg_add hg_2sub hg_2add hy
  by_cases hq0_le : q0 ≤ 2
  · left
    intro hu
    have hmem := hcast u hu
    rw [mem_exceptionalSet_iff] at hmem
    rcases hmem with ⟨hg, _⟩ | ⟨hg, _⟩ | ⟨ho, hg1, _⟩
    · have : Nat.gcd q0 (π B - 1).val ≤ q0 := Nat.gcd_le_left _ hq0_pos
      omega
    · have : Nat.gcd q0 (π B + 1).val ≤ q0 := Nat.gcd_le_left _ hq0_pos
      omega
    · have hq0_eq1 : q0 = 1 := by
        rcases ho with ⟨k, hk⟩
        omega
      have : Nat.gcd q0 (2 * π B - 1).val ≤ q0 := Nat.gcd_le_left _ hq0_pos
      omega
  · have hq0_ge : 2 ≤ q0 := by omega
    have hB_unit : IsUnit (π B) := by
      have : (B.val : ZMod q0) = π B := by simpa using hb_cast0
      rw [← this, ZMod.isUnit_iff_coprime]
      exact hq0_coprime.symm
    let uw : (ZMod q0)ˣ := Units.map π.toMonoidHom hw.unit
    let uz : (ZMod q0)ˣ := Units.map π.toMonoidHom hz.unit
    have hw1 : π w = 1 := by
      have huw : uw * hB_unit.unit = hB_unit.unit := Units.ext <| by simp [uw, ← map_mul, hwB]
      have h := congrArg Units.val (mul_right_cancel (huw.trans (one_mul _).symm))
      simp only [uw, Units.coe_map, hw.unit_spec, Units.val_one] at h
      exact h
    have hz1 : π z = 1 := by
      have huz : uz * hB_unit.unit = hB_unit.unit := Units.ext <| by simp [uz, ← map_mul, hzB]
      have h := congrArg Units.val (mul_right_cancel (huz.trans (one_mul _).symm))
      simp only [uz, Units.coe_map, hz.unit_spec, Units.val_one] at h
      exact h
    have hw_cast : π (u + w) = π u + 1 := by rw [map_add, hw1]
    have hz_cast : π (u + w + z) = π u + 2 := by rw [map_add, map_add, hw1, hz1]; ring
    rcases not_all_three_consecutive_mem_exceptionalSet hq0_ge (π B) (π u) with h0 | h1 | h2
    · left; exact fun hu ↦ h0 (hcast u hu)
    · right; left; exact fun huw ↦ h1 (hw_cast ▸ hcast (u + w) huw)
    · right; right; exact fun huwz ↦ h2 (hz_cast ▸ hcast (u + w + z) huwz)

end Papers.arxiv_2610_03763
