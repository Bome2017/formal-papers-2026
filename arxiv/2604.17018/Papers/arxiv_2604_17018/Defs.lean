module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alen Andrašek, "On Regular Higher Power
   Rational Diophantine Triples", arXiv:2604.17018, https://arxiv.org/abs/2604.17018. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Finset.Card
public import Mathlib.NumberTheory.FLT.Four
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Regularity Equivalences, Proposition 1, and Section 2.1 Witnesses

This module formalizes the foundational definitions, regularity characterizations, Fermat
fourth-power difference descent, Proposition 1, introductory examples,
the Batta--Szikszai--Tengely even-power family, the Section 2.1
special case $\alpha = 2$, and Remark 1
from Alen Andrašek, *On Regular Higher Power Rational Diophantine Triples* (`arXiv:2604.17018v2`),
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_17018

/-! ### Higher-power Diophantine tuples over commutative rings and `ℚ` -/

/-- Over a commutative ring `R`, an ordered triple `(a, b, c)` of pairwise distinct nonzero
elements is a `k`-th power Diophantine triple if `a * b + 1`, `a * c + 1`, and `b * c + 1` are
`k`-th powers in `R`. -/
def IsRingPowerDiophantineTriple {R : Type*} [CommRing R] (k : ℕ) (a b c : R) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (∃ r : R, a * b + 1 = r ^ k) ∧
    (∃ s : R, a * c + 1 = s ^ k) ∧
    (∃ t : R, b * c + 1 = t ^ k)

/-- Unfolding characterization of `IsRingPowerDiophantineTriple`. -/
@[simp]
theorem isRingPowerDiophantineTriple_iff {R : Type*} [CommRing R] {k : ℕ} {a b c : R} :
    IsRingPowerDiophantineTriple k a b c ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        (∃ r : R, a * b + 1 = r ^ k) ∧
        (∃ s : R, a * c + 1 = s ^ k) ∧
        (∃ t : R, b * c + 1 = t ^ k) :=
  Iff.rfl

/-- A finite subset `S ⊆ R` of a commutative ring `R` is a `k`-th power Diophantine `m`-tuple if
`|S| = m`, every element of `S` is nonzero, and `x * y + 1` is a `k`-th power in `R` for all
distinct `x, y ∈ S`. -/
def IsRingPowerDiophantineTuple {R : Type*} [CommRing R] (k m : ℕ) (S : Finset R) : Prop :=
  S.card = m ∧ (∀ x ∈ S, x ≠ 0) ∧ (S : Set R).Pairwise fun x y ↦ ∃ t : R, x * y + 1 = t ^ k

/-- Unfolding characterization of `IsRingPowerDiophantineTuple`. -/
@[simp]
theorem isRingPowerDiophantineTuple_iff {R : Type*} [CommRing R] {k m : ℕ} {S : Finset R} :
    IsRingPowerDiophantineTuple k m S ↔
      S.card = m ∧ (∀ x ∈ S, x ≠ 0) ∧
        (S : Set R).Pairwise fun x y ↦ ∃ t : R, x * y + 1 = t ^ k :=
  Iff.rfl

/-- Equivalence between `{a, b, c}` forming a `k`-th power Diophantine `3`-tuple as a `Finset` and
`(a, b, c)` satisfying `IsRingPowerDiophantineTriple k a b c`. -/
theorem isRingPowerDiophantineTuple_triple_iff {R : Type*} [CommRing R] [DecidableEq R]
    {k : ℕ} {a b c : R} :
    IsRingPowerDiophantineTuple k 3 ({a, b, c} : Finset R) ↔
      IsRingPowerDiophantineTriple k a b c := by
  rw [isRingPowerDiophantineTuple_iff, isRingPowerDiophantineTriple_iff, Finset.card_eq_three]
  constructor
  · rintro ⟨⟨x, y, z, hxy, hxz, hyz, hS⟩, hnz, hpair⟩
    have hc_full : ({a, b, c} : Finset R).card = 3 := by
      rw [hS, Finset.card_insert_of_notMem, Finset.card_pair hyz]
      simp [hxy, hxz]
    have hab : a ≠ b := by
      rintro rfl
      have hle : ({a, c} : Finset R).card ≤ 2 := Finset.card_le_two
      have heq : ({a, a, c} : Finset R) = {a, c} := by ext; simp
      rw [heq] at hc_full
      omega
    have hac : a ≠ c := by
      rintro rfl
      have hle : ({a, b} : Finset R).card ≤ 2 := Finset.card_le_two
      have heq : ({a, b, a} : Finset R) = {a, b} := by ext; simp [or_comm]
      rw [heq] at hc_full
      omega
    have hbc : b ≠ c := by
      rintro rfl
      have hle : ({a, b} : Finset R).card ≤ 2 := Finset.card_le_two
      have heq : ({a, b, b} : Finset R) = {a, b} := by ext; simp
      rw [heq] at hc_full
      omega
    refine ⟨hnz a (by simp), hnz b (by simp), hnz c (by simp), hab, hac, hbc,
      hpair (by simp) (by simp) hab, hpair (by simp) (by simp) hac,
      hpair (by simp) (by simp) hbc⟩
  · rintro ⟨ha, hb, hc, hab, hac, hbc, hr, hs, ht⟩
    refine ⟨⟨a, b, c, hab, hac, hbc, rfl⟩, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro x hx y hy hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hr
      · exact hs
      · obtain ⟨r, hr⟩ := hr; exact ⟨r, by rw [mul_comm, hr]⟩
      · exact absurd rfl hne
      · exact ht
      · obtain ⟨s, hs⟩ := hs; exact ⟨s, by rw [mul_comm, hs]⟩
      · obtain ⟨t, ht⟩ := ht; exact ⟨t, by rw [mul_comm, ht]⟩
      · exact absurd rfl hne

/-- Definition 1 (`\label{def_quartic_triple}`, lines 104--114): `(a, b, c)` is a rational quartic
Diophantine triple if `a, b, c ∈ ℚ` are pairwise distinct and nonzero, and `ab + 1 = r^4`,
`ac + 1 = s^4`, `bc + 1 = t^4` for some `r, s, t ∈ ℚ`. -/
def IsQuarticDiophantineTriple (a b c : ℚ) : Prop :=
  IsRingPowerDiophantineTriple 4 a b c

/-- Unfolding characterization of `IsQuarticDiophantineTriple`. -/
@[simp]
theorem isQuarticDiophantineTriple_iff {a b c : ℚ} :
    IsQuarticDiophantineTriple a b c ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        (∃ r : ℚ, a * b + 1 = r ^ 4) ∧
        (∃ s : ℚ, a * c + 1 = s ^ 4) ∧
        (∃ t : ℚ, b * c + 1 = t ^ 4) :=
  Iff.rfl

/-- Unordered `Finset ℚ` version of Definition 1. -/
def IsQuarticDiophantineFinset (S : Finset ℚ) : Prop :=
  IsRingPowerDiophantineTuple 4 3 S

/-- Unfolding characterization of `IsQuarticDiophantineFinset`. -/
@[simp]
theorem isQuarticDiophantineFinset_iff {S : Finset ℚ} :
    IsQuarticDiophantineFinset S ↔ IsRingPowerDiophantineTuple 4 3 S :=
  Iff.rfl

/-- Definition 3 (`\label{def_even_power_triple}`, lines 487--496): `(a, b, c)` is a rational
`2k`-th power Diophantine triple if `a, b, c ∈ ℚ` are pairwise distinct and nonzero, and
`ab + 1 = r^{2k}`, `ac + 1 = s^{2k}`, `bc + 1 = t^{2k}` for some `r, s, t ∈ ℚ`. -/
def IsEvenPowerDiophantineTriple (k : ℕ) (a b c : ℚ) : Prop :=
  IsRingPowerDiophantineTriple (2 * k) a b c

/-- Unfolding characterization of `IsEvenPowerDiophantineTriple`. -/
@[simp]
theorem isEvenPowerDiophantineTriple_iff {k : ℕ} {a b c : ℚ} :
    IsEvenPowerDiophantineTriple k a b c ↔ IsRingPowerDiophantineTriple (2 * k) a b c :=
  Iff.rfl

/-- Unordered `Finset ℚ` version of a rational `2k`-th power Diophantine triple. -/
def IsEvenPowerDiophantineFinset (k : ℕ) (S : Finset ℚ) : Prop :=
  IsRingPowerDiophantineTuple (2 * k) 3 S

/-- Unfolding characterization of `IsEvenPowerDiophantineFinset`. -/
@[simp]
theorem isEvenPowerDiophantineFinset_iff {k : ℕ} {S : Finset ℚ} :
    IsEvenPowerDiophantineFinset k S ↔ IsRingPowerDiophantineTuple (2 * k) 3 S :=
  Iff.rfl

/-! ### Regularity definitions and 3-way equivalence (Definitions 2 & 3 and Remark 6) -/

/-- Ordered regularity for a rational `2k`-th power Diophantine triple (Definition 3,
lines 487--497): `a, b, c` are pairwise distinct nonzero rationals admitting `r, s, t ∈ ℚ` with
`ab + 1 = r^{2k}`, `ac + 1 = s^{2k}`, `bc + 1 = t^{2k}`, and `a = s^k - r^k`. -/
def IsRegularEvenPowerTripleOrdered (k : ℕ) (a b c : ℚ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ r s t : ℚ, a * b + 1 = r ^ (2 * k) ∧ a * c + 1 = s ^ (2 * k) ∧
      b * c + 1 = t ^ (2 * k) ∧ a = s ^ k - r ^ k

/-- Unfolding characterization of `IsRegularEvenPowerTripleOrdered`. -/
@[simp]
theorem isRegularEvenPowerTripleOrdered_iff {k : ℕ} {a b c : ℚ} :
    IsRegularEvenPowerTripleOrdered k a b c ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∃ r s t : ℚ, a * b + 1 = r ^ (2 * k) ∧ a * c + 1 = s ^ (2 * k) ∧
          b * c + 1 = t ^ (2 * k) ∧ a = s ^ k - r ^ k :=
  Iff.rfl

/-- Definition 2 (`\label{def_regularity}`, lines 125--128): ordered regular rational quartic
Diophantine triple (`k = 2`, so `a = s^2 - r^2`). -/
def IsRegularQuarticTripleOrdered (a b c : ℚ) : Prop :=
  IsRegularEvenPowerTripleOrdered 2 a b c

/-- Unfolding characterization of `IsRegularQuarticTripleOrdered`. -/
@[simp]
theorem isRegularQuarticTripleOrdered_iff {a b c : ℚ} :
    IsRegularQuarticTripleOrdered a b c ↔ IsRegularEvenPowerTripleOrdered 2 a b c :=
  Iff.rfl

/-- Unordered `Finset ℚ` regularity for a rational `2k`-th power Diophantine triple `{a, b, c}`
(Definitions 2 and 3, lines 125--128 and 487--497). -/
def IsRegularEvenPowerFinset (k : ℕ) (S : Finset ℚ) : Prop :=
  ∃ a b c : ℚ, S = {a, b, c} ∧ IsRegularEvenPowerTripleOrdered k a b c

/-- Unfolding characterization of `IsRegularEvenPowerFinset`. -/
@[simp]
theorem isRegularEvenPowerFinset_iff {k : ℕ} {S : Finset ℚ} :
    IsRegularEvenPowerFinset k S ↔
      ∃ a b c : ℚ, S = {a, b, c} ∧ IsRegularEvenPowerTripleOrdered k a b c :=
  Iff.rfl

/-- Unordered `Finset ℚ` regularity for a rational quartic Diophantine triple `{a, b, c}`. -/
def IsRegularQuarticFinset (S : Finset ℚ) : Prop :=
  IsRegularEvenPowerFinset 2 S

/-- Unfolding characterization of `IsRegularQuarticFinset`. -/
@[simp]
theorem isRegularQuarticFinset_iff {S : Finset ℚ} :
    IsRegularQuarticFinset S ↔ IsRegularEvenPowerFinset 2 S :=
  Iff.rfl

/-- Symmetric polynomial regularity expression `a^2 + b^2 + c^2 - 2ab - 2bc - 2ca` from Remark 6
(`\label{regularity_condition}`, line 501). -/
@[expose] def regularityPoly {R : Type*} [CommRing R] (a b c : R) : R :=
  a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * b * c - 2 * c * a

/-- Defining formula for `regularityPoly`. -/
@[simp]
theorem regularityPoly_def {R : Type*} [CommRing R] (a b c : R) :
    regularityPoly a b c = a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * b * c - 2 * c * a :=
  rfl

/-- Every ordered regular `2k`-th power Diophantine triple is a `2k`-th power Diophantine triple. -/
theorem IsRegularEvenPowerTripleOrdered.isEvenPowerDiophantineTriple {k : ℕ} {a b c : ℚ}
    (h : IsRegularEvenPowerTripleOrdered k a b c) :
    IsEvenPowerDiophantineTriple k a b c := by
  rcases h with ⟨ha, hb, hc, hab, hac, hbc, r, s, t, hr, hs, ht, _⟩
  exact ⟨ha, hb, hc, hab, hac, hbc, ⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩

/-- When `ab + 1 = r^{2k}`, `ac + 1 = s^{2k}`, and `a ≠ 0`, the condition `a = s^k - r^k` implies
`c = a + b + 2 r^k` (Definitions 2 and 3, lines 127 and 496). -/
theorem eq_add_add_two_mul_pow_of_eq_sub_pow {k : ℕ} {a b c r s : ℚ} (ha : a ≠ 0)
    (hr : a * b + 1 = r ^ (2 * k)) (hs : a * c + 1 = s ^ (2 * k)) (hreg : a = s ^ k - r ^ k) :
    c = a + b + 2 * r ^ k := by
  have hdiff : a * (c - b) = (s ^ k - r ^ k) * (s ^ k + r ^ k) := by
    have hpow : s ^ (2 * k) - r ^ (2 * k) = (s ^ k - r ^ k) * (s ^ k + r ^ k) := by
      rw [mul_comm 2 k, pow_mul, pow_mul]; ring
    linear_combination hs - hr + hpow
  rw [← hreg] at hdiff
  have hcb : c - b = s ^ k + r ^ k := mul_left_cancel₀ ha hdiff
  linear_combination hcb - hreg

/-- Conversely, when `ab + 1 = r^{2k}` and `ac + 1 = s^{2k}`, the condition `c = a + b + 2 r^k`
implies `a = s^k - r^k` or `a = -s^k - r^k`. -/
theorem eq_sub_pow_or_neg_sub_pow_of_eq_add_add {k : ℕ} {a b c r s : ℚ}
    (hr : a * b + 1 = r ^ (2 * k)) (hs : a * c + 1 = s ^ (2 * k)) (hc : c = a + b + 2 * r ^ k) :
    a = s ^ k - r ^ k ∨ a = -s ^ k - r ^ k := by
  have hsq : (a + r ^ k) ^ 2 = (s ^ k) ^ 2 := by
    have hr2 : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
    have hs2 : s ^ (2 * k) = (s ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
    calc (a + r ^ k) ^ 2
        = a * (a + b + 2 * r ^ k) - (a * b + 1) + (r ^ k) ^ 2 + 1 := by ring
      _ = a * c - r ^ (2 * k) + r ^ (2 * k) + 1 := by rw [← hc, hr, ← hr2]
      _ = a * c + 1 := by ring
      _ = (s ^ k) ^ 2 := by rw [hs, hs2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
  · exact Or.inl (by linear_combination h1)
  · exact Or.inr (by linear_combination h2)

/-- Fundamental identity relating `regularityPoly a b c - 4` and `(c - a - b)^2 - 4 r^{2k}`
whenever `a * b + 1 = r^{2k}` (Remark 6, lines 498--503). -/
theorem regularityPoly_sub_four_eq {k : ℕ} {a b r : ℚ} (c : ℚ) (hr : a * b + 1 = r ^ (2 * k)) :
    regularityPoly a b c - 4 = (c - a - b) ^ 2 - (2 * r ^ k) ^ 2 := by
  have hr2 : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
  rw [regularityPoly_def]
  linear_combination -4 * hr + 4 * hr2

/-- Complete 3-way equivalence of the three regularity formulations on unordered `2k`-th power
Diophantine triples `{a, b, c}` for every `k ≥ 1` (Definitions 2 and 3, Remark 6):
1. `IsRegularEvenPowerFinset k {a, b, c}` (some ordering satisfies `a' = s'^k - r'^k`),
2. `{a, b, c}` is a `2k`-th power Diophantine triple and some ordering satisfies
   `c' = a' + b' + 2 r'^k`,
3. `{a, b, c}` is a `2k`-th power Diophantine triple and
   `a^2 + b^2 + c^2 - 2ab - 2bc - 2ca = 4`. -/
theorem isRegularEvenPowerFinset_tfae {k : ℕ} (_hk : 1 ≤ k) {a b c : ℚ} :
    (IsRegularEvenPowerFinset k ({a, b, c} : Finset ℚ) ↔
      IsEvenPowerDiophantineFinset k ({a, b, c} : Finset ℚ) ∧
        ∃ a' b' c' r' : ℚ, ({a, b, c} : Finset ℚ) = {a', b', c'} ∧
          a' * b' + 1 = r' ^ (2 * k) ∧ c' = a' + b' + 2 * r' ^ k) ∧
    (IsRegularEvenPowerFinset k ({a, b, c} : Finset ℚ) ↔
      IsEvenPowerDiophantineFinset k ({a, b, c} : Finset ℚ) ∧
        regularityPoly a b c = 4) := by
  have hsym_perm : ∀ x y z x' y' z' : ℚ,
      IsRingPowerDiophantineTriple (2 * k) x y z →
      IsRingPowerDiophantineTriple (2 * k) x' y' z' →
      ({x, y, z} : Finset ℚ) = {x', y', z'} →
      regularityPoly x y z = regularityPoly x' y' z' := by
    intro x y z x' y' z' h1 h2 hS
    have hmem : ∀ u, u ∈ ({x, y, z} : Finset ℚ) ↔ u ∈ ({x', y', z'} : Finset ℚ) :=
      fun u ↦ by rw [hS]
    have hx := (hmem x).mp (by simp)
    have hy := (hmem y).mp (by simp)
    have hz := (hmem z).mp (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases h1 with ⟨_, _, _, hxy, hxz, hyz, _⟩
    rcases h2 with ⟨_, _, _, hx'y', hx'z', hy'z', _⟩
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | exact absurd rfl hxz
      | exact absurd rfl hyz
      | rfl
      | (simp only [regularityPoly_def]; ring)
  have h1_to_3 : IsRegularEvenPowerFinset k ({a, b, c} : Finset ℚ) →
      IsEvenPowerDiophantineFinset k ({a, b, c} : Finset ℚ) ∧ regularityPoly a b c = 4 := by
    rintro ⟨a', b', c', hS, hreg⟩
    have htr' := hreg.isEvenPowerDiophantineTriple
    have hfin' : IsEvenPowerDiophantineFinset k ({a', b', c'} : Finset ℚ) :=
      isRingPowerDiophantineTuple_triple_iff.mpr htr'
    rw [← hS] at hfin'
    have htr : IsRingPowerDiophantineTriple (2 * k) a b c :=
      isRingPowerDiophantineTuple_triple_iff.mp hfin'
    rcases hreg with ⟨ha', _, _, _, _, _, r', s', _, hr', hs', _, ha'eq⟩
    have hc'eq := eq_add_add_two_mul_pow_of_eq_sub_pow ha' hr' hs' ha'eq
    have hpoly' : regularityPoly a' b' c' = 4 := by
      have hsub := regularityPoly_sub_four_eq c' hr'
      have hcab : c' - a' - b' = 2 * r' ^ k := by linear_combination hc'eq
      rw [hcab, sub_self] at hsub
      linear_combination hsub
    exact ⟨hfin', (hsym_perm a b c a' b' c' htr htr' hS).trans hpoly'⟩
  have h3_to_1 : IsEvenPowerDiophantineFinset k ({a, b, c} : Finset ℚ) ∧
      regularityPoly a b c = 4 → IsRegularEvenPowerFinset k ({a, b, c} : Finset ℚ) := by
    rintro ⟨hfin, hpoly⟩
    have htr : IsRingPowerDiophantineTriple (2 * k) a b c :=
      isRingPowerDiophantineTuple_triple_iff.mp hfin
    rcases htr with ⟨ha, hb, hc, hab, hac, hbc, ⟨r₀, hr₀⟩, ⟨s₀, hs₀⟩, ⟨t₀, ht₀⟩⟩
    set r := |r₀|
    set s := |s₀|
    set t := |t₀|
    have hr : a * b + 1 = r ^ (2 * k) := by
      rw [hr₀, pow_mul, pow_mul, sq_abs]
    have hs : a * c + 1 = s ^ (2 * k) := by
      rw [hs₀, pow_mul, pow_mul, sq_abs]
    have ht : b * c + 1 = t ^ (2 * k) := by
      rw [ht₀, pow_mul, pow_mul, sq_abs]
    have hrk : 0 ≤ r ^ k := pow_nonneg (abs_nonneg r₀) k
    have hsk : 0 ≤ s ^ k := pow_nonneg (abs_nonneg s₀) k
    have htk : 0 ≤ t ^ k := pow_nonneg (abs_nonneg t₀) k
    have h_cab : c - a - b = 2 * r ^ k ∨ c - a - b = -(2 * r ^ k) := by
      have hsub := regularityPoly_sub_four_eq c hr
      rw [hpoly, sub_self, eq_comm, sub_eq_zero] at hsub
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsub
    have h_bac : b - a - c = 2 * s ^ k ∨ b - a - c = -(2 * s ^ k) := by
      have hpoly_acb : regularityPoly a c b = 4 := by
        rw [← hpoly, regularityPoly_def, regularityPoly_def]; ring
      have hsub := regularityPoly_sub_four_eq b hs
      rw [hpoly_acb, sub_self, eq_comm, sub_eq_zero] at hsub
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsub
    have h_abc : a - b - c = 2 * t ^ k ∨ a - b - c = -(2 * t ^ k) := by
      have hpoly_bca : regularityPoly b c a = 4 := by
        rw [← hpoly, regularityPoly_def, regularityPoly_def]; ring
      have hsub := regularityPoly_sub_four_eq a ht
      rw [hpoly_bca, sub_self, eq_comm, sub_eq_zero] at hsub
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsub
    have hr2 : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
    rcases h_cab with h1 | h1 <;> rcases h_bac with h2 | h2
    · rcases h_abc with h3 | h3
      · exfalso
        have ha_eq : a = -r ^ k - s ^ k := by linarith
        have hb_eq : b = -r ^ k - t ^ k := by linarith
        have hprod : r ^ k * s ^ k + r ^ k * t ^ k + s ^ k * t ^ k = -1 := by
          have hab_eq : a * b = (-r ^ k - s ^ k) * (-r ^ k - t ^ k) := by rw [ha_eq, hb_eq]
          linear_combination hr - hr2 - hab_eq
        nlinarith
      · refine ⟨b, a, c, by ext; simp [or_left_comm], hb, ha, hc, hab.symm, hbc, hac,
          r, t, s, by rw [mul_comm]; exact hr, ht, hs, ?_⟩
        linarith
    · refine ⟨a, b, c, rfl, ha, hb, hc, hab, hac, hbc, r, s, t, hr, hs, ht, ?_⟩
      linarith
    · refine ⟨a, c, b, by ext; simp [or_comm], ha, hc, hb, hac, hab, hbc.symm,
        s, r, t, hs, hr, by rw [mul_comm]; exact ht, ?_⟩
      linarith
    · rcases h_abc with h3 | h3
      · refine ⟨b, c, a, by ext; simp [or_comm, or_left_comm], hb, hc, ha, hbc, hab.symm,
          hac.symm, t, r, s, ht, by rw [mul_comm]; exact hr, by rw [mul_comm]; exact hs, ?_⟩
        linarith
      · exfalso
        have ha_eq : a = r ^ k + s ^ k := by linarith
        have hb_eq : b = r ^ k + t ^ k := by linarith
        have hprod : r ^ k * s ^ k + r ^ k * t ^ k + s ^ k * t ^ k = -1 := by
          have hab_eq : a * b = (r ^ k + s ^ k) * (r ^ k + t ^ k) := by rw [ha_eq, hb_eq]
          linear_combination hr - hr2 - hab_eq
        nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨h1_to_3, h3_to_1⟩⟩
  · intro hreg
    have ⟨hfin, _⟩ := h1_to_3 hreg
    rcases hreg with ⟨a', b', c', hS, ha', _, _, _, _, _, r', s', _, hr', hs', _, ha'eq⟩
    exact ⟨hfin, a', b', c', r', hS, hr', eq_add_add_two_mul_pow_of_eq_sub_pow ha' hr' hs' ha'eq⟩
  · rintro ⟨hfin, a', b', c', r', hS, hr', hc'eq⟩
    apply h3_to_1
    refine ⟨hfin, ?_⟩
    have hfin' : IsEvenPowerDiophantineFinset k ({a', b', c'} : Finset ℚ) := hS ▸ hfin
    have htr : IsRingPowerDiophantineTriple (2 * k) a b c :=
      isRingPowerDiophantineTuple_triple_iff.mp hfin
    have htr' : IsRingPowerDiophantineTriple (2 * k) a' b' c' :=
      isRingPowerDiophantineTuple_triple_iff.mp hfin'
    have hpoly' : regularityPoly a' b' c' = 4 := by
      have hsub := regularityPoly_sub_four_eq (c := c') hr'
      have hcab : c' - a' - b' = 2 * r' ^ k := by linear_combination hc'eq
      rw [hcab, sub_self] at hsub
      linear_combination hsub
    exact (hsym_perm a b c a' b' c' htr htr' hS).trans hpoly'

/-! ### Fermat's impossibility of $a^4 - b^4 = c^2$ in nonzero integers and $r^4 - 1 = \square$ -/

private lemma fermat_diff_coprime_step {x1 y1 z1 : ℤ} (hx1_pos : 0 < x1) (hy1_pos : 0 < y1)
    (_hz1_pos : 0 < z1) (hcop1 : IsCoprime x1 y1) (heq1 : x1 ^ 4 - y1 ^ 4 = z1 ^ 2) :
    ∃ x' y' z' : ℤ, 0 < x' ∧ x' < x1 ∧ y' ≠ 0 ∧ z' ≠ 0 ∧ x' ^ 4 - y' ^ 4 = z' ^ 2 := by
  have hcop_yz : Int.gcd (y1 ^ 2) z1 = 1 := by
    by_contra hg
    obtain ⟨p, hp, hpy, hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpy1 : (p : ℤ) ∣ y1 := hp_int.dvd_of_dvd_pow (Int.natCast_dvd.mpr hpy)
    have hpz1 : (p : ℤ) ∣ z1 := Int.natCast_dvd.mpr hpz
    have hpx4 : (p : ℤ) ∣ x1 ^ 4 := by
      have : x1 ^ 4 = y1 ^ 4 + z1 ^ 2 := by linear_combination heq1
      rw [this]
      exact dvd_add (dvd_pow hpy1 (by norm_num)) (dvd_pow hpz1 (by norm_num))
    have hpx1 : (p : ℤ) ∣ x1 := hp_int.dvd_of_dvd_pow hpx4
    have hpg : p ∣ Int.gcd x1 y1 :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hpx1) (Int.natCast_dvd.mp hpy1)
    rw [Int.isCoprime_iff_gcd_eq_one.mp hcop1] at hpg
    exact hp.ne_one (Nat.dvd_one.mp hpg)
  have hx1_sq_pos : 0 < x1 ^ 2 := sq_pos_of_pos hx1_pos
  rcases Int.emod_two_eq_zero_or_one y1 with hy1_ev | hy1_od
  · have hz1_od : z1 % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one z1 with hz1_ev | hz1_od
      · exfalso
        have hy2_ev : (2 : ℕ) ∣ Int.gcd (y1 ^ 2) z1 := by
          refine Nat.dvd_gcd ?_ (Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hz1_ev))
          apply Int.natCast_dvd.mp
          exact dvd_pow (Int.dvd_of_emod_eq_zero hy1_ev) two_ne_zero
        rw [hcop_yz] at hy2_ev
        omega
      · exact hz1_od
    have hpt_zy : PythagoreanTriple z1 (y1 ^ 2) (x1 ^ 2) := by
      unfold PythagoreanTriple; linear_combination -heq1
    have hcop_zy : Int.gcd z1 (y1 ^ 2) = 1 := by rw [Int.gcd_comm]; exact hcop_yz
    obtain ⟨m, n0, _, hy2_eq, hx2_eq, hmn_cop, hmn_par, hm_nonneg⟩ :=
      hpt_zy.coprime_classification' hcop_zy hz1_od hx1_sq_pos
    have hy1_sq_pos : 0 < y1 ^ 2 := sq_pos_of_pos hy1_pos
    have hm_ne : m ≠ 0 := fun h ↦ by
      rw [h, mul_zero, zero_mul] at hy2_eq
      exact hy1_sq_pos.ne' hy2_eq
    have hn_ne : n0 ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hy2_eq
      exact hy1_sq_pos.ne' hy2_eq
    have hm_pos : 0 < m := lt_of_le_of_ne hm_nonneg hm_ne.symm
    have hn_pos : 0 < n0 := by
      have h2m_pos : 0 < 2 * m := by omega
      exact pos_of_mul_pos_right (hy2_eq ▸ hy1_sq_pos) h2m_pos.le
    have hex : ∃ u1 v1 : ℤ, 0 < u1 ∧ 0 < v1 ∧ Int.gcd u1 v1 = 1 ∧
        x1 = u1 ^ 2 + v1 ^ 2 ∧ y1 ^ 2 = 4 * u1 * v1 * (u1 ^ 2 - v1 ^ 2) := by
      rcases hmn_par with ⟨_, hn_od⟩ | ⟨hm_od, _⟩
      · have hpt2 : PythagoreanTriple n0 m x1 := by
          unfold PythagoreanTriple; linear_combination -hx2_eq
        have hnm_cop : Int.gcd n0 m = 1 := by rw [Int.gcd_comm]; exact hmn_cop
        obtain ⟨u, v, hn_eq, hm_eq, hx1_eq, huv_cop, _, hu_nonneg⟩ :=
          hpt2.coprime_classification' hnm_cop hn_od hx1_pos
        have hu_ne : u ≠ 0 := fun h ↦ by rw [h] at hm_eq; simp at hm_eq; omega
        have hu_pos : 0 < u := lt_of_le_of_ne hu_nonneg hu_ne.symm
        have hv_pos : 0 < v := pos_of_mul_pos_right (hm_eq ▸ hm_pos) (by omega : 0 ≤ 2 * u)
        refine ⟨u, v, hu_pos, hv_pos, huv_cop, hx1_eq, ?_⟩
        calc y1 ^ 2 = 2 * (2 * u * v) * (u ^ 2 - v ^ 2) := by rw [hy2_eq, hm_eq, hn_eq]
          _ = 4 * u * v * (u ^ 2 - v ^ 2) := by ring
      · have hpt2 : PythagoreanTriple m n0 x1 := by
          unfold PythagoreanTriple; linear_combination -hx2_eq
        obtain ⟨u, v, hm_eq, hn_eq, hx1_eq, huv_cop, _, hu_nonneg⟩ :=
          hpt2.coprime_classification' hmn_cop hm_od hx1_pos
        have hu_ne : u ≠ 0 := fun h ↦ by rw [h] at hn_eq; simp at hn_eq; omega
        have hu_pos : 0 < u := lt_of_le_of_ne hu_nonneg hu_ne.symm
        have hv_pos : 0 < v := pos_of_mul_pos_right (hn_eq ▸ hn_pos) (by omega : 0 ≤ 2 * u)
        refine ⟨u, v, hu_pos, hv_pos, huv_cop, hx1_eq, ?_⟩
        calc y1 ^ 2 = 2 * (u ^ 2 - v ^ 2) * (2 * u * v) := by rw [hy2_eq, hm_eq, hn_eq]
          _ = 4 * u * v * (u ^ 2 - v ^ 2) := by ring
    obtain ⟨u1, v1, hu1_pos, hv1_pos, huv1_gcd, hx1_uv, hy1_uv⟩ := hex
    have hy1_even : 2 ∣ y1 := by
      have : (2 : ℤ) ∣ y1 ^ 2 := ⟨2 * u1 * v1 * (u1 ^ 2 - v1 ^ 2), by linear_combination hy1_uv⟩
      exact Prime.dvd_of_dvd_pow Int.prime_two this
    obtain ⟨y2, hy2_half⟩ := hy1_even
    have hprod_sq : u1 * (v1 * (u1 ^ 2 - v1 ^ 2)) = y2 ^ 2 := by
      apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
      calc 4 * (u1 * (v1 * (u1 ^ 2 - v1 ^ 2))) = y1 ^ 2 := by linear_combination -hy1_uv
        _ = 4 * y2 ^ 2 := by rw [hy2_half]; ring
    have hy2_ne : y2 ≠ 0 := fun h ↦ hy1_pos.ne' (by rw [hy2_half, h, mul_zero])
    have huv_pos_diff : 0 < u1 ^ 2 - v1 ^ 2 := by
      have hm1 : 0 < (u1 * v1) * (u1 ^ 2 - v1 ^ 2) := by
        rw [mul_assoc, hprod_sq]
        exact sq_pos_of_ne_zero hy2_ne
      exact pos_of_mul_pos_right hm1 (mul_pos hu1_pos hv1_pos).le
    have hcop_u_rest : Int.gcd u1 (v1 * (u1 ^ 2 - v1 ^ 2)) = 1 := by
      rw [← Int.isCoprime_iff_gcd_eq_one] at huv1_gcd ⊢
      refine huv1_gcd.mul_right ?_
      have heq_sub : u1 ^ 2 - v1 ^ 2 = -(v1 ^ 2) + u1 * u1 := by ring
      rw [heq_sub]
      exact (huv1_gcd.pow_right.neg_right).add_mul_left_right u1
    have hcop_v_diff : Int.gcd v1 (u1 ^ 2 - v1 ^ 2) = 1 := by
      rw [← Int.isCoprime_iff_gcd_eq_one] at huv1_gcd ⊢
      have heq_sub : u1 ^ 2 - v1 ^ 2 = u1 ^ 2 + v1 * (-v1) := by ring
      rw [heq_sub]
      exact (huv1_gcd.symm.pow_right).add_mul_left_right (-v1)
    obtain ⟨x_new0, hx_new_or⟩ := Int.sq_of_gcd_eq_one hcop_u_rest hprod_sq
    have hx_new0 : u1 = x_new0 ^ 2 :=
      hx_new_or.resolve_right fun hneg ↦ by linarith [sq_nonneg x_new0]
    set x_new := |x_new0|
    have hx_new : u1 = x_new ^ 2 := by dsimp [x_new]; rw [sq_abs, hx_new0]
    have hx_new_ne : x_new ≠ 0 := fun h ↦ hu1_pos.ne' (by rw [hx_new, h]; simp)
    have hx_new_pos : 0 < x_new := lt_of_le_of_ne (abs_nonneg x_new0) hx_new_ne.symm
    have hdvd_w : x_new ^ 2 ∣ y2 ^ 2 := ⟨v1 * (u1 ^ 2 - v1 ^ 2), by rw [← hx_new, hprod_sq]⟩
    obtain ⟨w, hw_mul⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hdvd_w
    have hw : v1 * (u1 ^ 2 - v1 ^ 2) = w ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hx_new_ne)
      calc x_new ^ 2 * (v1 * (u1 ^ 2 - v1 ^ 2)) = y2 ^ 2 := by rw [← hx_new, hprod_sq]
        _ = (x_new * w) ^ 2 := by rw [hw_mul, sq]
        _ = x_new ^ 2 * w ^ 2 := by ring
    obtain ⟨y_new, hy_new_or⟩ := Int.sq_of_gcd_eq_one hcop_v_diff hw
    have hy_new : v1 = y_new ^ 2 :=
      hy_new_or.resolve_right fun hneg ↦ by linarith [sq_nonneg y_new]
    have hy_new_ne : y_new ≠ 0 := fun h ↦ hv1_pos.ne' (by rw [hy_new, h]; simp)
    have hdvd_z : y_new ^ 2 ∣ w ^ 2 := ⟨u1 ^ 2 - v1 ^ 2, by rw [← hy_new, hw]⟩
    obtain ⟨z_new, hz_mul⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hdvd_z
    have hz_new : u1 ^ 2 - v1 ^ 2 = z_new ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hy_new_ne)
      calc y_new ^ 2 * (u1 ^ 2 - v1 ^ 2) = w ^ 2 := by rw [← hy_new, hw]
        _ = (y_new * z_new) ^ 2 := by rw [hz_mul, sq]
        _ = y_new ^ 2 * z_new ^ 2 := by ring
    have hz_new_ne : z_new ≠ 0 := fun h ↦ huv_pos_diff.ne' (by rw [hz_new, h]; simp)
    have hx_new_lt : x_new < x1 := by
      calc x_new ≤ x_new ^ 2 := Int.le_self_sq x_new
        _ = u1 := hx_new.symm
        _ ≤ u1 ^ 2 := Int.le_self_sq u1
        _ < u1 ^ 2 + v1 ^ 2 := lt_add_of_pos_right _ (sq_pos_of_pos hv1_pos)
        _ = x1 := hx1_uv.symm
    refine ⟨x_new, y_new, z_new, hx_new_pos, hx_new_lt, hy_new_ne, hz_new_ne, ?_⟩
    calc x_new ^ 4 - y_new ^ 4 = (x_new ^ 2) ^ 2 - (y_new ^ 2) ^ 2 := by ring
      _ = u1 ^ 2 - v1 ^ 2 := by rw [← hx_new, ← hy_new]
      _ = z_new ^ 2 := hz_new
  · have hy1_sq_od : y1 ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hy1_od]; decide
    have hpt : PythagoreanTriple (y1 ^ 2) z1 (x1 ^ 2) := by
      unfold PythagoreanTriple; linear_combination -heq1
    obtain ⟨m, n0, hy2_eq, hz1_eq, hx2_eq, _, _, hm_nonneg⟩ :=
      hpt.coprime_classification' hcop_yz hy1_sq_od hx1_sq_pos
    have hn_ne : n0 ≠ 0 := fun h ↦ _hz1_pos.ne' (by rw [hz1_eq, h]; simp)
    have hm_ne : m ≠ 0 := fun h ↦ _hz1_pos.ne' (by rw [hz1_eq, h]; simp)
    have hm_pos : 0 < m := lt_of_le_of_ne hm_nonneg hm_ne.symm
    have hm_lt : m < x1 := by
      apply lt_of_pow_lt_pow_left₀ 2 hx1_pos.le
      calc m ^ 2 < m ^ 2 + n0 ^ 2 := lt_add_of_pos_right _ (sq_pos_of_ne_zero hn_ne)
        _ = x1 ^ 2 := hx2_eq.symm
    refine ⟨m, n0, x1 * y1, hm_pos, hm_lt, hn_ne, mul_ne_zero hx1_pos.ne' hy1_pos.ne', ?_⟩
    calc m ^ 4 - n0 ^ 4 = (m ^ 2 + n0 ^ 2) * (m ^ 2 - n0 ^ 2) := by ring
      _ = x1 ^ 2 * y1 ^ 2 := by rw [← hx2_eq, ← hy2_eq]
      _ = (x1 * y1) ^ 2 := by ring

/-- Fermat's theorem on `a^4 - b^4 = c^2`: no nonzero integers `a, b, c` satisfy
`a ^ 4 - b ^ 4 = c ^ 2`. -/
theorem int_pow_four_sub_pow_four_ne_sq {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 4 - b ^ 4 ≠ c ^ 2 := by
  intro h0
  have hdesc : ∀ n : ℕ, ∀ x y z : ℤ, x.natAbs = n → y ≠ 0 → z ≠ 0 → x ^ 4 - y ^ 4 ≠ z ^ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y z hxn hy hz heq
      have hx0 : x ≠ 0 := by
        rintro rfl
        have : y ^ 4 + z ^ 2 = 0 := by linear_combination -heq
        have hy4 : 0 < y ^ 4 := by positivity
        have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
        linarith
      by_cases hcop : IsCoprime x y
      · set x1 := |x|
        set y1 := |y|
        set z1 := |z|
        have hx1_pos : 0 < x1 := abs_pos.mpr hx0
        have hy1_pos : 0 < y1 := abs_pos.mpr hy
        have hz1_pos : 0 < z1 := abs_pos.mpr hz
        have heq1 : x1 ^ 4 - y1 ^ 4 = z1 ^ 2 := by
          have hx4 : x1 ^ 4 = x ^ 4 := by
            dsimp [x1]; rw [(by norm_num : 4 = 2 * 2), pow_mul, sq_abs, ← pow_mul]
          have hy4 : y1 ^ 4 = y ^ 4 := by
            dsimp [y1]; rw [(by norm_num : 4 = 2 * 2), pow_mul, sq_abs, ← pow_mul]
          rw [hx4, hy4, sq_abs, heq]
        have hcop1 : IsCoprime x1 y1 := by
          dsimp [x1, y1]
          rcases le_or_gt 0 x with hxp | hxn' <;> rcases le_or_gt 0 y with hyp | hyn'
          · rwa [abs_of_nonneg hxp, abs_of_nonneg hyp]
          · rw [abs_of_nonneg hxp, abs_of_neg hyn']; exact hcop.neg_right
          · rw [abs_of_neg hxn', abs_of_nonneg hyp]; exact hcop.neg_left
          · rw [abs_of_neg hxn', abs_of_neg hyn']; exact hcop.neg_left.neg_right
        obtain ⟨x', y', z', hx'_pos, hx'_lt, hy'_ne, hz'_ne, heq'⟩ :=
          fermat_diff_coprime_step hx1_pos hy1_pos hz1_pos hcop1 heq1
        have hlt_nat : x'.natAbs < n := by
          rw [← hxn]
          have hlt_z : (x'.natAbs : ℤ) < (x.natAbs : ℤ) := by
            rw [Int.natAbs_of_nonneg hx'_pos.le, Int.natCast_natAbs]
            exact hx'_lt
          exact_mod_cast hlt_z
        exact ih x'.natAbs hlt_nat x' y' z' rfl hy'_ne hz'_ne heq'
      · rw [Int.isCoprime_iff_gcd_eq_one] at hcop
        obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
        obtain ⟨x', rfl⟩ := Int.natCast_dvd.mpr hpx
        obtain ⟨y', rfl⟩ := Int.natCast_dvd.mpr hpy
        have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
        have hpz2 : ((p : ℤ) ^ 2) ^ 2 ∣ z ^ 2 :=
          ⟨x' ^ 4 - y' ^ 4, by linear_combination -heq⟩
        obtain ⟨z', rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hpz2
        have hy'_ne : y' ≠ 0 := right_ne_zero_of_mul hy
        have hz'_ne : z' ≠ 0 := right_ne_zero_of_mul hz
        have hx'_lt : x'.natAbs < n := by
          rw [← hxn, Int.natAbs_mul, Int.natAbs_natCast]
          have hx'_pos : 0 < x'.natAbs := Int.natAbs_pos.mpr (right_ne_zero_of_mul hx0)
          exact lt_mul_of_one_lt_left hx'_pos hp.one_lt
        have heq' : x' ^ 4 - y' ^ 4 = z' ^ 2 := by
          apply mul_left_cancel₀ (pow_ne_zero 4 hp_ne)
          linear_combination heq
        exact ih x'.natAbs hx'_lt x' y' z' rfl hy'_ne hz'_ne heq'
  exact hdesc a.natAbs a b c rfl hb hc h0

/-- For `r ∈ ℚ`, `r^4 - 1` is a rational square if and only if `r = 1` or `r = -1`. -/
theorem rat_isSquare_pow_four_sub_one_iff {r : ℚ} :
    IsSquare (r ^ 4 - 1) ↔ r = 1 ∨ r = -1 := by
  refine ⟨?_, fun h ↦ by rcases h with rfl | rfl <;> exact ⟨0, by norm_num⟩⟩
  rintro ⟨w, hw⟩
  by_cases hw0 : w = 0
  · subst hw0
    have hr4 : r ^ 4 = 1 := by linear_combination hw
    have hr2 : r ^ 2 = 1 ∨ r ^ 2 = -1 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination hr4)
    rcases hr2 with hr2 | hr2
    · exact sq_eq_one_iff.mp hr2
    · exfalso; linarith [sq_nonneg r]
  · exfalso
    set a := r.num
    set b : ℤ := (r.den : ℤ)
    set u := w.num
    set v : ℤ := (w.den : ℤ)
    have hb_pos : (0 : ℤ) < b := Int.natCast_pos.mpr r.den_pos
    have hv_pos : (0 : ℤ) < v := Int.natCast_pos.mpr w.den_pos
    have hr_eq : r = (a : ℚ) / (b : ℚ) := (Rat.num_div_den r).symm
    have hw_eq : w = (u : ℚ) / (v : ℚ) := (Rat.num_div_den w).symm
    have hu_ne : u ≠ 0 := fun h ↦ hw0 (by rw [hw_eq, h]; simp)
    have hb_q : (b : ℚ) ≠ 0 := by exact_mod_cast hb_pos.ne'
    have hv_q : (v : ℚ) ≠ 0 := by exact_mod_cast hv_pos.ne'
    have hq : ((a * v : ℤ) : ℚ) ^ 4 - ((b * v : ℤ) : ℚ) ^ 4 =
        ((u * b ^ 2 * v : ℤ) : ℚ) ^ 2 := by
      rw [hr_eq, hw_eq] at hw
      push_cast
      field_simp at hw
      linear_combination (v : ℚ) ^ 2 * hw
    have hz : (a * v) ^ 4 - (b * v) ^ 4 = (u * b ^ 2 * v) ^ 2 := by exact_mod_cast hq
    exact int_pow_four_sub_pow_four_ne_sq (mul_ne_zero hb_pos.ne' hv_pos.ne')
      (mul_ne_zero (mul_ne_zero hu_ne (pow_ne_zero 2 hb_pos.ne')) hv_pos.ne') hz

/-! ### Proposition 1 (`\label{abc_definition}`, lines 145--166) -/

/-- First element `a = s^2 - r^2` of Proposition 1. -/
@[expose] def regTripleA (r s : ℚ) : ℚ := s ^ 2 - r ^ 2

/-- Second element `b = t^2 - r^2` of Proposition 1. -/
@[expose] def regTripleB (r t : ℚ) : ℚ := t ^ 2 - r ^ 2

/-- Third element `c = s^2 + t^2` of Proposition 1. -/
@[expose] def regTripleC (s t : ℚ) : ℚ := s ^ 2 + t ^ 2

@[simp] theorem regTripleA_def (r s : ℚ) : regTripleA r s = s ^ 2 - r ^ 2 := rfl
@[simp] theorem regTripleB_def (r t : ℚ) : regTripleB r t = t ^ 2 - r ^ 2 := rfl
@[simp] theorem regTripleC_def (s t : ℚ) : regTripleC s t = s ^ 2 + t ^ 2 := rfl

/-- Proposition 1 (`\label{abc_definition}`, lines 145--166): if `r, s, t ∈ ℚ` satisfy
`r ≠ ±1`, `s ≠ ±1`, `s ≠ ±r`, and `(s^2 r^2 - 1) / (s^2 - r^2) = t^2`, then
`(a, b, c) = (s^2 - r^2, t^2 - r^2, s^2 + t^2)` satisfies `b = (r^4 - 1) / a`,
`c = (s^4 - 1) / a`, and is a regular rational quartic Diophantine triple. -/
theorem prop_abc_definition {r s t : ℚ} (hr1 : r ≠ 1) (hr_neg1 : r ≠ -1)
    (hs1 : s ≠ 1) (hs_neg1 : s ≠ -1) (hsr : s ≠ r) (hs_negr : s ≠ -r)
    (heqn : (s ^ 2 * r ^ 2 - 1) / (s ^ 2 - r ^ 2) = t ^ 2) :
    let a := regTripleA r s
    let b := regTripleB r t
    let c := regTripleC s t
    b = (r ^ 4 - 1) / a ∧
      c = (s ^ 4 - 1) / a ∧
      IsRegularQuarticTripleOrdered a b c := by
  intro a b c
  have ha_ne : a ≠ 0 := by
    change s ^ 2 - r ^ 2 ≠ 0
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h) with rfl | rfl
    · exact hsr rfl
    · exact hs_negr rfl
  have hmul : s ^ 2 * r ^ 2 - 1 = t ^ 2 * (s ^ 2 - r ^ 2) :=
    (div_eq_iff ha_ne).mp heqn
  have hab : a * b = r ^ 4 - 1 := by
    dsimp [a, b, regTripleA, regTripleB]
    linear_combination -hmul
  have hac : a * c = s ^ 4 - 1 := by
    dsimp [a, c, regTripleA, regTripleC]
    linear_combination -hmul
  have hbc : b * c + 1 = t ^ 4 := by
    dsimp [b, c, regTripleB, regTripleC]
    linear_combination -hmul
  have hb_div : b = (r ^ 4 - 1) / a := by
    rw [← hab, mul_div_cancel_left₀ b ha_ne]
  have hc_div : c = (s ^ 4 - 1) / a := by
    rw [← hac, mul_div_cancel_left₀ c ha_ne]
  have hr4_ne : r ^ 4 - 1 ≠ 0 := by
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (r ^ 2) ^ 2 = 1 ^ 2 by linear_combination h) with
      h1 | h2
    · rcases sq_eq_one_iff.mp h1 with rfl | rfl
      · exact hr1 rfl
      · exact hr_neg1 rfl
    · linarith [sq_nonneg r]
  have hs4_ne : s ^ 4 - 1 ≠ 0 := by
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (s ^ 2) ^ 2 = 1 ^ 2 by linear_combination h) with
      h1 | h2
    · rcases sq_eq_one_iff.mp h1 with rfl | rfl
      · exact hs1 rfl
      · exact hs_neg1 rfl
    · linarith [sq_nonneg s]
  have hb_ne : b ≠ 0 := by rw [hb_div]; exact div_ne_zero hr4_ne ha_ne
  have hc_ne : c ≠ 0 := by rw [hc_div]; exact div_ne_zero hs4_ne ha_ne
  have hab_ne : a ≠ b := by
    intro heq
    have hsq : IsSquare (r ^ 4 - 1) := ⟨a, by rw [← hab, ← heq]⟩
    rcases rat_isSquare_pow_four_sub_one_iff.mp hsq with rfl | rfl
    · exact hr1 rfl
    · exact hr_neg1 rfl
  have hac_ne : a ≠ c := by
    intro heq
    have hrt0 : r ^ 2 + t ^ 2 = 0 := by
      dsimp [a, c, regTripleA, regTripleC] at heq; linarith
    have hr0 : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg t]
    have ht0 : t = 0 := by nlinarith [sq_nonneg r, sq_nonneg t]
    rw [hr0, ht0] at hmul
    norm_num at hmul
  have hbc_ne : b ≠ c := by
    intro heq
    have hrs0 : r ^ 2 + s ^ 2 = 0 := by
      dsimp [b, c, regTripleB, regTripleC] at heq; linarith
    have hr0 : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
    have hs0 : s = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
    exact hsr (hs0.trans hr0.symm)
  refine ⟨hb_div, hc_div, ha_ne, hb_ne, hc_ne, hab_ne, hac_ne, hbc_ne,
    ⟨r, s, t, by linear_combination hab, by linear_combination hac, hbc, rfl⟩⟩

/-! ### Introductory examples, BST family, Section 2.1 $\alpha = 2$ curve, and Remark 1 -/

/-- Bugeaud--Dujella integer cubic Diophantine triple `{2, 171, 25326}` (line 72). -/
theorem bugeaud_dujella_cubic_triple :
    IsRingPowerDiophantineTuple 3 3 ({(2 : ℚ), 171, 25326} : Finset ℚ) := by
  rw [isRingPowerDiophantineTuple_triple_iff, isRingPowerDiophantineTriple_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨7, by norm_num⟩, ⟨37, by norm_num⟩, ⟨163, by norm_num⟩⟩

/-- Bugeaud--Dujella integer quartic Diophantine triple `{1352, 9539880, 9768370}` (lines 76 and
174), arising as a regular quartic triple from both `(r, s) = (337, 339)` and `(337, 3107)`. -/
theorem bugeaud_dujella_quartic_regular_triple :
    IsRegularQuarticTripleOrdered 1352 9539880 9768370 ∧
      IsRegularQuarticFinset ({(1352 : ℚ), 9539880, 9768370} : Finset ℚ) ∧
      (regTripleA 337 339, regTripleB 337 3107, regTripleC 339 3107) =
        ((1352 : ℚ), 9539880, 9768370) ∧
      (regTripleA 337 3107, regTripleB 337 339, regTripleC 3107 339) =
        ((9539880 : ℚ), 1352, 9768370) := by
  have h1 := prop_abc_definition (r := 337) (s := 339) (t := 3107)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have ha1 : regTripleA 337 339 = 1352 := by norm_num [regTripleA]
  have hb1 : regTripleB 337 3107 = 9539880 := by norm_num [regTripleB]
  have hc1 : regTripleC 339 3107 = 9768370 := by norm_num [regTripleC]
  have hreg : IsRegularQuarticTripleOrdered 1352 9539880 9768370 := by
    have h1' := h1.2.2
    rwa [ha1, hb1, hc1] at h1'
  exact ⟨hreg, ⟨1352, 9539880, 9768370, rfl, hreg⟩,
    by rw [ha1, hb1, hc1], by norm_num [regTripleA, regTripleB, regTripleC]⟩

/-- The third integer pair `(r, s) = (507, 1242)` (line 170) satisfies
`(s^2 r^2 - 1)/(s^2 - r^2) = t^2` with non-integer `t = 11663 / 21`, yielding a rational
non-integral regular quartic triple. -/
theorem pair_507_1242_rational_nonintegral :
    let r : ℚ := 507
    let s : ℚ := 1242
    let t : ℚ := 11663 / 21
    (s ^ 2 * r ^ 2 - 1) / (s ^ 2 - r ^ 2) = t ^ 2 ∧
      ¬ (∃ n : ℤ, (n : ℚ) = t) ∧
      IsRegularQuarticTripleOrdered (regTripleA r s) (regTripleB r t) (regTripleC s t) := by
  refine ⟨by norm_num, ?_, (prop_abc_definition (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2⟩
  rintro ⟨n, hn⟩
  have h21 : 21 * n = 11663 := by exact_mod_cast (show (21 : ℚ) * n = 11663 by linarith)
  omega

/-- Batta--Szikszai--Tengely even-power parametric family (`\label{BST_parametrization}`, lines
80--82, 91, and 176): for `m ≥ 1` and `r ∈ ℚ` with `r^m ∉ {0, 1, -1}`,
`(-1 / r^m, (r^{2m} - 1) / r^m, r^m)` is a regular `2m`-th power Diophantine triple and always has
at least one strictly negative element. -/
theorem bst_even_power_family_regular_and_has_neg {m : ℕ} (hm : 1 ≤ m) {r : ℚ}
    (hr0 : r ≠ 0) (hrm1 : r ^ m ≠ 1) (hrm_neg1 : r ^ m ≠ -1) :
    let a := -(1 / r ^ m)
    let b := (r ^ (2 * m) - 1) / r ^ m
    let c := r ^ m
    IsRegularEvenPowerTripleOrdered m a b c ∧ (a < 0 ∨ b < 0 ∨ c < 0) := by
  intro a b c
  have hrm0 : r ^ m ≠ 0 := pow_ne_zero m hr0
  have hr2m : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [mul_comm 2 m, pow_mul]
  have hr2m_ne1 : r ^ (2 * m) - 1 ≠ 0 := by
    rw [hr2m]
    intro h
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with h1 | h2
    · exact hrm1 h1
    · exact hrm_neg1 h2
  have ha0 : a ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hrm0)
  have hb0 : b ≠ 0 := div_ne_zero hr2m_ne1 hrm0
  have hc0 : c ≠ 0 := hrm0
  have hab : a ≠ b := by
    intro h
    dsimp [a, b] at h
    have h1 : -(1 : ℚ) = r ^ (2 * m) - 1 := by
      have := congrArg (· * r ^ m) h
      field_simp [hrm0] at this
      exact this
    have hr2m0 : r ^ (2 * m) = 0 := by linarith
    exact pow_ne_zero (2 * m) hr0 hr2m0
  have hac : a ≠ c := by
    intro h
    dsimp [a, c] at h
    have h1 : -(1 : ℚ) = (r ^ m) ^ 2 := by
      have := congrArg (· * r ^ m) h
      field_simp [hrm0] at this
      exact this
    linarith [sq_nonneg (r ^ m)]
  have hbc : b ≠ c := by
    intro h
    dsimp [b, c] at h
    have h1 : r ^ (2 * m) - 1 = (r ^ m) ^ 2 := by
      have := congrArg (· * r ^ m) h
      field_simp [hrm0] at this
      exact this
    linarith [hr2m]
  have hreg : IsRegularEvenPowerTripleOrdered m a b c := by
    refine ⟨ha0, hb0, hc0, hab, hac, hbc, 1 / r, 0, r, ?_, ?_, ?_, ?_⟩
    · dsimp [a, b]; rw [one_div_pow]; field_simp [hrm0, pow_ne_zero (2 * m) hr0]; ring
    · dsimp [a, c]; rw [zero_pow (by omega)]; field_simp [hrm0]; ring
    · dsimp [b, c]; field_simp [hrm0]; ring
    · dsimp [a]; rw [zero_pow (by omega), one_div_pow]; ring
  have hneg : a < 0 ∨ b < 0 ∨ c < 0 := by
    rcases lt_or_gt_of_ne hrm0 with hlt | hgt
    · exact Or.inr (Or.inr hlt)
    · exact Or.inl (by dsimp [a]; linarith [one_div_pos.mpr hgt])
  exact ⟨hreg, hneg⟩

/-- Algebraic identity of Section 2.1 (lines 185--186) rewriting
`(r^2 (r + α)^2 - 1) / (α (2r + α))`, and specialization at `α = 2` (`\label{alphaje2}`, line 190)
to `1/4 * (r + 1) * (r^2 + 2r - 1)`. -/
theorem section2_1_special_case_identities (r α : ℚ) (hα : α ≠ 0) :
    (2 * r + α ≠ 0 →
      (r ^ 2 * (r + α) ^ 2 - 1) / (α * (2 * r + α)) =
        (((2 * r + α) ^ 2 - α ^ 2 + 4) * ((2 * r + α) ^ 2 - α ^ 2 - 4)) /
          (16 * α * (2 * r + α))) ∧
    (2 * r + 2 ≠ 0 →
      (r ^ 2 * (r + 2) ^ 2 - 1) / (2 * (2 * r + 2)) =
        (1 / 4) * (r + 1) * (r ^ 2 + 2 * r - 1)) := by
  refine ⟨fun h2r ↦ by field_simp [hα, h2r]; ring, fun h2 ↦ ?_⟩
  have hr1 : r + 1 ≠ 0 := by intro h; apply h2; linarith
  field_simp [h2, hr1]
  ring

/-- Minimal integral Weierstrass model `y^2 = x^3 - 2x` of equation
(Footnote 1, line 188, via `x = r + 1`, `y = 2t`). -/
def alphaTwoModelInt : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -2, a₆ := 0 }

/-- Base change of `alphaTwoModelInt` to `ℚ`. -/
abbrev alphaTwoCurveRat : WeierstrassCurve ℚ := alphaTwoModelInt.baseChange ℚ

private lemma alphaTwo_isElliptic : alphaTwoCurveRat.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [alphaTwoCurveRat, alphaTwoModelInt, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- Nonsingularity of `(2, 2)` on `alphaTwoCurveRat`. -/
lemma alphaTwo_nonsingular_P : alphaTwoCurveRat.toAffine.Nonsingular 2 2 := by
  have := alphaTwo_isElliptic
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp <| by
    rw [WeierstrassCurve.Affine.equation_iff]; norm_num [alphaTwoCurveRat, alphaTwoModelInt]

/-- Nonsingularity of `(0, 0)` on `alphaTwoCurveRat`. -/
lemma alphaTwo_nonsingular_T : alphaTwoCurveRat.toAffine.Nonsingular 0 0 := by
  have := alphaTwo_isElliptic
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp <| by
    rw [WeierstrassCurve.Affine.equation_iff]; norm_num [alphaTwoCurveRat, alphaTwoModelInt]

private lemma alphaTwo_nonsingular_2P :
    alphaTwoCurveRat.toAffine.Nonsingular (9 / 4) (-21 / 8) := by
  have := alphaTwo_isElliptic
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp <| by
    rw [WeierstrassCurve.Affine.equation_iff]; norm_num [alphaTwoCurveRat, alphaTwoModelInt]

/-- Nonsingularity of `(338, 6214)` on `alphaTwoCurveRat`. -/
lemma alphaTwo_nonsingular_3P : alphaTwoCurveRat.toAffine.Nonsingular 338 6214 := by
  have := alphaTwo_isElliptic
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp <| by
    rw [WeierstrassCurve.Affine.equation_iff]; norm_num [alphaTwoCurveRat, alphaTwoModelInt]

/-- Generator `P = (r, t) = (1, 1)` (corresponding to `(2, 2)` on `y^2 = x^3 - 2x`) of Section 2.1
(line 192). -/
def alphaTwoPointP : alphaTwoCurveRat.toAffine.Point :=
  .some 2 2 alphaTwo_nonsingular_P

/-- `2`-torsion point `T = (-1, 0)` (corresponding to `(0, 0)` on `y^2 = x^3 - 2x`) of Section 2.1
(line 192). -/
def alphaTwoPointT : alphaTwoCurveRat.toAffine.Point :=
  .some 0 0 alphaTwo_nonsingular_T

/-- Verification of the Mordell--Weil claims in Section 2.1 (lines 190--193): `P` has infinite
order on `y^2 = x^3 - 2x`, `T` has order `2`, and `3 • P = (338, 6214)` maps under
`(r, t) = (x - 1, y/2)` to `(337, 3107)`. -/
theorem alphaTwo_P_infinite_order_and_three_nsmul :
    ¬ IsOfFinAddOrder alphaTwoPointP ∧
      addOrderOf alphaTwoPointT = 2 ∧
      (3 : ℕ) • alphaTwoPointP = .some 338 6214 alphaTwo_nonsingular_3P ∧
      ((338 : ℚ) - 1, (6214 : ℚ) / 2) = (337, 3107) := by
  let P2 : alphaTwoCurveRat.toAffine.Point := .some (9 / 4) (-21 / 8) alphaTwo_nonsingular_2P
  have heq2P : (2 : ℕ) • alphaTwoPointP = P2 := by
    rw [two_nsmul, alphaTwoPointP, WeierstrassCurve.Affine.Point.add_self_of_Y_ne]
    · rw [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> norm_num [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.slope_of_Y_ne,
        alphaTwoCurveRat, alphaTwoModelInt]
    · norm_num [WeierstrassCurve.Affine.negY, alphaTwoCurveRat, alphaTwoModelInt]
  have hinf : ¬ IsOfFinAddOrder alphaTwoPointP := by
    intro hfin
    have hfin2 : IsOfFinAddOrder P2 := heq2P ▸ hfin.nsmul
    have hnl := WeierstrassCurve.isInteger_or_order_two_of_torsion_rat
      (W := alphaTwoModelInt) alphaTwo_nonsingular_2P hfin2
    rcases hnl with ⟨⟨z, hz⟩, _⟩ | ⟨hord2, _, _⟩
    · have h4 : 4 * z = 9 := by
        exact_mod_cast (show (4 : ℚ) * z = 9 by change (z : ℚ) = 9 / 4 at hz; linarith)
      omega
    · have h2zero : (2 : ℕ) • P2 = 0 := by
        rw [← hord2]; exact addOrderOf_nsmul_eq_zero P2
      rw [two_nsmul] at h2zero
      have hne0 : P2 + P2 ≠ 0 := by
        dsimp [P2]
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne]
        · exact WeierstrassCurve.Affine.Point.some_ne_zero _
        · norm_num [WeierstrassCurve.Affine.negY, alphaTwoCurveRat, alphaTwoModelInt]
      exact hne0 h2zero
  have hordT : addOrderOf alphaTwoPointT = 2 := by
    refine addOrderOf_eq_prime ?_ (WeierstrassCurve.Affine.Point.some_ne_zero _)
    rw [two_nsmul, alphaTwoPointT, WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
    norm_num [WeierstrassCurve.Affine.negY, alphaTwoCurveRat, alphaTwoModelInt]
  have heq3P : (3 : ℕ) • alphaTwoPointP = .some 338 6214 alphaTwo_nonsingular_3P := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, heq2P]
    dsimp [P2, alphaTwoPointP]
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num),
      WeierstrassCurve.Affine.Point.some.injEq]
    constructor <;> norm_num [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.slope_of_X_ne,
      alphaTwoCurveRat, alphaTwoModelInt]
  exact ⟨hinf, hordT, heq3P, by norm_num⟩

/-- Remark 1 (`\label{kompleksna_rjesenja_4}`, lines 194--200): both Gaussian integer triples
`(28 + 4i, 42 + 24i, 140 + 52i)` and `(15 - 10i, -15 - 10i, 16i)` are quartic Diophantine triples
in `ℤ[i]` (`GaussianInt`). -/
theorem remark_gaussian_quartic_triples :
    IsRingPowerDiophantineTriple 4
      (⟨28, 4⟩ : GaussianInt) ⟨42, 24⟩ ⟨140, 52⟩ ∧
    IsRingPowerDiophantineTriple 4
      (⟨15, -10⟩ : GaussianInt) ⟨-15, -10⟩ ⟨0, 16⟩ := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      ⟨⟨-6, -1⟩, by decide⟩, ⟨⟨-8, -1⟩, by decide⟩, ⟨⟨-9, -2⟩, by decide⟩⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      ⟨⟨-3, -3⟩, by decide⟩, ⟨⟨-4, -1⟩, by decide⟩, ⟨⟨-4, 1⟩, by decide⟩⟩

end Papers.arxiv_2604_17018

end
