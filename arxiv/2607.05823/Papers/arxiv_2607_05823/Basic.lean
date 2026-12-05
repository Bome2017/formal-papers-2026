module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Large Sets of Integers with
   No Harmonic Triples", arXiv:2607.05823, https://arxiv.org/abs/2607.05823. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic Triples, Extremal Function, and Odd Parametrization

This module introduces the basic definitions and elementary structural results on harmonic triples
of positive integers, harmonic-triple-free subsets of `{1, ..., N}`, the extremal function
`maxHarmonicTripleFreeIcc`, and the parametrization of odd harmonic triples.

## Main declarations

- `IsHarmonicTriple`, `isHarmonicTriple_iff_int_eq`, `isHarmonicTriple_between`,
  `isHarmonicTriple_ordered_iff`: triples of distinct positive integers `(a, b, c)` satisfying
  `2 / a = 1 / b + 1 / c`, with integer cross-multiplication and ordering characterizations.
- `HarmonicTripleFree`, `HarmonicTripleFree.mono`, `HarmonicTripleFree.subset`,
  `harmonicTripleFree_iff_int_eq`: sets of natural numbers containing no harmonic triple.
- `maxHarmonicTripleFreeIcc`, `maxHarmonicTripleFreeIcc_le`, `card_le_maxHarmonicTripleFreeIcc`,
  `maxHarmonicTripleFreeIcc_spec`, `maxHarmonicTripleFreeIcc_mono`: the maximum size of a
  harmonic-triple-free subset of `{1, ..., N}`, together with exact evaluations at `N = 0, 5, 6`.
- `odd_harmonicTriple_parametrization`, `parametrization_isHarmonicTriple`,
  `dvd_diffParam_of_modEq`, `odd_harmonicTriple_parametrization_and_dvd`: parametrization of odd
  harmonic triples `b < a < c` as `((h - d) * h * m, (h - d) * (h + d) * m, (h + d) * h * m)`,
  the converse for general parameters `1 ≤ d < h`, `1 ≤ m`, and the prime-congruence divisibility
  criterion `q ∣ d`.

## Source correspondence

- `HM_bounds.tex`:
  - `\label{eq:harmonic-equation}`: `IsHarmonicTriple`, `HarmonicTripleFree`,
    `maxHarmonicTripleFreeIcc`.
  - `\label{lem:parametrization}`: `odd_harmonicTriple_parametrization`,
    `parametrization_ordered`, `parametrization_eq`, `parametrization_isHarmonicTriple`,
    `dvd_diffParam_of_modEq`, `odd_harmonicTriple_parametrization_and_dvd`.
-/

@[expose] public section

namespace Papers.arxiv_2607_05823

/-! ### Harmonic Triples -/

/-- A triple `(a, b, c)` of positive integers is harmonic if `a, b, c` are pairwise distinct and
`2 / a = 1 / b + 1 / c` in `ℚ`. -/
def IsHarmonicTriple (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (2 : ℚ) / (a : ℚ) = 1 / (b : ℚ) + 1 / (c : ℚ)

/-- Definitional unfolding of `IsHarmonicTriple`. -/
theorem isHarmonicTriple_def (a b c : ℕ) :
    IsHarmonicTriple a b c =
      (0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        (2 : ℚ) / (a : ℚ) = 1 / (b : ℚ) + 1 / (c : ℚ)) := rfl

/-- Characterization of `IsHarmonicTriple` by its defining conjunction. -/
@[simp, grind =]
theorem isHarmonicTriple_iff (a b c : ℕ) :
    IsHarmonicTriple a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        (2 : ℚ) / (a : ℚ) = 1 / (b : ℚ) + 1 / (c : ℚ) := Iff.rfl

private theorem rat_harmonic_eq_iff_nat {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (2 : ℚ) / (a : ℚ) = 1 / (b : ℚ) + 1 / (c : ℚ) ↔ 2 * b * c = a * (b + c) := by
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  constructor
  · intro heq
    have hq : (2 : ℚ) * (b : ℚ) * (c : ℚ) = (a : ℚ) * ((b : ℚ) + (c : ℚ)) := by
      field_simp at heq
      linarith
    exact_mod_cast hq
  · intro heq
    have hq : (2 : ℚ) * (b : ℚ) * (c : ℚ) = (a : ℚ) * ((b : ℚ) + (c : ℚ)) := by
      exact_mod_cast heq
    field_simp
    linarith

/-- Characterization of `IsHarmonicTriple` via the cleared-denominator natural-number equation
`2 * b * c = a * (b + c)`. -/
theorem isHarmonicTriple_iff_int_eq (a b c : ℕ) :
    IsHarmonicTriple a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 2 * b * c = a * (b + c) := by
  constructor
  · rintro ⟨ha, hb, hc, hab, hac, hbc, heq⟩
    exact ⟨ha, hb, hc, hab, hac, hbc, (rat_harmonic_eq_iff_nat ha hb hc).1 heq⟩
  · rintro ⟨ha, hb, hc, hab, hac, hbc, heq⟩
    exact ⟨ha, hb, hc, hab, hac, hbc, (rat_harmonic_eq_iff_nat ha hb hc).2 heq⟩

/-- Symmetry of `IsHarmonicTriple` in the outer two entries `b` and `c`. -/
theorem isHarmonicTriple_symm {a b c : ℕ} (h : IsHarmonicTriple a b c) :
    IsHarmonicTriple a c b := by
  rcases h with ⟨ha, hb, hc, hab, hac, hbc, heq⟩
  refine ⟨ha, hc, hb, hac, hab, hbc.symm, ?_⟩
  simpa [add_comm] using heq

private theorem harmonic_between_of_int_eq {a b c : ℕ}
    (hb : 0 < b) (hbc : b < c) (heq : 2 * b * c = a * (b + c)) :
    b < a ∧ a < c := by
  constructor
  · by_contra hle
    have hab : a ≤ b := Nat.le_of_not_lt hle
    have h1 : a * (b + c) ≤ b * (b + c) := Nat.mul_le_mul_right _ hab
    have h2 : b * (b + c) < b * (c + c) :=
      Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hbc c) hb
    have h3 : b * (c + c) = 2 * b * c := by ring
    omega
  · by_contra hle
    have hca : c ≤ a := Nat.le_of_not_lt hle
    have h1 : c * (b + c) ≤ a * (b + c) := Nat.mul_le_mul_right _ hca
    have h2 : 2 * b * c < c * (b + c) := by
      have hc : 0 < c := lt_trans hb hbc
      have hmul : b * c < c * c := Nat.mul_lt_mul_of_pos_right hbc hc
      linarith
    omega

/-- In any harmonic triple `(a, b, c)` with `b < c`, the harmonic mean `a` lies strictly between
`b` and `c`. -/
theorem isHarmonicTriple_between {a b c : ℕ}
    (h : IsHarmonicTriple a b c) (hbc : b < c) : b < a ∧ a < c := by
  rcases (isHarmonicTriple_iff_int_eq a b c).1 h with ⟨_, hb, _, _, _, _, heq⟩
  exact harmonic_between_of_int_eq hb hbc heq

/-- Ordered characterization of `IsHarmonicTriple` when `b < c` and `a, b, c` are positive. -/
theorem isHarmonicTriple_ordered_iff {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : b < c) :
    IsHarmonicTriple a b c ↔ b < a ∧ a < c ∧ 2 * b * c = a * (b + c) := by
  constructor
  · intro h
    have hbet := isHarmonicTriple_between h hbc
    rcases (isHarmonicTriple_iff_int_eq a b c).1 h with ⟨_, _, _, _, _, _, heq⟩
    exact ⟨hbet.1, hbet.2, heq⟩
  · rintro ⟨hba, hac, heq⟩
    exact (isHarmonicTriple_iff_int_eq a b c).2
      ⟨ha, hb, hc, hba.ne', hac.ne, hbc.ne, heq⟩

/-- Under positivity and `b < c`, `IsHarmonicTriple a b c` reduces to `2 * b * c = a * (b + c)`. -/
theorem isHarmonicTriple_iff_int_eq_of_lt {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : b < c) :
    IsHarmonicTriple a b c ↔ 2 * b * c = a * (b + c) := by
  rw [isHarmonicTriple_ordered_iff ha hb hc hbc]
  exact ⟨fun h => h.2.2, fun heq =>
    ⟨(harmonic_between_of_int_eq hb hbc heq).1,
      (harmonic_between_of_int_eq hb hbc heq).2, heq⟩⟩

/-- Negative guard against division-by-zero junk: although `2 / 2 = 1 / 0 + 1 / 1` holds in `ℚ`,
`(2, 0, 1)` is not a harmonic triple because `0 < b` fails. -/
theorem not_isHarmonicTriple_zero_middle : ¬ IsHarmonicTriple 2 0 1 := by
  rintro ⟨_, hb, _⟩
  omega

/-- Concrete benchmark harmonic triple: `2 / 4 = 1 / 3 + 1 / 6`. -/
theorem isHarmonicTriple_four_three_six : IsHarmonicTriple 4 3 6 := by
  rw [isHarmonicTriple_iff_int_eq]
  decide

/-- Concrete benchmark harmonic triple: `2 / 3 = 1 / 2 + 1 / 6`. -/
theorem isHarmonicTriple_three_two_six : IsHarmonicTriple 3 2 6 := by
  rw [isHarmonicTriple_iff_int_eq]
  decide

/-- Negative benchmark: `(1, 2, 3)` is not a harmonic triple. -/
theorem not_isHarmonicTriple_one_two_three : ¬ IsHarmonicTriple 1 2 3 := by
  rw [isHarmonicTriple_iff_int_eq]
  decide

/-- Negative benchmark: the arithmetic progression `(1, 2, 3)` (ordered with middle term `2`) is
not a harmonic triple. -/
theorem not_isHarmonicTriple_two_one_three : ¬ IsHarmonicTriple 2 1 3 := by
  rw [isHarmonicTriple_iff_int_eq]
  decide

/-! ### Harmonic-Triple-Free Sets -/

/-- A subset `A ⊆ ℕ` is harmonic-triple-free if no three elements `a, b, c ∈ A` form a harmonic
triple. -/
def HarmonicTripleFree (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ IsHarmonicTriple a b c

/-- Definitional unfolding of `HarmonicTripleFree`. -/
theorem harmonicTripleFree_def (A : Set ℕ) :
    HarmonicTripleFree A = (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ IsHarmonicTriple a b c) := rfl

/-- Characterization of `HarmonicTripleFree` by its defining universal property. -/
@[simp, grind =]
theorem harmonicTripleFree_iff (A : Set ℕ) :
    HarmonicTripleFree A ↔ ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ IsHarmonicTriple a b c := Iff.rfl

/-- The empty set is harmonic-triple-free. -/
theorem harmonicTripleFree_empty : HarmonicTripleFree (∅ : Set ℕ) := by
  intro a ha
  exact absurd ha (Set.notMem_empty a)

/-- Any singleton `{n}` is harmonic-triple-free. -/
theorem harmonicTripleFree_singleton (n : ℕ) : HarmonicTripleFree ({n} : Set ℕ) := by
  intro a ha b hb c _ h
  rw [Set.mem_singleton_iff] at ha hb
  exact h.2.2.2.1 (ha.trans hb.symm)

/-- A subset of a harmonic-triple-free set is harmonic-triple-free. -/
theorem HarmonicTripleFree.mono {A B : Set ℕ}
    (hB : HarmonicTripleFree B) (hAB : A ⊆ B) : HarmonicTripleFree A :=
  fun a ha b hb c hc => hB a (hAB ha) b (hAB hb) c (hAB hc)

/-- A subset of a harmonic-triple-free set is harmonic-triple-free. -/
theorem HarmonicTripleFree.subset {A B : Set ℕ}
    (hAB : A ⊆ B) (hB : HarmonicTripleFree B) : HarmonicTripleFree A :=
  hB.mono hAB

/-- Symmetry reduction: `HarmonicTripleFree A` holds if and only if `A` contains no harmonic
triple ordered as `b < a < c`. -/
theorem harmonicTripleFree_iff_ordered {A : Set ℕ} :
    HarmonicTripleFree A ↔
      ∀ b ∈ A, ∀ a ∈ A, ∀ c ∈ A, b < a → a < c → ¬ IsHarmonicTriple a b c := by
  constructor
  · intro hA b hb a ha c hc _ _ h
    exact hA a ha b hb c hc h
  · intro hord a ha b hb c hc h
    have hbc : b ≠ c := h.2.2.2.2.2.1
    rcases lt_or_gt_of_ne hbc with hlt | hgt
    · have hbet := isHarmonicTriple_between h hlt
      exact hord b hb a ha c hc hbet.1 hbet.2 h
    · have hsym := isHarmonicTriple_symm h
      have hbet := isHarmonicTriple_between hsym hgt
      exact hord c hc a ha b hb hbet.1 hbet.2 hsym

/-- Integer characterization of `HarmonicTripleFree A` via ordered triples `0 < b < a < c` in
`A` avoiding `2 * b * c = a * (b + c)`. -/
theorem harmonicTripleFree_iff_int_eq {A : Set ℕ} :
    HarmonicTripleFree A ↔
      ∀ b ∈ A, ∀ a ∈ A, ∀ c ∈ A, 0 < b → b < a → a < c → 2 * b * c ≠ a * (b + c) := by
  rw [harmonicTripleFree_iff_ordered]
  constructor
  · intro h b hb a ha c hc hbpos hba hac heq
    have ha' : 0 < a := lt_trans hbpos hba
    have hc' : 0 < c := lt_trans ha' hac
    exact h b hb a ha c hc hba hac ((isHarmonicTriple_ordered_iff ha' hbpos hc'
      (lt_trans hba hac)).2 ⟨hba, hac, heq⟩)
  · intro h b hb a ha c hc hba hac htrip
    rcases (isHarmonicTriple_iff_int_eq a b c).1 htrip with ⟨_, hbpos, _, _, _, _, heq⟩
    exact h b hb a ha c hc hbpos hba hac heq

private theorem harmonicTripleFree_finset_iff {s : Finset ℕ} :
    HarmonicTripleFree (s : Set ℕ) ↔
      ∀ b ∈ s, ∀ a ∈ s, ∀ c ∈ s, 0 < b → b < a → a < c → 2 * b * c ≠ a * (b + c) := by
  simpa using (harmonicTripleFree_iff_int_eq (A := (s : Set ℕ)))

/-- Concrete witness: `{1, 2, 3, 4, 5}` is harmonic-triple-free. -/
theorem harmonicTripleFree_Icc_five :
    HarmonicTripleFree ((Finset.Icc 1 5 : Finset ℕ) : Set ℕ) := by
  rw [harmonicTripleFree_finset_iff]
  decide

/-- Concrete witness: `{1, 2, 3, 4, 5, 6} \ {6}` is harmonic-triple-free. -/
theorem harmonicTripleFree_witness_six :
    HarmonicTripleFree (({1, 2, 3, 4, 5, 6} \ {6} : Finset ℕ) : Set ℕ) := by
  rw [harmonicTripleFree_finset_iff]
  decide

/-- Negative witness: `{3, 4, 6}` contains the harmonic triple `(4, 3, 6)`. -/
theorem not_harmonicTripleFree_three_four_six :
    ¬ HarmonicTripleFree (({3, 4, 6} : Finset ℕ) : Set ℕ) := by
  intro h
  have ha : (4 : ℕ) ∈ (({3, 4, 6} : Finset ℕ) : Set ℕ) := by decide
  have hb : (3 : ℕ) ∈ (({3, 4, 6} : Finset ℕ) : Set ℕ) := by decide
  have hc : (6 : ℕ) ∈ (({3, 4, 6} : Finset ℕ) : Set ℕ) := by decide
  exact h 4 ha 3 hb 6 hc isHarmonicTriple_four_three_six

/-- Negative witness: `{1, 2, 3, 4, 5, 6}` is not harmonic-triple-free. -/
theorem not_harmonicTripleFree_Icc_six :
    ¬ HarmonicTripleFree ((Finset.Icc 1 6 : Finset ℕ) : Set ℕ) := by
  intro h
  have ha : (4 : ℕ) ∈ ((Finset.Icc 1 6 : Finset ℕ) : Set ℕ) := by decide
  have hb : (3 : ℕ) ∈ ((Finset.Icc 1 6 : Finset ℕ) : Set ℕ) := by decide
  have hc : (6 : ℕ) ∈ ((Finset.Icc 1 6 : Finset ℕ) : Set ℕ) := by decide
  exact h 4 ha 3 hb 6 hc isHarmonicTriple_four_three_six

/-! ### Extremal Function on `{1, ..., N}` -/

/-- The largest cardinality of a harmonic-triple-free subset of `{1, ..., N}`. -/
noncomputable def maxHarmonicTripleFreeIcc (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ HarmonicTripleFree (A : Set ℕ) ∧ A.card = k}

/-- Definitional unfolding of `maxHarmonicTripleFreeIcc`. -/
theorem maxHarmonicTripleFreeIcc_def (N : ℕ) :
    maxHarmonicTripleFreeIcc N =
      sSup {k : ℕ | ∃ A : Finset ℕ,
        A ⊆ Finset.Icc 1 N ∧ HarmonicTripleFree (A : Set ℕ) ∧ A.card = k} := rfl

private theorem harmonicFreeCardSet_nonempty (N : ℕ) :
    {k : ℕ | ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ HarmonicTripleFree (A : Set ℕ) ∧ A.card = k}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset _, by simp, Finset.card_empty⟩

private theorem harmonicFreeCardSet_le_self (N : ℕ) :
    ∀ k ∈ {k : ℕ | ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ HarmonicTripleFree (A : Set ℕ) ∧ A.card = k}, k ≤ N := by
  rintro k ⟨A, hsub, _, rfl⟩
  calc
    A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
    _ = N := by rw [Nat.card_Icc]; omega

private theorem harmonicFreeCardSet_bddAbove (N : ℕ) :
    BddAbove {k : ℕ | ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ HarmonicTripleFree (A : Set ℕ) ∧ A.card = k} :=
  ⟨N, harmonicFreeCardSet_le_self N⟩

/-- Trivial upper bound: `maxHarmonicTripleFreeIcc N ≤ N`. -/
theorem maxHarmonicTripleFreeIcc_le (N : ℕ) : maxHarmonicTripleFreeIcc N ≤ N := by
  rw [maxHarmonicTripleFreeIcc_def]
  exact csSup_le (harmonicFreeCardSet_nonempty N) (harmonicFreeCardSet_le_self N)

/-- Evaluation at `N = 0`: `maxHarmonicTripleFreeIcc 0 = 0`. -/
@[simp, grind =]
theorem maxHarmonicTripleFreeIcc_zero : maxHarmonicTripleFreeIcc 0 = 0 :=
  Nat.le_zero.mp (maxHarmonicTripleFreeIcc_le 0)

/-- Any harmonic-triple-free subset of `{1, ..., N}` has cardinality at most
`maxHarmonicTripleFreeIcc N`. -/
theorem card_le_maxHarmonicTripleFreeIcc {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hfree : HarmonicTripleFree (A : Set ℕ)) :
    A.card ≤ maxHarmonicTripleFreeIcc N := by
  rw [maxHarmonicTripleFreeIcc_def]
  exact le_csSup (harmonicFreeCardSet_bddAbove N) ⟨A, hsub, hfree, rfl⟩

/-- Attainment of the maximum: there exists a harmonic-triple-free subset of `{1, ..., N}` of
cardinality `maxHarmonicTripleFreeIcc N`. -/
theorem maxHarmonicTripleFreeIcc_spec (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ HarmonicTripleFree (A : Set ℕ) ∧
      A.card = maxHarmonicTripleFreeIcc N := by
  rw [maxHarmonicTripleFreeIcc_def]
  exact Nat.sSup_mem (harmonicFreeCardSet_nonempty N) (harmonicFreeCardSet_bddAbove N)

/-- Monotonicity of `maxHarmonicTripleFreeIcc` in `N`. -/
theorem maxHarmonicTripleFreeIcc_mono {M N : ℕ} (hMN : M ≤ N) :
    maxHarmonicTripleFreeIcc M ≤ maxHarmonicTripleFreeIcc N := by
  rcases maxHarmonicTripleFreeIcc_spec M with ⟨A, hsub, hfree, hcard⟩
  rw [← hcard]
  exact card_le_maxHarmonicTripleFreeIcc (hsub.trans (Finset.Icc_subset_Icc_right hMN)) hfree

/-- Concrete lower bound at `N = 5`: `5 ≤ maxHarmonicTripleFreeIcc 5`. -/
theorem five_le_maxHarmonicTripleFreeIcc_five : 5 ≤ maxHarmonicTripleFreeIcc 5 := by
  have hcard : (Finset.Icc 1 5 : Finset ℕ).card = 5 := by decide
  rw [← hcard]
  exact card_le_maxHarmonicTripleFreeIcc Finset.Subset.rfl harmonicTripleFree_Icc_five

/-- Exact evaluation at `N = 5`: `maxHarmonicTripleFreeIcc 5 = 5`. -/
theorem maxHarmonicTripleFreeIcc_five : maxHarmonicTripleFreeIcc 5 = 5 :=
  le_antisymm (maxHarmonicTripleFreeIcc_le 5) five_le_maxHarmonicTripleFreeIcc_five

/-- Strict upper bound at `N = 6`: `maxHarmonicTripleFreeIcc 6 < 6`. -/
theorem maxHarmonicTripleFreeIcc_six_lt : maxHarmonicTripleFreeIcc 6 < 6 := by
  rcases maxHarmonicTripleFreeIcc_spec 6 with ⟨A, hsub, hfree, hcard⟩
  rw [← hcard]
  by_contra hle
  have hge : 6 ≤ A.card := Nat.le_of_not_lt hle
  have hcard6 : (Finset.Icc 1 6 : Finset ℕ).card ≤ A.card := by
    have h6 : (Finset.Icc 1 6 : Finset ℕ).card = 6 := by decide
    omega
  have heq : A = Finset.Icc 1 6 := Finset.eq_of_subset_of_card_le hsub hcard6
  subst heq
  exact not_harmonicTripleFree_Icc_six hfree

/-- Exact evaluation at `N = 6`: `maxHarmonicTripleFreeIcc 6 = 5`. -/
theorem maxHarmonicTripleFreeIcc_six : maxHarmonicTripleFreeIcc 6 = 5 := by
  have hle : maxHarmonicTripleFreeIcc 6 ≤ 5 := Nat.lt_succ_iff.mp maxHarmonicTripleFreeIcc_six_lt
  have hge : 5 ≤ maxHarmonicTripleFreeIcc 6 := by
    calc
      5 = maxHarmonicTripleFreeIcc 5 := maxHarmonicTripleFreeIcc_five.symm
      _ ≤ maxHarmonicTripleFreeIcc 6 := maxHarmonicTripleFreeIcc_mono (by decide)
  exact le_antisymm hle hge

/-! ### Parametrization of Odd Harmonic Triples -/

/-- Parametrization of odd harmonic triples: if `0 < b < a < c` satisfy `2 / a = 1 / b + 1 / c`
and `b, c` are odd (which automatically forces `a` to be odd), then there exist `m, h, d : ℕ` with
`1 ≤ m`, `1 ≤ d`, `d < h`, `b = (h - d) * h * m`, `a = (h - d) * (h + d) * m`, and
`c = (h + d) * h * m`. -/
theorem odd_harmonicTriple_parametrization {a b c : ℕ}
    (hbpos : 0 < b) (hba : b < a) (hac : a < c)
    (hb_odd : Odd b) (hc_odd : Odd c)
    (heq : (2 : ℚ) / (a : ℚ) = 1 / (b : ℚ) + 1 / (c : ℚ)) :
    ∃ m h d : ℕ, 1 ≤ m ∧ 1 ≤ d ∧ d < h ∧
      b = (h - d) * h * m ∧ a = (h - d) * (h + d) * m ∧ c = (h + d) * h * m := by
  have ha : 0 < a := lt_trans hbpos hba
  have hbc : b < c := lt_trans hba hac
  have hc : 0 < c := lt_trans ha hac
  have hint : 2 * b * c = a * (b + c) := (rat_harmonic_eq_iff_nat ha hbpos hc).1 heq
  let g := Nat.gcd b c
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left c hbpos
  let x := b / g
  let y := c / g
  have hbx : b = g * x := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b c)).symm
  have hcy : c = g * y := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b c)).symm
  have hxy : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hgpos
  have hxlt : x < y := by
    have hmul : g * x < g * y := by simpa [hbx, hcy] using hbc
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hx_odd : Odd x := (Nat.odd_mul.mp (hbx ▸ hb_odd)).2
  have hy_odd : Odd y := (Nat.odd_mul.mp (hcy ▸ hc_odd)).2
  have hstep : 2 * g * x * y = a * (x + y) := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    calc
      g * (2 * g * x * y) = 2 * (g * x) * (g * y) := by ring
      _ = 2 * b * c := by rw [hbx, hcy]
      _ = a * (b + c) := hint
      _ = a * (g * x + g * y) := by rw [hbx, hcy]
      _ = g * (a * (x + y)) := by ring
  have hcx : Nat.Coprime x (x + y) := Nat.coprime_self_add_right.mpr hxy
  have hcy' : Nat.Coprime y (x + y) := by
    rw [add_comm x y]
    exact Nat.coprime_self_add_right.mpr hxy.symm
  have hcxy : Nat.Coprime (x * y) (x + y) := hcx.mul_left hcy'
  have hdvd : x + y ∣ 2 * g := by
    refine hcxy.symm.dvd_of_dvd_mul_left ⟨a, ?_⟩
    calc
      x * y * (2 * g) = 2 * g * x * y := by ring
      _ = a * (x + y) := hstep
      _ = (x + y) * a := by ring
  rcases hdvd with ⟨m, hm_eq⟩
  have hxpos : 0 < x := by
    by_contra hx0
    have hx_eq : x = 0 := Nat.le_zero.mp (Nat.le_of_not_lt hx0)
    rw [hx_eq, mul_zero] at hbx
    omega
  have hxy_pos : 0 < x + y := by omega
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq0 : m = 0 := Nat.le_zero.mp (Nat.le_of_not_lt hm0)
    rw [hm_eq0, mul_zero] at hm_eq
    omega
  have ha_eq : a = x * y * m := by
    apply Nat.eq_of_mul_eq_mul_right hxy_pos
    calc
      a * (x + y) = 2 * g * x * y := hstep.symm
      _ = 2 * g * (x * y) := by ring
      _ = (x + y) * m * (x * y) := by rw [hm_eq]
      _ = x * y * m * (x + y) := by ring
  rcases hx_odd with ⟨k, hk⟩
  rcases hy_odd with ⟨l, hl⟩
  have hkl : k < l := by omega
  let h := k + l + 1
  let d := l - k
  have hd : 1 ≤ d := by omega
  have hdh : d < h := by omega
  have hxd : h - d = x := by omega
  have hyd : h + d = y := by omega
  have hsum : x + y = 2 * h := by omega
  have hg_eq : g = h * m := by
    have h2 : 2 * g = 2 * (h * m) := by
      calc
        2 * g = (x + y) * m := hm_eq
        _ = (2 * h) * m := by rw [hsum]
        _ = 2 * (h * m) := by ring
    omega
  refine ⟨m, h, d, hm_pos, hd, hdh, ?_, ?_, ?_⟩
  · rw [hbx, hg_eq, hxd]
    ring
  · rw [ha_eq, hxd, hyd]
  · rw [hcy, hg_eq, hyd]
    ring

/-- Any middle entry `a` of a harmonic progression `0 < b < a < c` with `b` and `c` odd is
automatically odd. -/
theorem odd_middle_of_harmonicTriple_odd_ends {a b c : ℕ}
    (hbpos : 0 < b) (hba : b < a) (hac : a < c)
    (hb_odd : Odd b) (hc_odd : Odd c)
    (heq : (2 : ℚ) / (a : ℚ) = 1 / (b : ℚ) + 1 / (c : ℚ)) : Odd a := by
  rcases odd_harmonicTriple_parametrization hbpos hba hac hb_odd hc_odd heq with
    ⟨m, h, d, _, _, _, hb_eq, ha_eq, hc_eq⟩
  have hm_odd : Odd m := (Nat.odd_mul.mp (hb_eq ▸ hb_odd)).2
  have hhd_sub_odd : Odd (h - d) := (Nat.odd_mul.mp (hb_eq ▸ hb_odd)).1 |> (Nat.odd_mul.mp ·) |>.1
  have hhd_add_odd : Odd (h + d) := (Nat.odd_mul.mp (hc_eq ▸ hc_odd)).1 |> (Nat.odd_mul.mp ·) |>.1
  rw [ha_eq]
  exact (hhd_sub_odd.mul hhd_add_odd).mul hm_odd

/-- Parametrization wrapper for `IsHarmonicTriple a b c` with `b < c` and odd endpoints. -/
theorem odd_harmonicTriple_parametrization_of_isHarmonicTriple {a b c : ℕ}
    (h : IsHarmonicTriple a b c) (hbc : b < c) (hb_odd : Odd b) (hc_odd : Odd c) :
    ∃ m h' d : ℕ, 1 ≤ m ∧ 1 ≤ d ∧ d < h' ∧
      b = (h' - d) * h' * m ∧ a = (h' - d) * (h' + d) * m ∧ c = (h' + d) * h' * m := by
  have hbet := isHarmonicTriple_between h hbc
  rcases (isHarmonicTriple_iff a b c).1 h with ⟨_, hbpos, _, _, _, _, heq⟩
  exact odd_harmonicTriple_parametrization hbpos hbet.1 hbet.2 hb_odd hc_odd heq

/-- Strict ordering of the parametrized triple `b < a < c` for `1 ≤ m`, `1 ≤ d`, `d < h`. -/
theorem parametrization_ordered {m h d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hdh : d < h) :
    (h - d) * h * m < (h - d) * (h + d) * m ∧
      (h - d) * (h + d) * m < (h + d) * h * m := by
  have hmpos : 0 < m := hm
  have hsub_pos : 0 < h - d := Nat.sub_pos_of_lt hdh
  have hadd_pos : 0 < h + d := by omega
  constructor
  · have hlt : h < h + d := by omega
    have h1 : (h - d) * h < (h - d) * (h + d) := Nat.mul_lt_mul_of_pos_left hlt hsub_pos
    exact Nat.mul_lt_mul_of_pos_right h1 hmpos
  · have hlt : h - d < h := Nat.sub_lt (lt_trans (by omega) hdh) hd
    have h1 : (h - d) * (h + d) < h * (h + d) := Nat.mul_lt_mul_of_pos_right hlt hadd_pos
    have h2 : (h - d) * (h + d) * m < h * (h + d) * m := Nat.mul_lt_mul_of_pos_right h1 hmpos
    simpa [mul_comm h (h + d)] using h2

/-- Rational harmonic identity for the parametrized triple whenever `1 ≤ m` and `d < h`. -/
theorem parametrization_eq {m h d : ℕ} (hm : 1 ≤ m) (hdh : d < h) :
    (2 : ℚ) / (((h - d) * (h + d) * m : ℕ) : ℚ) =
      1 / (((h - d) * h * m : ℕ) : ℚ) + 1 / (((h + d) * h * m : ℕ) : ℚ) := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hh_pos : (0 : ℚ) < (h : ℚ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le d) hdh)
  have hd_lt : (d : ℚ) < (h : ℚ) := Nat.cast_lt.mpr hdh
  have hsub_eq : (((h - d : ℕ) : ℚ)) = (h : ℚ) - (d : ℚ) := Nat.cast_sub hdh.le
  have hsub_ne : (h : ℚ) - (d : ℚ) ≠ 0 := sub_ne_zero.mpr hd_lt.ne'
  have hadd_ne : (h : ℚ) + (d : ℚ) ≠ 0 := by positivity
  have hh_ne : (h : ℚ) ≠ 0 := hh_pos.ne'
  have hm_ne : (m : ℚ) ≠ 0 := hm_pos.ne'
  push_cast
  rw [hsub_eq]
  field_simp
  ring

/-- Converse parametrization: every choice of parameters `1 ≤ m`, `1 ≤ d`, `d < h` yields a
harmonic triple `((h - d) * (h + d) * m, (h - d) * h * m, (h + d) * h * m)`. -/
theorem parametrization_isHarmonicTriple {m h d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hdh : d < h) :
    IsHarmonicTriple ((h - d) * (h + d) * m) ((h - d) * h * m) ((h + d) * h * m) := by
  have hmpos : 0 < m := hm
  have hhpos : 0 < h := lt_trans hd hdh
  have hsub_pos : 0 < h - d := Nat.sub_pos_of_lt hdh
  have hadd_pos : 0 < h + d := by omega
  have ha : 0 < (h - d) * (h + d) * m := Nat.mul_pos (Nat.mul_pos hsub_pos hadd_pos) hmpos
  have hb : 0 < (h - d) * h * m := Nat.mul_pos (Nat.mul_pos hsub_pos hhpos) hmpos
  have hc : 0 < (h + d) * h * m := Nat.mul_pos (Nat.mul_pos hadd_pos hhpos) hmpos
  have hord := parametrization_ordered hm hd hdh
  refine (isHarmonicTriple_iff _ _ _).2
    ⟨ha, hb, hc, hord.1.ne', hord.2.ne, (lt_trans hord.1 hord.2).ne, parametrization_eq hm hdh⟩

/-- Prime-congruence divisibility criterion: if `q` is prime (in particular, an odd prime), `q`
does not divide the product `a * b * c` of the parametrized entries, and `a ≡ b [MOD q]`, then
`q ∣ d`. -/
theorem dvd_diffParam_of_modEq {q m h d : ℕ} (hq : q.Prime)
    (hndvd : ¬ q ∣ ((h - d) * (h + d) * m) * ((h - d) * h * m) * ((h + d) * h * m))
    (hab : (h - d) * (h + d) * m ≡ (h - d) * h * m [MOD q]) :
    q ∣ d := by
  have hle : (h - d) * h * m ≤ (h - d) * (h + d) * m :=
    Nat.mul_le_mul_right m (Nat.mul_le_mul_left (h - d) (Nat.le_add_right h d))
  have hdvd_sub : q ∣ (h - d) * (h + d) * m - (h - d) * h * m :=
    (Nat.modEq_iff_dvd' hle).mp hab.symm
  have hsub_eq : (h - d) * (h + d) * m - (h - d) * h * m = (h - d) * m * d := by
    have hadd : (h - d) * (h + d) * m = (h - d) * h * m + (h - d) * m * d := by ring
    omega
  rw [hsub_eq] at hdvd_sub
  have hnot_b : ¬ q ∣ (h - d) * h * m := fun hqb =>
    hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqb _) _)
  have hfac_dvd : (h - d) * m ∣ (h - d) * h * m := ⟨h, by ring⟩
  have hnot_factor : ¬ q ∣ (h - d) * m := fun hqf => hnot_b (dvd_trans hqf hfac_dvd)
  exact (hq.dvd_mul.mp hdvd_sub).resolve_left hnot_factor

/-- Combined parametrization and prime-congruence divisibility statement for odd harmonic triples
`0 < b < a < c`. -/
theorem odd_harmonicTriple_parametrization_and_dvd {a b c : ℕ}
    (hbpos : 0 < b) (hba : b < a) (hac : a < c)
    (hb_odd : Odd b) (hc_odd : Odd c)
    (heq : (2 : ℚ) / (a : ℚ) = 1 / (b : ℚ) + 1 / (c : ℚ)) :
    ∃ m h d : ℕ, 1 ≤ m ∧ 1 ≤ d ∧ d < h ∧
      b = (h - d) * h * m ∧ a = (h - d) * (h + d) * m ∧ c = (h + d) * h * m ∧
      (∀ q : ℕ, q.Prime → ¬ q ∣ a * b * c → a ≡ b [MOD q] → q ∣ d) := by
  rcases odd_harmonicTriple_parametrization hbpos hba hac hb_odd hc_odd heq with
    ⟨m, h, d, hm, hd, hdh, hb_eq, ha_eq, hc_eq⟩
  refine ⟨m, h, d, hm, hd, hdh, hb_eq, ha_eq, hc_eq, ?_⟩
  intro q hq hndvd hab
  rw [ha_eq, hb_eq, hc_eq] at hndvd
  rw [ha_eq, hb_eq] at hab
  exact dvd_diffParam_of_modEq hq hndvd hab

/-- Benchmark parametrization witness with non-odd entries (`m = 1, h = 3, d = 1` gives
`(8, 6, 12)`): `2 / 8 = 1 / 6 + 1 / 12`. -/
theorem parametrization_witness_non_odd : IsHarmonicTriple 8 6 12 := by
  simpa using (parametrization_isHarmonicTriple (m := 1) (h := 3) (d := 1)
    (by decide) (by decide) (by decide))

/-- Benchmark parametrization witness with odd entries (`m = 1, h = 3, d = 2` gives `(5, 3, 15)`):
`2 / 5 = 1 / 3 + 1 / 15`. -/
theorem parametrization_witness_odd :
    IsHarmonicTriple 5 3 15 ∧ Odd 5 ∧ Odd 3 ∧ Odd 15 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  simpa using (parametrization_isHarmonicTriple (m := 1) (h := 3) (d := 2)
    (by decide) (by decide) (by decide))

end Papers.arxiv_2607_05823
