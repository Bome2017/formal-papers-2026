module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique,
   "Kernel-Checked Exclusions for the Erdős-Selfridge Odd Covering Problem: Any Odd Covering of
   $\mathbb{Z}$ Has lcm Exceeding 10000", arXiv:2607.25628 (v1),
   https://arxiv.org/abs/2607.25628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.FactorisationProperties

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covering Density, Divisor-Sum Targeting, and Reduction to the Least Common Multiple

This module formalizes Sections 2.2, 3, 4.1 (Step 1), and 4.2 (Step 2) of Mian and Siddique
(`arXiv:2607.25628v1`) under standard Lean axioms: concrete covering families over `ℤ` and `[0, N)`,
covering numbers, the per-class cardinality bound `card_filter_mod_le`, the integer and rational
density lemmas (`covering_density`, `covering_density_rat`), the abundancy targeting lemmas
(`sum_divisors_ge_of_covering`, `not_deficient_of_covering`, `perfect_or_abundant_of_covering`),
reduction of `ℤ`-coverings to the least common multiple of their moduli (`covering_density_ge_one`,
`odd_lcm_of_odd`), and the classic period-12 covering system anti-vacuity control.

## Main declarations

- `Papers.arxiv_2607_25628.CoversInt`, `Papers.arxiv_2607_25628.CoversRange`,
  `Papers.arxiv_2607_25628.IsCoveringNumber`: concrete integer and interval covering predicates
  and covering numbers.
- `Papers.arxiv_2607_25628.card_filter_mod_le`,
  `Papers.arxiv_2607_25628.covering_density`,
  `Papers.arxiv_2607_25628.covering_density_finset`,
  `Papers.arxiv_2607_25628.covering_density_rat`: Step 1 density bounds on `[0, N)`.
- `Papers.arxiv_2607_25628.sum_divisors_ge_of_covering`,
  `Papers.arxiv_2607_25628.not_deficient_of_covering`,
  `Papers.arxiv_2607_25628.perfect_or_abundant_of_covering`: Step 1 abundancy targeting
  (`2 * N ≤ ∑ d ∈ N.divisors, d`).
- `Papers.arxiv_2607_25628.covering_density_ge_one`,
  `Papers.arxiv_2607_25628.sum_divisors_lcm_ge_of_coversInt`,
  `Papers.arxiv_2607_25628.not_deficient_lcm_of_coversInt`,
  `Papers.arxiv_2607_25628.odd_lcm_of_odd`: Step 2 reduction from `ℤ` to `Finset.univ.lcm n`.
- `Papers.arxiv_2607_25628.erdos12Moduli`, `Papers.arxiv_2607_25628.erdos12Residues`,
  `Papers.arxiv_2607_25628.erdos12_coversInt`, `Papers.arxiv_2607_25628.isCoveringNumber_12`:
  Erdős's classic period-12 covering system witnessing joint non-vacuity.

## Source correspondence

From `erdos7-odd-covering.tex` (`arXiv:2607.25628v1`):
- Section 2.2 (lines 267–279): `IsCoveringNumber`, `sum_divisors_ge_of_isCoveringNumber`,
  `not_deficient_of_isCoveringNumber`, `perfect_or_abundant_of_isCoveringNumber`.
- Section 3 (`\label{sec:setting}`, lines 299–311): `CoversInt`, `CoversRange`.
- Section 4.1 (`\label{sec:density}`, lines 326–350): `card_filter_mod_le`,
  `\label{lem:density}` (`covering_density`, `covering_density_finset`, `covering_density_rat`),
  `\label{lem:targeting}` (`sum_divisors_ge_of_covering`, `not_deficient_of_covering`,
  `perfect_or_abundant_of_covering`).
- Section 4.2 (`\label{sec:reduction}`, lines 351–361): `coversRange_of_coversInt`,
  `coversInt_of_coversRange`, `covering_density_ge_one`, `sum_divisors_lcm_ge_of_coversInt`,
  `not_deficient_lcm_of_coversInt`, `odd_lcm_of_odd`.
- Section 1 (lines 145–150) & Section 6 (lines 588–595): `erdos12Moduli`, `erdos12Residues`,
  `erdos12_coversRange_12`, `erdos12_coversInt`, `isCoveringNumber_12`, `sigma_12_eq_28`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25628

open scoped BigOperators

section Definitions

/-- A family of moduli `n : ι → ℕ` and integer residues `a : ι → ℤ` covers `ℤ` if every `x : ℤ`
satisfies `(n i : ℤ) ∣ (x - a i)` for some `i : ι`. -/
def CoversInt {ι : Type*} (n : ι → ℕ) (a : ι → ℤ) : Prop :=
  ∀ x : ℤ, ∃ i : ι, (n i : ℤ) ∣ (x - a i)

lemma coversInt_def {ι : Type*} (n : ι → ℕ) (a : ι → ℤ) :
    CoversInt n a = ∀ x : ℤ, ∃ i : ι, (n i : ℤ) ∣ (x - a i) := by rfl

@[simp, grind =]
theorem coversInt_iff {ι : Type*} {n : ι → ℕ} {a : ι → ℤ} :
    CoversInt n a ↔ ∀ x : ℤ, ∃ i : ι, (n i : ℤ) ∣ (x - a i) := by rfl

/-- A family of moduli `n : ι → ℕ` and integer residues `a : ι → ℤ` covers `[0, N)` if every
natural number `x < N` satisfies `(n i : ℤ) ∣ ((x : ℤ) - a i)` for some `i : ι`. -/
def CoversRange {ι : Type*} (N : ℕ) (n : ι → ℕ) (a : ι → ℤ) : Prop :=
  ∀ x < N, ∃ i : ι, (n i : ℤ) ∣ ((x : ℤ) - a i)

lemma coversRange_def {ι : Type*} (N : ℕ) (n : ι → ℕ) (a : ι → ℤ) :
    CoversRange N n a = ∀ x < N, ∃ i : ι, (n i : ℤ) ∣ ((x : ℤ) - a i) := by rfl

@[simp, grind =]
theorem coversRange_iff {ι : Type*} {N : ℕ} {n : ι → ℕ} {a : ι → ℤ} :
    CoversRange N n a ↔ ∀ x < N, ∃ i : ι, (n i : ℤ) ∣ ((x : ℤ) - a i) := by rfl

/-- Decidability of `CoversRange N n a` over a finite index type `ι`. -/
instance instDecidableCoversRange {ι : Type*} [Fintype ι] (N : ℕ) (n : ι → ℕ) (a : ι → ℤ) :
    Decidable (CoversRange N n a) :=
  decidable_of_iff (∀ x ∈ Finset.range N, ∃ i : ι, (n i : ℤ) ∣ ((x : ℤ) - a i))
    (by simp [CoversRange])

/-- A positive natural number `N` is a *covering number* if some finite covering system of `ℤ` uses
pairwise distinct moduli strictly greater than `1` that all divide `N`. -/
def IsCoveringNumber (N : ℕ) : Prop :=
  0 < N ∧ ∃ (k : ℕ) (n : Fin k → ℕ) (a : Fin k → ℤ),
    (∀ i, 1 < n i) ∧ Function.Injective n ∧ (∀ i, n i ∣ N) ∧ CoversInt n a

lemma isCoveringNumber_def (N : ℕ) :
    IsCoveringNumber N =
      (0 < N ∧ ∃ (k : ℕ) (n : Fin k → ℕ) (a : Fin k → ℤ),
        (∀ i, 1 < n i) ∧ Function.Injective n ∧ (∀ i, n i ∣ N) ∧ CoversInt n a) := by rfl

@[simp, grind =]
theorem isCoveringNumber_iff {N : ℕ} :
    IsCoveringNumber N ↔
      0 < N ∧ ∃ (k : ℕ) (n : Fin k → ℕ) (a : Fin k → ℤ),
        (∀ i, 1 < n i) ∧ Function.Injective n ∧ (∀ i, n i ∣ N) ∧ CoversInt n a := by rfl

/-- Construct `IsCoveringNumber N` from a covering family indexed by an arbitrary finite type. -/
theorem IsCoveringNumber.of_coversInt {ι : Type*} [Finite ι] {N : ℕ} (hN : 0 < N)
    {n : ι → ℕ} {a : ι → ℤ} (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n)
    (hdvd : ∀ i, n i ∣ N) (hcov : CoversInt n a) : IsCoveringNumber N := by
  classical
  cases nonempty_fintype ι
  let e := (Fintype.equivFin ι).symm
  refine ⟨hN, Fintype.card ι, n ∘ e, a ∘ e, fun j ↦ hgt (e j), hinj.comp e.injective,
    fun j ↦ hdvd (e j), fun x ↦ ?_⟩
  rcases hcov x with ⟨i, hi⟩
  exact ⟨e.symm i, by simpa [e] using hi⟩

end Definitions

section DensityAndTargeting

/-- Any congruence class `(d, r)` whose modulus divides `N` meets `[0, N)` in at most `N / d`
points, proved via injectivity of `x ↦ x / d` on the covered subset of `[0, N)`. -/
theorem card_filter_mod_le {N d : ℕ} (r : ℤ) (hd : d ∣ N) :
    ((Finset.range N).filter fun x : ℕ ↦ (d : ℤ) ∣ ((x : ℤ) - r)).card ≤ N / d := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have hN : 0 < N := Nat.pos_of_ne_zero hN0
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  let S := (Finset.range N).filter fun x : ℕ ↦ (d : ℤ) ∣ ((x : ℤ) - r)
  have hmaps : ∀ x ∈ S, x / d ∈ Finset.range (N / d) := by
    intro x hx
    rw [Finset.mem_range]
    have hxlt : x < N := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    rcases hd with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left q hd_pos]
    exact Nat.div_lt_of_lt_mul hxlt
  have hinj : Set.InjOn (fun x : ℕ ↦ x / d) S := by
    intro x hx y hy hq
    change x / d = y / d at hq
    have hdx : (d : ℤ) ∣ ((x : ℤ) - r) := (Finset.mem_filter.mp hx).2
    have hdy : (d : ℤ) ∣ ((y : ℤ) - r) := (Finset.mem_filter.mp hy).2
    have hsub : (d : ℤ) ∣ ((x : ℤ) - (y : ℤ)) := by
      simpa [sub_sub_sub_cancel_right] using dvd_sub hdx hdy
    have hrem : x % d = y % d := by
      have hmod : (x : ℤ) ≡ (y : ℤ) [ZMOD (d : ℤ)] :=
        (Int.modEq_iff_dvd.mpr hsub).symm
      exact Int.natCast_inj.mp (by simpa [Int.ModEq, Int.natCast_emod] using hmod)
    have hmul : d * (x / d) = d * (y / d) := congrArg (d * ·) hq
    have h1 := Nat.div_add_mod x d
    have h2 := Nat.div_add_mod y d
    omega
  calc
    S.card ≤ (Finset.range (N / d)).card := Finset.card_le_card_of_injOn (fun x ↦ x / d) hmaps hinj
    _ = N / d := Finset.card_range (N / d)

/-- **Density lemma** (indexed form): if classes `(d i, r i)` with `d i ∣ N` cover `[0, N)`, then
`N ≤ ∑ i, N / d i`. -/
theorem covering_density {ι : Type*} [Fintype ι] {N : ℕ} (d : ι → ℕ) (r : ι → ℤ)
    (hdvd : ∀ i, d i ∣ N) (hcov : CoversRange N d r) :
    N ≤ ∑ i : ι, N / d i := by
  classical
  have hsub : Finset.range N ⊆
      Finset.univ.biUnion fun i : ι ↦
        (Finset.range N).filter fun x : ℕ ↦ (d i : ℤ) ∣ ((x : ℤ) - r i) := by
    intro x hx
    rcases hcov x (Finset.mem_range.mp hx) with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hx, hi⟩⟩
  calc
    N = (Finset.range N).card := (Finset.card_range N).symm
    _ ≤ (Finset.univ.biUnion fun i : ι ↦
          (Finset.range N).filter fun x : ℕ ↦ (d i : ℤ) ∣ ((x : ℤ) - r i)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i : ι, ((Finset.range N).filter fun x : ℕ ↦ (d i : ℤ) ∣ ((x : ℤ) - r i)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ i : ι, N / d i := Finset.sum_le_sum fun i _ ↦ card_filter_mod_le (r i) (hdvd i)

/-- **Density lemma** (`Finset` form): if `(d, r) ∈ S` all have `d ∣ N` and cover `[0, N)`, then
`N ≤ ∑ p ∈ S, N / p.1`. -/
theorem covering_density_finset {N : ℕ} (S : Finset (ℕ × ℤ))
    (hdvd : ∀ p ∈ S, p.1 ∣ N)
    (hcov : ∀ x < N, ∃ p ∈ S, (p.1 : ℤ) ∣ ((x : ℤ) - p.2)) :
    N ≤ ∑ p ∈ S, N / p.1 := by
  have hcov' : CoversRange N (fun p : S ↦ p.1.1) (fun p : S ↦ p.1.2) := by
    intro x hx
    rcases hcov x hx with ⟨p, hpS, hp⟩
    exact ⟨⟨p, hpS⟩, hp⟩
  have h := covering_density (fun p : S ↦ p.1.1) (fun p : S ↦ p.1.2)
    (fun p ↦ hdvd p.1 p.2) hcov'
  simpa only [Finset.univ_eq_attach, Finset.sum_attach S (fun p ↦ N / p.1)] using h

/-- Equivalence between the integer density inequality `N ≤ ∑ i, N / d i` and the rational harmonic
density bound `1 ≤ ∑ i, 1 / d i` when `0 < N` and `∀ i, d i ∣ N`. -/
theorem le_sum_div_iff_one_le_sum_inv_rat {ι : Type*} [Fintype ι] {N : ℕ} {d : ι → ℕ}
    (hN : 0 < N) (hdvd : ∀ i, d i ∣ N) :
    N ≤ ∑ i : ι, N / d i ↔ (1 : ℚ) ≤ ∑ i : ι, (1 : ℚ) / (d i : ℚ) := by
  have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hterm : ∀ i : ι, ((N / d i : ℕ) : ℚ) = (N : ℚ) * ((1 : ℚ) / (d i : ℚ)) := by
    intro i
    have hdi_pos : 0 < d i := Nat.pos_of_dvd_of_pos (hdvd i) hN
    have hdi_q : (d i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdi_pos.ne'
    rcases hdvd i with ⟨k, hk⟩
    rw [hk, Nat.mul_div_cancel_left k hdi_pos, Nat.cast_mul, one_div]
    rw [mul_comm (d i : ℚ) (k : ℚ), mul_assoc, mul_inv_cancel₀ hdi_q, mul_one]
  constructor
  · intro h
    have hq : (N : ℚ) ≤ ∑ i : ι, ((N / d i : ℕ) : ℚ) := by exact_mod_cast h
    simp only [hterm, ← Finset.mul_sum] at hq
    exact le_of_mul_le_mul_left (by simpa using hq) hNq
  · intro h
    have hmul : (N : ℚ) * 1 ≤ (N : ℚ) * ∑ i : ι, (1 : ℚ) / (d i : ℚ) :=
      mul_le_mul_of_nonneg_left h hNq.le
    rw [mul_one, Finset.mul_sum] at hmul
    simp only [← hterm] at hmul
    exact_mod_cast hmul

/-- **Rational density lemma**: if `0 < N` and classes `(d i, r i)` with `d i ∣ N` cover `[0, N)`,
then `1 ≤ ∑ i, 1 / d i` in `ℚ`. -/
theorem covering_density_rat {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (d : ι → ℕ) (r : ι → ℤ) (hdvd : ∀ i, d i ∣ N) (hcov : CoversRange N d r) :
    (1 : ℚ) ≤ ∑ i : ι, (1 : ℚ) / (d i : ℚ) :=
  (le_sum_div_iff_one_le_sum_inv_rat hN hdvd).mp (covering_density d r hdvd hcov)

private lemma sum_divisors_div_eq_sigma (N : ℕ) :
    ∑ d ∈ N.divisors, N / d = ∑ d ∈ N.divisors, d :=
  Nat.sum_div_divisors N id

/-- **Targeting lemma (`sum_divisors_ge_of_covering`)**: a covering of `[0, N)` by classes with
pairwise distinct moduli dividing `N`, each strictly greater than `1`, forces
`2 * N ≤ ∑ d ∈ N.divisors, d`. -/
theorem sum_divisors_ge_of_covering {ι : Type*} [Finite ι] {N : ℕ}
    (d : ι → ℕ) (r : ι → ℤ) (hgt : ∀ i, 1 < d i) (hinj : Function.Injective d)
    (hdvd : ∀ i, d i ∣ N) (hcov : CoversRange N d r) :
    2 * N ≤ ∑ k ∈ N.divisors, k := by
  classical
  cases nonempty_fintype ι
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have hden : N ≤ ∑ i : ι, N / d i := covering_density d r hdvd hcov
  have himg : Finset.univ.image d ⊆ N.divisors.erase 1 := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨(hgt i).ne', Nat.mem_divisors.mpr ⟨hdvd i, hN0⟩⟩
  have hsum_le : ∑ i : ι, N / d i ≤ ∑ k ∈ N.divisors.erase 1, N / k := by
    rw [← Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
    exact Finset.sum_le_sum_of_subset himg
  have hone_mem : 1 ∈ N.divisors := Nat.one_mem_divisors.mpr hN0
  have hsplit : ∑ k ∈ N.divisors.erase 1, N / k + N = ∑ k ∈ N.divisors, k := by
    have h1 := Finset.sum_erase_add N.divisors (fun k ↦ N / k) hone_mem
    rw [Nat.div_one, sum_divisors_div_eq_sigma] at h1
    exact h1
  omega

/-- Equivalent `ArithmeticFunction.sigma 1` formulation of `sum_divisors_ge_of_covering`. -/
theorem sigma_one_ge_of_covering {ι : Type*} [Finite ι] {N : ℕ}
    (d : ι → ℕ) (r : ι → ℤ) (hgt : ∀ i, 1 < d i) (hinj : Function.Injective d)
    (hdvd : ∀ i, d i ∣ N) (hcov : CoversRange N d r) :
    2 * N ≤ ArithmeticFunction.sigma 1 N := by
  simpa [ArithmeticFunction.sigma_apply] using
    sum_divisors_ge_of_covering d r hgt hinj hdvd hcov

/-- Bridge between `Nat.Deficient n` and the full divisor sum `∑ d ∈ n.divisors, d < 2 * n`. -/
theorem deficient_iff_sum_divisors_lt (n : ℕ) :
    Nat.Deficient n ↔ ∑ d ∈ n.divisors, d < 2 * n := by
  rw [Nat.Deficient, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

/-- **Targeting lemma (`not_deficient_of_covering`)**: a covering of `[0, N)` by distinct moduli
`> 1` dividing `N` implies `¬ Nat.Deficient N`. -/
theorem not_deficient_of_covering {ι : Type*} [Finite ι] {N : ℕ}
    (d : ι → ℕ) (r : ι → ℤ) (hgt : ∀ i, 1 < d i) (hinj : Function.Injective d)
    (hdvd : ∀ i, d i ∣ N) (hcov : CoversRange N d r) :
    ¬ Nat.Deficient N := by
  have hge := sum_divisors_ge_of_covering d r hgt hinj hdvd hcov
  rw [deficient_iff_sum_divisors_lt N]
  omega

/-- For `0 < N`, a covering of `[0, N)` by distinct moduli `> 1` dividing `N` forces `N` to be
either perfect or abundant. -/
theorem perfect_or_abundant_of_covering {ι : Type*} [Finite ι] {N : ℕ} (hN : 0 < N)
    (d : ι → ℕ) (r : ι → ℤ) (hgt : ∀ i, 1 < d i) (hinj : Function.Injective d)
    (hdvd : ∀ i, d i ∣ N) (hcov : CoversRange N d r) :
    Nat.Perfect N ∨ Nat.Abundant N := by
  have hnot := not_deficient_of_covering d r hgt hinj hdvd hcov
  rcases Nat.deficient_or_perfect_or_abundant hN.ne with hdef | hab | hperf
  · exact False.elim (hnot hdef)
  · exact Or.inr hab
  · exact Or.inl hperf

end DensityAndTargeting

section ReductionToLcm

/-- Restricting a `ℤ`-covering to `[0, N)` yields `CoversRange N n a`. -/
theorem coversRange_of_coversInt {ι : Type*} {n : ι → ℕ} {a : ι → ℤ}
    (hcov : CoversInt n a) (N : ℕ) : CoversRange N n a :=
  fun x _ ↦ hcov (x : ℤ)

/-- Lifting an interval covering `CoversRange N n a` back to `CoversInt n a` when `0 < N` and every
modulus divides `N`. -/
theorem coversInt_of_coversRange {ι : Type*} {N : ℕ} (hN : 0 < N) {n : ι → ℕ} {a : ι → ℤ}
    (hdvd : ∀ i, n i ∣ N) (hcov : CoversRange N n a) : CoversInt n a := by
  intro x
  have hN_int : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
  let r : ℕ := (x % (N : ℤ)).toNat
  have hr_nonneg : 0 ≤ x % (N : ℤ) := Int.emod_nonneg x hN_int.ne'
  have hr_cast : (r : ℤ) = x % (N : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < N := by
    have hlt := Int.emod_lt_of_pos x hN_int
    omega
  rcases hcov r hr_lt with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have hN_dvd : (N : ℤ) ∣ (x - (r : ℤ)) := by
    rw [hr_cast]
    refine ⟨x / (N : ℤ), ?_⟩
    have := Int.mul_ediv_add_emod x (N : ℤ)
    omega
  have hni_dvd : (n i : ℤ) ∣ (x - (r : ℤ)) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (hdvd i)) hN_dvd
  simpa [sub_add_sub_cancel] using dvd_add hni_dvd hi

/-- Bidirectional equivalence between `CoversInt n a` and `CoversRange N n a` for `0 < N` and
moduli dividing `N`. -/
theorem coversInt_iff_coversRange {ι : Type*} {N : ℕ} (hN : 0 < N) {n : ι → ℕ} {a : ι → ℤ}
    (hdvd : ∀ i, n i ∣ N) : CoversInt n a ↔ CoversRange N n a :=
  ⟨fun h ↦ coversRange_of_coversInt h N, coversInt_of_coversRange hN hdvd⟩

/-- Any covering of `ℤ` has a nonempty index type. -/
theorem nonempty_of_coversInt {ι : Type*} {n : ι → ℕ} {a : ι → ℤ} (hcov : CoversInt n a) :
    Nonempty ι := by
  rcases hcov 0 with ⟨i, _⟩
  exact ⟨i⟩

/-- If `∀ i, 0 < n i`, then `0 < Finset.univ.lcm n`. -/
theorem lcm_pos_of_pos {ι : Type*} [Fintype ι] {n : ι → ℕ} (hpos : ∀ i, 0 < n i) :
    0 < Finset.univ.lcm n := by
  classical
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨i, _, hi0⟩
  exact (hpos i).ne' hi0

/-- Any covering of `ℤ` by moduli `> 1` has `1 < Finset.univ.lcm n`. -/
theorem one_lt_lcm_of_coversInt {ι : Type*} [Fintype ι] {n : ι → ℕ} {a : ι → ℤ}
    (hgt : ∀ i, 1 < n i) (hcov : CoversInt n a) :
    1 < Finset.univ.lcm n := by
  rcases hcov 0 with ⟨i, _⟩
  have hpos : 0 < Finset.univ.lcm n := lcm_pos_of_pos fun j ↦ lt_trans Nat.zero_lt_one (hgt j)
  have hdvd : n i ∣ Finset.univ.lcm n := Finset.dvd_lcm (Finset.mem_univ i)
  exact lt_of_lt_of_le (hgt i) (Nat.le_of_dvd hpos hdvd)

/-- **Harmonic density of `ℤ`-coverings (`covering_density_ge_one`)**: any finite covering of `ℤ`
with positive moduli satisfies `1 ≤ ∑ i, 1 / n i` in `ℚ`. -/
theorem covering_density_ge_one {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hpos : ∀ i, 0 < n i) (hcov : CoversInt n a) :
    (1 : ℚ) ≤ ∑ i : ι, (1 : ℚ) / (n i : ℚ) := by
  have hL : 0 < Finset.univ.lcm n := lcm_pos_of_pos hpos
  exact covering_density_rat hL n a (fun i ↦ Finset.dvd_lcm (Finset.mem_univ i))
    (coversRange_of_coversInt hcov _)

/-- **Least-common-multiple divisor-sum targeting**: for any finite covering of `ℤ` with distinct
moduli `> 1`, the least common multiple `L = Finset.univ.lcm n` satisfies
`2 * L ≤ ∑ d ∈ L.divisors, d`. -/
theorem sum_divisors_lcm_ge_of_coversInt {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    2 * Finset.univ.lcm n ≤ ∑ d ∈ (Finset.univ.lcm n).divisors, d :=
  sum_divisors_ge_of_covering n a hgt hinj (fun i ↦ Finset.dvd_lcm (Finset.mem_univ i))
    (coversRange_of_coversInt hcov _)

/-- The lcm of any covering of `ℤ` with distinct moduli `> 1` is not deficient. -/
theorem not_deficient_lcm_of_coversInt {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ Nat.Deficient (Finset.univ.lcm n) :=
  not_deficient_of_covering n a hgt hinj (fun i ↦ Finset.dvd_lcm (Finset.mem_univ i))
    (coversRange_of_coversInt hcov _)

/-- The lcm of any covering of `ℤ` with distinct moduli `> 1` is perfect or abundant. -/
theorem perfect_or_abundant_lcm_of_coversInt {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    Nat.Perfect (Finset.univ.lcm n) ∨ Nat.Abundant (Finset.univ.lcm n) :=
  perfect_or_abundant_of_covering
    (lcm_pos_of_pos fun i ↦ lt_trans Nat.zero_lt_one (hgt i))
    n a hgt hinj (fun i ↦ Finset.dvd_lcm (Finset.mem_univ i))
    (coversRange_of_coversInt hcov _)

/-- If every modulus `n i` is odd, then `Finset.univ.lcm n` divides the odd product `∏ i, n i` and
is therefore odd. -/
theorem odd_lcm_of_odd {ι : Type*} [Fintype ι] (n : ι → ℕ) (hodd : ∀ i, Odd (n i)) :
    Odd (Finset.univ.lcm n) := by
  have hdvd : Finset.univ.lcm n ∣ ∏ i : ι, n i :=
    Finset.lcm_dvd fun i hi ↦ Finset.dvd_prod_of_mem n hi
  have hprod_odd : Odd (∏ i : ι, n i) := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => exact odd_one
    | insert j s hjs ih =>
        rw [Finset.prod_insert hjs]
        exact (hodd j).mul ih
  exact Odd.of_dvd_nat hprod_odd hdvd

/-- Every covering number is strictly positive (`0 < N`). -/
theorem IsCoveringNumber.pos {N : ℕ} (h : IsCoveringNumber N) : 0 < N :=
  h.1

/-- Zero is not a covering number. -/
theorem not_isCoveringNumber_zero : ¬ IsCoveringNumber 0 :=
  fun h ↦ (Nat.lt_irrefl 0) h.1

/-- Every covering number `N` satisfies `2 * N ≤ ∑ d ∈ N.divisors, d`. -/
theorem sum_divisors_ge_of_isCoveringNumber {N : ℕ} (h : IsCoveringNumber N) :
    2 * N ≤ ∑ d ∈ N.divisors, d := by
  rcases h with ⟨_, _, n, a, hgt, hinj, hdvd, hcov⟩
  exact sum_divisors_ge_of_covering n a hgt hinj hdvd (coversRange_of_coversInt hcov N)

/-- Every covering number is non-deficient. -/
theorem not_deficient_of_isCoveringNumber {N : ℕ} (h : IsCoveringNumber N) :
    ¬ Nat.Deficient N := by
  rcases h with ⟨_, _, n, a, hgt, hinj, hdvd, hcov⟩
  exact not_deficient_of_covering n a hgt hinj hdvd (coversRange_of_coversInt hcov N)

/-- Every covering number is perfect or abundant. -/
theorem perfect_or_abundant_of_isCoveringNumber {N : ℕ} (h : IsCoveringNumber N) :
    Nat.Perfect N ∨ Nat.Abundant N := by
  rcases h with ⟨hN, _, n, a, hgt, hinj, hdvd, hcov⟩
  exact perfect_or_abundant_of_covering hN n a hgt hinj hdvd (coversRange_of_coversInt hcov N)

end ReductionToLcm

section ClassicErdos12Control

/-- Moduli `![2, 3, 4, 6, 12]` of Erdős's classic period-12 covering system. -/
@[expose]
def erdos12Moduli : Fin 5 → ℕ := ![2, 3, 4, 6, 12]

/-- Residues `![0, 0, 1, 5, 7]` of Erdős's classic period-12 covering system. -/
@[expose]
def erdos12Residues : Fin 5 → ℤ := ![0, 0, 1, 5, 7]

/-- Every modulus of the classic period-12 system exceeds `1`. -/
theorem erdos12_gt_one : ∀ i : Fin 5, 1 < erdos12Moduli i := by decide

/-- The moduli of the classic period-12 system are pairwise distinct. -/
theorem erdos12_injective : Function.Injective erdos12Moduli := by decide

/-- Every modulus of the classic period-12 system divides `12`. -/
theorem erdos12_dvd_12 : ∀ i : Fin 5, erdos12Moduli i ∣ 12 := by decide

/-- The least common multiple of the classic period-12 moduli is `12`. -/
theorem erdos12_lcm : Finset.univ.lcm erdos12Moduli = 12 := by decide

/-- The classic period-12 system covers `[0, 12)`. -/
theorem erdos12_coversRange_12 : CoversRange 12 erdos12Moduli erdos12Residues := by
  rw [coversRange_iff]
  decide

/-- Anti-vacuity control: Erdős's classic period-12 system covers all of `ℤ`. -/
theorem erdos12_coversInt : CoversInt erdos12Moduli erdos12Residues :=
  coversInt_of_coversRange (by decide : 0 < 12) erdos12_dvd_12 erdos12_coversRange_12

/-- `12` is a covering number. -/
theorem isCoveringNumber_12 : IsCoveringNumber 12 :=
  ⟨by decide, 5, erdos12Moduli, erdos12Residues, erdos12_gt_one, erdos12_injective, erdos12_dvd_12,
    erdos12_coversInt⟩

/-- Targeting control at `N = 12`: `∑ d ∈ (12 : ℕ).divisors, d = 28 ≥ 24`. -/
theorem sigma_12_eq_28 : ∑ d ∈ (12 : ℕ).divisors, d = 28 := by decide

end ClassicErdos12Control

end Papers.arxiv_2607_25628
