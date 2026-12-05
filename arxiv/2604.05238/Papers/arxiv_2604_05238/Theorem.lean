module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arthur F. Ramos, Ruy J. G. B. de Queiroz,
and Anjolina G. de Oliveira, "A Prime-Generated Formalization of Nagata's Factoriality Theorem
in Lean 4", arXiv:2604.05238 (v1), https://arxiv.org/abs/2604.05238. Original paper copyright
(c) 2026 Arthur F. Ramos, Ruy J. G. B. de Queiroz, and Anjolina G. de Oliveira, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.RingTheory.Noetherian.Defs
public import Papers.arxiv_2604_05238.Transfer

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Nagata's Factoriality Theorem and Prime-Generator Families

This module formalizes the key irreducible-to-prime descent lemmas and Nagata's factoriality
theorem across both concrete `Localization S` and abstract `IsLocalization S T` interfaces, the
prime-generator closure packaging corollaries (arbitrary `Set` and finite `Finset` generating
families), the independent prime-or-unit compatibility theorems, and concrete non-degenerate
domain witnesses from Sections 3, 4.3, 4.4, and 5.2 of Arthur F. Ramos, Ruy J. G. B. de Queiroz,
and Anjolina G. de Oliveira, *A Prime-Generated Formalization of Nagata's Factoriality Theorem in
Lean 4* (`arXiv:2604.05238v1`).

## Main declarations

- **Key irreducible-to-prime descent lemmas**:
  `UniqueFactorizationMonoid.nagata_key_lemma_primeGenerated`,
  `UniqueFactorizationMonoid.nagata_key_lemma_primeGenerated_isLocalization`,
  `UniqueFactorizationMonoid.nagata_key_lemma`,
  `UniqueFactorizationMonoid.nagata_key_lemma_isLocalization`.
- **Nagata's factoriality theorem (concrete & abstract localization)**:
  `UniqueFactorizationMonoid.nagata_theorem`,
  `UniqueFactorizationMonoid.nagata_theorem_isLocalization`.
- **Prime-generator closure packaging family**:
  `UniqueFactorizationMonoid.nagata_theorem_of_prime_generators`,
  `UniqueFactorizationMonoid.nagata_theorem_of_prime_generators_isLocalization`,
  `UniqueFactorizationMonoid.nagata_theorem_of_finite_prime_generators`,
  `UniqueFactorizationMonoid.nagata_theorem_of_finite_prime_generators_isLocalization`.
- **Independent prime-or-unit compatibility variants**:
  `UniqueFactorizationMonoid.nagata_theorem_of_prime_or_unit`,
  `UniqueFactorizationMonoid.nagata_theorem_of_prime_or_unit_isLocalization`.
- **Concrete non-degenerate domain witnesses**:
  `UniqueFactorizationMonoid.int_polynomial_ufd_via_nagata_powers_X`,
  `UniqueFactorizationMonoid.int_ufd_via_nagata_two_three`.

## Source correspondence

`arXiv:2604.05238v1` (`main.tex`):

- Section 4.3 (`sec:layer3`), Lemma 4.7 (`lem:key`), and Table 1 (`tab:chains`):
  `UniqueFactorizationMonoid.nagata_key_lemma_primeGenerated`,
  `UniqueFactorizationMonoid.nagata_key_lemma_primeGenerated_isLocalization`,
  `UniqueFactorizationMonoid.nagata_key_lemma`,
  `UniqueFactorizationMonoid.nagata_key_lemma_isLocalization`.
- Theorem 3.3 (`thm:nagata`), Section 4.4 (`sec:layer4`), and Section 5.2
  (`sec:lean-statements`):
  `UniqueFactorizationMonoid.nagata_theorem`,
  `UniqueFactorizationMonoid.nagata_theorem_isLocalization`,
  `UniqueFactorizationMonoid.nagata_theorem_of_prime_generators`,
  `UniqueFactorizationMonoid.nagata_theorem_of_prime_generators_isLocalization`,
  `UniqueFactorizationMonoid.nagata_theorem_of_finite_prime_generators`,
  `UniqueFactorizationMonoid.nagata_theorem_of_finite_prime_generators_isLocalization`.
- Remark 3.4 (`rem:prime-or-unit`) and Section 5.2 (`sec:lean-statements`):
  `UniqueFactorizationMonoid.nagata_theorem_of_prime_or_unit`,
  `UniqueFactorizationMonoid.nagata_theorem_of_prime_or_unit_isLocalization`.
-/

public section

open scoped Polynomial LaurentPolynomial

namespace Papers.arxiv_2604_05238

namespace UniqueFactorizationMonoid

/-! ### 1. Key irreducible-to-prime descent lemmas -/

/-- **Nagata's Key Lemma (Prime-Generated Concrete Localization)**: if $S$ is a prime-generated
submonoid of an integral domain $R$ and `Localization S` is a unique factorization monoid, then
every irreducible element of $R$ is prime. -/
theorem nagata_key_lemma_primeGenerated {R : Type*} [CommRing R] [IsDomain R] (S : Submonoid R)
    (hS : Submonoid.PrimeGenerated S) (hUFD : UniqueFactorizationMonoid (Localization S)) {p : R}
    (hp : Irreducible p) : Prime p := by
  by_cases havoid : Submonoid.Avoids S p
  · have hirr_loc : Irreducible (Localization.of (S := S) p) :=
      Localization.localization_irreducible_of_irreducible_primeGenerated hS hp havoid
    have hprime_loc : Prime (Localization.of (S := S) p) :=
      hUFD.irreducible_iff_prime.mp hirr_loc
    exact Localization.prime_of_localization_prime_primeGenerated hS hp havoid hprime_loc
  · rw [Submonoid.avoids_iff] at havoid
    push Not at havoid
    obtain ⟨s, hs, hdvd⟩ := havoid
    exact Submonoid.prime_of_irreducible_of_dvd_mem_primeGenerated hS hp hs hdvd

/-- **Nagata's Key Lemma (Prime-Generated Abstract Localization)**: if $S$ is a prime-generated
submonoid of an integral domain $R$ and any localization $T$ of $R$ at $S$ is a unique
factorization monoid, then every irreducible element of $R$ is prime. -/
theorem nagata_key_lemma_primeGenerated_isLocalization {R T : Type*} [CommRing R] [IsDomain R]
    (S : Submonoid R) [CommRing T] [Algebra R T] [IsLocalization S T]
    (hS : Submonoid.PrimeGenerated S) (hUFD : UniqueFactorizationMonoid T) {p : R}
    (hp : Irreducible p) : Prime p :=
  nagata_key_lemma_primeGenerated S hS
    ((IsLocalization.algEquiv S (Localization S) T).symm.toMulEquiv.uniqueFactorizationMonoid hUFD)
    hp

/-- **Nagata's Key Lemma (Prime-or-Unit Concrete Localization)**: independent proof via the
prime-or-unit transfer chain showing that if $S \subseteq R$ satisfies `Submonoid.PrimeOrUnit` and
`Localization S` is a unique factorization monoid, then every irreducible element of $R$ is
prime. -/
theorem nagata_key_lemma {R : Type*} [CommRing R] [IsDomain R] (S : Submonoid R)
    (hS : Submonoid.PrimeOrUnit S) (hUFD : UniqueFactorizationMonoid (Localization S)) {p : R}
    (hp : Irreducible p) : Prime p := by
  by_cases havoid : Submonoid.Avoids S p
  · have hirr_loc : Irreducible (Localization.of (S := S) p) :=
      Localization.localization_irreducible_of_irreducible hS hp havoid
    have hprime_loc : Prime (Localization.of (S := S) p) :=
      hUFD.irreducible_iff_prime.mp hirr_loc
    exact Localization.prime_of_localization_prime hS hp havoid hprime_loc
  · rw [Submonoid.avoids_iff] at havoid
    push Not at havoid
    obtain ⟨s, hs, hdvd⟩ := havoid
    exact Submonoid.prime_of_irreducible_of_dvd_mem_primeOrUnit hS hp hs hdvd

/-- **Nagata's Key Lemma (Prime-or-Unit Abstract Localization)**: independent proof via the
prime-or-unit transfer chain for any localization $T$ of $R$ at $S$. -/
theorem nagata_key_lemma_isLocalization {R T : Type*} [CommRing R] [IsDomain R] (S : Submonoid R)
    [CommRing T] [Algebra R T] [IsLocalization S T] (hS : Submonoid.PrimeOrUnit S)
    (hUFD : UniqueFactorizationMonoid T) {p : R} (hp : Irreducible p) : Prime p :=
  nagata_key_lemma S hS
    ((IsLocalization.algEquiv S (Localization S) T).symm.toMulEquiv.uniqueFactorizationMonoid hUFD)
    hp

/-! ### 2. Nagata's factoriality theorem and prime-generator families -/

/-- **Nagata's Factoriality Theorem**: if $R$ is a Noetherian integral domain, $S \subseteq R$ is
a prime-generated submonoid, and `Localization S` is a unique factorization monoid, then $R$ is a
unique factorization monoid. -/
theorem nagata_theorem {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] (S : Submonoid R)
    (hS : Submonoid.PrimeGenerated S) (hUFD : UniqueFactorizationMonoid (Localization S)) :
    UniqueFactorizationMonoid R :=
  ufd_of_factorization_and_primes fun _ hp ↦ nagata_key_lemma_primeGenerated S hS hUFD hp

/-- Abstract `IsLocalization` formulation of Nagata's factoriality theorem: if $R$ is a Noetherian
integral domain, $S \subseteq R$ is prime-generated, and any localization $T$ of $R$ at $S$ is a
unique factorization monoid, then $R$ is a unique factorization monoid. -/
theorem nagata_theorem_isLocalization {R T : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (S : Submonoid R) [CommRing T] [Algebra R T] [IsLocalization S T]
    (hS : Submonoid.PrimeGenerated S) (hUFD : UniqueFactorizationMonoid T) :
    UniqueFactorizationMonoid R :=
  nagata_theorem S hS
    ((IsLocalization.algEquiv S (Localization S) T).symm.toMulEquiv.uniqueFactorizationMonoid hUFD)

/-- Specialization of Nagata's factoriality theorem to localizations at the multiplicative closure
of an arbitrary set $s$ of prime elements of $R$. -/
theorem nagata_theorem_of_prime_generators {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (s : Set R) (hs : ∀ q ∈ s, Prime q)
    (hUFD : UniqueFactorizationMonoid (Localization (Submonoid.closure s))) :
    UniqueFactorizationMonoid R :=
  nagata_theorem (Submonoid.closure s) (Submonoid.primeGenerated_closure_of_primes hs) hUFD

/-- Abstract `IsLocalization` specialization of Nagata's factoriality theorem to localizations at
the multiplicative closure of an arbitrary set $s$ of prime elements of $R$. -/
theorem nagata_theorem_of_prime_generators_isLocalization {R T : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (s : Set R) [CommRing T] [Algebra R T]
    [IsLocalization (Submonoid.closure s) T] (hs : ∀ q ∈ s, Prime q)
    (hUFD : UniqueFactorizationMonoid T) :
    UniqueFactorizationMonoid R :=
  nagata_theorem_isLocalization (Submonoid.closure s)
    (Submonoid.primeGenerated_closure_of_primes hs) hUFD

/-- Specialization of Nagata's factoriality theorem to localizations at the multiplicative closure
of a finite set `s : Finset R` of prime elements of $R$. -/
theorem nagata_theorem_of_finite_prime_generators {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (s : Finset R) (hs : ∀ q ∈ s, Prime q)
    (hUFD : UniqueFactorizationMonoid (Localization (Submonoid.closure (s : Set R)))) :
    UniqueFactorizationMonoid R :=
  nagata_theorem_of_prime_generators (s : Set R) (fun q hq ↦ hs q (Finset.mem_coe.mp hq)) hUFD

/-- Abstract `IsLocalization` specialization of Nagata's factoriality theorem to localizations at
the multiplicative closure of a finite set `s : Finset R` of prime elements of $R$. -/
theorem nagata_theorem_of_finite_prime_generators_isLocalization {R T : Type*} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] (s : Finset R) [CommRing T] [Algebra R T]
    [IsLocalization (Submonoid.closure (s : Set R)) T] (hs : ∀ q ∈ s, Prime q)
    (hUFD : UniqueFactorizationMonoid T) :
    UniqueFactorizationMonoid R :=
  nagata_theorem_of_prime_generators_isLocalization (s : Set R)
    (fun q hq ↦ hs q (Finset.mem_coe.mp hq)) hUFD

/-- Independent prime-or-unit compatibility variant of Nagata's theorem on `Localization S`,
proved directly from `nagata_key_lemma` and `ufd_of_factorization_and_primes` without invoking the
prime-generated chain. -/
theorem nagata_theorem_of_prime_or_unit {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (S : Submonoid R) (hS : Submonoid.PrimeOrUnit S)
    (hUFD : UniqueFactorizationMonoid (Localization S)) :
    UniqueFactorizationMonoid R :=
  ufd_of_factorization_and_primes fun _ hp ↦ nagata_key_lemma S hS hUFD hp

/-- Abstract `IsLocalization` prime-or-unit compatibility variant of Nagata's theorem, proved via
`IsLocalization.algEquiv` and `nagata_theorem_of_prime_or_unit`. -/
theorem nagata_theorem_of_prime_or_unit_isLocalization {R T : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (S : Submonoid R) [CommRing T] [Algebra R T] [IsLocalization S T]
    (hS : Submonoid.PrimeOrUnit S) (hUFD : UniqueFactorizationMonoid T) :
    UniqueFactorizationMonoid R :=
  nagata_theorem_of_prime_or_unit S hS
    ((IsLocalization.algEquiv S (Localization S) T).symm.toMulEquiv.uniqueFactorizationMonoid hUFD)

/-! ### 3. Concrete non-degenerate intended-domain witnesses -/

/-- Non-degenerate witness simultaneously instantiating all hypotheses of `nagata_theorem` and
`nagata_theorem_isLocalization` on $\mathbb{Z}[X]$ localized at the powers of $X$ (into both
`Localization (Submonoid.powers X)` and $\mathbb{Z}[T; T^{-1}]$), where $S = \{1, X, X^2, \ldots\}$
is prime-generated yet does not satisfy `Submonoid.PrimeOrUnit`. -/
theorem int_polynomial_ufd_via_nagata_powers_X :
    Submonoid.PrimeGenerated (Submonoid.powers (Polynomial.X : ℤ[X])) ∧
      ¬ Submonoid.PrimeOrUnit (Submonoid.powers (Polynomial.X : ℤ[X])) ∧
      UniqueFactorizationMonoid (Localization (Submonoid.powers (Polynomial.X : ℤ[X]))) ∧
      UniqueFactorizationMonoid ℤ[T;T⁻¹] ∧
      UniqueFactorizationMonoid ℤ[X] := by
  let S : Submonoid ℤ[X] := Submonoid.powers Polynomial.X
  have hpg : Submonoid.PrimeGenerated S := Submonoid.primeGenerated_powers Polynomial.prime_X
  have hnot_pou : ¬ Submonoid.PrimeOrUnit S := Polynomial.not_primeOrUnit_powers_X
  have hlaurent : UniqueFactorizationMonoid ℤ[T;T⁻¹] :=
    UniqueFactorizationMonoid.of_isLocalization S ℤ[T;T⁻¹]
  have hloc : UniqueFactorizationMonoid (Localization S) :=
    (IsLocalization.algEquiv S (Localization S) ℤ[T;T⁻¹]).symm.toMulEquiv.uniqueFactorizationMonoid
      hlaurent
  exact ⟨hpg, hnot_pou, hloc, hlaurent,
    nagata_theorem_isLocalization (T := ℤ[T;T⁻¹]) S hpg hlaurent⟩

/-- Non-degenerate multi-generator witness simultaneously instantiating all hypotheses of
`nagata_theorem`, `nagata_theorem_of_prime_generators`, and
`nagata_theorem_of_finite_prime_generators` on $\mathbb{Z}$ localized at the two distinct
non-associate primes $2$ and $3$. -/
theorem int_ufd_via_nagata_two_three :
    (∀ q ∈ ({(2 : ℤ), 3} : Set ℤ), Prime q) ∧
      (∀ q ∈ ({2, 3} : Finset ℤ), Prime q) ∧
      ¬ Associated (2 : ℤ) 3 ∧
      Submonoid.PrimeGenerated (Submonoid.closure ({(2 : ℤ), 3} : Set ℤ)) ∧
      ¬ Submonoid.PrimeOrUnit (Submonoid.closure ({(2 : ℤ), 3} : Set ℤ)) ∧
      UniqueFactorizationMonoid (Localization (Submonoid.closure ({(2 : ℤ), 3} : Set ℤ))) ∧
      UniqueFactorizationMonoid ℤ := by
  have hset : ∀ q ∈ ({(2 : ℤ), 3} : Set ℤ), Prime q := by
    rintro q (rfl | rfl)
    · exact Int.prime_two
    · exact Int.prime_three
  have hfin : ∀ q ∈ ({2, 3} : Finset ℤ), Prime q := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq3
    · exact Int.prime_two
    · rw [Finset.mem_singleton.mp hq3]
      exact Int.prime_three
  have hnot_assoc : ¬ Associated (2 : ℤ) 3 := by
    rintro ⟨u, hu⟩
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num at hu
  let Sset : Submonoid ℤ := Submonoid.closure ({(2 : ℤ), 3} : Set ℤ)
  let Sfin : Submonoid ℤ := Submonoid.closure (({2, 3} : Finset ℤ) : Set ℤ)
  have hloc_set : UniqueFactorizationMonoid (Localization Sset) :=
    UniqueFactorizationMonoid.of_isLocalization Sset (Localization Sset)
  have hloc_fin : UniqueFactorizationMonoid (Localization Sfin) :=
    UniqueFactorizationMonoid.of_isLocalization Sfin (Localization Sfin)
  exact ⟨hset, hfin, hnot_assoc, Int.primeGenerated_closure_two_three,
    Int.not_primeOrUnit_closure_two_three, hloc_set,
    nagata_theorem_of_finite_prime_generators {2, 3} hfin hloc_fin⟩

end UniqueFactorizationMonoid

end Papers.arxiv_2604_05238
