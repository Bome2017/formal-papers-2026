/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Amartya Goswami, "A
   Mayer-Vietoris calculus for regular denominators", arXiv:2608.21102,
   https://arxiv.org/abs/2608.21102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21102.MayerVietoris
public import Mathlib.Order.Antichain
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs

import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Regular Denominators, Associated Primes, and Antichains in Noetherian Rings

This module formalizes the associated-prime, denominator-equivalence, antichain-bijection, and
intersection-bound theory of Section 3 (`sec:noeth`) of Caviglia and Goswami, *A Mayer-Vietoris
calculus for regular denominators* (`arXiv:2608.21102`), under standard Lean axioms. (The local
finite-length alternating sum formula of Proposition 3.12 is in
`Papers.arxiv_2608_21102.LocalLength`.)

## Main declarations

* `Papers.arxiv_2608_21102.zeroDivisors_eq_biUnion_associatedPrimes`,
  `Papers.arxiv_2608_21102.regular_eq_compl_biUnion_associatedPrimes`: characterization of zero
  divisors and regular elements on a finite module over a Noetherian ring (`thmcharzerodiv`).
* `Papers.arxiv_2608_21102.maxAssociatedPrimes`,
  `Papers.arxiv_2608_21102.maxAssociatedPrimesSpec`: maximal associated primes `MaxAss_A(A/I)`.
* `Papers.arxiv_2608_21102.regDenomSet_eq_compl_biUnion_associatedPrimes`,
  `Papers.arxiv_2608_21102.regDenomSet_eq_compl_biUnion_maxAssociatedPrimes`: description of
  `S_I` via associated primes and maximal associated primes (`corollcharS_INoeth`).
* `Papers.arxiv_2608_21102.DenomEquiv`,
  `Papers.arxiv_2608_21102.properIdealDenomSetoid`: denominator equivalence on ideals.
* `Papers.arxiv_2608_21102.canonRadicalIdeal`,
  `Papers.arxiv_2608_21102.denomEquivClassEquivAntichain`,
  `Papers.arxiv_2608_21102.eq_iInf_maxAssociatedPrimes_of_isRadical_of_denomEquiv`,
  `Papers.arxiv_2608_21102.existsUnique_isRadical_denomEquiv`: bijection between denominator
  equivalence classes of proper ideals and finite nonempty antichains in `PrimeSpectrum A`, together
  with uniqueness of the radical representative in each denominator-equivalence class
  (`propdeneqantich`).
* `Papers.arxiv_2608_21102.regDenomSet_eq_regDenomSet_iInf_maxAssociatedPrimes`: reduction of
  `S_I` to the canonical radical representative (`corollradical`).
* `Papers.arxiv_2608_21102.radical_le_iInf_maxAssociatedPrimes`,
  `Papers.arxiv_2608_21102.radical_eq_iInf_maxAssociatedPrimes_iff`: comparison with the
  ordinary radical and criterion for absence of embedded primes (`rem:den-radical`).
* `Papers.arxiv_2608_21102.associatedPrimes_inf_subset`,
  `Papers.arxiv_2608_21102.sdiff_associatedPrimes_sup_subset_associatedPrimes_inf`: bounds for
  `Ass_A(A/(I ⊓ J))` via the Mayer–Vietoris short exact sequence (`propass`).

## Source correspondence

* Section 3, Theorem 3.1 (`thmcharzerodiv`): `zeroDivisors_eq_biUnion_associatedPrimes`,
  `regular_eq_compl_biUnion_associatedPrimes`.
* Section 3, Corollary 3.3 (`corollcharS_INoeth`): `regDenomSet_eq_compl_biUnion_associatedPrimes`,
  `regDenomSet_eq_compl_biUnion_maxAssociatedPrimes`.
* Section 3, Definition (denominator equivalence): `DenomEquiv`, `denomEquiv_equivalence`,
  `properIdealDenomSetoid`.
* Section 3, Proposition 3.5 (`propdeneqantich`): `canonRadicalIdeal`,
  `denomEquivClassEquivAntichain`, `eq_iInf_maxAssociatedPrimes_of_isRadical_of_denomEquiv`,
  `existsUnique_isRadical_denomEquiv`.
* Section 3, Corollary 3.7 (`corollradical`): `regDenomSet_eq_regDenomSet_iInf_maxAssociatedPrimes`.
* Section 3, Remark 3.9 (`rem:den-radical`): `radical_le_iInf_maxAssociatedPrimes`,
  `radical_eq_iInf_maxAssociatedPrimes_iff`.
* Section 3, Proposition 3.10 (`propass`): `associatedPrimes_inf_subset`,
  `sdiff_associatedPrimes_sup_subset_associatedPrimes_inf`.
-/

namespace Papers.arxiv_2608_21102

section AssociatedPrimesAndAntichains

public section

section ImplicitRing

variable {A : Type*} [CommRing A]

/-- Over a Noetherian ring `A`, the set of zero divisors on a finite `A`-module `M` is the union
of its associated primes. -/
theorem zeroDivisors_eq_biUnion_associatedPrimes [IsNoetherianRing A]
    (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    {a : A | ∃ m : M, m ≠ 0 ∧ a • m = 0} = ⋃ P ∈ associatedPrimes A M, (P : Set A) := by
  have _ : (associatedPrimes A M).Finite := associatedPrimes.finite A M
  exact (biUnion_associatedPrimes_eq_zero_divisors A M).symm

/-- Over a Noetherian ring `A`, the set of regular elements on a finite `A`-module `M` is the
complement of the union of its associated primes. -/
theorem regular_eq_compl_biUnion_associatedPrimes [IsNoetherianRing A]
    (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    {a : A | IsSMulRegular M a} = (⋃ P ∈ associatedPrimes A M, (P : Set A))ᶜ := by
  have _ : (associatedPrimes A M).Finite := associatedPrimes.finite A M
  rw [biUnion_associatedPrimes_eq_compl_regular A M, compl_compl]

/-- The set `MaxAss_A(A ⧸ I)` of maximal elements (with respect to inclusion) of
`associatedPrimes A (A ⧸ I)`. -/
def maxAssociatedPrimes (I : Ideal A) : Set (Ideal A) :=
  {P | Maximal (· ∈ associatedPrimes A (A ⧸ I)) P}

theorem maxAssociatedPrimes_def (I : Ideal A) :
    maxAssociatedPrimes I = {P | Maximal (· ∈ associatedPrimes A (A ⧸ I)) P} :=
  (rfl)

@[simp]
theorem mem_maxAssociatedPrimes_iff (I P : Ideal A) :
    P ∈ maxAssociatedPrimes I ↔ Maximal (· ∈ associatedPrimes A (A ⧸ I)) P :=
  (Iff.rfl)

/-- Every maximal associated prime of `A ⧸ I` is an associated prime of `A ⧸ I`. -/
theorem maxAssociatedPrimes_subset_associatedPrimes (I : Ideal A) :
    maxAssociatedPrimes I ⊆ associatedPrimes A (A ⧸ I) :=
  fun _ hP ↦ hP.prop

/-- Every maximal associated prime of `A ⧸ I` is prime. -/
theorem isPrime_of_mem_maxAssociatedPrimes {I P : Ideal A} (hP : P ∈ maxAssociatedPrimes I) :
    P.IsPrime :=
  hP.prop.isPrime

/-- Over a Noetherian ring `A`, `maxAssociatedPrimes I` is finite. -/
theorem finite_maxAssociatedPrimes [IsNoetherianRing A] (I : Ideal A) :
    (maxAssociatedPrimes I).Finite := by
  have _ : Module.Finite A (A ⧸ I) :=
    Module.Finite.of_surjective (Submodule.mkQ I) (Submodule.mkQ_surjective I)
  exact (associatedPrimes.finite A (A ⧸ I)).subset (maxAssociatedPrimes_subset_associatedPrimes I)

/-- Over a Noetherian ring `A`, every associated prime of `A ⧸ I` is contained in a maximal
associated prime of `A ⧸ I`. -/
theorem exists_le_mem_maxAssociatedPrimes [IsNoetherianRing A] {I P : Ideal A}
    (hP : P ∈ associatedPrimes A (A ⧸ I)) :
    ∃ Q ∈ maxAssociatedPrimes I, P ≤ Q := by
  obtain ⟨Q, ⟨hPQ, hQ⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr ‹IsNoetherianRing A›
    {Q : Ideal A | P ≤ Q ∧ Q ∈ associatedPrimes A (A ⧸ I)} ⟨P, le_rfl, hP⟩
  refine ⟨Q, ⟨hQ, fun R hR hQR ↦ ?_⟩, hPQ⟩
  rcases eq_or_lt_of_le hQR with rfl | hlt
  · exact le_rfl
  · exact False.elim (hmax R ⟨hPQ.trans hQR, hR⟩ hlt)

/-- For a proper ideal `I` in a Noetherian ring `A`, `maxAssociatedPrimes I` is nonempty. -/
theorem nonempty_maxAssociatedPrimes [IsNoetherianRing A] {I : Ideal A} (hI : I ≠ ⊤) :
    (maxAssociatedPrimes I).Nonempty := by
  have _ : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  obtain ⟨P, hP⟩ := associatedPrimes.nonempty A (A ⧸ I)
  obtain ⟨Q, hQ, _⟩ := exists_le_mem_maxAssociatedPrimes hP
  exact ⟨Q, hQ⟩

/-- `maxAssociatedPrimes I` is an antichain under inclusion. -/
theorem isAntichain_maxAssociatedPrimes (I : Ideal A) :
    IsAntichain (· ≤ ·) (maxAssociatedPrimes I) :=
  setOfPred_maximal_antichain (· ∈ associatedPrimes A (A ⧸ I))

/-- Over a Noetherian ring `A`, the union of `maxAssociatedPrimes I` equals the union of
`associatedPrimes A (A ⧸ I)`. -/
theorem biUnion_maxAssociatedPrimes_eq_biUnion_associatedPrimes [IsNoetherianRing A]
    (I : Ideal A) :
    (⋃ P ∈ maxAssociatedPrimes I, (P : Set A)) =
      ⋃ P ∈ associatedPrimes A (A ⧸ I), (P : Set A) := by
  refine subset_antisymm ?_ ?_
  · exact Set.iUnion₂_subset fun P hP ↦
      Set.subset_biUnion_of_mem (maxAssociatedPrimes_subset_associatedPrimes I hP)
  · refine Set.iUnion₂_subset fun P hP ↦ ?_
    obtain ⟨Q, hQ, hPQ⟩ := exists_le_mem_maxAssociatedPrimes hP
    exact Set.Subset.trans hPQ (Set.subset_biUnion_of_mem hQ)

@[simp]
theorem maxAssociatedPrimes_top : maxAssociatedPrimes (⊤ : Ideal A) = ∅ := by
  ext P
  simp only [mem_maxAssociatedPrimes_iff, Set.mem_empty_iff_false, iff_false]
  intro hP
  have hmem := hP.prop
  rw [associatedPrimes.eq_empty_of_subsingleton] at hmem
  exact Set.notMem_empty P hmem

/-- The maximal associated primes of `A ⧸ I` viewed as a subset of `PrimeSpectrum A`. -/
def maxAssociatedPrimesSpec (I : Ideal A) : Set (PrimeSpectrum A) :=
  {p | Maximal (· ∈ associatedPrimes A (A ⧸ I)) p.asIdeal}

theorem maxAssociatedPrimesSpec_def (I : Ideal A) :
    maxAssociatedPrimesSpec I = {p | Maximal (· ∈ associatedPrimes A (A ⧸ I)) p.asIdeal} :=
  (rfl)

@[simp]
theorem mem_maxAssociatedPrimesSpec_iff (I : Ideal A) (p : PrimeSpectrum A) :
    p ∈ maxAssociatedPrimesSpec I ↔ Maximal (· ∈ associatedPrimes A (A ⧸ I)) p.asIdeal :=
  (Iff.rfl)

theorem mem_maxAssociatedPrimesSpec_iff_asIdeal_mem (I : Ideal A) (p : PrimeSpectrum A) :
    p ∈ maxAssociatedPrimesSpec I ↔ p.asIdeal ∈ maxAssociatedPrimes I :=
  (Iff.rfl)

/-- Image of `maxAssociatedPrimesSpec I` under `PrimeSpectrum.asIdeal` is `maxAssociatedPrimes I`.
-/
theorem image_asIdeal_maxAssociatedPrimesSpec (I : Ideal A) :
    PrimeSpectrum.asIdeal '' maxAssociatedPrimesSpec I = maxAssociatedPrimes I := by
  ext P
  refine ⟨?_, fun hP ↦ ⟨⟨P, isPrime_of_mem_maxAssociatedPrimes hP⟩, hP, rfl⟩⟩
  rintro ⟨p, hp, rfl⟩
  exact hp

/-- Over a Noetherian ring `A`, `maxAssociatedPrimesSpec I` is finite. -/
theorem finite_maxAssociatedPrimesSpec [IsNoetherianRing A] (I : Ideal A) :
    (maxAssociatedPrimesSpec I).Finite := by
  have hinj : Function.Injective (PrimeSpectrum.asIdeal (R := A)) :=
    fun p q h ↦ PrimeSpectrum.ext h
  exact (finite_maxAssociatedPrimes I).preimage hinj.injOn

/-- For a proper ideal `I` in a Noetherian ring `A`, `maxAssociatedPrimesSpec I` is nonempty. -/
theorem nonempty_maxAssociatedPrimesSpec [IsNoetherianRing A] {I : Ideal A} (hI : I ≠ ⊤) :
    (maxAssociatedPrimesSpec I).Nonempty := by
  obtain ⟨P, hP⟩ := nonempty_maxAssociatedPrimes hI
  exact ⟨⟨P, isPrime_of_mem_maxAssociatedPrimes hP⟩, hP⟩

/-- `maxAssociatedPrimesSpec I` is an antichain in `PrimeSpectrum A`. -/
theorem isAntichain_maxAssociatedPrimesSpec (I : Ideal A) :
    IsAntichain (· ≤ ·) (maxAssociatedPrimesSpec I) := by
  intro p hp q hq hpq hle
  exact hpq (PrimeSpectrum.ext ((isAntichain_maxAssociatedPrimes I).eq hp hq hle))

/-- In a Noetherian ring `A`, the regular denominator set `S_I` is the complement of the union of
the associated primes of `A ⧸ I`. -/
theorem regDenomSet_eq_compl_biUnion_associatedPrimes [IsNoetherianRing A] (I : Ideal A) :
    (regDenomSet I : Set A) = (⋃ P ∈ associatedPrimes A (A ⧸ I), (P : Set A))ᶜ := by
  have hreg : (regDenomSet I : Set A) = {a : A | IsSMulRegular (A ⧸ I) a} := by
    ext a
    exact mem_regDenomSet_iff_isSMulRegular I a
  rw [hreg, biUnion_associatedPrimes_eq_compl_regular A (A ⧸ I), compl_compl]

/-- In a Noetherian ring `A`, the regular denominator set `S_I` is the complement of the union of
the maximal associated primes of `A ⧸ I`. -/
theorem regDenomSet_eq_compl_biUnion_maxAssociatedPrimes [IsNoetherianRing A] (I : Ideal A) :
    (regDenomSet I : Set A) = (⋃ P ∈ maxAssociatedPrimes I, (P : Set A))ᶜ := by
  rw [biUnion_maxAssociatedPrimes_eq_biUnion_associatedPrimes,
    regDenomSet_eq_compl_biUnion_associatedPrimes]

/-- Two ideals `I` and `J` are *denominator equivalent* (`I ~ J`) if `S_I = S_J`. -/
def DenomEquiv (I J : Ideal A) : Prop :=
  regDenomSet I = regDenomSet J

theorem denomEquiv_def (I J : Ideal A) : DenomEquiv I J ↔ regDenomSet I = regDenomSet J :=
  (Iff.rfl)

@[simp]
theorem denomEquiv_iff (I J : Ideal A) : DenomEquiv I J ↔ regDenomSet I = regDenomSet J :=
  (Iff.rfl)

/-- The canonical radical ideal `I_𝒜 = ⋂_{P ∈ 𝒜} P` associated to a subset
`𝒜 ⊆ PrimeSpectrum A`. -/
def canonRadicalIdeal (𝒜 : Set (PrimeSpectrum A)) : Ideal A :=
  ⨅ P ∈ 𝒜, P.asIdeal

theorem canonRadicalIdeal_def (𝒜 : Set (PrimeSpectrum A)) :
    canonRadicalIdeal 𝒜 = ⨅ P ∈ 𝒜, P.asIdeal :=
  (rfl)

@[simp]
theorem mem_canonRadicalIdeal_iff (𝒜 : Set (PrimeSpectrum A)) (x : A) :
    x ∈ canonRadicalIdeal 𝒜 ↔ ∀ P ∈ 𝒜, x ∈ P.asIdeal := by
  simp only [canonRadicalIdeal_def, Ideal.mem_iInf]

/-- `canonRadicalIdeal 𝒜` is a radical ideal. -/
theorem canonRadicalIdeal_isRadical (𝒜 : Set (PrimeSpectrum A)) :
    (canonRadicalIdeal 𝒜).IsRadical := by
  intro x ⟨n, hn⟩
  rw [mem_canonRadicalIdeal_iff] at hn ⊢
  intro P hP
  exact P.isPrime.mem_of_pow_mem n (hn P hP)

/-- When `𝒜` is nonempty, `canonRadicalIdeal 𝒜` is a proper ideal. -/
theorem canonRadicalIdeal_ne_top {𝒜 : Set (PrimeSpectrum A)} (h𝒜 : 𝒜.Nonempty) :
    canonRadicalIdeal 𝒜 ≠ ⊤ := by
  obtain ⟨P, hP⟩ := h𝒜
  intro htop
  have hle : canonRadicalIdeal 𝒜 ≤ P.asIdeal := fun x hx ↦
    (mem_canonRadicalIdeal_iff 𝒜 x).mp hx P hP
  exact P.isPrime.ne_top (top_le_iff.mp (htop ▸ hle))

/-- The minimal primes of `canonRadicalIdeal 𝒜` for a finite antichain `𝒜 ⊆ PrimeSpectrum A` are
precisely the ideals in `𝒜`. -/
theorem minimalPrimes_canonRadicalIdeal {𝒜 : Set (PrimeSpectrum A)} (hfin : 𝒜.Finite)
    (hant : IsAntichain (· ≤ ·) 𝒜) :
    (canonRadicalIdeal 𝒜).minimalPrimes = PrimeSpectrum.asIdeal '' 𝒜 := by
  classical
  let s : Finset (PrimeSpectrum A) := hfin.toFinset
  have hinf : canonRadicalIdeal 𝒜 = s.inf PrimeSpectrum.asIdeal := by
    ext x
    rw [mem_canonRadicalIdeal_iff, Finset.inf_eq_iInf]
    simp only [Ideal.mem_iInf, s, Set.Finite.mem_toFinset]
  ext Q
  constructor
  · rintro ⟨⟨hQprime, hIQ⟩, hQmin⟩
    rw [hinf] at hIQ
    obtain ⟨p, hps, hpQ⟩ := hQprime.inf_le'.mp hIQ
    have hp𝒜 : p ∈ 𝒜 := hfin.mem_toFinset.mp hps
    have hIp : canonRadicalIdeal 𝒜 ≤ p.asIdeal := fun x hx ↦
      (mem_canonRadicalIdeal_iff 𝒜 x).mp hx p hp𝒜
    have hQp : Q ≤ p.asIdeal := hQmin ⟨p.isPrime, hIp⟩ hpQ
    exact ⟨p, hp𝒜, le_antisymm hpQ hQp⟩
  · rintro ⟨p, hp𝒜, rfl⟩
    have hIp : canonRadicalIdeal 𝒜 ≤ p.asIdeal := fun x hx ↦
      (mem_canonRadicalIdeal_iff 𝒜 x).mp hx p hp𝒜
    refine ⟨⟨p.isPrime, hIp⟩, fun Q ⟨hQprime, hIQ⟩ hQp ↦ ?_⟩
    rw [hinf] at hIQ
    obtain ⟨q, hqs, hqQ⟩ := hQprime.inf_le'.mp hIQ
    have hq𝒜 : q ∈ 𝒜 := hfin.mem_toFinset.mp hqs
    have hqp : q ≤ p := hqQ.trans hQp
    have heq : q = p := hant.eq hq𝒜 hp𝒜 hqp
    exact heq ▸ hqQ

/-- Over a Noetherian ring `A`, the associated primes of `A ⧸ canonRadicalIdeal 𝒜` for a finite
antichain `𝒜 ⊆ PrimeSpectrum A` are precisely the ideals in `𝒜`. -/
theorem associatedPrimes_canonRadicalIdeal [IsNoetherianRing A] {𝒜 : Set (PrimeSpectrum A)}
    (hfin : 𝒜.Finite) (hant : IsAntichain (· ≤ ·) 𝒜) :
    associatedPrimes A (A ⧸ canonRadicalIdeal 𝒜) = PrimeSpectrum.asIdeal '' 𝒜 := by
  classical
  have _ : Finite ↥𝒜 := hfin.to_subtype
  let _ : Fintype ↥𝒜 := Fintype.ofFinite ↥𝒜
  refine subset_antisymm ?_ ?_
  · let hle : ∀ p : ↥𝒜, canonRadicalIdeal 𝒜 ≤ p.1.asIdeal := fun p x hx ↦
      (mem_canonRadicalIdeal_iff 𝒜 x).mp hx p.1 p.2
    let φ : A ⧸ canonRadicalIdeal 𝒜 →ₗ[A] ((p : ↥𝒜) → A ⧸ p.1.asIdeal) :=
      LinearMap.pi fun p : ↥𝒜 ↦ Submodule.factor (hle p)
    have hφ : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        rw [Submodule.Quotient.mk_eq_zero, mem_canonRadicalIdeal_iff]
        intro p hp
        have hzp : (Submodule.factor (hle ⟨p, hp⟩)) (Submodule.mkQ _ x) = 0 :=
          congrFun hz ⟨p, hp⟩
        rwa [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzp
    intro Q hQ
    have hQpi := associatedPrimes.subset_of_injective hφ hQ
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hQpi
    obtain ⟨hQprime, x, hx⟩ := hQpi
    have hx_inf : Q = Finset.univ.inf fun p : ↥𝒜 ↦
        (⊥ : Submodule A (A ⧸ p.1.asIdeal)).colon {x p} := by
      ext r
      rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, Finset.inf_eq_iInf]
      simp only [Ideal.mem_iInf, Finset.mem_univ, forall_true_left, funext_iff, Pi.smul_apply,
        Pi.zero_apply, Submodule.mem_colon_singleton, Submodule.mem_bot]
    have hle_univ : Finset.univ.inf (fun p : ↥𝒜 ↦
        (⊥ : Submodule A (A ⧸ p.1.asIdeal)).colon {x p}) ≤ Q := hx_inf.ge
    obtain ⟨p, -, hpQ⟩ := hQprime.inf_le'.mp hle_univ
    have hQp : Q ≤ (⊥ : Submodule A (A ⧸ p.1.asIdeal)).colon {x p} := by
      rw [hx_inf]
      exact Finset.inf_le (Finset.mem_univ p)
    have hQ_eq : Q = (⊥ : Submodule A (A ⧸ p.1.asIdeal)).colon {x p} := le_antisymm hQp hpQ
    have hQp_ass : Q ∈ associatedPrimes A (A ⧸ p.1.asIdeal) := by
      rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
      exact ⟨hQprime, x p, hQ_eq⟩
    rw [associatedPrimes.eq_singleton_of_isPrimary p.1.isPrime.isPrimary,
      p.1.isPrime.radical, Set.mem_singleton_iff] at hQp_ass
    exact ⟨p.1, p.2, hQp_ass.symm⟩
  · rintro _ ⟨p, hp𝒜, rfl⟩
    let J : Ideal A := canonRadicalIdeal (𝒜 \ {p})
    have hnotle : ¬ J ≤ p.asIdeal := by
      intro hJp
      have hdiff : (𝒜 \ {p}).Finite := hfin.sdiff
      let s : Finset (PrimeSpectrum A) := hdiff.toFinset
      have hJs : s.inf PrimeSpectrum.asIdeal ≤ p.asIdeal := by
        refine le_trans (le_iInf₂ fun q hq ↦ ?_) hJp
        exact Finset.inf_le (f := PrimeSpectrum.asIdeal) (hdiff.mem_toFinset.mpr hq)
      obtain ⟨q, hqs, hqp⟩ := p.isPrime.inf_le'.mp hJs
      rw [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff] at hqs
      exact hqs.2 (hant.eq hqs.1 hp𝒜 hqp)
    obtain ⟨x, hxJ, hxp⟩ := Set.not_subset.mp hnotle
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
    refine ⟨p.isPrime, Ideal.Quotient.mk (canonRadicalIdeal 𝒜) x, le_antisymm ?_ ?_⟩
    · intro r hr
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      change (Submodule.Quotient.mk (r * x) : A ⧸ canonRadicalIdeal 𝒜) = 0
      rw [Submodule.Quotient.mk_eq_zero, mem_canonRadicalIdeal_iff]
      intro q hq𝒜
      by_cases hqp : q = p
      · subst hqp
        exact q.asIdeal.mul_mem_right x hr
      · have hxq : x ∈ q.asIdeal :=
          (mem_canonRadicalIdeal_iff (𝒜 \ {p}) x).mp hxJ q ⟨hq𝒜, hqp⟩
        exact q.asIdeal.mul_mem_left r hxq
    · intro r hr
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hr
      change (Submodule.Quotient.mk (r * x) : A ⧸ canonRadicalIdeal 𝒜) = 0 at hr
      rw [Submodule.Quotient.mk_eq_zero, mem_canonRadicalIdeal_iff] at hr
      exact (p.isPrime.mem_or_mem (hr p hp𝒜)).resolve_right hxp

/-- Over a Noetherian ring `A`, `maxAssociatedPrimes (canonRadicalIdeal 𝒜)` for a finite antichain
`𝒜 ⊆ PrimeSpectrum A` equals `PrimeSpectrum.asIdeal '' 𝒜`. -/
theorem maxAssociatedPrimes_canonRadicalIdeal [IsNoetherianRing A] {𝒜 : Set (PrimeSpectrum A)}
    (hfin : 𝒜.Finite) (hant : IsAntichain (· ≤ ·) 𝒜) :
    maxAssociatedPrimes (canonRadicalIdeal 𝒜) = PrimeSpectrum.asIdeal '' 𝒜 := by
  have hant' : IsAntichain (· ≤ ·) (PrimeSpectrum.asIdeal '' 𝒜) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq hle
    exact hpq (congrArg PrimeSpectrum.asIdeal (hant.eq hp hq hle))
  ext P
  rw [mem_maxAssociatedPrimes_iff]
  simp_rw [associatedPrimes_canonRadicalIdeal hfin hant]
  exact hant'.maximal_mem_iff

/-- Over a Noetherian ring `A`, `maxAssociatedPrimesSpec (canonRadicalIdeal 𝒜)` equals `𝒜` for
every finite antichain `𝒜 ⊆ PrimeSpectrum A`. -/
theorem maxAssociatedPrimesSpec_canonRadicalIdeal [IsNoetherianRing A]
    {𝒜 : Set (PrimeSpectrum A)} (hfin : 𝒜.Finite) (hant : IsAntichain (· ≤ ·) 𝒜) :
    maxAssociatedPrimesSpec (canonRadicalIdeal 𝒜) = 𝒜 := by
  ext p
  rw [mem_maxAssociatedPrimesSpec_iff_asIdeal_mem, maxAssociatedPrimes_canonRadicalIdeal hfin hant]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ PrimeSpectrum.ext hqp ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩

private theorem maxAssociatedPrimes_eq_of_denomEquiv [IsNoetherianRing A] {I J : Ideal A}
    (h : DenomEquiv I J) : maxAssociatedPrimes I = maxAssociatedPrimes J := by
  have hunion : (⋃ P ∈ maxAssociatedPrimes I, (P : Set A)) =
      ⋃ P ∈ maxAssociatedPrimes J, (P : Set A) := by
    have hS : (regDenomSet I : Set A) = regDenomSet J := congrArg SetLike.coe h
    rw [regDenomSet_eq_compl_biUnion_maxAssociatedPrimes I,
      regDenomSet_eq_compl_biUnion_maxAssociatedPrimes J] at hS
    exact compl_inj_iff.mp hS
  have hsub : ∀ I₁ I₂ : Ideal A,
      (⋃ P ∈ maxAssociatedPrimes I₁, (P : Set A)) =
        (⋃ P ∈ maxAssociatedPrimes I₂, (P : Set A)) →
      maxAssociatedPrimes I₁ ⊆ maxAssociatedPrimes I₂ := by
    intro I₁ I₂ heq P hP
    have hPin : (P : Set A) ⊆ ⋃ Q ∈ maxAssociatedPrimes I₂, (Q : Set A) := by
      rw [← heq]
      exact Set.subset_biUnion_of_mem hP
    obtain ⟨Q, hQ, hPQ⟩ :=
      (Ideal.subset_union_prime_finite (finite_maxAssociatedPrimes I₂) P P
        (fun R hR _ _ ↦ isPrime_of_mem_maxAssociatedPrimes hR)).mp hPin
    have hQin : (Q : Set A) ⊆ ⋃ R ∈ maxAssociatedPrimes I₁, (R : Set A) := by
      rw [heq]
      exact Set.subset_biUnion_of_mem hQ
    obtain ⟨R, hR, hQR⟩ :=
      (Ideal.subset_union_prime_finite (finite_maxAssociatedPrimes I₁) Q Q
        (fun S hS _ _ ↦ isPrime_of_mem_maxAssociatedPrimes hS)).mp hQin
    have hPR : P = R := (isAntichain_maxAssociatedPrimes I₁).eq hP hR (hPQ.trans hQR)
    have hPQ' : P = Q := le_antisymm hPQ (hPR ▸ hQR)
    exact hPQ' ▸ hQ
  exact subset_antisymm (hsub I J hunion) (hsub J I hunion.symm)

/-- For every ideal `I` in a Noetherian ring `A`, `S_I` coincides with the regular denominator set
of the intersection `⋂_{P ∈ MaxAss_A(A/I)} P`. -/
theorem regDenomSet_eq_regDenomSet_iInf_maxAssociatedPrimes [IsNoetherianRing A]
    (I : Ideal A) :
    regDenomSet I = regDenomSet (⨅ P ∈ maxAssociatedPrimes I, P) := by
  have heq : ⨅ P ∈ maxAssociatedPrimes I, P = canonRadicalIdeal (maxAssociatedPrimesSpec I) := by
    ext x
    simp only [Ideal.mem_iInf, mem_canonRadicalIdeal_iff,
      mem_maxAssociatedPrimesSpec_iff_asIdeal_mem]
    exact ⟨fun hx p hp ↦ hx p.asIdeal hp,
      fun hx P hP ↦ hx ⟨P, isPrime_of_mem_maxAssociatedPrimes hP⟩ hP⟩
  rw [heq]
  ext a
  change a ∈ (regDenomSet I : Set A) ↔
    a ∈ (regDenomSet (canonRadicalIdeal (maxAssociatedPrimesSpec I)) : Set A)
  rw [regDenomSet_eq_compl_biUnion_maxAssociatedPrimes,
    regDenomSet_eq_compl_biUnion_maxAssociatedPrimes,
    maxAssociatedPrimes_canonRadicalIdeal (finite_maxAssociatedPrimesSpec I)
      (isAntichain_maxAssociatedPrimesSpec I),
    image_asIdeal_maxAssociatedPrimesSpec I]

/-- In a Noetherian ring `A`, any radical ideal `R` denominator-equivalent to `I` equals
`⋂_{P ∈ MaxAss_A(A/I)} P`. -/
theorem eq_iInf_maxAssociatedPrimes_of_isRadical_of_denomEquiv [IsNoetherianRing A]
    {I R : Ideal A} (hR : R.IsRadical) (h : DenomEquiv I R) :
    R = ⨅ P ∈ maxAssociatedPrimes I, P := by
  have _ : Module.Finite A (A ⧸ R) :=
    Module.Finite.of_surjective (Submodule.mkQ R) (Submodule.mkQ_surjective R)
  let 𝒜 : Set (PrimeSpectrum A) := {p | p.asIdeal ∈ R.minimalPrimes}
  have hmin_sub : R.minimalPrimes ⊆ associatedPrimes A (A ⧸ R) := by
    have hsub :=
      Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A (A ⧸ R)
    rwa [Ideal.annihilator_quotient] at hsub
  have hfin : 𝒜.Finite := by
    have hinj : Function.Injective (PrimeSpectrum.asIdeal (R := A)) :=
      fun p q hpq ↦ PrimeSpectrum.ext hpq
    exact ((associatedPrimes.finite A (A ⧸ R)).subset hmin_sub).preimage hinj.injOn
  have hant : IsAntichain (· ≤ ·) 𝒜 := by
    intro p hp q hq hpq hle
    exact hpq (PrimeSpectrum.ext (le_antisymm hle (hq.2 hp.1 hle)))
  have hR_eq : R = canonRadicalIdeal 𝒜 := by
    rw [← hR.radical, ← Ideal.sInf_minimalPrimes]
    ext x
    simp only [Ideal.mem_sInf, mem_canonRadicalIdeal_iff, 𝒜]
    exact ⟨fun hx p hp ↦ hx hp, fun hx P hP ↦ hx ⟨P, hP.isPrime⟩ hP⟩
  have hmaxR : maxAssociatedPrimes R = PrimeSpectrum.asIdeal '' 𝒜 := by
    rw [hR_eq, maxAssociatedPrimes_canonRadicalIdeal hfin hant]
  rw [maxAssociatedPrimes_eq_of_denomEquiv h, hmaxR]
  ext x
  rw [hR_eq, mem_canonRadicalIdeal_iff]
  simp only [Ideal.mem_iInf, Set.mem_image]
  exact ⟨fun hx P ⟨p, hp, hpP⟩ ↦ hpP ▸ hx p hp, fun hx p hp ↦ hx p.asIdeal ⟨p, hp, rfl⟩⟩

/-- In a Noetherian ring `A`, every denominator-equivalence class contains a unique radical ideal,
namely `⋂_{P ∈ MaxAss_A(A/I)} P`. -/
theorem existsUnique_isRadical_denomEquiv [IsNoetherianRing A] (I : Ideal A) :
    ∃! R : Ideal A, R.IsRadical ∧ DenomEquiv I R := by
  refine ⟨⨅ P ∈ maxAssociatedPrimes I, P, ⟨?_, ?_⟩, fun R ⟨hR, hIR⟩ ↦
    eq_iInf_maxAssociatedPrimes_of_isRadical_of_denomEquiv hR hIR⟩
  · have heq : (⨅ P ∈ maxAssociatedPrimes I, P) =
        canonRadicalIdeal (maxAssociatedPrimesSpec I) := by
      ext x
      simp only [Ideal.mem_iInf, mem_canonRadicalIdeal_iff,
        mem_maxAssociatedPrimesSpec_iff_asIdeal_mem]
      exact ⟨fun hx p hp ↦ hx p.asIdeal hp,
        fun hx P hP ↦ hx ⟨P, isPrime_of_mem_maxAssociatedPrimes hP⟩ hP⟩
    rw [heq]
    exact canonRadicalIdeal_isRadical (maxAssociatedPrimesSpec I)
  · exact regDenomSet_eq_regDenomSet_iInf_maxAssociatedPrimes I

/-- For any ideal `I` in a commutative ring `A`, the radical `√I` is contained in the intersection
of the maximal associated primes of `A ⧸ I`. -/
theorem radical_le_iInf_maxAssociatedPrimes (I : Ideal A) :
    I.radical ≤ ⨅ P ∈ maxAssociatedPrimes I, P := by
  refine le_iInf₂ fun P hP ↦ ?_
  have hP' := maxAssociatedPrimes_subset_associatedPrimes I hP
  have hIP : I ≤ P := by
    rw [← Ideal.annihilator_quotient (I := I), ← Submodule.annihilator_top]
    exact hP'.annihilator_le
  exact hP'.isPrime.radical_le_iff.mpr hIP

/-- In a Noetherian ring `A`, the radical `√I` equals `⋂_{P ∈ MaxAss_A(A/I)} P` if and only if
`A ⧸ I` has no embedded primes (`associatedPrimes A (A ⧸ I) ⊆ I.minimalPrimes`). -/
theorem radical_eq_iInf_maxAssociatedPrimes_iff [IsNoetherianRing A] (I : Ideal A) :
    I.radical = (⨅ P ∈ maxAssociatedPrimes I, P) ↔
      associatedPrimes A (A ⧸ I) ⊆ I.minimalPrimes := by
  classical
  have _ : Module.Finite A (A ⧸ I) :=
    Module.Finite.of_surjective (Submodule.mkQ I) (Submodule.mkQ_surjective I)
  constructor
  · intro heq Q hQ
    have hIQ : I ≤ Q := by
      rw [← Ideal.annihilator_quotient (I := I), ← Submodule.annihilator_top]
      exact hQ.annihilator_le
    refine ⟨⟨hQ.isPrime, hIQ⟩, fun Q' ⟨hQ'prime, hIQ'⟩ hQ'Q ↦ ?_⟩
    obtain ⟨M, hM, hMQ'⟩ := Ideal.exists_minimalPrimes_le hIQ'
    have hMass : M ∈ associatedPrimes A (A ⧸ I) := by
      have hsub :=
        Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A (A ⧸ I)
      rw [Ideal.annihilator_quotient] at hsub
      exact hsub hM
    have hIM_rad : I.radical ≤ M := hM.isPrime.radical_le_iff.mpr hM.le
    rw [heq] at hIM_rad
    have hfin := finite_maxAssociatedPrimes I
    let s : Finset (Ideal A) := hfin.toFinset
    have hsM : s.inf id ≤ M := by
      refine le_trans (le_iInf₂ fun P hP ↦ ?_) hIM_rad
      exact Finset.inf_le (f := id) (hfin.mem_toFinset.mpr hP)
    obtain ⟨R, hRs, hRM⟩ := hM.isPrime.inf_le'.mp hsM
    have hRmax : R ∈ maxAssociatedPrimes I := hfin.mem_toFinset.mp hRs
    have hRQ : R ≤ Q := hRM.trans (hMQ'.trans hQ'Q)
    have hQR : Q ≤ R := hRmax.2 hQ hRQ
    exact hQR.trans (hRM.trans hMQ')
  · intro hsub
    refine le_antisymm (radical_le_iInf_maxAssociatedPrimes I) ?_
    rw [← Ideal.sInf_minimalPrimes]
    refine le_sInf fun P hP ↦ ?_
    have hPass : P ∈ associatedPrimes A (A ⧸ I) := by
      have hmin :=
        Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A (A ⧸ I)
      rw [Ideal.annihilator_quotient] at hmin
      exact hmin hP
    obtain ⟨Q, hQmax, hPQ⟩ := exists_le_mem_maxAssociatedPrimes hPass
    have hQmin : Q ∈ I.minimalPrimes := hsub (maxAssociatedPrimes_subset_associatedPrimes I hQmax)
    have hQP : Q ≤ P := hQmin.2 ⟨hP.isPrime, hP.le⟩ hPQ
    exact (iInf₂_le Q hQmax).trans hQP

/-- Upper bound on the associated primes of an intersection:
`Ass_A(A ⧸ (I ⊓ J)) ⊆ Ass_A(A ⧸ I) ∪ Ass_A(A ⧸ J)`. -/
theorem associatedPrimes_inf_subset (I J : Ideal A) :
    associatedPrimes A (A ⧸ (I ⊓ J)) ⊆ associatedPrimes A (A ⧸ I) ∪ associatedPrimes A (A ⧸ J) := by
  rw [← associatedPrimes.prod A (A ⧸ I) (A ⧸ J)]
  exact associatedPrimes.subset_of_injective (mvIncl_injective I J)

/-- Lower bound on the associated primes of an intersection:
`(Ass_A(A ⧸ I) ∪ Ass_A(A ⧸ J)) \ Ass_A(A ⧸ (I ⊔ J)) ⊆ Ass_A(A ⧸ (I ⊓ J))`. -/
theorem sdiff_associatedPrimes_sup_subset_associatedPrimes_inf (I J : Ideal A) :
    (associatedPrimes A (A ⧸ I) ∪ associatedPrimes A (A ⧸ J)) \
      associatedPrimes A (A ⧸ (I ⊔ J)) ⊆ associatedPrimes A (A ⧸ (I ⊓ J)) := by
  rw [← associatedPrimes.prod A (A ⧸ I) (A ⧸ J)]
  rintro P ⟨hP, hPn⟩
  exact (associatedPrimes.subset_union_of_exact (mvIncl_injective I J)
    (exact_mvIncl_mvProj I J) hP).resolve_right hPn

end ImplicitRing

section ExplicitRing

variable (A : Type*) [CommRing A]

/-- Denominator equivalence is an equivalence relation on ideals of `A`. -/
theorem denomEquiv_equivalence : Equivalence (DenomEquiv (A := A)) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The `Setoid` of denominator equivalence on proper ideals `{I : Ideal A // I ≠ ⊤}`. -/
def properIdealDenomSetoid : Setoid {I : Ideal A // I ≠ ⊤} where
  r I J := DenomEquiv I.1 J.1
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Over a Noetherian ring `A`, the assignment `[I] ↦ MaxAss_A(A ⧸ I)` gives a bijection between
denominator-equivalence classes of proper ideals of `A` and finite nonempty antichains in
`PrimeSpectrum A`, with inverse `𝒜 ↦ [⋂_{P ∈ 𝒜} P]`. -/
noncomputable def denomEquivClassEquivAntichain [IsNoetherianRing A] :
    Quotient (properIdealDenomSetoid A) ≃
      {𝒜 : Set (PrimeSpectrum A) // 𝒜.Finite ∧ 𝒜.Nonempty ∧ IsAntichain (· ≤ ·) 𝒜} where
  toFun :=
    Quotient.lift
      (fun I ↦ ⟨maxAssociatedPrimesSpec I.1, finite_maxAssociatedPrimesSpec I.1,
        nonempty_maxAssociatedPrimesSpec I.2, isAntichain_maxAssociatedPrimesSpec I.1⟩)
      fun I J h ↦ by
        ext p
        change p ∈ maxAssociatedPrimesSpec I.1 ↔ p ∈ maxAssociatedPrimesSpec J.1
        rw [mem_maxAssociatedPrimesSpec_iff_asIdeal_mem,
          mem_maxAssociatedPrimesSpec_iff_asIdeal_mem,
          maxAssociatedPrimes_eq_of_denomEquiv h]
  invFun 𝒜 :=
    Quotient.mk (properIdealDenomSetoid A)
      ⟨canonRadicalIdeal 𝒜.1, canonRadicalIdeal_ne_top 𝒜.2.2.1⟩
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h I =>
      refine Quotient.sound ?_
      change DenomEquiv (canonRadicalIdeal (maxAssociatedPrimesSpec I.1)) I.1
      rw [denomEquiv_iff]
      ext a
      change a ∈ (regDenomSet (canonRadicalIdeal (maxAssociatedPrimesSpec I.1)) : Set A) ↔
        a ∈ (regDenomSet I.1 : Set A)
      rw [regDenomSet_eq_compl_biUnion_maxAssociatedPrimes,
        regDenomSet_eq_compl_biUnion_maxAssociatedPrimes,
        maxAssociatedPrimes_canonRadicalIdeal (finite_maxAssociatedPrimesSpec I.1)
          (isAntichain_maxAssociatedPrimesSpec I.1),
        image_asIdeal_maxAssociatedPrimesSpec I.1]
  right_inv 𝒜 := by
    ext p
    change p ∈ maxAssociatedPrimesSpec (canonRadicalIdeal 𝒜.1) ↔ p ∈ 𝒜.1
    rw [maxAssociatedPrimesSpec_canonRadicalIdeal 𝒜.2.1 𝒜.2.2.2]

@[simp]
theorem denomEquivClassEquivAntichain_apply [IsNoetherianRing A]
    (I : {I : Ideal A // I ≠ ⊤}) :
    (denomEquivClassEquivAntichain A (Quotient.mk (properIdealDenomSetoid A) I) :
      Set (PrimeSpectrum A)) = maxAssociatedPrimesSpec I.1 :=
  (rfl)

@[simp]
theorem denomEquivClassEquivAntichain_symm_apply [IsNoetherianRing A]
    (𝒜 : {𝒜 : Set (PrimeSpectrum A) // 𝒜.Finite ∧ 𝒜.Nonempty ∧ IsAntichain (· ≤ ·) 𝒜}) :
    (denomEquivClassEquivAntichain A).symm 𝒜 =
      Quotient.mk (properIdealDenomSetoid A)
        ⟨canonRadicalIdeal 𝒜.1, canonRadicalIdeal_ne_top 𝒜.2.2.1⟩ :=
  (rfl)

end ExplicitRing

@[simp]
theorem properIdealDenomSetoid_iff {A : Type*} [CommRing A] (I J : {I : Ideal A // I ≠ ⊤}) :
    (properIdealDenomSetoid A).r I J ↔ DenomEquiv I.1 J.1 :=
  (Iff.rfl)

end

end AssociatedPrimesAndAntichains

end Papers.arxiv_2608_21102
