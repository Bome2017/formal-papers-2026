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

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Papers.arxiv_2608_21102.Noetherian

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Coordinate-Axes and Denominator-Equivalence Examples in Noetherian Rings

This module formalizes the coordinate-axes, denominator-equivalence, and associated-prime
intersection-bound examples in `k[x, y]` (`MvPolynomial (Fin 2) k` over a field `k`) from Section 3
(`sec:noeth`, Examples 3.4, 3.6, and 3.11) of Elena Caviglia and Amartya Goswami, *A
Mayer-Vietoris calculus for regular denominators* (`arXiv:2608.21102`,
`paper.tex`, lines 348–402 and 463–466), under standard Lean axioms.
(The embedded-prime examples 3.2 and 3.8 are in `EmbeddedPrimeExamples`.)

## Main declarations

* Regular denominators for `(x * y)` via prime membership: `prodAxesEx_associatedPrimes`,
  `prodAxesEx_maxAssociatedPrimes`, `prodAxesEx_regDenomSet_eq`, `prodAxesEx_mem_regDenomSet_iff`,
  `prodAxesEx_X0_add_X1_mem_regDenomSet`, `prodAxesEx_X0_notMem_regDenomSet`,
  `prodAxesEx_X1_notMem_regDenomSet`, `prodAxesEx_X0_mul_X1_notMem_regDenomSet`.
* Denominator equivalence of `(x * y)` and `(x^2 * y^3)`: `prodAxesEx_ne_top`,
  `nonreducedEx_ne_top`, `nonreducedEx_inf_eq`, `nonreducedEx_associatedPrimes`,
  `nonreducedEx_maxAssociatedPrimes`, `nonreducedEx_maxAssociatedPrimes_eq`,
  `nonreducedEx_denomEquivClass_eq`, `nonreducedEx_denomEquiv`,
  `nonreducedEx_isReduced_quotient_left`, `nonreducedEx_mk_xy_ne_zero`,
  `nonreducedEx_mk_xy_pow_three_eq_zero`, `nonreducedEx_not_isReduced_quotient_right`,
  `nonreducedEx_iInf_maxAssociatedPrimes`, `nonreducedEx_iInf_maxAssociatedPrimes_eq`.
* Tightness of associated-prime intersection bounds for `(x)` and `(y)`:
  `coordAxes_associatedPrimes_left`, `coordAxes_associatedPrimes_right`,
  `coordAxes_associatedPrimes_sup`, `coordAxes_associatedPrimes_inf`,
  `coordAxes_sdiff_associatedPrimes_sup_eq_inf`, `coordAxes_associatedPrimes_inf_eq_union`.

## Source correspondence

* Section 3, Example 3.4 (lines 348–358): `prodAxesEx_associatedPrimes`,
  `prodAxesEx_maxAssociatedPrimes`, `prodAxesEx_regDenomSet_eq`,
  `prodAxesEx_mem_regDenomSet_iff`, `prodAxesEx_X0_add_X1_mem_regDenomSet`,
  `prodAxesEx_X0_notMem_regDenomSet`, `prodAxesEx_X1_notMem_regDenomSet`,
  `prodAxesEx_X0_mul_X1_notMem_regDenomSet`.
* Section 3, Example 3.6 (lines 392–402): `prodAxesEx_ne_top`, `nonreducedEx_ne_top`,
  `nonreducedEx_inf_eq`, `nonreducedEx_associatedPrimes`, `nonreducedEx_maxAssociatedPrimes`,
  `nonreducedEx_maxAssociatedPrimes_eq`, `nonreducedEx_denomEquivClass_eq`,
  `nonreducedEx_denomEquiv`, `nonreducedEx_isReduced_quotient_left`, `nonreducedEx_mk_xy_ne_zero`,
  `nonreducedEx_mk_xy_pow_three_eq_zero`, `nonreducedEx_not_isReduced_quotient_right`,
  `nonreducedEx_iInf_maxAssociatedPrimes`, `nonreducedEx_iInf_maxAssociatedPrimes_eq`.
* Section 3, Example 3.11 (lines 463–466): `coordAxes_associatedPrimes_left`,
  `coordAxes_associatedPrimes_right`, `coordAxes_associatedPrimes_sup`,
  `coordAxes_associatedPrimes_inf`, `coordAxes_sdiff_associatedPrimes_sup_eq_inf`,
  `coordAxes_associatedPrimes_inf_eq_union`.
-/

namespace Papers.arxiv_2608_21102

open MvPolynomial

section Helpers

private lemma mem_span_singleton_monomial_iff {σ R : Type*} [CommRing R]
    (e : σ →₀ ℕ) (f : MvPolynomial σ R) :
    f ∈ Ideal.span {monomial e (1 : R)} ↔ ∀ m ∈ f.support, e ≤ m := by
  have h : ({monomial e (1 : R)} : Set (MvPolynomial σ R)) = (fun s ↦ monomial s 1) '' {e} := by
    rw [Set.image_singleton]
  rw [h, MvPolynomial.mem_ideal_span_monomial_image]
  simp

private lemma mem_span_pair_monomial_iff {σ R : Type*} [CommRing R]
    (e₁ e₂ : σ →₀ ℕ) (f : MvPolynomial σ R) :
    f ∈ Ideal.span {monomial e₁ (1 : R), monomial e₂ (1 : R)} ↔
      ∀ m ∈ f.support, e₁ ≤ m ∨ e₂ ≤ m := by
  have h : ({monomial e₁ (1 : R), monomial e₂ (1 : R)} : Set (MvPolynomial σ R)) =
      (fun s ↦ monomial s 1) '' {e₁, e₂} := by
    rw [Set.image_pair]
  rw [h, MvPolynomial.mem_ideal_span_monomial_image]
  simp

private lemma single_add_single_le_fin2 {a b : ℕ} (m : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b ≤ m ↔ a ≤ m 0 ∧ b ≤ m 1 := by
  rw [Finsupp.le_def, Fin.forall_fin_two]
  simp

private lemma mem_span_var_iff {R : Type*} [CommRing R] (i : Fin 2) (f : MvPolynomial (Fin 2) R) :
    f ∈ Ideal.span {(X i : MvPolynomial (Fin 2) R)} ↔ ∀ m ∈ f.support, 1 ≤ m i := by
  change f ∈ Ideal.span {monomial (Finsupp.single i 1) 1} ↔ _
  rw [mem_span_singleton_monomial_iff]
  simp_rw [Finsupp.single_le_iff]

private lemma mem_span_var_pow_iff {R : Type*} [CommRing R] (i : Fin 2) (n : ℕ)
    (f : MvPolynomial (Fin 2) R) :
    f ∈ Ideal.span {(X i : MvPolynomial (Fin 2) R) ^ n} ↔ ∀ m ∈ f.support, n ≤ m i := by
  rw [MvPolynomial.X_pow_eq_monomial, mem_span_singleton_monomial_iff]
  simp_rw [Finsupp.single_le_iff]

private lemma mem_span_X0_X1_iff {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    f ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) R), X 1} ↔
      ∀ m ∈ f.support, 1 ≤ m 0 ∨ 1 ≤ m 1 := by
  change f ∈ Ideal.span {monomial (Finsupp.single 0 1) 1, monomial (Finsupp.single 1 1) 1} ↔ _
  rw [mem_span_pair_monomial_iff]
  simp_rw [Finsupp.single_le_iff]

private lemma mem_span_X0_mul_X1_iff {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    f ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) R) * X 1} ↔
      ∀ m ∈ f.support, 1 ≤ m 0 ∧ 1 ≤ m 1 := by
  have hxy : (X 0 : MvPolynomial (Fin 2) R) * X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp only [X, monomial_mul_monomial, mul_one]
  rw [hxy, mem_span_singleton_monomial_iff]
  simp_rw [single_add_single_le_fin2]

private lemma mem_span_X0_sq_mul_X1_cube_iff {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) :
    f ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) R) ^ 2 * X 1 ^ 3} ↔
      ∀ m ∈ f.support, 2 ≤ m 0 ∧ 3 ≤ m 1 := by
  have h : (X 0 : MvPolynomial (Fin 2) R) ^ 2 * X 1 ^ 3 =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 3) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, monomial_mul_monomial,
      mul_one]
  rw [h, mem_span_singleton_monomial_iff]
  simp_rw [single_add_single_le_fin2]

private lemma ker_constantCoeff_eq_span_X0_X1 {k : Type*} [CommRing k] :
    RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) k →+* k) =
      Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1} := by
  ext f
  rw [RingHom.mem_ker, constantCoeff_eq, ← notMem_support_iff, mem_span_X0_X1_iff]
  refine ⟨fun h0 m hm ↦ ?_, fun h h0 ↦ by rcases h 0 h0 with h1 | h1 <;> simp at h1⟩
  by_contra hlt
  push Not at hlt
  have hm0 : m = 0 := by ext i; fin_cases i <;> simp <;> omega
  exact h0 (hm0 ▸ hm)

private lemma constantCoeff_surjective {k : Type*} [CommRing k] :
    Function.Surjective (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) k →+* k) :=
  fun c ↦ ⟨C c, by simp⟩

private lemma isMaximal_span_X0_X1 {k : Type*} [Field k] :
    (Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1}).IsMaximal :=
  ker_constantCoeff_eq_span_X0_X1 (k := k) ▸
    RingHom.ker_isMaximal_of_surjective _ (constantCoeff_surjective (k := k))

private lemma isPrime_span_X0_X1 {k : Type*} [Field k] :
    (Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1}).IsPrime :=
  isMaximal_span_X0_X1.isPrime

private lemma isPrime_span_X {k : Type*} [Field k] (i : Fin 2) :
    (Ideal.span {(X i : MvPolynomial (Fin 2) k)}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime MvPolynomial.prime_X

private lemma not_span_X0_le_span_X1 {k : Type*} [Field k] :
    ¬ Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ≤ Ideal.span {X 1} := by
  intro hle
  have hx := (mem_span_var_iff 1 _).mp (hle (Ideal.subset_span rfl))
    (Finsupp.single 0 1) (by rw [support_X]; exact Finset.mem_singleton_self _)
  simp at hx

private lemma not_span_X1_le_span_X0 {k : Type*} [Field k] :
    ¬ Ideal.span {(X 1 : MvPolynomial (Fin 2) k)} ≤ Ideal.span {X 0} := by
  intro hle
  have hy := (mem_span_var_iff 0 _).mp (hle (Ideal.subset_span rfl))
    (Finsupp.single 1 1) (by rw [support_X]; exact Finset.mem_singleton_self _)
  simp at hy

private lemma span_X0_lt_span_X0_X1 {k : Type*} [Field k] :
    Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} < Ideal.span {X 0, X 1} :=
  lt_of_le_not_ge (Ideal.span_mono (by simp)) fun hle ↦
    not_span_X1_le_span_X0
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hle (Ideal.subset_span (by simp)))))

private lemma span_X1_lt_span_X0_X1 {k : Type*} [Field k] :
    Ideal.span {(X 1 : MvPolynomial (Fin 2) k)} < Ideal.span {X 0, X 1} :=
  lt_of_le_not_ge (Ideal.span_mono (by simp)) fun hle ↦
    not_span_X0_le_span_X1
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hle (Ideal.subset_span (by simp)))))

private noncomputable def coordPrimeSpecPair (k : Type*) [Field k] :
    Set (PrimeSpectrum (MvPolynomial (Fin 2) k)) :=
  {⟨Ideal.span {X 0}, isPrime_span_X 0⟩, ⟨Ideal.span {X 1}, isPrime_span_X 1⟩}

private lemma finite_coordPrimeSpecPair {k : Type*} [Field k] :
    (coordPrimeSpecPair k).Finite :=
  (Set.finite_singleton _).insert _

private lemma nonempty_coordPrimeSpecPair {k : Type*} [Field k] :
    (coordPrimeSpecPair k).Nonempty :=
  ⟨⟨Ideal.span {X 0}, isPrime_span_X 0⟩, Set.mem_insert _ _⟩

private lemma isAntichain_coordPrimeSpecPair {k : Type*} [Field k] :
    IsAntichain (· ≤ ·) (coordPrimeSpecPair k) := by
  rintro p (rfl | rfl) q (rfl | rfl) hpq hle
  · exact hpq rfl
  · exact not_span_X0_le_span_X1 hle
  · exact not_span_X1_le_span_X0 hle
  · exact hpq rfl

private lemma image_asIdeal_coordPrimeSpecPair {k : Type*} [Field k] :
    PrimeSpectrum.asIdeal '' coordPrimeSpecPair k =
      {Ideal.span {(X 0 : MvPolynomial (Fin 2) k)},
        Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}} := by
  ext P
  simp [coordPrimeSpecPair]

private lemma canonRadicalIdeal_coordPrimeSpecPair {k : Type*} [Field k] :
    canonRadicalIdeal (coordPrimeSpecPair k) =
      Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1} := by
  ext f
  rw [mem_canonRadicalIdeal_iff, mem_span_X0_mul_X1_iff]
  simp only [coordPrimeSpecPair, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  change (f ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ∧
    f ∈ Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}) ↔ _
  rw [mem_span_var_iff 0, mem_span_var_iff 1]
  exact ⟨fun ⟨h0, h1⟩ m hm ↦ ⟨h0 m hm, h1 m hm⟩,
    fun h ↦ ⟨fun m hm ↦ (h m hm).1, fun m hm ↦ (h m hm).2⟩⟩

end Helpers

section ProductOfVariablesExample

public section

variable {k : Type*} [Field k]

/-- For `A = k[x, y]` and `I = (x * y)`, `Ass_A(A ⧸ I) = {(x), (y)}`. -/
theorem prodAxesEx_associatedPrimes :
    associatedPrimes (MvPolynomial (Fin 2) k)
      (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1}) =
      {Ideal.span {(X 0 : MvPolynomial (Fin 2) k)},
        Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}} := by
  rw [← canonRadicalIdeal_coordPrimeSpecPair,
    associatedPrimes_canonRadicalIdeal finite_coordPrimeSpecPair isAntichain_coordPrimeSpecPair,
    image_asIdeal_coordPrimeSpecPair]

/-- For `A = k[x, y]` and `I = (x * y)`, `MaxAss_A(A ⧸ I) = {(x), (y)}`. -/
theorem prodAxesEx_maxAssociatedPrimes :
    maxAssociatedPrimes (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1}) =
      {Ideal.span {(X 0 : MvPolynomial (Fin 2) k)},
        Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}} := by
  rw [← canonRadicalIdeal_coordPrimeSpecPair,
    maxAssociatedPrimes_canonRadicalIdeal finite_coordPrimeSpecPair isAntichain_coordPrimeSpecPair,
    image_asIdeal_coordPrimeSpecPair]

/-- For `I = (x * y)` in `k[x, y]`, `S_I = k[x, y] \ ((x) ∪ (y))`. -/
theorem prodAxesEx_regDenomSet_eq :
    (regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1}) :
        Set (MvPolynomial (Fin 2) k)) =
      ((Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} : Set (MvPolynomial (Fin 2) k)) ∪
        (Ideal.span {(X 1 : MvPolynomial (Fin 2) k)} : Set (MvPolynomial (Fin 2) k)))ᶜ := by
  rw [regDenomSet_eq_compl_biUnion_maxAssociatedPrimes, prodAxesEx_maxAssociatedPrimes,
    Set.biUnion_pair]

/-- A polynomial in `k[x, y]` is a regular denominator for `(x * y)` if and only if it is neither
a multiple of `x` nor a multiple of `y`. -/
theorem prodAxesEx_mem_regDenomSet_iff (f : MvPolynomial (Fin 2) k) :
    f ∈ regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1}) ↔
      ¬ (X 0 ∣ f) ∧ ¬ (X 1 ∣ f) := by
  change f ∈ (regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1}) :
    Set (MvPolynomial (Fin 2) k)) ↔ _
  rw [prodAxesEx_regDenomSet_eq, Set.mem_compl_iff, Set.mem_union, SetLike.mem_coe,
    SetLike.mem_coe, Ideal.mem_span_singleton, Ideal.mem_span_singleton, not_or]

/-- In `k[x, y]`, `x + y` belongs to `S_{(x * y)}`. -/
theorem prodAxesEx_X0_add_X1_mem_regDenomSet :
    (X 0 + X 1 : MvPolynomial (Fin 2) k) ∈
      regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1}) := by
  change (X 0 + X 1 : MvPolynomial (Fin 2) k) ∈
    (regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1}) :
      Set (MvPolynomial (Fin 2) k))
  rw [prodAxesEx_regDenomSet_eq, Set.mem_compl_iff, Set.mem_union, SetLike.mem_coe,
    SetLike.mem_coe, not_or]
  refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
  · have hy' : (X 1 : MvPolynomial (Fin 2) k) ∈ Ideal.span {X 0} := by
      simpa using Ideal.sub_mem _ hx (Ideal.subset_span rfl)
    exact not_span_X1_le_span_X0 (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy'))
  · have hx' : (X 0 : MvPolynomial (Fin 2) k) ∈ Ideal.span {X 1} := by
      simpa using Ideal.sub_mem _ hy (Ideal.subset_span rfl)
    exact not_span_X0_le_span_X1 (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx'))

/-- In `k[x, y]`, `x ∉ S_{(x * y)}`. -/
theorem prodAxesEx_X0_notMem_regDenomSet :
    (X 0 : MvPolynomial (Fin 2) k) ∉
      regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1}) := by
  rw [prodAxesEx_mem_regDenomSet_iff]
  exact fun ⟨h, _⟩ ↦ h dvd_rfl

/-- In `k[x, y]`, `y ∉ S_{(x * y)}`. -/
theorem prodAxesEx_X1_notMem_regDenomSet :
    (X 1 : MvPolynomial (Fin 2) k) ∉
      regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1}) := by
  rw [prodAxesEx_mem_regDenomSet_iff]
  exact fun ⟨_, h⟩ ↦ h dvd_rfl

/-- In `k[x, y]`, `x * y ∉ S_{(x * y)}`. -/
theorem prodAxesEx_X0_mul_X1_notMem_regDenomSet :
    (X 0 * X 1 : MvPolynomial (Fin 2) k) ∉
      regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1}) := by
  rw [prodAxesEx_mem_regDenomSet_iff]
  exact fun ⟨h, _⟩ ↦ h (dvd_mul_right _ _)

end

end ProductOfVariablesExample

section NonreducedEquivalentExample

private lemma radical_span_var_pow {k : Type*} [Field k] (i : Fin 2) {n : ℕ} (hn : n ≠ 0) :
    (Ideal.span {(X i : MvPolynomial (Fin 2) k) ^ n}).radical = Ideal.span {X i} := by
  refine le_antisymm ?_
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ⟨n, Ideal.subset_span rfl⟩))
  rw [(isPrime_span_X i).radical_le_iff, Ideal.span_le, Set.singleton_subset_iff,
    SetLike.mem_coe, Ideal.mem_span_singleton]
  exact dvd_pow_self _ hn

private lemma dvd_pow_of_prime_X {k : Type*} [Field k] (i : Fin 2) :
    ∀ n : ℕ, ∀ {a b : MvPolynomial (Fin 2) k},
      (X i : MvPolynomial (Fin 2) k) ^ n ∣ a * b → ¬ (X i ∣ b) → X i ^ n ∣ a
  | 0, _, _, _, _ => by simp
  | n + 1, a, b, hdvd, hnb => by
    have hX : (X i : MvPolynomial (Fin 2) k) ∣ a * b :=
      (dvd_pow_self (X i) (Nat.succ_ne_zero n)).trans hdvd
    rcases (MvPolynomial.prime_X.dvd_or_dvd hX).resolve_right hnb with ⟨a', rfl⟩
    have hdvd' : (X i : MvPolynomial (Fin 2) k) * X i ^ n ∣ X i * (a' * b) := by
      simpa [pow_succ', mul_assoc] using hdvd
    rw [pow_succ']
    exact mul_dvd_mul_left (X i) (dvd_pow_of_prime_X i n
      ((mul_dvd_mul_iff_left (MvPolynomial.X_ne_zero i)).mp hdvd') hnb)

private lemma isPrimary_span_var_pow {k : Type*} [Field k] (i : Fin 2) {n : ℕ} (hn : n ≠ 0) :
    (Ideal.span {(X i : MvPolynomial (Fin 2) k) ^ n}).IsPrimary := by
  rw [Ideal.isPrimary_iff]
  refine ⟨fun htop ↦ (isPrime_span_X (k := k) i).ne_top ?_, fun {a b} hab ↦ ?_⟩
  · rw [← radical_span_var_pow i hn, htop, Ideal.radical_top]
  · rw [or_iff_not_imp_right, radical_span_var_pow i hn, Ideal.mem_span_singleton,
      Ideal.mem_span_singleton]
    exact dvd_pow_of_prime_X i n (Ideal.mem_span_singleton.mp hab)

private lemma radical_span_X0_sq_mul_X1_cube {k : Type*} [Field k] :
    (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1 ^ 3}).radical =
      canonRadicalIdeal (coordPrimeSpecPair k) := by
  refine le_antisymm ?_ ?_
  · rw [canonRadicalIdeal_def]
    refine le_iInf₂ fun p hp ↦ p.isPrime.radical_le_iff.mpr ?_
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    rcases hp with rfl | rfl
    · exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.mpr (dvd_pow_self _ (by decide)))
    · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.mpr (dvd_pow_self _ (by decide)))
  · rw [canonRadicalIdeal_coordPrimeSpecPair, Ideal.span_le, Set.singleton_subset_iff]
    exact ⟨3, Ideal.mem_span_singleton.mpr ⟨X 0, by ring⟩⟩

public section

variable {k : Type*} [Field k]

/-- The ideal `(x * y)` in `k[x, y]` is proper. -/
theorem prodAxesEx_ne_top :
    Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1} ≠ ⊤ :=
  canonRadicalIdeal_coordPrimeSpecPair (k := k) ▸
    canonRadicalIdeal_ne_top (nonempty_coordPrimeSpecPair (k := k))

/-- The ideal `(x^2 * y^3)` in `k[x, y]` is proper. -/
theorem nonreducedEx_ne_top :
    Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1 ^ 3} ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one, mem_span_X0_sq_mul_X1_cube_iff]
  intro h
  have h0 := h 0 (by rw [support_one]; exact Finset.mem_singleton_self 0)
  simp at h0

/-- Primary decomposition `(x^2 * y^3) = (x^2) ⊓ (y^3)` in `k[x, y]`. -/
theorem nonreducedEx_inf_eq :
    Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1 ^ 3} =
      Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2} ⊓
        Ideal.span {(X 1 : MvPolynomial (Fin 2) k) ^ 3} := by
  ext f
  rw [Ideal.mem_inf, mem_span_X0_sq_mul_X1_cube_iff, mem_span_var_pow_iff 0 2,
    mem_span_var_pow_iff 1 3]
  exact ⟨fun h ↦ ⟨fun m hm ↦ (h m hm).1, fun m hm ↦ (h m hm).2⟩,
    fun ⟨h0, h1⟩ m hm ↦ ⟨h0 m hm, h1 m hm⟩⟩

/-- For `A = k[x, y]` and `J = (x^2 * y^3)`, `Ass_A(A ⧸ J) = {(x), (y)}`. -/
theorem nonreducedEx_associatedPrimes :
    associatedPrimes (MvPolynomial (Fin 2) k)
      (MvPolynomial (Fin 2) k ⧸
        Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1 ^ 3}) =
      {Ideal.span {(X 0 : MvPolynomial (Fin 2) k)},
        Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}} := by
  refine subset_antisymm (fun P hP ↦ ?_) ?_
  · rw [nonreducedEx_inf_eq] at hP
    have hsub := associatedPrimes_inf_subset
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2})
      (Ideal.span {(X 1 : MvPolynomial (Fin 2) k) ^ 3}) hP
    rwa [associatedPrimes.eq_singleton_of_isPrimary (isPrimary_span_var_pow 0 (by decide)),
      radical_span_var_pow 0 (by decide),
      associatedPrimes.eq_singleton_of_isPrimary (isPrimary_span_var_pow 1 (by decide)),
      radical_span_var_pow 1 (by decide), Set.singleton_union] at hsub
  · let J : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {X 0 ^ 2 * X 1 ^ 3}
    have _ : Module.Finite (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k ⧸ J) :=
      Module.Finite.of_surjective (Submodule.mkQ J) (Submodule.mkQ_surjective J)
    have hmin : J.minimalPrimes ⊆
        associatedPrimes (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k ⧸ J) := by
      have h := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
        (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k ⧸ J)
      rwa [Ideal.annihilator_quotient] at h
    have hmin_eq : J.minimalPrimes = {Ideal.span {(X 0 : MvPolynomial (Fin 2) k)},
        Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}} := by
      rw [← Ideal.radical_minimalPrimes, radical_span_X0_sq_mul_X1_cube,
        minimalPrimes_canonRadicalIdeal finite_coordPrimeSpecPair isAntichain_coordPrimeSpecPair,
        image_asIdeal_coordPrimeSpecPair]
    rwa [← hmin_eq]

/-- For `J = (x^2 * y^3)` in `k[x, y]`, `MaxAss_A(A ⧸ J) = {(x), (y)}`. -/
theorem nonreducedEx_maxAssociatedPrimes :
    maxAssociatedPrimes (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1 ^ 3}) =
      {Ideal.span {(X 0 : MvPolynomial (Fin 2) k)},
        Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}} := by
  have hant : IsAntichain (· ≤ ·)
      ({Ideal.span {(X 0 : MvPolynomial (Fin 2) k)},
        Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}} :
        Set (Ideal (MvPolynomial (Fin 2) k))) := by
    rintro P (rfl | rfl) Q (rfl | rfl) hPQ hle
    · exact hPQ rfl
    · exact not_span_X0_le_span_X1 hle
    · exact not_span_X1_le_span_X0 hle
    · exact hPQ rfl
  ext P
  rw [mem_maxAssociatedPrimes_iff]
  simp_rw [nonreducedEx_associatedPrimes]
  exact hant.maximal_mem_iff

/-- The ideals `I = (x * y)` and `J = (x^2 * y^3)` in `k[x, y]` have the same maximal associated
primes. -/
theorem nonreducedEx_maxAssociatedPrimes_eq :
    maxAssociatedPrimes (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1 ^ 3}) =
      maxAssociatedPrimes (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1}) := by
  rw [nonreducedEx_maxAssociatedPrimes, prodAxesEx_maxAssociatedPrimes]

/-- Under `denomEquivClassEquivAntichain`, the proper ideals `(x * y)` and `(x^2 * y^3)` lie in
the same denominator-equivalence class of `k[x, y]`. -/
theorem nonreducedEx_denomEquivClass_eq :
    Quotient.mk (properIdealDenomSetoid (MvPolynomial (Fin 2) k))
      ⟨Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1}, prodAxesEx_ne_top⟩ =
      Quotient.mk (properIdealDenomSetoid (MvPolynomial (Fin 2) k))
        ⟨Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1 ^ 3}, nonreducedEx_ne_top⟩ := by
  apply (denomEquivClassEquivAntichain (MvPolynomial (Fin 2) k)).injective
  ext p
  rw [denomEquivClassEquivAntichain_apply, denomEquivClassEquivAntichain_apply,
    mem_maxAssociatedPrimesSpec_iff_asIdeal_mem, mem_maxAssociatedPrimesSpec_iff_asIdeal_mem,
    nonreducedEx_maxAssociatedPrimes_eq]

/-- In `k[x, y]`, `(x * y)` and `(x^2 * y^3)` are denominator equivalent (`I ~ J`). -/
theorem nonreducedEx_denomEquiv :
    DenomEquiv (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1})
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1 ^ 3}) :=
  (properIdealDenomSetoid_iff _ _).mp (Quotient.exact (nonreducedEx_denomEquivClass_eq (k := k)))

/-- The quotient `k[x, y] ⧸ (x * y)` is a reduced ring. -/
theorem nonreducedEx_isReduced_quotient_left :
    IsReduced (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1}) := by
  rw [← Ideal.isRadical_iff_quotient_reduced, ← canonRadicalIdeal_coordPrimeSpecPair]
  exact canonRadicalIdeal_isRadical (coordPrimeSpecPair k)

/-- The residue class of `x * y` in `k[x, y] ⧸ (x^2 * y^3)` is nonzero. -/
theorem nonreducedEx_mk_xy_ne_zero :
    Ideal.Quotient.mk
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1 ^ 3}) (X 0 * X 1) ≠ 0 := by
  rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, mem_span_X0_sq_mul_X1_cube_iff]
  intro h
  have hsupp : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ∈
      ((X 0 : MvPolynomial (Fin 2) k) * X 1).support := by
    rw [mem_support_iff, show (X 0 : MvPolynomial (Fin 2) k) * X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
      simp only [X, monomial_mul_monomial, mul_one]]
    simp only [coeff_monomial, ↓reduceIte]
    exact one_ne_zero
  have h1 := (h _ hsupp).1
  simp at h1

/-- The cube of the residue class of `x * y` in `k[x, y] ⧸ (x^2 * y^3)` vanishes. -/
theorem nonreducedEx_mk_xy_pow_three_eq_zero :
    (Ideal.Quotient.mk
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1 ^ 3}) (X 0 * X 1)) ^ 3 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨X 0, by ring⟩

/-- The quotient `k[x, y] ⧸ (x^2 * y^3)` is not reduced. -/
theorem nonreducedEx_not_isReduced_quotient_right :
    ¬ IsReduced
      (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1 ^ 3}) :=
  fun hred ↦ nonreducedEx_mk_xy_ne_zero (hred.eq_zero _ ⟨3, nonreducedEx_mk_xy_pow_three_eq_zero⟩)

/-- For `J = (x^2 * y^3)` in `k[x, y]`, `⋂_{P ∈ MaxAss_A(A ⧸ J)} P = (x) ⊓ (y)`. -/
theorem nonreducedEx_iInf_maxAssociatedPrimes :
    (⨅ P ∈ maxAssociatedPrimes (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1 ^ 3}), P) =
      Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ⊓
        Ideal.span {(X 1 : MvPolynomial (Fin 2) k)} := by
  rw [nonreducedEx_maxAssociatedPrimes, iInf_pair]

/-- The canonical radical representative of `(x^2 * y^3)` in `k[x, y]` is `(x * y)`. -/
theorem nonreducedEx_iInf_maxAssociatedPrimes_eq :
    (⨅ P ∈ maxAssociatedPrimes (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2 * X 1 ^ 3}), P) =
      Ideal.span {(X 0 : MvPolynomial (Fin 2) k) * X 1} := by
  rw [nonreducedEx_iInf_maxAssociatedPrimes]
  ext f
  rw [Ideal.mem_inf, mem_span_var_iff 0, mem_span_var_iff 1, mem_span_X0_mul_X1_iff]
  exact ⟨fun ⟨h0, h1⟩ m hm ↦ ⟨h0 m hm, h1 m hm⟩,
    fun h ↦ ⟨fun m hm ↦ (h m hm).1, fun m hm ↦ (h m hm).2⟩⟩

end

end NonreducedEquivalentExample

section IntersectionBoundsEqualityExample

public section

variable {k : Type*} [Field k]

/-- For `I = (x)` in `k[x, y]`, `Ass_A(A ⧸ I) = {(x)}`. -/
theorem coordAxes_associatedPrimes_left :
    associatedPrimes (MvPolynomial (Fin 2) k)
      (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}) =
      {Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}} := by
  rw [associatedPrimes.eq_singleton_of_isPrimary (isPrime_span_X 0).isPrimary,
    (isPrime_span_X 0).radical]

/-- For `J = (y)` in `k[x, y]`, `Ass_A(A ⧸ J) = {(y)}`. -/
theorem coordAxes_associatedPrimes_right :
    associatedPrimes (MvPolynomial (Fin 2) k)
      (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}) =
      {Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}} := by
  rw [associatedPrimes.eq_singleton_of_isPrimary (isPrime_span_X 1).isPrimary,
    (isPrime_span_X 1).radical]

/-- For `I = (x)` and `J = (y)` in `k[x, y]`, `Ass_A(A ⧸ (I ⊔ J)) = {(x, y)}`. -/
theorem coordAxes_associatedPrimes_sup :
    associatedPrimes (MvPolynomial (Fin 2) k)
      (MvPolynomial (Fin 2) k ⧸
        (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ⊔
          Ideal.span {(X 1 : MvPolynomial (Fin 2) k)})) =
      {Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1}} := by
  have hsup : Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ⊔
      Ideal.span {(X 1 : MvPolynomial (Fin 2) k)} =
      Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1} := by
    rw [← Ideal.span_union, Set.singleton_union]
  rw [hsup, associatedPrimes.eq_singleton_of_isPrimary isPrime_span_X0_X1.isPrimary,
    isPrime_span_X0_X1.radical]

/-- For `I = (x)` and `J = (y)` in `k[x, y]`, `Ass_A(A ⧸ (I ⊓ J)) = {(x), (y)}`, recovered directly
from the Mayer–Vietoris associated-prime bounds without decomposing `(x) ⊓ (y)`. -/
theorem coordAxes_associatedPrimes_inf :
    associatedPrimes (MvPolynomial (Fin 2) k)
      (MvPolynomial (Fin 2) k ⧸
        (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ⊓
          Ideal.span {(X 1 : MvPolynomial (Fin 2) k)})) =
      {Ideal.span {(X 0 : MvPolynomial (Fin 2) k)},
        Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}} := by
  refine subset_antisymm ?_ ?_
  · have hup := associatedPrimes_inf_subset
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)})
      (Ideal.span {(X 1 : MvPolynomial (Fin 2) k)})
    rwa [coordAxes_associatedPrimes_left, coordAxes_associatedPrimes_right,
      Set.singleton_union] at hup
  · have hlow := sdiff_associatedPrimes_sup_subset_associatedPrimes_inf
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)})
      (Ideal.span {(X 1 : MvPolynomial (Fin 2) k)})
    rw [coordAxes_associatedPrimes_left, coordAxes_associatedPrimes_right,
      coordAxes_associatedPrimes_sup, Set.singleton_union] at hlow
    rintro P (rfl | rfl)
    · exact hlow ⟨Or.inl rfl, span_X0_lt_span_X0_X1.ne⟩
    · exact hlow ⟨Or.inr rfl, span_X1_lt_span_X0_X1.ne⟩

/-- Equality in the lower bound `(Ass_A(A ⧸ I) ∪ Ass_A(A ⧸ J)) \ Ass_A(A ⧸ (I ⊔ J)) =
Ass_A(A ⧸ (I ⊓ J))` for `I = (x)` and `J = (y)` in `k[x, y]`. -/
theorem coordAxes_sdiff_associatedPrimes_sup_eq_inf :
    (associatedPrimes (MvPolynomial (Fin 2) k)
        (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}) ∪
      associatedPrimes (MvPolynomial (Fin 2) k)
        (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 1 : MvPolynomial (Fin 2) k)})) \
      associatedPrimes (MvPolynomial (Fin 2) k)
        (MvPolynomial (Fin 2) k ⧸
          (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ⊔
            Ideal.span {(X 1 : MvPolynomial (Fin 2) k)})) =
      associatedPrimes (MvPolynomial (Fin 2) k)
        (MvPolynomial (Fin 2) k ⧸
          (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ⊓
            Ideal.span {(X 1 : MvPolynomial (Fin 2) k)})) := by
  refine subset_antisymm (sdiff_associatedPrimes_sup_subset_associatedPrimes_inf _ _) ?_
  rw [coordAxes_associatedPrimes_left, coordAxes_associatedPrimes_right,
    coordAxes_associatedPrimes_sup, coordAxes_associatedPrimes_inf, Set.singleton_union]
  rintro P (rfl | rfl)
  · exact ⟨Or.inl rfl, span_X0_lt_span_X0_X1.ne⟩
  · exact ⟨Or.inr rfl, span_X1_lt_span_X0_X1.ne⟩

/-- Equality in the upper bound `Ass_A(A ⧸ (I ⊓ J)) = Ass_A(A ⧸ I) ∪ Ass_A(A ⧸ J)` for `I = (x)`
and `J = (y)` in `k[x, y]`. -/
theorem coordAxes_associatedPrimes_inf_eq_union :
    associatedPrimes (MvPolynomial (Fin 2) k)
      (MvPolynomial (Fin 2) k ⧸
        (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ⊓
          Ideal.span {(X 1 : MvPolynomial (Fin 2) k)})) =
      associatedPrimes (MvPolynomial (Fin 2) k)
        (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}) ∪
      associatedPrimes (MvPolynomial (Fin 2) k)
        (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}) := by
  rw [coordAxes_associatedPrimes_inf, coordAxes_associatedPrimes_left,
    coordAxes_associatedPrimes_right, Set.singleton_union]

end

end IntersectionBoundsEqualityExample

end Papers.arxiv_2608_21102
