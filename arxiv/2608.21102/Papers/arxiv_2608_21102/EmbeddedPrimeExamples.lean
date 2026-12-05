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
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Embedded-Prime Polynomial Examples in Noetherian Rings

This module formalizes the embedded-prime polynomial examples for `I = (x^2, x * y)` in `k[x, y]`
(`MvPolynomial (Fin 2) k` over a field `k`, where `X 0` represents `x` and `X 1` represents `y`)
from Section 3 (`sec:noeth`, Examples 3.2 and 3.8) of Elena Caviglia and Amartya Goswami, *A
Mayer-Vietoris calculus for regular denominators* (`arXiv:2608.21102`,
`paper.tex`, lines 320–334 and 416–427), under standard Lean axioms.

## Main declarations

* Embedded prime and zero divisors in `k[x, y] ⧸ (x^2, x * y)`: `embeddedEx_inf_eq`,
  `embeddedEx_mk_X0_ne_zero`, `embeddedEx_annihilator_mk_X0`, `embeddedEx_mk_X1_ne_zero`,
  `embeddedEx_annihilator_mk_X1`, `embeddedEx_associatedPrimes`,
  `embeddedEx_union_associatedPrimes`, `embeddedEx_zeroDivisors_eq`,
  `embeddedEx_isSMulRegular_one_add_X1`, `embeddedEx_one_add_X1_mem_regDenomSet`,
  `embeddedEx_mem_maxIdeal_zeroDivisor`.
* Canonical radical representative versus ordinary radical for `(x^2, x * y)`:
  `embeddedEx_maxAssociatedPrimes`, `embeddedEx_iInf_maxAssociatedPrimes`,
  `embeddedEx_regDenomSet_eq_maxIdeal`, `quotientSpanX0X1EquivField`, `embeddedEx_radical_eq`,
  `embeddedEx_radical_lt_iInf_maxAssociatedPrimes`,
  `embeddedEx_radical_ne_iInf_maxAssociatedPrimes`.

## Source correspondence

* Section 3, Example 3.2 (lines 320–334): `embeddedEx_inf_eq`, `embeddedEx_mk_X0_ne_zero`,
  `embeddedEx_annihilator_mk_X0`, `embeddedEx_mk_X1_ne_zero`, `embeddedEx_annihilator_mk_X1`,
  `embeddedEx_associatedPrimes`, `embeddedEx_union_associatedPrimes`,
  `embeddedEx_zeroDivisors_eq`, `embeddedEx_isSMulRegular_one_add_X1`,
  `embeddedEx_one_add_X1_mem_regDenomSet`, `embeddedEx_mem_maxIdeal_zeroDivisor`.
* Section 3, Example 3.8 (lines 416–427): `embeddedEx_maxAssociatedPrimes`,
  `embeddedEx_iInf_maxAssociatedPrimes`, `embeddedEx_regDenomSet_eq_maxIdeal`,
  `quotientSpanX0X1EquivField`, `embeddedEx_radical_eq`,
  `embeddedEx_radical_lt_iInf_maxAssociatedPrimes`,
  `embeddedEx_radical_ne_iInf_maxAssociatedPrimes`.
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

private lemma mem_span_X0_X1_iff {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    f ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) R), X 1} ↔
      ∀ m ∈ f.support, 1 ≤ m 0 ∨ 1 ≤ m 1 := by
  change f ∈ Ideal.span {monomial (Finsupp.single 0 1) 1, monomial (Finsupp.single 1 1) 1} ↔ _
  rw [mem_span_pair_monomial_iff]
  simp_rw [Finsupp.single_le_iff]

private lemma mem_span_X0_sq_X0_mul_X1_iff {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    f ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) R) ^ 2, X 0 * X 1} ↔
      ∀ m ∈ f.support, 2 ≤ m 0 ∨ (1 ≤ m 0 ∧ 1 ≤ m 1) := by
  have h2 : (X 0 : MvPolynomial (Fin 2) R) * X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp only [X, monomial_mul_monomial, mul_one]
  rw [MvPolynomial.X_pow_eq_monomial, h2, mem_span_pair_monomial_iff]
  simp_rw [Finsupp.single_le_iff, single_add_single_le_fin2]

private lemma mem_span_X0_sq_X1_iff {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    f ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) R) ^ 2, X 1} ↔
      ∀ m ∈ f.support, 2 ≤ m 0 ∨ 1 ≤ m 1 := by
  have h2 : (X 1 : MvPolynomial (Fin 2) R) = monomial (Finsupp.single 1 1) 1 := rfl
  rw [MvPolynomial.X_pow_eq_monomial, h2, mem_span_pair_monomial_iff]
  simp_rw [Finsupp.single_le_iff]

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

private lemma radical_span_X0_sq_X1 {k : Type*} [Field k] :
    (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 1}).radical = Ideal.span {X 0, X 1} := by
  refine le_antisymm (isPrime_span_X0_X1.radical_le_iff.mpr (Ideal.span_le.mpr ?_))
    (Ideal.span_le.mpr ?_)
  · rintro p (rfl | rfl)
    · exact sq (X 0 : MvPolynomial (Fin 2) k) ▸
        Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.subset_span (by simp)
  · rintro p (rfl | rfl)
    · exact ⟨2, Ideal.subset_span (by simp)⟩
    · exact Ideal.le_radical (Ideal.subset_span (by simp))

private lemma associatedPrimes_quotient_span_X0_sq_X1 {k : Type*} [Field k] :
    associatedPrimes (MvPolynomial (Fin 2) k)
      (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 1}) =
      {Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1}} := by
  have hprim : (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 1}).IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical
      (radical_span_X0_sq_X1 (k := k).symm ▸ isMaximal_span_X0_X1 (k := k))
  rw [associatedPrimes.eq_singleton_of_isPrimary hprim, radical_span_X0_sq_X1]

end Helpers

section EmbeddedPrimeExample

public section

variable {k : Type*} [Field k]

/-- Primary decomposition `(x^2, x * y) = (x) ⊓ (x^2, y)` in `k[x, y]`. -/
theorem embeddedEx_inf_eq :
    Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1} =
      Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ⊓
        Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 1} := by
  ext f
  rw [Ideal.mem_inf, mem_span_X0_sq_X0_mul_X1_iff, mem_span_var_iff 0, mem_span_X0_sq_X1_iff]
  refine ⟨fun h ↦ ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩, fun ⟨h0, h1⟩ m hm ↦ ?_⟩
  · rcases h m hm with hm0 | ⟨hm0, _⟩ <;> omega
  · exact (h m hm).imp id And.right
  · exact (h1 m hm).imp id fun hm1 ↦ ⟨h0 m hm, hm1⟩

/-- The residue class of `x` in `k[x, y] ⧸ (x^2, x * y)` is nonzero. -/
theorem embeddedEx_mk_X0_ne_zero :
    Ideal.Quotient.mk
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1}) (X 0) ≠ 0 := by
  rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, mem_span_X0_sq_X0_mul_X1_iff]
  intro h
  rcases h (Finsupp.single 0 1) (by rw [support_X]; exact Finset.mem_singleton_self _) with
    hm | ⟨_, hm⟩ <;> simp at hm

/-- Direct embedded-prime witness: the annihilator of the residue class of `x` in
`k[x, y] ⧸ (x^2, x * y)` is the maximal ideal `(x, y)`. -/
theorem embeddedEx_annihilator_mk_X0 :
    (⊥ : Submodule (MvPolynomial (Fin 2) k)
      (MvPolynomial (Fin 2) k ⧸
        Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1})).colon
      {Ideal.Quotient.mk _ (X 0)} =
      Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1} := by
  ext f
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
  change Ideal.Quotient.mk _ (f * X 0) = 0 ↔ _
  rw [mul_comm f (X 0), Ideal.Quotient.eq_zero_iff_mem, mem_span_X0_sq_X0_mul_X1_iff,
    mem_span_X0_X1_iff, support_X_mul]
  constructor
  · intro h m hm
    have hm' := h (Finsupp.single 0 1 + m) (Finset.mem_map.mpr ⟨m, hm, rfl⟩)
    simp at hm'
    omega
  · intro h m hm
    rcases Finset.mem_map.mp hm with ⟨d, hd, rfl⟩
    have hd' := h d hd
    simp
    omega

/-- The residue class of `y` in `k[x, y] ⧸ (x^2, x * y)` is nonzero. -/
theorem embeddedEx_mk_X1_ne_zero :
    Ideal.Quotient.mk
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1}) (X 1) ≠ 0 := by
  rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, mem_span_X0_sq_X0_mul_X1_iff]
  intro h
  rcases h (Finsupp.single 1 1) (by rw [support_X]; exact Finset.mem_singleton_self _) with
    hm | ⟨hm, _⟩ <;> simp at hm

/-- Minimal-prime witness: the annihilator of the residue class of `y` in
`k[x, y] ⧸ (x^2, x * y)` is `(x)`. -/
theorem embeddedEx_annihilator_mk_X1 :
    (⊥ : Submodule (MvPolynomial (Fin 2) k)
      (MvPolynomial (Fin 2) k ⧸
        Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1})).colon
      {Ideal.Quotient.mk _ (X 1)} =
      Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} := by
  ext f
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
  change Ideal.Quotient.mk _ (f * X 1) = 0 ↔ _
  rw [mul_comm f (X 1), Ideal.Quotient.eq_zero_iff_mem, mem_span_X0_sq_X0_mul_X1_iff,
    mem_span_var_iff 0, support_X_mul]
  constructor
  · intro h m hm
    have hm' := h (Finsupp.single 1 1 + m) (Finset.mem_map.mpr ⟨m, hm, rfl⟩)
    simp at hm'
    omega
  · intro h m hm
    rcases Finset.mem_map.mp hm with ⟨d, hd, rfl⟩
    have hd' := h d hd
    simp
    omega

/-- For `A = k[x, y]` and `M = A ⧸ (x^2, x * y)`, the set of associated primes is
`{(x), (x, y)}`. -/
theorem embeddedEx_associatedPrimes :
    associatedPrimes (MvPolynomial (Fin 2) k)
      (MvPolynomial (Fin 2) k ⧸
        Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1}) =
      {Ideal.span {(X 0 : MvPolynomial (Fin 2) k)},
        Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1}} := by
  refine subset_antisymm (fun P hP ↦ ?_) ?_
  · rw [embeddedEx_inf_eq] at hP
    have hsub := associatedPrimes_inf_subset
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)})
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 1}) hP
    rwa [associatedPrimes.eq_singleton_of_isPrimary (isPrime_span_X 0).isPrimary,
      (isPrime_span_X 0).radical, associatedPrimes_quotient_span_X0_sq_X1,
      Set.singleton_union] at hsub
  · rintro P (rfl | rfl)
    · rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
      exact ⟨isPrime_span_X 0, Ideal.Quotient.mk _ (X 1), embeddedEx_annihilator_mk_X1.symm⟩
    · rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
      exact ⟨isPrime_span_X0_X1, Ideal.Quotient.mk _ (X 0), embeddedEx_annihilator_mk_X0.symm⟩

/-- In `k[x, y]`, `(x) ∪ (x, y) = (x, y)` as subsets of `k[x, y]`. -/
theorem embeddedEx_union_associatedPrimes :
    (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} : Set (MvPolynomial (Fin 2) k)) ∪
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1} : Set (MvPolynomial (Fin 2) k)) =
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1} : Set (MvPolynomial (Fin 2) k)) :=
  Set.union_eq_self_of_subset_left (Ideal.span_mono (by simp))

/-- The set of zero divisors on `k[x, y] ⧸ (x^2, x * y)` equals the maximal ideal `(x, y)`. -/
theorem embeddedEx_zeroDivisors_eq :
    {a : MvPolynomial (Fin 2) k |
      ∃ m : MvPolynomial (Fin 2) k ⧸
        Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1},
        m ≠ 0 ∧ a • m = 0} =
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1} : Set (MvPolynomial (Fin 2) k)) := by
  let I₀ : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {X 0 ^ 2, X 0 * X 1}
  have _ : Module.Finite (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k ⧸ I₀) :=
    Module.Finite.of_surjective (Submodule.mkQ I₀) (Submodule.mkQ_surjective I₀)
  rw [zeroDivisors_eq_biUnion_associatedPrimes, embeddedEx_associatedPrimes, Set.biUnion_pair,
    embeddedEx_union_associatedPrimes]

/-- The polynomial `1 + y` acts regularly on `k[x, y] ⧸ (x^2, x * y)`. -/
theorem embeddedEx_isSMulRegular_one_add_X1 :
    IsSMulRegular
      (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1})
      (1 + X 1 : MvPolynomial (Fin 2) k) := by
  let I₀ : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {X 0 ^ 2, X 0 * X 1}
  have _ : Module.Finite (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k ⧸ I₀) :=
    Module.Finite.of_surjective (Submodule.mkQ I₀) (Submodule.mkQ_surjective I₀)
  change (1 + X 1 : MvPolynomial (Fin 2) k) ∈ {a | IsSMulRegular (MvPolynomial (Fin 2) k ⧸ I₀) a}
  rw [regular_eq_compl_biUnion_associatedPrimes, embeddedEx_associatedPrimes, Set.biUnion_pair,
    embeddedEx_union_associatedPrimes, Set.mem_compl_iff, SetLike.mem_coe,
    ← ker_constantCoeff_eq_span_X0_X1, RingHom.mem_ker]
  simp

/-- In `k[x, y]`, `1 + y` belongs to the regular denominator set `S_{(x^2, x * y)}`. -/
theorem embeddedEx_one_add_X1_mem_regDenomSet :
    (1 + X 1 : MvPolynomial (Fin 2) k) ∈
      regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1}) :=
  (mem_regDenomSet_iff_isSMulRegular _ _).mpr embeddedEx_isSMulRegular_one_add_X1

/-- Every element of the maximal ideal `(x, y)` is a zero divisor on `k[x, y] ⧸ (x^2, x * y)`. -/
theorem embeddedEx_mem_maxIdeal_zeroDivisor :
    ∀ a ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1},
      ∃ m : MvPolynomial (Fin 2) k ⧸
        Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1},
        m ≠ 0 ∧ a • m = 0 := by
  intro a ha
  have hmem : a ∈ (Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1} :
      Set (MvPolynomial (Fin 2) k)) := ha
  rwa [← embeddedEx_zeroDivisors_eq] at hmem

end

end EmbeddedPrimeExample

section CanonicalRadicalVsRadicalExample

public section

variable {k : Type*} [Field k]

/-- For `I₀ = (x^2, x * y)` in `k[x, y]`, `MaxAss_A(A ⧸ I₀) = {(x, y)}`. -/
theorem embeddedEx_maxAssociatedPrimes :
    maxAssociatedPrimes (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1}) =
      {Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1}} := by
  ext P
  rw [mem_maxAssociatedPrimes_iff]
  simp_rw [embeddedEx_associatedPrimes]
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hmax⟩
    · exact False.elim (not_le_of_gt span_X0_lt_span_X0_X1
        (hmax (Or.inr rfl) span_X0_lt_span_X0_X1.le))
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, fun Q hQ hle ↦ ?_⟩
    rcases hQ with rfl | rfl
    · exact False.elim (not_le_of_gt span_X0_lt_span_X0_X1 hle)
    · exact le_rfl

/-- For `I₀ = (x^2, x * y)` in `k[x, y]`, `⋂_{P ∈ MaxAss_A(A ⧸ I₀)} P = (x, y)`. -/
theorem embeddedEx_iInf_maxAssociatedPrimes :
    (⨅ P ∈ maxAssociatedPrimes
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1}), P) =
      Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1} := by
  rw [embeddedEx_maxAssociatedPrimes, iInf_singleton]

/-- In `k[x, y]`, `S_{(x^2, x * y)} = S_{(x, y)}`. -/
theorem embeddedEx_regDenomSet_eq_maxIdeal :
    regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1}) =
      regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1}) := by
  rw [regDenomSet_eq_regDenomSet_iInf_maxAssociatedPrimes, embeddedEx_iInf_maxAssociatedPrimes]

/-- Evaluation at `(0, 0)` induces a ring isomorphism `k[x, y] ⧸ (x, y) ≃+* k`. -/
noncomputable def quotientSpanX0X1EquivField :
    (MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) k), X 1}) ≃+* k :=
  (Ideal.quotEquivOfEq ker_constantCoeff_eq_span_X0_X1.symm).trans
    (RingHom.quotientKerEquivOfSurjective constantCoeff_surjective)

/-- For `I₀ = (x^2, x * y)` in `k[x, y]`, the ordinary radical `√I₀` equals `(x)`. -/
theorem embeddedEx_radical_eq :
    (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1}).radical =
      Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} := by
  refine le_antisymm ?_
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ⟨2, Ideal.subset_span (by simp)⟩))
  rw [(isPrime_span_X 0).radical_le_iff, Ideal.span_le]
  rintro p (rfl | rfl)
  · exact sq (X 0 : MvPolynomial (Fin 2) k) ▸ Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- Strict inclusion `√I₀ < ⋂_{P ∈ MaxAss_A(A ⧸ I₀)} P` for `I₀ = (x^2, x * y)` in `k[x, y]`,
witnessing the effect of the embedded associated prime `(x, y)`. -/
theorem embeddedEx_radical_lt_iInf_maxAssociatedPrimes :
    (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1}).radical <
      ⨅ P ∈ maxAssociatedPrimes
        (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1}), P := by
  rw [embeddedEx_radical_eq, embeddedEx_iInf_maxAssociatedPrimes]
  exact span_X0_lt_span_X0_X1

/-- For `I₀ = (x^2, x * y)` in `k[x, y]`, `√I₀ ≠ ⋂_{P ∈ MaxAss_A(A ⧸ I₀)} P`. -/
theorem embeddedEx_radical_ne_iInf_maxAssociatedPrimes :
    (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1}).radical ≠
      ⨅ P ∈ maxAssociatedPrimes
        (Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1}), P :=
  embeddedEx_radical_lt_iInf_maxAssociatedPrimes.ne

end

end CanonicalRadicalVsRadicalExample

end Papers.arxiv_2608_21102
