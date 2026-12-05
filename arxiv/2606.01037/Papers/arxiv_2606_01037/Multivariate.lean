module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neranga Fernando, Bhitali Kousik, "A
   further study of polynomial $g_{n,q}$ over finite fields", arXiv:2606.01037 (v1),
   https://arxiv.org/abs/2606.01037. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2606_01037.Defs

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Multivariate Polynomials $g_{n,q}(X_1, \dots, X_k)$

This module formalizes Section 4 of Neranga Fernando and Bhitali Kousik, *A further study of
polynomial $g_{n,q}$ over finite fields* (`arXiv:2606.01037v1`), introducing the bivariate and
$k$-variate generalizations of Hou's polynomial $g_{n,q}$ on `MvPolynomial σ R` under standard
Lean axioms:

1. **Elementary symmetric expansion of linear shifts (`prod_X_add_C_sum_X_add_C`,
   `esymm_sum_X_add_C_univ`)**: proves $\prod_{a \in K} (T + \sum_i X_i + a) =
   T^q - T + \sum_i (X_i^q - X_i)$ in $(K[X_i]_{i \in \sigma})[T]$ over any finite field $K$ of
   cardinality $q$ together with the coefficient formula Eq. (4.1) for the elementary symmetric
   functions $\sigma_k\bigl((\sum_i X_i + a)_{a \in K}\bigr)$.
2. **Multivariate Hou polynomial, integer Waring lift, Remark 4.1, and functional equations
   (`mvHouPoly`, `mvWaringHouPolyInt`, `mvHouPoly_eq_sum_waring`,
   `sum_pow_sum_X_add_C_eq_bind₁_mvHouPoly`)**: defines $g_{n,q}((X_i)_{i \in \sigma}) =
   g_{n,q}(e_1)$ over any commutative ring $R$ alongside its integer Waring lift in
   $\mathbb{Z}[X_i]_{i \in \sigma}$, proves the explicit Waring sum when $(q : R) = 0$ and
   $n \ge 1$ (for general $\sigma$, `Fin k`, and `Fin 2`), and establishes
   $\sum_{a \in K} (\sum_i X_i + a)^n = g_{n,q}(X_i^q - X_i)$.
3. **Bivariate and $k$-variate recurrence relations (`mvHouPoly_of_lt`, `mvHouPoly_pred`,
   `mvHouPoly_of_ge`, `mvHouPoly_fin_two_recurrence`, `mvHouPoly_fin_recurrence`)**: establishes
   Propositions 4.2 and 4.3.
4. **Formal power series generating functions (`mvHouGenSeries`,
   `isUnit_one_sub_X_pow_sub_sum_mvHouGenDenom`, `mul_mvHouGenSeries`,
   `mvHouGenSeries_eq_neg_X_pow_mul_inv`)**: proves invertibility of
   $1 - Z^{q-1} - \sum_i X_i Z^q$ in `PowerSeries (MvPolynomial σ R)` for $q \ge 2$ and derives
   both linear and rational generating-function identities (Propositions 4.4 and 4.5).
5. **Base-$q$ digit weight formulas and $q$-power shift identities (`sum_digits_eq_sum`,
   `houPoly_of_sum_digits_eq_self`, `mvHouPoly_of_sum_digits_eq_self`,
   `mvHouPoly_fin_two_weight_cases`, `mvHouPoly_fin_weight_cases`, `mvHouPoly_add_pow`,
   `mvHouPoly_fin_two_add_pow`, `mvHouPoly_fin_add_pow`)**: proves univariate Hou Lemma 3.3,
   Lemmas 4.6 and 4.7, and Lemmas 4.8 and 4.9.

## Main declarations

- `Papers.arxiv_2606_01037.mvHouPoly`, `Papers.arxiv_2606_01037.mvWaringHouPolyInt`
- `Papers.arxiv_2606_01037.prod_X_add_C_sum_X_add_C`,
  `Papers.arxiv_2606_01037.esymm_sum_X_add_C_univ`
- `Papers.arxiv_2606_01037.mvHouPoly_eq_sum_waring`,
  `Papers.arxiv_2606_01037.sum_pow_sum_X_add_C_eq_bind₁_mvHouPoly`
- `Papers.arxiv_2606_01037.mvHouPoly_of_lt`, `Papers.arxiv_2606_01037.mvHouPoly_pred`,
  `Papers.arxiv_2606_01037.mvHouPoly_of_ge`
- `Papers.arxiv_2606_01037.mvHouGenSeries`, `Papers.arxiv_2606_01037.mul_mvHouGenSeries`,
  `Papers.arxiv_2606_01037.mvHouGenSeries_eq_neg_X_pow_mul_inv`
- `Papers.arxiv_2606_01037.sum_digits_eq_sum`,
  `Papers.arxiv_2606_01037.mvHouPoly_of_sum_digits_eq_self`,
  `Papers.arxiv_2606_01037.mvHouPoly_add_pow`

## Source correspondence

- `draftMay31.tex` (`arXiv:2606.01037v1`):
  - Section 4.1, lines 451–475 & Eq. (4.1): `prod_sum_X_add_C`, `prod_X_add_C_sum_X_add_C`,
    `esymm_sum_X_add_C_univ`, `esymm_fin_two_X_add_C_univ`.
  - Section 4.1, lines 486–518 & Remark 4.1: `mvHouPoly`, `mvHouPoly_def`,
    `mvWaringHouPolyInt`, `map_mvWaringHouPolyInt_eq_mvHouPoly`, `mvHouPoly_eq_sum_waring`,
    `mvHouPoly_fin_two_eq_sum_waring`, `mvHouPoly_fin_eq_sum_waring`,
    `sum_pow_sum_X_add_C_eq_bind₁_mvHouPoly`, `sum_pow_fin_two_X_add_C_eq_bind₁_mvHouPoly`,
    `sum_pow_fin_X_add_C_eq_bind₁_mvHouPoly`.
  - Section 4.1, Proposition 4.2 (lines 522–531) & Proposition 4.3 (lines 535–544):
    `mvHouPoly_of_lt`, `mvHouPoly_pred`, `mvHouPoly_of_ge`, `mvHouPoly_fin_two_recurrence`,
    `mvHouPoly_fin_recurrence`.
  - Section 4.2, Proposition 4.4 (lines 548–550) & Proposition 4.5 (lines 552–554):
    `mvHouGenSeries`, `isUnit_one_sub_X_pow_sub_sum_mvHouGenDenom`, `mul_mvHouGenSeries`,
    `mvHouGenSeries_eq_neg_X_pow_mul_inv`, `mvHouGenSeries_fin_two_eq_neg_X_pow_mul_inv`,
    `mvHouGenSeries_fin_eq_neg_X_pow_mul_inv`.
  - Section 4.2, Lemma 4.6 (`\label{L1}`, lines 558–585) & Lemma 4.7 (`\label{L6.3}`,
    lines 587–613): `sum_digits_eq_sum`, `houPoly_of_sum_digits_lt`,
    `houPoly_of_sum_digits_eq_pred`, `houPoly_of_sum_digits_eq_self`,
    `mvHouPoly_of_sum_digits_lt`, `mvHouPoly_of_sum_digits_eq_pred`,
    `mvHouPoly_of_sum_digits_eq_self`, `mvHouPoly_fin_two_weight_cases`,
    `mvHouPoly_fin_weight_cases`.
  - Section 4.2, Lemma 4.8 (`\label{L6.4}`, lines 617–619) & Lemma 4.9 (lines 621–623):
    `mvHouPoly_add_pow`, `mvHouPoly_fin_two_add_pow`, `mvHouPoly_fin_add_pow`.

## Formalization Notes

None (in Waring's explicit division formula on lines 488, 492, and 514, $n \ge 1$ avoids the
$l = 0$ denominator when $n = 0$, matching Eq. (1.2) in `Defs.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2606_01037

open Finset
open scoped Polynomial

/-! ### 1. Elementary Symmetric Expansion of Linear Shifts (`Eq. (4.1)`) -/

section ElementarySymmetricShift

private lemma sum_pow_char_pow {ι A : Type*} [CommSemiring A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (s : Finset ι) (f : ι → A) (k : ℕ) :
    (∑ i ∈ s, f i) ^ p ^ k = ∑ i ∈ s, f i ^ p ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, add_pow_char_pow, ih, Finset.sum_insert ha]

private lemma prod_X_add_C_univ_eq_X_pow_card_sub_X (K : Type*) [Field K] [Fintype K] :
    ∏ a : K, (Polynomial.X + Polynomial.C a : K[X]) =
      Polynomial.X ^ Fintype.card K - Polynomial.X := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hmonic_lhs : (∏ a : K, (Polynomial.X + Polynomial.C a : K[X])).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_add_C a
  have hmonic_rhs : (Polynomial.X ^ Fintype.card K - Polynomial.X : K[X]).Monic :=
    Polynomial.monic_X_pow_sub (Polynomial.degree_X_le.trans_lt (by exact_mod_cast hq))
  have hdeg_lhs :
      (∏ a : K, (Polynomial.X + Polynomial.C a : K[X])).natDegree = Fintype.card K := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_add_C a]
    simp
  have hdeg_rhs : (Polynomial.X ^ Fintype.card K - Polynomial.X : K[X]).natDegree =
      Fintype.card K :=
    Polynomial.natDegree_X_pow_sub_X hq
  have hdvd : (Polynomial.X ^ Fintype.card K - Polynomial.X : K[X]) ∣
      ∏ a : K, (Polynomial.X + Polynomial.C a : K[X]) := by
    rw [FiniteField.X_pow_card_sub_X_dvd_iff_forall_eval_eq_zero]
    intro x
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (-x)) (by simp)
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonic_rhs hmonic_lhs hdvd (by omega)

private lemma sum_X_pow_card_eq (σ K : Type*) [Fintype σ] [Field K] [Fintype K] :
    (∑ i : σ, (MvPolynomial.X i : MvPolynomial σ K)) ^ Fintype.card K =
      ∑ i : σ, MvPolynomial.X i ^ Fintype.card K := by
  obtain ⟨m, hp, hcard⟩ := FiniteField.card K (ringChar K)
  have : Fact (ringChar K).Prime := ⟨hp⟩
  have : CharP (MvPolynomial σ K) (ringChar K) :=
    (RingHom.charP_iff MvPolynomial.C (MvPolynomial.C_injective σ K) (ringChar K)).mp
      inferInstance
  rw [hcard, sum_pow_char_pow (ringChar K)]

/-- Over any finite field $K$ of cardinality $q = |K|$, the product of all $K$-translates of
$\sum_{i \in \sigma} X_i$ in `MvPolynomial σ K` equals $\sum_{i \in \sigma} (X_i^q - X_i)$. -/
theorem prod_sum_X_add_C (σ K : Type*) [Fintype σ] [Field K] [Fintype K] :
    ∏ a : K, (∑ i : σ, MvPolynomial.X i + MvPolynomial.C a) =
      ∑ i : σ, (MvPolynomial.X i ^ Fintype.card K - MvPolynomial.X i) := by
  set u : MvPolynomial σ K := ∑ i : σ, MvPolynomial.X i
  have heval := congrArg (Polynomial.aeval u) (prod_X_add_C_univ_eq_X_pow_card_sub_X K)
  simp only [map_prod, map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq] at heval
  rw [heval, sum_X_pow_card_eq, Finset.sum_sub_distrib]

/-- Over a finite field $K$ of cardinality $q = |K|$, in `(MvPolynomial σ K)[X]`,
$\prod_{a \in K} \bigl(T + (\sum_{i \in \sigma} X_i + a)\bigr) =
T^q - T + \sum_{i \in \sigma} (X_i^q - X_i)$. -/
theorem prod_X_add_C_sum_X_add_C (σ K : Type*) [Fintype σ] [Field K] [Fintype K] :
    ∏ a : K,
      (Polynomial.X +
        Polynomial.C (∑ i : σ, MvPolynomial.X i + MvPolynomial.C a) : (MvPolynomial σ K)[X]) =
      Polynomial.X ^ Fintype.card K - Polynomial.X +
        Polynomial.C (∑ i : σ, (MvPolynomial.X i ^ Fintype.card K - MvPolynomial.X i)) := by
  set u : (MvPolynomial σ K)[X] :=
    Polynomial.X + Polynomial.C (∑ i : σ, MvPolynomial.X i)
  let φ : K →+* (MvPolynomial σ K)[X] := Polynomial.C.comp MvPolynomial.C
  have heval := congrArg (Polynomial.eval₂RingHom φ u)
    (prod_X_add_C_univ_eq_X_pow_card_sub_X K)
  have hprod :
      Polynomial.eval₂RingHom φ u (∏ a : K, (Polynomial.X + Polynomial.C a : K[X])) =
        ∏ a : K, (Polynomial.X +
          Polynomial.C (∑ i : σ, MvPolynomial.X i + MvPolynomial.C a)) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [u, φ, add_assoc]
  rw [← hprod, heval, map_sub, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  obtain ⟨m, hp, hcard⟩ := FiniteField.card K (ringChar K)
  have : Fact (ringChar K).Prime := ⟨hp⟩
  have hchar1 : CharP (MvPolynomial σ K) (ringChar K) :=
    (RingHom.charP_iff MvPolynomial.C (MvPolynomial.C_injective σ K) (ringChar K)).mp
      inferInstance
  have hchar2 : CharP (MvPolynomial σ K)[X] (ringChar K) :=
    (RingHom.charP_iff Polynomial.C Polynomial.C_injective (ringChar K)).mp hchar1
  have hu_pow : u ^ Fintype.card K =
      Polynomial.X ^ Fintype.card K +
        Polynomial.C (∑ i : σ, MvPolynomial.X i ^ Fintype.card K) := by
    rw [hcard, add_pow_char_pow, ← Polynomial.C_pow, ← hcard, sum_X_pow_card_eq]
  rw [hu_pow]
  simp only [u, Finset.sum_sub_distrib, map_sub]
  ring

/-- Explicit formula for the $k$-th elementary symmetric function of the family
$(\sum_{i \in \sigma} X_i + a)_{a \in K}$ over a finite field $K$ of cardinality $q = |K|$:
equal to $1$ for $k = 0$, $-1$ for $k = q - 1$, $\sum_{i \in \sigma} (X_i^q - X_i)$ for $k = q$,
and $0$ otherwise. -/
theorem esymm_sum_X_add_C_univ (σ K : Type*) [Fintype σ] [Field K] [Fintype K] (k : ℕ) :
    (((Finset.univ : Finset K).val.map
        fun a : K ↦ ∑ i : σ, MvPolynomial.X i + MvPolynomial.C a).esymm k) =
      if k = 0 then 1
      else if k = Fintype.card K - 1 then -1
      else if k = Fintype.card K then
        ∑ i : σ, (MvPolynomial.X i ^ Fintype.card K - MvPolynomial.X i)
      else 0 := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  set r : K → MvPolynomial σ K := fun a ↦ ∑ i : σ, MvPolynomial.X i + MvPolynomial.C a
  have hcard_univ : ((Finset.univ : Finset K).val).card = Fintype.card K := Finset.card_univ
  by_cases hgt : Fintype.card K < k
  · rw [Multiset.esymm_of_card_lt (by simp [hgt]), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · have hle : k ≤ Fintype.card K := by omega
    have hsub_le : Fintype.card K - k ≤ ((Finset.univ : Finset K).val).card := by
      rw [hcard_univ]; omega
    have hvieta := Multiset.prod_X_add_C_coeff' (Finset.univ : Finset K).val r hsub_le
    rw [hcard_univ, show Fintype.card K - (Fintype.card K - k) = k by omega] at hvieta
    rw [← hvieta]
    change (∏ a : K, (Polynomial.X + Polynomial.C (r a))).coeff (Fintype.card K - k) = _
    rw [prod_X_add_C_sum_X_add_C σ K]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    by_cases hk0 : k = 0
    · subst hk0
      rw [Nat.sub_zero, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl]
      ring
    · rw [ite_eq_right hk0]
      by_cases hkp : k = Fintype.card K - 1
      · rw [ite_eq_left hkp, show Fintype.card K - k = 1 by omega, ite_eq_right (by omega),
          ite_eq_left rfl, ite_eq_right one_ne_zero]
        ring
      · rw [ite_eq_right hkp]
        by_cases hkq : k = Fintype.card K
        · rw [ite_eq_left hkq, hkq, Nat.sub_self, ite_eq_right (by omega)]
          simp
        · rw [ite_eq_right hkq, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
          ring

/-- Bivariate specialization of `esymm_sum_X_add_C_univ` on `MvPolynomial (Fin 2) K`. -/
theorem esymm_fin_two_X_add_C_univ (K : Type*) [Field K] [Fintype K] (k : ℕ) :
    (((Finset.univ : Finset K).val.map
        fun a : K ↦ MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 + MvPolynomial.C a).esymm k) =
      if k = 0 then 1
      else if k = Fintype.card K - 1 then -1
      else if k = Fintype.card K then
        (MvPolynomial.X 0 ^ Fintype.card K - MvPolynomial.X 0) +
          (MvPolynomial.X 1 ^ Fintype.card K - MvPolynomial.X 1)
      else 0 := by
  have hfun :
      (fun a : K ↦ ∑ i : Fin 2, MvPolynomial.X i + MvPolynomial.C a) =
        fun a : K ↦ MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 + MvPolynomial.C a := by
    ext a
    rw [Fin.sum_univ_two]
  rw [← hfun, esymm_sum_X_add_C_univ (Fin 2) K k, Fin.sum_univ_two]

end ElementarySymmetricShift

/-! ### 2. Multivariate Hou Polynomial, Waring Lift, and Remark 4.1 -/

section MultivariateHouPoly

/-- The multivariate Hou polynomial $g_{n,q}((X_i)_{i \in \sigma}) \in R[X_i]_{i \in \sigma}$
over a commutative ring $R$, defined as the composition $g_{n,q}(X) \circ e_1$ of the univariate
polynomial `houPoly R q n` with the first elementary symmetric polynomial
`MvPolynomial.esymm σ R 1`. -/
noncomputable def mvHouPoly (σ R : Type*) [Fintype σ] [CommRing R] (q n : ℕ) :
    MvPolynomial σ R :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.esymm σ R 1) (houPoly R q n)

/-- Definitional unfolding of `mvHouPoly`. -/
theorem mvHouPoly_def (σ R : Type*) [Fintype σ] [CommRing R] (q n : ℕ) :
    mvHouPoly σ R q n =
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.esymm σ R 1) (houPoly R q n) :=
  rfl

/-- `mvHouPoly` expressed via `Polynomial.aeval` at `MvPolynomial.esymm σ R 1`. -/
theorem mvHouPoly_eq_aeval (σ R : Type*) [Fintype σ] [CommRing R] (q n : ℕ) :
    mvHouPoly σ R q n = Polynomial.aeval (MvPolynomial.esymm σ R 1) (houPoly R q n) := by
  rw [mvHouPoly_def, Polynomial.aeval_def]
  rfl

/-- `mvHouPoly` expressed by evaluating `houPoly R q n` at $\sum_{i \in \sigma} X_i$. -/
theorem mvHouPoly_eq_eval₂_sum_X (σ R : Type*) [Fintype σ] [CommRing R] (q n : ℕ) :
    mvHouPoly σ R q n =
      Polynomial.eval₂ MvPolynomial.C (∑ i : σ, MvPolynomial.X i) (houPoly R q n) := by
  rw [mvHouPoly_def, MvPolynomial.esymm_one]

@[simp]
theorem eval_mvHouPoly {σ R : Type*} [Fintype σ] [CommRing R] (q n : ℕ) (x : σ → R) :
    MvPolynomial.eval x (mvHouPoly σ R q n) = (houPoly R q n).eval (∑ i : σ, x i) := by
  rw [mvHouPoly_eq_aeval]
  have hcomp :
      (MvPolynomial.eval x).comp
          (Polynomial.aeval (MvPolynomial.esymm σ R 1) : R[X] →ₐ[R] MvPolynomial σ R).toRingHom =
        Polynomial.evalRingHom (∑ i : σ, x i) := by
    apply Polynomial.ringHom_ext'
    · ext r
      simp
    · simp [MvPolynomial.esymm_one]
  exact RingHom.congr_fun hcomp (houPoly R q n)

/-- Evaluating `mvHouPoly` in an $R$-algebra $S$ evaluates `houPoly R q n` at $\sum_i x_i$. -/
theorem aeval_mvHouPoly {σ R S : Type*} [Fintype σ] [CommRing R] [CommRing S] [Algebra R S]
    (q n : ℕ) (x : σ → S) :
    MvPolynomial.aeval x (mvHouPoly σ R q n) =
      Polynomial.aeval (∑ i : σ, x i) (houPoly R q n) := by
  rw [mvHouPoly_eq_aeval]
  have hcomp :
      (MvPolynomial.aeval x).comp (Polynomial.aeval (MvPolynomial.esymm σ R 1)) =
        Polynomial.aeval (∑ i : σ, x i) := by
    apply Polynomial.algHom_ext
    simp [MvPolynomial.esymm_one]
  exact AlgHom.congr_fun hcomp (houPoly R q n)

/-- Substituting polynomials `f : σ → MvPolynomial τ R` into `mvHouPoly` evaluates `houPoly R q n`
at $\sum_{i \in \sigma} f(i)$. -/
theorem bind₁_mvHouPoly {σ τ R : Type*} [Fintype σ] [CommRing R] (q n : ℕ)
    (f : σ → MvPolynomial τ R) :
    MvPolynomial.bind₁ f (mvHouPoly σ R q n) =
      Polynomial.eval₂ MvPolynomial.C (∑ i : σ, f i) (houPoly R q n) := by
  rw [← MvPolynomial.aeval_eq_bind₁, aeval_mvHouPoly, Polynomial.aeval_def]
  rfl

/-- `mvHouPoly` commutes with ring homomorphisms $R \to+* S$. -/
theorem map_mvHouPoly {σ R S : Type*} [Fintype σ] [CommRing R] [CommRing S] (f : R →+* S)
    (q n : ℕ) :
    MvPolynomial.map f (mvHouPoly σ R q n) = mvHouPoly σ S q n := by
  rw [mvHouPoly_def, mvHouPoly_def, Polynomial.hom_eval₂, MvPolynomial.map_comp_C,
    MvPolynomial.map_esymm, ← map_houPoly f q n, Polynomial.eval₂_map]

/-- `mvHouPoly` commutes with variable equivalences $\sigma \simeq \tau$. -/
theorem rename_mvHouPoly {σ τ R : Type*} [Fintype σ] [Fintype τ] [CommRing R] (e : σ ≃ τ)
    (q n : ℕ) :
    MvPolynomial.rename e (mvHouPoly σ R q n) = mvHouPoly τ R q n := by
  rw [mvHouPoly_eq_aeval, mvHouPoly_eq_aeval]
  have hcomp :
      (MvPolynomial.rename e).comp (Polynomial.aeval (MvPolynomial.esymm σ R 1)) =
        Polynomial.aeval (MvPolynomial.esymm τ R 1) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, Polynomial.aeval_X, Polynomial.aeval_X, MvPolynomial.rename_esymm]
  exact AlgHom.congr_fun hcomp (houPoly R q n)

/-- Integer Waring lift of the multivariate Hou polynomial in $\mathbb{Z}[X_i]_{i \in \sigma}$,
defined by evaluating `waringHouPolyInt q n` at `MvPolynomial.esymm σ ℤ 1`. -/
noncomputable def mvWaringHouPolyInt (σ : Type*) [Fintype σ] (q n : ℕ) : MvPolynomial σ ℤ :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.esymm σ ℤ 1) (waringHouPolyInt q n)

/-- Definitional unfolding of `mvWaringHouPolyInt`. -/
theorem mvWaringHouPolyInt_def (σ : Type*) [Fintype σ] (q n : ℕ) :
    mvWaringHouPolyInt σ q n =
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.esymm σ ℤ 1) (waringHouPolyInt q n) :=
  rfl

/-- Explicit Waring expansion of `mvWaringHouPolyInt σ q n` in $\mathbb{Z}[X_i]_{i \in \sigma}$
for $q \ge 2$ and $n \ge 1$. -/
theorem mvWaringHouPolyInt_eq_sum_waring (σ : Type*) [Fintype σ] {q n : ℕ} (hq : 2 ≤ q)
    (hn : 1 ≤ n) :
    mvWaringHouPolyInt σ q n =
      ∑ l ∈ Finset.Icc ((n + q - 1) / q) (n / (q - 1)),
        ((n * l.choose (n - l * (q - 1)) / l : ℕ) : ℤ) •
          (MvPolynomial.esymm σ ℤ 1) ^ (n - l * (q - 1)) := by
  have haeval : mvWaringHouPolyInt σ q n =
      Polynomial.aeval (MvPolynomial.esymm σ ℤ 1) (waringHouPolyInt q n) := by
    rw [mvWaringHouPolyInt_def, Polynomial.aeval_def]
    rfl
  rw [haeval, waringHouPolyInt_def, ite_eq_right (by omega), map_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  have hl1 : 1 ≤ l := le_trans ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega)) hl.1
  have hmul_le : l * (q - 1) ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hl.2
  rw [waringHouCoeff_eq_mul_choose_div hl1 hmul_le, map_zsmul, map_pow, Polynomial.aeval_X]

/-- Reducing `mvWaringHouPolyInt σ q n` modulo $q$ into any commutative ring $R$ with
$(q : R) = 0$ ($q \ge 2$) recovers `mvHouPoly σ R q n` for every $n \ge 0$. -/
theorem map_mvWaringHouPolyInt_eq_mvHouPoly (σ : Type*) [Fintype σ] {R : Type*} [CommRing R]
    {q : ℕ} (hq : 2 ≤ q) (hq0 : (q : R) = 0) (n : ℕ) :
    MvPolynomial.map (Int.castRingHom R) (mvWaringHouPolyInt σ q n) = mvHouPoly σ R q n := by
  rw [mvWaringHouPolyInt_def, mvHouPoly_def, Polynomial.hom_eval₂, MvPolynomial.map_comp_C,
    MvPolynomial.map_esymm, ← map_waringHouPolyInt_eq_houPoly hq hq0 n, Polynomial.eval₂_map]

/-- **Multivariate Waring's formula**: over any commutative ring $R$ in which $(q : R) = 0$
($q \ge 2$) and $n \ge 1$,
$g_{n,q}((X_i)_{i \in \sigma}) = \sum_{\lceil n/q \rceil \le l \le \lfloor n/(q-1) \rfloor}
\frac{n}{l} \binom{l}{n - l(q - 1)} e_1((X_i)_{i \in \sigma})^{n - l(q - 1)}$. -/
theorem mvHouPoly_eq_sum_waring (σ : Type*) [Fintype σ] {R : Type*} [CommRing R] {q n : ℕ}
    (hq : 2 ≤ q) (hq0 : (q : R) = 0) (hn : 1 ≤ n) :
    mvHouPoly σ R q n =
      ∑ l ∈ Finset.Icc ((n + q - 1) / q) (n / (q - 1)),
        ((n * l.choose (n - l * (q - 1)) / l : ℕ) : R) •
          (MvPolynomial.esymm σ R 1) ^ (n - l * (q - 1)) := by
  rw [mvHouPoly_eq_aeval, houPoly_eq_sum_waring hq hq0 hn, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, map_pow, Polynomial.aeval_X, ← Algebra.smul_def]

/-- Bivariate specialization of `mvHouPoly_eq_sum_waring` on `MvPolynomial (Fin 2) R`. -/
theorem mvHouPoly_fin_two_eq_sum_waring {R : Type*} [CommRing R] {q n : ℕ} (hq : 2 ≤ q)
    (hq0 : (q : R) = 0) (hn : 1 ≤ n) :
    mvHouPoly (Fin 2) R q n =
      ∑ l ∈ Finset.Icc ((n + q - 1) / q) (n / (q - 1)),
        ((n * l.choose (n - l * (q - 1)) / l : ℕ) : R) •
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) ^ (n - l * (q - 1)) := by
  rw [mvHouPoly_eq_sum_waring (Fin 2) hq hq0 hn]
  simp [MvPolynomial.esymm_one, Fin.sum_univ_two]

/-- $k$-variate specialization of `mvHouPoly_eq_sum_waring` on `MvPolynomial (Fin k) R`. -/
theorem mvHouPoly_fin_eq_sum_waring (k : ℕ) {R : Type*} [CommRing R] {q n : ℕ} (hq : 2 ≤ q)
    (hq0 : (q : R) = 0) (hn : 1 ≤ n) :
    mvHouPoly (Fin k) R q n =
      ∑ l ∈ Finset.Icc ((n + q - 1) / q) (n / (q - 1)),
        ((n * l.choose (n - l * (q - 1)) / l : ℕ) : R) •
          (MvPolynomial.esymm (Fin k) R 1) ^ (n - l * (q - 1)) :=
  mvHouPoly_eq_sum_waring (Fin k) hq hq0 hn

/-- **Multivariate functional equation of $g_{n,q}$**: over any finite field $K$ of cardinality
$q = |K|$, $\sum_{a \in K} (\sum_{i \in \sigma} X_i + a)^n =
g_{n,q}\bigl((X_i^q - X_i)_{i \in \sigma}\bigr)$ in `MvPolynomial σ K`. -/
theorem sum_pow_sum_X_add_C_eq_bind₁_mvHouPoly (σ K : Type*) [Fintype σ] [Field K] [Fintype K]
    (n : ℕ) :
    ∑ a : K, (∑ i : σ, MvPolynomial.X i + MvPolynomial.C a) ^ n =
      MvPolynomial.bind₁ (fun i : σ ↦ MvPolynomial.X i ^ Fintype.card K - MvPolynomial.X i)
        (mvHouPoly σ K (Fintype.card K) n) := by
  set u : MvPolynomial σ K := ∑ i : σ, MvPolynomial.X i
  have heval := congrArg (Polynomial.aeval u) (sum_X_add_C_pow_eq_houPoly_comp K n)
  simp only [map_sum, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.aeval_comp, map_sub, MvPolynomial.algebraMap_eq] at heval
  rw [heval, bind₁_mvHouPoly, Polynomial.aeval_def, MvPolynomial.algebraMap_eq,
    sum_X_pow_card_eq, Finset.sum_sub_distrib]

/-- Bivariate functional equation $\sum_{a \in K} (X_0 + X_1 + a)^n =
g_{n,q}(X_0^q - X_0, X_1^q - X_1)$ over a finite field $K$ of cardinality $q = |K|$. -/
theorem sum_pow_fin_two_X_add_C_eq_bind₁_mvHouPoly (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    ∑ a : K, (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 + MvPolynomial.C a) ^ n =
      MvPolynomial.bind₁ (fun i : Fin 2 ↦ MvPolynomial.X i ^ Fintype.card K - MvPolynomial.X i)
        (mvHouPoly (Fin 2) K (Fintype.card K) n) := by
  simpa [Fin.sum_univ_two] using sum_pow_sum_X_add_C_eq_bind₁_mvHouPoly (Fin 2) K n

/-- $k$-variate functional equation $\sum_{a \in K} (\sum_{i < k} X_i + a)^n =
g_{n,q}(X_0^q - X_0, \dots, X_{k-1}^q - X_{k-1})$ over a finite field $K$. -/
theorem sum_pow_fin_X_add_C_eq_bind₁_mvHouPoly (k : ℕ) (K : Type*) [Field K] [Fintype K]
    (n : ℕ) :
    ∑ a : K, (∑ i : Fin k, MvPolynomial.X i + MvPolynomial.C a) ^ n =
      MvPolynomial.bind₁ (fun i : Fin k ↦ MvPolynomial.X i ^ Fintype.card K - MvPolynomial.X i)
        (mvHouPoly (Fin k) K (Fintype.card K) n) :=
  sum_pow_sum_X_add_C_eq_bind₁_mvHouPoly (Fin k) K n

end MultivariateHouPoly

/-! ### 3. Bivariate and $k$-Variate Recurrence Relations (Propositions 4.2 & 4.3) -/

section MultivariateRecurrence

@[simp]
theorem mvHouPoly_of_lt {σ R : Type*} [Fintype σ] [CommRing R] {q n : ℕ} (h : n + 1 < q) :
    mvHouPoly σ R q n = 0 := by
  rw [mvHouPoly_eq_aeval, houPoly_of_lt h, map_zero]

@[simp]
theorem mvHouPoly_pred {σ R : Type*} [Fintype σ] [CommRing R] {q : ℕ} (hq : 1 ≤ q) :
    mvHouPoly σ R q (q - 1) = -1 := by
  rw [mvHouPoly_eq_aeval, houPoly_pred hq, map_neg, map_one]

@[simp]
theorem mvHouPoly_of_ge {σ R : Type*} [Fintype σ] [CommRing R] {q n : ℕ} (hq : 2 ≤ q)
    (hn : q ≤ n) :
    mvHouPoly σ R q n =
      MvPolynomial.esymm σ R 1 * mvHouPoly σ R q (n - q) + mvHouPoly σ R q (n - q + 1) := by
  rw [mvHouPoly_eq_aeval, houPoly_of_ge hq hn, map_add, map_mul, Polynomial.aeval_X,
    ← mvHouPoly_eq_aeval, ← mvHouPoly_eq_aeval]

/-- Complete three-branch recurrence relation for the bivariate polynomial
`mvHouPoly (Fin 2) R q n` when $q \ge 2$. -/
theorem mvHouPoly_fin_two_recurrence (R : Type*) [CommRing R] {q : ℕ} (hq : 2 ≤ q) :
    (∀ n : ℕ, n + 1 < q → mvHouPoly (Fin 2) R q n = 0) ∧
      mvHouPoly (Fin 2) R q (q - 1) = -1 ∧
      ∀ n : ℕ, q ≤ n →
        mvHouPoly (Fin 2) R q n =
          MvPolynomial.esymm (Fin 2) R 1 * mvHouPoly (Fin 2) R q (n - q) +
            mvHouPoly (Fin 2) R q (n - q + 1) :=
  ⟨fun _ hn ↦ mvHouPoly_of_lt hn, mvHouPoly_pred (by omega), fun _ hn ↦ mvHouPoly_of_ge hq hn⟩

/-- Complete three-branch recurrence relation for the $k$-variate polynomial
`mvHouPoly (Fin k) R q n` when $q \ge 2$. -/
theorem mvHouPoly_fin_recurrence (k : ℕ) (R : Type*) [CommRing R] {q : ℕ} (hq : 2 ≤ q) :
    (∀ n : ℕ, n + 1 < q → mvHouPoly (Fin k) R q n = 0) ∧
      mvHouPoly (Fin k) R q (q - 1) = -1 ∧
      ∀ n : ℕ, q ≤ n →
        mvHouPoly (Fin k) R q n =
          MvPolynomial.esymm (Fin k) R 1 * mvHouPoly (Fin k) R q (n - q) +
            mvHouPoly (Fin k) R q (n - q + 1) :=
  ⟨fun _ hn ↦ mvHouPoly_of_lt hn, mvHouPoly_pred (by omega), fun _ hn ↦ mvHouPoly_of_ge hq hn⟩

end MultivariateRecurrence

/-! ### 4. Generating Functions in Formal Power Series (Propositions 4.4 & 4.5) -/

section GeneratingFunctions

/-- The formal power series generating function $\sum_{n \ge 0} g_{n,q}((X_i)_{i \in \sigma}) Z^n$
in `PowerSeries (MvPolynomial σ R)`. -/
noncomputable def mvHouGenSeries (σ R : Type*) [Fintype σ] [CommRing R] (q : ℕ) :
    PowerSeries (MvPolynomial σ R) :=
  PowerSeries.mk fun n ↦ mvHouPoly σ R q n

/-- Definitional unfolding of `mvHouGenSeries`. -/
theorem mvHouGenSeries_def (σ R : Type*) [Fintype σ] [CommRing R] (q : ℕ) :
    mvHouGenSeries σ R q = PowerSeries.mk fun n ↦ mvHouPoly σ R q n :=
  rfl

@[simp]
theorem coeff_mvHouGenSeries {σ R : Type*} [Fintype σ] [CommRing R] (q n : ℕ) :
    PowerSeries.coeff n (mvHouGenSeries σ R q) = mvHouPoly σ R q n :=
  PowerSeries.coeff_mk n _

/-- For $q \ge 2$, the denominator power series $1 - Z^{q-1} - \sum_{i \in \sigma} X_i Z^q$ has
constant coefficient $1$ and is therefore a unit in `PowerSeries (MvPolynomial σ R)`. -/
theorem isUnit_one_sub_X_pow_sub_sum_mvHouGenDenom (σ R : Type*) [Fintype σ] [CommRing R]
    {q : ℕ} (hq : 2 ≤ q) :
    IsUnit
      ((1 : PowerSeries (MvPolynomial σ R)) - PowerSeries.X ^ (q - 1) -
        ∑ i : σ, PowerSeries.C (MvPolynomial.X i) * PowerSeries.X ^ q) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp only [map_sub, map_one, map_pow, map_sum, map_mul, PowerSeries.constantCoeff_X,
    zero_pow (by omega : q - 1 ≠ 0), zero_pow (by omega : q ≠ 0), mul_zero,
    Finset.sum_const_zero, sub_zero]
  exact isUnit_one

/-- Linear generating-function identity
$(1 - Z^{q-1} - \sum_{i \in \sigma} X_i Z^q) \sum_{n \ge 0} g_{n,q}((X_i)) Z^n = -Z^{q-1}$ in
`PowerSeries (MvPolynomial σ R)` for $q \ge 2$. -/
theorem mul_mvHouGenSeries (σ R : Type*) [Fintype σ] [CommRing R] {q : ℕ} (hq : 2 ≤ q) :
    ((1 : PowerSeries (MvPolynomial σ R)) - PowerSeries.X ^ (q - 1) -
        ∑ i : σ, PowerSeries.C (MvPolynomial.X i) * PowerSeries.X ^ q) *
      mvHouGenSeries σ R q = -PowerSeries.X ^ (q - 1) := by
  have hsum_term :
      (∑ i : σ,
        PowerSeries.C (MvPolynomial.X i : MvPolynomial σ R) * PowerSeries.X ^ q) =
        PowerSeries.C (MvPolynomial.esymm σ R 1) * PowerSeries.X ^ q := by
    rw [MvPolynomial.esymm_one, map_sum, Finset.sum_mul]
  rw [hsum_term]
  ext n
  rw [sub_mul, sub_mul, one_mul, mul_assoc, map_sub, map_sub, map_neg,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow, coeff_mvHouGenSeries]
  by_cases hlt : n + 1 < q
  · rw [mvHouPoly_of_lt hlt, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp
  · by_cases heq : n = q - 1
    · subst heq
      rw [mvHouPoly_pred (by omega), ite_eq_left le_rfl, Nat.sub_self, coeff_mvHouGenSeries,
        mvHouPoly_of_lt (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      simp
    · have hge : q ≤ n := by omega
      rw [mvHouPoly_of_ge hq hge, ite_eq_left (by omega), ite_eq_left hge,
        coeff_mvHouGenSeries, coeff_mvHouGenSeries,
        show n - (q - 1) = n - q + 1 by omega, ite_eq_right heq, neg_zero,
        add_sub_cancel_right, sub_self]

/-- Unit-witness formulation of the formal power series generating function for
`mvHouGenSeries σ R q` ($q \ge 2$) using the explicit `Units` inverse
`((isUnit_one_sub_X_pow_sub_sum_mvHouGenDenom σ R hq).unit⁻¹).val`. -/
theorem mvHouGenSeries_eq_neg_X_pow_mul_unit_inv (σ R : Type*) [Fintype σ] [CommRing R] {q : ℕ}
    (hq : 2 ≤ q) :
    mvHouGenSeries σ R q =
      (-(PowerSeries.X ^ (q - 1))) *
        ((isUnit_one_sub_X_pow_sub_sum_mvHouGenDenom σ R hq).unit⁻¹).val := by
  set u := (isUnit_one_sub_X_pow_sub_sum_mvHouGenDenom σ R hq).unit
  have hu_val :
      u.val =
        (1 : PowerSeries (MvPolynomial σ R)) - PowerSeries.X ^ (q - 1) -
          ∑ i : σ, PowerSeries.C (MvPolynomial.X i) * PowerSeries.X ^ q :=
    IsUnit.unit_spec _
  calc mvHouGenSeries σ R q
      = mvHouGenSeries σ R q * (u.val * (u⁻¹).val) := by
            rw [Units.mul_inv, mul_one]
    _ = (u.val * mvHouGenSeries σ R q) * (u⁻¹).val := by ring
    _ = (-(PowerSeries.X ^ (q - 1))) * (u⁻¹).val := by
          rw [hu_val, mul_mvHouGenSeries σ R hq]

/-- Rational generating-function formula $\sum_{n \ge 0} g_{n,q}((X_i)_{i \in \sigma}) Z^n =
(-Z^{q-1}) (1 - Z^{q-1} - \sum_{i \in \sigma} X_i Z^q)^{-1}$ in `PowerSeries (MvPolynomial σ R)`
for $q \ge 2$ (expressed via `Ring.inverse` of the unit denominator). -/
theorem mvHouGenSeries_eq_neg_X_pow_mul_inv (σ R : Type*) [Fintype σ] [CommRing R] {q : ℕ}
    (hq : 2 ≤ q) :
    mvHouGenSeries σ R q =
      (-(PowerSeries.X ^ (q - 1))) *
        Ring.inverse
          ((1 : PowerSeries (MvPolynomial σ R)) - PowerSeries.X ^ (q - 1) -
            ∑ i : σ, PowerSeries.C (MvPolynomial.X i) * PowerSeries.X ^ q) := by
  have hu := isUnit_one_sub_X_pow_sub_sum_mvHouGenDenom σ R hq
  conv_rhs => rw [← hu.unit_spec, Ring.inverse_unit]
  exact mvHouGenSeries_eq_neg_X_pow_mul_unit_inv σ R hq

/-- Bivariate formal power series generating function for `mvHouPoly (Fin 2) R q` ($q \ge 2$). -/
theorem mvHouGenSeries_fin_two_eq_neg_X_pow_mul_inv (R : Type*) [CommRing R] {q : ℕ}
    (hq : 2 ≤ q) :
    (1 - PowerSeries.X ^ (q - 1) -
        PowerSeries.C (MvPolynomial.X (0 : Fin 2)) * PowerSeries.X ^ q -
        PowerSeries.C (MvPolynomial.X 1) * PowerSeries.X ^ q) *
        mvHouGenSeries (Fin 2) R q = -(PowerSeries.X ^ (q - 1)) ∧
      mvHouGenSeries (Fin 2) R q =
        (-(PowerSeries.X ^ (q - 1))) *
          Ring.inverse
            ((1 : PowerSeries (MvPolynomial (Fin 2) R)) - PowerSeries.X ^ (q - 1) -
              PowerSeries.C (MvPolynomial.X 0) * PowerSeries.X ^ q -
              PowerSeries.C (MvPolynomial.X 1) * PowerSeries.X ^ q) := by
  have hden :
      ((1 : PowerSeries (MvPolynomial (Fin 2) R)) - PowerSeries.X ^ (q - 1) -
          ∑ i : Fin 2, PowerSeries.C (MvPolynomial.X i) * PowerSeries.X ^ q) =
        1 - PowerSeries.X ^ (q - 1) -
          PowerSeries.C (MvPolynomial.X 0) * PowerSeries.X ^ q -
          PowerSeries.C (MvPolynomial.X 1) * PowerSeries.X ^ q := by
    rw [Fin.sum_univ_two, sub_add_eq_sub_sub]
  exact ⟨hden ▸ mul_mvHouGenSeries (Fin 2) R hq,
    hden ▸ mvHouGenSeries_eq_neg_X_pow_mul_inv (Fin 2) R hq⟩

/-- $k$-variate formal power series generating function for `mvHouPoly (Fin k) R q`
($q \ge 2$). -/
theorem mvHouGenSeries_fin_eq_neg_X_pow_mul_inv (k : ℕ) (R : Type*) [CommRing R] {q : ℕ}
    (hq : 2 ≤ q) :
    ((1 : PowerSeries (MvPolynomial (Fin k) R)) - PowerSeries.X ^ (q - 1) -
        ∑ i : Fin k, PowerSeries.C (MvPolynomial.X i) * PowerSeries.X ^ q) *
        mvHouGenSeries (Fin k) R q = -(PowerSeries.X ^ (q - 1)) ∧
      mvHouGenSeries (Fin k) R q =
        (-(PowerSeries.X ^ (q - 1))) *
          Ring.inverse
            ((1 : PowerSeries (MvPolynomial (Fin k) R)) - PowerSeries.X ^ (q - 1) -
              ∑ i : Fin k, PowerSeries.C (MvPolynomial.X i) * PowerSeries.X ^ q) :=
  ⟨mul_mvHouGenSeries (Fin k) R hq, mvHouGenSeries_eq_neg_X_pow_mul_inv (Fin k) R hq⟩

end GeneratingFunctions

/-! ### 5. Base-$q$ Digit Weight Formulas (Hou Lemma 3.3 and Lemmas 4.6 & 4.7) -/

section DigitWeightFormulas

/-- For any base-$q$ digit tuple $\alpha : \mathrm{Fin}(t + 1) \to \mathbb{N}$ ($q \ge 2$) with
$\alpha_j \le q - 1$ and $n = \sum_{j=0}^t \alpha_j q^j$, the base-$q$ digit weight
`(Nat.digits q n).sum` equals $\sum_{j=0}^t \alpha_j$. -/
theorem sum_digits_eq_sum {q t : ℕ} (hq : 2 ≤ q) {α : Fin (t + 1) → ℕ}
    (hα : ∀ j : Fin (t + 1), α j ≤ q - 1) {n : ℕ}
    (hn : n = ∑ j : Fin (t + 1), α j * q ^ (j : ℕ)) :
    (Nat.digits q n).sum = ∑ j : Fin (t + 1), α j := by
  induction t generalizing n with
  | zero =>
    rw [Fin.sum_univ_one] at hn ⊢
    simp only [Fin.val_zero, pow_zero, mul_one] at hn
    subst hn
    by_cases h0 : α 0 = 0
    · simp [h0]
    · have hlt : α 0 < q := by have := hα 0; omega
      rw [Nat.digits_of_lt q (α 0) h0 hlt, List.sum_singleton]
  | succ t ih =>
    have hsplit :
        ∑ j : Fin (t + 2), α j * q ^ (j : ℕ) =
          α 0 + q * ∑ j : Fin (t + 1), α j.succ * q ^ (j : ℕ) := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, pow_succ']
      ring
    set y := ∑ j : Fin (t + 1), α j.succ * q ^ (j : ℕ)
    have hy_sum : (Nat.digits q y).sum = ∑ j : Fin (t + 1), α j.succ :=
      ih (fun j ↦ hα j.succ) rfl
    rw [hsplit] at hn
    subst hn
    by_cases hxy : α 0 = 0 ∧ y = 0
    · rcases hxy with ⟨hx0, hy0⟩
      rw [hy0, Nat.digits_zero, List.sum_nil] at hy_sum
      rw [hx0, hy0, mul_zero, add_zero, Nat.digits_zero, List.sum_nil]
      conv_rhs => rw [Fin.sum_univ_succ]
      rw [hx0, ← hy_sum, add_zero]
    · push Not at hxy
      have hor : α 0 ≠ 0 ∨ y ≠ 0 := by
        by_cases hx0 : α 0 = 0
        · exact Or.inr (hxy hx0)
        · exact Or.inl hx0
      have hlt : α 0 < q := by have := hα 0; omega
      rw [Nat.digits_add q (by omega) (α 0) y hlt hor, List.sum_cons, hy_sum]
      conv_rhs => rw [Fin.sum_univ_succ]

private lemma list_sum_flatMap {α M : Type*} [AddCommMonoid M] (l : List α) (g : α → List M) :
    (l.flatMap g).sum = (l.map fun x ↦ (g x).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private def digitExpList {t : ℕ} (α : Fin (t + 1) → ℕ) : List ℕ :=
  (List.finRange (t + 1)).flatMap fun j ↦ List.replicate (α j) (j : ℕ)

private lemma length_digitExpList {t : ℕ} (α : Fin (t + 1) → ℕ) :
    (digitExpList α).length = ∑ j : Fin (t + 1), α j := by
  simp [digitExpList, List.length_flatMap, Fin.sum_univ_def]

private lemma sum_map_pow_digitExpList (q : ℕ) {t : ℕ} (α : Fin (t + 1) → ℕ) :
    ((digitExpList α).map (q ^ ·)).sum = ∑ j : Fin (t + 1), α j * q ^ (j : ℕ) := by
  rw [digitExpList, List.map_flatMap, list_sum_flatMap, Fin.sum_univ_def]
  simp

private lemma sum_map_traceSumPoly_digitExpList (R : Type*) [CommRing R] (q : ℕ) {t : ℕ}
    (α : Fin (t + 1) → ℕ) :
    (((digitExpList α).map (traceSumPoly R q ·) : Multiset R[X]).sum) =
      ∑ j : Fin (t + 1), (α j : R[X]) * traceSumPoly R q (j : ℕ) := by
  rw [Multiset.sum_coe, digitExpList, List.map_flatMap, list_sum_flatMap, Fin.sum_univ_def]
  congr 1
  ext j
  simp [nsmul_eq_mul]

private lemma houPoly_self_charP {R : Type*} [CommRing R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) :
    houPoly R q q = if q = 2 then 1 else 0 := by
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  by_cases h2 : q = 2
  · subst h2
    have hp2 : p = 2 := by
      have hdvd : p ∣ 2 := by
        rw [hq]
        exact dvd_pow_self p (by omega)
      exact (Nat.prime_two.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
    subst hp2
    rw [ite_eq_left rfl, houPoly_of_ge (by decide) le_rfl, Nat.sub_self, zero_add,
      houPoly_of_lt (by decide), mul_zero, zero_add,
      show (1 : ℕ) = 2 - 1 by decide, houPoly_pred_of_charTwo R (by decide)]
  · rw [ite_eq_right h2]
    exact houPoly_self_of_three_le R (by omega)

/-- **Univariate base-$q$ weight formula (case $w < q - 1$)**: in characteristic $p$ with
$q = p^m$ ($p$ prime, $m \ge 1$), if $n = \sum_{j=0}^t \alpha_j q^j$ satisfies
$\sum_j \alpha_j < q - 1$, then $g_{n,q}(X) = 0$. -/
theorem houPoly_of_sum_digits_lt {R : Type*} [CommRing R] {p m q t n : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) {α : Fin (t + 1) → ℕ}
    (hn : n = ∑ j : Fin (t + 1), α j * q ^ (j : ℕ)) (hw : (∑ j : Fin (t + 1), α j) < q - 1) :
    houPoly R q n = 0 := by
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hcs := houPoly_add_list_pow (R := R) hp hq hm 0 (digitExpList α)
  rw [zero_add, sum_map_pow_digitExpList, ← hn, length_digitExpList] at hcs
  rw [hcs]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  rw [Finset.mem_range] at hu
  rw [zero_add, houPoly_of_lt (by omega), mul_zero]

/-- **Univariate base-$q$ weight formula (case $w = q - 1$)**: in characteristic $p$ with
$q = p^m$ ($p$ prime, $m \ge 1$), if $n = \sum_{j=0}^t \alpha_j q^j$ satisfies
$\sum_j \alpha_j = q - 1$, then $g_{n,q}(X) = -1$. -/
theorem houPoly_of_sum_digits_eq_pred {R : Type*} [CommRing R] {p m q t n : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) {α : Fin (t + 1) → ℕ}
    (hn : n = ∑ j : Fin (t + 1), α j * q ^ (j : ℕ)) (hw : (∑ j : Fin (t + 1), α j) = q - 1) :
    houPoly R q n = -1 := by
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hcs := houPoly_add_list_pow (R := R) hp hq hm 0 (digitExpList α)
  rw [zero_add, sum_map_pow_digitExpList, ← hn, length_digitExpList, hw] at hcs
  rw [hcs, Finset.sum_range_succ']
  simp only [zero_add, Nat.sub_zero, Multiset.esymm_zero, one_mul]
  rw [houPoly_pred (by omega)]
  have hrest :
      ∑ k ∈ Finset.range (q - 1),
        (((digitExpList α).map (traceSumPoly R q ·) : Multiset R[X]).esymm (k + 1)) *
          houPoly R q (q - 1 - (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [houPoly_of_lt (by omega), mul_zero]
  rw [hrest, zero_add]

/-- **Univariate base-$q$ weight formula (case $w = q$)**: in characteristic $p$ with $q = p^m$
($p$ prime, $m \ge 1$), if $n = \sum_{j=0}^t \alpha_j q^j$ satisfies $\sum_j \alpha_j = q$, then
$g_{n,q}(X) = \sum_{r=0}^{t-1} (\sum_{j=0}^r \alpha_j) X^{q^r} + \delta$, where $\delta = 1$ if
$q = 2$ and $\delta = 0$ if $q > 2$. -/
theorem houPoly_of_sum_digits_eq_self {R : Type*} [CommRing R] {p m q t n : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) {α : Fin (t + 1) → ℕ}
    (hn : n = ∑ j : Fin (t + 1), α j * q ^ (j : ℕ)) (hw : (∑ j : Fin (t + 1), α j) = q) :
    houPoly R q n =
      (∑ r : Fin t,
        ((∑ j ∈ Finset.univ.filter (fun j : Fin (t + 1) ↦ (j : ℕ) ≤ (r : ℕ)), α j : ℕ) : R) •
          (Polynomial.X : R[X]) ^ (q ^ (r : ℕ))) +
        (if q = 2 then 1 else 0) := by
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hcs := houPoly_add_list_pow (R := R) hp hq hm 0 (digitExpList α)
  rw [zero_add, sum_map_pow_digitExpList, ← hn, length_digitExpList, hw] at hcs
  rw [hcs, show q + 1 = (q - 1) + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, Nat.sub_zero, Multiset.esymm_zero, one_mul, Multiset.esymm_one]
  rw [show q - 1 = q - 1 from rfl, houPoly_pred (by omega), houPoly_self_charP hp hq hm]
  have hrest :
      ∑ k ∈ Finset.range (q - 1),
        (((digitExpList α).map (traceSumPoly R q ·) : Multiset R[X]).esymm (k + 1 + 1)) *
          houPoly R q (q - (k + 1 + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [houPoly_of_lt (by omega), mul_zero]
  rw [hrest, zero_add, sum_map_traceSumPoly_digitExpList, mul_neg_one]
  congr 1
  have hdouble :
      (∑ j : Fin (t + 1), (α j : R[X]) * traceSumPoly R q (j : ℕ)) =
        ∑ r : Fin t,
          ((∑ j ∈ Finset.univ.filter (fun j : Fin (t + 1) ↦ (r : ℕ) < (j : ℕ)), α j : ℕ) : R) •
            (Polynomial.X : R[X]) ^ (q ^ (r : ℕ)) := by
    have hj_sum : ∀ j : Fin (t + 1),
        traceSumPoly R q (j : ℕ) =
          ∑ r : Fin t,
            if (r : ℕ) < (j : ℕ) then (Polynomial.X : R[X]) ^ (q ^ (r : ℕ)) else 0 := fun j ↦ by
      rw [traceSumPoly_def, ← Finset.sum_filter]
      refine Finset.sum_bij
        (fun r hr ↦ ⟨r, by have := j.isLt; rw [Finset.mem_range] at hr; omega⟩)
        (fun r hr ↦ by rw [Finset.mem_range] at hr; simp [hr])
        (fun r₁ _ r₂ _ h ↦ congrArg Fin.val h)
        (fun r hr ↦ ?_)
        (fun _ _ ↦ rfl)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨(r : ℕ), Finset.mem_range.mpr hr, Fin.ext rfl⟩
    simp_rw [hj_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hite : ∀ j : Fin (t + 1),
        (α j : R[X]) *
            (if (r : ℕ) < (j : ℕ) then (Polynomial.X : R[X]) ^ (q ^ (r : ℕ)) else 0) =
          if (r : ℕ) < (j : ℕ) then
            (α j : R[X]) * (Polynomial.X : R[X]) ^ (q ^ (r : ℕ))
          else 0 := fun j ↦ by split_ifs <;> simp
    simp_rw [hite]
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← Nat.cast_sum, ← Polynomial.C_eq_natCast,
      ← Polynomial.smul_eq_C_mul]
  rw [hdouble, ← Finset.sum_neg_distrib]
  have hq0 : (q : R) = 0 := by
    rw [hq, Nat.cast_pow, (CharP.cast_eq_zero_iff R p p).mpr dvd_rfl, zero_pow (by omega)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← neg_smul]
  congr 1
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (t + 1)))
    (fun j : Fin (t + 1) ↦ (j : ℕ) ≤ (r : ℕ)) α
  have hnot : Finset.univ.filter (fun j : Fin (t + 1) ↦ ¬ (j : ℕ) ≤ (r : ℕ)) =
      Finset.univ.filter (fun j : Fin (t + 1) ↦ (r : ℕ) < (j : ℕ)) := by
    ext j
    simp [not_le]
  rw [hnot, hw] at hpart
  have hcast :
      ((∑ j ∈ Finset.univ.filter (fun j : Fin (t + 1) ↦ (j : ℕ) ≤ (r : ℕ)), α j : ℕ) : R) +
        ((∑ j ∈ Finset.univ.filter (fun j : Fin (t + 1) ↦ (r : ℕ) < (j : ℕ)), α j : ℕ) : R) =
        0 := by
    rw [← Nat.cast_add, hpart, hq0]
  linear_combination -hcast

/-- Multivariate Hou polynomial for digit sum $\sum_j \alpha_j < q - 1$:
`mvHouPoly σ R q n = 0`. -/
theorem mvHouPoly_of_sum_digits_lt (σ : Type*) [Fintype σ] {R : Type*} [CommRing R]
    {p m q t n : ℕ} [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m)
    {α : Fin (t + 1) → ℕ} (hn : n = ∑ j : Fin (t + 1), α j * q ^ (j : ℕ))
    (hw : (∑ j : Fin (t + 1), α j) < q - 1) :
    mvHouPoly σ R q n = 0 := by
  rw [mvHouPoly_eq_aeval, houPoly_of_sum_digits_lt hp hq hm hn hw, map_zero]

/-- Multivariate Hou polynomial for digit sum $\sum_j \alpha_j = q - 1$:
`mvHouPoly σ R q n = -1`. -/
theorem mvHouPoly_of_sum_digits_eq_pred (σ : Type*) [Fintype σ] {R : Type*} [CommRing R]
    {p m q t n : ℕ} [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m)
    {α : Fin (t + 1) → ℕ} (hn : n = ∑ j : Fin (t + 1), α j * q ^ (j : ℕ))
    (hw : (∑ j : Fin (t + 1), α j) = q - 1) :
    mvHouPoly σ R q n = -1 := by
  rw [mvHouPoly_eq_aeval, houPoly_of_sum_digits_eq_pred hp hq hm hn hw, map_neg, map_one]

/-- **Multivariate base-$q$ weight-$q$ formula**: in characteristic $p$ with $q = p^m$ ($p$ prime,
$m \ge 1$), if $n = \sum_{j=0}^t \alpha_j q^j$ satisfies $\sum_j \alpha_j = q$, then
$g_{n,q}((X_i)_{i \in \sigma}) = \sum_{i \in \sigma} \sum_{r=0}^{t-1} (\sum_{j=0}^r \alpha_j)
X_i^{q^r} + \delta$, where $\delta = 1$ if $q = 2$ and $\delta = 0$ if $q > 2$. -/
theorem mvHouPoly_of_sum_digits_eq_self (σ : Type*) [Fintype σ] {R : Type*} [CommRing R]
    {p m q t n : ℕ} [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m)
    {α : Fin (t + 1) → ℕ} (hn : n = ∑ j : Fin (t + 1), α j * q ^ (j : ℕ))
    (hw : (∑ j : Fin (t + 1), α j) = q) :
    mvHouPoly σ R q n =
      (∑ i : σ, ∑ r : Fin t,
        ((∑ j ∈ Finset.univ.filter (fun j : Fin (t + 1) ↦ (j : ℕ) ≤ (r : ℕ)), α j : ℕ) : R) •
          (MvPolynomial.X i : MvPolynomial σ R) ^ (q ^ (r : ℕ))) +
        (if q = 2 then 1 else 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have hchar : CharP (MvPolynomial σ R) p :=
    (RingHom.charP_iff MvPolynomial.C (MvPolynomial.C_injective σ R) p).mp inferInstance
  rw [mvHouPoly_eq_aeval, houPoly_of_sum_digits_eq_self hp hq hm hn hw, map_add, map_sum]
  congr 1
  · have hlin : ∀ r : Fin t,
        Polynomial.aeval (MvPolynomial.esymm σ R 1)
          (((∑ j ∈ Finset.univ.filter (fun j : Fin (t + 1) ↦ (j : ℕ) ≤ (r : ℕ)), α j : ℕ) : R) •
            (Polynomial.X : R[X]) ^ (q ^ (r : ℕ))) =
          ∑ i : σ,
            ((∑ j ∈ Finset.univ.filter (fun j : Fin (t + 1) ↦ (j : ℕ) ≤ (r : ℕ)), α j : ℕ) : R) •
              (MvPolynomial.X i : MvPolynomial σ R) ^ (q ^ (r : ℕ)) := fun r ↦ by
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, map_pow, Polynomial.aeval_X,
        ← Algebra.smul_def, MvPolynomial.esymm_one, hq, ← pow_mul, sum_pow_char_pow p,
        Finset.smul_sum]
    simp_rw [hlin]
    exact Finset.sum_comm
  · split_ifs <;> simp

/-- **Bivariate base-$q$ weight formula** in terms of `(Nat.digits q n).sum` for
$n = \sum_{j=0}^t \alpha_j q^j$ with $0 \le \alpha_j \le q - 1$ ($q = p^m$, $p$ prime, $m \ge 1$)
over a commutative ring $R$ of characteristic $p$. -/
theorem mvHouPoly_fin_two_weight_cases {R : Type*} [CommRing R] {p m q t n : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) {α : Fin (t + 1) → ℕ}
    (hα : ∀ j : Fin (t + 1), α j ≤ q - 1) (hn : n = ∑ j : Fin (t + 1), α j * q ^ (j : ℕ)) :
    ((Nat.digits q n).sum < q - 1 → mvHouPoly (Fin 2) R q n = 0) ∧
      ((Nat.digits q n).sum = q - 1 → mvHouPoly (Fin 2) R q n = -1) ∧
      ((Nat.digits q n).sum = q →
        mvHouPoly (Fin 2) R q n =
          (∑ r : Fin t,
            ((∑ j ∈ Finset.univ.filter (fun j : Fin (t + 1) ↦ (j : ℕ) ≤ (r : ℕ)), α j : ℕ) : R) •
              (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ (q ^ (r : ℕ))) +
          (∑ r : Fin t,
            ((∑ j ∈ Finset.univ.filter (fun j : Fin (t + 1) ↦ (j : ℕ) ≤ (r : ℕ)), α j : ℕ) : R) •
              (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) ^ (q ^ (r : ℕ))) +
          (if q = 2 then 1 else 0)) := by
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hw_eq := sum_digits_eq_sum hq2 hα hn
  refine ⟨fun hw ↦ mvHouPoly_of_sum_digits_lt (Fin 2) hp hq hm hn (hw_eq ▸ hw),
    fun hw ↦ mvHouPoly_of_sum_digits_eq_pred (Fin 2) hp hq hm hn (hw_eq ▸ hw),
    fun hw ↦ ?_⟩
  rw [mvHouPoly_of_sum_digits_eq_self (Fin 2) hp hq hm hn (hw_eq ▸ hw), Fin.sum_univ_two]

/-- **$k$-variate base-$q$ weight formula** in terms of `(Nat.digits q n).sum` for
$n = \sum_{j=0}^t \alpha_j q^j$ with $0 \le \alpha_j \le q - 1$ ($q = p^m$, $p$ prime, $m \ge 1$)
over a commutative ring $R$ of characteristic $p$. -/
theorem mvHouPoly_fin_weight_cases (k : ℕ) {R : Type*} [CommRing R] {p m q t n : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) {α : Fin (t + 1) → ℕ}
    (hα : ∀ j : Fin (t + 1), α j ≤ q - 1) (hn : n = ∑ j : Fin (t + 1), α j * q ^ (j : ℕ)) :
    ((Nat.digits q n).sum < q - 1 → mvHouPoly (Fin k) R q n = 0) ∧
      ((Nat.digits q n).sum = q - 1 → mvHouPoly (Fin k) R q n = -1) ∧
      ((Nat.digits q n).sum = q →
        mvHouPoly (Fin k) R q n =
          (∑ i : Fin k, ∑ r : Fin t,
            ((∑ j ∈ Finset.univ.filter (fun j : Fin (t + 1) ↦ (j : ℕ) ≤ (r : ℕ)), α j : ℕ) : R) •
              (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ (q ^ (r : ℕ))) +
            (if q = 2 then 1 else 0)) := by
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hw_eq := sum_digits_eq_sum hq2 hα hn
  exact ⟨fun hw ↦ mvHouPoly_of_sum_digits_lt (Fin k) hp hq hm hn (hw_eq ▸ hw),
    fun hw ↦ mvHouPoly_of_sum_digits_eq_pred (Fin k) hp hq hm hn (hw_eq ▸ hw),
    fun hw ↦ mvHouPoly_of_sum_digits_eq_self (Fin k) hp hq hm hn (hw_eq ▸ hw)⟩

end DigitWeightFormulas

/-! ### 6. Multivariate $q$-Power Shift Identities (Lemmas 4.8 & 4.9) -/

section MultivariateShiftIdentities

/-- **Multivariate $q$-power shift identity**: in characteristic $p$ with $q = p^m$ ($p$ prime,
$m \ge 1$), for all $l, i \ge 0$,
$g_{l + q^i, q}((X_s)_{s \in \sigma}) = g_{l + 1, q}((X_s)_{s \in \sigma}) +
S_i(e_1) g_{l, q}((X_s)_{s \in \sigma})$. -/
theorem mvHouPoly_add_pow (σ : Type*) [Fintype σ] {R : Type*} [CommRing R] {p m q : ℕ}
    [CharP R p] (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (l i : ℕ) :
    mvHouPoly σ R q (l + q ^ i) =
      mvHouPoly σ R q (l + 1) +
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.esymm σ R 1) (traceSumPoly R q i) *
          mvHouPoly σ R q l := by
  rw [mvHouPoly_eq_aeval, houPoly_add_pow hp hq hm l i, map_add, map_mul,
    ← mvHouPoly_eq_aeval, ← mvHouPoly_eq_aeval, Polynomial.aeval_def]
  rfl

/-- Bivariate specialization of `mvHouPoly_add_pow` on `MvPolynomial (Fin 2) R`. -/
theorem mvHouPoly_fin_two_add_pow {R : Type*} [CommRing R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (l i : ℕ) :
    mvHouPoly (Fin 2) R q (l + q ^ i) =
      mvHouPoly (Fin 2) R q (l + 1) +
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.esymm (Fin 2) R 1) (traceSumPoly R q i) *
          mvHouPoly (Fin 2) R q l :=
  mvHouPoly_add_pow (Fin 2) hp hq hm l i

/-- $k$-variate specialization of `mvHouPoly_add_pow` on `MvPolynomial (Fin k) R`. -/
theorem mvHouPoly_fin_add_pow (k : ℕ) {R : Type*} [CommRing R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (l i : ℕ) :
    mvHouPoly (Fin k) R q (l + q ^ i) =
      mvHouPoly (Fin k) R q (l + 1) +
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.esymm (Fin k) R 1) (traceSumPoly R q i) *
          mvHouPoly (Fin k) R q l :=
  mvHouPoly_add_pow (Fin k) hp hq hm l i

end MultivariateShiftIdentities

end Papers.arxiv_2606_01037

