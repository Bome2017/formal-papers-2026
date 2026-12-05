module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayaki Kudo, Yuto Nogata, "Cyclotomic
   Numbers of Order $q-1$ over $\mathbb{F}_{q^r}$", arXiv:2604.25461,
   https://arxiv.org/abs/2604.25461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2604_25461.Defs
public import Papers.arxiv_2604_25461.OddPrimeBounds
public import Papers.arxiv_2604_25461.PolynomialPrelims

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Cubic Extension Layer Structure and Bounds for Cyclotomic Numbers

This module formalizes the degree-$3$ ($r = 3$) specialization of the odd-prime cyclotomic
decomposition: the cubic resultant evaluation, the complete six-case formula for the base layer
$T_3(a, b)$, the rational-map parametrization of the irreducible layer $I_3(a, b)$, and the
resulting sharp two-sided bounds on $(a, b)_{q - 1}$ over cubic finite-field extensions
$\mathbb{F}_{q^3} / \mathbb{F}_q$.

## Main declarations

* `resultant_cubic_normGen`, `det_blockSylvester_cubic_normGen`,
  `algebraMap_resultant_cubic_normGen`: explicit evaluation of
  $\mathrm{Res}(X^3 - \mathrm{N}_{L/K}(\omega)^a, (X + 1)^3 - \mathrm{N}_{L/K}(\omega)^b)$.
* `negOneExp`, `normGen_pow_eq_neg_one_iff`, `card_baseLayer_three_eq`,
  `card_baseLayer_three_le_two`: the exponent $\lambda$ of $-1$, the six-case exact evaluation of
  $\#T_3(a, b)$, and the unconditional bound $\#T_3(a, b) \le 2$.
* `cubicParamDomain`, `card_cubicParamDomain`, `cubicParamMap`,
  `card_irredLayer_three_eq_sub_card_image`, `two_le_card_irredLayer_three`,
  `card_irredLayer_three_le`: the rational map $\phi_{a, b} : K \setminus \{0, -1\} \to K$, the
  exact identity $\#I_3(a, b) = |K| - \#\mathrm{Im}(\phi_{a, b})$, and the bounds
  $2 \le \#I_3(a, b) \le \lfloor (2 |K| + 2) / 3 \rfloor$.
* `cyclotomicNumber_bounds_of_finrank_three`,
  `cyclotomicNumber_six_le_and_le_two_mul_add_four_of_finrank_three`: the cubic-extension bounds
  $\#T_3(a, b) + 6 \le (a, b)_{|K| - 1} \le \#T_3(a, b) + 3 \lfloor (2 |K| + 2) / 3 \rfloor$ and
  $6 \le (a, b)_{|K| - 1} \le 2 |K| + 4$.

## Source correspondence

* `arXiv:2604.25461` (`main.tex`, Section 5):
  * Lemma 5.5: `resultant_cubic_normGen`,
    `det_blockSylvester_cubic_normGen`, `algebraMap_resultant_cubic_normGen`.
  * Proposition 5.6: `negOneExp`,
    `normGen_pow_eq_neg_one_iff`, `card_baseLayer_three_eq`, `card_baseLayer_three_le_two`.
  * Proposition 5.7: `cubicParamDomain`,
    `card_cubicParamDomain`, `cubicParamMap`, `card_irredLayer_three_eq_sub_card_image`,
    `two_le_card_irredLayer_three`, `card_irredLayer_three_le`.
  * Corollary 5.8:
    `cyclotomicNumber_bounds_of_finrank_three`,
    `cyclotomicNumber_six_le_and_le_two_mul_add_four_of_finrank_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_25461

open Polynomial
open scoped Finset

/-! ### 1. Cubic Resultant Formula for Norm Generators -/

section CubicResultantNormGen

/-- Explicit resultant formula
$\mathrm{Res}(X^3 - \mathrm{N}_{L/K}(\omega)^a, (X + 1)^3 - \mathrm{N}_{L/K}(\omega)^b) =
(1 + \mathrm{N}_{L/K}(\omega)^a - \mathrm{N}_{L/K}(\omega)^b)^3 +
27\,\mathrm{N}_{L/K}(\omega)^a \mathrm{N}_{L/K}(\omega)^b$. -/
theorem resultant_cubic_normGen {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ω : Lˣ) (a b : ℕ) :
    Polynomial.resultant
      (Polynomial.X ^ 3 - Polynomial.C ((normGen K ω ^ a : Kˣ) : K))
      ((Polynomial.X + 1) ^ 3 - Polynomial.C ((normGen K ω ^ b : Kˣ) : K)) =
      (1 + ((normGen K ω ^ a : Kˣ) : K) - ((normGen K ω ^ b : Kˣ) : K)) ^ 3 +
        27 * ((normGen K ω ^ a : Kˣ) : K) * ((normGen K ω ^ b : Kˣ) : K) :=
  resultant_X_pow_three_sub_C_X_add_one_pow_three_sub_C_natDegree _ _

/-- Block Sylvester determinant form of `resultant_cubic_normGen`. -/
theorem det_blockSylvester_cubic_normGen {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ω : Lˣ) (a b : ℕ) :
    (blockSylvester
      (Polynomial.X ^ 3 - Polynomial.C ((normGen K ω ^ a : Kˣ) : K))
      ((Polynomial.X + 1) ^ 3 - Polynomial.C ((normGen K ω ^ b : Kˣ) : K)) 3 3).det =
      (1 + ((normGen K ω ^ a : Kˣ) : K) - ((normGen K ω ^ b : Kˣ) : K)) ^ 3 +
        27 * ((normGen K ω ^ a : Kˣ) : K) * ((normGen K ω ^ b : Kˣ) : K) :=
  det_blockSylvester_X_pow_three_sub_C_X_add_one_pow_three_sub_C _ _

/-- Embedded $L$-valued form of `resultant_cubic_normGen` in terms of $\omega^{ak}$ and
$\omega^{bk}$. -/
theorem algebraMap_resultant_cubic_normGen {K L : Type*} [Field K] [Fintype K] [Field L]
    [Fintype L] [Algebra K L] (ω : Lˣ) (a b : ℕ) :
    algebraMap K L
      (Polynomial.resultant
        (Polynomial.X ^ 3 - Polynomial.C ((normGen K ω ^ a : Kˣ) : K))
        ((Polynomial.X + 1) ^ 3 - Polynomial.C ((normGen K ω ^ b : Kˣ) : K))) =
      (1 + (ω : L) ^ (a * relNormIndex K L) - (ω : L) ^ (b * relNormIndex K L)) ^ 3 +
        27 * (ω : L) ^ (a * relNormIndex K L) * (ω : L) ^ (b * relNormIndex K L) := by
  rw [resultant_cubic_normGen]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, algebraMap_normGen_pow]

end CubicResultantNormGen

/-! ### 2. Exact Evaluation of the Cubic Base Layer $T_3(a, b)$ -/

section CubicBaseLayer

/-- The canonical exponent $\lambda$ of $-1$ in $K^\times$: $0$ if $\mathrm{char}(K) = 2$, and
$(|K| - 1) / 2$ otherwise. -/
noncomputable def negOneExp (K : Type*) [Field K] [Fintype K] : ℕ :=
  if ringChar K = 2 then 0 else (Fintype.card K - 1) / 2

/-- Definitional unfolding of `negOneExp`. -/
theorem negOneExp_def (K : Type*) [Field K] [Fintype K] :
    negOneExp K = if ringChar K = 2 then 0 else (Fintype.card K - 1) / 2 := by
  rfl

/-- In characteristic $2$, `negOneExp K = 0`. -/
theorem negOneExp_of_ringChar_eq_two {K : Type*} [Field K] [Fintype K] (h2 : ringChar K = 2) :
    negOneExp K = 0 := by
  rw [negOneExp_def, ite_eq_left_iff.mpr fun h ↦ (h h2).elim]

/-- In characteristic different from $2$, `negOneExp K = (|K| - 1) / 2`. -/
theorem negOneExp_of_ringChar_ne_two {K : Type*} [Field K] [Fintype K] (h2 : ringChar K ≠ 2) :
    negOneExp K = (Fintype.card K - 1) / 2 := by
  rw [negOneExp_def, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]

private lemma ringChar_prime_of_finite (K : Type*) [Field K] [Finite K] :
    Nat.Prime (ringChar K) := by
  have : NeZero (ringChar K) := ⟨CharP.ringChar_ne_zero_of_finite K⟩
  exact (CharP.char_is_prime_of_pos K (ringChar K)).out

private lemma odd_card_of_ringChar_ne_two {K : Type*} [Field K] [Fintype K]
    (h2 : ringChar K ≠ 2) : Odd (Fintype.card K) := by
  have hp : Nat.Prime (ringChar K) := ringChar_prime_of_finite K
  have hodd_p : Odd (ringChar K) := hp.odd_of_ne_two h2
  obtain ⟨n, -, hn⟩ := FiniteField.card K (ringChar K)
  rw [hn]
  exact hodd_p.pow

/-- For every finite field $K$, `negOneExp K < Fintype.card K - 1`. -/
theorem negOneExp_lt_card_sub_one (K : Type*) [Field K] [Fintype K] :
    negOneExp K < Fintype.card K - 1 := by
  have h1lt : 1 < Fintype.card K := Fintype.one_lt_card
  by_cases h2 : ringChar K = 2
  · rw [negOneExp_of_ringChar_eq_two h2]; omega
  · rw [negOneExp_of_ringChar_ne_two h2]
    obtain ⟨t, ht⟩ := odd_card_of_ringChar_ne_two h2
    omega

private lemma orderOf_normGen_eq_card_sub_one {K L : Type*} [Field K] [Fintype K] [Field L]
    [Finite L] [Algebra K L] {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) :
    orderOf (normGen K ω) = Fintype.card K - 1 := by
  rw [← Nat.card_zpowers, zpowers_normGen_eq_top hω, Subgroup.card_top, Nat.card_units,
    Nat.card_eq_fintype_card]

private lemma normGen_pow_inj_lt {K L : Type*} [Field K] [Fintype K] [Field L] [Finite L]
    [Algebra K L] {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) {i j : ℕ}
    (hi : i < Fintype.card K - 1) (hj : j < Fintype.card K - 1)
    (heq : ((normGen K ω ^ i : Kˣ) : K) = ((normGen K ω ^ j : Kˣ) : K)) :
    i = j := by
  have hord : orderOf (normGen K ω) = Fintype.card K - 1 := orderOf_normGen_eq_card_sub_one hω
  have hu : normGen K ω ^ i = normGen K ω ^ j := Units.ext heq
  exact pow_injOn_Iio_orderOf (hord.symm ▸ hi) (hord.symm ▸ hj) hu

private lemma normGen_pow_negOneExp {K L : Type*} [Field K] [Fintype K] [Field L] [Finite L]
    [Algebra K L] {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) :
    ((normGen K ω ^ negOneExp K : Kˣ) : K) = -1 := by
  by_cases h2 : ringChar K = 2
  · have : CharP K 2 := h2 ▸ ringChar.charP K
    rw [negOneExp_of_ringChar_eq_two h2, pow_zero, Units.val_one, CharTwo.neg_eq]
  · rw [negOneExp_of_ringChar_ne_two h2]
    exact normGen_pow_eq_neg_one hω (odd_card_of_ringChar_ne_two h2)

/-- When $\langle \omega \rangle = L^\times$ and $b < |K| - 1$,
$\mathrm{N}_{L/K}(\omega)^b = -1$ holds if and only if $b = \mathrm{negOneExp}(K)$. -/
theorem normGen_pow_eq_neg_one_iff {K L : Type*} [Field K] [Fintype K] [Field L] [Finite L]
    [Algebra K L] {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) {b : ℕ}
    (hb : b < Fintype.card K - 1) :
    ((normGen K ω ^ b : Kˣ) : K) = -1 ↔ b = negOneExp K := by
  constructor
  · intro h
    exact normGen_pow_inj_lt hω hb (negOneExp_lt_card_sub_one K)
      (h.trans (normGen_pow_negOneExp hω).symm)
  · rintro rfl
    exact normGen_pow_negOneExp hω

private lemma cubic_elimination_identity {R : Type*} [CommRing R] (u v : R) :
    (3 : R[X]) * (X ^ 3 - C u) =
      (X - 1) * (((X + 1) ^ 3 - C v) - (X ^ 3 - C u)) +
        (C (v - u + 2) * X + C (1 - 2 * u - v)) := by
  simp only [map_add, map_sub, map_mul, C_1, C_ofNat]
  ring

private lemma common_root_linear_eq {K E : Type*} [Field K] [Field E] [Algebra K E]
    {u v : K} {α : E}
    (hA : aeval α (X ^ 3 - C u : K[X]) = 0)
    (hB : aeval α ((X + 1) ^ 3 - C v : K[X]) = 0) :
    algebraMap K E (v - u + 2) * α + algebraMap K E (1 - 2 * u - v) = 0 := by
  have hid := congrArg (aeval α) (cubic_elimination_identity u v)
  rw [map_mul, map_add, map_mul, hA, map_sub, map_sub, hA, hB, map_add, map_mul, aeval_C, aeval_C,
    aeval_X] at hid
  linear_combination -hid

private lemma common_root_eq_of_ne_zero {K E : Type*} [Field K] [Field E] [Algebra K E]
    {u v : K} (hc1 : v - u + 2 ≠ 0) {α : E}
    (hA : aeval α (X ^ 3 - C u : K[X]) = 0)
    (hB : aeval α ((X + 1) ^ 3 - C v : K[X]) = 0) :
    α = algebraMap K E (-(1 - 2 * u - v) / (v - u + 2)) := by
  have hlin := common_root_linear_eq hA hB
  have hc1E : algebraMap K E (v - u + 2) ≠ 0 :=
    fun h0 ↦ hc1 ((algebraMap K E).injective (h0.trans (map_zero _).symm))
  have hx₀_eq : algebraMap K E (v - u + 2) * algebraMap K E (-(1 - 2 * u - v) / (v - u + 2)) =
      -algebraMap K E (1 - 2 * u - v) := by
    rw [← map_mul, ← map_neg]
    congr 1
    field_simp [hc1]
  have hdiff : algebraMap K E (v - u + 2) *
      (α - algebraMap K E (-(1 - 2 * u - v) / (v - u + 2))) = 0 := by
    linear_combination hlin - hx₀_eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hc1E)

private lemma X_pow_three_sub_C_ne_zero {K : Type*} [Field K] (u : K) :
    (X ^ 3 - C u : K[X]) ≠ 0 := by
  intro h0
  have h := congrArg (fun p : K[X] ↦ p.coeff 3) h0
  simp [coeff_X_pow] at h

private lemma X_add_one_pow_three_sub_C_ne_zero {K : Type*} [Field K] (v : K) :
    ((X + 1) ^ 3 - C v : K[X]) ≠ 0 := by
  intro h0
  have h := congrArg (fun p : K[X] ↦ p.coeff 3) h0
  simp [coeff_X_add_one_pow] at h

private lemma card_quad_roots_of_ringChar_ne_three {K L : Type*} [Field K] [Fintype K] [Field L]
    [Finite L] [Algebra K L] {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) (h3 : ringChar K ≠ 3) :
    #(let _ := Classical.decEq K
      Finset.univ.filter fun x : K ↦ x ^ 2 + x + 1 = 0) =
      if 3 ∣ Fintype.card K - 1 then 2 else 0 := by
  let _ := Classical.decEq K
  have h3_ne : (3 : K) ≠ 0 := by
    intro h0
    have hdvd : ringChar K ∣ 3 := (ringChar.spec K 3).mp h0
    have hp : Nat.Prime (ringChar K) := ringChar_prime_of_finite K
    exact h3 ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp hdvd).symm
  set g : Kˣ := normGen K ω
  have hg_top : Subgroup.zpowers g = ⊤ := zpowers_normGen_eq_top hω
  have hord : orderOf g = Fintype.card K - 1 := orderOf_normGen_eq_card_sub_one hω
  have hmem_iff : ∀ x : K, x ^ 2 + x + 1 = 0 ↔ ∃ y : Kˣ, (y : K) = x ∧ y ^ 3 = 1 ∧ y ≠ 1 := by
    intro x
    constructor
    · intro hx
      have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0] at hx; norm_num at hx
      have hx1 : x ≠ 1 := fun h1 ↦ by
        rw [h1] at hx
        exact h3_ne (by linear_combination hx)
      refine ⟨Units.mk0 x hx0, rfl, Units.ext ?_, fun h ↦ hx1 (congrArg Units.val h)⟩
      change x ^ 3 = 1
      linear_combination (x - 1) * hx
    · rintro ⟨y, rfl, hy3, hy1⟩
      have hpow : (y : K) ^ 3 - 1 = 0 := by
        have := congrArg Units.val hy3
        simpa [Units.val_pow_eq_pow_val] using sub_eq_zero.mpr this
      have hfac : ((y : K) - 1) * ((y : K) ^ 2 + (y : K) + 1) = 0 := by linear_combination hpow
      have hne : (y : K) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hy1 (Units.ext h)
      exact (mul_eq_zero.mp hfac).resolve_left hne
  split_ifs with hdvd3
  · obtain ⟨d, hd⟩ := hdvd3
    have h1lt : 1 < Fintype.card K := Fintype.one_lt_card
    have hd_pos : 0 < d := by omega
    have h0_lt : 0 < orderOf g := by omega
    have hd_lt : d < orderOf g := by omega
    have h2d_lt : 2 * d < orderOf g := by omega
    have hgd3 : (g ^ d) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm, ← hd, ← hord, pow_orderOf_eq_one]
    have hg2d3 : (g ^ (2 * d)) ^ 3 = 1 := by
      rw [← pow_mul, show 2 * d * 3 = (3 * d) * 2 by ring, pow_mul, ← hd, ← hord,
        pow_orderOf_eq_one, one_pow]
    have hgd_ne : g ^ d ≠ 1 := fun h ↦
      hd_pos.ne' (pow_injOn_Iio_orderOf hd_lt h0_lt (h.trans (pow_zero g).symm))
    have hg2d_ne : g ^ (2 * d) ≠ 1 := fun h ↦
      (by omega : 2 * d ≠ 0) (pow_injOn_Iio_orderOf h2d_lt h0_lt (h.trans (pow_zero g).symm))
    have hpair_ne : ((g ^ d : Kˣ) : K) ≠ ((g ^ (2 * d) : Kˣ) : K) := fun h ↦
      (by omega : d ≠ 2 * d) (pow_injOn_Iio_orderOf hd_lt h2d_lt (Units.ext h))
    have hset : (Finset.univ.filter fun x : K ↦ x ^ 2 + x + 1 = 0) =
        {((g ^ d : Kˣ) : K), ((g ^ (2 * d) : Kˣ) : K)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
        true_and, hmem_iff]
      constructor
      · rintro ⟨y, rfl, hy3, hy1⟩
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg_top ▸ Subgroup.mem_top y)
        set k : ℕ := (m % (orderOf g : ℤ)).toNat
        have hnn : 0 ≤ m % (orderOf g : ℤ) :=
          Int.emod_nonneg m (by positivity : (orderOf g : ℤ) ≠ 0)
        have hlt : m % (orderOf g : ℤ) < orderOf g :=
          Int.emod_lt_of_pos m (by positivity : (0 : ℤ) < orderOf g)
        have hk_lt : k < orderOf g := by omega
        have hcast : (k : ℤ) = m % (orderOf g : ℤ) := Int.toNat_of_nonneg hnn
        have hgk : g ^ k = y := by
          rw [← hm, ← Int.mul_ediv_add_emod m (orderOf g : ℤ), zpow_add, zpow_mul, zpow_natCast,
            pow_orderOf_eq_one, one_zpow, one_mul, ← hcast, zpow_natCast]
        have h3k : g ^ (k * 3) = 1 := by rw [pow_mul, hgk, hy3]
        have hdvd_k : 3 * d ∣ 3 * k := by
          rw [← hd, ← hord, mul_comm 3 k]
          exact orderOf_dvd_of_pow_eq_one h3k
        have hd_dvd_k : d ∣ k := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 3) hdvd_k
        obtain ⟨q, hq⟩ := hd_dvd_k
        rw [hq] at hgk hk_lt
        have hq_ne0 : q ≠ 0 := by
          intro hq0
          rw [hq0, mul_zero, pow_zero] at hgk
          exact hy1 hgk.symm
        have hq_lt : q < 3 := by
          have : d * q < d * 3 := by omega
          exact Nat.lt_of_mul_lt_mul_left this
        have hq_cases : q = 1 ∨ q = 2 := by omega
        rcases hq_cases with rfl | rfl
        · left; rw [← hgk, mul_one]
        · right; rw [← hgk, mul_comm]
      · rintro (rfl | rfl)
        · exact ⟨g ^ d, rfl, hgd3, hgd_ne⟩
        · exact ⟨g ^ (2 * d), rfl, hg2d3, hg2d_ne⟩
    rw [hset, Finset.card_pair hpair_ne]
  · have hempty : (Finset.univ.filter fun x : K ↦ x ^ 2 + x + 1 = 0) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        hmem_iff]
      rintro ⟨y, -, hy3, hy1⟩
      have hdvd_y : orderOf y ∣ 3 := orderOf_dvd_of_pow_eq_one hy3
      have hne1 : orderOf y ≠ 1 := fun h1 ↦ hy1 (orderOf_eq_one_iff.mp h1)
      have hord_y : orderOf y = 3 := ((Nat.prime_three.dvd_iff_eq hne1).mp hdvd_y).symm
      have hlag : orderOf y ∣ Fintype.card Kˣ := orderOf_dvd_card
      rw [hord_y, Fintype.card_units] at hlag
      exact hdvd3 hlag
    rw [hempty, Finset.card_empty]

/-- Exact six-case evaluation of $\#T_3(a, b)$ for $a, b < |K| - 1$ when
$\langle \omega \rangle = L^\times$. -/
theorem card_baseLayer_three_eq
    {K L : Type*} [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]
    {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) {a b : ℕ}
    (ha : a < Fintype.card K - 1) (hb : b < Fintype.card K - 1)
    [Decidable (1 + ((normGen K ω ^ a : Kˣ) : K) - ((normGen K ω ^ b : Kˣ) : K) = 0)]
    [Decidable (Polynomial.resultant
      (Polynomial.X ^ 3 - Polynomial.C ((normGen K ω ^ a : Kˣ) : K))
      ((Polynomial.X + 1) ^ 3 - Polynomial.C ((normGen K ω ^ b : Kˣ) : K)) = 0)] :
    #(baseLayer K ω 3 a b) =
      if ringChar K = 3 then
        if 1 + ((normGen K ω ^ a : Kˣ) : K) - ((normGen K ω ^ b : Kˣ) : K) = 0 then 1 else 0
      else if a = 0 ∧ b = negOneExp K then
        if 3 ∣ Fintype.card K - 1 then 2 else 0
      else if Polynomial.resultant
        (Polynomial.X ^ 3 - Polynomial.C ((normGen K ω ^ a : Kˣ) : K))
        ((Polynomial.X + 1) ^ 3 - Polynomial.C ((normGen K ω ^ b : Kˣ) : K)) = 0 then 1 else 0 := by
  by_cases hchar : ringChar K = 3
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hchar).elim]
    exact card_baseLayer_of_ringChar_eq Nat.prime_three hchar a b
  · rw [ite_eq_right_iff.mpr fun h ↦ (hchar h).elim]
    set u : K := ((normGen K ω ^ a : Kˣ) : K)
    set v : K := ((normGen K ω ^ b : Kˣ) : K)
    set A : K[X] := X ^ 3 - C u
    set B : K[X] := (X + 1) ^ 3 - C v
    have h3_ne : (3 : K) ≠ 0 := by
      intro h0
      have hdvd : ringChar K ∣ 3 := (ringChar.spec K 3).mp h0
      have hp : Nat.Prime (ringChar K) := ringChar_prime_of_finite K
      exact hchar ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp hdvd).symm
    by_cases hab : a = 0 ∧ b = negOneExp K
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hab).elim]
      have hu : u = 1 := by simp [u, hab.1]
      have hv : v = -1 := by
        rw [show v = ((normGen K ω ^ b : Kˣ) : K) from rfl,
          (normGen_pow_eq_neg_one_iff hω hb).mpr hab.2]
      have hset : baseLayer K ω 3 a b =
          (let _ := Classical.decEq K; Finset.univ.filter fun x : K ↦ x ^ 2 + x + 1 = 0) := by
        ext x
        rw [mem_baseLayer]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (x ^ 3 = u ∧ (x + 1) ^ 3 = v) ↔ x ^ 2 + x + 1 = 0
        rw [hu, hv]
        constructor
        · rintro ⟨hx3, hx13⟩
          have h3q : (3 : K) * (x ^ 2 + x + 1) = 0 := by linear_combination hx13 - hx3
          exact (mul_eq_zero.mp h3q).resolve_left h3_ne
        · intro hq
          exact ⟨by linear_combination (x - 1) * hq, by linear_combination (x + 2) * hq⟩
      rw [hset, card_quad_roots_of_ringChar_ne_three hω hchar]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hab h).elim]
      have huv_ne : ¬ (u = 1 ∧ v = -1) := by
        rintro ⟨hu1, hv1⟩
        have ha0 : a = 0 := by
          apply normGen_pow_inj_lt hω ha (Nat.sub_pos_of_lt Fintype.one_lt_card)
          rw [pow_zero, Units.val_one]
          exact hu1
        have hb0 : b = negOneExp K := (normGen_pow_eq_neg_one_iff hω hb).mp hv1
        exact hab ⟨ha0, hb0⟩
      have hA_ne : A ≠ 0 := X_pow_three_sub_C_ne_zero u
      have hB_ne : B ≠ 0 := X_add_one_pow_three_sub_C_ne_zero v
      by_cases hc1 : v - u + 2 = 0
      · have hc0 : 1 - 2 * u - v ≠ 0 := by
          intro h0
          have h3u : (3 : K) * (1 - u) = 0 := by linear_combination hc1 + h0
          have hu1 : u = 1 := by
            have := (mul_eq_zero.mp h3u).resolve_left h3_ne
            linear_combination -this
          have hv1 : v = -1 := by linear_combination hc1 + hu1
          exact huv_ne ⟨hu1, hv1⟩
        have hno_root : ¬ ∃ α : AlgebraicClosure K, aeval α A = 0 ∧ aeval α B = 0 := by
          rintro ⟨α, hαA, hαB⟩
          have hlin := common_root_linear_eq hαA hαB
          rw [hc1, map_zero, zero_mul, zero_add] at hlin
          exact hc0 ((algebraMap K (AlgebraicClosure K)).injective (hlin.trans (map_zero _).symm))
        have hres_ne : A.resultant B ≠ 0 :=
          (resultant_ne_zero_iff_no_common_root_algebraicClosure hA_ne hB_ne).mpr hno_root
        have hempty : baseLayer K ω 3 a b = ∅ := by
          ext x
          simp only [mem_baseLayer, Finset.notMem_empty, iff_false]
          rintro ⟨hxu, hxv⟩
          have hA : aeval x A = 0 := by
            simp only [A, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
              RingHom.id_apply]
            exact sub_eq_zero.mpr hxu
          have hB : aeval x B = 0 := by
            simp only [B, map_sub, map_add, map_pow, aeval_X, map_one, aeval_C,
              Algebra.algebraMap_self, RingHom.id_apply]
            exact sub_eq_zero.mpr hxv
          have hlin := common_root_linear_eq hA hB
          simp only [Algebra.algebraMap_self, RingHom.id_apply, hc1, zero_mul, zero_add] at hlin
          exact hc0 hlin
        rw [hempty, Finset.card_empty]
        split_ifs with hres
        · exact (hres_ne hres).elim
        · rfl
      · set x₀ : K := -(1 - 2 * u - v) / (v - u + 2)
        have heval_iff : ∀ x : K, x ∈ baseLayer K ω 3 a b ↔ aeval x A = 0 ∧ aeval x B = 0 := by
          intro x
          rw [mem_baseLayer]
          simp only [A, B, map_sub, map_add, map_pow, aeval_X, map_one, aeval_C,
            Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
          rfl
        have hres_iff : A.resultant B = 0 ↔ x₀ ∈ baseLayer K ω 3 a b := by
          rw [resultant_eq_zero_iff_exists_common_root_algebraicClosure hA_ne hB_ne, heval_iff]
          constructor
          · rintro ⟨α, hαA, hαB⟩
            have hα : α = algebraMap K (AlgebraicClosure K) x₀ :=
              common_root_eq_of_ne_zero hc1 hαA hαB
            subst hα
            have hinj := (algebraMap K (AlgebraicClosure K)).injective
            rw [aeval_algebraMap_apply, ← map_zero (algebraMap K (AlgebraicClosure K)),
              hinj.eq_iff] at hαA hαB
            exact ⟨hαA, hαB⟩
          · rintro ⟨hxA, hxB⟩
            refine ⟨algebraMap K (AlgebraicClosure K) x₀, ?_, ?_⟩
            · rw [aeval_algebraMap_apply, hxA, map_zero]
            · rw [aeval_algebraMap_apply, hxB, map_zero]
        split_ifs with hres
        · have hx₀_mem : x₀ ∈ baseLayer K ω 3 a b := hres_iff.mp hres
          have hset : baseLayer K ω 3 a b = {x₀} := by
            ext x
            rw [Finset.mem_singleton]
            refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hx₀_mem⟩
            obtain ⟨hxA, hxB⟩ := (heval_iff x).mp hx
            simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
              common_root_eq_of_ne_zero hc1 hxA hxB
          rw [hset, Finset.card_singleton]
        · have hx₀_not : x₀ ∉ baseLayer K ω 3 a b := fun h ↦ hres (hres_iff.mpr h)
          have hempty : baseLayer K ω 3 a b = ∅ := by
            ext x
            simp only [Finset.notMem_empty, iff_false]
            intro hx
            obtain ⟨hxA, hxB⟩ := (heval_iff x).mp hx
            have hxx₀ : x = x₀ := by
              simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
                common_root_eq_of_ne_zero hc1 hxA hxB
            exact hx₀_not (hxx₀ ▸ hx)
          rw [hempty, Finset.card_empty]

/-- Unconditional upper bound $\#T_3(a, b) \le 2$ for every finite-field extension $L / K$,
unit $\omega \in L^\times$, and $a, b \in \mathbb{N}$. -/
theorem card_baseLayer_three_le_two
    {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L] (ω : Lˣ) (a b : ℕ) :
    #(baseLayer K ω 3 a b) ≤ 2 := by
  by_cases hchar : ringChar K = 3
  · classical
    have h := card_baseLayer_of_ringChar_eq (ω := ω) Nat.prime_three hchar a b
    rw [h]
    split_ifs <;> omega
  · exact card_baseLayer_le_of_ringChar_ne (ω := ω) Nat.prime_three hchar a b

end CubicBaseLayer

/-! ### 3. Rational Parametrization and Bounds for the Cubic Irreducible Layer $I_3(a, b)$ -/

section CubicIrredLayer

/-- The punctured finite field $K \setminus \{0, -1\}$ serving as the domain of $\phi_{a, b}$. -/
noncomputable def cubicParamDomain (K : Type*) [Field K] [Fintype K] : Finset K :=
  let _ := Classical.decEq K
  Finset.univ.filter fun x : K ↦ x ≠ 0 ∧ x ≠ -1

/-- Definitional unfolding of `cubicParamDomain`. -/
theorem cubicParamDomain_def (K : Type*) [Field K] [Fintype K] :
    cubicParamDomain K =
      let _ := Classical.decEq K
      Finset.univ.filter fun x : K ↦ x ≠ 0 ∧ x ≠ -1 := by
  rfl

/-- Membership characterization for `cubicParamDomain`. -/
@[simp, grind =]
theorem mem_cubicParamDomain {K : Type*} [Field K] [Fintype K] {x : K} :
    x ∈ cubicParamDomain K ↔ x ≠ 0 ∧ x ≠ -1 := by
  rw [cubicParamDomain_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The domain $K \setminus \{0, -1\}$ has cardinality $|K| - 2$. -/
theorem card_cubicParamDomain (K : Type*) [Field K] [Fintype K] :
    #(cubicParamDomain K) = Fintype.card K - 2 := by
  let _ := Classical.decEq K
  have hneg1_ne : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hset : cubicParamDomain K = (Finset.univ.erase (0 : K)).erase (-1) := by
    ext x
    simp only [mem_cubicParamDomain, Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hneg1_ne, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ]
  omega

/-- The rational map $\phi_{a, b}(x) = x - 1 - \mathrm{N}_{L/K}(\omega)^a / x +
\mathrm{N}_{L/K}(\omega)^b / (x + 1)$ parametrizing reducible cubics in $P_3(a, b)$. -/
noncomputable def cubicParamMap (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (ω : Lˣ) (a b : ℕ) (x : K) : K :=
  x - 1 - ((normGen K ω ^ a : Kˣ) : K) / x + ((normGen K ω ^ b : Kˣ) : K) / (x + 1)

/-- Definitional unfolding of `cubicParamMap`. -/
theorem cubicParamMap_def (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (ω : Lˣ) (a b : ℕ) :
    cubicParamMap K ω a b = fun x : K ↦
      x - 1 - ((normGen K ω ^ a : Kˣ) : K) / x + ((normGen K ω ^ b : Kˣ) : K) / (x + 1) := by
  rfl

/-- Pointwise evaluation formula for `cubicParamMap`. -/
@[simp, grind =]
theorem cubicParamMap_apply (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (ω : Lˣ) (a b : ℕ) (x : K) :
    cubicParamMap K ω a b x =
      x - 1 - ((normGen K ω ^ a : Kˣ) : K) / x + ((normGen K ω ^ b : Kˣ) : K) / (x + 1) := by
  rfl

private noncomputable def cubicParamPoly {K : Type*} [CommRing K] (u v s : K) : K[X] :=
  X ^ 3 - C s * X ^ 2 - C (s + 1 + u - v) * X - C u

private lemma monic_cubicParamPoly {K : Type*} [CommRing K] (u v s : K) :
    (cubicParamPoly u v s).Monic := by
  unfold cubicParamPoly; monicity!

private lemma natDegree_cubicParamPoly {K : Type*} [CommRing K] [Nontrivial K] (u v s : K) :
    (cubicParamPoly u v s).natDegree = 3 := by
  unfold cubicParamPoly; compute_degree!

private lemma coeff_two_cubicParamPoly {K : Type*} [CommRing K] (u v s : K) :
    (cubicParamPoly u v s).coeff 2 = -s := by
  unfold cubicParamPoly
  simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private lemma eval_zero_cubicParamPoly {K : Type*} [CommRing K] (u v s : K) :
    (cubicParamPoly u v s).eval 0 = -u := by
  unfold cubicParamPoly
  simp

private lemma eval_neg_one_cubicParamPoly {K : Type*} [CommRing K] (u v s : K) :
    (cubicParamPoly u v s).eval (-1) = -v := by
  unfold cubicParamPoly
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  ring

private lemma eq_cubicParamPoly_of_mem_monicLayer {K L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] {ω : Lˣ} {a b : ℕ} {f : K[X]} (hf : f ∈ monicLayer K ω 3 a b) :
    f = cubicParamPoly ((normGen K ω ^ a : Kˣ) : K) ((normGen K ω ^ b : Kˣ) : K) (-f.coeff 2) := by
  obtain ⟨hf_monic, hf_deg, hf0, -⟩ := mem_monicLayer.mp hf
  have hc1 := coeff_one_eq_of_mem_monicLayer (⟨1, rfl⟩ : Odd 3) (by omega : 2 ≤ 3) hf
  change f.coeff 1 = (∑ j : Fin 1, (-1 : K) ^ ((j : ℕ) + 2) * f.coeff ((j : ℕ) + 2)) -
    (1 + ((normGen K ω ^ a : Kˣ) : K) - ((normGen K ω ^ b : Kˣ) : K)) at hc1
  simp only [Fin.sum_univ_one, Fin.val_zero, zero_add] at hc1
  have hc0 : f.coeff 0 = -((normGen K ω ^ a : Kˣ) : K) := by
    rw [coeff_zero_eq_eval_zero, hf0]
  ext n
  rcases n with _ | _ | _ | _ | n
  · rw [hc0, coeff_zero_eq_eval_zero, eval_zero_cubicParamPoly]
  · rw [hc1]
    unfold cubicParamPoly
    simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
    ring
  · rw [coeff_two_cubicParamPoly, neg_neg]
  · have h3 : f.coeff 3 = 1 := by rw [← hf_deg]; exact hf_monic.coeff_natDegree
    have h3' : (cubicParamPoly ((normGen K ω ^ a : Kˣ) : K) ((normGen K ω ^ b : Kˣ) : K)
        (-f.coeff 2)).coeff 3 = 1 := by
      rw [← natDegree_cubicParamPoly ((normGen K ω ^ a : Kˣ) : K) ((normGen K ω ^ b : Kˣ) : K)
        (-f.coeff 2)]
      exact (monic_cubicParamPoly _ _ _).coeff_natDegree
    rw [h3, h3']
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n + 4),
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cubicParamPoly]; omega)]

private lemma eval_cubicParamPoly_eq_zero_iff {K L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] {ω : Lˣ} {a b : ℕ} {s x : K} (hx : x ∈ cubicParamDomain K) :
    (cubicParamPoly ((normGen K ω ^ a : Kˣ) : K) ((normGen K ω ^ b : Kˣ) : K) s).eval x = 0 ↔
      cubicParamMap K ω a b x = s := by
  obtain ⟨hx0, hx_neg1⟩ := mem_cubicParamDomain.mp hx
  have hx1 : x + 1 ≠ 0 := fun h ↦ hx_neg1 (eq_neg_of_add_eq_zero_left h)
  have hprod : x * (x + 1) ≠ 0 := mul_ne_zero hx0 hx1
  have hid : (cubicParamPoly ((normGen K ω ^ a : Kˣ) : K) ((normGen K ω ^ b : Kˣ) : K) s).eval x =
      x * (x + 1) * (cubicParamMap K ω a b x - s) := by
    unfold cubicParamPoly
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, cubicParamMap_apply]
    field_simp [hx0, hx1]
    ring
  rw [hid, mul_eq_zero, or_iff_right hprod, sub_eq_zero]

private lemma irreducible_cubicParamPoly_iff {K L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] {ω : Lˣ} {a b : ℕ} (s : K) :
    Irreducible (cubicParamPoly ((normGen K ω ^ a : Kˣ) : K) ((normGen K ω ^ b : Kˣ) : K) s) ↔
      s ∉ (let _ := Classical.decEq K; (cubicParamDomain K).image (cubicParamMap K ω a b)) := by
  let _ := Classical.decEq K
  set u : K := ((normGen K ω ^ a : Kˣ) : K)
  set v : K := ((normGen K ω ^ b : Kˣ) : K)
  have hu0 : u ≠ 0 := (normGen K ω ^ a).ne_zero
  have hv0 : v ≠ 0 := (normGen K ω ^ b).ne_zero
  have hm : (cubicParamPoly u v s).Monic := monic_cubicParamPoly u v s
  have hd : (cubicParamPoly u v s).natDegree = 3 := natDegree_cubicParamPoly u v s
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot hm.ne_zero, Finset.mem_image]
  push Not
  constructor
  · intro hroot x hx
    exact fun hmap ↦ hroot x ((eval_cubicParamPoly_eq_zero_iff hx).mpr hmap)
  · intro hnot x hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [IsRoot.def, eval_zero_cubicParamPoly, neg_eq_zero] at hx
      exact hu0 hx
    · by_cases hx1 : x = -1
      · subst hx1
        rw [IsRoot.def, eval_neg_one_cubicParamPoly, neg_eq_zero] at hx
        exact hv0 hx
      · have hdom : x ∈ cubicParamDomain K := mem_cubicParamDomain.mpr ⟨hx0, hx1⟩
        exact hnot x hdom ((eval_cubicParamPoly_eq_zero_iff hdom).mp hx)

/-- Exact count of the cubic irreducible layer $I_3(a, b)$ as the complement of the image of
$\phi_{a, b} : K \setminus \{0, -1\} \to K$. -/
theorem card_irredLayer_three_eq_sub_card_image
    {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L] (ω : Lˣ) (a b : ℕ) :
    #(irredLayer K ω 3 a b) =
      Fintype.card K -
        #(let _ := Classical.decEq K; (cubicParamDomain K).image (cubicParamMap K ω a b)) := by
  let _ := Classical.decEq K
  set u : K := ((normGen K ω ^ a : Kˣ) : K)
  set v : K := ((normGen K ω ^ b : Kˣ) : K)
  set img : Finset K := (cubicParamDomain K).image (cubicParamMap K ω a b)
  have hbij : #(irredLayer K ω 3 a b) = #(Finset.univ \ img) := by
    refine (Finset.card_bij (fun (s : K) _ ↦ cubicParamPoly u v s) (fun s hs ↦ ?_)
      (fun s₁ _ s₂ _ h ↦ ?_) (fun f hf ↦ ?_)).symm
    · rw [Finset.mem_sdiff] at hs
      rw [mem_irredLayer]
      exact ⟨monic_cubicParamPoly u v s, (irreducible_cubicParamPoly_iff s).mpr hs.2,
        natDegree_cubicParamPoly u v s, eval_zero_cubicParamPoly u v s,
        eval_neg_one_cubicParamPoly u v s⟩
    · have h2 := congrArg (fun p : K[X] ↦ p.coeff 2) h
      simp only [coeff_two_cubicParamPoly, neg_inj] at h2
      exact h2
    · have hf_monic : f ∈ monicLayer K ω 3 a b := irredLayer_subset_monicLayer K ω 3 a b hf
      have hf_eq : f = cubicParamPoly u v (-f.coeff 2) :=
        eq_cubicParamPoly_of_mem_monicLayer hf_monic
      have hf_irred : Irreducible (cubicParamPoly u v (-f.coeff 2)) :=
        hf_eq ▸ (mem_irredLayer.mp hf).2.1
      refine ⟨-f.coeff 2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        (irreducible_cubicParamPoly_iff (-f.coeff 2)).mp hf_irred⟩, hf_eq.symm⟩
  rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

/-- Lower bound $2 \le \#I_3(a, b)$ over every finite-field extension $L / K$. -/
theorem two_le_card_irredLayer_three
    {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L] (ω : Lˣ) (a b : ℕ) :
    2 ≤ #(irredLayer K ω 3 a b) := by
  let _ := Classical.decEq K
  rw [card_irredLayer_three_eq_sub_card_image]
  change 2 ≤ Fintype.card K - #((cubicParamDomain K).image (cubicParamMap K ω a b))
  have himg_le : #((cubicParamDomain K).image (cubicParamMap K ω a b)) ≤ Fintype.card K - 2 := by
    calc
      #((cubicParamDomain K).image (cubicParamMap K ω a b)) ≤ #(cubicParamDomain K) :=
        Finset.card_image_le
      _ = Fintype.card K - 2 := card_cubicParamDomain K
  have h2le : 2 ≤ Fintype.card K := Fintype.one_lt_card
  omega

/-- Upper bound $\#I_3(a, b) \le \lfloor (2 |K| + 2) / 3 \rfloor$ over every finite-field
extension $L / K$. -/
theorem card_irredLayer_three_le
    {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L] (ω : Lˣ) (a b : ℕ) :
    #(irredLayer K ω 3 a b) ≤ (2 * Fintype.card K + 2) / 3 := by
  let _ := Classical.decEq K
  set u : K := ((normGen K ω ^ a : Kˣ) : K)
  set v : K := ((normGen K ω ^ b : Kˣ) : K)
  set img : Finset K := (cubicParamDomain K).image (cubicParamMap K ω a b)
  have hfiber_le : ∀ s ∈ img,
      #((cubicParamDomain K).filter fun x ↦ cubicParamMap K ω a b x = s) ≤ 3 := by
    intro s _
    have hne : cubicParamPoly u v s ≠ 0 := (monic_cubicParamPoly u v s).ne_zero
    have hsub : ((cubicParamDomain K).filter fun x ↦ cubicParamMap K ω a b x = s) ⊆
        (cubicParamPoly u v s).roots.toFinset := by
      intro x hx
      obtain ⟨hx_dom, hmap⟩ := Finset.mem_filter.mp hx
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
      exact (eval_cubicParamPoly_eq_zero_iff hx_dom).mpr hmap
    calc
      #((cubicParamDomain K).filter fun x ↦ cubicParamMap K ω a b x = s)
        ≤ (cubicParamPoly u v s).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (cubicParamPoly u v s).roots.card := Multiset.toFinset_card_le _
      _ ≤ (cubicParamPoly u v s).natDegree := Polynomial.card_roots' _
      _ = 3 := natDegree_cubicParamPoly u v s
  have hdom_le : Fintype.card K - 2 ≤ 3 * #img := by
    calc
      Fintype.card K - 2 = #(cubicParamDomain K) := (card_cubicParamDomain K).symm
      _ = ∑ s ∈ img, #((cubicParamDomain K).filter fun x ↦ cubicParamMap K ω a b x = s) :=
        Finset.card_eq_sum_card_fiberwise fun x hx ↦ Finset.mem_image_of_mem _ hx
      _ ≤ ∑ _s ∈ img, 3 := Finset.sum_le_sum hfiber_le
      _ = 3 * #img := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have himg_le : #img ≤ Fintype.card K := by
    simpa only [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ img)
  have hcard : #(irredLayer K ω 3 a b) = Fintype.card K - #img :=
    card_irredLayer_three_eq_sub_card_image ω a b
  have h2le : 2 ≤ Fintype.card K := Fintype.one_lt_card
  omega

end CubicIrredLayer

/-! ### 4. Two-Sided Bounds for Cubic Extensions ($[L : K] = 3$) -/

section CubicCyclotomicBounds

/-- Two-sided cubic-extension bounds
$\#T_3(a, b) + 6 \le (a, b)_{|K| - 1} \le \#T_3(a, b) + 3 \lfloor (2 |K| + 2) / 3 \rfloor$. -/
theorem cyclotomicNumber_bounds_of_finrank_three
    {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {ω : Lˣ} (hr : Module.finrank K L = 3) (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    #(baseLayer K ω 3 a b) + 6 ≤ cyclotomicNumber ω (Fintype.card K - 1) a b ∧
      cyclotomicNumber ω (Fintype.card K - 1) a b ≤
        #(baseLayer K ω 3 a b) + 3 * ((2 * Fintype.card K + 2) / 3) := by
  have hdecomp := cyclotomicNumber_eq_card_baseLayer_add_mul_irredLayer Nat.prime_three ⟨1, rfl⟩
    hr hω a b
  have hlo : 2 ≤ #(irredLayer K ω 3 a b) := two_le_card_irredLayer_three ω a b
  have hhi : #(irredLayer K ω 3 a b) ≤ (2 * Fintype.card K + 2) / 3 :=
    card_irredLayer_three_le ω a b
  omega

/-- Simplified cubic-extension bounds $6 \le (a, b)_{|K| - 1} \le 2 |K| + 4$. -/
theorem cyclotomicNumber_six_le_and_le_two_mul_add_four_of_finrank_three
    {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {ω : Lˣ} (hr : Module.finrank K L = 3) (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    6 ≤ cyclotomicNumber ω (Fintype.card K - 1) a b ∧
      cyclotomicNumber ω (Fintype.card K - 1) a b ≤ 2 * Fintype.card K + 4 := by
  obtain ⟨hlo, hhi⟩ := cyclotomicNumber_bounds_of_finrank_three hr hω a b
  have hT : #(baseLayer K ω 3 a b) ≤ 2 := card_baseLayer_three_le_two ω a b
  omega

end CubicCyclotomicBounds

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Examples

private lemma exists_zpowers_eq_top_cubic (F : Type*) [Field F] [Finite F] :
    ∃ ω : Fˣ, Subgroup.zpowers ω = ⊤ := by
  obtain ⟨ω, hω⟩ := IsCyclic.exists_zpow_surjective (G := Fˣ)
  exact ⟨ω, top_unique fun u _ ↦ Subgroup.mem_zpowers_iff.mpr (hω u)⟩

-- Witness on `GaloisField 2 3 / ZMod 2` (`q = 2, p = 2 ≠ 3, 3 ∤ q - 1, #T_3 = 0, #I_3 = 2`).
example :
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    ∃ ω : (GaloisField 2 3)ˣ,
      Subgroup.zpowers ω = ⊤ ∧
      #(baseLayer (ZMod 2) ω 3 0 0) = 0 ∧
      #(irredLayer (ZMod 2) ω 3 0 0) = 2 ∧
      cyclotomicNumber ω (Fintype.card (ZMod 2) - 1) 0 0 = 6 ∧
      6 ≤ cyclotomicNumber ω (Fintype.card (ZMod 2) - 1) 0 0 ∧
      cyclotomicNumber ω (Fintype.card (ZMod 2) - 1) 0 0 ≤ 2 * Fintype.card (ZMod 2) + 4 := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  obtain ⟨ω, hω⟩ := exists_zpowers_eq_top_cubic (GaloisField 2 3)
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hr : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := GaloisField.finrank 2 (by decide)
  have hchar : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  have hT : #(baseLayer (ZMod 2) ω 3 0 0) = 0 := by
    rw [card_baseLayer_three_eq hω (by omega) (by omega), hchar, negOneExp_of_ringChar_eq_two hchar,
      hq]
    norm_num
  have hI : #(irredLayer (ZMod 2) ω 3 0 0) = 2 := by
    rw [card_irredLayer_three_eq_sub_card_image]
    have hdom : cubicParamDomain (ZMod 2) = ∅ := by
      ext x
      simp only [mem_cubicParamDomain, Finset.notMem_empty, iff_false]
      revert x; decide
    simp [hdom, hq]
  have hcyc : cyclotomicNumber ω (Fintype.card (ZMod 2) - 1) 0 0 = 6 := by
    rw [cyclotomicNumber_of_card_eq_two hq hω, hr]; norm_num
  obtain ⟨hlo, hhi⟩ := cyclotomicNumber_six_le_and_le_two_mul_add_four_of_finrank_three hr hω 0 0
  exact ⟨ω, hω, hT, hI, hcyc, hlo, hhi⟩

-- Witness on `GaloisField 7 3 / ZMod 7` (`q = 7, p = 7 ≠ 3, 3 ∣ q - 1, #T_3(0, 3) = 2`).
example :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let _ : Fintype (GaloisField 7 3) := Fintype.ofFinite (GaloisField 7 3)
    ∃ ω : (GaloisField 7 3)ˣ,
      Subgroup.zpowers ω = ⊤ ∧
      #(baseLayer (ZMod 7) ω 3 0 3) = 2 ∧
      8 ≤ cyclotomicNumber ω (Fintype.card (ZMod 7) - 1) 0 3 ∧
      cyclotomicNumber ω (Fintype.card (ZMod 7) - 1) 0 3 ≤ 17 ∧
      6 ≤ cyclotomicNumber ω (Fintype.card (ZMod 7) - 1) 0 3 ∧
      cyclotomicNumber ω (Fintype.card (ZMod 7) - 1) 0 3 ≤ 18 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fintype (GaloisField 7 3) := Fintype.ofFinite (GaloisField 7 3)
  obtain ⟨ω, hω⟩ := exists_zpowers_eq_top_cubic (GaloisField 7 3)
  have hq : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have hr : Module.finrank (ZMod 7) (GaloisField 7 3) = 3 := GaloisField.finrank 7 (by decide)
  have hchar : ringChar (ZMod 7) = 7 := ZMod.ringChar_zmod_n 7
  have hT : #(baseLayer (ZMod 7) ω 3 0 3) = 2 := by
    rw [card_baseLayer_three_eq hω (by omega) (by omega), hchar,
      negOneExp_of_ringChar_ne_two (by omega), hq]
    norm_num
  obtain ⟨hlo, hhi⟩ := cyclotomicNumber_bounds_of_finrank_three hr hω 0 3
  obtain ⟨hlo6, hhi18⟩ :=
    cyclotomicNumber_six_le_and_le_two_mul_add_four_of_finrank_three hr hω 0 3
  have hq15 : 3 * ((2 * Fintype.card (ZMod 7) + 2) / 3) = 15 := by rw [hq]
  have hq18 : 2 * Fintype.card (ZMod 7) + 4 = 18 := by rw [hq]
  exact ⟨ω, hω, hT, by omega, by omega, hlo6, by omega⟩

-- Witness on `GaloisField 5 3 / ZMod 5` (`q = 5, p = 5 ≠ 3, (a, b) = (0, 0) ≠ (0, 2)`).
example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fintype (GaloisField 5 3) := Fintype.ofFinite (GaloisField 5 3)
    ∃ ω : (GaloisField 5 3)ˣ,
      Subgroup.zpowers ω = ⊤ ∧
      #(baseLayer (ZMod 5) ω 3 0 0) = 0 ∧
      6 ≤ cyclotomicNumber ω (Fintype.card (ZMod 5) - 1) 0 0 ∧
      cyclotomicNumber ω (Fintype.card (ZMod 5) - 1) 0 0 ≤ 14 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fintype (GaloisField 5 3) := Fintype.ofFinite (GaloisField 5 3)
  obtain ⟨ω, hω⟩ := exists_zpowers_eq_top_cubic (GaloisField 5 3)
  have hq : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  have hr : Module.finrank (ZMod 5) (GaloisField 5 3) = 3 := GaloisField.finrank 5 (by decide)
  have hchar : ringChar (ZMod 5) = 5 := ZMod.ringChar_zmod_n 5
  have hT : #(baseLayer (ZMod 5) ω 3 0 0) = 0 := by
    rw [card_baseLayer_three_eq hω (by omega) (by omega), hchar,
      negOneExp_of_ringChar_ne_two (by omega), hq, resultant_cubic_normGen]
    simp only [pow_zero, Units.val_one]
    decide
  obtain ⟨hlo, hhi⟩ :=
    cyclotomicNumber_six_le_and_le_two_mul_add_four_of_finrank_three hr hω 0 0
  have hq14 : 2 * Fintype.card (ZMod 5) + 4 = 14 := by rw [hq]
  exact ⟨ω, hω, hT, hlo, by omega⟩

end Examples

end Papers.arxiv_2604_25461
