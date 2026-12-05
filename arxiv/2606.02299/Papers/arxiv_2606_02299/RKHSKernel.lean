module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolibjon Ismoilov, "Sharp sign uncertainty
   for trigonometric polynomials", arXiv:2606.02299, https://arxiv.org/abs/2606.02299. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02299.HermiteBiehler

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.LinearAlgebra.Lagrange

/-!
# Reproducing Kernel of `H_n(P)`

This module constructs the reproducing kernel `K(w, z)` of the polynomial Hilbert space `H_n(P)`
as an explicit polynomial in `z` of degree at most `n`, establishes the closed-form quotient
identity `(3.2)`, the reproducing property `(3.3)` via Cauchy's integral formula and Lagrange
interpolation, strict positivity of `K(w, w)`, and the circle-diagonal derivative formula `(3.8)`,
following Section 3.1.1–3.1.2 of Tolibjon Ismoilov, *Sharp sign uncertainty for trigonometric
polynomials* (`arXiv:2606.02299v1`).

## Main declarations

* `Papers.«arxiv-2606.02299».rkhsKernelPoly`, `Papers.«arxiv-2606.02299».rkhsKernel`: the
  reproducing kernel `K(w, ·)` as a polynomial of degree at most `n` and its evaluation.
* `Papers.«arxiv-2606.02299».rkhsKernel_eq_div`: closed-form quotient `(3.2)` away from
  `conj w * z = 1`.
* `Papers.«arxiv-2606.02299».rkhsInner_rkhsKernelPoly`: reproducing property
  `⟨Q, K(w, ·)⟩_{H_n(P)} = Q(w)` for all `Q` of degree at most `n` and all `w : ℂ`.
* `Papers.«arxiv-2606.02299».rkhsKernel_diag_pos`,
  `Papers.«arxiv-2606.02299».rkhsKernel_self_circle`: strict positivity of `K(w, w)` and the
  circle-diagonal derivative identity `(3.8)`.

## Source correspondence

* Reproducing kernel `\eqref{eq:reproducing-kernel}`, reproducing property, positivity, and
  circle-diagonal formula (Section 3.1.1–3.1.2, lines 698–754 of `arXiv:2606.02299v1`):
  `rkhsKernelPoly`, `rkhsKernel`, `rkhsKernel_eq_div`, `rkhsInner_rkhsKernelPoly`,
  `rkhsKernel_diag_pos`, `rkhsKernel_self_circle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_02299

open Polynomial Finset MeasureTheory Set

/-! ### Reproducing Kernel `K(w, z)`, Reproducing Property, and `(3.8)` -/

/-- The reproducing kernel `K_n(w, ·)` of `H_n(P)` as an explicit polynomial in `z` of degree at
most `n`, coinciding everywhere with the divided difference
`(P(z) conj(P(w)) - P^*(z) conj(P^*(w))) / (1 - conj w * z)`. -/
@[expose] noncomputable def rkhsKernelPoly (n : ℕ) (P : ℂ[X]) (w : ℂ) : ℂ[X] :=
  ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
    C (P.coeff i * starRingEnd ℂ (P.coeff j)) *
      if i + j ≤ n + 1 then
        ∑ k ∈ Finset.range (n + 1 - i - j), C ((starRingEnd ℂ w) ^ (j + k)) * X ^ (i + k)
      else
        -(∑ k ∈ Finset.range (i + j - (n + 1)),
            C ((starRingEnd ℂ w) ^ (n + 1 - i + k)) * X ^ (n + 1 - j + k))

/-- The reproducing kernel `K_n(w, z)` evaluated at `(w, z)`. -/
@[expose] noncomputable def rkhsKernel (n : ℕ) (P : ℂ[X]) (w z : ℂ) : ℂ :=
  (rkhsKernelPoly n P w).eval z

theorem rkhsKernelPoly_def (n : ℕ) (P : ℂ[X]) (w : ℂ) :
    rkhsKernelPoly n P w =
      ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
        C (P.coeff i * starRingEnd ℂ (P.coeff j)) *
          if i + j ≤ n + 1 then
            ∑ k ∈ Finset.range (n + 1 - i - j), C ((starRingEnd ℂ w) ^ (j + k)) * X ^ (i + k)
          else
            -(∑ k ∈ Finset.range (i + j - (n + 1)),
                C ((starRingEnd ℂ w) ^ (n + 1 - i + k)) * X ^ (n + 1 - j + k)) :=
  rfl

theorem rkhsKernel_def (n : ℕ) (P : ℂ[X]) (w z : ℂ) :
    rkhsKernel n P w z = (rkhsKernelPoly n P w).eval z :=
  rfl

@[simp, grind =]
theorem rkhsKernelPoly_eval (n : ℕ) (P : ℂ[X]) (w z : ℂ) :
    (rkhsKernelPoly n P w).eval z = rkhsKernel n P w z :=
  rfl

private lemma eq_sum_range_of_degree_le_succ {P : ℂ[X]} {n : ℕ}
    (hdeg : P.degree ≤ ((n + 1 : ℕ) : WithBot ℕ)) :
    P = ∑ i ∈ Finset.range (n + 2), C (P.coeff i) * X ^ i := by
  ext m
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hm
  · rfl
  · exact Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr (Nat.lt_of_not_le hm)))

private lemma geom_sum_one_sub_mul (c : ℂ) (d : ℕ) :
    (1 - C c * X) * ∑ k ∈ Finset.range d, (C c * X) ^ k = 1 - (C c * X) ^ d := by
  rw [mul_comm]
  exact geom_sum_mul_neg (C c * X) d

theorem one_sub_C_conj_mul_X_mul_rkhsKernelPoly {n : ℕ} {P : ℂ[X]}
    (hdeg : P.degree ≤ ((n + 1 : ℕ) : WithBot ℕ)) (w : ℂ) :
    (1 - C (starRingEnd ℂ w) * X) * rkhsKernelPoly n P w =
      C (starRingEnd ℂ (P.eval w)) * P -
        C (starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval w)) *
          Polynomial.circleStar (n + 1) P := by
  have hterm : ∀ i ∈ Finset.range (n + 2), ∀ j ∈ Finset.range (n + 2),
      (1 - C (starRingEnd ℂ w) * X) *
        (C (P.coeff i * starRingEnd ℂ (P.coeff j)) *
          if i + j ≤ n + 1 then
            ∑ k ∈ Finset.range (n + 1 - i - j),
              C ((starRingEnd ℂ w) ^ (j + k)) * X ^ (i + k)
          else
            -(∑ k ∈ Finset.range (i + j - (n + 1)),
                C ((starRingEnd ℂ w) ^ (n + 1 - i + k)) * X ^ (n + 1 - j + k))) =
        C (P.coeff i * starRingEnd ℂ (P.coeff j) * (starRingEnd ℂ w) ^ j) * X ^ i -
          C (P.coeff i * starRingEnd ℂ (P.coeff j) * (starRingEnd ℂ w) ^ (n + 1 - i)) *
            X ^ (n + 1 - j) := by
    intro i hi j hj
    have hi_le : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    split_ifs with hij
    · have hsum_eq : ∑ k ∈ Finset.range (n + 1 - i - j),
          C ((starRingEnd ℂ w) ^ (j + k)) * X ^ (i + k) =
          C ((starRingEnd ℂ w) ^ j) * X ^ i *
            ∑ k ∈ Finset.range (n + 1 - i - j), (C (starRingEnd ℂ w) * X) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [pow_add, map_mul, mul_pow, map_pow]; ring
      have hassoc : (1 - C (starRingEnd ℂ w) * X) *
          (C (P.coeff i * starRingEnd ℂ (P.coeff j)) *
            (C ((starRingEnd ℂ w) ^ j) * X ^ i *
              ∑ k ∈ Finset.range (n + 1 - i - j), (C (starRingEnd ℂ w) * X) ^ k)) =
          C (P.coeff i * starRingEnd ℂ (P.coeff j)) *
            (C ((starRingEnd ℂ w) ^ j) * X ^ i *
              ((1 - C (starRingEnd ℂ w) * X) *
                ∑ k ∈ Finset.range (n + 1 - i - j), (C (starRingEnd ℂ w) * X) ^ k)) := by
        ring
      rw [hsum_eq, hassoc, geom_sum_one_sub_mul (starRingEnd ℂ w) (n + 1 - i - j), mul_pow]
      simp only [mul_sub, mul_one, map_mul, map_pow]
      have hpow_c : C (starRingEnd ℂ w) ^ j * C (starRingEnd ℂ w) ^ (n + 1 - i - j) =
          C (starRingEnd ℂ w) ^ (n + 1 - i) := by
        rw [← pow_add, show j + (n + 1 - i - j) = n + 1 - i by omega]
      have hpow_X : (X : ℂ[X]) ^ i * X ^ (n + 1 - i - j) = X ^ (n + 1 - j) := by
        rw [← pow_add, show i + (n + 1 - i - j) = n + 1 - j by omega]
      have hsub : C (P.coeff i) * C (starRingEnd ℂ (P.coeff j)) *
          (C (starRingEnd ℂ w) ^ j * X ^ i *
            (C (starRingEnd ℂ w) ^ (n + 1 - i - j) * X ^ (n + 1 - i - j))) =
          C (P.coeff i) * C (starRingEnd ℂ (P.coeff j)) *
            C (starRingEnd ℂ w) ^ (n + 1 - i) * X ^ (n + 1 - j) := by
        calc
          _ = C (P.coeff i) * C (starRingEnd ℂ (P.coeff j)) *
                (C (starRingEnd ℂ w) ^ j * C (starRingEnd ℂ w) ^ (n + 1 - i - j)) *
                (X ^ i * X ^ (n + 1 - i - j)) := by ring
          _ = _ := by rw [hpow_c, hpow_X]
      rw [hsub]; ring
    · have hlt : n + 1 < i + j := Nat.lt_of_not_le hij
      have hsum_eq : ∑ k ∈ Finset.range (i + j - (n + 1)),
            C ((starRingEnd ℂ w) ^ (n + 1 - i + k)) * X ^ (n + 1 - j + k) =
          C ((starRingEnd ℂ w) ^ (n + 1 - i)) * X ^ (n + 1 - j) *
            ∑ k ∈ Finset.range (i + j - (n + 1)), (C (starRingEnd ℂ w) * X) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [pow_add, map_mul, mul_pow, map_pow]; ring
      have hassoc : (1 - C (starRingEnd ℂ w) * X) *
          (C (P.coeff i * starRingEnd ℂ (P.coeff j)) *
            -(C ((starRingEnd ℂ w) ^ (n + 1 - i)) * X ^ (n + 1 - j) *
              ∑ k ∈ Finset.range (i + j - (n + 1)), (C (starRingEnd ℂ w) * X) ^ k)) =
          -(C (P.coeff i * starRingEnd ℂ (P.coeff j)) *
            (C ((starRingEnd ℂ w) ^ (n + 1 - i)) * X ^ (n + 1 - j) *
              ((1 - C (starRingEnd ℂ w) * X) *
                ∑ k ∈ Finset.range (i + j - (n + 1)), (C (starRingEnd ℂ w) * X) ^ k))) := by
        ring
      rw [hsum_eq, hassoc, geom_sum_one_sub_mul (starRingEnd ℂ w) (i + j - (n + 1)), mul_pow]
      simp only [mul_sub, mul_one, map_mul, map_pow]
      have hpow_c : C (starRingEnd ℂ w) ^ (n + 1 - i) * C (starRingEnd ℂ w) ^ (i + j - (n + 1)) =
          C (starRingEnd ℂ w) ^ j := by
        rw [← pow_add, show n + 1 - i + (i + j - (n + 1)) = j by omega]
      have hpow_X : (X : ℂ[X]) ^ (n + 1 - j) * X ^ (i + j - (n + 1)) = X ^ i := by
        rw [← pow_add, show n + 1 - j + (i + j - (n + 1)) = i by omega]
      have hsub : C (P.coeff i) * C (starRingEnd ℂ (P.coeff j)) *
          (C (starRingEnd ℂ w) ^ (n + 1 - i) * X ^ (n + 1 - j) *
            (C (starRingEnd ℂ w) ^ (i + j - (n + 1)) * X ^ (i + j - (n + 1)))) =
          C (P.coeff i) * C (starRingEnd ℂ (P.coeff j)) * C (starRingEnd ℂ w) ^ j * X ^ i := by
        calc
          _ = C (P.coeff i) * C (starRingEnd ℂ (P.coeff j)) *
                (C (starRingEnd ℂ w) ^ (n + 1 - i) * C (starRingEnd ℂ w) ^ (i + j - (n + 1))) *
                (X ^ (n + 1 - j) * X ^ (i + j - (n + 1))) := by ring
          _ = _ := by rw [hpow_c, hpow_X]
      rw [neg_sub, hsub]; ring
  rw [rkhsKernelPoly_def, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have hsum : (∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
      (1 - C (starRingEnd ℂ w) * X) *
        (C (P.coeff i * starRingEnd ℂ (P.coeff j)) *
          if i + j ≤ n + 1 then
            ∑ k ∈ Finset.range (n + 1 - i - j),
              C ((starRingEnd ℂ w) ^ (j + k)) * X ^ (i + k)
          else
            -(∑ k ∈ Finset.range (i + j - (n + 1)),
                C ((starRingEnd ℂ w) ^ (n + 1 - i + k)) * X ^ (n + 1 - j + k)))) =
      (∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
        C (P.coeff i * starRingEnd ℂ (P.coeff j) * (starRingEnd ℂ w) ^ j) * X ^ i) -
      (∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
        C (P.coeff i * starRingEnd ℂ (P.coeff j) * (starRingEnd ℂ w) ^ (n + 1 - i)) *
          X ^ (n + 1 - j)) := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj
  change (∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
      (1 - C (starRingEnd ℂ w) * X) * _) = _
  rw [hsum]
  have hP_sum : P = ∑ i ∈ Finset.range (n + 2), C (P.coeff i) * X ^ i :=
    eq_sum_range_of_degree_le_succ hdeg
  have hP_w : starRingEnd ℂ (P.eval w) =
      ∑ j ∈ Finset.range (n + 2), starRingEnd ℂ (P.coeff j) * (starRingEnd ℂ w) ^ j := by
    conv_lhs => rw [hP_sum]
    simp [Polynomial.eval_finsetSum]
  have h1 : (∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
      C (P.coeff i * starRingEnd ℂ (P.coeff j) * (starRingEnd ℂ w) ^ j) * X ^ i) =
      C (starRingEnd ℂ (P.eval w)) * P := by
    conv_rhs => lhs; rw [hP_w, map_sum]
    conv_rhs => rhs; rw [hP_sum]
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul]; ring
  have hS_w : starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval w) =
      ∑ i ∈ Finset.range (n + 2), P.coeff (n + 1 - i) * (starRingEnd ℂ w) ^ i := by
    rw [Polynomial.circleStar_def, Polynomial.eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have h2 : (∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
      C (P.coeff i * starRingEnd ℂ (P.coeff j) * (starRingEnd ℂ w) ^ (n + 1 - i)) *
        X ^ (n + 1 - j)) =
      C (starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval w)) *
        Polynomial.circleStar (n + 1) P := by
    have hrefl1 : ∀ i ∈ Finset.range (n + 2),
        (∑ j ∈ Finset.range (n + 2),
          C (P.coeff i * starRingEnd ℂ (P.coeff j) * (starRingEnd ℂ w) ^ (n + 1 - i)) *
            X ^ (n + 1 - j)) =
        ∑ k ∈ Finset.range (n + 2),
          C (P.coeff i * starRingEnd ℂ (P.coeff (n + 1 - k)) * (starRingEnd ℂ w) ^ (n + 1 - i)) *
            X ^ k := fun i _ ↦ by
      rw [← Finset.sum_range_reflect (fun j ↦
        C (P.coeff i * starRingEnd ℂ (P.coeff j) * (starRingEnd ℂ w) ^ (n + 1 - i)) *
          X ^ (n + 1 - j)) (n + 2)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n + 2 - 1 - k = n + 1 - k := by omega
      rw [hsub, Nat.sub_sub_self hk_le]
    rw [Finset.sum_congr rfl hrefl1,
      ← Finset.sum_range_reflect (fun i ↦ ∑ k ∈ Finset.range (n + 2),
        C (P.coeff i * starRingEnd ℂ (P.coeff (n + 1 - k)) * (starRingEnd ℂ w) ^ (n + 1 - i)) *
          X ^ k) (n + 2)]
    have hrefl2 : (∑ m ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 2),
        C (P.coeff (n + 2 - 1 - m) * starRingEnd ℂ (P.coeff (n + 1 - k)) *
          (starRingEnd ℂ w) ^ (n + 1 - (n + 2 - 1 - m))) * X ^ k) =
        ∑ m ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 2),
          C (P.coeff (n + 1 - m) * starRingEnd ℂ (P.coeff (n + 1 - k)) *
            (starRingEnd ℂ w) ^ m) * X ^ k :=
      Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun k _ ↦ by
        have hm_le : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hsub : n + 2 - 1 - m = n + 1 - m := by omega
        rw [hsub, Nat.sub_sub_self hm_le]
    rw [hrefl2]
    conv_rhs => rw [hS_w, Polynomial.circleStar_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul]; ring
  rw [h1, h2]

/-- Closed-form quotient representation `(3.2)` of `rkhsKernel` away from
`starRingEnd ℂ w * z = 1`. -/
theorem rkhsKernel_eq_div {n : ℕ} {P : ℂ[X]}
    (hdeg : P.degree ≤ ((n + 1 : ℕ) : WithBot ℕ)) {w z : ℂ} (hzw : starRingEnd ℂ w * z ≠ 1) :
    rkhsKernel n P w z =
      (P.eval z * starRingEnd ℂ (P.eval w) -
          (Polynomial.circleStar (n + 1) P).eval z *
            starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval w)) /
        (1 - starRingEnd ℂ w * z) := by
  have hmul := congrArg (Polynomial.eval z) (one_sub_C_conj_mul_X_mul_rkhsKernelPoly hdeg w)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, rkhsKernelPoly_eval] at hmul
  have hne : 1 - starRingEnd ℂ w * z ≠ 0 := sub_ne_zero.mpr hzw.symm
  rw [eq_div_iff hne]
  calc
    rkhsKernel n P w z * (1 - starRingEnd ℂ w * z)
        = (1 - starRingEnd ℂ w * z) * rkhsKernel n P w z := mul_comm _ _
    _ = starRingEnd ℂ (P.eval w) * P.eval z -
          starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval w) *
            (Polynomial.circleStar (n + 1) P).eval z := hmul
    _ = P.eval z * starRingEnd ℂ (P.eval w) -
          (Polynomial.circleStar (n + 1) P).eval z *
            starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval w) := by ring

theorem degree_rkhsKernelPoly_le (n : ℕ) (P : ℂ[X]) (w : ℂ) :
    (rkhsKernelPoly n P w).degree ≤ (n : WithBot ℕ) := by
  rw [rkhsKernelPoly_def]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  have hi_le : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine (Polynomial.degree_mul_le _ _).trans ?_
  have hinner : (if i + j ≤ n + 1 then
      ∑ k ∈ Finset.range (n + 1 - i - j), C ((starRingEnd ℂ w) ^ (j + k)) * X ^ (i + k)
    else
      -(∑ k ∈ Finset.range (i + j - (n + 1)),
          C ((starRingEnd ℂ w) ^ (n + 1 - i + k)) * X ^ (n + 1 - j + k))).degree ≤
      (n : WithBot ℕ) := by
    split_ifs with hij
    · refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
      have hk_lt : k < n + 1 - i - j := Finset.mem_range.mp hk
      exact (Polynomial.degree_mul_le _ _).trans (by
        calc
          (C ((starRingEnd ℂ w) ^ (j + k))).degree + ((X : ℂ[X]) ^ (i + k)).degree
              ≤ 0 + ((i + k : ℕ) : WithBot ℕ) :=
            add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le (i + k))
          _ ≤ (n : WithBot ℕ) := by rw [zero_add, Nat.cast_le]; omega)
    · rw [Polynomial.degree_neg]
      refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
      have hk_lt : k < i + j - (n + 1) := Finset.mem_range.mp hk
      exact (Polynomial.degree_mul_le _ _).trans (by
        calc
          (C ((starRingEnd ℂ w) ^ (n + 1 - i + k))).degree +
              ((X : ℂ[X]) ^ (n + 1 - j + k)).degree
              ≤ 0 + ((n + 1 - j + k : ℕ) : WithBot ℕ) :=
            add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le _)
          _ ≤ (n : WithBot ℕ) := by rw [zero_add, Nat.cast_le]; omega)
  calc
    (C (P.coeff i * starRingEnd ℂ (P.coeff j))).degree + _ ≤ 0 + (n : WithBot ℕ) :=
      add_le_add Polynomial.degree_C_le hinner
    _ = (n : WithBot ℕ) := zero_add _

theorem natDegree_rkhsKernelPoly_le (n : ℕ) (P : ℂ[X]) (w : ℂ) :
    (rkhsKernelPoly n P w).natDegree ≤ n :=
  Polynomial.natDegree_le_of_degree_le (degree_rkhsKernelPoly_le n P w)

theorem rkhsKernel_conj_symm (n : ℕ) (P : ℂ[X]) (w z : ℂ) :
    starRingEnd ℂ (rkhsKernel n P w z) = rkhsKernel n P z w := by
  simp only [rkhsKernel_def, rkhsKernelPoly_def, Polynomial.eval_finsetSum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, map_mul,
    map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm (starRingEnd ℂ (P.coeff i))]
  congr 1
  split_ifs with h1 h2 h2
  · simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, map_pow,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    refine Finset.sum_congr (by congr 1; omega) fun k _ ↦ by ring
  · omega
  · omega
  · simp only [Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_neg, map_sum, map_mul,
      map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply]
    congr 1
    refine Finset.sum_congr (by congr 1; omega) fun k _ ↦ by ring

theorem rkhsKernel_smul_unit (n : ℕ) (P : ℂ[X]) (θ : ℝ) (w z : ℂ) :
    rkhsKernel n (C (Complex.exp (Complex.I * θ)) * P) w z = rkhsKernel n P w z := by
  let α : ℂ := Complex.exp (Complex.I * θ)
  have hα_mul : α * starRingEnd ℂ α = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm : ‖α‖ = 1 := by simp [α]
    rw [hnorm]; norm_num
  have hpoly : rkhsKernelPoly n (C α * P) w = rkhsKernelPoly n P w := by
    simp only [rkhsKernelPoly_def, Polynomial.coeff_C_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul (starRingEnd ℂ),
      show α * P.coeff i * (starRingEnd ℂ α * starRingEnd ℂ (P.coeff j)) =
        (α * starRingEnd ℂ α) * (P.coeff i * starRingEnd ℂ (P.coeff j)) by ring, hα_mul, one_mul]
  rw [rkhsKernel_def, rkhsKernel_def, hpoly]

private lemma eval_map_conj (p : ℂ[X]) (u : ℂ) :
    (p.map (starRingEnd ℂ)).eval u = starRingEnd ℂ (p.eval (starRingEnd ℂ u)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp

private lemma rkhsInner_rkhsKernelPoly_of_ball {n : ℕ} {P Q : ℂ[X]} (hP : IsRKHSPoly n P)
    (hQ : Q.natDegree ≤ n) {w : ℂ} (hw : ‖w‖ < 1) :
    rkhsInner P Q (rkhsKernelPoly n P w) = Q.eval w := by
  have hQ_deg : Q.degree ≤ (n : WithBot ℕ) := Polynomial.natDegree_le_iff_degree_le.mp hQ
  have hP_deg := hP.degree_eq.le
  let f₁ : ℂ → ℂ := fun z ↦ Q.eval z * P.eval w / P.eval z
  let f₂ : ℂ → ℂ := fun z ↦
    (z / (z - w)) *
      (Q.eval z * (Polynomial.circleStar (n + 1) P).eval w /
        (Polynomial.circleStar (n + 1) P).eval z)
  have hsphere : Set.EqOn
      (fun z : ℂ ↦ Q.eval z * starRingEnd ℂ (rkhsKernel n P w z) / ((‖P.eval z‖ ^ 2 : ℝ) : ℂ))
      (fun z : ℂ ↦ ((z - 0) / (z - w)) • f₁ z - f₂ z) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    intro z hz
    rw [abs_one, mem_sphere_zero_iff_norm] at hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    have hzw_ne : z - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hz]
    have hconj_z : starRingEnd ℂ z = z⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
    have hzw1 : starRingEnd ℂ z * w ≠ 1 := by
      intro h
      have hnorm := congrArg norm h
      rw [norm_mul, Complex.norm_conj, hz, one_mul, norm_one] at hnorm
      linarith
    have hnorm_sq : ((‖P.eval z‖ ^ 2 : ℝ) : ℂ) = P.eval z * starRingEnd ℂ (P.eval z) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    let zc : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    have hstar_z : (Polynomial.circleStar (n + 1) P).eval z =
        z ^ (n + 1) * starRingEnd ℂ (P.eval z) :=
      Polynomial.eval_circleStar_circle (n + 1) hP_deg zc
    have hP_ne : P.eval z ≠ 0 := hP.eval_circle_ne_zero zc
    have hstar_conj : starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval z) =
        (z⁻¹) ^ (n + 1) * P.eval z := by
      rw [hstar_z, map_mul, map_pow, hconj_z, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hker : starRingEnd ℂ (rkhsKernel n P w z) = rkhsKernel n P z w :=
      rkhsKernel_conj_symm n P w z
    dsimp only
    rw [hker, rkhsKernel_eq_div hP_deg hzw1, hnorm_sq, hstar_conj, sub_zero, smul_eq_mul]
    have hden : 1 - starRingEnd ℂ z * w = (z - w) / z := by
      rw [hconj_z]; field_simp [hz_ne]
    rw [hden]
    have hstar_ratio : (z⁻¹) ^ (n + 1) * P.eval z / (P.eval z * starRingEnd ℂ (P.eval z)) =
        1 / (Polynomial.circleStar (n + 1) P).eval z := by
      rw [hstar_z]
      field_simp [hz_ne, hP_ne]
      rw [one_div, ← mul_pow, inv_mul_cancel₀ hz_ne, one_pow]
    calc
      Q.eval z *
          ((P.eval w * starRingEnd ℂ (P.eval z) -
              (Polynomial.circleStar (n + 1) P).eval w * ((z⁻¹) ^ (n + 1) * P.eval z)) /
            ((z - w) / z)) /
          (P.eval z * starRingEnd ℂ (P.eval z))
          = (z / (z - w)) * (Q.eval z * P.eval w * starRingEnd ℂ (P.eval z) /
              (P.eval z * starRingEnd ℂ (P.eval z))) -
            (z / (z - w)) * (Q.eval z * (Polynomial.circleStar (n + 1) P).eval w *
              ((z⁻¹) ^ (n + 1) * P.eval z / (P.eval z * starRingEnd ℂ (P.eval z)))) := by
            field_simp [hz_ne, hzw_ne, hP_ne]
      _ = (z / (z - w)) * (Q.eval z * P.eval w / P.eval z) -
            (z / (z - w)) * (Q.eval z * (Polynomial.circleStar (n + 1) P).eval w /
              (Polynomial.circleStar (n + 1) P).eval z) := by
            rw [hstar_ratio]
            have h1 : Q.eval z * P.eval w * starRingEnd ℂ (P.eval z) /
                (P.eval z * starRingEnd ℂ (P.eval z)) = Q.eval z * P.eval w / P.eval z := by
              have hc : starRingEnd ℂ (P.eval z) ≠ 0 :=
                (map_ne_zero_iff _ (RingHom.injective _)).mpr hP_ne
              field_simp [hP_ne, hc]
            rw [h1]; ring
  have hci1 : CircleIntegrable (fun z : ℂ ↦ ((z - 0) / (z - w)) • f₁ z) 0 1 := by
    have hcont : Continuous (fun θ : ℝ ↦ ((circleMap 0 1 θ - 0) / (circleMap 0 1 θ - w)) •
        f₁ (circleMap 0 1 θ)) := by
      refine Continuous.smul (Continuous.div ((continuous_circleMap 0 1).sub continuous_const)
        ((continuous_circleMap 0 1).sub continuous_const) fun θ ↦ sub_ne_zero.mpr fun h ↦ by
          have hn := norm_circleMap_zero 1 θ
          rw [h, abs_one] at hn; linarith) ?_
      refine ((Q.continuous.comp (continuous_circleMap 0 1)).mul continuous_const).div
        (P.continuous.comp (continuous_circleMap 0 1)) fun θ ↦ ?_
      exact hP.eval_ne_zero_closedBall (by simp [norm_circleMap_zero])
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  have hci2 : CircleIntegrable f₂ 0 1 := by
    have hcont : Continuous (fun θ : ℝ ↦ f₂ (circleMap 0 1 θ)) := by
      refine (Continuous.div (continuous_circleMap 0 1)
        ((continuous_circleMap 0 1).sub continuous_const) fun θ ↦ sub_ne_zero.mpr fun h ↦ by
          have hn := norm_circleMap_zero 1 θ
          rw [h, abs_one] at hn; linarith).mul ?_
      refine ((Q.continuous.comp (continuous_circleMap 0 1)).mul continuous_const).div
        ((Polynomial.circleStar (n + 1) P).continuous.comp (continuous_circleMap 0 1))
        fun θ ↦ hP.circleStar_eval_ne_zero_of_one_le_norm (by simp [norm_circleMap_zero])
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  rw [rkhsInner_eq_circleAverage]
  have hcongr : Real.circleAverage (fun z : ℂ ↦
      Q.eval z * starRingEnd ℂ ((rkhsKernelPoly n P w).eval z) / ((‖P.eval z‖ ^ 2 : ℝ) : ℂ)) 0 1 =
      Real.circleAverage (fun z : ℂ ↦ ((z - 0) / (z - w)) • f₁ z - f₂ z) 0 1 :=
    Real.circleAverage_congr_sphere (by simpa [rkhsKernelPoly_eval] using hsphere)
  rw [hcongr, Real.circleAverage_fun_sub hci1 hci2]
  have havg1 : Real.circleAverage (fun z : ℂ ↦ ((z - 0) / (z - w)) • f₁ z) 0 1 = f₁ w := by
    have hdiff1 : DiffContOnCl ℂ f₁ (Metric.ball (0 : ℂ) |(1 : ℝ)|) := by
      have hdiff_on : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ f₁ z := fun z hz ↦
        ((Q.differentiableAt.mul (differentiableAt_const _)).div P.differentiableAt
          (hP.eval_ne_zero_closedBall (by simpa using hz)))
      refine ⟨fun z hz ↦
          (hdiff_on z (Metric.ball_subset_closedBall (by simpa using hz))).differentiableWithinAt,
        fun z hz ↦ ?_⟩
      have hcl : z ∈ Metric.closedBall (0 : ℂ) 1 := by
        simpa [closure_ball (0 : ℂ) one_ne_zero] using hz
      exact (hdiff_on z hcl).continuousAt.continuousWithinAt
    exact hdiff1.circleAverage_smul_div (by simpa using hw)
  have hf1_w : f₁ w = Q.eval w := by
    dsimp [f₁]
    exact mul_div_cancel_right₀ _ (hP.eval_ne_zero_of_norm_lt_one hw)
  have havg2 : Real.circleAverage f₂ 0 1 = 0 := by
    rw [← Real.circleAverage_zero_one_congr_inv]
    let Qrev : ℂ[X] := (Polynomial.circleStar n Q).map (starRingEnd ℂ)
    let Pconj : ℂ[X] := P.map (starRingEnd ℂ)
    let h₂ : ℂ → ℂ := fun u ↦
      u * Qrev.eval u * (Polynomial.circleStar (n + 1) P).eval w / ((1 - w * u) * Pconj.eval u)
    have hsphere2 : Set.EqOn (fun u : ℂ ↦ f₂ u⁻¹) h₂ (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
      intro u hu
      rw [abs_one, mem_sphere_zero_iff_norm] at hu
      have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
      have h1wu : 1 - w * u ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
        have hnw := congrArg norm heq
        rw [norm_one, norm_mul, hu, mul_one] at hnw
        linarith
      have hPconj_ne : Pconj.eval u ≠ 0 := by
        rw [show Pconj = P.map (starRingEnd ℂ) from rfl, eval_map_conj]
        exact (map_ne_zero_iff _ (RingHom.injective _)).mpr
          (hP.eval_ne_zero_closedBall (by rw [Complex.norm_conj, hu]))
      have hQ_inv : Q.eval u⁻¹ = (u⁻¹) ^ n * Qrev.eval u := by
        have hstarQ : (Polynomial.circleStar n Q).eval (starRingEnd ℂ u) =
            (starRingEnd ℂ u) ^ n * starRingEnd ℂ (Q.eval u⁻¹) := by
          rw [Polynomial.eval_circleStar_eq_pow_mul_conj_eval n hQ_deg
            ((map_ne_zero_iff _ (RingHom.injective _)).mpr hu_ne)]
          simp
        have hconjQ : Qrev.eval u =
            starRingEnd ℂ ((Polynomial.circleStar n Q).eval (starRingEnd ℂ u)) := by
          rw [show Qrev = (Polynomial.circleStar n Q).map (starRingEnd ℂ) from rfl, eval_map_conj]
        have hu_pow : u ^ n * (u⁻¹) ^ n = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hu_ne, one_pow]
        rw [hconjQ, hstarQ, map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply,
          RingHomCompTriple.comp_apply, RingHom.id_apply, ← mul_assoc,
          mul_comm ((u⁻¹) ^ n) (u ^ n), hu_pow, one_mul]
      have hPstar_inv : (Polynomial.circleStar (n + 1) P).eval u⁻¹ =
          (u⁻¹) ^ (n + 1) * Pconj.eval u := by
        rw [Polynomial.eval_circleStar_eq_pow_mul_conj_eval (n + 1) hP_deg (inv_ne_zero hu_ne),
          show Pconj = P.map (starRingEnd ℂ) from rfl, eval_map_conj]
        simp
      dsimp only [f₂, h₂]
      rw [hQ_inv, hPstar_inv]
      have hfrac : u⁻¹ / (u⁻¹ - w) = 1 / (1 - w * u) := by
        field_simp [hu_ne, h1wu]
      rw [hfrac, pow_succ (u⁻¹) n]
      field_simp [hu_ne, h1wu, hPconj_ne]
    have hdiff2 : DiffContOnCl ℂ h₂ (Metric.ball (0 : ℂ) |(1 : ℝ)|) := by
      have hdiff_on : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ h₂ u := fun u hu ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        have h1wu : 1 - w * u ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
          have hnw := congrArg norm heq
          rw [norm_one, norm_mul] at hnw
          have : ‖w‖ * ‖u‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg w)
          linarith
        have hPconj_ne : Pconj.eval u ≠ 0 := by
          rw [show Pconj = P.map (starRingEnd ℂ) from rfl, eval_map_conj]
          exact (map_ne_zero_iff _ (RingHom.injective _)).mpr
            (hP.eval_ne_zero_closedBall (by rwa [Complex.norm_conj]))
        refine ((differentiableAt_id.mul Qrev.differentiableAt).mul
          (differentiableAt_const _)).div ?_ (mul_ne_zero h1wu hPconj_ne)
        exact ((differentiableAt_const _).sub
          ((differentiableAt_const _).mul differentiableAt_id)).mul Pconj.differentiableAt
      refine ⟨fun u hu ↦
          (hdiff_on u (Metric.ball_subset_closedBall (by simpa using hu))).differentiableWithinAt,
        fun u hu ↦ ?_⟩
      have hcl : u ∈ Metric.closedBall (0 : ℂ) 1 := by
        simpa [closure_ball (0 : ℂ) one_ne_zero] using hu
      exact (hdiff_on u hcl).continuousAt.continuousWithinAt
    rw [Real.circleAverage_congr_sphere hsphere2, hdiff2.circleAverage]
    simp [h₂]
  rw [havg1, hf1_w, havg2, sub_zero]

/-- The reproducing property `(3.3)` of `rkhsKernelPoly` in `H_n(P)`: for every polynomial `Q` of
degree at most `n` and every `w : ℂ`, `rkhsInner P Q (rkhsKernelPoly n P w) = Q.eval w`. -/
theorem rkhsInner_rkhsKernelPoly {n : ℕ} {P Q : ℂ[X]} (hP : IsRKHSPoly n P)
    (hQ : Q.natDegree ≤ n) (w : ℂ) :
    rkhsInner P Q (rkhsKernelPoly n P w) = Q.eval w := by
  let v : Fin (n + 1) → ℂ := fun j ↦ (((j : ℝ) / (2 * (n + 1 : ℝ)) : ℝ) : ℂ)
  have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin (n + 1))) := fun a _ b _ hab ↦ by
    have hre := congrArg Complex.re hab
    simp only [v, Complex.ofReal_re] at hre
    have hpos : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
    have heq : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hpos.ne').mp hre
    exact Fin.ext (Nat.cast_injective heq)
  have hv_ball : ∀ j : Fin (n + 1), ‖v j‖ < 1 := fun j ↦ by
    dsimp only [v]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hj : (j : ℝ) < n + 1 := by exact_mod_cast j.isLt
    have hpos : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
    rw [div_lt_one hpos]
    linarith
  let L : Fin (n + 1) → ℂ[X] := fun j ↦
    C ((∏ k ∈ Finset.univ.erase j, (v j - v k))⁻¹) *
      ∏ k ∈ Finset.univ.erase j, (X - C (v k))
  have hQ_deg : Q.degree < ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
    rw [Finset.card_fin]
    exact (Polynomial.natDegree_le_iff_degree_le.mp hQ).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  have hK_deg : ∀ z : ℂ,
      (rkhsKernelPoly n P z).degree < ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) :=
    fun z ↦ by
      rw [Finset.card_fin]
      exact (degree_rkhsKernelPoly_le n P z).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  have hinterp_eval : ∀ (f : ℂ[X]),
      f.degree < ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) → ∀ u : ℂ,
      f.eval u = ∑ j : Fin (n + 1), f.eval (v j) * (L j).eval u := by
    intro f hf u
    conv_lhs => rw [Lagrange.eq_interpolate hv_inj hf, Lagrange.interpolate_eq_sum]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, L, div_eq_mul_inv]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hK_poly_eq : rkhsKernelPoly n P w =
      ∑ j : Fin (n + 1), C (starRingEnd ℂ ((L j).eval w)) * rkhsKernelPoly n P (v j) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    have hall : ∀ z : ℂ, (rkhsKernelPoly n P w).eval z =
        (∑ j : Fin (n + 1),
          C (starRingEnd ℂ ((L j).eval w)) * rkhsKernelPoly n P (v j)).eval z := by
      intro z
      rw [rkhsKernelPoly_eval, ← rkhsKernel_conj_symm n P z w, ← rkhsKernelPoly_eval,
        hinterp_eval (rkhsKernelPoly n P z) (hK_deg z) w, map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, map_mul, rkhsKernelPoly_eval,
        rkhsKernel_conj_symm]
      ring
    simp_rw [hall]
    exact Set.infinite_univ
  rw [hK_poly_eq, rkhsInner_sum_right hP.eval_circle_ne_zero]
  simp_rw [rkhsInner_C_mul_right, RingHomCompTriple.comp_apply, RingHom.id_apply]
  calc
    ∑ j : Fin (n + 1), (L j).eval w * rkhsInner P Q (rkhsKernelPoly n P (v j))
        = ∑ j : Fin (n + 1), (L j).eval w * Q.eval (v j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [rkhsInner_rkhsKernelPoly_of_ball hP hQ (hv_ball j)]
    _ = ∑ j : Fin (n + 1), Q.eval (v j) * (L j).eval w :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    _ = Q.eval w := (hinterp_eval Q hQ_deg w).symm

theorem rkhsKernel_eq_inner {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P) (w z : ℂ) :
    rkhsKernel n P w z = rkhsInner P (rkhsKernelPoly n P w) (rkhsKernelPoly n P z) :=
  (rkhsInner_rkhsKernelPoly hP (natDegree_rkhsKernelPoly_le n P w) z).symm

theorem rkhsKernelPoly_ne_zero {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P) (w : ℂ) :
    rkhsKernelPoly n P w ≠ 0 := by
  intro h0
  have h1 := rkhsInner_rkhsKernelPoly hP (by simp : (1 : ℂ[X]).natDegree ≤ n) w
  rw [h0, rkhsInner_zero_right, Polynomial.eval_one] at h1
  exact zero_ne_one h1

theorem rkhsKernel_diag_im {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P) (w : ℂ) :
    (rkhsKernel n P w w).im = 0 := by
  rw [rkhsKernel_eq_inner hP w w]
  exact rkhsInner_self_im hP.eval_circle_ne_zero (rkhsKernelPoly n P w)

theorem rkhsKernel_diag_pos {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P) (w : ℂ) :
    0 < (rkhsKernel n P w w).re := by
  rw [rkhsKernel_eq_inner hP w w]
  exact rkhsInner_self_re_pos hP.eval_circle_ne_zero (rkhsKernelPoly_ne_zero hP w)

theorem rkhsKernel_diag_eq_ofReal {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P) (w : ℂ) :
    rkhsKernel n P w w = ((rkhsKernel n P w w).re : ℂ) :=
  Complex.ext rfl (rkhsKernel_diag_im hP w)

theorem rkhsKernel_diag_ne_zero {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P) (w : ℂ) :
    rkhsKernel n P w w ≠ 0 := by
  intro h0
  have hpos := rkhsKernel_diag_pos hP w
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private lemma X_mul_derivative_circleStar {n : ℕ} {P : ℂ[X]}
    (hdeg : P.degree ≤ ((n + 1 : ℕ) : WithBot ℕ)) :
    X * (Polynomial.circleStar (n + 1) P).derivative =
      ((n + 1 : ℂ) • Polynomial.circleStar (n + 1) P) -
        Polynomial.circleStar (n + 1) (X * P.derivative) := by
  ext k
  rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  cases k with
  | zero =>
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul,
      Polynomial.coeff_circleStar, Polynomial.coeff_circleStar, ite_eq_left (Nat.zero_le _),
      ite_eq_left (Nat.zero_le _), Nat.sub_zero, Polynomial.coeff_X_mul,
      Polynomial.coeff_derivative, map_mul]
    simp [mul_comm]
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_circleStar,
      Polynomial.coeff_circleStar]
    by_cases hk : k + 1 ≤ n + 1
    · rw [ite_eq_left hk, ite_eq_left hk, Nat.succ_sub_succ_eq_sub]
      rcases eq_or_ne (n - k) 0 with hnk | hnk
      · have hkeq : k = n := by omega
        subst hkeq
        simp [Polynomial.coeff_derivative, mul_comm]
      · rw [show n - k = (n - k - 1) + 1 by omega, Polynomial.coeff_X_mul,
          Polynomial.coeff_derivative]
        have hidx : n - k - 1 + 1 = n + 1 - (k + 1) := by omega
        rw [hidx, map_mul]
        push_cast
        have hcast : (n : ℂ) + 1 - (((n - k - 1 : ℕ) : ℂ) + 1) = (k : ℂ) + 1 := by
          have hnat : n - k - 1 + (k + 1) = n := by omega
          have hnatC : ((n - k - 1 : ℕ) : ℂ) + ((k + 1 : ℕ) : ℂ) = (n : ℂ) := by
            exact_mod_cast hnat
          push_cast at hnatC
          linear_combination -hnatC
        rw [map_add, map_natCast, map_one]
        linear_combination -(starRingEnd ℂ (P.coeff (n - k))) * hcast
    · rw [ite_eq_right hk, ite_eq_right hk]
      simp

/-- Circle-diagonal derivative formula `(3.8)` for `rkhsKernel`: for `‖z‖ = 1`,
`K_n(z, z) = (n + 1) ‖P(z)‖² - 2 Re(z P'(z) conj(P(z)))`. -/
theorem rkhsKernel_self_circle {n : ℕ} {P : ℂ[X]}
    (hdeg : P.degree ≤ ((n + 1 : ℕ) : WithBot ℕ)) {z : ℂ} (hz : ‖z‖ = 1) :
    rkhsKernel n P z z =
      (((n + 1 : ℝ) * ‖P.eval z‖ ^ 2 -
        2 * (z * P.derivative.eval z * starRingEnd ℂ (P.eval z)).re : ℝ) : ℂ) := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hconj_z : starRingEnd ℂ z = z⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  have hderiv := congrArg Polynomial.derivative (one_sub_C_conj_mul_X_mul_rkhsKernelPoly hdeg z)
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_C, zero_mul, Polynomial.derivative_X, mul_one, zero_sub] at hderiv
  have hev := congrArg (Polynomial.eval z) hderiv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, zero_add,
    rkhsKernelPoly_eval] at hev
  have h1zz : 1 - starRingEnd ℂ z * z = 0 := by rw [hconj_z, inv_mul_cancel₀ hz_ne, sub_self]
  rw [h1zz, zero_mul, add_zero] at hev
  have hker_eq : rkhsKernel n P z z =
      -z * (starRingEnd ℂ (P.eval z) * P.derivative.eval z -
        starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval z) *
          (Polynomial.circleStar (n + 1) P).derivative.eval z) := by
    have hmul := congrArg (fun u : ℂ ↦ z * u) hev
    calc
      rkhsKernel n P z z = (z * starRingEnd ℂ z) * rkhsKernel n P z z := by
        rw [hconj_z, mul_inv_cancel₀ hz_ne, one_mul]
      _ = -(z * (-(starRingEnd ℂ z) * rkhsKernel n P z z)) := by ring
      _ = -z * (starRingEnd ℂ (P.eval z) * P.derivative.eval z -
            starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval z) *
              (Polynomial.circleStar (n + 1) P).derivative.eval z) := by
          rw [hmul]; ring
  let zc : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  have hstar_z : (Polynomial.circleStar (n + 1) P).eval z =
      z ^ (n + 1) * starRingEnd ℂ (P.eval z) :=
    Polynomial.eval_circleStar_circle (n + 1) hdeg zc
  have hderiv_star_z : z * (Polynomial.circleStar (n + 1) P).derivative.eval z =
      (n + 1 : ℂ) * (Polynomial.circleStar (n + 1) P).eval z -
        z ^ (n + 1) * starRingEnd ℂ (z * P.derivative.eval z) := by
    have hx := congrArg (Polynomial.eval z) (X_mul_derivative_circleStar hdeg)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_smul,
      smul_eq_mul] at hx
    have hdeg_xp : (X * P.derivative).degree ≤ ((n + 1 : ℕ) : WithBot ℕ) := by
      have hnd : P.derivative.natDegree ≤ n := by
        have := Polynomial.natDegree_derivative_le P
        have := Polynomial.natDegree_le_of_degree_le hdeg
        omega
      exact Polynomial.natDegree_le_iff_degree_le.mp
        (Polynomial.natDegree_mul_le.trans (by simp only [Polynomial.natDegree_X]; omega))
    rw [hx, Polynomial.eval_circleStar_circle (n + 1) hdeg_xp zc]
    simp [zc]
  have hstar_conj : starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval z) =
      (z⁻¹) ^ (n + 1) * P.eval z := by
    rw [hstar_z, map_mul, map_pow, hconj_z, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hzpow : (z⁻¹) ^ (n + 1) * z ^ (n + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hz_ne, one_pow]
  have hnorm_sq : (‖P.eval z‖ : ℂ) ^ 2 = P.eval z * starRingEnd ℂ (P.eval z) := by
    rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2re : (2 : ℂ) * ((z * P.derivative.eval z * starRingEnd ℂ (P.eval z)).re : ℂ) =
      z * P.derivative.eval z * starRingEnd ℂ (P.eval z) +
        starRingEnd ℂ (z * P.derivative.eval z) * P.eval z := by
    have hsum := Complex.add_conj (z * P.derivative.eval z * starRingEnd ℂ (P.eval z))
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at hsum ⊢
    push_cast at hsum
    rw [← hsum]
  rw [hker_eq]
  push_cast
  rw [hnorm_sq, h2re]
  calc
    -z * (starRingEnd ℂ (P.eval z) * P.derivative.eval z -
        starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval z) *
          (Polynomial.circleStar (n + 1) P).derivative.eval z)
        = -((z * P.derivative.eval z) * starRingEnd ℂ (P.eval z)) +
            starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval z) *
              (z * (Polynomial.circleStar (n + 1) P).derivative.eval z) := by ring
    _ = -(z * P.derivative.eval z * starRingEnd ℂ (P.eval z)) +
          ((z⁻¹) ^ (n + 1) * z ^ (n + 1)) * P.eval z *
            ((n + 1 : ℂ) * starRingEnd ℂ (P.eval z) -
              starRingEnd ℂ (z * P.derivative.eval z)) := by
          rw [hstar_conj, hderiv_star_z, hstar_z]; ring
    _ = ((n + 1 : ℂ) * (P.eval z * starRingEnd ℂ (P.eval z)) -
          (z * P.derivative.eval z * starRingEnd ℂ (P.eval z) +
            starRingEnd ℂ (z * P.derivative.eval z) * P.eval z)) := by
          rw [hzpow, one_mul]; ring

end Papers.arxiv_2606_02299
