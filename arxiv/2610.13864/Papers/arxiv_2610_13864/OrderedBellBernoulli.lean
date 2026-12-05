module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin N. Huxley, Matthew C. Lettington,
   Karl Michael Schmidt, "On Divisor Function Polynomials and Dirichlet Series",
   arXiv:2610.13864 (v1), https://arxiv.org/abs/2610.13864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_13864.OrderedBellPolynomials

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Explicit Ordered Bell Root Sets and Bernoulli–Stirling Integral Identities

This module establishes the explicit centered expansions and complex root characterizations of the
reduced ordered Bell polynomials $f_4$ and $f_5$ (supporting Example 4.5 of `arXiv:2610.13864v1`)
together with Kellner's Bernoulli–Stirling identity and the interval integral representations of
$B_j$ and $B_j^+$ (supporting Theorem 4.6), under standard Lean axioms.

## Main declarations

* `reducedFubiniPoly_four`, `aeval_sub_half_reducedFubiniPoly_four`,
  `aeval_complex_reducedFubiniPoly_four_eq_zero_iff`: explicit cubic form and three roots of $f_4$.
* `reducedFubiniPoly_five`, `fubiniFiveRootOffset`, `fubiniFiveRootSetP`, `fubiniFiveRootSetQ`,
  `aeval_reducedFubiniPoly_five_eq_zero_iff`, `aeval_sub_one_reducedFubiniPoly_five_eq_zero_iff`,
  `ncard_fubiniFiveRootSetP`, `ncard_fubiniFiveRootSetQ`,
  `aeval_reducedFubiniPoly_four_ne_zero_of_mem_fubiniFiveRootSetP`,
  `aeval_sub_one_reducedFubiniPoly_four_ne_zero_of_mem_fubiniFiveRootSetQ`: explicit quartic form
  and nested-radical root sets of $f_5(X)$ and $f_5(X - 1)$, and nonvanishing of $f_4$ thereon.
* `bernoulli_eq_sum_stirlingSecond`, `bernoulli_eq_sum_Icc_stirlingSecond`,
  `bernoulli'_eq_sum_Icc_stirlingSecond`, `integral_fubiniPoly_neg_one_zero`,
  `integral_signedFubiniPoly_zero_one`: Kellner's Bernoulli–Stirling formulas and interval
  integrals of $F_j$ and $F_j^-$.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 4
  (`\label{sec:Bell}`):
  * Example 4.5: `reducedFubiniPoly_four`, `aeval_complex_reducedFubiniPoly_four_eq_zero_iff`,
    `reducedFubiniPoly_five`, `fubiniFiveRootOffset`, `fubiniFiveRootSetP`, `fubiniFiveRootSetQ`,
    `aeval_reducedFubiniPoly_five_eq_zero_iff`, `aeval_sub_one_reducedFubiniPoly_five_eq_zero_iff`,
    `ncard_fubiniFiveRootSetP`, `ncard_fubiniFiveRootSetQ`,
    `aeval_reducedFubiniPoly_four_ne_zero_of_mem_fubiniFiveRootSetP`,
    `aeval_sub_one_reducedFubiniPoly_four_ne_zero_of_mem_fubiniFiveRootSetQ`.
  * Proof of Theorem 4.6 (`\label{thm11sf}`): `bernoulli_eq_sum_stirlingSecond`,
    `bernoulli_eq_sum_Icc_stirlingSecond`, `bernoulli'_eq_sum_Icc_stirlingSecond`,
    `integral_fubiniPoly_neg_one_zero`, `integral_signedFubiniPoly_zero_one`.
-/

public section

namespace Papers.arxiv_2610_13864

open Finset
open scoped Polynomial

section OrdersFourAndFive

open Polynomial

/-- Explicit expansion $f_4(X) = 1 + 14 X + 36 X^2 + 24 X^3$ in $\mathbb{Z}[X]$. -/
theorem reducedFubiniPoly_four :
    reducedFubiniPoly 4 = 1 + 14 * X + 36 * X ^ 2 + 24 * X ^ 3 := by
  rw [reducedFubiniPoly_def]
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hs : (Nat.stirlingSecond 4 1, Nat.stirlingSecond 4 2, Nat.stirlingSecond 4 3,
      Nat.stirlingSecond 4 4) = (1, 7, 6, 1) := by decide
  rw [hIcc]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton, (Prod.mk.inj hs).1, (Prod.mk.inj (Prod.mk.inj hs).2).1,
    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hs).2).2).1,
    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hs).2).2).2]
  have hf1 : (Nat.factorial 1 : ℤ) = 1 := by decide
  have hf2 : (Nat.factorial 2 : ℤ) = 2 := by decide
  have hf3 : (Nat.factorial 3 : ℤ) = 6 := by decide
  have hf4 : (Nat.factorial 4 : ℤ) = 24 := by decide
  rw [hf1, hf2, hf3, hf4]
  simp only [Nat.cast_one, smul_eq_C_mul]
  norm_num
  ring

/-- Centered evaluation $f_4(y - \frac{1}{2}) = 24 y^3 - 4 y$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem aeval_sub_half_reducedFubiniPoly_four_algebra {R : Type*} [CommRing R] [Algebra ℚ R]
    (y : R) :
    aeval (y - algebraMap ℚ R (1 / 2)) (reducedFubiniPoly 4) = 24 * y ^ 3 - 4 * y := by
  set h : R := algebraMap ℚ R (1 / 2)
  have hh : 2 * h = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  rw [reducedFubiniPoly_four]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, aeval_X]
  linear_combination (-12 * h ^ 2 + 12 * h - 1 + (36 * h - 18) * y - 36 * y ^ 2) * hh

/-- Centered evaluation $f_4(y - \frac{1}{2}) = 24 y^3 - 4 y$ over any characteristic-zero field
$K$. -/
theorem aeval_sub_half_reducedFubiniPoly_four {K : Type*} [Field K] [CharZero K] (y : K) :
    aeval (y - 1 / 2) (reducedFubiniPoly 4) = 24 * y ^ 3 - 4 * y := by
  rw [reducedFubiniPoly_four]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, aeval_X]
  ring

/-- Complete characterization of the complex roots of $f_4$:
$f_4(x) = 0 \iff x = -\frac{1}{2} \lor x = -\frac{1}{2} + \frac{1}{\sqrt{6}} \lor
x = -\frac{1}{2} - \frac{1}{\sqrt{6}}$. -/
theorem aeval_complex_reducedFubiniPoly_four_eq_zero_iff (x : ℂ) :
    aeval x (reducedFubiniPoly 4) = 0 ↔
      x = -1 / 2 ∨ x = -1 / 2 + 1 / (Real.sqrt 6 : ℂ) ∨ x = -1 / 2 - 1 / (Real.sqrt 6 : ℂ) := by
  set y : ℂ := x + 1 / 2
  set r : ℂ := 1 / (Real.sqrt 6 : ℂ)
  have hx : x = y - 1 / 2 := by dsimp [y]; ring
  have hrsq : r ^ 2 = 1 / 6 := by
    dsimp [r]
    have h6_real : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h6_cplx : ((Real.sqrt 6 : ℂ)) ^ 2 = 6 := by exact_mod_cast h6_real
    have h6_ne : (Real.sqrt 6 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
    field_simp [h6_ne]
    exact h6_cplx.symm
  have hfac : 24 * y ^ 3 - 4 * y = 24 * y * (y - r) * (y + r) := by
    linear_combination 24 * y * hrsq
  rw [hx, aeval_sub_half_reducedFubiniPoly_four, hfac]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero, add_eq_zero_iff_eq_neg]
  constructor
  · rintro ((hy | hy) | hy)
    · left; rw [hy]; norm_num
    · right; left; rw [hy]; ring
    · right; right; rw [hy]; ring
  · rintro (h | h | h)
    · left; left; linear_combination h
    · left; right; linear_combination h
    · right; linear_combination h

/-- Explicit expansion $f_5(X) = 1 + 30 X + 150 X^2 + 240 X^3 + 120 X^4$ in $\mathbb{Z}[X]$. -/
theorem reducedFubiniPoly_five :
    reducedFubiniPoly 5 = 1 + 30 * X + 150 * X ^ 2 + 240 * X ^ 3 + 120 * X ^ 4 := by
  rw [← derivative_mul_reducedFubiniPoly (n := 4) (by decide), reducedFubiniPoly_four]
  have hmul :
      X * (1 + X) * (1 + 14 * X + 36 * X ^ 2 + 24 * X ^ 3 : ℤ[X]) =
        X + C 15 * X ^ 2 + C 50 * X ^ 3 + C 60 * X ^ 4 + C 24 * X ^ 5 := by
    simp only [map_ofNat]
    ring
  rw [hmul, derivative_add, derivative_add, derivative_add, derivative_add, derivative_X,
    derivative_C_mul, derivative_C_mul, derivative_C_mul, derivative_C_mul,
    derivative_X_pow, derivative_X_pow, derivative_X_pow, derivative_X_pow]
  simp only [map_ofNat]
  norm_num
  ring

/-- Centered evaluation $f_5(y - \frac{1}{2}) = 120 y^4 - 30 y^2 + 1$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem aeval_sub_half_reducedFubiniPoly_five_algebra {R : Type*} [CommRing R] [Algebra ℚ R]
    (y : R) :
    aeval (y - algebraMap ℚ R (1 / 2)) (reducedFubiniPoly 5) = 120 * y ^ 4 - 30 * y ^ 2 + 1 := by
  set h : R := algebraMap ℚ R (1 / 2)
  have hh : 2 * h = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  rw [reducedFubiniPoly_five]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, aeval_X]
  linear_combination (-240 * y ^ 3 + (360 * h - 180) * y ^ 2 +
    (-240 * h ^ 2 + 240 * h - 30) * y + (60 * h ^ 3 - 90 * h ^ 2 + 30 * h)) * hh

/-- Centered evaluation $f_5(y - \frac{1}{2}) = 120 y^4 - 30 y^2 + 1$ over any characteristic-zero
field $K$. -/
theorem aeval_sub_half_reducedFubiniPoly_five {K : Type*} [Field K] [CharZero K] (y : K) :
    aeval (y - 1 / 2) (reducedFubiniPoly 5) = 120 * y ^ 4 - 30 * y ^ 2 + 1 := by
  rw [reducedFubiniPoly_five]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, aeval_X]
  ring

/-- Real radical offset $s_1 \cdot \frac{1}{2} \sqrt{\frac{1}{2} + s_2 \cdot \frac{1}{2}
\sqrt{\frac{7}{15}}}$ parametrizing the roots of $f_5(X)$ and $f_5(X - 1)$ for signs
$s_1, s_2 \in \{1, -1\}$. -/
noncomputable def fubiniFiveRootOffset (s₁ s₂ : ℝ) : ℝ :=
  s₁ * (1 / 2) * Real.sqrt (1 / 2 + s₂ * (1 / 2) * Real.sqrt (7 / 15))

/-- Definitional unfolding of `fubiniFiveRootOffset`. -/
theorem fubiniFiveRootOffset_def (s₁ s₂ : ℝ) :
    fubiniFiveRootOffset s₁ s₂ =
      s₁ * (1 / 2) * Real.sqrt (1 / 2 + s₂ * (1 / 2) * Real.sqrt (7 / 15)) := by rfl

/-- The four-element complex root set
$\left\{-\frac{1}{2} + \mathrm{fubiniFiveRootOffset}(s_1, s_2) \;\middle|\; s_1, s_2 \in \{1, -1\}
\right\}$ of `reducedFubiniPoly 5`. -/
def fubiniFiveRootSetP : Set ℂ :=
  {z : ℂ | ∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
    z = (-1 / 2 : ℂ) + (fubiniFiveRootOffset s₁ s₂ : ℂ)}

/-- Definitional unfolding of `fubiniFiveRootSetP`. -/
theorem fubiniFiveRootSetP_def :
    fubiniFiveRootSetP =
      {z : ℂ | ∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        z = (-1 / 2 : ℂ) + (fubiniFiveRootOffset s₁ s₂ : ℂ)} := by rfl

@[simp, grind =]
theorem mem_fubiniFiveRootSetP (z : ℂ) :
    z ∈ fubiniFiveRootSetP ↔
      ∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        z = (-1 / 2 : ℂ) + (fubiniFiveRootOffset s₁ s₂ : ℂ) := by rfl

/-- The four-element complex root set
$\left\{\frac{1}{2} + \mathrm{fubiniFiveRootOffset}(s_1, s_2) \;\middle|\; s_1, s_2 \in \{1, -1\}
\right\}$ of the shifted polynomial $f_5(X - 1)$ (equivalently $f_5(-X)$). -/
def fubiniFiveRootSetQ : Set ℂ :=
  {z : ℂ | ∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
    z = (1 / 2 : ℂ) + (fubiniFiveRootOffset s₁ s₂ : ℂ)}

/-- Definitional unfolding of `fubiniFiveRootSetQ`. -/
theorem fubiniFiveRootSetQ_def :
    fubiniFiveRootSetQ =
      {z : ℂ | ∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        z = (1 / 2 : ℂ) + (fubiniFiveRootOffset s₁ s₂ : ℂ)} := by rfl

@[simp, grind =]
theorem mem_fubiniFiveRootSetQ (z : ℂ) :
    z ∈ fubiniFiveRootSetQ ↔
      ∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        z = (1 / 2 : ℂ) + (fubiniFiveRootOffset s₁ s₂ : ℂ) := by rfl

private lemma fubiniFiveRootOffset_neg_left (s₁ s₂ : ℝ) :
    fubiniFiveRootOffset (-s₁) s₂ = -fubiniFiveRootOffset s₁ s₂ := by
  simp [fubiniFiveRootOffset_def]

private lemma sqrt_seven_div_fifteen_lt_one : Real.sqrt (7 / 15) < 1 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma fubiniFiveRootOffset_pos_strict :
    0 < fubiniFiveRootOffset 1 (-1) ∧ fubiniFiveRootOffset 1 (-1) < fubiniFiveRootOffset 1 1 := by
  have hlt1 : Real.sqrt (7 / 15) < 1 := sqrt_seven_div_fifteen_lt_one
  have hgt0 : 0 < Real.sqrt (7 / 15) := Real.sqrt_pos.mpr (by norm_num)
  have hrad_neg : 0 < 1 / 2 + (-1 : ℝ) * (1 / 2) * Real.sqrt (7 / 15) := by linarith
  have hrad_lt :
      1 / 2 + (-1 : ℝ) * (1 / 2) * Real.sqrt (7 / 15) <
        1 / 2 + (1 : ℝ) * (1 / 2) * Real.sqrt (7 / 15) := by linarith
  rw [fubiniFiveRootOffset_def, fubiniFiveRootOffset_def]
  refine ⟨by positivity, ?_⟩
  have hsq_lt := Real.sqrt_lt_sqrt hrad_neg.le hrad_lt
  linarith

private lemma fubiniFiveRootOffset_sq_vieta :
    (fubiniFiveRootOffset 1 1) ^ 2 + (fubiniFiveRootOffset 1 (-1)) ^ 2 = 1 / 4 ∧
      (fubiniFiveRootOffset 1 1) ^ 2 * (fubiniFiveRootOffset 1 (-1)) ^ 2 = 1 / 120 := by
  have hlt1 : Real.sqrt (7 / 15) < 1 := sqrt_seven_div_fifteen_lt_one
  have hrad_pos : 0 ≤ 1 / 2 + (1 : ℝ) * (1 / 2) * Real.sqrt (7 / 15) := by positivity
  have hrad_neg : 0 ≤ 1 / 2 + (-1 : ℝ) * (1 / 2) * Real.sqrt (7 / 15) := by linarith
  have hsq7 : (Real.sqrt (7 / 15)) ^ 2 = 7 / 15 := Real.sq_sqrt (by norm_num)
  have hsq_p : (fubiniFiveRootOffset 1 1) ^ 2 = 1 / 8 + 1 / 8 * Real.sqrt (7 / 15) := by
    rw [fubiniFiveRootOffset_def, mul_pow, Real.sq_sqrt hrad_pos]
    ring
  have hsq_m : (fubiniFiveRootOffset 1 (-1)) ^ 2 = 1 / 8 - 1 / 8 * Real.sqrt (7 / 15) := by
    rw [fubiniFiveRootOffset_def, mul_pow, Real.sq_sqrt hrad_neg]
    ring
  rw [hsq_p, hsq_m]
  refine ⟨by ring, ?_⟩
  linear_combination -(1 / 64) * hsq7

private lemma mem_offsets_iff (y : ℂ) :
    (∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      y = (fubiniFiveRootOffset s₁ s₂ : ℂ)) ↔
      y = (fubiniFiveRootOffset 1 1 : ℂ) ∨
        y = -(fubiniFiveRootOffset 1 1 : ℂ) ∨
        y = (fubiniFiveRootOffset 1 (-1) : ℂ) ∨
        y = -(fubiniFiveRootOffset 1 (-1) : ℂ) := by
  constructor
  · rintro ⟨s₁, s₂, rfl | rfl, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · right; left
      rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, fubiniFiveRootOffset_neg_left, Complex.ofReal_neg]
    · right; right; right
      rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num,
        fubiniFiveRootOffset_neg_left 1 (-(1 : ℝ)), Complex.ofReal_neg]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, rfl⟩
    · refine ⟨-1, 1, Or.inr rfl, Or.inl rfl, ?_⟩
      rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, fubiniFiveRootOffset_neg_left, Complex.ofReal_neg]
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, rfl⟩
    · refine ⟨-1, -1, Or.inr rfl, Or.inr rfl, ?_⟩
      rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num,
        fubiniFiveRootOffset_neg_left 1 (-(1 : ℝ)), Complex.ofReal_neg]

/-- Complete characterization of the complex roots of `reducedFubiniPoly 5`:
$f_5(z) = 0 \iff z \in \mathrm{fubiniFiveRootSetP}$. -/
theorem aeval_reducedFubiniPoly_five_eq_zero_iff (z : ℂ) :
    aeval z (reducedFubiniPoly 5) = 0 ↔ z ∈ fubiniFiveRootSetP := by
  set y : ℂ := z + 1 / 2
  set rp : ℂ := (fubiniFiveRootOffset 1 1 : ℂ)
  set rm : ℂ := (fubiniFiveRootOffset 1 (-1) : ℂ)
  have hz : z = y - 1 / 2 := by dsimp [y]; ring
  obtain ⟨hsum_r, hprod_r⟩ := fubiniFiveRootOffset_sq_vieta
  have hsum : rp ^ 2 + rm ^ 2 = 1 / 4 := by
    dsimp [rp, rm]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hsum_r]
    norm_num
  have hprod : rp ^ 2 * rm ^ 2 = 1 / 120 := by
    dsimp [rp, rm]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, hprod_r]
    norm_num
  have hfac : 120 * y ^ 4 - 30 * y ^ 2 + 1 = 120 * (y - rp) * (y + rp) * (y - rm) * (y + rm) := by
    linear_combination 120 * y ^ 2 * hsum - 120 * hprod
  rw [hz, aeval_sub_half_reducedFubiniPoly_five, hfac, mem_fubiniFiveRootSetP]
  have heq_y :
      (∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        y - 1 / 2 = (-1 / 2 : ℂ) + (fubiniFiveRootOffset s₁ s₂ : ℂ)) ↔
        (∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
          y = (fubiniFiveRootOffset s₁ s₂ : ℂ)) := by
    refine exists_congr fun s₁ ↦ exists_congr fun s₂ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ?_
    constructor <;> intro h <;> linear_combination h
  rw [heq_y, mem_offsets_iff]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-- Shifted root characterization $f_5(z - 1) = 0 \iff z \in \mathrm{fubiniFiveRootSetQ}$. -/
theorem aeval_sub_one_reducedFubiniPoly_five_eq_zero_iff (z : ℂ) :
    aeval (z - 1) (reducedFubiniPoly 5) = 0 ↔ z ∈ fubiniFiveRootSetQ := by
  rw [aeval_reducedFubiniPoly_five_eq_zero_iff, mem_fubiniFiveRootSetP, mem_fubiniFiveRootSetQ]
  refine exists_congr fun s₁ ↦ exists_congr fun s₂ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linear_combination h

/-- Reflected root characterization $f_5(-z) = 0 \iff z \in \mathrm{fubiniFiveRootSetQ}$. -/
theorem aeval_neg_reducedFubiniPoly_five_eq_zero_iff (z : ℂ) :
    aeval (-z) (reducedFubiniPoly 5) = 0 ↔ z ∈ fubiniFiveRootSetQ := by
  have hrec := aeval_neg_one_sub_reducedFubiniPoly (n := 5) (by decide) (z - 1)
  have harg : -1 - (z - 1) = -z := by ring
  rw [harg] at hrec
  norm_num at hrec
  rw [hrec, aeval_sub_one_reducedFubiniPoly_five_eq_zero_iff]

private lemma ncard_four_shifts (c : ℂ) :
    {z : ℂ | ∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      z = c + (fubiniFiveRootOffset s₁ s₂ : ℂ)}.ncard = 4 := by
  obtain ⟨hm_pos, hm_lt_p⟩ := fubiniFiveRootOffset_pos_strict
  set rp : ℝ := fubiniFiveRootOffset 1 1
  set rm : ℝ := fubiniFiveRootOffset 1 (-1)
  set z1 : ℂ := c + (rp : ℂ)
  set z2 : ℂ := c + ((-rp : ℝ) : ℂ)
  set z3 : ℂ := c + (rm : ℂ)
  set z4 : ℂ := c + ((-rm : ℝ) : ℂ)
  have hset :
      {z : ℂ | ∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        z = c + (fubiniFiveRootOffset s₁ s₂ : ℂ)} = {z1, z2, z3, z4} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hiff := mem_offsets_iff (z - c)
    have hsub :
        (∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
          z = c + (fubiniFiveRootOffset s₁ s₂ : ℂ)) ↔
          (∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
            z - c = (fubiniFiveRootOffset s₁ s₂ : ℂ)) := by
      refine exists_congr fun s₁ ↦ exists_congr fun s₂ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ ?_
      constructor <;> intro h <;> linear_combination h
    rw [hsub, hiff]
    dsimp [z1, z2, z3, z4, rp, rm]
    simp only [Complex.ofReal_neg]
    constructor
    · rintro (h | h | h | h)
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; left; linear_combination h
      · right; right; right; linear_combination h
    · rintro (h | h | h | h)
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; left; linear_combination h
      · right; right; right; linear_combination h
  have hne : ∀ {a b : ℝ}, a ≠ b → c + (a : ℂ) ≠ c + (b : ℂ) := by
    intro a b hab heq
    apply hab
    exact Complex.ofReal_injective (add_left_cancel heq)
  have h12 : z1 ≠ z2 := hne (by linarith)
  have h13 : z1 ≠ z3 := hne (by linarith)
  have h14 : z1 ≠ z4 := hne (by linarith)
  have h23 : z2 ≠ z3 := hne (by linarith)
  have h24 : z2 ≠ z4 := hne (by linarith)
  have h34 : z3 ≠ z4 := hne (by linarith)
  rw [hset]
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14])]
  rw [Set.ncard_insert_of_notMem (by simp [h23, h24])]
  rw [Set.ncard_insert_of_notMem (by simp [h34])]
  simp

/-- `fubiniFiveRootSetP` has cardinality $4$. -/
theorem ncard_fubiniFiveRootSetP : fubiniFiveRootSetP.ncard = 4 :=
  ncard_four_shifts (-1 / 2 : ℂ)

/-- `fubiniFiveRootSetQ` has cardinality $4$. -/
theorem ncard_fubiniFiveRootSetQ : fubiniFiveRootSetQ.ncard = 4 :=
  ncard_four_shifts (1 / 2 : ℂ)

/-- No element of `fubiniFiveRootSetP` is a root of `reducedFubiniPoly 4`. -/
theorem aeval_reducedFubiniPoly_four_ne_zero_of_mem_fubiniFiveRootSetP :
    ∀ z ∈ fubiniFiveRootSetP, aeval z (reducedFubiniPoly 4) ≠ 0 := by
  intro z hz h4
  have h5 : aeval z (reducedFubiniPoly 5) = 0 :=
    (aeval_reducedFubiniPoly_five_eq_zero_iff z).mpr hz
  set y : ℂ := z + 1 / 2
  have hz_eq : z = y - 1 / 2 := by dsimp [y]; ring
  rw [hz_eq, aeval_sub_half_reducedFubiniPoly_four] at h4
  rw [hz_eq, aeval_sub_half_reducedFubiniPoly_five] at h5
  have hfac4 : (4 : ℂ) * y * (6 * y ^ 2 - 1) = 0 := by linear_combination h4
  rcases mul_eq_zero.mp hfac4 with hy0 | h6
  · have hy : y = 0 := (mul_eq_zero.mp hy0).resolve_left (by norm_num)
    rw [hy] at h5
    norm_num at h5
  · have hcontra : (-2 : ℂ) = 0 := by linear_combination 3 * h5 - (60 * y ^ 2 - 5) * h6
    norm_num at hcontra

/-- No element $z \in \mathrm{fubiniFiveRootSetQ}$ is a root of $f_4(z - 1)$. -/
theorem aeval_sub_one_reducedFubiniPoly_four_ne_zero_of_mem_fubiniFiveRootSetQ :
    ∀ z ∈ fubiniFiveRootSetQ, aeval (z - 1) (reducedFubiniPoly 4) ≠ 0 := by
  intro z hz
  have hzP : z - 1 ∈ fubiniFiveRootSetP := by
    rw [← aeval_reducedFubiniPoly_five_eq_zero_iff,
      aeval_sub_one_reducedFubiniPoly_five_eq_zero_iff]
    exact hz
  exact aeval_reducedFubiniPoly_four_ne_zero_of_mem_fubiniFiveRootSetP (z - 1) hzP


end OrdersFourAndFive


/-- **Kellner's Bernoulli–Stirling identity**: for every $j \in \mathbb{N}$,
$$B_j = \sum_{k=0}^j \frac{(-1)^k k!\, S(j, k)}{k + 1}.$$ -/
theorem bernoulli_eq_sum_stirlingSecond (j : ℕ) :
    bernoulli j =
      ∑ k ∈ Finset.range (j + 1),
        (-1 : ℚ) ^ k * (k.factorial * j.stirlingSecond k : ℚ) / ((k : ℚ) + 1) := by
  let g : PowerSeries ℚ := PowerSeries.mk fun k ↦ (-1 : ℚ) ^ k / ((k : ℚ) + 1)
  have hlog : PowerSeries.log ℚ = PowerSeries.X * g := by
    ext n
    cases n with
    | zero => simp
    | succ k =>
      rw [PowerSeries.coeff_log, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_add, Nat.cast_one]
      have hpow : (-1 : ℚ) ^ (k + 1 + 1) = (-1 : ℚ) ^ k := by
        rw [add_assoc, pow_add]
        norm_num
      rw [hpow]
  have hsubst_mul : g.subst (PowerSeries.exp ℚ - 1) * (PowerSeries.exp ℚ - 1) = PowerSeries.X := by
    calc
      g.subst (PowerSeries.exp ℚ - 1) * (PowerSeries.exp ℚ - 1)
          = (PowerSeries.X * g).subst (PowerSeries.exp ℚ - 1) := by
            rw [PowerSeries.subst_mul PowerSeries.HasSubst.exp_sub_one,
              PowerSeries.subst_X PowerSeries.HasSubst.exp_sub_one, mul_comm]
      _ = (PowerSeries.log ℚ).subst (PowerSeries.exp ℚ - 1) := by
            rw [← hlog]
      _ = PowerSeries.X := PowerSeries.subst_log_exp_sub_one ℚ
  have hexp_ne : (PowerSeries.exp ℚ - 1 : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.coeff 1) h0
    simp at h1
  have hps_eq : bernoulliPowerSeries ℚ = g.subst (PowerSeries.exp ℚ - 1) := by
    apply mul_right_cancel₀ hexp_ne
    rw [bernoulliPowerSeries_mul_exp_sub_one, hsubst_mul]
  have hcoeff := congrArg (PowerSeries.coeff j) hps_eq
  rw [coeff_bernoulliPowerSeries, Algebra.algebraMap_self, RingHom.id_apply,
    PowerSeries.coeff_subst' PowerSeries.HasSubst.exp_sub_one] at hcoeff
  have hsupp :
      Function.support
        (fun k : ℕ ↦ PowerSeries.coeff k g • PowerSeries.coeff j ((PowerSeries.exp ℚ - 1) ^ k)) ⊆
        (Finset.range (j + 1) : Set ℕ) := by
    intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hkj
    apply hk
    rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
      PowerSeries.coeff_stirlingSecondPow, Nat.stirlingSecond_eq_zero_of_lt (by omega)]
    simp
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hcoeff
  have hj_ne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [div_eq_iff hj_ne] at hcoeff
  rw [hcoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_mk,
    PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  field_simp [hj_ne]

/-- Positive-index **Kellner Bernoulli–Stirling identity** for $j \ge 1$:
$$B_j = \sum_{k=1}^j \frac{(-1)^k k!\, S(j, k)}{k + 1}.$$ -/
theorem bernoulli_eq_sum_Icc_stirlingSecond {j : ℕ} (hj : 1 ≤ j) :
    bernoulli j =
      ∑ k ∈ Finset.Icc 1 j,
        (-1 : ℚ) ^ k * (k.factorial * j.stirlingSecond k : ℚ) / ((k : ℚ) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [bernoulli_eq_sum_stirlingSecond]
  have hsplit : Finset.range (m + 1 + 1) = insert 0 (Finset.Icc 1 (m + 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.stirlingSecond_succ_zero]
  simp

/-- Signed **Bernoulli–Stirling identity** for $B_j^+$ (`bernoulli' j`) when $j \ge 1$:
$$B_j^+ = \sum_{k=1}^j \frac{(-1)^{j + k} k!\, S(j, k)}{k + 1}.$$ -/
theorem bernoulli'_eq_sum_Icc_stirlingSecond {j : ℕ} (hj : 1 ≤ j) :
    bernoulli' j =
      ∑ k ∈ Finset.Icc 1 j,
        (-1 : ℚ) ^ (j + k) * (k.factorial * j.stirlingSecond k : ℚ) / ((k : ℚ) + 1) := by
  rw [bernoulli'_eq_bernoulli, bernoulli_eq_sum_Icc_stirlingSecond hj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_add]
  ring

/-- Interval integral representation $\int_{-1}^0 F_j(x)\,\mathrm{d}x = B_j$ of the Bernoulli
numbers via `fubiniPoly` for $j \ge 1$. -/
theorem integral_fubiniPoly_neg_one_zero {j : ℕ} (hj : 1 ≤ j) :
    (∫ x in (-1 : ℝ)..0, Polynomial.aeval x (fubiniPoly j)) = (bernoulli j : ℝ) := by
  have hfun :
      (fun x : ℝ ↦ Polynomial.aeval x (fubiniPoly j)) =
        fun x : ℝ ↦
          ∑ k ∈ Finset.Icc 1 j, (k.factorial * j.stirlingSecond k : ℝ) * x ^ k := by
    ext x
    exact aeval_fubiniPoly j x
  rw [hfun, intervalIntegral.integral_finsetSum]
  · rw [bernoulli_eq_sum_Icc_stirlingSecond hj]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), zero_sub,
      pow_succ]
    ring
  · intro k _
    exact (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _

/-- Interval integral representation $\int_0^1 F_j^-(x)\,\mathrm{d}x = B_j^+$ of the positive
Bernoulli numbers via `signedFubiniPoly` for $j \ge 1$. -/
theorem integral_signedFubiniPoly_zero_one {j : ℕ} (hj : 1 ≤ j) :
    (∫ x in (0 : ℝ)..1, Polynomial.aeval x (signedFubiniPoly j)) =
      (bernoulli' j : ℝ) := by
  have hfun :
      (fun x : ℝ ↦ Polynomial.aeval x (signedFubiniPoly j)) =
        fun x : ℝ ↦
          ∑ k ∈ Finset.Icc 1 j,
            (-1 : ℝ) ^ (j - k) * (k.factorial * j.stirlingSecond k : ℝ) * x ^ k := by
    ext x
    exact aeval_signedFubiniPoly j x
  rw [hfun, intervalIntegral.integral_finsetSum]
  · rw [bernoulli'_eq_sum_Icc_stirlingSecond hj]
    push_cast
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ j := (Finset.mem_Icc.mp hk).2
    have hpow : (-1 : ℝ) ^ (j + k) = (-1 : ℝ) ^ (j - k) := by
      have hj_eq : j + k = (j - k) + 2 * k := by omega
      rw [hj_eq, pow_add, pow_mul]
      simp
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero, hpow]
    ring
  · intro k _
    exact (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _


end Papers.arxiv_2610_13864
