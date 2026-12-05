module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Calderon, "Ljunggren--Jacobsthal and
   Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients", arXiv:2608.00347,
   https://arxiv.org/abs/2608.00347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00347.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gamma-Function Representations and Multiplicative Recurrences

Formalization of Section 6.2 (`Gamma-function representations`, lines 1256--1321) of Kevin
Calderon's *Ljunggren--Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial
Coefficients* (`arXiv:2608.00347`, `reccongruencestex.tex`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2608_00347.gamma_horizontal_denom_ne_zero`,
  `Papers.arxiv_2608_00347.gamma_vertical_denom_ne_zero`
* `Papers.arxiv_2608_00347.rectBinom_toComplex_eq_gamma_horizontal`,
  `Papers.arxiv_2608_00347.rectBinom_toComplex_eq_gamma_vertical`,
  `Papers.arxiv_2608_00347.rectBinom_gamma_representations`
* `Papers.arxiv_2608_00347.rectBinom_ne_zero`,
  `Papers.arxiv_2608_00347.rectBinom_C_recurrence`,
  `Papers.arxiv_2608_00347.rectBinom_D_recurrence`
* `Papers.arxiv_2608_00347.gamma_representations_nonvacuity_witness`

## Source correspondence

* `reccongruencestex.tex`: `\label{prop:gamma-representations}`,
  `\label{eq:D-recurrence}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_00347

open QuadraticAlgebra
open scoped Finset QuadraticAlgebra

/-! ### 1. Complex Embedding, Gamma Telescoping, and Gamma Representations -/

section GammaRepresentations

private lemma fact_neg_one_rat : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + 0 * r) :=
  ⟨fun r hr ↦ by nlinarith [sq_nonneg r]⟩

private lemma gamma_ne_zero_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) :
    Complex.Gamma s ≠ 0 :=
  Complex.Gamma_ne_zero fun m hm ↦ hs (by simp [hm])

private lemma prod_Icc_add_eq_gamma_div {w : ℂ} (hw : w.im ≠ 0) {M N : ℕ} (hMN : M ≤ N) :
    ∏ k ∈ Finset.Icc (M + 1) N, ((k : ℂ) + w) =
      Complex.Gamma ((N : ℂ) + 1 + w) / Complex.Gamma ((M : ℂ) + 1 + w) := by
  refine Nat.le_induction ?_ ?_ N hMN
  · have hM0 : Complex.Gamma ((M : ℂ) + 1 + w) ≠ 0 :=
      gamma_ne_zero_of_im_ne_zero (by simpa using hw)
    rw [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self M), Finset.prod_empty, div_self hM0]
  · intro n hn ih
    have hn0 : (n : ℂ) + 1 + w ≠ 0 := fun h0 ↦ hw (by simpa using congrArg Complex.im h0)
    rw [Finset.prod_Icc_succ_top (by omega : M + 1 ≤ n + 1), ih]
    push_cast
    rw [show (n : ℂ) + 1 + 1 + w = ((n : ℂ) + 1 + w) + 1 by ring,
      Complex.Gamma_add_one _ hn0]
    ring

private lemma rectToRat_rectFactorial_eq_prod (C D : ℕ) :
    rectToRat (rectFactorial C D) =
      ∏ x ∈ Finset.Icc 1 C, ∏ y ∈ Finset.Icc 1 D,
        (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) := by
  rw [rectFactorial_eq_prod, map_prod]
  refine Finset.prod_congr rfl fun _ _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by ext <;> simp

private lemma toComplex_mk_nat (x y : ℕ) :
    QuadraticAlgebra.toComplex (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) =
      (x : ℂ) + (y : ℂ) * Complex.I := by
  rw [QuadraticAlgebra.toComplex_apply]
  simp

private lemma toComplex_rectBinom_eq_rectangle {A B C D : ℕ} (hCA : C ≤ A) (hDB : D ≤ B) :
    QuadraticAlgebra.toComplex (rectBinom A B C D) =
      (∏ x ∈ Finset.Icc (A - C + 1) A, ∏ y ∈ Finset.Icc (B - D + 1) B,
        ((x : ℂ) + (y : ℂ) * Complex.I)) /
      (∏ x ∈ Finset.Icc 1 C, ∏ y ∈ Finset.Icc 1 D,
        ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  have := fact_neg_one_rat
  rw [rectBinom_eq_rectangle hCA hDB, rectToRat_rectFactorial_eq_prod, map_div₀]
  simp only [map_prod, toComplex_mk_nat]

/-- Every Gamma denominator in the horizontal Gamma representation `\label{eq:gamma-horizontal}` is
nonzero since the imaginary part of every argument is a positive integer. -/
theorem gamma_horizontal_denom_ne_zero (A B C D : ℕ) :
    (∀ y ∈ Finset.Icc (B - D + 1) B,
      Complex.Gamma ((A : ℂ) - (C : ℂ) + 1 + (y : ℂ) * Complex.I) ≠ 0) ∧
    (∀ y ∈ Finset.Icc 1 D,
      Complex.Gamma ((C : ℂ) + 1 + (y : ℂ) * Complex.I) ≠ 0) ∧
    (∀ y ∈ Finset.Icc 1 D,
      Complex.Gamma (1 + (y : ℂ) * Complex.I) ≠ 0) := by
  refine ⟨fun y hy ↦ gamma_ne_zero_of_im_ne_zero ?_,
    fun y hy ↦ gamma_ne_zero_of_im_ne_zero ?_,
    fun y hy ↦ gamma_ne_zero_of_im_ne_zero ?_⟩
  all_goals
    simp only [Finset.mem_Icc] at hy
    simp [show y ≠ 0 by omega]

/-- Every Gamma denominator in the vertical Gamma representation `\label{eq:gamma-vertical}` is
nonzero since the imaginary part of every argument is a negative integer. -/
theorem gamma_vertical_denom_ne_zero (A B C D : ℕ) :
    (∀ x ∈ Finset.Icc (A - C + 1) A,
      Complex.Gamma ((B : ℂ) - (D : ℂ) + 1 - (x : ℂ) * Complex.I) ≠ 0) ∧
    (∀ x ∈ Finset.Icc 1 C,
      Complex.Gamma ((D : ℂ) + 1 - (x : ℂ) * Complex.I) ≠ 0) ∧
    (∀ x ∈ Finset.Icc 1 C,
      Complex.Gamma (1 - (x : ℂ) * Complex.I) ≠ 0) := by
  refine ⟨fun x hx ↦ gamma_ne_zero_of_im_ne_zero ?_,
    fun x hx ↦ gamma_ne_zero_of_im_ne_zero ?_,
    fun x hx ↦ gamma_ne_zero_of_im_ne_zero ?_⟩
  all_goals
    simp only [Finset.mem_Icc] at hx
    simp [show x ≠ 0 by omega]

/-- Horizontal Gamma-function representation `\label{eq:gamma-horizontal}` of
$\mathcal{R}(A, B; C, D)$ for $A \ge C \ge 1$ and $B \ge D \ge 1$. -/
theorem rectBinom_toComplex_eq_gamma_horizontal {A B C D : ℕ}
    (_hC : 1 ≤ C) (hCA : C ≤ A) (_hD : 1 ≤ D) (hDB : D ≤ B) :
    QuadraticAlgebra.toComplex (rectBinom A B C D) =
      (∏ y ∈ Finset.Icc (B - D + 1) B,
        Complex.Gamma ((A : ℂ) + 1 + (y : ℂ) * Complex.I) /
          Complex.Gamma ((A : ℂ) - (C : ℂ) + 1 + (y : ℂ) * Complex.I)) *
      (∏ y ∈ Finset.Icc 1 D,
        Complex.Gamma (1 + (y : ℂ) * Complex.I) /
          Complex.Gamma ((C : ℂ) + 1 + (y : ℂ) * Complex.I)) := by
  rw [toComplex_rectBinom_eq_rectangle hCA hDB, div_eq_mul_inv]
  have hnum : ∏ x ∈ Finset.Icc (A - C + 1) A, ∏ y ∈ Finset.Icc (B - D + 1) B,
        ((x : ℂ) + (y : ℂ) * Complex.I) =
      ∏ y ∈ Finset.Icc (B - D + 1) B,
        Complex.Gamma ((A : ℂ) + 1 + (y : ℂ) * Complex.I) /
          Complex.Gamma ((A : ℂ) - (C : ℂ) + 1 + (y : ℂ) * Complex.I) := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun y hy ↦ ?_
    have hy0 : ((y : ℂ) * Complex.I).im ≠ 0 := by
      simp only [Finset.mem_Icc] at hy; simp [show y ≠ 0 by omega]
    rw [prod_Icc_add_eq_gamma_div hy0 (Nat.sub_le A C), Nat.cast_sub hCA]
  have hden : (∏ x ∈ Finset.Icc 1 C, ∏ y ∈ Finset.Icc 1 D,
        ((x : ℂ) + (y : ℂ) * Complex.I))⁻¹ =
      ∏ y ∈ Finset.Icc 1 D,
        Complex.Gamma (1 + (y : ℂ) * Complex.I) /
          Complex.Gamma ((C : ℂ) + 1 + (y : ℂ) * Complex.I) := by
    rw [Finset.prod_comm, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun y hy ↦ ?_
    have hy0 : ((y : ℂ) * Complex.I).im ≠ 0 := by
      simp only [Finset.mem_Icc] at hy; simp [show y ≠ 0 by omega]
    have hprod := prod_Icc_add_eq_gamma_div hy0 (Nat.zero_le C)
    simp only [zero_add, Nat.cast_zero] at hprod
    rw [hprod, inv_div]
  rw [hnum, hden]

/-- Vertical Gamma-function representation `\label{eq:gamma-vertical}` of
$\mathcal{R}(A, B; C, D)$ for $A \ge C \ge 1$ and $B \ge D \ge 1$. -/
theorem rectBinom_toComplex_eq_gamma_vertical {A B C D : ℕ}
    (hC : 1 ≤ C) (hCA : C ≤ A) (hD : 1 ≤ D) (hDB : D ≤ B) :
    QuadraticAlgebra.toComplex (rectBinom A B C D) =
      (∏ x ∈ Finset.Icc (A - C + 1) A,
        Complex.Gamma ((B : ℂ) + 1 - (x : ℂ) * Complex.I) /
          Complex.Gamma ((B : ℂ) - (D : ℂ) + 1 - (x : ℂ) * Complex.I)) *
      (∏ x ∈ Finset.Icc 1 C,
        Complex.Gamma (1 - (x : ℂ) * Complex.I) /
          Complex.Gamma ((D : ℂ) + 1 - (x : ℂ) * Complex.I)) := by
  rw [toComplex_rectBinom_eq_rectangle hCA hDB]
  have hfactor (x y : ℕ) :
      (x : ℂ) + (y : ℂ) * Complex.I = Complex.I * ((y : ℂ) + (-(x : ℂ) * Complex.I)) := by
    calc (x : ℂ) + (y : ℂ) * Complex.I
        = Complex.I * (y : ℂ) - (x : ℂ) * (Complex.I * Complex.I) := by
            rw [Complex.I_mul_I]; ring
      _ = Complex.I * ((y : ℂ) + (-(x : ℂ) * Complex.I)) := by ring
  have hcard1 : #(Finset.Icc (B - D + 1) B) = D := by rw [Nat.card_Icc]; omega
  have hcard2 : #(Finset.Icc 1 D) = D := by rw [Nat.card_Icc]; omega
  have hcard3 : #(Finset.Icc (A - C + 1) A) = C := by rw [Nat.card_Icc]; omega
  have hcard4 : #(Finset.Icc 1 C) = C := by rw [Nat.card_Icc]; omega
  have hnum : ∏ x ∈ Finset.Icc (A - C + 1) A, ∏ y ∈ Finset.Icc (B - D + 1) B,
        ((x : ℂ) + (y : ℂ) * Complex.I) =
      Complex.I ^ (D * C) *
        ∏ x ∈ Finset.Icc (A - C + 1) A,
          Complex.Gamma ((B : ℂ) + 1 - (x : ℂ) * Complex.I) /
            Complex.Gamma ((B : ℂ) - (D : ℂ) + 1 - (x : ℂ) * Complex.I) := by
    have hinner : ∀ x ∈ Finset.Icc (A - C + 1) A,
        ∏ y ∈ Finset.Icc (B - D + 1) B, ((x : ℂ) + (y : ℂ) * Complex.I) =
          Complex.I ^ D *
            (Complex.Gamma ((B : ℂ) + 1 - (x : ℂ) * Complex.I) /
              Complex.Gamma ((B : ℂ) - (D : ℂ) + 1 - (x : ℂ) * Complex.I)) := fun x hx ↦ by
      simp_rw [hfactor]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard1]
      have hx0 : (-(x : ℂ) * Complex.I).im ≠ 0 := by
        simp only [Finset.mem_Icc] at hx; simp [show x ≠ 0 by omega]
      rw [prod_Icc_add_eq_gamma_div hx0 (Nat.sub_le B D), Nat.cast_sub hDB]
      simp only [neg_mul, ← sub_eq_add_neg]
    rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, Finset.prod_const, hcard3,
      ← pow_mul]
  have hden : ∏ x ∈ Finset.Icc 1 C, ∏ y ∈ Finset.Icc 1 D,
        ((x : ℂ) + (y : ℂ) * Complex.I) =
      Complex.I ^ (D * C) *
        ∏ x ∈ Finset.Icc 1 C,
          Complex.Gamma ((D : ℂ) + 1 - (x : ℂ) * Complex.I) /
            Complex.Gamma (1 - (x : ℂ) * Complex.I) := by
    have hinner : ∀ x ∈ Finset.Icc 1 C,
        ∏ y ∈ Finset.Icc 1 D, ((x : ℂ) + (y : ℂ) * Complex.I) =
          Complex.I ^ D *
            (Complex.Gamma ((D : ℂ) + 1 - (x : ℂ) * Complex.I) /
              Complex.Gamma (1 - (x : ℂ) * Complex.I)) := fun x hx ↦ by
      simp_rw [hfactor]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard2]
      have hx0 : (-(x : ℂ) * Complex.I).im ≠ 0 := by
        simp only [Finset.mem_Icc] at hx; simp [show x ≠ 0 by omega]
      have hprod := prod_Icc_add_eq_gamma_div hx0 (Nat.zero_le D)
      simp only [zero_add, Nat.cast_zero] at hprod
      rw [hprod]
      simp only [neg_mul, ← sub_eq_add_neg]
    rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, Finset.prod_const, hcard4,
      ← pow_mul]
  have hIc : Complex.I ^ (D * C) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  rw [hnum, hden, mul_div_mul_left _ _ hIc, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  exact Finset.prod_congr rfl fun _ _ ↦ inv_div _ _

/-- Proposition (Gamma representations): for $A \ge C \ge 1$
and $B \ge D \ge 1$, both the horizontal product `\label{eq:gamma-horizontal}` and the vertical
product `\label{eq:gamma-vertical}` represent $\mathcal{R}(A, B; C, D)$ in $\mathbb{C}$. -/
theorem rectBinom_gamma_representations {A B C D : ℕ}
    (hC : 1 ≤ C) (hCA : C ≤ A) (hD : 1 ≤ D) (hDB : D ≤ B) :
    QuadraticAlgebra.toComplex (rectBinom A B C D) =
      (∏ y ∈ Finset.Icc (B - D + 1) B,
        Complex.Gamma ((A : ℂ) + 1 + (y : ℂ) * Complex.I) /
          Complex.Gamma ((A : ℂ) - (C : ℂ) + 1 + (y : ℂ) * Complex.I)) *
      (∏ y ∈ Finset.Icc 1 D,
        Complex.Gamma (1 + (y : ℂ) * Complex.I) /
          Complex.Gamma ((C : ℂ) + 1 + (y : ℂ) * Complex.I)) ∧
    QuadraticAlgebra.toComplex (rectBinom A B C D) =
      (∏ x ∈ Finset.Icc (A - C + 1) A,
        Complex.Gamma ((B : ℂ) + 1 - (x : ℂ) * Complex.I) /
          Complex.Gamma ((B : ℂ) - (D : ℂ) + 1 - (x : ℂ) * Complex.I)) *
      (∏ x ∈ Finset.Icc 1 C,
        Complex.Gamma (1 - (x : ℂ) * Complex.I) /
          Complex.Gamma ((D : ℂ) + 1 - (x : ℂ) * Complex.I)) :=
  ⟨rectBinom_toComplex_eq_gamma_horizontal hC hCA hD hDB,
    rectBinom_toComplex_eq_gamma_vertical hC hCA hD hDB⟩

end GammaRepresentations

/-! ### 2. Non-Vanishing and Multiplicative Recurrences -/

section MultiplicativeRecurrences

private lemma mk_nat_ne_zero_of_left {x y : ℕ} (hx : x ≠ 0) :
    (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) ≠ 0 := by
  intro h0
  exact hx (by simpa using congrArg re h0)

/-- For $C \le A$ and $D \le B$, the rectangular Gaussian binomial coefficient
$\mathcal{R}(A, B; C, D)$ is nonzero. -/
theorem rectBinom_ne_zero {A B C D : ℕ} (hCA : C ≤ A) (hDB : D ≤ B) :
    rectBinom A B C D ≠ 0 := by
  have := fact_neg_one_rat
  rw [rectBinom_eq_rectangle hCA hDB]
  refine div_ne_zero ?_ (rectToRat_rectFactorial_ne_zero C D)
  rw [Finset.prod_ne_zero_iff]
  intro x hx
  rw [Finset.prod_ne_zero_iff]
  intro y _
  simp only [Finset.mem_Icc] at hx
  exact mk_nat_ne_zero_of_left (by omega)

/-- Multiplicative recurrence in the $C$-parameter `\label{eq:C-recurrence}`: for
$A \ge C \ge 1$ and $B \ge D \ge 1$ (with $\mathcal{R}(A, B; 0, D) = 1$),
$\mathcal{R}(A, B; C, D) / \mathcal{R}(A, B; C - 1, D)$ is the quotient of the $(A - C + 1)$-row
over the $C$-row. -/
theorem rectBinom_C_recurrence {A B C D : ℕ}
    (hC : 1 ≤ C) (hCA : C ≤ A) (_hD : 1 ≤ D) (hDB : D ≤ B) :
    rectBinom A B C D / rectBinom A B (C - 1) D =
      (∏ y ∈ Finset.Icc (B - D + 1) B,
        (⟨(A : ℚ) - (C : ℚ) + 1, (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0)) /
      (∏ y ∈ Finset.Icc 1 D,
        (⟨(C : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0)) := by
  have := fact_neg_one_rat
  have hC1A : C - 1 ≤ A := by omega
  have hprev : rectBinom A B (C - 1) D ≠ 0 := rectBinom_ne_zero hC1A hDB
  have hnum_split :
      ∏ x ∈ Finset.Icc (A - C + 1) A, ∏ y ∈ Finset.Icc (B - D + 1) B,
          (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) =
        (∏ y ∈ Finset.Icc (B - D + 1) B,
            (⟨(A : ℚ) - (C : ℚ) + 1, (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0)) *
          ∏ x ∈ Finset.Icc (A - (C - 1) + 1) A, ∏ y ∈ Finset.Icc (B - D + 1) B,
            (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) := by
    have hset : Finset.Icc (A - C + 1) A =
        insert (A - C + 1) (Finset.Icc (A - (C - 1) + 1) A) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : A - C + 1 ∉ Finset.Icc (A - (C - 1) + 1) A := by
      simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.prod_insert hnot,
      show ((A - C + 1 : ℕ) : ℚ) = (A : ℚ) - (C : ℚ) + 1 by
        rw [Nat.cast_add, Nat.cast_sub hCA, Nat.cast_one]]
  have hden_split : rectToRat (rectFactorial C D) =
      (∏ y ∈ Finset.Icc 1 D, (⟨(C : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0)) *
        rectToRat (rectFactorial (C - 1) D) := by
    rw [rectToRat_rectFactorial_eq_prod, rectToRat_rectFactorial_eq_prod]
    have hset : Finset.Icc 1 C = insert C (Finset.Icc 1 (C - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : C ∉ Finset.Icc 1 (C - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.prod_insert hnot]
  rw [div_eq_iff hprev, rectBinom_eq_rectangle hCA hDB, rectBinom_eq_rectangle hC1A hDB,
    hnum_split, hden_split, div_mul_div_comm]

/-- Multiplicative recurrence in the $D$-parameter `\label{eq:D-recurrence}`: for
$A \ge C \ge 1$ and $B \ge D \ge 1$ (with $\mathcal{R}(A, B; C, 0) = 1$),
$\mathcal{R}(A, B; C, D) / \mathcal{R}(A, B; C, D - 1)$ is the quotient of the $(B - D + 1)$-column
over the $D$-column. -/
theorem rectBinom_D_recurrence {A B C D : ℕ}
    (_hC : 1 ≤ C) (hCA : C ≤ A) (hD : 1 ≤ D) (hDB : D ≤ B) :
    rectBinom A B C D / rectBinom A B C (D - 1) =
      (∏ x ∈ Finset.Icc (A - C + 1) A,
        (⟨(x : ℚ), (B : ℚ) - (D : ℚ) + 1⟩ : QuadraticAlgebra ℚ (-1) 0)) /
      (∏ x ∈ Finset.Icc 1 C,
        (⟨(x : ℚ), (D : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0)) := by
  have := fact_neg_one_rat
  have hD1B : D - 1 ≤ B := by omega
  have hprev : rectBinom A B C (D - 1) ≠ 0 := rectBinom_ne_zero hCA hD1B
  have hnum_split :
      ∏ x ∈ Finset.Icc (A - C + 1) A, ∏ y ∈ Finset.Icc (B - D + 1) B,
          (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) =
        (∏ x ∈ Finset.Icc (A - C + 1) A,
            (⟨(x : ℚ), (B : ℚ) - (D : ℚ) + 1⟩ : QuadraticAlgebra ℚ (-1) 0)) *
          ∏ x ∈ Finset.Icc (A - C + 1) A, ∏ y ∈ Finset.Icc (B - (D - 1) + 1) B,
            (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) := by
    have hset : Finset.Icc (B - D + 1) B =
        insert (B - D + 1) (Finset.Icc (B - (D - 1) + 1) B) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : B - D + 1 ∉ Finset.Icc (B - (D - 1) + 1) B := by
      simp only [Finset.mem_Icc]; omega
    have hinner : ∀ x ∈ Finset.Icc (A - C + 1) A,
        ∏ y ∈ Finset.Icc (B - D + 1) B, (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) =
          (⟨(x : ℚ), (B : ℚ) - (D : ℚ) + 1⟩ : QuadraticAlgebra ℚ (-1) 0) *
            ∏ y ∈ Finset.Icc (B - (D - 1) + 1) B,
              (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) := fun x _ ↦ by
      rw [hset, Finset.prod_insert hnot,
        show ((B - D + 1 : ℕ) : ℚ) = (B : ℚ) - (D : ℚ) + 1 by
          rw [Nat.cast_add, Nat.cast_sub hDB, Nat.cast_one]]
    rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib]
  have hden_split : rectToRat (rectFactorial C D) =
      (∏ x ∈ Finset.Icc 1 C, (⟨(x : ℚ), (D : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0)) *
        rectToRat (rectFactorial C (D - 1)) := by
    rw [rectToRat_rectFactorial_eq_prod, rectToRat_rectFactorial_eq_prod]
    have hset : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : D ∉ Finset.Icc 1 (D - 1) := by
      simp only [Finset.mem_Icc]; omega
    have hinner : ∀ x ∈ Finset.Icc 1 C,
        ∏ y ∈ Finset.Icc 1 D, (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) =
          (⟨(x : ℚ), (D : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) *
            ∏ y ∈ Finset.Icc 1 (D - 1),
              (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) := fun x _ ↦ by
      rw [hset, Finset.prod_insert hnot]
    rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib]
  rw [div_eq_iff hprev, rectBinom_eq_rectangle hCA hDB, rectBinom_eq_rectangle hCA hD1B,
    hnum_split, hden_split, div_mul_div_comm]

end MultiplicativeRecurrences

/-! ### 3. Joint Non-Vacuity Witness -/

section Witnesses

/-- Joint non-vacuity witness at $(A, B, C, D) = (2, 2, 1, 1)$ and $(4, 4, 2, 2)$ verifying
that the hypotheses $A \ge C \ge 1$ and $B \ge D \ge 1$, the Gamma representations, denominator
non-vanishing, and both multiplicative recurrences are simultaneously satisfied on nontrivial
parameters. -/
theorem gamma_representations_nonvacuity_witness :
    (rectBinom 2 2 1 1 ≠ 0 ∧ rectBinom 4 4 2 2 ≠ 0) ∧
    (QuadraticAlgebra.toComplex (rectBinom 2 2 1 1) =
      (Complex.Gamma (3 + 2 * Complex.I) / Complex.Gamma (2 + 2 * Complex.I)) *
        (Complex.Gamma (1 + Complex.I) / Complex.Gamma (2 + Complex.I))) ∧
    (QuadraticAlgebra.toComplex (rectBinom 2 2 1 1) =
      (Complex.Gamma (3 - 2 * Complex.I) / Complex.Gamma (2 - 2 * Complex.I)) *
        (Complex.Gamma (1 - Complex.I) / Complex.Gamma (2 - Complex.I))) ∧
    (Complex.Gamma (2 + Complex.I) ≠ 0 ∧ Complex.Gamma (2 - Complex.I) ≠ 0) ∧
    (rectBinom 2 2 1 1 / rectBinom 2 2 0 1 =
      (⟨(2 : ℚ), (2 : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) /
        (⟨(1 : ℚ), (1 : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0)) ∧
    (rectBinom 4 4 2 2 / rectBinom 4 4 2 1 =
      (∏ x ∈ Finset.Icc (3 : ℕ) 4, (⟨(x : ℚ), (3 : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0)) /
        (∏ x ∈ Finset.Icc (1 : ℕ) 2, (⟨(x : ℚ), (2 : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0))) := by
  have h12 : (1 : ℕ) ≤ 2 := by decide
  have h24 : (2 : ℕ) ≤ 4 := by decide
  have hH := rectBinom_toComplex_eq_gamma_horizontal (A := 2) (B := 2) (C := 1) (D := 1)
    le_rfl h12 le_rfl h12
  have hV := rectBinom_toComplex_eq_gamma_vertical (A := 2) (B := 2) (C := 1) (D := 1)
    le_rfl h12 le_rfl h12
  have hHden := (gamma_horizontal_denom_ne_zero 2 2 1 1).2.1 1 (by decide)
  have hVden := (gamma_vertical_denom_ne_zero 2 2 1 1).2.1 1 (by decide)
  have hC := rectBinom_C_recurrence (A := 2) (B := 2) (C := 1) (D := 1)
    le_rfl h12 le_rfl h12
  have hD := rectBinom_D_recurrence (A := 4) (B := 4) (C := 2) (D := 2)
    h12 h24 h12 h24
  refine ⟨⟨rectBinom_ne_zero h12 h12, rectBinom_ne_zero h24 h24⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [show Finset.Icc (2 - 1 + 1) 2 = {2} by decide,
      show Finset.Icc 1 1 = {1} by decide] using
      (by norm_num at hH; exact hH : _)
  · simpa [show Finset.Icc (2 - 1 + 1) 2 = {2} by decide,
      show Finset.Icc 1 1 = {1} by decide] using
      (by norm_num at hV; exact hV : _)
  · exact ⟨by norm_num at hHden; exact hHden, by norm_num at hVden; exact hVden⟩
  · simpa [show Finset.Icc (2 - 1 + 1) 2 = {2} by decide,
      show Finset.Icc 1 1 = {1} by decide] using
      (by norm_num at hC; exact hC : _)
  · simpa [show Finset.Icc (4 - 2 + 1) 4 = Finset.Icc (3 : ℕ) 4 by decide] using
      (by norm_num at hD; exact hD : _)

end Witnesses

end Papers.arxiv_2608_00347
