module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamei Yuan, Hao Fang, "On transposed
   Poisson conformal algebras", arXiv:2603.14735 (v1), https://arxiv.org/abs/2603.14735v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14735.WabEquations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit Solutions of Compatible Noncommutative TPCA Structures on `W(a, b)`

This module formalizes the explicit solution of the reduced polynomial functional equations and the
complete parametric description of compatible noncommutative transposed Poisson conformal algebra
structures on the rank-`2` Lie conformal algebra `W(a, b)` in Section 5 of Lamei Yuan and Hao Fang,
*"On transposed Poisson conformal algebras"* (`arXiv:2603.14735v1`).

## Main declarations

- `wabCaseA2Coeffs`: the `∂`-independent rank-`2` coefficient tuple `(p, s, 0, p, c₀, l, 0, c₀)`
  arising when `a = 2`.
- `IsWabReducedSolution`, `isWabCoeffEqs_wabCaseA2Coeffs_iff`: the `6`-equation bivariate
  polynomial functional system in `MvPolynomial (Fin 2) R` and its equivalence with
  `IsWabCoeffEqs 2 b (wabCaseA2Coeffs c₀ p s l)` over an arbitrary commutative ring `R`.
- `wabCoeffs21`, `wabCoeffs22`, `wabCoeffs23`, `wabCoeffs24`: the four explicit parametric families
  of rank-`2` coefficient tuples on `W(2, b)`.
- `isWabReducedSolution_iff`, `isWabCoeffEqs_two_iff`: complete classification of solutions to
  `IsWabReducedSolution c₀ p s l` and `IsWabCoeffEqs 2 b C₀` over any characteristic-zero
  field `K`.
- `isCompatibleNoncommTPCA_wabBracket_of_ne_two`, `isCompatibleNoncommTPCA_wabBracket_two_iff`,
  `isCompatibleNoncommTPCA_wabBracket_iff`: complete parametric classification of compatible
  noncommutative TPCA structures on `W(a, b)`.

## Source correspondence

* `TpCa.tex` (`arXiv:2603.14735v1`, Section 5, lines 1266–1391):
  - Equations `(5.34)`–`(5.39)` (`\label{yyy43}`–`\label{yyy48}`): `wabCaseA2Coeffs`,
    `IsWabReducedSolution`, `isWabCoeffEqs_wabCaseA2Coeffs_iff`.
  - Lemma 5.4 (`\label{lems2}`, Cases `(B1)`–`(B4)`): `wabCoeffs21`, `wabCoeffs22`, `wabCoeffs23`,
    `wabCoeffs24`, `isWabReducedSolution_iff`, `isWabCoeffEqs_two_iff`.
  - Theorem 5.5 (`\label{theorem1}`, Cases `(1)` and `(2.1)`–`(2.4)`):
    `isCompatibleNoncommTPCA_wabBracket_of_ne_two`,
    `isCompatibleNoncommTPCA_wabBracket_two_iff`,
    `isCompatibleNoncommTPCA_wabBracket_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14735

open Polynomial ConformalAlgebra

/-! ### 1. Reduced `W(2, b)` Ansatz and Functional System -/

section ReducedAnsatz

variable {R : Type*} [CommRing R]

/-- Rank-`2` structure polynomial tuple with `∂`-independent entries
`f₁ = g₂ = p(λ)`, `f₂ = s(λ)`, `h₂ = l(λ)`, `h₁ = q₂ = c₀`, and `g₁ = q₁ = 0`. -/
def wabCaseA2Coeffs (c₀ : R) (p s l : R[X]) : Rank2Coeffs R where
  f₁ := p.map C
  f₂ := s.map C
  g₁ := 0
  g₂ := p.map C
  h₁ := C (C c₀)
  h₂ := l.map C
  q₁ := 0
  q₂ := C (C c₀)

theorem wabCaseA2Coeffs_def (c₀ : R) (p s l : R[X]) :
    wabCaseA2Coeffs c₀ p s l =
      { f₁ := p.map C
        f₂ := s.map C
        g₁ := 0
        g₂ := p.map C
        h₁ := C (C c₀)
        h₂ := l.map C
        q₁ := 0
        q₂ := C (C c₀) } := by rfl

@[simp, grind =]
theorem wabCaseA2Coeffs_f₁ (c₀ : R) (p s l : R[X]) :
    (wabCaseA2Coeffs c₀ p s l).f₁ = p.map C := by rfl

@[simp, grind =]
theorem wabCaseA2Coeffs_f₂ (c₀ : R) (p s l : R[X]) :
    (wabCaseA2Coeffs c₀ p s l).f₂ = s.map C := by rfl

@[simp, grind =]
theorem wabCaseA2Coeffs_g₁ (c₀ : R) (p s l : R[X]) :
    (wabCaseA2Coeffs c₀ p s l).g₁ = 0 := by rfl

@[simp, grind =]
theorem wabCaseA2Coeffs_g₂ (c₀ : R) (p s l : R[X]) :
    (wabCaseA2Coeffs c₀ p s l).g₂ = p.map C := by rfl

@[simp, grind =]
theorem wabCaseA2Coeffs_h₁ (c₀ : R) (p s l : R[X]) :
    (wabCaseA2Coeffs c₀ p s l).h₁ = C (C c₀) := by rfl

@[simp, grind =]
theorem wabCaseA2Coeffs_h₂ (c₀ : R) (p s l : R[X]) :
    (wabCaseA2Coeffs c₀ p s l).h₂ = l.map C := by rfl

@[simp, grind =]
theorem wabCaseA2Coeffs_q₁ (c₀ : R) (p s l : R[X]) :
    (wabCaseA2Coeffs c₀ p s l).q₁ = 0 := by rfl

@[simp, grind =]
theorem wabCaseA2Coeffs_q₂ (c₀ : R) (p s l : R[X]) :
    (wabCaseA2Coeffs c₀ p s l).q₂ = C (C c₀) := by rfl

/-- Reduced six-equation bivariate polynomial functional relation in `MvPolynomial (Fin 2) R`
for a scalar `c₀ : R` and univariate polynomials `p, s, l : R[X]`, where `X 0` and `X 1` denote the
two spectral variables `λ` and `μ`. -/
structure IsWabReducedSolution (c₀ : R) (p s l : R[X]) : Prop where
  /-- Additive functional identity `c₀ l(λ) + c₀ l(μ) = c₀ l(λ + μ)`. -/
  yyy43 :
    MvPolynomial.C c₀ * Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) l +
      MvPolynomial.C c₀ * Polynomial.aeval (MvPolynomial.X 1) l =
    MvPolynomial.C c₀ * Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) l
  /-- Coupled identity `c₀ s(μ) + p(μ) l(λ) = c₀ s(λ + μ) + l(λ) l(λ + μ)`. -/
  yyy44 :
    MvPolynomial.C c₀ * Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) s +
      Polynomial.aeval (MvPolynomial.X 1) p * Polynomial.aeval (MvPolynomial.X 0) l =
    MvPolynomial.C c₀ * Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) s +
      Polynomial.aeval (MvPolynomial.X 0) l *
        Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) l
  /-- Shift identity `c₀ l(λ) + c₀ p(λ + μ) = c₀ p(μ)`. -/
  yyy45 :
    MvPolynomial.C c₀ * Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) l +
      MvPolynomial.C c₀ * Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) p =
    MvPolynomial.C c₀ * Polynomial.aeval (MvPolynomial.X 1) p
  /-- Coupled identity `p(λ) l(μ) + c₀ s(λ) = p(λ) l(λ + μ)`. -/
  yyy46 :
    Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) p *
        Polynomial.aeval (MvPolynomial.X 1) l +
      MvPolynomial.C c₀ * Polynomial.aeval (MvPolynomial.X 0) s =
    Polynomial.aeval (MvPolynomial.X 0) p *
      Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) l
  /-- Coupled identity `p(λ) s(μ) + p(μ) s(λ) = p(λ) s(λ + μ) + s(λ) l(λ + μ)`. -/
  yyy47 :
    Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) p *
        Polynomial.aeval (MvPolynomial.X 1) s +
      Polynomial.aeval (MvPolynomial.X 1) p * Polynomial.aeval (MvPolynomial.X 0) s =
    Polynomial.aeval (MvPolynomial.X 0) p *
        Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) s +
      Polynomial.aeval (MvPolynomial.X 0) s *
        Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) l
  /-- Associativity identity `p(λ) p(λ + μ) + c₀ s(λ) = p(λ) p(μ)`. -/
  yyy48 :
    Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) p *
        Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) p +
      MvPolynomial.C c₀ * Polynomial.aeval (MvPolynomial.X 0) s =
    Polynomial.aeval (MvPolynomial.X 0) p * Polynomial.aeval (MvPolynomial.X 1) p

private lemma polyEval2_map_C_pure {σ : Type*} (D : (MvPolynomial σ R)[X])
    (Φ : MvPolynomial σ R) (q : R[X]) :
    polyEval2 D (C Φ) (q.map C) = C (Polynomial.aeval Φ q) := by
  rw [polyEval2_map_C, Polynomial.eval₂_C]
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ => simp [Polynomial.eval₂_add, h₁, h₂]
  | monomial n r =>
    simp [Polynomial.eval₂_monomial, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

private lemma polyEval2_lam₂_map_C (D : (MvPolynomial (Fin 2) R)[X]) (q : R[X]) :
    polyEval2 D (lam₂ R) (q.map C) =
      C (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) q) := by
  rw [lam₂_def, polyEval2_map_C_pure]

private lemma polyEval2_mu₂_map_C (D : (MvPolynomial (Fin 2) R)[X]) (q : R[X]) :
    polyEval2 D (mu₂ R) (q.map C) =
      C (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) q) := by
  rw [mu₂_def, polyEval2_map_C_pure]

private lemma polyEval2_lam₂_add_mu₂_map_C (D : (MvPolynomial (Fin 2) R)[X]) (q : R[X]) :
    polyEval2 D (lam₂ R + mu₂ R) (q.map C) =
      C (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) q) := by
  rw [lam₂_def, mu₂_def, ← Polynomial.C_add, polyEval2_map_C_pure]

/-- Over any commutative ring `R` and any scalar `b : R`, the `∂`-independent tuple
`wabCaseA2Coeffs c₀ p s l` satisfies the `30`-equation conformal TPCA polynomial conditions at
`a = 2` if and only if `(c₀, p, s, l)` satisfies `IsWabReducedSolution c₀ p s l`. -/
theorem isWabCoeffEqs_wabCaseA2Coeffs_iff (b c₀ : R) (p s l : R[X]) :
    IsWabCoeffEqs (2 : R) b (wabCaseA2Coeffs c₀ p s l) ↔
      IsWabReducedSolution c₀ p s l := by
  constructor
  · intro h
    have hy8 := h.yyy8
    have hy9 := h.yyy9
    have hy13 := h.yyy13
    have hy16 := h.yyy16
    have hy17 := h.yyy17
    have hy21 := h.yyy21
    simp only [wabCaseA2Coeffs_f₁, wabCaseA2Coeffs_f₂, wabCaseA2Coeffs_g₁, wabCaseA2Coeffs_g₂,
      wabCaseA2Coeffs_h₁, wabCaseA2Coeffs_h₂, wabCaseA2Coeffs_q₁, wabCaseA2Coeffs_q₂, map_zero,
      polyEval2_C_C, polyEval2_lam₂_map_C, polyEval2_mu₂_map_C, polyEval2_lam₂_add_mu₂_map_C,
      mul_zero, zero_mul, add_zero, zero_add, ← Polynomial.C_mul, ← Polynomial.C_add]
      at hy8 hy9 hy13 hy16 hy17 hy21
    replace hy8 := Polynomial.C_injective hy8
    replace hy9 := Polynomial.C_injective hy9
    replace hy13 := Polynomial.C_injective hy13
    replace hy16 := Polynomial.C_injective hy16
    replace hy17 := Polynomial.C_injective hy17
    replace hy21 := Polynomial.C_injective hy21
    exact
      { yyy43 := by linear_combination hy21
        yyy44 := by linear_combination hy17
        yyy45 := by linear_combination -hy16
        yyy46 := by linear_combination hy13
        yyy47 := by linear_combination hy9
        yyy48 := by linear_combination -hy8 }
  · intro h
    have h43 := congr_arg (Polynomial.C : MvPolynomial (Fin 2) R →+* (MvPolynomial (Fin 2) R)[X])
      h.yyy43
    have h44 := congr_arg (Polynomial.C : MvPolynomial (Fin 2) R →+* (MvPolynomial (Fin 2) R)[X])
      h.yyy44
    have h45 := congr_arg (Polynomial.C : MvPolynomial (Fin 2) R →+* (MvPolynomial (Fin 2) R)[X])
      h.yyy45
    have h46 := congr_arg (Polynomial.C : MvPolynomial (Fin 2) R →+* (MvPolynomial (Fin 2) R)[X])
      h.yyy46
    have h47 := congr_arg (Polynomial.C : MvPolynomial (Fin 2) R →+* (MvPolynomial (Fin 2) R)[X])
      h.yyy47
    have h48 := congr_arg (Polynomial.C : MvPolynomial (Fin 2) R →+* (MvPolynomial (Fin 2) R)[X])
      h.yyy48
    simp only [map_add, map_mul] at h43 h44 h45 h46 h47 h48
    refine
      { yyy8 := ?_, yyy9 := ?_, yyy10 := ?_, yyy11 := ?_, yyy12 := ?_, yyy13 := ?_,
        yyy14 := ?_, yyy15 := ?_, yyy16 := ?_, yyy17 := ?_, yyy18 := ?_, yyy19 := ?_,
        yyy20 := ?_, yyy21 := ?_, yyy22 := ?_, yyy23 := ?_, yyy24 := ?_, yyy25 := ?_,
        yyy26 := ?_, yyy27 := ?_, yyy28 := ?_, yyy29 := ?_, yyy30 := ?_, yyy31 := ?_,
        yyy32 := ?_, yyy33 := ?_, yyy34 := ?_, yyy35 := ?_, yyy36 := ?_, yyy37 := ?_ } <;>
      simp only [wabCaseA2Coeffs_f₁, wabCaseA2Coeffs_f₂, wabCaseA2Coeffs_g₁, wabCaseA2Coeffs_g₂,
        wabCaseA2Coeffs_h₁, wabCaseA2Coeffs_h₂, wabCaseA2Coeffs_q₁, wabCaseA2Coeffs_q₂,
        map_zero, map_ofNat, polyEval2_C_C, polyEval2_lam₂_map_C, polyEval2_mu₂_map_C,
        polyEval2_lam₂_add_mu₂_map_C, mul_zero, zero_mul, add_zero, zero_add]
    · linear_combination -h48
    · linear_combination h47
    · linear_combination -h48
    · ring
    · linear_combination h46
    · ring
    · linear_combination -h45
    · linear_combination h44
    · linear_combination -h45
    · linear_combination h43
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring

end ReducedAnsatz

/-! ### 2. Polynomial Functional Equation Helpers -/

section FunctionalEquationHelpers

private def evalFin2Poly {R : Type*} [CommRing R] (u v : R[X]) :
    MvPolynomial (Fin 2) R →ₐ[R] R[X] :=
  MvPolynomial.aeval ![u, v]

private lemma evalFin2Poly_C {R : Type*} [CommRing R] (u v : R[X]) (r : R) :
    evalFin2Poly u v (MvPolynomial.C r) = C r := by
  simp [evalFin2Poly, Polynomial.algebraMap_eq]

private lemma evalFin2Poly_aeval_X0 {R : Type*} [CommRing R] (u v q : R[X]) :
    evalFin2Poly u v (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) q) =
      q.comp u := by
  rw [← Polynomial.aeval_algHom_apply]
  simp [evalFin2Poly, Polynomial.aeval_eq_sum_range, Polynomial.comp_eq_aeval]

private lemma evalFin2Poly_aeval_X1 {R : Type*} [CommRing R] (u v q : R[X]) :
    evalFin2Poly u v (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) q) =
      q.comp v := by
  rw [← Polynomial.aeval_algHom_apply]
  simp [evalFin2Poly, Polynomial.aeval_eq_sum_range, Polynomial.comp_eq_aeval]

private lemma evalFin2Poly_aeval_add {R : Type*} [CommRing R] (u v q : R[X]) :
    evalFin2Poly u v
        (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) q) =
      q.comp (u + v) := by
  rw [← Polynomial.aeval_algHom_apply]
  simp [evalFin2Poly, Polynomial.aeval_eq_sum_range, Polynomial.comp_eq_aeval]

private lemma poly_eq_C_of_mul_shift {R : Type*} [CommRing R] [IsDomain R] {p : R[X]}
    (h : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) p *
        Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) p =
      Polynomial.aeval (MvPolynomial.X 0) p * Polynomial.aeval (MvPolynomial.X 1) p) :
    p = C (p.eval 0) := by
  by_cases hp : p = 0
  · simp [hp]
  · have h0 := congr_arg (evalFin2Poly (X : R[X]) 0) h
    simp only [map_mul, evalFin2Poly_aeval_X0, evalFin2Poly_aeval_X1, evalFin2Poly_aeval_add,
      add_zero, Polynomial.comp_X, Polynomial.comp_zero] at h0
    exact mul_left_cancel₀ hp h0

private lemma poly_eq_zero_of_mul_shift_zero {R : Type*} [CommRing R] [IsDomain R] {l : R[X]}
    (h : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) l *
        Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) l = 0) :
    l = 0 := by
  have h0 := congr_arg (evalFin2Poly (X : R[X]) 0) h
  simp only [map_mul, map_zero, evalFin2Poly_aeval_X0, evalFin2Poly_aeval_add, add_zero,
    Polynomial.comp_X] at h0
  exact mul_self_eq_zero.mp h0

private def liftBivarAdd {R : Type*} [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] R[X][X] :=
  MvPolynomial.aeval ![(X : R[X][X]), C (X : R[X])]

private lemma liftBivarAdd_aeval_X0 {R : Type*} [CommRing R] (l : R[X]) :
    liftBivarAdd (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) l) = l.map C := by
  rw [← Polynomial.aeval_algHom_apply]
  induction l using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r =>
    simp [liftBivarAdd, Polynomial.aeval_monomial, Polynomial.algebraMap_apply,
      Polynomial.C_mul_X_pow_eq_monomial]

private lemma liftBivarAdd_aeval_X1 {R : Type*} [CommRing R] (l : R[X]) :
    liftBivarAdd (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) l) = C l := by
  induction l using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.C_add]
  | monomial n r =>
    rw [← Polynomial.aeval_algHom_apply]
    simp only [liftBivarAdd, Polynomial.aeval_monomial, MvPolynomial.aeval_X, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]
    rw [← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]

private lemma liftBivarAdd_aeval_add {R : Type*} [CommRing R] (l : R[X]) :
    liftBivarAdd
        (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) l) =
      (l.map C).comp (X + C (X : R[X])) := by
  induction l using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.map_add, Polynomial.add_comp]
  | monomial n r =>
    rw [← Polynomial.aeval_algHom_apply]
    simp [liftBivarAdd, Polynomial.aeval_monomial, Polynomial.algebraMap_apply,
      Polynomial.monomial_comp]

private lemma poly_eq_C_mul_X_of_additive {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {l : R[X]}
    (h : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) l +
        Polynomial.aeval (MvPolynomial.X 1) l =
      Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) l) :
    l = C (l.coeff 1) * X := by
  have h00 := congr_arg (evalFin2Poly (0 : R[X]) 0) h
  simp only [map_add, evalFin2Poly_aeval_X0, evalFin2Poly_aeval_X1, evalFin2Poly_aeval_add,
    add_zero, Polynomial.comp_zero] at h00
  rw [← Polynomial.C_add] at h00
  have hl0 : l.coeff 0 = 0 := by
    have hev : l.eval 0 + l.eval 0 = l.eval 0 := Polynomial.C_injective h00
    rw [Polynomial.coeff_zero_eq_eval_zero]
    linear_combination hev
  have hbiv := congr_arg liftBivarAdd h
  rw [map_add, liftBivarAdd_aeval_X0, liftBivarAdd_aeval_X1, liftBivarAdd_aeval_add] at hbiv
  have hder := congr_arg Polynomial.derivative hbiv
  rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_map,
    Polynomial.derivative_comp, Polynomial.derivative_map, Polynomial.derivative_add,
    Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul] at hder
  have hev0 := congr_arg (Polynomial.eval (0 : R[X])) hder
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    at hev0
  have hmap_X : ∀ q : R[X], (q.map C).eval (X : R[X]) = q := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | monomial n r => simp [Polynomial.C_mul_X_pow_eq_monomial]
  have hmap_0 : (l.derivative.map C).eval (0 : R[X]) = C (l.coeff 1) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, Polynomial.coeff_derivative]
    simp
  rw [hmap_0, hmap_X] at hev0
  ext n
  rcases n with _ | _ | k
  · simp [hl0]
  · simp
  · have hdn := congr_arg (fun q : R[X] ↦ q.coeff (k + 1)) hev0.symm
    rw [Polynomial.coeff_derivative, Polynomial.coeff_C_succ] at hdn
    have hne : ((k + 1 : ℕ) : R) + 1 ≠ 0 := by
      exact_mod_cast (show k + 1 + 1 ≠ 0 by omega)
    have hck : l.coeff (k + 2) = 0 := (mul_eq_zero.mp hdn).resolve_right hne
    simp [hck]

end FunctionalEquationHelpers

/-! ### 3. Explicit Solution Families -/

section ExplicitFamilies

/-- First `W(2, b)` solution family (`L ∘_λ L = s(λ) M`, remaining generator products `0`). -/
def wabCoeffs21 {R : Type*} [CommRing R] (s : R[X]) : Rank2Coeffs R :=
  wabCaseA2Coeffs 0 0 s 0

theorem wabCoeffs21_def {R : Type*} [CommRing R] (s : R[X]) :
    wabCoeffs21 s = wabCaseA2Coeffs 0 0 s 0 := by rfl

@[simp, grind =] theorem wabCoeffs21_f₁ {R : Type*} [CommRing R] (s : R[X]) :
    (wabCoeffs21 s).f₁ = 0 := by simp [wabCoeffs21_def]
@[simp, grind =] theorem wabCoeffs21_f₂ {R : Type*} [CommRing R] (s : R[X]) :
    (wabCoeffs21 s).f₂ = s.map C := by simp [wabCoeffs21_def]
@[simp, grind =] theorem wabCoeffs21_g₁ {R : Type*} [CommRing R] (s : R[X]) :
    (wabCoeffs21 s).g₁ = 0 := by simp [wabCoeffs21_def]
@[simp, grind =] theorem wabCoeffs21_g₂ {R : Type*} [CommRing R] (s : R[X]) :
    (wabCoeffs21 s).g₂ = 0 := by simp [wabCoeffs21_def]
@[simp, grind =] theorem wabCoeffs21_h₁ {R : Type*} [CommRing R] (s : R[X]) :
    (wabCoeffs21 s).h₁ = 0 := by simp [wabCoeffs21_def]
@[simp, grind =] theorem wabCoeffs21_h₂ {R : Type*} [CommRing R] (s : R[X]) :
    (wabCoeffs21 s).h₂ = 0 := by simp [wabCoeffs21_def]
@[simp, grind =] theorem wabCoeffs21_q₁ {R : Type*} [CommRing R] (s : R[X]) :
    (wabCoeffs21 s).q₁ = 0 := by simp [wabCoeffs21_def]
@[simp, grind =] theorem wabCoeffs21_q₂ {R : Type*} [CommRing R] (s : R[X]) :
    (wabCoeffs21 s).q₂ = 0 := by simp [wabCoeffs21_def]

/-- Second `W(2, b)` solution family (`L ∘_λ L = c₁ L + c₂ λ M`, `L ∘_λ M = c₁ M`,
`M ∘_λ L = M ∘_λ M = 0`). -/
def wabCoeffs22 {R : Type*} [CommRing R] (c₁ c₂ : R) : Rank2Coeffs R :=
  wabCaseA2Coeffs 0 (C c₁) (C c₂ * X) 0

theorem wabCoeffs22_def {R : Type*} [CommRing R] (c₁ c₂ : R) :
    wabCoeffs22 c₁ c₂ = wabCaseA2Coeffs 0 (C c₁) (C c₂ * X) 0 := by rfl

@[simp, grind =] theorem wabCoeffs22_f₁ {R : Type*} [CommRing R] (c₁ c₂ : R) :
    (wabCoeffs22 c₁ c₂).f₁ = C (C c₁) := by simp [wabCoeffs22_def]
@[simp, grind =] theorem wabCoeffs22_f₂ {R : Type*} [CommRing R] (c₁ c₂ : R) :
    (wabCoeffs22 c₁ c₂).f₂ = C (C c₂) * X := by simp [wabCoeffs22_def]
@[simp, grind =] theorem wabCoeffs22_g₁ {R : Type*} [CommRing R] (c₁ c₂ : R) :
    (wabCoeffs22 c₁ c₂).g₁ = 0 := by simp [wabCoeffs22_def]
@[simp, grind =] theorem wabCoeffs22_g₂ {R : Type*} [CommRing R] (c₁ c₂ : R) :
    (wabCoeffs22 c₁ c₂).g₂ = C (C c₁) := by simp [wabCoeffs22_def]
@[simp, grind =] theorem wabCoeffs22_h₁ {R : Type*} [CommRing R] (c₁ c₂ : R) :
    (wabCoeffs22 c₁ c₂).h₁ = 0 := by simp [wabCoeffs22_def]
@[simp, grind =] theorem wabCoeffs22_h₂ {R : Type*} [CommRing R] (c₁ c₂ : R) :
    (wabCoeffs22 c₁ c₂).h₂ = 0 := by simp [wabCoeffs22_def]
@[simp, grind =] theorem wabCoeffs22_q₁ {R : Type*} [CommRing R] (c₁ c₂ : R) :
    (wabCoeffs22 c₁ c₂).q₁ = 0 := by simp [wabCoeffs22_def]
@[simp, grind =] theorem wabCoeffs22_q₂ {R : Type*} [CommRing R] (c₁ c₂ : R) :
    (wabCoeffs22 c₁ c₂).q₂ = 0 := by simp [wabCoeffs22_def]

/-- Third `W(2, b)` solution family (`L ∘_λ L = c₁ L + c₃ M`, `L ∘_λ M = M ∘_λ L = c₁ M`,
`M ∘_λ M = 0`). -/
def wabCoeffs23 {R : Type*} [CommRing R] (c₁ c₃ : R) : Rank2Coeffs R :=
  wabCaseA2Coeffs 0 (C c₁) (C c₃) (C c₁)

theorem wabCoeffs23_def {R : Type*} [CommRing R] (c₁ c₃ : R) :
    wabCoeffs23 c₁ c₃ = wabCaseA2Coeffs 0 (C c₁) (C c₃) (C c₁) := by rfl

@[simp, grind =] theorem wabCoeffs23_f₁ {R : Type*} [CommRing R] (c₁ c₃ : R) :
    (wabCoeffs23 c₁ c₃).f₁ = C (C c₁) := by simp [wabCoeffs23_def]
@[simp, grind =] theorem wabCoeffs23_f₂ {R : Type*} [CommRing R] (c₁ c₃ : R) :
    (wabCoeffs23 c₁ c₃).f₂ = C (C c₃) := by simp [wabCoeffs23_def]
@[simp, grind =] theorem wabCoeffs23_g₁ {R : Type*} [CommRing R] (c₁ c₃ : R) :
    (wabCoeffs23 c₁ c₃).g₁ = 0 := by simp [wabCoeffs23_def]
@[simp, grind =] theorem wabCoeffs23_g₂ {R : Type*} [CommRing R] (c₁ c₃ : R) :
    (wabCoeffs23 c₁ c₃).g₂ = C (C c₁) := by simp [wabCoeffs23_def]
@[simp, grind =] theorem wabCoeffs23_h₁ {R : Type*} [CommRing R] (c₁ c₃ : R) :
    (wabCoeffs23 c₁ c₃).h₁ = 0 := by simp [wabCoeffs23_def]
@[simp, grind =] theorem wabCoeffs23_h₂ {R : Type*} [CommRing R] (c₁ c₃ : R) :
    (wabCoeffs23 c₁ c₃).h₂ = C (C c₁) := by simp [wabCoeffs23_def]
@[simp, grind =] theorem wabCoeffs23_q₁ {R : Type*} [CommRing R] (c₁ c₃ : R) :
    (wabCoeffs23 c₁ c₃).q₁ = 0 := by simp [wabCoeffs23_def]
@[simp, grind =] theorem wabCoeffs23_q₂ {R : Type*} [CommRing R] (c₁ c₃ : R) :
    (wabCoeffs23 c₁ c₃).q₂ = 0 := by simp [wabCoeffs23_def]

/-- Fourth `W(2, b)` solution family over a field `K` (`L ∘_λ L = (m - k λ) L +
((k m / c₀) λ - (k² / c₀) λ²) M`, `L ∘_λ M = (m - k λ) M`, `M ∘_λ L = c₀ L + k λ M`,
`M ∘_λ M = c₀ M`). -/
def wabCoeffs24 {K : Type*} [Field K] (c₀ m k : K) : Rank2Coeffs K :=
  wabCaseA2Coeffs c₀ (C m - C k * X) (C (k * m / c₀) * X - C (k ^ 2 / c₀) * X ^ 2) (C k * X)

theorem wabCoeffs24_def {K : Type*} [Field K] (c₀ m k : K) :
    wabCoeffs24 c₀ m k =
      wabCaseA2Coeffs c₀ (C m - C k * X) (C (k * m / c₀) * X - C (k ^ 2 / c₀) * X ^ 2)
        (C k * X) := by rfl

@[simp, grind =] theorem wabCoeffs24_f₁ {K : Type*} [Field K] (c₀ m k : K) :
    (wabCoeffs24 c₀ m k).f₁ = C (C m) - C (C k) * X := by simp [wabCoeffs24_def]
@[simp, grind =] theorem wabCoeffs24_f₂ {K : Type*} [Field K] (c₀ m k : K) :
    (wabCoeffs24 c₀ m k).f₂ = C (C (k * m / c₀)) * X - C (C (k ^ 2 / c₀)) * X ^ 2 := by
  simp [wabCoeffs24_def]
@[simp, grind =] theorem wabCoeffs24_g₁ {K : Type*} [Field K] (c₀ m k : K) :
    (wabCoeffs24 c₀ m k).g₁ = 0 := by simp [wabCoeffs24_def]
@[simp, grind =] theorem wabCoeffs24_g₂ {K : Type*} [Field K] (c₀ m k : K) :
    (wabCoeffs24 c₀ m k).g₂ = C (C m) - C (C k) * X := by simp [wabCoeffs24_def]
@[simp, grind =] theorem wabCoeffs24_h₁ {K : Type*} [Field K] (c₀ m k : K) :
    (wabCoeffs24 c₀ m k).h₁ = C (C c₀) := by simp [wabCoeffs24_def]
@[simp, grind =] theorem wabCoeffs24_h₂ {K : Type*} [Field K] (c₀ m k : K) :
    (wabCoeffs24 c₀ m k).h₂ = C (C k) * X := by simp [wabCoeffs24_def]
@[simp, grind =] theorem wabCoeffs24_q₁ {K : Type*} [Field K] (c₀ m k : K) :
    (wabCoeffs24 c₀ m k).q₁ = 0 := by simp [wabCoeffs24_def]
@[simp, grind =] theorem wabCoeffs24_q₂ {K : Type*} [Field K] (c₀ m k : K) :
    (wabCoeffs24 c₀ m k).q₂ = C (C c₀) := by simp [wabCoeffs24_def]

/-- Soundness of the first reduced solution family `(0, 0, s, 0)` over any commutative ring `R`. -/
theorem isWabReducedSolution_21 {R : Type*} [CommRing R] (s : R[X]) :
    IsWabReducedSolution (0 : R) 0 s 0 where
  yyy43 := by simp
  yyy44 := by simp
  yyy45 := by simp
  yyy46 := by simp
  yyy47 := by simp
  yyy48 := by simp

/-- Soundness of the second reduced solution family `(0, C c₁, C c₂ * X, 0)` over any commutative
ring `R`. -/
theorem isWabReducedSolution_22 {R : Type*} [CommRing R] (c₁ c₂ : R) :
    IsWabReducedSolution (0 : R) (C c₁) (C c₂ * X) 0 where
  yyy43 := by simp
  yyy44 := by simp
  yyy45 := by simp
  yyy46 := by simp
  yyy47 := by simp [MvPolynomial.algebraMap_eq]; ring
  yyy48 := by simp

/-- Soundness of the third reduced solution family `(0, C c₁, C c₃, C c₁)` over any commutative
ring `R`. -/
theorem isWabReducedSolution_23 {R : Type*} [CommRing R] (c₁ c₃ : R) :
    IsWabReducedSolution (0 : R) (C c₁) (C c₃) (C c₁) where
  yyy43 := by simp
  yyy44 := by simp
  yyy45 := by simp
  yyy46 := by simp
  yyy47 := by simp [MvPolynomial.algebraMap_eq]; ring
  yyy48 := by simp

/-- Soundness of the fourth reduced solution family over any field `K` when `c₀ ≠ 0`. -/
theorem isWabReducedSolution_24 {K : Type*} [Field K] {c₀ : K} (hc₀ : c₀ ≠ 0) (m k : K) :
    IsWabReducedSolution c₀ (C m - C k * X)
      (C (k * m / c₀) * X - C (k ^ 2 / c₀) * X ^ 2) (C k * X) := by
  have hkm : MvPolynomial.C c₀ * MvPolynomial.C (k * m / c₀) =
      (MvPolynomial.C k * MvPolynomial.C m : MvPolynomial (Fin 2) K) := by
    rw [← MvPolynomial.C_mul, mul_div_cancel₀ _ hc₀, MvPolynomial.C_mul]
  have hk2 : MvPolynomial.C c₀ * MvPolynomial.C (k ^ 2 / c₀) =
      (MvPolynomial.C k ^ 2 : MvPolynomial (Fin 2) K) := by
    rw [← MvPolynomial.C_mul, mul_div_cancel₀ _ hc₀, map_pow]
  have hdiv1 : (MvPolynomial.C (k * m / c₀) : MvPolynomial (Fin 2) K) =
      MvPolynomial.C c₀⁻¹ * (MvPolynomial.C k * MvPolynomial.C m) := by
    rw [div_eq_inv_mul, map_mul, map_mul]
  have hdiv2 : (MvPolynomial.C (k ^ 2 / c₀) : MvPolynomial (Fin 2) K) =
      MvPolynomial.C c₀⁻¹ * MvPolynomial.C k ^ 2 := by
    rw [div_eq_inv_mul, map_mul, map_pow]
  refine
    { yyy43 := ?_, yyy44 := ?_, yyy45 := ?_, yyy46 := ?_, yyy47 := ?_, yyy48 := ?_ }
  · simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
    ring
  · simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq]
    linear_combination
      (MvPolynomial.X 1 - MvPolynomial.X 0 - MvPolynomial.X 1) * hkm -
        (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2) * hk2
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
    ring
  · simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq]
    linear_combination MvPolynomial.X 0 * hkm - MvPolynomial.X 0 ^ 2 * hk2
  · simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq, hdiv1, hdiv2]
    ring
  · simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq]
    linear_combination MvPolynomial.X 0 * hkm - MvPolynomial.X 0 ^ 2 * hk2

/-- Over any characteristic-zero field `K`, a quadruple `(c₀, p, s, l)` solves
`IsWabReducedSolution c₀ p s l` if and only if it belongs to one of the four explicit parametric
branches with `c₀ = 0` (`p = l = 0`, `p = c₁ ∧ s = c₂ λ ∧ l = 0`, or `p = l = c₁ ∧ s = c₃`) or
`c₀ ≠ 0` (`p = m - k λ`, `s = (k m / c₀) λ - (k² / c₀) λ²`, `l = k λ`). -/
theorem isWabReducedSolution_iff {K : Type*} [Field K] [CharZero K] {c₀ : K} {p s l : K[X]} :
    IsWabReducedSolution c₀ p s l ↔
      (c₀ = 0 ∧ p = 0 ∧ l = 0) ∨
      (∃ c₁ c₂ : K, c₁ ≠ 0 ∧ c₀ = 0 ∧ p = C c₁ ∧ s = C c₂ * X ∧ l = 0) ∨
      (∃ c₁ c₃ : K, c₁ ≠ 0 ∧ c₀ = 0 ∧ p = C c₁ ∧ s = C c₃ ∧ l = C c₁) ∨
      (c₀ ≠ 0 ∧ ∃ m k : K, p = C m - C k * X ∧
        s = C (k * m / c₀) * X - C (k ^ 2 / c₀) * X ^ 2 ∧ l = C k * X) := by
  constructor
  · intro h
    by_cases hc₀ : c₀ = 0
    · subst hc₀
      have hy48 := h.yyy48
      simp only [map_zero, zero_mul, add_zero] at hy48
      let c₁ : K := p.eval 0
      have hp : p = C c₁ := poly_eq_C_of_mul_shift hy48
      by_cases hc₁ : c₁ = 0
      · have hp0 : p = 0 := by simp [hp, hc₁]
        have hy44 := h.yyy44
        simp only [hp0, map_zero, zero_mul, zero_add] at hy44
        exact Or.inl ⟨rfl, hp0, poly_eq_zero_of_mul_shift_zero hy44.symm⟩
      · have hCc₁_ne : (C c₁ : K[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hc₁
        have hy46 := congr_arg (evalFin2Poly (X : K[X]) 0) h.yyy46
        simp only [hp, map_zero, zero_mul, add_zero, map_mul, Polynomial.aeval_C,
          MvPolynomial.algebraMap_eq, evalFin2Poly_C, evalFin2Poly_aeval_X1, evalFin2Poly_aeval_add,
          Polynomial.comp_X, Polynomial.comp_zero] at hy46
        let d : K := l.eval 0
        have hl_const : l = C d := (mul_left_cancel₀ hCc₁_ne hy46).symm
        have hy44 := congr_arg (evalFin2Poly (0 : K[X]) 0) h.yyy44
        simp only [hp, hl_const, map_zero, zero_mul, zero_add, map_mul, Polynomial.aeval_C,
          MvPolynomial.algebraMap_eq, evalFin2Poly_C] at hy44
        rw [← Polynomial.C_mul, ← Polynomial.C_mul] at hy44
        have hd_eq : (d - c₁) * d = 0 := by
          have := Polynomial.C_injective hy44
          linear_combination -this
        rcases mul_eq_zero.mp hd_eq with hdc₁ | hd0
        · have hd : d = c₁ := sub_eq_zero.mp hdc₁
          have hl : l = C c₁ := by rw [hl_const, hd]
          have hy47 := congr_arg (evalFin2Poly (X : K[X]) 0) h.yyy47
          simp only [hp, hl, map_add, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
            evalFin2Poly_C, evalFin2Poly_aeval_X0, evalFin2Poly_aeval_X1, evalFin2Poly_aeval_add,
            add_zero, Polynomial.comp_X, Polynomial.comp_zero] at hy47
          have hs_eq : C c₁ * C (s.eval 0) = C c₁ * s := by linear_combination hy47
          have hs : s = C (s.eval 0) := (mul_left_cancel₀ hCc₁_ne hs_eq).symm
          exact Or.inr (Or.inr (Or.inl ⟨c₁, s.eval 0, hc₁, rfl, hp, hs, hl⟩))
        · have hl0 : l = 0 := by simp [hl_const, hd0]
          have hy47 := h.yyy47
          simp only [hp, hl0, map_zero, mul_zero, add_zero, Polynomial.aeval_C,
            MvPolynomial.algebraMap_eq] at hy47
          have hs_add :
              Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) s +
                Polynomial.aeval (MvPolynomial.X 1) s =
              Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) s := by
            have hmul := congr_arg (fun z ↦ MvPolynomial.C c₁⁻¹ * z) hy47
            simp only [mul_add, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc₁,
              MvPolynomial.C_1, one_mul] at hmul
            linear_combination hmul
          have hs : s = C (s.coeff 1) * X := poly_eq_C_mul_X_of_additive hs_add
          exact Or.inr (Or.inl ⟨c₁, s.coeff 1, hc₁, rfl, hp, hs, hl0⟩)
    · have hl_add :
          Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) l +
            Polynomial.aeval (MvPolynomial.X 1) l =
          Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) l := by
        have hmul := congr_arg (fun z ↦ MvPolynomial.C c₀⁻¹ * z) h.yyy43
        simp only [mul_add, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc₀,
          MvPolynomial.C_1, one_mul] at hmul
        exact hmul
      let k : K := l.coeff 1
      have hl : l = C k * X := poly_eq_C_mul_X_of_additive hl_add
      let m : K := p.eval 0
      have hy45 := congr_arg (evalFin2Poly (X : K[X]) 0) h.yyy45
      simp only [map_add, map_mul, evalFin2Poly_C, evalFin2Poly_aeval_X0, evalFin2Poly_aeval_X1,
        evalFin2Poly_aeval_add, add_zero, Polynomial.comp_X, Polynomial.comp_zero] at hy45
      have hp : p = C m - C k * X := by
        have hmul := congr_arg (fun z ↦ C c₀⁻¹ * z) hy45
        simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc₀, Polynomial.C_1,
          one_mul, hl] at hmul
        linear_combination hmul
      have hy46 := congr_arg (evalFin2Poly (X : K[X]) 0) h.yyy46
      simp only [map_add, map_mul, evalFin2Poly_C, evalFin2Poly_aeval_X0, evalFin2Poly_aeval_X1,
        evalFin2Poly_aeval_add, add_zero, Polynomial.comp_X, Polynomial.comp_zero] at hy46
      have hl0 : l.eval 0 = 0 := by simp [hl]
      rw [hl0, Polynomial.C_0, mul_zero, zero_add, hp, hl] at hy46
      have hs : s = C (k * m / c₀) * X - C (k ^ 2 / c₀) * X ^ 2 := by
        have hmul := congr_arg (fun z ↦ C c₀⁻¹ * z) hy46
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc₀, Polynomial.C_1, one_mul] at hmul
        rw [hmul, div_eq_inv_mul, div_eq_inv_mul, Polynomial.C_mul, Polynomial.C_mul,
          Polynomial.C_mul, map_pow]
        ring
      exact Or.inr (Or.inr (Or.inr ⟨hc₀, m, k, hp, hs, hl⟩))
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨c₁, c₂, _, rfl, rfl, rfl, rfl⟩ |
        ⟨c₁, c₃, _, rfl, rfl, rfl, rfl⟩ | ⟨hc₀, m, k, rfl, rfl, rfl⟩)
    · exact isWabReducedSolution_21 s
    · exact isWabReducedSolution_22 c₁ c₂
    · exact isWabReducedSolution_23 c₁ c₃
    · exact isWabReducedSolution_24 hc₀ m k

/-- Complete classification of `Rank2Coeffs K` tuples solving `IsWabCoeffEqs 2 b C₀` over any
characteristic-zero field `K`. -/
theorem isWabCoeffEqs_two_iff {K : Type*} [Field K] [CharZero K] (b : K) (C₀ : Rank2Coeffs K) :
    IsWabCoeffEqs (2 : K) b C₀ ↔
      (∃ s : K[X], C₀ = wabCoeffs21 s) ∨
      (∃ c₁ c₂ : K, c₁ ≠ 0 ∧ C₀ = wabCoeffs22 c₁ c₂) ∨
      (∃ c₁ c₃ : K, c₁ ≠ 0 ∧ C₀ = wabCoeffs23 c₁ c₃) ∨
      (∃ c₀ m k : K, c₀ ≠ 0 ∧ C₀ = wabCoeffs24 c₀ m k) := by
  constructor
  · intro h
    rcases h.case_a_eq_two with ⟨c₀, p, s, l, hg₁, hq₁, hh₁, hq₂, hf₁, hg₂, hf₂, hh₂⟩
    have hC₀ : C₀ = wabCaseA2Coeffs c₀ p s l := by
      ext <;> simp [hf₁, hf₂, hg₁, hg₂, hh₁, hh₂, hq₁, hq₂]
    rw [hC₀, isWabCoeffEqs_wabCaseA2Coeffs_iff] at h
    rcases isWabReducedSolution_iff.mp h with
      ⟨rfl, rfl, rfl⟩ | ⟨c₁, c₂, hc₁, rfl, rfl, rfl, rfl⟩ |
      ⟨c₁, c₃, hc₁, rfl, rfl, rfl, rfl⟩ | ⟨hc₀, m, k, rfl, rfl, rfl⟩
    · exact Or.inl ⟨s, hC₀⟩
    · exact Or.inr (Or.inl ⟨c₁, c₂, hc₁, hC₀⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c₁, c₃, hc₁, hC₀⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨c₀, m, k, hc₀, hC₀⟩))
  · rintro (⟨s, rfl⟩ | ⟨c₁, c₂, _, rfl⟩ | ⟨c₁, c₃, _, rfl⟩ | ⟨c₀, m, k, hc₀, rfl⟩)
    · rw [wabCoeffs21_def, isWabCoeffEqs_wabCaseA2Coeffs_iff]
      exact isWabReducedSolution_21 s
    · rw [wabCoeffs22_def, isWabCoeffEqs_wabCaseA2Coeffs_iff]
      exact isWabReducedSolution_22 c₁ c₂
    · rw [wabCoeffs23_def, isWabCoeffEqs_wabCaseA2Coeffs_iff]
      exact isWabReducedSolution_23 c₁ c₃
    · rw [wabCoeffs24_def, isWabCoeffEqs_wabCaseA2Coeffs_iff]
      exact isWabReducedSolution_24 hc₀ m k

end ExplicitFamilies

/-! ### 4. Compatible Noncommutative TPCA Structures on `W(a, b)` -/

section Theorem55

/-- Over any integral domain `R`, if `a ≠ 2`, then the zero conformal product is the unique
compatible noncommutative TPCA structure on `W(a, b)`. -/
theorem isCompatibleNoncommTPCA_wabBracket_of_ne_two {R : Type*} [CommRing R] [IsDomain R]
    {a : R} (ha : a ≠ 2) (b : R) {circ : ConformalProd R (R[X] × R[X])} :
    IsCompatibleNoncommTPCA (wabBracket a b) circ ↔ circ = 0 := by
  constructor
  · intro h
    rw [eq_mkRank2 circ] at h ⊢
    exact ((isCompatibleNoncommTPCA_wabBracket_mkRank2_iff a b _).mp h).mkRank2_eq_zero_of_ne_two ha
  · rintro rfl
    have h0 : (0 : ConformalProd R (R[X] × R[X])) = mkRank2 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ :=
      conformalProd_eq_of_span span_genL_genM (by rintro x (rfl | rfl) y (rfl | rfl) <;> simp)
    rw [h0, isCompatibleNoncommTPCA_wabBracket_mkRank2_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Over any characteristic-zero field `K`, a conformal product `circ` on `K[X] × K[X]` is a
compatible noncommutative TPCA structure over `W(2, b)` if and only if `circ` belongs to one of the
four explicit parametric families `wabCoeffs21`, `wabCoeffs22`, `wabCoeffs23`, or `wabCoeffs24`. -/
theorem isCompatibleNoncommTPCA_wabBracket_two_iff {K : Type*} [Field K] [CharZero K] (b : K)
    {circ : ConformalProd K (K[X] × K[X])} :
    IsCompatibleNoncommTPCA (wabBracket 2 b) circ ↔
      (∃ s : K[X], circ = mkRank2 (wabCoeffs21 s)) ∨
      (∃ c₁ c₂ : K, c₁ ≠ 0 ∧ circ = mkRank2 (wabCoeffs22 c₁ c₂)) ∨
      (∃ c₁ c₃ : K, c₁ ≠ 0 ∧ circ = mkRank2 (wabCoeffs23 c₁ c₃)) ∨
      (∃ c₀ m k : K, c₀ ≠ 0 ∧ circ = mkRank2 (wabCoeffs24 c₀ m k)) := by
  constructor
  · intro h
    have hmk : circ = mkRank2 (coeffsOfRank2 circ) := eq_mkRank2 circ
    rw [hmk, isCompatibleNoncommTPCA_wabBracket_mkRank2_iff, isWabCoeffEqs_two_iff] at h
    rcases h with ⟨s, hs⟩ | ⟨c₁, c₂, hc₁, hs⟩ | ⟨c₁, c₃, hc₁, hs⟩ | ⟨c₀, m, k, hc₀, hs⟩
    · exact Or.inl ⟨s, hmk.trans (congr_arg mkRank2 hs)⟩
    · exact Or.inr (Or.inl ⟨c₁, c₂, hc₁, hmk.trans (congr_arg mkRank2 hs)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c₁, c₃, hc₁, hmk.trans (congr_arg mkRank2 hs)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨c₀, m, k, hc₀, hmk.trans (congr_arg mkRank2 hs)⟩))
  · rintro (⟨s, rfl⟩ | ⟨c₁, c₂, hc₁, rfl⟩ | ⟨c₁, c₃, hc₁, rfl⟩ | ⟨c₀, m, k, hc₀, rfl⟩) <;>
      rw [isCompatibleNoncommTPCA_wabBracket_mkRank2_iff, isWabCoeffEqs_two_iff]
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr (Or.inl ⟨c₁, c₂, hc₁, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c₁, c₃, hc₁, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨c₀, m, k, hc₀, rfl⟩))

/-- Complete parametric classification of all compatible noncommutative TPCA structures over the
Lie conformal algebra `W(a, b)` over any characteristic-zero field `K`: for `a ≠ 2` only `circ = 0`
occurs, and for `a = 2` precisely the four explicit families `wabCoeffs21`–`wabCoeffs24` occur. -/
theorem isCompatibleNoncommTPCA_wabBracket_iff {K : Type*} [Field K] [CharZero K] (a b : K)
    {circ : ConformalProd K (K[X] × K[X])} :
    IsCompatibleNoncommTPCA (wabBracket a b) circ ↔
      (a ≠ 2 ∧ circ = 0) ∨
      (a = 2 ∧
        ((∃ s : K[X], circ = mkRank2 (wabCoeffs21 s)) ∨
          (∃ c₁ c₂ : K, c₁ ≠ 0 ∧ circ = mkRank2 (wabCoeffs22 c₁ c₂)) ∨
          (∃ c₁ c₃ : K, c₁ ≠ 0 ∧ circ = mkRank2 (wabCoeffs23 c₁ c₃)) ∨
          (∃ c₀ m k : K, c₀ ≠ 0 ∧ circ = mkRank2 (wabCoeffs24 c₀ m k)))) := by
  by_cases ha : a = 2
  · subst ha
    rw [isCompatibleNoncommTPCA_wabBracket_two_iff]
    simp
  · rw [isCompatibleNoncommTPCA_wabBracket_of_ne_two ha]
    simp [ha]

end Theorem55

end Papers.arxiv_2603_14735
