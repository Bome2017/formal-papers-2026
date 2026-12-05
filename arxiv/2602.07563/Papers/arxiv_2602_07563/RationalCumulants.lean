module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2602_07563.RationalRecursion

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-!
# Algebraic Cumulants, Coppersmith–Sorkin Mean, Parisi Sum, and Variance Formula

This module formalizes in Lean with standard axioms the algebraic Taylor-coefficient identities and
cumulant formulas for the bipartite $k$-matching moment generating function `mgfRat k m n` from
Johan Wästlund, *Moment generating functions in combinatorial optimization: Bipartite matching*
(`arXiv:2602.07563v1`).

## Main declarations

* `Papers.arxiv_2602_07563.evalRatFunc_ghostRat_one_at_zero`,
  `Papers.arxiv_2602_07563.evalRatFunc_ghostRat_two_at_zero`: closed-form harmonic-sum
  evaluations of $F_{k,m,n}^{(1)}(0)$ and $F_{k,m,n}^{(2)}(0)$.
* `Papers.arxiv_2602_07563.deriv_evalRatFunc_mgfRat_zero`: algebraic derivation of the
  Coppersmith–Sorkin mean formula $\frac{d}{dt} F_{k,m,n}(0) = \sum_{i+j<k} \frac{1}{(m-i)(n-j)}$.
* `Papers.arxiv_2602_07563.coppersmithSorkin_diag_eq_harmonic_sq`: reduction of the diagonal
  Coppersmith–Sorkin sum to Parisi's harmonic-square sum $\sum_{i=1}^n \frac{1}{i^2}$.
* `Papers.arxiv_2602_07563.ratFirstCumulant`, `Papers.arxiv_2602_07563.ratSecondCumulant`,
  `Papers.arxiv_2602_07563.ratThirdCumulant`: algebraic first, second, and third cumulants of
  `mgfRat k m n` at $t = 0$.
* `Papers.arxiv_2602_07563.ratSecondCumulant_eq`: exact finite-$n$ closed-form formula for the
  second cumulant (variance) of minimum-cost bipartite $k$-matching on $K_{m,n}$.

## Source correspondence

* Section 2.5, equations `\eqref{CoppersmithSorkin}`, `\eqref{parisi}`, (5761), and (5765):
  `evalRatFunc_ghostRat_one_at_zero`, `evalRatFunc_ghostRat_two_at_zero`,
  `deriv_evalRatFunc_mgfRat_zero`, `coppersmithSorkin_diag_eq_harmonic_sq`,
  `ratFirstCumulant`, `ratSecondCumulant`, `ratThirdCumulant`, `ratSecondCumulant_eq`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

open scoped Polynomial Topology
open Filter

namespace Papers.arxiv_2602_07563

/-! ### 5. Algebraic Taylor Coefficients, Coppersmith–Sorkin, Parisi Sum, and Second Cumulant -/

private noncomputable def ratCoeff (F : RatFunc ℂ) : ℕ → ℂ
  | 0 => F.num.coeff 0 / F.denom.coeff 0
  | 1 =>
      (F.num.coeff 1 - (F.num.coeff 0 / F.denom.coeff 0) * F.denom.coeff 1) / F.denom.coeff 0
  | 2 =>
      (F.num.coeff 2 -
        ((F.num.coeff 1 - (F.num.coeff 0 / F.denom.coeff 0) * F.denom.coeff 1) /
          F.denom.coeff 0) * F.denom.coeff 1 -
        (F.num.coeff 0 / F.denom.coeff 0) * F.denom.coeff 2) / F.denom.coeff 0
  | _ + 3 => 0

private theorem coeff_zero_eq_eval_zero (P : ℂ[X]) : P.coeff 0 = P.eval 0 := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  rcases P.natDegree with _ | d
  · simp
  · rw [Finset.sum_range_succ']; simp

private theorem coeff_one_eq_eval_derivative_zero (P : ℂ[X]) :
    P.coeff 1 = P.derivative.eval 0 := by
  rw [← coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp

private theorem two_mul_coeff_two_eq_eval_derivative_two_zero (P : ℂ[X]) :
    2 * P.coeff 2 = P.derivative.derivative.eval 0 := by
  rw [← coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
  norm_num; ring

private theorem coeff_mul_zero (P Q : ℂ[X]) : (P * Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal (0 : ℕ) = {(0, 0)} by decide]; simp

private theorem coeff_mul_one (P Q : ℂ[X]) :
    (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]; simp

private theorem coeff_mul_two (P Q : ℂ[X]) :
    (P * Q).coeff 2 =
      P.coeff 0 * Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 * Q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} by decide]
  simp [add_assoc]

private theorem ratCoeff_spec {F : RatFunc ℂ} {P Q : ℂ[X]} {c₀ c₁ c₂ : ℂ}
    (hF : F = algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q)
    (hQ0 : Q.coeff 0 ≠ 0)
    (h0 : P.coeff 0 = c₀ * Q.coeff 0)
    (h1 : P.coeff 1 = c₀ * Q.coeff 1 + c₁ * Q.coeff 0)
    (h2 : P.coeff 2 = c₀ * Q.coeff 2 + c₁ * Q.coeff 1 + c₂ * Q.coeff 0) :
    F.denom.eval 0 ≠ 0 ∧ ratCoeff F 0 = c₀ ∧ ratCoeff F 1 = c₁ ∧ ratCoeff F 2 = c₂ := by
  have hQ_eval : Q.eval 0 ≠ 0 := coeff_zero_eq_eval_zero Q ▸ hQ0
  have hQ_ne : Q ≠ 0 := fun h ↦ hQ_eval (by simp [h])
  have hden_eval : F.denom.eval 0 ≠ 0 := denom_eval_ne_zero_of_eq_div hF hQ_eval
  have hden0 : F.denom.coeff 0 ≠ 0 := (coeff_zero_eq_eval_zero F.denom).symm ▸ hden_eval
  have hmul : F.num * Q = P * F.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ_ne).mpr hF
  have hc0 : F.num.coeff 0 * Q.coeff 0 = P.coeff 0 * F.denom.coeff 0 := by
    simpa [coeff_mul_zero] using congrArg (fun R : ℂ[X] ↦ R.coeff 0) hmul
  have hc1 : F.num.coeff 0 * Q.coeff 1 + F.num.coeff 1 * Q.coeff 0 =
      P.coeff 0 * F.denom.coeff 1 + P.coeff 1 * F.denom.coeff 0 := by
    simpa [coeff_mul_one] using congrArg (fun R : ℂ[X] ↦ R.coeff 1) hmul
  have hc2 : F.num.coeff 0 * Q.coeff 2 + F.num.coeff 1 * Q.coeff 1 + F.num.coeff 2 * Q.coeff 0 =
      P.coeff 0 * F.denom.coeff 2 + P.coeff 1 * F.denom.coeff 1 + P.coeff 2 * F.denom.coeff 0 := by
    simpa [coeff_mul_two] using congrArg (fun R : ℂ[X] ↦ R.coeff 2) hmul
  have hr0 : ratCoeff F 0 = c₀ := by
    dsimp [ratCoeff]; rw [div_eq_iff hden0]
    exact mul_right_cancel₀ hQ0 (by linear_combination hc0 + h0 * F.denom.coeff 0)
  have hnum0 : F.num.coeff 0 = c₀ * F.denom.coeff 0 := by
    have := hr0; dsimp [ratCoeff] at this; rwa [div_eq_iff hden0] at this
  have hr1 : ratCoeff F 1 = c₁ := by
    dsimp [ratCoeff]
    rw [show F.num.coeff 0 / F.denom.coeff 0 = c₀ from hr0, div_eq_iff hden0]
    exact mul_right_cancel₀ hQ0
      (by linear_combination hc1 + h0 * F.denom.coeff 1 + h1 * F.denom.coeff 0 - hnum0 * Q.coeff 1)
  have hnum1 : F.num.coeff 1 = c₀ * F.denom.coeff 1 + c₁ * F.denom.coeff 0 := by
    have := hr1; dsimp [ratCoeff] at this
    rw [show F.num.coeff 0 / F.denom.coeff 0 = c₀ from hr0, div_eq_iff hden0] at this
    linear_combination this
  have hr2 : ratCoeff F 2 = c₂ := by
    dsimp [ratCoeff]
    have hmid : (F.num.coeff 1 - (F.num.coeff 0 / F.denom.coeff 0) * F.denom.coeff 1) /
        F.denom.coeff 0 = c₁ := hr1
    rw [hmid, show F.num.coeff 0 / F.denom.coeff 0 = c₀ from hr0, div_eq_iff hden0]
    exact mul_right_cancel₀ hQ0 (by
      linear_combination hc2 + h0 * F.denom.coeff 2 + h1 * F.denom.coeff 1 +
        h2 * F.denom.coeff 0 - hnum0 * Q.coeff 2 - hnum1 * Q.coeff 1)
  exact ⟨hden_eval, hr0, hr1, hr2⟩

private theorem ratCoeff_to_poly {F : RatFunc ℂ} (hden : F.denom.eval 0 ≠ 0) :
    F.num.coeff 0 = ratCoeff F 0 * F.denom.coeff 0 ∧
      F.num.coeff 1 = ratCoeff F 0 * F.denom.coeff 1 + ratCoeff F 1 * F.denom.coeff 0 ∧
      F.num.coeff 2 = ratCoeff F 0 * F.denom.coeff 2 + ratCoeff F 1 * F.denom.coeff 1 +
        ratCoeff F 2 * F.denom.coeff 0 := by
  have hd0 : F.denom.coeff 0 ≠ 0 := (coeff_zero_eq_eval_zero F.denom).symm ▸ hden
  refine ⟨by dsimp [ratCoeff]; exact (div_mul_cancel₀ _ hd0).symm, ?_, ?_⟩
  · have hm : ratCoeff F 1 * F.denom.coeff 0 =
        F.num.coeff 1 - ratCoeff F 0 * F.denom.coeff 1 := by
      dsimp [ratCoeff]; exact div_mul_cancel₀ _ hd0
    linear_combination -hm
  · have hm : ratCoeff F 2 * F.denom.coeff 0 =
        F.num.coeff 2 - ratCoeff F 1 * F.denom.coeff 1 - ratCoeff F 0 * F.denom.coeff 2 := by
      dsimp [ratCoeff]; exact div_mul_cancel₀ _ hd0
    linear_combination -hm

private theorem ratCoeff_zero_eq_eval (F : RatFunc ℂ) :
    ratCoeff F 0 = evalRatFunc F 0 := by
  simp [ratCoeff, evalRatFunc_def, coeff_zero_eq_eval_zero]

private theorem hasDerivAt_evalRatFunc {F : RatFunc ℂ} {z : ℂ} (hz : F.denom.eval z ≠ 0) :
    HasDerivAt (evalRatFunc F)
      ((F.num.derivative.eval z * F.denom.eval z - F.num.eval z * F.denom.derivative.eval z) /
        F.denom.eval z ^ 2) z := by
  rw [show evalRatFunc F = fun w ↦ F.num.eval w / F.denom.eval w from funext (evalRatFunc_def F)]
  exact (F.num.hasDerivAt z).div (F.denom.hasDerivAt z) hz

private theorem deriv_evalRatFunc_zero_eq_ratCoeff {F : RatFunc ℂ} (hz : F.denom.eval 0 ≠ 0) :
    deriv (evalRatFunc F) 0 = ratCoeff F 1 := by
  rw [(hasDerivAt_evalRatFunc hz).deriv]
  have hd0 : F.denom.coeff 0 ≠ 0 := (coeff_zero_eq_eval_zero F.denom).symm ▸ hz
  rw [← coeff_one_eq_eval_derivative_zero F.num, ← coeff_one_eq_eval_derivative_zero F.denom,
    ← coeff_zero_eq_eval_zero F.num, ← coeff_zero_eq_eval_zero F.denom]
  dsimp [ratCoeff]; field_simp [hd0]

private theorem iteratedDeriv_two_evalRatFunc_zero_eq_ratCoeff {F : RatFunc ℂ}
    (hz : F.denom.eval 0 ≠ 0) :
    iteratedDeriv 2 (evalRatFunc F) 0 = 2 * ratCoeff F 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  set N1 : ℂ[X] := F.num.derivative * F.denom - F.num * F.denom.derivative
  set D1 : ℂ[X] := F.denom ^ 2
  have hcont : ContinuousAt (fun z ↦ F.denom.eval z) 0 := Polynomial.continuousAt _
  have hnear : deriv (evalRatFunc F) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ N1.eval z / D1.eval z := by
    filter_upwards [hcont.eventually_ne hz] with z hdz
    rw [(hasDerivAt_evalRatFunc hdz).deriv]; simp [N1, D1]
  rw [hnear.deriv_eq]
  have hD1_0 : D1.eval 0 ≠ 0 := by simp [D1, pow_ne_zero 2 hz]
  have hd_quot : HasDerivAt (fun z ↦ N1.eval z / D1.eval z)
      ((N1.derivative.eval 0 * D1.eval 0 - N1.eval 0 * D1.derivative.eval 0) / D1.eval 0 ^ 2) 0 :=
    (N1.hasDerivAt 0).div (D1.hasDerivAt 0) hD1_0
  rw [hd_quot.deriv]
  have hN1_d : N1.derivative =
      F.num.derivative.derivative * F.denom - F.num * F.denom.derivative.derivative := by
    dsimp [N1]; rw [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_mul]; ring
  have hD1_d : D1.derivative = 2 * F.denom * F.denom.derivative := by
    dsimp [D1]; rw [pow_two, Polynomial.derivative_mul]; ring
  simp only [N1, D1, hN1_d, hD1_d, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat]
  rw [← two_mul_coeff_two_eq_eval_derivative_two_zero F.num,
    ← two_mul_coeff_two_eq_eval_derivative_two_zero F.denom,
    ← coeff_one_eq_eval_derivative_zero F.num, ← coeff_one_eq_eval_derivative_zero F.denom]
  simp only [← coeff_zero_eq_eval_zero]
  have hd0 : F.denom.coeff 0 ≠ 0 := (coeff_zero_eq_eval_zero F.denom).symm ▸ hz
  obtain ⟨hp0, hp1, hp2⟩ := ratCoeff_to_poly hz
  rw [hp0, hp1, hp2]
  change _ = 2 * ratCoeff F 2
  field_simp [hd0]; ring

private theorem iteratedDeriv_two_real_evalRatFunc_zero {F : RatFunc ℂ}
    (hz : F.denom.eval 0 ≠ 0) :
    deriv (fun t : ℝ ↦ (evalRatFunc F t).re) 0 = (ratCoeff F 1).re ∧
      iteratedDeriv 2 (fun t : ℝ ↦ (evalRatFunc F t).re) 0 = 2 * (ratCoeff F 2).re := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ (evalRatFunc F t).re) (ratCoeff F 1).re 0 := by
    have hc := hasDerivAt_evalRatFunc (F := F) (z := ((0 : ℝ) : ℂ)) (by simpa using hz)
    have hr := hc.real_of_complex
    have hval := deriv_evalRatFunc_zero_eq_ratCoeff hz
    rw [(hasDerivAt_evalRatFunc hz).deriv] at hval
    simpa [Complex.ofReal_zero, hval] using hr
  refine ⟨hd1.deriv, ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  set N1 : ℂ[X] := F.num.derivative * F.denom - F.num * F.denom.derivative
  set D1 : ℂ[X] := F.denom ^ 2
  have hcont : ContinuousAt (fun t : ℝ ↦ F.denom.eval (t : ℂ)) 0 :=
    (Polynomial.continuousAt F.denom).comp Complex.continuous_ofReal.continuousAt
  have hnear : deriv (fun t : ℝ ↦ (evalRatFunc F t).re) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (N1.eval (t : ℂ) / D1.eval (t : ℂ)).re := by
    filter_upwards [hcont.eventually_ne (by simpa using hz)] with t ht
    rw [(hasDerivAt_evalRatFunc (z := (t : ℂ)) ht).real_of_complex.deriv]
    simp [N1, D1]
  rw [hnear.deriv_eq]
  have hD1_0 : D1.eval ((0 : ℝ) : ℂ) ≠ 0 := by simp [D1, pow_ne_zero 2 hz]
  have hc2 : HasDerivAt (fun z : ℂ ↦ N1.eval z / D1.eval z)
      ((N1.derivative.eval ((0 : ℝ) : ℂ) * D1.eval ((0 : ℝ) : ℂ) -
          N1.eval ((0 : ℝ) : ℂ) * D1.derivative.eval ((0 : ℝ) : ℂ)) /
        D1.eval ((0 : ℝ) : ℂ) ^ 2) ((0 : ℝ) : ℂ) :=
    (N1.hasDerivAt ((0 : ℝ) : ℂ)).div (D1.hasDerivAt ((0 : ℝ) : ℂ)) hD1_0
  rw [hc2.real_of_complex.deriv]
  have hceq : (N1.derivative.eval 0 * D1.eval 0 - N1.eval 0 * D1.derivative.eval 0) /
      D1.eval 0 ^ 2 = 2 * ratCoeff F 2 := by
    rw [← iteratedDeriv_two_evalRatFunc_zero_eq_ratCoeff hz,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hcontC : ContinuousAt (fun z ↦ F.denom.eval z) 0 := Polynomial.continuousAt _
    have hnearC : deriv (evalRatFunc F) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ N1.eval z / D1.eval z := by
      filter_upwards [hcontC.eventually_ne hz] with z hdz
      rw [(hasDerivAt_evalRatFunc hdz).deriv]; simp [N1, D1]
    have hdC : HasDerivAt (fun z : ℂ ↦ N1.eval z / D1.eval z)
        ((N1.derivative.eval 0 * D1.eval 0 - N1.eval 0 * D1.derivative.eval 0) /
          D1.eval 0 ^ 2) 0 :=
      (N1.hasDerivAt 0).div (D1.hasDerivAt 0) (by simpa using hD1_0)
    rw [hnearC.deriv_eq, hdC.deriv]
  simpa [Complex.ofReal_zero] using congrArg Complex.re hceq

private theorem ratCoeff_zero_step {A B : RatFunc ℂ} {c : ℂ}
    (hA : A.denom.eval 0 ≠ 0) (hB : B.denom.eval 0 ≠ 0) :
    let F := RatFunc.C c * RatFunc.X * A + B
    F.denom.eval 0 ≠ 0 ∧ ratCoeff F 0 = ratCoeff B 0 ∧
      ratCoeff F 1 = c * ratCoeff A 0 + ratCoeff B 1 ∧
      ratCoeff F 2 = c * ratCoeff A 1 + ratCoeff B 2 := by
  intro F
  set P : ℂ[X] := Polynomial.C c * Polynomial.X * A.num * B.denom + A.denom * B.num
  set Q : ℂ[X] := A.denom * B.denom
  have hF : F = algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q := by
    have hAd := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero A)
    have hBd := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero B)
    dsimp [F, P, Q]
    conv_lhs => rw [← RatFunc.num_div_denom A, ← RatFunc.num_div_denom B]
    simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    field_simp
  have hQ0 : Q.coeff 0 ≠ 0 := by
    rw [coeff_mul_zero]
    exact mul_ne_zero ((coeff_zero_eq_eval_zero A.denom).symm ▸ hA)
      ((coeff_zero_eq_eval_zero B.denom).symm ▸ hB)
  obtain ⟨ha0, ha1, _⟩ := ratCoeff_to_poly hA
  obtain ⟨hb0, hb1, hb2⟩ := ratCoeff_to_poly hB
  have hX2 : (Polynomial.X : ℂ[X]).coeff 2 = 0 := by rw [Polynomial.coeff_X]; simp
  refine ratCoeff_spec hF hQ0 ?_ ?_ ?_
  · simp only [P, Q, Polynomial.coeff_add, coeff_mul_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero]; rw [hb0]; ring
  · simp only [P, Q, Polynomial.coeff_add, coeff_mul_one, coeff_mul_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero, Polynomial.coeff_X_one]; rw [ha0, hb0, hb1]; ring
  · simp only [P, Q, Polynomial.coeff_add, coeff_mul_two, coeff_mul_one, coeff_mul_zero,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, Polynomial.coeff_X_one, hX2]
    rw [ha0, ha1, hb0, hb1, hb2]; ring

private theorem ratCoeff_pos_step {U V W : RatFunc ℂ} {a b c : ℂ}
    (hU : U.denom.eval 0 ≠ 0) (hV : V.denom.eval 0 ≠ 0) (hW : W.denom.eval 0 ≠ 0) :
    let F := (1 - RatFunc.C a * RatFunc.X)⁻¹ *
      (RatFunc.C b * U + RatFunc.C c * RatFunc.X * V + W)
    let c₀ := b * ratCoeff U 0 + ratCoeff W 0
    let c₁ := a * c₀ + b * ratCoeff U 1 + c * ratCoeff V 0 + ratCoeff W 1
    F.denom.eval 0 ≠ 0 ∧ ratCoeff F 0 = c₀ ∧ ratCoeff F 1 = c₁ := by
  intro F c₀ c₁
  set P : ℂ[X] := Polynomial.C b * U.num * V.denom * W.denom +
    Polynomial.C c * Polynomial.X * U.denom * V.num * W.denom + U.denom * V.denom * W.num
  set Q : ℂ[X] := (1 - Polynomial.C a * Polynomial.X) * U.denom * V.denom * W.denom
  have hF : F = algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q := by
    have hUd := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero U)
    have hVd := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero V)
    have hWd := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero W)
    have hlin : (1 : RatFunc ℂ) - RatFunc.C a * RatFunc.X ≠ 0 := by
      rw [show (1 : RatFunc ℂ) - RatFunc.C a * RatFunc.X =
        algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.C a * Polynomial.X) by simp]
      exact RatFunc.algebraMap_ne_zero fun h ↦ by
        have := congrArg (Polynomial.eval 0) h; simp at this
    dsimp [F, P, Q]
    conv_lhs => rw [← RatFunc.num_div_denom U, ← RatFunc.num_div_denom V, ← RatFunc.num_div_denom W]
    simp only [map_add, map_sub, map_one, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    field_simp
  have hQ0 : Q.coeff 0 ≠ 0 := by
    simp only [Q, coeff_mul_zero, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, sub_zero, one_mul]
    exact mul_ne_zero
      (mul_ne_zero ((coeff_zero_eq_eval_zero U.denom).symm ▸ hU)
        ((coeff_zero_eq_eval_zero V.denom).symm ▸ hV))
      ((coeff_zero_eq_eval_zero W.denom).symm ▸ hW)
  obtain ⟨hu0, hu1, _⟩ := ratCoeff_to_poly hU
  obtain ⟨hv0, _, _⟩ := ratCoeff_to_poly hV
  obtain ⟨hw0, hw1, _⟩ := ratCoeff_to_poly hW
  set c₂ : ℂ := (P.coeff 2 - c₀ * Q.coeff 2 - c₁ * Q.coeff 1) / Q.coeff 0
  have hspec := ratCoeff_spec (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) hF hQ0 ?_ ?_ ?_
  · exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
  · simp only [P, Q, c₀, Polynomial.coeff_add, Polynomial.coeff_sub, coeff_mul_zero,
      AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero]
    rw [hu0, hw0]; ring
  · simp only [P, Q, c₀, c₁, Polynomial.coeff_add, Polynomial.coeff_sub, coeff_mul_one,
      coeff_mul_zero, AddMonoidAlgebra.coeff_one_zero,
      show (1 : ℂ[X]).coeff 1 = 0 from Polynomial.coeff_one.trans (by simp),
      Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, Polynomial.coeff_X_one]
    rw [hu0, hu1, hv0, hw0, hw1]; ring
  · dsimp [c₂]; rw [div_mul_cancel₀ _ hQ0]; ring


private theorem evalRatFunc_ghostRat_one_at_zero_complex {k m : ℕ} (hkm : k ≤ m) (n : ℂ) :
    evalRatFunc (ghostRat k (m : ℂ) n 1) 0 =
      ∑ r ∈ Finset.range k, (1 : ℂ) / ((m - r : ℕ) : ℂ) := by
  induction k generalizing n with
  | zero => simp [ghostRat_of_gt]
  | succ k ih =>
      have hstep := ghostRat_pos_right (k := k + 1) (d := 1) (by omega) le_rfl (by omega) (m : ℂ) n
      simp only [Nat.add_sub_cancel, Nat.sub_self] at hstep
      have hc := ratCoeff_pos_step
        (a := ((1 : ℕ) : ℂ) / (((m : ℂ) - ((k + 1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) * n))
        (b := 1 / ((m : ℂ) - ((k + 1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)))
        (c := ((2 : ℕ) : ℂ) / n)
        (denom_eval_zero_ghostRat k (m : ℂ) (n - 1) 0)
        (denom_eval_zero_ghostRat (k + 1) (m : ℂ) n 2)
        (denom_eval_zero_ghostRat k (m : ℂ) (n - 1) 1)
      rw [← ratCoeff_zero_eq_eval, hstep, hc.2.1, ratCoeff_zero_eq_eval, ratCoeff_zero_eq_eval,
        evalRatFunc_ghostRat_zero_at_zero, ih (by omega) (n - 1),
        Finset.sum_range_succ, mul_one, add_comm]
      congr 2
      rw [Nat.cast_sub (by omega : k ≤ m)]; push_cast; ring

/-- Zeroth moment of the single-ghost-edge generating function at $t = 0$:
$F_{k,m,n}^{(1)}(0) = \sum_{r=0}^{k-1} \frac{1}{m - r}$ for $k \le m$. -/
theorem evalRatFunc_ghostRat_one_at_zero {k m n : ℕ} (hkm : k ≤ m) :
    evalRatFunc (ghostRat k (m : ℂ) (n : ℂ) 1) 0 =
      ∑ r ∈ Finset.range k, (1 : ℂ) / ((m - r : ℕ) : ℂ) :=
  evalRatFunc_ghostRat_one_at_zero_complex hkm (n : ℂ)

private theorem evalRatFunc_ghostRat_two_at_zero_complex {k m : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m)
    (n : ℂ) :
    evalRatFunc (ghostRat k (m : ℂ) n 2) 0 =
      ∑ r₁ ∈ Finset.range (k - 1), ∑ r₂ ∈ Finset.Icc r₁ (k - 2),
        (1 : ℂ) / (((m - r₁ : ℕ) : ℂ) * ((m - r₂ : ℕ) : ℂ)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk2
  induction k' generalizing n with
  | zero =>
      change evalRatFunc (ghostRat 2 (m : ℂ) n 2) 0 =
        ∑ r₁ ∈ Finset.range 1, ∑ r₂ ∈ Finset.Icc r₁ 0,
          (1 : ℂ) / (((m - r₁ : ℕ) : ℂ) * ((m - r₂ : ℕ) : ℂ))
      have hstep := ghostRat_pos_right (k := 2) (d := 2) (by omega) (by omega) le_rfl (m : ℂ) n
      have hc := ratCoeff_pos_step
        (a := ((2 : ℕ) : ℂ) / (((m : ℂ) - ((2 : ℕ) : ℂ) + ((2 : ℕ) : ℂ)) * n))
        (b := 1 / ((m : ℂ) - ((2 : ℕ) : ℂ) + ((2 : ℕ) : ℂ)))
        (c := ((3 : ℕ) : ℂ) / n)
        (denom_eval_zero_ghostRat 1 (m : ℂ) (n - 1) 1)
        (denom_eval_zero_ghostRat 2 (m : ℂ) n 3)
        (denom_eval_zero_ghostRat 1 (m : ℂ) (n - 1) 2)
      rw [← ratCoeff_zero_eq_eval, hstep, show (2 - 1 : ℕ) = 1 from rfl, hc.2.1,
        ratCoeff_zero_eq_eval, ratCoeff_zero_eq_eval,
        evalRatFunc_ghostRat_one_at_zero_complex (by omega) (n - 1),
        ghostRat_of_gt 1 (m : ℂ) (n - 1) (by omega : 1 < 2)]
      simp only [evalRatFunc_zero, add_zero, Finset.range_one, Finset.sum_singleton,
        Nat.sub_zero, Finset.Icc_self]
      ring
  | succ k' ih =>
      set k := 2 + k'
      have h2eq : 2 + (k' + 1) = k + 1 := by omega
      rw [h2eq]
      have hstep := ghostRat_pos_right (k := k + 1) (d := 2) (by omega) (by omega) (by omega)
        (m : ℂ) n
      simp only [Nat.add_sub_cancel] at hstep
      have hc := ratCoeff_pos_step
        (a := ((2 : ℕ) : ℂ) / (((m : ℂ) - ((k + 1 : ℕ) : ℂ) + ((2 : ℕ) : ℂ)) * n))
        (b := 1 / ((m : ℂ) - ((k + 1 : ℕ) : ℂ) + ((2 : ℕ) : ℂ)))
        (c := ((3 : ℕ) : ℂ) / n)
        (denom_eval_zero_ghostRat k (m : ℂ) (n - 1) 1)
        (denom_eval_zero_ghostRat (k + 1) (m : ℂ) n 3)
        (denom_eval_zero_ghostRat k (m : ℂ) (n - 1) 2)
      rw [← ratCoeff_zero_eq_eval, hstep, show (2 - 1 : ℕ) = 1 from rfl, hc.2.1,
        ratCoeff_zero_eq_eval, ratCoeff_zero_eq_eval,
        evalRatFunc_ghostRat_one_at_zero_complex (by omega) (n - 1),
        ih (n - 1) (by omega) (by omega)]
      have hm_eq : (m : ℂ) - ((k + 1 : ℕ) : ℂ) + ((2 : ℕ) : ℂ) = ((m - (k - 1) : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega : k - 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
      have hk_sub3 : k - 2 + 1 = k - 1 := by omega
      have hsum_top : ∑ r₁ ∈ Finset.range k,
          ∑ r₂ ∈ Finset.Icc r₁ (k - 1), (1 : ℂ) / (((m - r₁ : ℕ) : ℂ) * ((m - r₂ : ℕ) : ℂ)) =
        (∑ r₁ ∈ Finset.range (k - 1),
            ∑ r₂ ∈ Finset.Icc r₁ (k - 1), (1 : ℂ) / (((m - r₁ : ℕ) : ℂ) * ((m - r₂ : ℕ) : ℂ))) +
          (1 : ℂ) / (((m - (k - 1) : ℕ) : ℂ) * ((m - (k - 1) : ℕ) : ℂ)) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [show (k - 1) + 1 - 1 = k - 1 by omega, Finset.sum_range_succ, Finset.Icc_self,
          Finset.sum_singleton]
      have hsum_r : ∑ r ∈ Finset.range k, (1 : ℂ) / ((m - r : ℕ) : ℂ) =
          (∑ r ∈ Finset.range (k - 1), (1 : ℂ) / ((m - r : ℕ) : ℂ)) +
            (1 : ℂ) / ((m - (k - 1) : ℕ) : ℂ) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        exact Finset.sum_range_succ _ (k - 1)
      rw [show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega, hm_eq, hsum_top]
      have hsplit : ∀ r₁ ∈ Finset.range (k - 1),
          ∑ r₂ ∈ Finset.Icc r₁ (k - 1),
              (1 : ℂ) / (((m - r₁ : ℕ) : ℂ) * ((m - r₂ : ℕ) : ℂ)) =
            (∑ r₂ ∈ Finset.Icc r₁ (k - 2),
                (1 : ℂ) / (((m - r₁ : ℕ) : ℂ) * ((m - r₂ : ℕ) : ℂ))) +
              (1 : ℂ) / (((m - r₁ : ℕ) : ℂ) * ((m - (k - 1) : ℕ) : ℂ)) := fun r₁ hr₁ ↦ by
        rw [Finset.mem_range] at hr₁
        rw [← hk_sub3, Finset.sum_Icc_succ_top (by omega : r₁ ≤ k - 2 + 1), hk_sub3]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hsum_r, mul_add, Finset.mul_sum]
      have hmul_sum :
          ∑ x ∈ Finset.range (k - 1),
              (1 : ℂ) / ((m - (k - 1) : ℕ) : ℂ) * (1 / ((m - x : ℕ) : ℂ)) =
            ∑ x ∈ Finset.range (k - 1),
              (1 : ℂ) / (((m - x : ℕ) : ℂ) * ((m - (k - 1) : ℕ) : ℂ)) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul_sum]; ring

/-- Zeroth moment of the two-ghost-edge generating function at $t = 0$:
$F_{k,m,n}^{(2)}(0) = \sum_{0 \le r_1 \le r_2 \le k - 2} \frac{1}{(m - r_1)(m - r_2)}$ for
$2 \le k \le m$. -/
theorem evalRatFunc_ghostRat_two_at_zero {k m n : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    evalRatFunc (ghostRat k (m : ℂ) (n : ℂ) 2) 0 =
      ∑ r₁ ∈ Finset.range (k - 1), ∑ r₂ ∈ Finset.Icc r₁ (k - 2),
        (1 : ℂ) / (((m - r₁ : ℕ) : ℂ) * ((m - r₂ : ℕ) : ℂ)) :=
  evalRatFunc_ghostRat_two_at_zero_complex hk2 hkm (n : ℂ)

/-- Algebraic Coppersmith–Sorkin mean identity at $t = 0$:
$\frac{d}{dt} F_{k,m,n}(0) = \sum_{i+j < k} \frac{1}{(m - i)(n - j)}$ for $k \le m$ and
$k \le n$. -/
theorem deriv_evalRatFunc_mgfRat_zero {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    deriv (evalRatFunc (mgfRat k m n)) 0 =
      ∑ p ∈ (Finset.range k ×ˢ Finset.range k).filter (fun p ↦ p.1 + p.2 < k),
        (1 : ℂ) / (((m - p.1 : ℕ) : ℂ) * ((n - p.2 : ℕ) : ℂ)) := by
  have hden : (mgfRat k m n).denom.eval 0 ≠ 0 := by
    rw [mgfRat_def]; exact denom_eval_zero_ghostRat k (m : ℂ) (n : ℂ) 0
  rw [deriv_evalRatFunc_zero_eq_ratCoeff hden]
  induction k generalizing n with
  | zero => simp [mgfRat_def, ratCoeff]
  | succ k ih =>
      have hstep := ghostRat_zero_right (k := k + 1) (by omega) (m : ℂ) (n : ℂ)
      have hn1 : ((n : ℂ) - 1) = ((n - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      simp only [Nat.add_sub_cancel, hn1] at hstep
      have hc := ratCoeff_zero_step (c := 1 / (n : ℂ))
        (denom_eval_zero_ghostRat (k + 1) (m : ℂ) (n : ℂ) 1)
        (denom_eval_zero_ghostRat k (m : ℂ) ((n - 1 : ℕ) : ℂ) 0)
      rw [mgfRat_def, hstep, hc.2.2.1, ratCoeff_zero_eq_eval,
        evalRatFunc_ghostRat_one_at_zero hkm, ← mgfRat_def,
        ih (by omega) (by omega) (by rw [mgfRat_def]; exact denom_eval_zero_ghostRat _ _ _ _)]
      have hpart :
          ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p ↦ p.1 + p.2 < k + 1)) =
            ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
                (fun p ↦ p.2 = 0 ∧ p.1 + p.2 < k + 1)) ∪
              ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
                (fun p ↦ 1 ≤ p.2 ∧ p.1 + p.2 < k + 1)) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range]; omega
      have hdisj : Disjoint
          ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
            (fun p ↦ p.2 = 0 ∧ p.1 + p.2 < k + 1))
          ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
            (fun p ↦ 1 ≤ p.2 ∧ p.1 + p.2 < k + 1)) := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun r _ ↦ (r, 0)) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_range] at hr
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, trivial, by omega⟩
        · intro r₁ _ r₂ _ heq; exact (Prod.mk.inj heq).1
        · rintro ⟨p₁, p₂⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          exact ⟨p₁, Finset.mem_range.mpr hp.1.1, Prod.ext rfl hp.2.1.symm⟩
        · intro r _; simp only [Nat.sub_zero]; ring
      · refine Finset.sum_bij (fun p _ ↦ (p.1, p.2 + 1)) ?_ ?_ ?_ ?_
        · rintro ⟨p₁, p₂⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
        · rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ heq; simp only [Prod.mk.injEq] at heq; ext <;> omega
        · rintro ⟨q₁, q₂⟩ hq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
          refine ⟨(q₁, q₂ - 1), ?_, Prod.ext rfl (by dsimp; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · rintro ⟨p₁, p₂⟩ _; dsimp only; rw [show n - 1 - p₂ = n - (p₂ + 1) by omega]

/-- Diagonal reduction of the Coppersmith–Sorkin double sum to Parisi's harmonic-square sum:
$\sum_{i+j < n} \frac{1}{(n - i)(n - j)} = \sum_{i=1}^n \frac{1}{i^2}$. -/
theorem coppersmithSorkin_diag_eq_harmonic_sq (n : ℕ) :
    (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n),
        (1 : ℝ) / (((n - p.1 : ℕ) : ℝ) * ((n - p.2 : ℕ) : ℝ))) =
      ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2 := by
  have hreindex :
      (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n),
          (1 : ℝ) / (((n - p.1 : ℕ) : ℝ) * ((n - p.2 : ℕ) : ℝ))) =
        ∑ q ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun q ↦ n < q.1 + q.2),
          (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
    refine Finset.sum_bij (fun p _ ↦ (n - p.1, n - p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega
    · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      simp only [Prod.mk.injEq] at heq; ext <;> omega
    · rintro ⟨a, b⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      refine ⟨(n - a, n - b), ?_, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · rintro ⟨i, j⟩ _; rfl
  rw [hreindex]; clear hreindex
  induction n with
  | zero => simp
  | succ n ih =>
      set S_old := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun q ↦ n < q.1 + q.2)
      set S_new :=
        (Finset.Icc 1 (n + 1) ×ˢ Finset.Icc 1 (n + 1)).filter (fun q ↦ n + 1 < q.1 + q.2)
      set A_diag := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun q ↦ q.1 + q.2 = n + 1)
      set B_top := (Finset.Icc 1 n).image (fun a ↦ (a, n + 1))
      set B_right := (Finset.Icc 1 n).image (fun b ↦ (n + 1, b))
      have hS_old_split : S_old =
          ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun q ↦ n + 1 < q.1 + q.2)) ∪ A_diag := by
        ext q; simp only [S_old, A_diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc]; omega
      have hdisj_old : Disjoint
          ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun q ↦ n + 1 < q.1 + q.2)) A_diag := by
        rw [Finset.disjoint_filter]; intro q _ h1 h2; omega
      have hS_new_split : S_new =
          ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun q ↦ n + 1 < q.1 + q.2)) ∪
            insert (n + 1, n + 1) (B_top ∪ B_right) := by
        ext ⟨a, b⟩
        simp only [S_new, B_top, B_right, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hsum⟩
          rcases eq_or_lt_of_le ha2 with rfl | halt
          · rcases eq_or_lt_of_le hb2 with rfl | hblt
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr (Or.inr ⟨b, ⟨hb1, by omega⟩, rfl, rfl⟩))
          · rcases eq_or_lt_of_le hb2 with rfl | hblt
            · exact Or.inr (Or.inr (Or.inl ⟨a, ⟨ha1, by omega⟩, rfl, rfl⟩))
            · exact Or.inl ⟨⟨⟨ha1, by omega⟩, ⟨hb1, by omega⟩⟩, hsum⟩
        · rintro (⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hsum⟩ |
            (⟨rfl, rfl⟩ | (⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩ | ⟨y, ⟨hy1, hy2⟩, rfl, rfl⟩)))
          · exact ⟨⟨⟨ha1, by omega⟩, ⟨hb1, by omega⟩⟩, hsum⟩
          · exact ⟨⟨⟨by omega, le_rfl⟩, ⟨by omega, le_rfl⟩⟩, by omega⟩
          · exact ⟨⟨⟨hx1, by omega⟩, ⟨by omega, le_rfl⟩⟩, by omega⟩
          · exact ⟨⟨⟨by omega, le_rfl⟩, ⟨hy1, by omega⟩⟩, by omega⟩
      have hdisj_new1 : Disjoint
          ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun q ↦ n + 1 < q.1 + q.2))
          (insert (n + 1, n + 1) (B_top ∪ B_right)) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ hmem hmem2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
        simp only [B_top, B_right, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_Icc, Prod.mk.injEq] at hmem2
        rcases hmem2 with (⟨rfl, rfl⟩ | (⟨x, _, rfl, rfl⟩ | ⟨y, _, rfl, rfl⟩)) <;> omega
      have hdisj_top_right : Disjoint B_top B_right := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        simp only [B_top, B_right, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨x, hx, rfl, rfl⟩; rcases h2 with ⟨y, hy, heq1, _⟩; omega
      have hnot_mem : (n + 1, n + 1) ∉ B_top ∪ B_right := by
        simp only [B_top, B_right, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
          Prod.mk.injEq]
        rintro (⟨x, hx, heq, _⟩ | ⟨y, hy, _, heq⟩) <;> omega
      have hsum_top : ∑ q ∈ B_top, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) =
          ∑ a ∈ Finset.Icc 1 n, (1 : ℝ) / ((a : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
        Finset.sum_image fun _ _ _ _ hxy ↦ (Prod.mk.inj hxy).1
      have hsum_right : ∑ q ∈ B_right, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) =
          ∑ b ∈ Finset.Icc 1 n, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (b : ℝ)) :=
        Finset.sum_image fun _ _ _ _ hxy ↦ (Prod.mk.inj hxy).2
      have hsum_diag : ∑ q ∈ A_diag, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) =
          ∑ a ∈ Finset.Icc 1 n, (1 : ℝ) / ((a : ℝ) * ((n + 1 - a : ℕ) : ℝ)) := by
        refine (Finset.sum_bij (fun a _ ↦ (a, n + 1 - a)) ?_ ?_ ?_ ?_).symm
        · intro a ha; simp only [Finset.mem_Icc] at ha
          simp only [A_diag, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega
        · intro a₁ _ a₂ _ heq; exact (Prod.mk.inj heq).1
        · rintro ⟨a, b⟩ hq
          simp only [A_diag, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
          exact ⟨a, Finset.mem_Icc.mpr hq.1.1, Prod.ext rfl (by dsimp; omega)⟩
        · intros; rfl
      have hpf : ∑ a ∈ Finset.Icc 1 n, (1 : ℝ) / ((a : ℝ) * ((n + 1 - a : ℕ) : ℝ)) =
          (∑ a ∈ Finset.Icc 1 n, (1 : ℝ) / ((a : ℝ) * ((n + 1 : ℕ) : ℝ))) +
            ∑ b ∈ Finset.Icc 1 n, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (b : ℝ)) := by
        have hflip : ∑ b ∈ Finset.Icc 1 n, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (b : ℝ)) =
            ∑ a ∈ Finset.Icc 1 n, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 1 - a : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun b _ ↦ n + 1 - b) ?_ ?_ ?_ ?_
          · intro b hb; simp only [Finset.mem_Icc] at hb ⊢; omega
          · intro b₁ hb₁ b₂ hb₂ heq; simp only [Finset.mem_Icc] at hb₁ hb₂; omega
          · intro a ha; simp only [Finset.mem_Icc] at ha
            exact ⟨n + 1 - a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro b hb; simp only [Finset.mem_Icc] at hb
            rw [show n + 1 - (n + 1 - b) = b by omega]
        rw [hflip, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        simp only [Finset.mem_Icc] at ha
        have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
        have hna0 : ((n + 1 - a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n + 1 - a ≠ 0)
        have hn10 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
        have hadd : (a : ℝ) + ((n + 1 - a : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : a + (n + 1 - a) = n + 1)
        field_simp; linarith
      change ∑ q ∈ S_new, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) = _
      rw [hS_new_split, Finset.sum_union hdisj_new1, Finset.sum_insert hnot_mem,
        Finset.sum_union hdisj_top_right, hsum_top, hsum_right, ← hpf, ← hsum_diag,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ← ih]
      change _ = ∑ q ∈ S_old, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) + _
      rw [hS_old_split, Finset.sum_union hdisj_old]
      simp only [pow_two]; ring

/-- Algebraic first cumulant $\kappa_1 = \frac{d}{dt} \mathrm{Re}(F_{k,m,n}(t))\big|_{t=0}$ of
`mgfRat k m n`. -/
noncomputable def ratFirstCumulant (k m n : ℕ) : ℝ :=
  deriv (fun t : ℝ ↦ (evalRatFunc (mgfRat k m n) t).re) 0

/-- Algebraic second cumulant (variance) of `mgfRat k m n`, defined via first and second
derivatives at $0$. -/
noncomputable def ratSecondCumulant (k m n : ℕ) : ℝ :=
  iteratedDeriv 2 (fun t : ℝ ↦ (evalRatFunc (mgfRat k m n) t).re) 0 -
    (deriv (fun t : ℝ ↦ (evalRatFunc (mgfRat k m n) t).re) 0) ^ 2

/-- Algebraic third cumulant $\kappa_3 = \frac{d^3}{dt^3} \log \mathrm{Re}(F_{k,m,n}(t))\big|_{t=0}$
of `mgfRat k m n`. -/
noncomputable def ratThirdCumulant (k m n : ℕ) : ℝ :=
  iteratedDeriv 3 (fun t : ℝ ↦ Real.log (evalRatFunc (mgfRat k m n) t).re) 0

/-- Unfolding lemma for `ratFirstCumulant`. -/
theorem ratFirstCumulant_def (k m n : ℕ) :
    ratFirstCumulant k m n = deriv (fun t : ℝ ↦ (evalRatFunc (mgfRat k m n) t).re) 0 := by rfl

/-- Unfolding lemma for `ratSecondCumulant`. -/
theorem ratSecondCumulant_def (k m n : ℕ) :
    ratSecondCumulant k m n =
      iteratedDeriv 2 (fun t : ℝ ↦ (evalRatFunc (mgfRat k m n) t).re) 0 -
        (deriv (fun t : ℝ ↦ (evalRatFunc (mgfRat k m n) t).re) 0) ^ 2 := by rfl

/-- Unfolding lemma for `ratThirdCumulant`. -/
theorem ratThirdCumulant_def (k m n : ℕ) :
    ratThirdCumulant k m n =
      iteratedDeriv 3 (fun t : ℝ ↦ Real.log (evalRatFunc (mgfRat k m n) t).re) 0 := by rfl

private noncomputable def wtSeq (m n : ℕ) (k : ℕ) : ℂ :=
  ratCoeff (ghostRat k (m : ℂ) (n : ℂ) 1) 1 -
    ratCoeff (ghostRat k (m : ℂ) (n : ℂ) 1) 0 * ratCoeff (ghostRat k (m : ℂ) (n : ℂ) 0) 1

private theorem harmonic_combo_eq {m l : ℕ} (hl1 : 1 ≤ l) (hlm : l ≤ m) :
    ratCoeff (ghostRat l (m : ℂ) (0 : ℂ) 1) 0 / ((m - (l - 1) : ℕ) : ℂ) +
        2 * ratCoeff (ghostRat l (m : ℂ) (0 : ℂ) 2) 0 -
        ratCoeff (ghostRat l (m : ℂ) (0 : ℂ) 1) 0 ^ 2 =
      ∑ r ∈ Finset.range (l - 1),
        ((1 : ℂ) / ((m - r : ℕ) : ℂ) ^ 2 -
          1 / (((m - r : ℕ) : ℂ) * ((m - (l - 1) : ℕ) : ℂ))) := by
  rcases eq_or_lt_of_le hl1 with rfl | hlt
  · rw [ratCoeff_zero_eq_eval, ratCoeff_zero_eq_eval,
      evalRatFunc_ghostRat_one_at_zero_complex hlm 0, ghostRat_of_gt 1 (m : ℂ) 0 (by omega : 1 < 2)]
    simp only [Nat.sub_self, Nat.sub_zero, Finset.range_one, Finset.sum_singleton,
      evalRatFunc_zero, mul_zero, add_zero, Finset.range_zero, Finset.sum_empty]
    ring
  · have hl2 : 2 ≤ l := by omega
    rw [ratCoeff_zero_eq_eval, ratCoeff_zero_eq_eval,
      evalRatFunc_ghostRat_one_at_zero_complex hlm 0,
      evalRatFunc_ghostRat_two_at_zero_complex hl2 hlm 0]
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    induction l' with
    | zero =>
        simp only [Finset.range_one, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, zero_add, Nat.sub_zero, Finset.sum_singleton, Finset.Icc_self]
        ring
    | succ l' ihl =>
        have hstep1 : ∑ r ∈ Finset.range (l' + 1 + 2), (1 : ℂ) / ((m - r : ℕ) : ℂ) =
            (∑ r ∈ Finset.range (l' + 2), (1 : ℂ) / ((m - r : ℕ) : ℂ)) +
              (1 : ℂ) / ((m - (l' + 2) : ℕ) : ℂ) := Finset.sum_range_succ _ (l' + 2)
        have hstep2 :
            ∑ r₁ ∈ Finset.range (l' + 1 + 1), ∑ r₂ ∈ Finset.Icc r₁ (l' + 1),
                (1 : ℂ) / (((m - r₁ : ℕ) : ℂ) * ((m - r₂ : ℕ) : ℂ)) =
              (∑ r₁ ∈ Finset.range (l' + 1), ∑ r₂ ∈ Finset.Icc r₁ l',
                  (1 : ℂ) / (((m - r₁ : ℕ) : ℂ) * ((m - r₂ : ℕ) : ℂ))) +
                (∑ r₁ ∈ Finset.range (l' + 1),
                  (1 : ℂ) / (((m - r₁ : ℕ) : ℂ) * ((m - (l' + 1) : ℕ) : ℂ))) +
                (1 : ℂ) / (((m - (l' + 1) : ℕ) : ℂ) * ((m - (l' + 1) : ℕ) : ℂ)) := by
          rw [Finset.sum_range_succ, Finset.Icc_self, Finset.sum_singleton]
          congr 1; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
          rw [Finset.mem_range] at hr₁
          exact Finset.sum_Icc_succ_top (by omega : r₁ ≤ l' + 1) _
        have hprev := ihl (by omega) (by omega) (by omega) (by omega)
        rw [show l' + 2 - 1 = l' + 1 by omega] at hprev
        rw [show l' + 1 + 2 - 1 = l' + 2 by omega, hstep1,
          show l' + 2 = l' + 1 + 1 from rfl, hstep2]
        set S1 := ∑ r ∈ Finset.range (l' + 1), (1 : ℂ) / ((m - r : ℕ) : ℂ)
        have hS1_succ : ∑ r ∈ Finset.range (l' + 2), (1 : ℂ) / ((m - r : ℕ) : ℂ) =
            S1 + (1 : ℂ) / ((m - (l' + 1) : ℕ) : ℂ) := Finset.sum_range_succ _ (l' + 1)
        have hS1_mul : ∀ c : ℂ,
            ∑ r ∈ Finset.range (l' + 1), (1 : ℂ) / (((m - r : ℕ) : ℂ) * c) = S1 * (1 / c) :=
          fun c ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hS1_succ] at hprev ⊢
        rw [hS1_mul (((m - (l' + 1) : ℕ) : ℂ)), Finset.sum_range_succ (n := l' + 1)]
        have hdiff_sum :
            (∑ x ∈ Finset.range (l' + 1),
                ((1 : ℂ) / ((m - x : ℕ) : ℂ) ^ 2 -
                  1 / (((m - x : ℕ) : ℂ) * ((m - (l' + 2) : ℕ) : ℂ)))) =
              (∑ x ∈ Finset.range (l' + 1),
                  ((1 : ℂ) / ((m - x : ℕ) : ℂ) ^ 2 -
                    1 / (((m - x : ℕ) : ℂ) * ((m - (l' + 1) : ℕ) : ℂ)))) +
                S1 * (1 / ((m - (l' + 1) : ℕ) : ℂ) - 1 / ((m - (l' + 2) : ℕ) : ℂ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hS1_mul, hS1_mul]; ring
        rw [hdiff_sum, ← hprev]; ring

private theorem wtSeq_eq {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    wtSeq m n k =
      ∑ l ∈ Finset.Icc 1 k, (1 / ((n - k + l : ℕ) : ℂ)) *
        ∑ r ∈ Finset.range (l - 1),
          ((1 : ℂ) / ((m - r : ℕ) : ℂ) ^ 2 -
            1 / (((m - r : ℕ) : ℂ) * ((m - (l - 1) : ℕ) : ℂ))) := by
  induction k generalizing n with
  | zero => simp [wtSeq, ghostRat_of_gt, ratCoeff]
  | succ k ih =>
      have hn1 : ((n : ℂ) - 1) = ((n - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      have hm_eq : (m : ℂ) - ((k + 1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ) = ((m - k : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega : k ≤ m)]; push_cast; ring
      have h0_rec := ghostRat_zero_right (k := k + 1) (by omega) (m : ℂ) (n : ℂ)
      have h1_rec := ghostRat_pos_right (k := k + 1) (d := 1) (by omega) le_rfl (by omega)
        (m : ℂ) (n : ℂ)
      simp only [Nat.add_sub_cancel, Nat.sub_self, hn1, hm_eq] at h0_rec h1_rec
      have hc0 := ratCoeff_zero_step (c := 1 / (n : ℂ))
        (denom_eval_zero_ghostRat (k + 1) (m : ℂ) (n : ℂ) 1)
        (denom_eval_zero_ghostRat k (m : ℂ) ((n - 1 : ℕ) : ℂ) 0)
      have hc1 := ratCoeff_pos_step
        (a := ((1 : ℕ) : ℂ) / (((m - k : ℕ) : ℂ) * (n : ℂ)))
        (b := 1 / ((m - k : ℕ) : ℂ))
        (c := ((1 + 1 : ℕ) : ℂ) / (n : ℂ))
        (denom_eval_zero_ghostRat k (m : ℂ) ((n - 1 : ℕ) : ℂ) 0)
        (denom_eval_zero_ghostRat (k + 1) (m : ℂ) (n : ℂ) 2)
        (denom_eval_zero_ghostRat k (m : ℂ) ((n - 1 : ℕ) : ℂ) 1)
      have hc0_1 : ratCoeff (ghostRat (k + 1) (m : ℂ) (n : ℂ) 0) 1 =
          (1 / (n : ℂ)) * ratCoeff (ghostRat (k + 1) (m : ℂ) (n : ℂ) 1) 0 +
            ratCoeff (ghostRat k (m : ℂ) ((n - 1 : ℕ) : ℂ) 0) 1 := by
        rw [h0_rec]; exact hc0.2.2.1
      have hc1_0 : ratCoeff (ghostRat (k + 1) (m : ℂ) (n : ℂ) 1) 0 =
          (1 / ((m - k : ℕ) : ℂ)) * ratCoeff (ghostRat k (m : ℂ) ((n - 1 : ℕ) : ℂ) 0) 0 +
            ratCoeff (ghostRat k (m : ℂ) ((n - 1 : ℕ) : ℂ) 1) 0 := by
        rw [h1_rec]; exact hc1.2.1
      have hc1_1 : ratCoeff (ghostRat (k + 1) (m : ℂ) (n : ℂ) 1) 1 =
          (1 / (((m - k : ℕ) : ℂ) * (n : ℂ))) *
              ratCoeff (ghostRat (k + 1) (m : ℂ) (n : ℂ) 1) 0 +
            (1 / ((m - k : ℕ) : ℂ)) * ratCoeff (ghostRat k (m : ℂ) ((n - 1 : ℕ) : ℂ) 0) 1 +
            (2 / (n : ℂ)) * ratCoeff (ghostRat (k + 1) (m : ℂ) (n : ℂ) 2) 0 +
            ratCoeff (ghostRat k (m : ℂ) ((n - 1 : ℕ) : ℂ) 1) 1 := by
        have hstep11 : ratCoeff (ghostRat (k + 1) (m : ℂ) (n : ℂ) 1) 1 = _ :=
          h1_rec ▸ hc1.2.2
        rw [hstep11, ← hc1_0]; push_cast; ring
      have h_u0 : ratCoeff (ghostRat k (m : ℂ) ((n - 1 : ℕ) : ℂ) 0) 0 = 1 := by
        rw [ratCoeff_zero_eq_eval, evalRatFunc_ghostRat_zero_at_zero]
      have hdiff : wtSeq m n (k + 1) - wtSeq m (n - 1) k =
          (1 / (n : ℂ)) *
            (ratCoeff (ghostRat (k + 1) (m : ℂ) (n : ℂ) 1) 0 / ((m - k : ℕ) : ℂ) +
              2 * ratCoeff (ghostRat (k + 1) (m : ℂ) (n : ℂ) 2) 0 -
              ratCoeff (ghostRat (k + 1) (m : ℂ) (n : ℂ) 1) 0 ^ 2) := by
        dsimp [wtSeq]; rw [hc0_1, hc1_1, hc1_0, h_u0]; ring
      have hindep1 : ratCoeff (ghostRat (k + 1) (m : ℂ) (n : ℂ) 1) 0 =
          ratCoeff (ghostRat (k + 1) (m : ℂ) 0 1) 0 := by
        rw [ratCoeff_zero_eq_eval, ratCoeff_zero_eq_eval]
        exact evalRatFunc_ghostRat_zero_indep_n (k + 1) (m : ℂ) (n : ℂ) 0 1
      have hindep2 : ratCoeff (ghostRat (k + 1) (m : ℂ) (n : ℂ) 2) 0 =
          ratCoeff (ghostRat (k + 1) (m : ℂ) 0 2) 0 := by
        rw [ratCoeff_zero_eq_eval, ratCoeff_zero_eq_eval]
        exact evalRatFunc_ghostRat_zero_indep_n (k + 1) (m : ℂ) (n : ℂ) 0 2
      have hcombo := harmonic_combo_eq (m := m) (l := k + 1) (by omega) hkm
      simp only [Nat.add_sub_cancel] at hcombo
      rw [hindep1, hindep2, hcombo] at hdiff
      have hprev := ih (n := n - 1) (by omega) (by omega)
      have hprev_eq :
          (∑ l ∈ Finset.Icc 1 k, (1 / ((n - 1 - k + l : ℕ) : ℂ)) *
              ∑ r ∈ Finset.range (l - 1),
                ((1 : ℂ) / ((m - r : ℕ) : ℂ) ^ 2 -
                  1 / (((m - r : ℕ) : ℂ) * ((m - (l - 1) : ℕ) : ℂ)))) =
            ∑ l ∈ Finset.Icc 1 k, (1 / ((n - (k + 1) + l : ℕ) : ℂ)) *
              ∑ r ∈ Finset.range (l - 1),
                ((1 : ℂ) / ((m - r : ℕ) : ℂ) ^ 2 -
                  1 / (((m - r : ℕ) : ℂ) * ((m - (l - 1) : ℕ) : ℂ))) :=
        Finset.sum_congr rfl fun l _ ↦ by rw [show n - 1 - k + l = n - (k + 1) + l by omega]
      rw [hprev_eq] at hprev
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.add_sub_cancel,
        show n - (k + 1) + (k + 1) = n by omega, ← hprev]
      linear_combination hdiff

private theorem complex_second_cumulant_eq {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    2 * ratCoeff (mgfRat k m n) 2 - (ratCoeff (mgfRat k m n) 1) ^ 2 =
      ∑ i ∈ Finset.Icc 1 k,
        (((∑ r ∈ Finset.range i, (1 : ℂ) / ((m - r : ℕ) : ℂ)) ^ 2) /
            ((n - k + i : ℕ) : ℂ) ^ 2 +
          (2 / ((n - k + i : ℕ) : ℂ)) *
            ∑ l ∈ Finset.Icc 1 i, (1 / ((n - k + l : ℕ) : ℂ)) *
              ∑ r ∈ Finset.range (l - 1),
                ((1 : ℂ) / ((m - r : ℕ) : ℂ) ^ 2 -
                  1 / (((m - r : ℕ) : ℂ) * ((m - (l - 1) : ℕ) : ℂ)))) := by
  induction k generalizing n with
  | zero => simp [mgfRat_def, ratCoeff]
  | succ k ih =>
      have hn1 : ((n : ℂ) - 1) = ((n - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      have h0_rec := ghostRat_zero_right (k := k + 1) (by omega) (m : ℂ) (n : ℂ)
      simp only [Nat.add_sub_cancel, hn1] at h0_rec
      have hc0 := ratCoeff_zero_step (c := 1 / (n : ℂ))
        (denom_eval_zero_ghostRat (k + 1) (m : ℂ) (n : ℂ) 1)
        (denom_eval_zero_ghostRat k (m : ℂ) ((n - 1 : ℕ) : ℂ) 0)
      have hc0_1 : ratCoeff (mgfRat (k + 1) m n) 1 =
          (1 / (n : ℂ)) * ratCoeff (ghostRat (k + 1) (m : ℂ) (n : ℂ) 1) 0 +
            ratCoeff (mgfRat k m (n - 1)) 1 := by
        rw [mgfRat_def, mgfRat_def, h0_rec]; exact hc0.2.2.1
      have hc0_2 : ratCoeff (mgfRat (k + 1) m n) 2 =
          (1 / (n : ℂ)) * ratCoeff (ghostRat (k + 1) (m : ℂ) (n : ℂ) 1) 1 +
            ratCoeff (mgfRat k m (n - 1)) 2 := by
        rw [mgfRat_def, mgfRat_def, h0_rec]; exact hc0.2.2.2
      have hdiff :
          (2 * ratCoeff (mgfRat (k + 1) m n) 2 - (ratCoeff (mgfRat (k + 1) m n) 1) ^ 2) -
            (2 * ratCoeff (mgfRat k m (n - 1)) 2 - (ratCoeff (mgfRat k m (n - 1)) 1) ^ 2) =
          (ratCoeff (ghostRat (k + 1) (m : ℂ) (n : ℂ) 1) 0) ^ 2 / (n : ℂ) ^ 2 +
            (2 / (n : ℂ)) * wtSeq m n (k + 1) := by
        dsimp [wtSeq]; rw [← mgfRat_def (k + 1) m n, hc0_1, hc0_2]; ring
      rw [wtSeq_eq hkm hkn, ratCoeff_zero_eq_eval, evalRatFunc_ghostRat_one_at_zero hkm] at hdiff
      have hprev := ih (n := n - 1) (by omega) (by omega)
      have hprev_eq :
          (∑ i ∈ Finset.Icc 1 k,
              (((∑ r ∈ Finset.range i, (1 : ℂ) / ((m - r : ℕ) : ℂ)) ^ 2) /
                  ((n - 1 - k + i : ℕ) : ℂ) ^ 2 +
                (2 / ((n - 1 - k + i : ℕ) : ℂ)) *
                  ∑ l ∈ Finset.Icc 1 i, (1 / ((n - 1 - k + l : ℕ) : ℂ)) *
                    ∑ r ∈ Finset.range (l - 1),
                      ((1 : ℂ) / ((m - r : ℕ) : ℂ) ^ 2 -
                        1 / (((m - r : ℕ) : ℂ) * ((m - (l - 1) : ℕ) : ℂ))))) =
            ∑ i ∈ Finset.Icc 1 k,
              (((∑ r ∈ Finset.range i, (1 : ℂ) / ((m - r : ℕ) : ℂ)) ^ 2) /
                  ((n - (k + 1) + i : ℕ) : ℂ) ^ 2 +
                (2 / ((n - (k + 1) + i : ℕ) : ℂ)) *
                  ∑ l ∈ Finset.Icc 1 i, (1 / ((n - (k + 1) + l : ℕ) : ℂ)) *
                    ∑ r ∈ Finset.range (l - 1),
                      ((1 : ℂ) / ((m - r : ℕ) : ℂ) ^ 2 -
                        1 / (((m - r : ℕ) : ℂ) * ((m - (l - 1) : ℕ) : ℂ)))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show n - 1 - k + i = n - (k + 1) + i by omega]
        congr 2; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [show n - 1 - k + l = n - (k + 1) + l by omega]
      rw [hprev_eq] at hprev
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
        show n - (k + 1) + (k + 1) = n by omega, ← hprev]
      linear_combination hdiff

/-- Exact finite-$n$ closed-form identity for the algebraic second cumulant
`ratSecondCumulant k m n` for all $k \le m$ and $k \le n$. -/
theorem ratSecondCumulant_eq {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    ratSecondCumulant k m n =
      ∑ i ∈ Finset.Icc 1 k,
        (((∑ r ∈ Finset.range i, (1 : ℝ) / ((m - r : ℕ) : ℝ)) ^ 2) /
            ((n - k + i : ℕ) : ℝ) ^ 2 +
          (2 / ((n - k + i : ℕ) : ℝ)) *
            ∑ l ∈ Finset.Icc 1 i, (1 / ((n - k + l : ℕ) : ℝ)) *
              ∑ r ∈ Finset.range (l - 1),
                (1 / ((m - r : ℕ) : ℝ) ^ 2 -
                  1 / (((m - r : ℕ) : ℝ) * ((m - (l - 1) : ℕ) : ℝ)))) := by
  have hden : (mgfRat k m n).denom.eval 0 ≠ 0 := by
    rw [mgfRat_def]; exact denom_eval_zero_ghostRat k (m : ℂ) (n : ℂ) 0
  obtain ⟨hd1, hd2⟩ := iteratedDeriv_two_real_evalRatFunc_zero hden
  rw [ratSecondCumulant_def, hd1, hd2]
  have hc1_im : (ratCoeff (mgfRat k m n) 1).im = 0 := by
    rw [← deriv_evalRatFunc_zero_eq_ratCoeff hden, deriv_evalRatFunc_mgfRat_zero hkm hkn]
    have hreal :
        (∑ p ∈ (Finset.range k ×ˢ Finset.range k).filter (fun p ↦ p.1 + p.2 < k),
            (1 : ℂ) / (((m - p.1 : ℕ) : ℂ) * ((n - p.2 : ℕ) : ℂ))) =
          ((∑ p ∈ (Finset.range k ×ˢ Finset.range k).filter (fun p ↦ p.1 + p.2 < k),
              (1 : ℝ) / (((m - p.1 : ℕ) : ℝ) * ((n - p.2 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, Complex.ofReal_im]
  have hre_sq : ((ratCoeff (mgfRat k m n) 1) ^ 2).re = ((ratCoeff (mgfRat k m n) 1).re) ^ 2 := by
    rw [pow_two, Complex.mul_re, hc1_im, mul_zero, sub_zero, pow_two]
  have hceq := congrArg Complex.re (complex_second_cumulant_eq hkm hkn)
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, hre_sq] at hceq
  rw [hceq]
  set RHS : ℝ :=
    ∑ i ∈ Finset.Icc 1 k,
      (((∑ r ∈ Finset.range i, (1 : ℝ) / ((m - r : ℕ) : ℝ)) ^ 2) /
          ((n - k + i : ℕ) : ℝ) ^ 2 +
        (2 / ((n - k + i : ℕ) : ℝ)) *
          ∑ l ∈ Finset.Icc 1 i, (1 / ((n - k + l : ℕ) : ℝ)) *
            ∑ r ∈ Finset.range (l - 1),
              (1 / ((m - r : ℕ) : ℝ) ^ 2 -
                1 / (((m - r : ℕ) : ℝ) * ((m - (l - 1) : ℕ) : ℝ))))
  suffices hcast :
      (∑ i ∈ Finset.Icc 1 k,
          (((∑ r ∈ Finset.range i, (1 : ℂ) / ((m - r : ℕ) : ℂ)) ^ 2) /
              ((n - k + i : ℕ) : ℂ) ^ 2 +
            (2 / ((n - k + i : ℕ) : ℂ)) *
              ∑ l ∈ Finset.Icc 1 i, (1 / ((n - k + l : ℕ) : ℂ)) *
                ∑ r ∈ Finset.range (l - 1),
                  ((1 : ℂ) / ((m - r : ℕ) : ℂ) ^ 2 -
                    1 / (((m - r : ℕ) : ℂ) * ((m - (l - 1) : ℕ) : ℂ))))) = (RHS : ℂ) by
    rw [hcast, Complex.ofReal_re]
  dsimp [RHS]; push_cast; rfl


/-- Exact Coppersmith–Sorkin closed-form identity for the algebraic first cumulant
`ratFirstCumulant k m n` for all $k \le m$ and $k \le n$. -/
theorem ratFirstCumulant_eq {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    ratFirstCumulant k m n =
      ∑ p ∈ (Finset.range k ×ˢ Finset.range k).filter (fun p ↦ p.1 + p.2 < k),
        (1 : ℝ) / (((m - p.1 : ℕ) : ℝ) * ((n - p.2 : ℕ) : ℝ)) := by
  have hden : (mgfRat k m n).denom.eval 0 ≠ 0 := by
    rw [mgfRat_def]; exact denom_eval_zero_ghostRat k (m : ℂ) (n : ℂ) 0
  rw [ratFirstCumulant_def, (iteratedDeriv_two_real_evalRatFunc_zero hden).1,
    ← deriv_evalRatFunc_zero_eq_ratCoeff hden, deriv_evalRatFunc_mgfRat_zero hkm hkn]
  set RHS : ℝ :=
    ∑ p ∈ (Finset.range k ×ˢ Finset.range k).filter (fun p ↦ p.1 + p.2 < k),
      (1 : ℝ) / (((m - p.1 : ℕ) : ℝ) * ((n - p.2 : ℕ) : ℝ))
  suffices hcast :
      (∑ p ∈ (Finset.range k ×ˢ Finset.range k).filter (fun p ↦ p.1 + p.2 < k),
        (1 : ℂ) / (((m - p.1 : ℕ) : ℂ) * ((n - p.2 : ℕ) : ℂ))) = (RHS : ℂ) by
    rw [hcast, Complex.ofReal_re]
  dsimp [RHS]; push_cast; rfl

end Papers.arxiv_2602_07563
