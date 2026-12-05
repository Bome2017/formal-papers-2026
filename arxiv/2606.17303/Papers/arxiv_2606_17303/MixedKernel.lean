module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runlong Yu, "Tail Criteria, No-Go Audits,
   and Apéry-Type Certificate Obstructions for the Irrationality of e+π", arXiv:2606.17303 (v1),
   https://arxiv.org/abs/2606.17303v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_17303.Certificate

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Mixed Integral Certificates and Rodrigues Polynomial Integrality

This module formalizes Sections 4 and 6.5 of Runlong Yu, *"Tail Criteria, No-Go Audits, and
Apéry-Type Certificate Obstructions for the Irrationality of $e+\pi$"* (`arXiv:2606.17303v1`):

- **Alternating derivative sum** (`alternatingDerivPoly`, `alternatingDerivEval`, `kernelCoeff`):
  for any polynomial $P$, $S_P(x) = \sum_{j \ge 0} (-1)^j P^{(j)}(x)$ satisfies
  $S_P + S_P' = P$ and $A(P) = S_P(1) \in \mathbb{Z}$ whenever $P \in \mathbb{Z}[X]$.
- **Mixed kernel identity and derivative corrections** (`integral_poly_mul_exp`,
  `mixedKernel`, `integral_mixedKernel`, `integral_mixedKernel_add_deriv`,
  `IsKernelCertificateFamily`, `irrational_exp_add_pi_of_isKernelCertificateFamily`):
  repeated integration by parts combined with $\int_0^1 \frac{dx}{1+x^2} = \frac{\pi}{4}$ gives
  $\int_0^1 K_P(x)\,dx = A(P)(e + \pi) - S_P(0) \in \mathbb{Z}(e + \pi) + \mathbb{Z}$ for every
  $P \in \mathbb{Z}[X]$.
- **Rodrigues-type polynomial families** (`dividedDeriv`, `dividedDeriv_monomial`,
  `map_dividedDeriv_eq_inv_factorial_smul_iterate_deriv`, `rodriguesPoly`,
  `map_rodriguesPoly_eq`): the divided derivative operator $\frac{1}{n!} \frac{d^n}{dx^n}$
  maps $x^m$ to $\binom{m}{n} x^{m-n}$ and preserves $\mathbb{Z}[X]$, ensuring that
  $P_n(x) = \frac{1}{n!} \frac{d^n}{dx^n}[x^n (1 - x)^n R(x)^n]$ has integer coefficients for any
  $R \in \mathbb{Z}[X]$.

## Main declarations

- `Papers.arxiv_2606_17303.alternatingDerivPoly`
- `Papers.arxiv_2606_17303.alternatingDerivEval`
- `Papers.arxiv_2606_17303.kernelCoeff`
- `Papers.arxiv_2606_17303.integral_poly_mul_exp`
- `Papers.arxiv_2606_17303.mixedKernel`
- `Papers.arxiv_2606_17303.integral_mixedKernel`
- `Papers.arxiv_2606_17303.integral_mixedKernel_add_deriv`
- `Papers.arxiv_2606_17303.IsKernelCertificateFamily`
- `Papers.arxiv_2606_17303.irrational_exp_add_pi_of_isKernelCertificateFamily`
- `Papers.arxiv_2606_17303.dividedDeriv`
- `Papers.arxiv_2606_17303.dividedDeriv_monomial`
- `Papers.arxiv_2606_17303.map_dividedDeriv_eq_inv_factorial_smul_iterate_deriv`
- `Papers.arxiv_2606_17303.rodriguesPoly`
- `Papers.arxiv_2606_17303.map_rodriguesPoly_eq`

## Source correspondence

- Section 4, Equation:
  `alternatingDerivPoly`, `alternatingDerivEval`, `kernelCoeff`
- Section 4, Lemma 4.1: `integral_poly_mul_exp`
- Section 4, Proposition 4.2:
  `mixedKernel`, `integral_mixedKernel`
- Section 4, Corollary 4.3:
  `integral_mixedKernel_add_deriv`
- Section 4, Definition 4.4:
  `IsKernelCertificateFamily`, `irrational_exp_add_pi_of_isKernelCertificateFamily`
- Section 6.5, Equation:
  `dividedDeriv`, `dividedDeriv_monomial`,
  `map_dividedDeriv_eq_inv_factorial_smul_iterate_deriv`, `rodriguesPoly`,
  `map_rodriguesPoly_eq`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_17303

section MixedIntegralIdentity

/-- The alternating derivative polynomial $S_P(X) = \sum_{j=0}^{\deg P} (-1)^j P^{(j)}(X)$ over
any ring `R`. -/
noncomputable def alternatingDerivPoly {R : Type*} [Ring R] (P : Polynomial R) : Polynomial R :=
  ∑ j ∈ Finset.range (P.natDegree + 1), (-1 : R) ^ j • (Polynomial.derivative^[j] P)

/-- Definitional equality for `alternatingDerivPoly`. -/
theorem alternatingDerivPoly_def {R : Type*} [Ring R] (P : Polynomial R) :
    alternatingDerivPoly P =
      ∑ j ∈ Finset.range (P.natDegree + 1), (-1 : R) ^ j • (Polynomial.derivative^[j] P) :=
  rfl

/-- Evaluation $S_P(x) = \sum_{j=0}^{\deg P} (-1)^j P^{(j)}(x)$ of the alternating derivative
polynomial at `x : R`. -/
noncomputable def alternatingDerivEval {R : Type*} [Ring R] (P : Polynomial R) (x : R) : R :=
  (alternatingDerivPoly P).eval x

/-- Definitional equality for `alternatingDerivEval`. -/
theorem alternatingDerivEval_def {R : Type*} [Ring R] (P : Polynomial R) (x : R) :
    alternatingDerivEval P x = (alternatingDerivPoly P).eval x :=
  rfl

/-- The integer coefficient $A(P) = S_P(1)$ appearing in the mixed integral identity. -/
noncomputable def kernelCoeff {R : Type*} [Ring R] (P : Polynomial R) : R :=
  alternatingDerivEval P 1

/-- Definitional equality for `kernelCoeff`. -/
theorem kernelCoeff_def {R : Type*} [Ring R] (P : Polynomial R) :
    kernelCoeff P = alternatingDerivEval P 1 :=
  rfl

/-- Telescoping differential identity $S_P + S_P' = P$ for every polynomial $P \in R[X]$. -/
theorem alternatingDerivPoly_add_derivative {R : Type*} [Ring R] (P : Polynomial R) :
    alternatingDerivPoly P + Polynomial.derivative (alternatingDerivPoly P) = P := by
  let f : ℕ → Polynomial R := fun j ↦ (-1 : R) ^ j • (Polynomial.derivative^[j] P)
  have hderiv : Polynomial.derivative (alternatingDerivPoly P) =
      -∑ j ∈ Finset.range (P.natDegree + 1), f (j + 1) := by
    simp only [alternatingDerivPoly, map_sum, Polynomial.derivative_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]
    rw [← Function.iterate_succ_apply' Polynomial.derivative j P,
      Function.iterate_succ_apply, pow_succ, mul_neg, mul_one, neg_smul, neg_neg]
  rw [hderiv, ← sub_eq_add_neg]
  nth_rw 1 [alternatingDerivPoly]
  rw [← Finset.sum_sub_distrib]
  have htele := Finset.sum_range_sub' f (P.natDegree + 1)
  have hf0 : f 0 = P := by simp [f]
  have hf_top : f (P.natDegree + 1) = 0 := by
    simp [f, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self P.natDegree)]
  rw [htele, hf0, hf_top, sub_zero]

private theorem eval_finset_sum_poly {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (g : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

private theorem map_iterate_derivative_int_real (j : ℕ) (P : Polynomial ℤ) :
    (Polynomial.derivative^[j] P).map (Int.castRingHom ℝ) =
      Polynomial.derivative^[j] (P.map (Int.castRingHom ℝ)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    rw [← Polynomial.derivative_map (p := Polynomial.derivative^[j] P), ih]

private theorem alternatingDerivEval_map_int_real (P : Polynomial ℤ) (z : ℤ) :
    alternatingDerivEval (P.map (Int.castRingHom ℝ)) (z : ℝ) =
      Int.cast (alternatingDerivEval (R := ℤ) P z) := by
  have hdeg : (P.map (Int.castRingHom ℝ)).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  simp only [alternatingDerivEval, alternatingDerivPoly, hdeg]
  rw [eval_finset_sum_poly, eval_finset_sum_poly]
  simp only [Polynomial.eval_smul, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [← map_iterate_derivative_int_real, Polynomial.eval_map]
  simp

private theorem kernelCoeff_map_int_real (P : Polynomial ℤ) :
    kernelCoeff (P.map (Int.castRingHom ℝ)) = Int.cast (kernelCoeff (R := ℤ) P) := by
  simpa [kernelCoeff] using alternatingDerivEval_map_int_real P 1

/-- Integration-by-parts identity: for every polynomial $P \in \mathbb{R}[X]$,
$\int_0^1 P(x) e^x \, dx = A(P) e - S_P(0)$. -/
theorem integral_poly_mul_exp (P : Polynomial ℝ) :
    ∫ x in (0 : ℝ)..1, P.eval x * Real.exp x =
      kernelCoeff P * Real.exp 1 - alternatingDerivEval P 0 := by
  let F : ℝ → ℝ := fun x ↦ (alternatingDerivPoly P).eval x * Real.exp x
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (P.eval x * Real.exp x) x := by
    intro x _
    have h1 := ((alternatingDerivPoly P).hasDerivAt x).mul (Real.hasDerivAt_exp x)
    have hpoly : (Polynomial.derivative (alternatingDerivPoly P)).eval x * Real.exp x +
        (alternatingDerivPoly P).eval x * Real.exp x = P.eval x * Real.exp x := by
      have hsum : (alternatingDerivPoly P + Polynomial.derivative (alternatingDerivPoly P)).eval x =
          P.eval x := by
        rw [alternatingDerivPoly_add_derivative]
      rw [Polynomial.eval_add] at hsum
      calc (Polynomial.derivative (alternatingDerivPoly P)).eval x * Real.exp x +
            (alternatingDerivPoly P).eval x * Real.exp x
        _ = ((alternatingDerivPoly P).eval x +
              (Polynomial.derivative (alternatingDerivPoly P)).eval x) * Real.exp x := by ring
        _ = P.eval x * Real.exp x := by rw [hsum]
    convert h1 using 1
    exact hpoly.symm
  have hint : IntervalIntegrable (fun x ↦ P.eval x * Real.exp x) MeasureTheory.volume 0 1 :=
    (P.differentiable.continuous.mul Real.continuous_exp).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, kernelCoeff, alternatingDerivEval]

/-- The mixed integral kernel $K_P(x) = P(x) e^x + \frac{4 A(P)}{1 + x^2}$ associated to an
integer polynomial $P \in \mathbb{Z}[X]$. -/
noncomputable def mixedKernel (P : Polynomial ℤ) (x : ℝ) : ℝ :=
  (P.map (Int.castRingHom ℝ)).eval x * Real.exp x +
    4 * Int.cast (kernelCoeff (R := ℤ) P) / (1 + x ^ 2)

/-- Definitional equality for `mixedKernel`. -/
theorem mixedKernel_def (P : Polynomial ℤ) (x : ℝ) :
    mixedKernel P x =
      (P.map (Int.castRingHom ℝ)).eval x * Real.exp x +
        4 * Int.cast (kernelCoeff (R := ℤ) P) / (1 + x ^ 2) :=
  rfl

/-- Mixed kernel identity: for every integer polynomial $P \in \mathbb{Z}[X]$,
$\int_0^1 K_P(x) \, dx = A(P)(e + \pi) - S_P(0)$. -/
theorem integral_mixedKernel (P : Polynomial ℤ) :
    ∫ x in (0 : ℝ)..1, mixedKernel P x =
      aperyLinearForm (Real.exp 1 + Real.pi)
        (kernelCoeff (R := ℤ) P) (-alternatingDerivEval (R := ℤ) P 0) := by
  let PR : Polynomial ℝ := P.map (Int.castRingHom ℝ)
  have hint1 : IntervalIntegrable (fun x ↦ PR.eval x * Real.exp x) MeasureTheory.volume 0 1 :=
    (PR.differentiable.continuous.mul Real.continuous_exp).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ 4 * Int.cast (kernelCoeff (R := ℤ) P) / (1 + x ^ 2))
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun x ↦ by positivity
  have h1 : ∫ x in (0 : ℝ)..1, PR.eval x * Real.exp x =
      Int.cast (kernelCoeff (R := ℤ) P) * Real.exp 1 -
        Int.cast (alternatingDerivEval (R := ℤ) P 0) := by
    rw [integral_poly_mul_exp PR, kernelCoeff_map_int_real,
      show alternatingDerivEval PR 0 = alternatingDerivEval PR ((0 : ℤ) : ℝ) by simp,
      alternatingDerivEval_map_int_real]
  have h2 : ∫ x in (0 : ℝ)..1, 4 * Int.cast (kernelCoeff (R := ℤ) P) / (1 + x ^ 2) =
      Int.cast (kernelCoeff (R := ℤ) P) * Real.pi := by
    have hrew : (fun x : ℝ ↦ 4 * Int.cast (kernelCoeff (R := ℤ) P) / (1 + x ^ 2)) =
        fun x : ℝ ↦ (4 * Int.cast (kernelCoeff (R := ℤ) P)) * (1 / (1 + x ^ 2)) := by
      ext x
      ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_one_div_one_add_sq,
      Real.arctan_one, Real.arctan_zero]
    ring
  simp only [mixedKernel]
  change ∫ x in (0 : ℝ)..1, (PR.eval x * Real.exp x +
    4 * Int.cast (kernelCoeff (R := ℤ) P) / (1 + x ^ 2)) = _
  rw [intervalIntegral.integral_add hint1 hint2, h1, h2]
  simp only [aperyLinearForm_def, Int.cast_neg]
  ring

/-- Derivative-corrected mixed kernel identity: for $P, G \in \mathbb{Z}[X]$,
$\int_0^1 (K_P(x) + G'(x)) \, dx = A(P)(e + \pi) + G(1) - G(0) - S_P(0)$. -/
theorem integral_mixedKernel_add_deriv (P G : Polynomial ℤ) :
    ∫ x in (0 : ℝ)..1,
        (mixedKernel P x + ((Polynomial.derivative G).map (Int.castRingHom ℝ)).eval x) =
      aperyLinearForm (Real.exp 1 + Real.pi) (kernelCoeff (R := ℤ) P)
        (G.eval 1 - G.eval 0 - alternatingDerivEval (R := ℤ) P 0) := by
  let GR : Polynomial ℝ := G.map (Int.castRingHom ℝ)
  have hintK : IntervalIntegrable (mixedKernel P) MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact ((P.map (Int.castRingHom ℝ)).differentiable.continuous.mul Real.continuous_exp).add
      (continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun x ↦ by positivity)
  have hintG : IntervalIntegrable
      (fun x ↦ ((Polynomial.derivative G).map (Int.castRingHom ℝ)).eval x)
      MeasureTheory.volume 0 1 :=
    ((Polynomial.derivative G).map (Int.castRingHom ℝ)).differentiable.continuous.intervalIntegrable
      0 1
  have hG_int : ∫ x in (0 : ℝ)..1, ((Polynomial.derivative G).map (Int.castRingHom ℝ)).eval x =
      ((G.eval 1 - G.eval 0 : ℤ) : ℝ) := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ GR.eval t)
          (((Polynomial.derivative G).map (Int.castRingHom ℝ)).eval x) x := by
      intro x _
      simpa [GR, Polynomial.derivative_map] using GR.hasDerivAt x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintG]
    have hG1 : GR.eval 1 = Int.cast (G.eval 1) := by
      simp [GR, Polynomial.eval_map]
    have hG0 : GR.eval 0 = Int.cast (G.eval 0) := by
      simp only [GR, Polynomial.eval_map, Polynomial.eval₂_at_zero,
        Polynomial.coeff_zero_eq_eval_zero, eq_intCast]
    rw [hG1, hG0, Int.cast_sub]
  rw [intervalIntegral.integral_add hintK hintG, integral_mixedKernel, hG_int]
  simp only [aperyLinearForm_def, Int.cast_sub, Int.cast_neg]
  ring

/-- A sequence $P_n \in \mathbb{Z}[X]$ is a kernel certificate family if the integer linear forms
$L(P_n) = A(P_n)(e + \pi) - S_{P_n}(0)$ form an Apéry-type certificate sequence for $e + \pi$. -/
def IsKernelCertificateFamily (P : ℕ → Polynomial ℤ) : Prop :=
  IsAperyCertificate (fun n ↦ kernelCoeff (R := ℤ) (P n))
    (fun n ↦ -alternatingDerivEval (R := ℤ) (P n) 0)

/-- Definitional equality for `IsKernelCertificateFamily`. -/
theorem isKernelCertificateFamily_def (P : ℕ → Polynomial ℤ) :
    IsKernelCertificateFamily P =
      IsAperyCertificate (fun n ↦ kernelCoeff (R := ℤ) (P n))
        (fun n ↦ -alternatingDerivEval (R := ℤ) (P n) 0) :=
  rfl

/-- Unfolding equivalence for `IsKernelCertificateFamily`. -/
@[simp, grind =]
theorem isKernelCertificateFamily_iff {P : ℕ → Polynomial ℤ} :
    IsKernelCertificateFamily P ↔
      IsAperyCertificate (fun n ↦ kernelCoeff (R := ℤ) (P n))
        (fun n ↦ -alternatingDerivEval (R := ℤ) (P n) 0) :=
  Iff.rfl

/-- Existence of a kernel certificate family $P_n \in \mathbb{Z}[X]$ implies $e + \pi \notin
\mathbb{Q}$. -/
theorem irrational_exp_add_pi_of_isKernelCertificateFamily {P : ℕ → Polynomial ℤ}
    (h : IsKernelCertificateFamily P) : Irrational (Real.exp 1 + Real.pi) :=
  irrational_exp_add_pi_of_isAperyCertificate h

end MixedIntegralIdentity

section RodriguesFamilies

/-- The divided derivative operator $D^{[n]} P = \frac{1}{n!} P^{(n)}$ on integer polynomials
$P \in \mathbb{Z}[X]$, sending $\sum_m c_m X^m$ to $\sum_m c_m \binom{m}{n} X^{m - n}$. -/
noncomputable def dividedDeriv (n : ℕ) (P : Polynomial ℤ) : Polynomial ℤ :=
  ∑ m ∈ P.support, Polynomial.monomial (m - n) (P.coeff m * (Nat.choose m n : ℤ))

/-- Definitional equality for `dividedDeriv`. -/
theorem dividedDeriv_def (n : ℕ) (P : Polynomial ℤ) :
    dividedDeriv n P =
      ∑ m ∈ P.support, Polynomial.monomial (m - n) (P.coeff m * (Nat.choose m n : ℤ)) :=
  rfl

/-- On a monomial $c X^m$, `dividedDeriv n` evaluates to $c \binom{m}{n} X^{m - n}$. -/
@[simp]
theorem dividedDeriv_monomial (n m : ℕ) (c : ℤ) :
    dividedDeriv n (Polynomial.monomial m c) =
      Polynomial.monomial (m - n) (c * (Nat.choose m n : ℤ)) := by
  by_cases hc : c = 0
  · subst hc
    simp [dividedDeriv]
  · simp [dividedDeriv, Polynomial.support_monomial m hc]

private theorem dividedDeriv_add (n : ℕ) (P Q : Polynomial ℤ) :
    dividedDeriv n (P + Q) = dividedDeriv n P + dividedDeriv n Q := by
  have hsum : ∀ (s : Finset ℕ) (R : Polynomial ℤ), R.support ⊆ s →
      dividedDeriv n R =
        ∑ m ∈ s, Polynomial.monomial (m - n) (R.coeff m * (Nat.choose m n : ℤ)) := by
    intro s R hs
    rw [dividedDeriv, Finset.sum_subset hs]
    intro m _ hm
    rw [Polynomial.notMem_support_iff.mp hm]
    simp
  let s : Finset ℕ := P.support ∪ Q.support
  rw [hsum s (P + Q) (Polynomial.support_add.trans Finset.Subset.rfl),
    hsum s P Finset.subset_union_left, hsum s Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.coeff_add, add_mul, map_add]

private theorem iterate_derivative_add {R : Type*} [Ring R] (n : ℕ) (P Q : Polynomial R) :
    Polynomial.derivative^[n] (P + Q) =
      Polynomial.derivative^[n] P + Polynomial.derivative^[n] Q := by
  induction n generalizing P Q with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    rw [map_add, ih]

private theorem iterate_derivative_monomial {R : Type*} [Ring R] (n m : ℕ) (a : R) :
    Polynomial.derivative^[n] (Polynomial.monomial m a) =
      Polynomial.monomial (m - n) (a * (m.descFactorial n : R)) := by
  induction n generalizing m a with
  | zero =>
    simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply, Polynomial.derivative_monomial]
    cases m with
    | zero =>
      simp
    | succ m =>
      rw [Nat.succ_sub_one, ih, Nat.succ_descFactorial_succ, Nat.succ_sub_succ]
      push_cast
      rw [mul_assoc]

/-- Rational identification $\iota(D^{[n]} P) = \frac{1}{n!} (\iota P)^{(n)}$ in $\mathbb{Q}[X]$,
proving that $\frac{1}{n!} \frac{d^n}{dx^n}$ preserves $\mathbb{Z}[X]$. -/
theorem map_dividedDeriv_eq_inv_factorial_smul_iterate_deriv (n : ℕ) (P : Polynomial ℤ) :
    (dividedDeriv n P).map (Int.castRingHom ℚ) =
      ((n.factorial : ℚ))⁻¹ • (Polynomial.derivative^[n] (P.map (Int.castRingHom ℚ))) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [dividedDeriv_add, Polynomial.map_add, ihP, ihQ, Polynomial.map_add,
      iterate_derivative_add, smul_add]
  | monomial m c =>
    rw [dividedDeriv_monomial, Polynomial.map_monomial, Polynomial.map_monomial,
      iterate_derivative_monomial, Polynomial.smul_monomial]
    congr 1
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, smul_eq_mul]
    have hchoose : (Nat.choose m n : ℚ) = (m.descFactorial n : ℚ) / (n.factorial : ℚ) := by
      rw [Nat.choose_eq_descFactorial_div_factorial,
        Nat.cast_div (Nat.factorial_dvd_descFactorial m n)
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    rw [hchoose]
    ring

/-- The $n$-th Rodrigues-type polynomial $P_n(x) = \frac{1}{n!} \frac{d^n}{dx^n}[x^n(1-x)^n R(x)^n]
\in \mathbb{Z}[X]$ attached to a seed polynomial $R \in \mathbb{Z}[X]$. -/
noncomputable def rodriguesPoly (R : Polynomial ℤ) (n : ℕ) : Polynomial ℤ :=
  dividedDeriv n (Polynomial.X ^ n * (1 - Polynomial.X) ^ n * R ^ n)

/-- Definitional equality for `rodriguesPoly`. -/
theorem rodriguesPoly_def (R : Polynomial ℤ) (n : ℕ) :
    rodriguesPoly R n = dividedDeriv n (Polynomial.X ^ n * (1 - Polynomial.X) ^ n * R ^ n) :=
  rfl

/-- Rational Rodrigues formula: $\iota(P_n) = \frac{1}{n!} \frac{d^n}{dx^n}[X^n(1-X)^n (\iota R)^n]$
in $\mathbb{Q}[X]$. -/
theorem map_rodriguesPoly_eq (R : Polynomial ℤ) (n : ℕ) :
    (rodriguesPoly R n).map (Int.castRingHom ℚ) =
      ((n.factorial : ℚ))⁻¹ •
        (Polynomial.derivative^[n]
          (Polynomial.X ^ n * (1 - Polynomial.X) ^ n * (R.map (Int.castRingHom ℚ)) ^ n)) := by
  rw [rodriguesPoly, map_dividedDeriv_eq_inv_factorial_smul_iterate_deriv]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X]

end RodriguesFamilies

end Papers.arxiv_2606_17303
