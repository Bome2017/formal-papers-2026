module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Order-3 pi-formulas,
   Apery-like kernels, and Clausen functoriality for Conservative Matrix Fields",
   arXiv:2604.09723, https://arxiv.org/abs/2604.09723. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Apéry Sequence `A036917`, Formal Hypergeometric Series, and Formal Euler Operator `θ`

This module formalizes Section 2.4 and the formal power-series
hypergeometric/Euler calculus of Alex Shvets, *Order-3
$\pi$-formulas, Apéry-like kernels, and Clausen functoriality for Conservative Matrix Fields*
(`arXiv:2604.09723`):

1. **Sporadic Apéry-like sequence `A036917` (§2.4)**:
   $A_n = \sum_{k=0}^n \binom{2k}{k}^2 \binom{2n-2k}{n-k}^2$ (`a036917`).
2. **Formal hypergeometric power series**: `formalHypergeometric2F1`, `formalHypergeometric3F2`,
   symmetries, base change, and consecutive coefficient recurrence
   `mul_ordinaryHypergeometricCoefficient_succ`.
3. **Formal Euler operator $\theta = X \frac{\mathrm{d}}{\mathrm{d}X}$**: `psTheta`,
   `evalPsTheta`, Leibniz/product/power rules, shift-commutation `evalPsTheta_X_pow_mul`, and the
   formal Gauss hypergeometric Euler ODE `formalHypergeometric2F1_gauss_ode`.

## Main declarations

- `a036917`, `formalHypergeometric2F1`, `formalHypergeometric3F2`,
  `mul_ordinaryHypergeometricCoefficient_succ`.
- `psTheta`, `evalPsTheta`, `formalHypergeometric2F1_gauss_ode`.

## Source correspondence

- §2.4 and `\label{eq:gauss-ode-general}`: `a036917`, `formalHypergeometric2F1`,
  `formalHypergeometric3F2`, `psTheta`, `evalPsTheta`, `formalHypergeometric2F1_gauss_ode`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09723

noncomputable section

open Finset Polynomial
open scoped PowerSeries

section HypergeometricAndTheta
/-- Sporadic Almkvist–Zudilin Apéry-like sequence `A036917`:
$A_n = \sum_{k = 0}^n \binom{2k}{k}^2 \binom{2n - 2k}{n - k}^2$. -/
def a036917 (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), (Nat.centralBinom k) ^ 2 * (Nat.centralBinom (n - k)) ^ 2
/-- Definitional expansion of `a036917`. -/
theorem a036917_def (n : ℕ) :
    a036917 n = ∑ k ∈ range (n + 1), (Nat.centralBinom k) ^ 2 * (Nat.centralBinom (n - k)) ^ 2 :=
  rfl
@[simp, grind =] theorem a036917_zero : a036917 0 = 1 := by decide
@[simp, grind =] theorem a036917_one : a036917 1 = 8 := by decide
@[simp, grind =] theorem a036917_two : a036917 2 = 88 := by decide

section FormalHG
variable {K : Type*} [Field K]
/-- Formal Gauss hypergeometric power series
${}_2F_1(a, b; c; X) = \sum_{n \ge 0} \frac{(a)_n (b)_n}{n! \, (c)_n} X^n$ in
$K\llbracket X\rrbracket$ over a field $K$. -/
def formalHypergeometric2F1 (a b c : K) : PowerSeries K :=
  PowerSeries.mk (ordinaryHypergeometricCoefficient a b c)
/-- Definitional expansion of `formalHypergeometric2F1`. -/
theorem formalHypergeometric2F1_def (a b c : K) :
    formalHypergeometric2F1 a b c = PowerSeries.mk (ordinaryHypergeometricCoefficient a b c) := rfl
@[simp, grind =] theorem coeff_formalHypergeometric2F1 (a b c : K) (n : ℕ) :
    PowerSeries.coeff n (formalHypergeometric2F1 a b c) =
      ordinaryHypergeometricCoefficient a b c n := PowerSeries.coeff_mk n _
@[simp, grind =] theorem constantCoeff_formalHypergeometric2F1 (a b c : K) :
    PowerSeries.constantCoeff (formalHypergeometric2F1 a b c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalHypergeometric2F1]
  simp [ordinaryHypergeometricCoefficient]
/-- Symmetry of `formalHypergeometric2F1` in the upper parameters $a, b$. -/
theorem formalHypergeometric2F1_symm (a b c : K) :
    formalHypergeometric2F1 a b c = formalHypergeometric2F1 b a c := by
  ext n; simp only [coeff_formalHypergeometric2F1, ordinaryHypergeometricCoefficient]; ring
@[simp, grind =] theorem map_formalHypergeometric2F1 {L : Type*} [Field L] (hom : K →+* L)
    (a b c : K) :
    PowerSeries.map hom (formalHypergeometric2F1 a b c) =
      formalHypergeometric2F1 (hom a) (hom b) (hom c) := by
  ext n
  have hp : ∀ x : K, hom ((ascPochhammer K n).eval x) = (ascPochhammer L n).eval (hom x) :=
    fun x ↦ by rw [← Polynomial.eval_map_apply, ascPochhammer_map]
  simp only [PowerSeries.coeff_map, coeff_formalHypergeometric2F1,
    ordinaryHypergeometricCoefficient, map_mul, map_inv₀, map_natCast, hp]

/-- Multiplicative step recurrence for consecutive Gauss hypergeometric coefficients:
$(n + 1)(c + n) f_{n + 1} = (a + n)(b + n) f_n$ when $K$ has characteristic zero and
$c + k \ne 0$ for all $k \le n$. -/
theorem mul_ordinaryHypergeometricCoefficient_succ [CharZero K] (a b c : K) (n : ℕ)
    (hc : ∀ k ≤ n, c + (k : K) ≠ 0) :
    ((n + 1 : K) * (c + (n : K))) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      ((a + (n : K)) * (b + (n : K))) * ordinaryHypergeometricCoefficient a b c n := by
  have hn1 : (n + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hnf : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcn : c + (n : K) ≠ 0 := hc n le_rfl
  have hpoch_c : (ascPochhammer K n).eval c ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, hk, hkc⟩; exact hc k (Nat.le_of_lt hk) (by linear_combination hkc)
  have hfac : (((n + 1).factorial : ℕ) : K) = (n + 1 : K) * (n.factorial : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  simp only [ordinaryHypergeometricCoefficient, hfac, ascPochhammer_succ_eval]
  field_simp [hn1, hnf, hcn, hpoch_c]

/-- Formal generalized hypergeometric power series ${}_3F_2(a_0, a_1, a_2; b_0, b_1; X) \in
K\llbracket X\rrbracket$ over a field $K$. -/
def formalHypergeometric3F2 (a : Fin 3 → K) (b : Fin 2 → K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ Hypergeometric.generalizedCoeff a b 1 n

/-- Definitional expansion of `formalHypergeometric3F2`. -/
theorem formalHypergeometric3F2_def (a : Fin 3 → K) (b : Fin 2 → K) :
    formalHypergeometric3F2 a b =
      PowerSeries.mk fun n ↦ Hypergeometric.generalizedCoeff a b 1 n := rfl
@[simp, grind =] theorem coeff_formalHypergeometric3F2 (a : Fin 3 → K) (b : Fin 2 → K) (n : ℕ) :
    PowerSeries.coeff n (formalHypergeometric3F2 a b) =
      Hypergeometric.generalizedCoeff a b 1 n := PowerSeries.coeff_mk n _
@[simp, grind =] theorem constantCoeff_formalHypergeometric3F2 (a : Fin 3 → K) (b : Fin 2 → K) :
    PowerSeries.constantCoeff (formalHypergeometric3F2 a b) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalHypergeometric3F2,
    Hypergeometric.generalizedCoeff_zero]

/-- Invariance of `formalHypergeometric3F2` under permuting the upper parameters. -/
theorem formalHypergeometric3F2_comp_perm_upper (a : Fin 3 → K) (b : Fin 2 → K)
    (σ : Equiv.Perm (Fin 3)) : formalHypergeometric3F2 (a ∘ σ) b = formalHypergeometric3F2 a b := by
  ext n; simp [Hypergeometric.generalizedCoeff_comp_perm_upper]

/-- Invariance of `formalHypergeometric3F2` under permuting the lower parameters. -/
theorem formalHypergeometric3F2_comp_perm_lower (a : Fin 3 → K) (b : Fin 2 → K)
    (τ : Equiv.Perm (Fin 2)) : formalHypergeometric3F2 a (b ∘ τ) = formalHypergeometric3F2 a b := by
  ext n; simp [Hypergeometric.generalizedCoeff_comp_perm_lower]
end FormalHG

/-! #### Formal power-series Euler operator `psTheta` and polynomial calculus `evalPsTheta` -/

section PsTheta
variable {R : Type*} [CommRing R]

/-- The formal power-series Euler differential operator $\theta = X \frac{\mathrm{d}}{\mathrm{d}X}$
as an $R$-linear endomorphism of `PowerSeries R`. -/
def psTheta : PowerSeries R →ₗ[R] PowerSeries R :=
  LinearMap.mulLeft R (PowerSeries.X : PowerSeries R) ∘ₗ
    (PowerSeries.derivative (R := R)).toLinearMap
/-- Definitional expansion `psTheta f = PowerSeries.X * d⁄dX f`. -/
theorem psTheta_def (f : PowerSeries R) : psTheta f = PowerSeries.X * d⁄dX f := rfl
@[simp, grind =] theorem coeff_psTheta (n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (psTheta f) = (n : R) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp [psTheta_def]
  | succ n =>
    rw [psTheta_def, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]
    push_cast; rfl
@[simp, grind =] theorem constantCoeff_psTheta (f : PowerSeries R) :
    PowerSeries.constantCoeff (psTheta f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_psTheta]; simp
@[simp, grind =] theorem psTheta_C (c : R) : psTheta (PowerSeries.C c) = 0 := by
  rw [psTheta_def, PowerSeries.derivative_C, mul_zero]
@[simp, grind =] theorem psTheta_one : psTheta (1 : PowerSeries R) = 0 := by
  simpa using psTheta_C (1 : R)
@[simp, grind =] theorem psTheta_X : psTheta (PowerSeries.X : PowerSeries R) = PowerSeries.X := by
  rw [psTheta_def, PowerSeries.derivative_X, mul_one]

/-- Leibniz product rule $\theta(f g) = f \, \theta(g) + g \, \theta(f)$ for `psTheta`. -/
theorem psTheta_mul (f g : PowerSeries R) :
    psTheta (f * g) = f * psTheta g + g * psTheta f := by
  rw [psTheta_def, PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul, mul_add, psTheta_def,
    psTheta_def]; ring
/-- Square rule $\theta(f^2) = 2 f \, \theta(f)$ for `psTheta`. -/
theorem psTheta_sq (f : PowerSeries R) : psTheta (f ^ 2) = 2 * f * psTheta f := by
  rw [sq, psTheta_mul]; ring
/-- Power rule $\theta(f^k) = k f^{k - 1} \theta(f)$ for `psTheta`. -/
theorem psTheta_pow (f : PowerSeries R) (k : ℕ) :
    psTheta (f ^ k) = (k : PowerSeries R) * f ^ (k - 1) * psTheta f := by
  rw [psTheta_def, PowerSeries.derivative_pow, psTheta_def]; ring
@[simp, grind =] theorem map_psTheta {S : Type*} [CommRing S] (hom : R →+* S) (f : PowerSeries R) :
    PowerSeries.map hom (psTheta f) = psTheta (PowerSeries.map hom f) := by
  ext n; simp [coeff_psTheta]
@[simp, grind =] theorem coeff_iter_psTheta (k n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (psTheta^[k] f) = (n : R) ^ k * PowerSeries.coeff n f := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', coeff_psTheta, ih, pow_succ']; ring
/-- Commutation rule $\theta(X f) = X (\theta f + f)$ for `psTheta`. -/
theorem psTheta_X_mul (f : PowerSeries R) :
    psTheta (PowerSeries.X * f) = PowerSeries.X * (psTheta f + f) := by
  rw [psTheta_mul, psTheta_X]; ring

/-- Polynomial differential operator $P(\theta)$ acting on $f \in R\llbracket X\rrbracket$. -/
def evalPsTheta (P : R[X]) (f : PowerSeries R) : PowerSeries R :=
  P.sum fun k c ↦ PowerSeries.C c * (psTheta^[k] f)
/-- Definitional expansion of `evalPsTheta`. -/
theorem evalPsTheta_def (P : R[X]) (f : PowerSeries R) :
    evalPsTheta P f = P.sum fun k c ↦ PowerSeries.C c * (psTheta^[k] f) := rfl
@[simp, grind =] theorem coeff_evalPsTheta (P : R[X]) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (evalPsTheta P f) = P.eval (n : R) * PowerSeries.coeff n f := by
  rw [evalPsTheta_def, Polynomial.sum_def, map_sum, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  have hsub : P.support ⊆ range (P.natDegree + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
  rw [Finset.sum_subset hsub (fun k _ hk ↦ by
    rw [Polynomial.notMem_support_iff.mp hk, map_zero, zero_mul, map_zero])]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, coeff_iter_psTheta, mul_assoc]
@[simp, grind =] theorem evalPsTheta_zero (f : PowerSeries R) : evalPsTheta 0 f = 0 := by
  ext n; simp
@[simp, grind =] theorem evalPsTheta_one (f : PowerSeries R) : evalPsTheta 1 f = f := by
  ext n; simp
@[simp, grind =] theorem evalPsTheta_C (c : R) (f : PowerSeries R) :
    evalPsTheta (Polynomial.C c) f = PowerSeries.C c * f := by ext n; simp
@[simp, grind =] theorem evalPsTheta_X (f : PowerSeries R) :
    evalPsTheta Polynomial.X f = psTheta f := by ext n; simp
@[simp, grind =] theorem evalPsTheta_X_pow (k : ℕ) (f : PowerSeries R) :
    evalPsTheta (Polynomial.X ^ k) f = psTheta^[k] f := by ext n; simp
theorem evalPsTheta_add (P Q : R[X]) (f : PowerSeries R) :
    evalPsTheta (P + Q) f = evalPsTheta P f + evalPsTheta Q f := by ext n; simp [add_mul]
theorem evalPsTheta_sub (P Q : R[X]) (f : PowerSeries R) :
    evalPsTheta (P - Q) f = evalPsTheta P f - evalPsTheta Q f := by ext n; simp [sub_mul]
theorem evalPsTheta_neg (P : R[X]) (f : PowerSeries R) :
    evalPsTheta (-P) f = -evalPsTheta P f := by ext n; simp
theorem evalPsTheta_C_mul (c : R) (P : R[X]) (f : PowerSeries R) :
    evalPsTheta (Polynomial.C c * P) f = PowerSeries.C c * evalPsTheta P f := by
  ext n; simp [mul_assoc]
/-- Multiplicativity $P(\theta)(Q(\theta) f) = (P Q)(\theta) f$ of polynomial Euler operators. -/
theorem evalPsTheta_mul (P Q : R[X]) (f : PowerSeries R) :
    evalPsTheta (P * Q) f = evalPsTheta P (evalPsTheta Q f) := by ext n; simp [mul_assoc]
@[simp, grind =] theorem evalPsTheta_map_zero (P : R[X]) :
    evalPsTheta P (0 : PowerSeries R) = 0 := by ext n; simp
theorem evalPsTheta_map_add (P : R[X]) (f g : PowerSeries R) :
    evalPsTheta P (f + g) = evalPsTheta P f + evalPsTheta P g := by ext n; simp [mul_add]
theorem evalPsTheta_map_sub (P : R[X]) (f g : PowerSeries R) :
    evalPsTheta P (f - g) = evalPsTheta P f - evalPsTheta P g := by ext n; simp [mul_sub]
theorem evalPsTheta_C_mul_right (P : R[X]) (c : R) (f : PowerSeries R) :
    evalPsTheta P (PowerSeries.C c * f) = PowerSeries.C c * evalPsTheta P f := by
  ext n; simp [mul_left_comm]
/-- Euler shift-commutation rule $P(\theta)(X f) = X \, P(\theta + 1)(f)$ on `PowerSeries R`. -/
theorem evalPsTheta_X_mul (P : R[X]) (f : PowerSeries R) :
    evalPsTheta P (PowerSeries.X * f) =
      PowerSeries.X * evalPsTheta (P.comp (Polynomial.X + 1)) f := by
  ext n; cases n with
  | zero => simp
  | succ n => simp [Polynomial.eval_comp]
/-- Iterated Euler shift-commutation rule $P(\theta)(X^m f) = X^m \, P(\theta + m)(f)$ on
`PowerSeries R`. -/
theorem evalPsTheta_X_pow_mul (P : R[X]) (m : ℕ) (f : PowerSeries R) :
    evalPsTheta P (PowerSeries.X ^ m * f) =
      PowerSeries.X ^ m * evalPsTheta (P.comp (Polynomial.X + Polynomial.C (m : R))) f := by
  ext n
  rw [coeff_evalPsTheta, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with hmn
  · rw [coeff_evalPsTheta, Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, ← Nat.cast_add,
      Nat.sub_add_cancel hmn]
  · rw [mul_zero]
end PsTheta

/-- **Formal Gauss hypergeometric Euler differential equation** (`\eqref{eq:gauss-ode-general}`):
over a field $K$ of characteristic zero with $c + n \ne 0$ for all $n \in \mathbb{N}$, the formal
series $f = {}_2F_1(a, b; c; X)$ satisfies
$(1 - X)\theta^2 f = a b X f + ((a + b) X - (c - 1))\theta f$. -/
theorem formalHypergeometric2F1_gauss_ode {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hc : ∀ n : ℕ, c + (n : K) ≠ 0) :
    (1 - PowerSeries.X) * psTheta (psTheta (formalHypergeometric2F1 a b c)) =
      PowerSeries.C (a * b) * PowerSeries.X * formalHypergeometric2F1 a b c +
        (PowerSeries.C (a + b) * PowerSeries.X - PowerSeries.C (c - 1)) *
          psTheta (formalHypergeometric2F1 a b c) := by
  set f := formalHypergeometric2F1 a b c
  ext n
  cases n with
  | zero => simp [sub_mul]
  | succ n =>
    have hrec := mul_ordinaryHypergeometricCoefficient_succ a b c n fun k _ ↦ hc k
    simp only [sub_mul, add_mul, one_mul, map_sub, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_psTheta, coeff_formalHypergeometric2F1, f]
    push_cast
    linear_combination hrec

end HypergeometricAndTheta

end
end Papers.arxiv_2604_09723
