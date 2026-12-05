module

/- Source paper attribution (adapted work):
Title: Generalized Bell polynomial operators arising from generalized normal ordering
Authors: Taekyun Kim, Dae San Kim
Source: arXiv:2606.16647 (v1), https://arxiv.org/abs/2606.16647
Copyright: Copyright (c) 2026 Taekyun Kim, Dae San Kim
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2606_16647.OperatorFunctions

/-!
# Quantum Operator Factorials, Deformed Exponentials, and Generalized Dobiński Identities

This module develops the analytic and combinatorial series theory for quantum operator factorials
and deformed exponential functions associated with the generalized Heisenberg algebra
$\mathrm{GHA}_f$ from `arXiv:2606.16647v1` (Taekyun Kim and Dae San Kim, *Generalized Bell
polynomial operators arising from generalized normal ordering*):

- Quantum operator factorials $[n]_f(\alpha_0)! = \prod_{k = 1}^{n} [k]_f(\alpha_0)$ over any
  commutative ring, ring-homomorphism compatibility, shift and classical factorial specializations,
  cancellation against generalized falling factorials $([n]_f(\alpha_0))_l$, and real positivity.
- Real and complex quantum operator exponentials $e_f^x = \sum_{n = 0}^{\infty} x^n /
  [n]_f(\alpha_0)!$, classical `Real.exp` and `Complex.exp` specializations, positivity $1 \le
  e_f^x$ for $x \ge 0$, first-moment shift identity $\sum_{n = 0}^{\infty} \frac{x^n}{[n]_f!}
  [n]_f = x e_f^x$, global convergence when $[n]_f(\alpha_0) \to +\infty$, and global moment
  convergence under bounded consecutive growth ratios (with a super-exponential sharpness witness).
- State-dependent generalized Dobiński series identities expanding $\sum_{n = 0}^{\infty}
  \frac{x^n}{[n]_f(\alpha_0)!} ([n]_f(\alpha_0))^k$ via $\genfrac{\{}{\}}{0pt}{}{k}{l}_f(f^{m +
  l}(\alpha_0))$, automatic summability for monotone unbounded spectra of moderate growth, and
  reduction to `genBellPoly` and `touchardBellPoly` when $f(x) = x + c$ ($c > 0$).
- Concrete smooth strictly increasing $q$-deformed bijections (`qTwoCharPerm`, `qThreeCharPerm`,
  `qHalfCharPerm`) establishing sharp rational bounds on $e_f^x$, exact second moments, and series
  counterexamples documenting the statement discrepancies in Section 3 of the preprint.

## Main declarations

- `Papers.arxiv_2606_16647.quantumOpFactorial`,
  `Papers.arxiv_2606_16647.quantumOpFactorial_mul_genDescFactorial_eq`,
  `Papers.arxiv_2606_16647.genDescFactorial_div_quantumOpFactorial`,
  `Papers.arxiv_2606_16647.quantumOpFactorial_pos`: quantum operator factorials and quotients.
- `Papers.arxiv_2606_16647.quantumOpExp`, `Papers.arxiv_2606_16647.quantumOpExpComplex`,
  `Papers.arxiv_2606_16647.one_le_quantumOpExp`, `Papers.arxiv_2606_16647.quantumOpExp_pos`,
  `Papers.arxiv_2606_16647.summable_pow_div_quantumOpFactorial_of_tendsto_atTop`,
  `Papers.arxiv_2606_16647.summable_pow_div_quantumOpFactorial_mul_pow_of_tendsto_atTop`,
  `Papers.arxiv_2606_16647.tsum_pow_div_quantumOpFactorial_mul_quantumOpFun`: deformed
  exponentials,
  positivity, global convergence criteria, and first-moment shift identity.
- `Papers.arxiv_2606_16647.tsum_pow_div_quantumOpFactorial_mul_pow`,
  `Papers.arxiv_2606_16647.inv_quantumOpExp_mul_tsum_pow_div_quantumOpFactorial_mul_pow`,
  `Papers.arxiv_2606_16647.summable_genStirlingSecond_of_tendsto_atTop`,
  `Papers.arxiv_2606_16647.genBellPoly_addRight_eq_quantumOpExp_neg_mul_tsum`,
  `Papers.arxiv_2606_16647.touchardBellPoly_eq_exp_neg_mul_tsum`: generalized Dobiński identities.
- `Papers.arxiv_2606_16647.qTwoCharPerm`,
  `Papers.arxiv_2606_16647.tsum_second_moment_qTwoCharPerm`,
  `Papers.arxiv_2606_16647.quantumOpExp_qTwoCharPerm_neg_half_sq_mul_one_lt_one`,
  `Papers.arxiv_2606_16647.quantumOpExp_qTwoCharPerm_neg_half_sq_ne_neg_one`,
  `Papers.arxiv_2606_16647.quantumOpExp_qTwoCharPerm_neg_one_mul_one_lt_one`,
  `Papers.arxiv_2606_16647.genBellPoly_qTwoCharPerm_two_one_ne_dobinski_rhs`,
  `Papers.arxiv_2606_16647.qThreeCharPerm`,
  `Papers.arxiv_2606_16647.quantumOpExp_qThreeCharPerm_neg_two_lt_zero`,
  `Papers.arxiv_2606_16647.qHalfCharPerm`,
  `Papers.arxiv_2606_16647.not_summable_qHalfCharPerm_four`: $q$-deformed benchmarks.

## Source correspondence

Source file: `TK_Kim_149_Mod.tex` (`arXiv:2606.16647v1`):

- `\label{28}`: `Papers.arxiv_2606_16647.quantumOpFactorial`,
  `Papers.arxiv_2606_16647.quantumOpFactorial_zero`,
  `Papers.arxiv_2606_16647.quantumOpFactorial_succ`,
  `Papers.arxiv_2606_16647.quantumOpFactorial_mul_genDescFactorial_eq`,
  `Papers.arxiv_2606_16647.genDescFactorial_div_quantumOpFactorial`,
  `Papers.arxiv_2606_16647.quantumOpFactorial_pos`.
- `\label{29}`: `Papers.arxiv_2606_16647.quantumOpExp`,
  `Papers.arxiv_2606_16647.quantumOpExpComplex`,
  `Papers.arxiv_2606_16647.one_le_quantumOpExp`, `Papers.arxiv_2606_16647.quantumOpExp_pos`,
  `Papers.arxiv_2606_16647.summable_pow_div_quantumOpFactorial_of_tendsto_atTop`,
  `Papers.arxiv_2606_16647.summable_complex_pow_div_quantumOpFactorial_of_tendsto_atTop`,
  `Papers.arxiv_2606_16647.summable_pow_div_quantumOpFactorial_mul_pow_of_tendsto_atTop`,
  `Papers.arxiv_2606_16647.tsum_pow_div_quantumOpFactorial_mul_quantumOpFun`.
- `\label{35}`, `\label{36}` (series normalization and domain analysis):
  `Papers.arxiv_2606_16647.quantumOpExp_qTwoCharPerm_neg_half_sq_mul_one_lt_one`,
  `Papers.arxiv_2606_16647.quantumOpExp_qThreeCharPerm_neg_two_lt_zero`,
  `Papers.arxiv_2606_16647.not_summable_qHalfCharPerm_four`.
- `\label{45}`, Theorem 3.5 (lines 358–374):
  `Papers.arxiv_2606_16647.tsum_pow_div_quantumOpFactorial_mul_pow`,
  `Papers.arxiv_2606_16647.inv_quantumOpExp_mul_tsum_pow_div_quantumOpFactorial_mul_pow`,
  `Papers.arxiv_2606_16647.genBellPoly_addRight_eq_quantumOpExp_neg_mul_tsum`,
  `Papers.arxiv_2606_16647.quantumOpExp_qTwoCharPerm_neg_half_sq_ne_neg_one`,
  `Papers.arxiv_2606_16647.quantumOpExp_qTwoCharPerm_neg_one_mul_one_lt_one`,
  `Papers.arxiv_2606_16647.genBellPoly_qTwoCharPerm_two_one_ne_dobinski_rhs`.
- `\label{47}`: `Papers.arxiv_2606_16647.quantumOpFactorial_addRight_one`,
  `Papers.arxiv_2606_16647.quantumOpExp_addRight_one`,
  `Papers.arxiv_2606_16647.quantumOpExpComplex_addRight_one`.
- `\label{48}`: `Papers.arxiv_2606_16647.touchardBellPoly_eq_exp_neg_mul_tsum`.

## Formalization Notes

Section 3 of `arXiv:2606.16647v1` contains four analytic and algebraic statement discrepancies when
$f$ is non-linear; this module establishes both the repaired general identities and explicit
counterexamples on smooth strictly increasing affine $q$-deformations:

1. **Convergence radius of $e_f^x$**: For `qHalfCharPerm`
   ($f(x) = x / 2 + 1$, $\alpha_0 = 0$), $0 < [k]_f(0) = 2(1 - 2^{-k}) < 2$ and $\sum 4^n /
   [n]_f(0)!$ diverges (`not_summable_qHalfCharPerm_four`). Under $[n]_f(\alpha_0) \to +\infty$,
   `quantumOpExp` and `quantumOpExpComplex` converge globally, and under $[n + 1]_f(\alpha_0) \le C
   [n]_f(\alpha_0)$ all moment series converge globally (sharp at $k = 2$ by
   `exists_perm_tendsto_atTop_not_summable_second_moment`).
2. **Coherent-state normalization**: $|q_0|^2 e_f^{|z|^2} = 1$ yields
   $|q_0| = (e_f^{|z|^2})^{-1/2}$ rather than $e_f^{-|z|^2 / 2}$: for `qTwoCharPerm` at $|z| = 1$,
   $(e_f^{-1/2})^2 e_f^1 < 1$ (`quantumOpExp_qTwoCharPerm_neg_half_sq_mul_one_lt_one`), and for
   `qThreeCharPerm` at $|z| = 2$, $e_f^{-2} < 0$ (`quantumOpExp_qThreeCharPerm_neg_two_lt_zero`).
3. **Functional equation of $e_f^x$**: For `qTwoCharPerm` at $\alpha_0 = 0$,
   $(e_f^{-1/2})^2 \ne e_f^{-1}$ (`quantumOpExp_qTwoCharPerm_neg_half_sq_ne_neg_one`) and
   $e_f^{-1} e_f^1 < 1$ (`quantumOpExp_qTwoCharPerm_neg_one_mul_one_lt_one`).
4. **Generalized Dobiński identity (`\label{45}`, Theorem 3.5)**: Because
   $\genfrac{\{}{\}}{0pt}{}{k}{l}_f(f^n(\alpha_0))$ depends on $n = m + l$ for non-linear $f$, the
   moment series expands into `inv_quantumOpExp_mul_tsum_pow_div_quantumOpFactorial_mul_pow`. For
   $f(x) = x + c$ ($c > 0$), $\genfrac{\{}{\}}{0pt}{}{k}{l}_f$ is constant and $e_f^{-x} =
   (e_f^x)^{-1}$, recovering `genBellPoly_addRight_eq_quantumOpExp_neg_mul_tsum`. For
   `qTwoCharPerm` at $\alpha_0 = 0$, $x = 1$, $k = 2$, $\phi_{2, f}(1)(1) = 2$ differs from both
   $e_f^{-1} \sum ([n]_f(0))^2 / [n]_f(0)! > 2$ and $(e_f^1)^{-1} \sum ([n]_f(0))^2 / [n]_f(0)! =
   3$ (`genBellPoly_qTwoCharPerm_two_one_ne_dobinski_rhs`).
-/

@[expose] public section

namespace Papers.arxiv_2606_16647

/-! ### Quantum operator factorials -/

section QuantumOpFactorialRing

variable {R : Type*} [CommRing R]

/-- The quantum operator factorial $[n]_f(\alpha_0)! = \prod_{k = 1}^{n} [k]_f(\alpha_0)$
associated with `f : Equiv.Perm R`, vacuum eigenvalue `α₀ : R`, and index `n : ℕ`. -/
def quantumOpFactorial (f : Equiv.Perm R) (α₀ : R) (n : ℕ) : R :=
  ∏ k ∈ Finset.Icc 1 n, quantumOpFun f (k : ℤ) α₀

/-- Definitional unfolding of `Papers.arxiv_2606_16647.quantumOpFactorial`. -/
theorem quantumOpFactorial_def (f : Equiv.Perm R) (α₀ : R) (n : ℕ) :
    quantumOpFactorial f α₀ n = ∏ k ∈ Finset.Icc 1 n, quantumOpFun f (k : ℤ) α₀ := rfl

/-- Base evaluation $[0]_f(\alpha_0)! = 1$. -/
@[simp, grind =]
theorem quantumOpFactorial_zero (f : Equiv.Perm R) (α₀ : R) : quantumOpFactorial f α₀ 0 = 1 := by
  simp [quantumOpFactorial_def]

/-- Step recurrence $[n + 1]_f(\alpha_0)! = [n]_f(\alpha_0)! \cdot [n + 1]_f(\alpha_0)$. -/
theorem quantumOpFactorial_succ (f : Equiv.Perm R) (α₀ : R) (n : ℕ) :
    quantumOpFactorial f α₀ (n + 1) =
      quantumOpFactorial f α₀ n * quantumOpFun f ((n + 1 : ℕ) : ℤ) α₀ := by
  rw [quantumOpFactorial_def, quantumOpFactorial_def, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

/-- Degree-one evaluation $[1]_f(\alpha_0)! = [1]_f(\alpha_0)$. -/
@[simp, grind =]
theorem quantumOpFactorial_one (f : Equiv.Perm R) (α₀ : R) :
    quantumOpFactorial f α₀ 1 = quantumOpFun f 1 α₀ := by
  rw [quantumOpFactorial_succ, quantumOpFactorial_zero, Nat.cast_one, one_mul]

/-- Degree-two evaluation $[2]_f(\alpha_0)! = [1]_f(\alpha_0) \cdot [2]_f(\alpha_0)$. -/
theorem quantumOpFactorial_two (f : Equiv.Perm R) (α₀ : R) :
    quantumOpFactorial f α₀ 2 = quantumOpFun f 1 α₀ * quantumOpFun f 2 α₀ := by
  rw [quantumOpFactorial_succ, quantumOpFactorial_one]; rfl

/-- Compatibility of `quantumOpFactorial` with a ring homomorphism semiconjugating `f` to `f'`. -/
theorem map_quantumOpFactorial {S : Type*} [CommRing S] (ψ : R →+* S) {f : Equiv.Perm R}
    {f' : Equiv.Perm S} (hψ : Function.Semiconj ψ f f') (α₀ : R) (n : ℕ) :
    ψ (quantumOpFactorial f α₀ n) = quantumOpFactorial f' (ψ α₀) n := by
  rw [quantumOpFactorial_def, quantumOpFactorial_def, map_prod]
  exact Finset.prod_congr rfl fun k _ ↦ map_quantumOpFun ψ hψ (k : ℤ) α₀

/-- For `f = Equiv.addRight c`, $[n]_f(\alpha_0)! = c^n n!$ in any commutative ring `R`. -/
theorem quantumOpFactorial_addRight (c α₀ : R) (n : ℕ) :
    quantumOpFactorial (Equiv.addRight c) α₀ n = c ^ n * (n.factorial : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [quantumOpFactorial_succ, ih, quantumOpFun_charShift, Nat.factorial_succ, pow_succ,
      zsmul_eq_mul, Int.cast_natCast]
    push_cast; ring

/-- For the classical unit shift `f = Equiv.addRight 1`, $[n]_f(\alpha_0)! = n!$. -/
@[simp, grind =]
theorem quantumOpFactorial_addRight_one (α₀ : R) (n : ℕ) :
    quantumOpFactorial (Equiv.addRight (1 : R)) α₀ n = (n.factorial : R) := by
  rw [quantumOpFactorial_addRight, one_pow, one_mul]

/-- Evaluation of `quantumOpFactorial` at `classicalCharFun`. -/
@[simp, grind =]
theorem quantumOpFactorial_classicalCharFun (α₀ : R) (n : ℕ) :
    quantumOpFactorial (classicalCharFun : Equiv.Perm R) α₀ n = (n.factorial : R) := by
  rw [classicalCharFun_def, quantumOpFactorial_addRight_one]

/-- Product identity $[n - l]_f(\alpha_0)! \cdot ([n]_f(\alpha_0))_l = [n]_f(\alpha_0)!$ for
`l ≤ n` in any commutative ring `R`. -/
theorem quantumOpFactorial_mul_genDescFactorial_eq (f : Equiv.Perm R) (α₀ : R) {n l : ℕ}
    (hl : l ≤ n) :
    quantumOpFactorial f α₀ (n - l) * genDescFactorial f α₀ (n : ℤ) l =
      quantumOpFactorial f α₀ n := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hsub : n - l = (n - (l + 1)) + 1 := by omega
    have hcast : ((n - (l + 1) + 1 : ℕ) : ℤ) = (n : ℤ) - (l : ℤ) := by omega
    calc
      quantumOpFactorial f α₀ (n - (l + 1)) * genDescFactorial f α₀ (n : ℤ) (l + 1)
        = (quantumOpFactorial f α₀ (n - (l + 1)) *
            quantumOpFun f ((n - (l + 1) + 1 : ℕ) : ℤ) α₀) *
            genDescFactorial f α₀ (n : ℤ) l := by rw [genDescFactorial_succ, hcast]; ring
      _ = quantumOpFactorial f α₀ (n - l) * genDescFactorial f α₀ (n : ℤ) l := by
            rw [← quantumOpFactorial_succ, ← hsub]
      _ = quantumOpFactorial f α₀ n := ih (Nat.le_of_succ_le hl)

/-- Full-length generalized falling factorial identity $([n]_f(\alpha_0))_n = [n]_f(\alpha_0)!$. -/
theorem genDescFactorial_self (f : Equiv.Perm R) (α₀ : R) (n : ℕ) :
    genDescFactorial f α₀ (n : ℤ) n = quantumOpFactorial f α₀ n := by
  simpa using quantumOpFactorial_mul_genDescFactorial_eq f α₀ (le_refl n)

end QuantumOpFactorialRing

section QuantumOpFactorialField

variable {K : Type*} [Field K]

/-- Over a field `K`, if $[k]_f(\alpha_0) \ne 0$ for every $k \ge 1$, then $[n]_f(\alpha_0)! \ne 0$
for every `n : ℕ`. -/
theorem quantumOpFactorial_ne_zero_of_forall_ne_zero {f : Equiv.Perm K} {α₀ : K}
    (hne : ∀ k : ℕ, 1 ≤ k → quantumOpFun f (k : ℤ) α₀ ≠ 0) (n : ℕ) :
    quantumOpFactorial f α₀ n ≠ 0 := by
  rw [quantumOpFactorial_def]
  exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ hne k (Finset.mem_Icc.mp hk).1

/-- Quotient identity expressing $([n]_f(\alpha_0))_l / [n]_f(\alpha_0)!$ as
$1 / [n - l]_f(\alpha_0)!$ for $l \le n$ and $0$ for $n < l$ when all positive-index quantum
operator values are nonzero. -/
theorem genDescFactorial_div_quantumOpFactorial {f : Equiv.Perm K} {α₀ : K}
    (hne : ∀ k : ℕ, 1 ≤ k → quantumOpFun f (k : ℤ) α₀ ≠ 0) (n l : ℕ) :
    genDescFactorial f α₀ (n : ℤ) l / quantumOpFactorial f α₀ n =
      if l ≤ n then 1 / quantumOpFactorial f α₀ (n - l) else 0 := by
  split_ifs with hl
  · rw [div_eq_div_iff (quantumOpFactorial_ne_zero_of_forall_ne_zero hne n)
      (quantumOpFactorial_ne_zero_of_forall_ne_zero hne (n - l)), one_mul, mul_comm,
      quantumOpFactorial_mul_genDescFactorial_eq f α₀ hl]
  · rw [genDescFactorial_nat_eq_zero_of_lt f α₀ (Nat.lt_of_not_ge hl), zero_div]

end QuantumOpFactorialField

section QuantumOpFactorialReal

/-- Over `ℝ`, if $[k]_f(\alpha_0) > 0$ for all $k \ge 1$, then $[n]_f(\alpha_0)! > 0$. -/
theorem quantumOpFactorial_pos {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) (n : ℕ) :
    0 < quantumOpFactorial f α₀ n := by
  rw [quantumOpFactorial_def]
  exact Finset.prod_pos fun k hk ↦ hpos k (Finset.mem_Icc.mp hk).1

/-- Over `ℝ`, if $[k]_f(\alpha_0) > 0$ for all $k \ge 1$, then $[n]_f(\alpha_0)! \ne 0$. -/
theorem quantumOpFactorial_ne_zero {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) (n : ℕ) :
    quantumOpFactorial f α₀ n ≠ 0 :=
  (quantumOpFactorial_pos hpos n).ne'

end QuantumOpFactorialReal

/-! ### Quantum operator exponential function and global convergence -/

section QuantumOpExponential

/-- The real quantum operator exponential series
$e_f^x = \sum_{n = 0}^{\infty} x^n / [n]_f(\alpha_0)!$ associated with `f : Equiv.Perm ℝ` and
`α₀ : ℝ`. -/
noncomputable def quantumOpExp (f : Equiv.Perm ℝ) (α₀ : ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ n / quantumOpFactorial f α₀ n

/-- The complex quantum operator exponential series
$e_f^z = \sum_{n = 0}^{\infty} z^n / [n]_f(\alpha_0)!$ associated with `f : Equiv.Perm ℝ` and
`α₀ : ℝ`. -/
noncomputable def quantumOpExpComplex (f : Equiv.Perm ℝ) (α₀ : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / ((quantumOpFactorial f α₀ n : ℝ) : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2606_16647.quantumOpExp`. -/
theorem quantumOpExp_def (f : Equiv.Perm ℝ) (α₀ x : ℝ) :
    quantumOpExp f α₀ x = ∑' n : ℕ, x ^ n / quantumOpFactorial f α₀ n := rfl

/-- Definitional unfolding of `Papers.arxiv_2606_16647.quantumOpExpComplex`. -/
theorem quantumOpExpComplex_def (f : Equiv.Perm ℝ) (α₀ : ℝ) (z : ℂ) :
    quantumOpExpComplex f α₀ z = ∑' n : ℕ, z ^ n / ((quantumOpFactorial f α₀ n : ℝ) : ℂ) := rfl

/-- Evaluation $e_f^0 = 1$ of `quantumOpExp` at `0`. -/
@[simp, grind =]
theorem quantumOpExp_zero (f : Equiv.Perm ℝ) (α₀ : ℝ) : quantumOpExp f α₀ 0 = 1 := by
  rw [quantumOpExp_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- Evaluation $e_f^0 = 1$ of `quantumOpExpComplex` at `0`. -/
@[simp, grind =]
theorem quantumOpExpComplex_zero (f : Equiv.Perm ℝ) (α₀ : ℝ) :
    quantumOpExpComplex f α₀ 0 = 1 := by
  rw [quantumOpExpComplex_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- Restriction of `quantumOpExpComplex` to the real axis agrees with `quantumOpExp`. -/
theorem quantumOpExpComplex_ofReal (f : Equiv.Perm ℝ) (α₀ x : ℝ) :
    quantumOpExpComplex f α₀ (x : ℂ) = (quantumOpExp f α₀ x : ℂ) := by
  rw [quantumOpExpComplex_def, quantumOpExp_def]
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_div]
  exact (Complex.ofReal_tsum _).symm

/-- For `f = Equiv.addRight c`, $e_f^x = \exp(x / c)$. -/
theorem quantumOpExp_addRight (c α₀ x : ℝ) :
    quantumOpExp (Equiv.addRight c) α₀ x = Real.exp (x / c) := by
  rw [quantumOpExp_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact tsum_congr fun n ↦ by rw [quantumOpFactorial_addRight, div_pow, div_mul_eq_div_div]

/-- Classical specialization $e_{x \mapsto x + 1}^y = \exp(y)$ on `ℝ`. -/
@[simp, grind =]
theorem quantumOpExp_addRight_one (α₀ x : ℝ) :
    quantumOpExp (Equiv.addRight (1 : ℝ)) α₀ x = Real.exp x := by
  rw [quantumOpExp_addRight, div_one]

/-- Evaluation of `quantumOpExp` at `classicalCharFun`. -/
@[simp, grind =]
theorem quantumOpExp_classicalCharFun (α₀ x : ℝ) :
    quantumOpExp (classicalCharFun : Equiv.Perm ℝ) α₀ x = Real.exp x := by
  rw [classicalCharFun_def, quantumOpExp_addRight_one]

/-- Classical specialization $e_{x \mapsto x + 1}^z = \exp(z)$ on `ℂ`. -/
@[simp, grind =]
theorem quantumOpExpComplex_addRight_one (α₀ : ℝ) (z : ℂ) :
    quantumOpExpComplex (Equiv.addRight (1 : ℝ)) α₀ z = Complex.exp z := by
  rw [quantumOpExpComplex_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  exact tsum_congr fun n ↦ by simp

/-- Evaluation of `quantumOpExpComplex` at `classicalCharFun`. -/
@[simp, grind =]
theorem quantumOpExpComplex_classicalCharFun (α₀ : ℝ) (z : ℂ) :
    quantumOpExpComplex (classicalCharFun : Equiv.Perm ℝ) α₀ z = Complex.exp z := by
  rw [classicalCharFun_def, quantumOpExpComplex_addRight_one]

/-- For positive quantum integers, `0 ≤ x`, and a summable exponential series, $1 \le e_f^x$. -/
theorem one_le_quantumOpExp {f : Equiv.Perm ℝ} {α₀ x : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) (hx : 0 ≤ x)
    (hsum : Summable (fun n : ℕ ↦ x ^ n / quantumOpFactorial f α₀ n)) :
    1 ≤ quantumOpExp f α₀ x := by
  rw [quantumOpExp_def]
  have h0 : (x ^ 0 / quantumOpFactorial f α₀ 0 : ℝ) = 1 := by simp
  rw [← h0]
  exact hsum.le_tsum 0 fun n _ ↦ div_nonneg (pow_nonneg hx n) (quantumOpFactorial_pos hpos n).le

/-- Positivity $0 < e_f^x$ when $[k]_f(\alpha_0) > 0$ for $k \ge 1$, `0 ≤ x`, and the defining
series is summable. -/
theorem quantumOpExp_pos {f : Equiv.Perm ℝ} {α₀ x : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) (hx : 0 ≤ x)
    (hsum : Summable (fun n : ℕ ↦ x ^ n / quantumOpFactorial f α₀ n)) :
    0 < quantumOpExp f α₀ x :=
  lt_of_lt_of_le zero_lt_one (one_le_quantumOpExp hpos hx hsum)

/-- Non-vanishing $e_f^x \ne 0$ when $[k]_f(\alpha_0) > 0$ for $k \ge 1$, `0 ≤ x`, and the defining
series is summable. -/
theorem quantumOpExp_ne_zero {f : Equiv.Perm ℝ} {α₀ x : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) (hx : 0 ≤ x)
    (hsum : Summable (fun n : ℕ ↦ x ^ n / quantumOpFactorial f α₀ n)) :
    quantumOpExp f α₀ x ≠ 0 :=
  (quantumOpExp_pos hpos hx hsum).ne'

/-- Index-shift summability: if $[k]_f(\alpha_0) > 0$ for $k \ge 1$ and
$\sum x^n / [n]_f(\alpha_0)!$ is summable, then
$\sum \frac{x^n}{[n]_f(\alpha_0)!} [n]_f(\alpha_0)$ is summable. -/
theorem summable_pow_div_quantumOpFactorial_mul_quantumOpFun {f : Equiv.Perm ℝ} {α₀ x : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀)
    (hsum : Summable (fun n : ℕ ↦ x ^ n / quantumOpFactorial f α₀ n)) :
    Summable (fun n : ℕ ↦ x ^ n / quantumOpFactorial f α₀ n * quantumOpFun f (n : ℤ) α₀) := by
  rw [← summable_nat_add_iff 1]
  refine (hsum.mul_left x).congr fun m ↦ ?_
  have hm : quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀ ≠ 0 := (hpos (m + 1) (Nat.succ_pos m)).ne'
  rw [pow_succ, quantumOpFactorial_succ]
  field_simp [hm, quantumOpFactorial_ne_zero hpos m]

/-- Index-shift first-moment identity: whenever $[k]_f(\alpha_0) > 0$ for $k \ge 1$ and
$\sum x^n / [n]_f(\alpha_0)!$ is summable,
$$\sum_{n = 0}^{\infty} \frac{x^n}{[n]_f(\alpha_0)!} [n]_f(\alpha_0) = x e_f^x.$$ -/
theorem tsum_pow_div_quantumOpFactorial_mul_quantumOpFun {f : Equiv.Perm ℝ} {α₀ x : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀)
    (hsum : Summable (fun n : ℕ ↦ x ^ n / quantumOpFactorial f α₀ n)) :
    (∑' n : ℕ, x ^ n / quantumOpFactorial f α₀ n * quantumOpFun f (n : ℤ) α₀) =
      x * quantumOpExp f α₀ x := by
  have hsum1 := summable_pow_div_quantumOpFactorial_mul_quantumOpFun hpos hsum
  rw [← hsum1.sum_add_tsum_nat_add 1, Finset.sum_range_one, Nat.cast_zero, quantumOpFun_zero,
    mul_zero, zero_add, quantumOpExp_def, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hm : quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀ ≠ 0 := (hpos (m + 1) (Nat.succ_pos m)).ne'
  rw [pow_succ, quantumOpFactorial_succ]
  field_simp [hm, quantumOpFactorial_ne_zero hpos m]

/-- Global real convergence: if $[k]_f(\alpha_0) > 0$ for $k \ge 1$ and
$[n]_f(\alpha_0) \to +\infty$, then $\sum_{n = 0}^{\infty} x^n / [n]_f(\alpha_0)!$ is summable for
every `x : ℝ`. -/
theorem summable_pow_div_quantumOpFactorial_of_tendsto_atTop {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀)
    (htend : Filter.Tendsto (fun n : ℕ ↦ quantumOpFun f (n : ℤ) α₀) Filter.atTop Filter.atTop)
    (x : ℝ) :
    Summable (fun n : ℕ ↦ x ^ n / quantumOpFactorial f α₀ n) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 2 * ‖x‖ ≤ quantumOpFun f ((n + 1 : ℕ) : ℤ) α₀ :=
    (htend.comp (Filter.tendsto_add_atTop_nat 1)).eventually_ge_atTop (2 * ‖x‖)
  filter_upwards [hev] with n hn
  have hqn_pos : 0 < quantumOpFun f ((n + 1 : ℕ) : ℤ) α₀ := hpos (n + 1) (Nat.succ_pos n)
  have hfn_pos : 0 < quantumOpFactorial f α₀ n := quantumOpFactorial_pos hpos n
  rw [pow_succ, quantumOpFactorial_succ, ← div_div, norm_div, Real.norm_of_nonneg hqn_pos.le,
    norm_div, norm_mul, norm_div, Real.norm_of_nonneg hfn_pos.le, div_le_iff₀ hqn_pos]
  calc
    ‖x ^ n‖ * ‖x‖ / quantumOpFactorial f α₀ n
      = 1 / 2 * (‖x ^ n‖ / quantumOpFactorial f α₀ n) * (2 * ‖x‖) := by ring
    _ ≤ 1 / 2 * (‖x ^ n‖ / quantumOpFactorial f α₀ n) *
          quantumOpFun f ((n + 1 : ℕ) : ℤ) α₀ := mul_le_mul_of_nonneg_left hn (by positivity)

/-- Global complex convergence: if $[k]_f(\alpha_0) > 0$ for $k \ge 1$ and
$[n]_f(\alpha_0) \to +\infty$, then $\sum_{n = 0}^{\infty} z^n / [n]_f(\alpha_0)!$ is summable for
every `z : ℂ`. -/
theorem summable_complex_pow_div_quantumOpFactorial_of_tendsto_atTop {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀)
    (htend : Filter.Tendsto (fun n : ℕ ↦ quantumOpFun f (n : ℤ) α₀) Filter.atTop Filter.atTop)
    (z : ℂ) :
    Summable (fun n : ℕ ↦ z ^ n / ((quantumOpFactorial f α₀ n : ℝ) : ℂ)) := by
  refine Summable.of_norm ?_
  refine (summable_pow_div_quantumOpFactorial_of_tendsto_atTop hpos htend ‖z‖).congr fun n ↦ ?_
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (quantumOpFactorial_pos hpos n).le]

/-- Global moment convergence: if $[j]_f(\alpha_0) > 0$ for $j \ge 1$,
$[n]_f(\alpha_0) \to +\infty$, and $[n + 1]_f(\alpha_0) \le C [n]_f(\alpha_0)$ for $n \ge 1$, then
$\sum_{n = 0}^{\infty} \frac{x^n}{[n]_f(\alpha_0)!} ([n]_f(\alpha_0))^k$ is summable for every
`x : ℝ` and `k : ℕ`. -/
theorem summable_pow_div_quantumOpFactorial_mul_pow_of_tendsto_atTop {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ j : ℕ, 1 ≤ j → 0 < quantumOpFun f (j : ℤ) α₀)
    (htend : Filter.Tendsto (fun n : ℕ ↦ quantumOpFun f (n : ℤ) α₀) Filter.atTop Filter.atTop)
    (hratio : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      quantumOpFun f ((n + 1 : ℕ) : ℤ) α₀ ≤ C * quantumOpFun f (n : ℤ) α₀)
    (x : ℝ) (k : ℕ) :
    Summable (fun n : ℕ ↦ x ^ n / quantumOpFactorial f α₀ n * quantumOpFun f (n : ℤ) α₀ ^ k) := by
  obtain ⟨C, hC⟩ := hratio
  set C' : ℝ := max C 1
  have hC' : ∀ n : ℕ, 1 ≤ n →
      quantumOpFun f ((n + 1 : ℕ) : ℤ) α₀ ≤ C' * quantumOpFun f (n : ℤ) α₀ := fun n hn ↦
    (hC n hn).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (hpos n hn).le)
  have habs : ∀ y : ℝ, 0 ≤ y → ∀ r : ℕ,
      Summable (fun n : ℕ ↦ y ^ n / quantumOpFactorial f α₀ n * quantumOpFun f (n : ℤ) α₀ ^ r) := by
    intro y hy r
    induction r with
    | zero => simpa using summable_pow_div_quantumOpFactorial_of_tendsto_atTop hpos htend y
    | succ r ih =>
      rw [← summable_nat_add_iff 2]
      have ih_shift : Summable (fun m : ℕ ↦
          (y * C' ^ r) * (y ^ (m + 1) / quantumOpFactorial f α₀ (m + 1) *
            quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀ ^ r)) :=
        ((summable_nat_add_iff 1).mpr ih).mul_left (y * C' ^ r)
      refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) ih_shift
      · exact mul_nonneg (div_nonneg (pow_nonneg hy _) (quantumOpFactorial_pos hpos _).le)
          (pow_nonneg (hpos (m + 2) (by omega)).le _)
      · have hq2_pos : 0 < quantumOpFun f ((m + 2 : ℕ) : ℤ) α₀ := hpos (m + 2) (by omega)
        have hcancel : y ^ (m + 2) / quantumOpFactorial f α₀ (m + 2) *
            quantumOpFun f ((m + 2 : ℕ) : ℤ) α₀ ^ (r + 1) =
            y * (y ^ (m + 1) / quantumOpFactorial f α₀ (m + 1)) *
              quantumOpFun f ((m + 2 : ℕ) : ℤ) α₀ ^ r := by
          rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ y (m + 1),
            quantumOpFactorial_succ f α₀ (m + 1), pow_succ _ r]
          field_simp [hq2_pos.ne', quantumOpFactorial_ne_zero hpos (m + 1)]
        rw [hcancel]
        have hpow_le : quantumOpFun f ((m + 2 : ℕ) : ℤ) α₀ ^ r ≤
            (C' * quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) ^ r :=
          pow_le_pow_left₀ hq2_pos.le (hC' (m + 1) (Nat.succ_pos m)) r
        have hnonneg : 0 ≤ y * (y ^ (m + 1) / quantumOpFactorial f α₀ (m + 1)) :=
          mul_nonneg hy (div_nonneg (pow_nonneg hy _) (quantumOpFactorial_pos hpos _).le)
        calc
          y * (y ^ (m + 1) / quantumOpFactorial f α₀ (m + 1)) *
              quantumOpFun f ((m + 2 : ℕ) : ℤ) α₀ ^ r
            ≤ y * (y ^ (m + 1) / quantumOpFactorial f α₀ (m + 1)) *
                (C' * quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) ^ r :=
              mul_le_mul_of_nonneg_left hpow_le hnonneg
          _ = (y * C' ^ r) * (y ^ (m + 1) / quantumOpFactorial f α₀ (m + 1) *
                quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀ ^ r) := by rw [mul_pow]; ring
  refine Summable.of_norm_bounded (habs ‖x‖ (norm_nonneg x) k) fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp
  · have hqn : 0 < quantumOpFun f (n : ℤ) α₀ := hpos n (Nat.pos_of_ne_zero hn)
    rw [norm_mul, norm_div, norm_pow, norm_pow,
      Real.norm_of_nonneg (quantumOpFactorial_pos hpos n).le, Real.norm_of_nonneg hqn.le]

/-- Sharpness of the bounded consecutive growth ratio hypothesis at $k = 2$: there exists
`f : Equiv.Perm ℝ` with $[n]_f(0) > 0$ for all $n \ge 1$ and $[n]_f(0) \to +\infty$ such that
$\sum_{n = 0}^{\infty} \frac{1}{[n]_f(0)!} ([n]_f(0))^2$ is not summable. -/
theorem exists_perm_tendsto_atTop_not_summable_second_moment :
    ∃ f : Equiv.Perm ℝ,
      (∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) 0) ∧
      Filter.Tendsto (fun n : ℕ ↦ quantumOpFun f (n : ℤ) 0) Filter.atTop Filter.atTop ∧
      ¬ Summable (fun n : ℕ ↦ (1 : ℝ) ^ n / quantumOpFactorial f 0 n *
        quantumOpFun f (n : ℤ) 0 ^ 2) := by
  classical
  let g : ℤ → ℝ := fun z ↦
    match z with
    | Int.ofNat n => (2 : ℝ) ^ (3 ^ n) - 2
    | Int.negSucc m => -((m + 1 : ℕ) : ℝ)
  have hg_inj : Function.Injective g := StrictMono.injective fun a b hab ↦ by
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        dsimp [g]
        exact sub_lt_sub_right (pow_lt_pow_right₀ (by norm_num)
          (Nat.pow_lt_pow_right (by norm_num) (Int.ofNat_lt.mp hab))) 2
      | negSucc n =>
        exact absurd hab (not_lt.mpr
          ((Int.negSucc_lt_zero n).le.trans (Int.natCast_nonneg m)))
    | negSucc m =>
      cases b with
      | ofNat n =>
        dsimp [g]
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (3 ^ n) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (Nat.one_le_pow n 3 (by norm_num))
        linarith [show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity]
      | negSucc n =>
        have hnm : n < m := by omega
        dsimp [g]
        have hcast : ((n + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_lt_succ hnm
        linarith
  let eRange : ℤ ≃ Set.range g := Equiv.ofInjective g hg_inj
  let f : Equiv.Perm ℝ :=
    { toFun := fun x ↦ if hx : x ∈ Set.range g then g (eRange.symm ⟨x, hx⟩ + 1) else x
      invFun := fun x ↦ if hx : x ∈ Set.range g then g (eRange.symm ⟨x, hx⟩ - 1) else x
      left_inv := fun x ↦ by
        dsimp only
        split_ifs with hx hx'
        · have heq : eRange.symm ⟨g (eRange.symm ⟨x, hx⟩ + 1), hx'⟩ = eRange.symm ⟨x, hx⟩ + 1 :=
            hg_inj (Subtype.ext_iff.mp (eRange.apply_symm_apply _))
          rw [heq, add_sub_cancel_right]
          exact Subtype.ext_iff.mp (eRange.apply_symm_apply ⟨x, hx⟩)
        · exact absurd ⟨_, rfl⟩ hx'
        · rfl
      right_inv := fun x ↦ by
        dsimp only
        split_ifs with hx hx'
        · have heq : eRange.symm ⟨g (eRange.symm ⟨x, hx⟩ - 1), hx'⟩ = eRange.symm ⟨x, hx⟩ - 1 :=
            hg_inj (Subtype.ext_iff.mp (eRange.apply_symm_apply _))
          rw [heq, sub_add_cancel]
          exact Subtype.ext_iff.mp (eRange.apply_symm_apply ⟨x, hx⟩)
        · exact absurd ⟨_, rfl⟩ hx'
        · rfl }
  have hf_iter : ∀ n : ℕ, (f ^ (n : ℤ)) 0 = g (n : ℤ) := by
    intro n
    induction n with
    | zero => simp [g]
    | succ n ih =>
      have hz : g (n : ℤ) ∈ Set.range g := ⟨n, rfl⟩
      have hsymm : eRange.symm ⟨g (n : ℤ), hz⟩ = (n : ℤ) :=
        hg_inj (Subtype.ext_iff.mp (eRange.apply_symm_apply ⟨g (n : ℤ), hz⟩))
      have hstep : (f ^ ((n + 1 : ℕ) : ℤ)) 0 = f ((f ^ (n : ℤ)) 0) := by
        rw [Nat.cast_succ, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rw [hstep, ih, Nat.cast_succ]
      change (if hx : g (n : ℤ) ∈ Set.range g then g (eRange.symm ⟨g (n : ℤ), hx⟩ + 1)
        else g (n : ℤ)) = g ((n : ℤ) + 1)
      simp only [hz, ↓reduceDIte, hsymm]
  have hq_eq : ∀ n : ℕ, quantumOpFun f (n : ℤ) 0 = (2 : ℝ) ^ (3 ^ n) - 2 := fun n ↦ by
    rw [quantumOpFun_def, hf_iter n, sub_zero]
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) 0 := fun k hk ↦ by
    rw [hq_eq k]
    have h3 : 3 ≤ 3 ^ k := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 3) hk
    have h2 : (8 : ℝ) ≤ (2 : ℝ) ^ (3 ^ k) := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ (3 ^ k) := pow_le_pow_right₀ (by norm_num) h3
    linarith
  have htend : Filter.Tendsto (fun n : ℕ ↦ quantumOpFun f (n : ℤ) 0) Filter.atTop Filter.atTop := by
    simp_rw [hq_eq]
    exact Filter.tendsto_atTop_add_const_right Filter.atTop (-2 : ℝ)
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 3)))
  refine ⟨f, hpos, htend, fun hsum ↦ ?_⟩
  have hfact_le : ∀ m : ℕ, quantumOpFactorial f 0 m ≤ (2 : ℝ) ^ (3 ^ (m + 1) - 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hqm1_pos : 0 ≤ (2 : ℝ) ^ (3 ^ (m + 1)) - 2 := by
        simpa only [hq_eq (m + 1)] using (hpos (m + 1) (Nat.succ_pos m)).le
      have hpow_le : (3 ^ (m + 1) - 1) + 3 ^ (m + 1) ≤ 3 ^ (m + 2) - 1 := by
        have := Nat.one_le_pow (m + 1) 3 (by norm_num); rw [pow_succ' 3 (m + 1)]; omega
      rw [quantumOpFactorial_succ, hq_eq (m + 1)]
      calc
        quantumOpFactorial f 0 m * ((2 : ℝ) ^ (3 ^ (m + 1)) - 2)
          ≤ (2 : ℝ) ^ (3 ^ (m + 1) - 1) * (2 : ℝ) ^ (3 ^ (m + 1)) :=
            mul_le_mul ih (by linarith) hqm1_pos (by positivity)
        _ = (2 : ℝ) ^ ((3 ^ (m + 1) - 1) + 3 ^ (m + 1)) := (pow_add _ _ _).symm
        _ ≤ (2 : ℝ) ^ (3 ^ (m + 2) - 1) := pow_le_pow_right₀ (by norm_num) hpow_le
  have hterm_ge_one : ∀ m : ℕ,
      (1 : ℝ) ≤ (1 : ℝ) ^ (m + 1) / quantumOpFactorial f 0 (m + 1) *
        quantumOpFun f ((m + 1 : ℕ) : ℤ) 0 ^ 2 := fun m ↦ by
    have hq_pos := hpos (m + 1) (Nat.succ_pos m)
    have hfm_pos := quantumOpFactorial_pos hpos m
    have hcancel : (1 : ℝ) ^ (m + 1) / quantumOpFactorial f 0 (m + 1) *
        quantumOpFun f ((m + 1 : ℕ) : ℤ) 0 ^ 2 =
        quantumOpFun f ((m + 1 : ℕ) : ℤ) 0 / quantumOpFactorial f 0 m := by
      rw [one_pow, quantumOpFactorial_succ, sq]; field_simp [hq_pos.ne', hfm_pos.ne']
    rw [hcancel, one_le_div hfm_pos]
    refine (hfact_le m).trans ?_
    rw [hq_eq (m + 1)]
    have h3 : 3 ≤ 3 ^ (m + 1) := by
      simpa using Nat.pow_le_pow_right (by norm_num : 0 < 3) (Nat.succ_pos m)
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (3 ^ (m + 1) - 1) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (3 ^ (m + 1) - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow2 : (2 : ℝ) ^ (3 ^ (m + 1)) = 2 * (2 : ℝ) ^ (3 ^ (m + 1) - 1) := by
      conv_lhs => rw [show 3 ^ (m + 1) = (3 ^ (m + 1) - 1) + 1 by omega]
      rw [pow_succ']
    linarith
  obtain ⟨m, hm⟩ := (((summable_nat_add_iff 1).mpr hsum).tendsto_atTop_zero.eventually
    (gt_mem_nhds zero_lt_one)).exists
  linarith [hterm_ge_one m]

end QuantumOpExponential

/-! ### Generalized Dobiński series identity -/

section GeneralizedDobinski

private lemma hasSum_stirling_descFactorial_term {f : Equiv.Perm ℝ} {α₀ x : ℝ}
    (hpos : ∀ j : ℕ, 1 ≤ j → 0 < quantumOpFun f (j : ℤ) α₀) (k l : ℕ)
    (hl_sum : Summable (fun m : ℕ ↦ x ^ m / quantumOpFactorial f α₀ m *
      genStirlingSecond f k l ((f ^ ((m + l : ℕ) : ℤ)) α₀))) :
    HasSum (fun n : ℕ ↦ x ^ n / quantumOpFactorial f α₀ n *
        (genStirlingSecond f k l ((f ^ (n : ℤ)) α₀) * genDescFactorial f α₀ (n : ℤ) l))
      (x ^ l * ∑' m : ℕ, x ^ m / quantumOpFactorial f α₀ m *
        genStirlingSecond f k l ((f ^ ((m + l : ℕ) : ℤ)) α₀)) := by
  have hzero_prefix : ∑ i ∈ Finset.range l,
      x ^ i / quantumOpFactorial f α₀ i *
        (genStirlingSecond f k l ((f ^ (i : ℤ)) α₀) * genDescFactorial f α₀ (i : ℤ) l) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [genDescFactorial_nat_eq_zero_of_lt f α₀ (Finset.mem_range.mp hi), mul_zero, mul_zero]
  rw [← hasSum_nat_add_iff' l, hzero_prefix, sub_zero]
  refine (hl_sum.hasSum.mul_left (x ^ l)).congr_fun fun m ↦ ?_
  have hquot := genDescFactorial_div_quantumOpFactorial (fun j hj ↦ (hpos j hj).ne') (m + l) l
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hquot
  calc
    x ^ (m + l) / quantumOpFactorial f α₀ (m + l) *
        (genStirlingSecond f k l ((f ^ ((m + l : ℕ) : ℤ)) α₀) *
          genDescFactorial f α₀ ((m + l : ℕ) : ℤ) l)
      = x ^ (m + l) * (genDescFactorial f α₀ ((m + l : ℕ) : ℤ) l /
          quantumOpFactorial f α₀ (m + l)) *
          genStirlingSecond f k l ((f ^ ((m + l : ℕ) : ℤ)) α₀) := by ring
    _ = x ^ (m + l) * (1 / quantumOpFactorial f α₀ m) *
          genStirlingSecond f k l ((f ^ ((m + l : ℕ) : ℤ)) α₀) := by rw [hquot]
    _ = x ^ l * (x ^ m / quantumOpFactorial f α₀ m *
          genStirlingSecond f k l ((f ^ ((m + l : ℕ) : ℤ)) α₀)) := by rw [pow_add]; ring

/-- Summability of each shifted generalized Stirling series for $0 \le l \le k$ implies summability
of $\sum_{n = 0}^{\infty} \frac{x^n}{[n]_f(\alpha_0)!} ([n]_f(\alpha_0))^k$. -/
theorem summable_pow_div_quantumOpFactorial_mul_pow_of_summable_genStirlingSecond
    {f : Equiv.Perm ℝ} {α₀ x : ℝ} {k : ℕ}
    (hpos : ∀ j : ℕ, 1 ≤ j → 0 < quantumOpFun f (j : ℤ) α₀)
    (hsum_stirling : ∀ l ∈ Finset.range (k + 1),
      Summable (fun m : ℕ ↦ x ^ m / quantumOpFactorial f α₀ m *
        genStirlingSecond f k l ((f ^ ((m + l : ℕ) : ℤ)) α₀))) :
    Summable (fun n : ℕ ↦ x ^ n / quantumOpFactorial f α₀ n * quantumOpFun f (n : ℤ) α₀ ^ k) := by
  have hsum_fin := hasSum_sum fun l hl ↦
    hasSum_stirling_descFactorial_term hpos k l (hsum_stirling l hl)
  refine hsum_fin.summable.congr fun n ↦ ?_
  rw [← Finset.mul_sum, ← quantumOpFun_nat_pow_eq_sum_genStirlingSecond_mul_genDescFactorial]

/-- Generalized Dobiński series identity (unnormalized form): whenever $[j]_f(\alpha_0) > 0$ for
$j \ge 1$ and each shifted generalized Stirling series for $0 \le l \le k$ is summable,
$$\sum_{n = 0}^{\infty} \frac{x^n}{[n]_f(\alpha_0)!} ([n]_f(\alpha_0))^k =
  \sum_{l = 0}^{k} x^l \sum_{m = 0}^{\infty} \frac{x^m}{[m]_f(\alpha_0)!}
    \genfrac{\{}{\}}{0pt}{}{k}{l}_f\bigl(f^{m + l}(\alpha_0)\bigr).$$ -/
theorem tsum_pow_div_quantumOpFactorial_mul_pow {f : Equiv.Perm ℝ} {α₀ x : ℝ} {k : ℕ}
    (hpos : ∀ j : ℕ, 1 ≤ j → 0 < quantumOpFun f (j : ℤ) α₀)
    (hsum_stirling : ∀ l ∈ Finset.range (k + 1),
      Summable (fun m : ℕ ↦ x ^ m / quantumOpFactorial f α₀ m *
        genStirlingSecond f k l ((f ^ ((m + l : ℕ) : ℤ)) α₀))) :
    (∑' n : ℕ, x ^ n / quantumOpFactorial f α₀ n * quantumOpFun f (n : ℤ) α₀ ^ k) =
      ∑ l ∈ Finset.range (k + 1),
        x ^ l * ∑' m : ℕ, x ^ m / quantumOpFactorial f α₀ m *
          genStirlingSecond f k l ((f ^ ((m + l : ℕ) : ℤ)) α₀) := by
  have hsum_fin := hasSum_sum fun l hl ↦
    hasSum_stirling_descFactorial_term hpos k l (hsum_stirling l hl)
  have hcongr : (fun n : ℕ ↦ ∑ l ∈ Finset.range (k + 1), x ^ n / quantumOpFactorial f α₀ n *
      (genStirlingSecond f k l ((f ^ (n : ℤ)) α₀) * genDescFactorial f α₀ (n : ℤ) l)) =
      fun n : ℕ ↦ x ^ n / quantumOpFactorial f α₀ n * quantumOpFun f (n : ℤ) α₀ ^ k := by
    ext n
    rw [← Finset.mul_sum, ← quantumOpFun_nat_pow_eq_sum_genStirlingSecond_mul_genDescFactorial]
  rw [← hcongr]
  exact hsum_fin.tsum_eq

/-- Normalized generalized Dobiński series identity: whenever $[j]_f(\alpha_0) > 0$ for $j \ge 1$
and each shifted generalized Stirling series for $0 \le l \le k$ is summable,
$$(e_f^x)^{-1} \sum_{n = 0}^{\infty} \frac{x^n}{[n]_f(\alpha_0)!} ([n]_f(\alpha_0))^k =
  \sum_{l = 0}^{k} x^l \left((e_f^x)^{-1} \sum_{m = 0}^{\infty} \frac{x^m}{[m]_f(\alpha_0)!}
    \genfrac{\{}{\}}{0pt}{}{k}{l}_f\bigl(f^{m + l}(\alpha_0)\bigr)\right).$$ -/
theorem inv_quantumOpExp_mul_tsum_pow_div_quantumOpFactorial_mul_pow
    {f : Equiv.Perm ℝ} {α₀ x : ℝ} {k : ℕ}
    (hpos : ∀ j : ℕ, 1 ≤ j → 0 < quantumOpFun f (j : ℤ) α₀)
    (hsum_stirling : ∀ l ∈ Finset.range (k + 1),
      Summable (fun m : ℕ ↦ x ^ m / quantumOpFactorial f α₀ m *
        genStirlingSecond f k l ((f ^ ((m + l : ℕ) : ℤ)) α₀))) :
    (quantumOpExp f α₀ x)⁻¹ *
        (∑' n : ℕ, x ^ n / quantumOpFactorial f α₀ n * quantumOpFun f (n : ℤ) α₀ ^ k) =
      ∑ l ∈ Finset.range (k + 1),
        x ^ l * ((quantumOpExp f α₀ x)⁻¹ *
          ∑' m : ℕ, x ^ m / quantumOpFactorial f α₀ m *
            genStirlingSecond f k l ((f ^ ((m + l : ℕ) : ℤ)) α₀)) := by
  rw [tsum_pow_div_quantumOpFactorial_mul_pow hpos hsum_stirling, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma genStirlingSecond_iter_nonneg_and_le {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ j : ℕ, 1 ≤ j → 0 < quantumOpFun f (j : ℤ) α₀)
    (hmono : Monotone (fun n : ℕ ↦ quantumOpFun f (n : ℤ) α₀)) :
    ∀ k l s : ℕ, k ≤ s →
      0 ≤ genStirlingSecond f k l ((f ^ (s : ℤ)) α₀) ∧
        genStirlingSecond f k l ((f ^ (s : ℤ)) α₀) ≤
          (2 * (1 + quantumOpFun f (s : ℤ) α₀)) ^ k := by
  have hqs_nonneg : ∀ s : ℕ, 0 ≤ quantumOpFun f (s : ℤ) α₀ := fun s ↦ by
    cases s with | zero => simp | succ s => exact (hpos (s + 1) (Nat.succ_pos s)).le
  have hsec : ∀ r s : ℕ, r ≤ s →
      0 ≤ quantumOpFunSecond f (r : ℤ) ((f ^ (s : ℤ)) α₀) ∧
        quantumOpFunSecond f (r : ℤ) ((f ^ (s : ℤ)) α₀) ≤ quantumOpFun f (s : ℤ) α₀ := by
    intro r s hrs
    have hdiff := (quantumOpFun_sub_quantumOpFun_sub f α₀ (s : ℤ) (r : ℤ)).symm
    rw [(Int.ofNat_sub hrs).symm] at hdiff
    rw [hdiff]
    exact ⟨sub_nonneg.mpr (hmono (Nat.sub_le s r)), sub_le_self _ (hqs_nonneg (s - r))⟩
  intro k
  induction k with
  | zero => intro l s _; cases l <;> simp
  | succ k ih =>
    intro l s hks
    have hbase_nonneg : 0 ≤ 2 * (1 + quantumOpFun f (s : ℤ) α₀) := by linarith [hqs_nonneg s]
    cases l with
    | zero => exact ⟨by simp, by positivity⟩
    | succ l =>
      rcases lt_or_ge k l with hlt | hle
      · rw [genStirlingSecond_eq_zero_of_lt f (Nat.succ_lt_succ hlt)]
        exact ⟨le_rfl, by positivity⟩
      · obtain ⟨h0_l, hle_l⟩ := ih l s (Nat.le_of_succ_le hks)
        obtain ⟨h0_l1, hle_l1⟩ := ih (l + 1) s (Nat.le_of_succ_le hks)
        obtain ⟨hsec0, hsec_le⟩ := hsec (l + 1) s ((Nat.succ_le_succ hle).trans hks)
        rw [genStirlingSecond_succ_succ]
        refine ⟨add_nonneg h0_l (mul_nonneg hsec0 h0_l1), ?_⟩
        set B : ℝ := (2 * (1 + quantumOpFun f (s : ℤ) α₀)) ^ k
        have hB : 0 ≤ B := pow_nonneg hbase_nonneg k
        calc
          genStirlingSecond f k l ((f ^ (s : ℤ)) α₀) +
              quantumOpFunSecond f ((l + 1 : ℕ) : ℤ) ((f ^ (s : ℤ)) α₀) *
                genStirlingSecond f k (l + 1) ((f ^ (s : ℤ)) α₀)
            ≤ B + quantumOpFun f (s : ℤ) α₀ * B :=
              add_le_add hle_l (mul_le_mul hsec_le hle_l1 h0_l1 (hqs_nonneg s))
          _ = (1 + quantumOpFun f (s : ℤ) α₀) * B := by ring
          _ ≤ (2 * (1 + quantumOpFun f (s : ℤ) α₀)) * B := by nlinarith [hqs_nonneg s, hB]
          _ = (2 * (1 + quantumOpFun f (s : ℤ) α₀)) ^ (k + 1) := by rw [pow_succ']

/-- Automatic summability of shifted generalized Stirling series: if $[j]_f(\alpha_0) > 0$ for
$j \ge 1$, $n \mapsto [n]_f(\alpha_0)$ is monotone and tends to $+\infty$, and consecutive quantum
integers have bounded growth ratio, then $\sum_{m = 0}^{\infty} \frac{x^m}{[m]_f(\alpha_0)!}
\genfrac{\{}{\}}{0pt}{}{k}{l}_f(f^{m + l}(\alpha_0))$ is summable for every `x : ℝ` and `k l : ℕ`.
-/
theorem summable_genStirlingSecond_of_tendsto_atTop {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ j : ℕ, 1 ≤ j → 0 < quantumOpFun f (j : ℤ) α₀)
    (htend : Filter.Tendsto (fun n : ℕ ↦ quantumOpFun f (n : ℤ) α₀) Filter.atTop Filter.atTop)
    (hmono : Monotone (fun n : ℕ ↦ quantumOpFun f (n : ℤ) α₀))
    (hratio : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      quantumOpFun f ((n + 1 : ℕ) : ℤ) α₀ ≤ C * quantumOpFun f (n : ℤ) α₀)
    (x : ℝ) (k l : ℕ) :
    Summable (fun m : ℕ ↦ x ^ m / quantumOpFactorial f α₀ m *
      genStirlingSecond f k l ((f ^ ((m + l : ℕ) : ℤ)) α₀)) := by
  obtain ⟨C, hC⟩ := hratio
  set C' : ℝ := max C 1
  have hC'1 : 1 ≤ C' := le_max_right C 1
  have hC' : ∀ n : ℕ, 1 ≤ n →
      quantumOpFun f ((n + 1 : ℕ) : ℤ) α₀ ≤ C' * quantumOpFun f (n : ℤ) α₀ := fun n hn ↦
    (hC n hn).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (hpos n hn).le)
  have hiter_ratio : ∀ r n : ℕ, 1 ≤ n →
      quantumOpFun f ((n + r : ℕ) : ℤ) α₀ ≤ C' ^ r * quantumOpFun f (n : ℤ) α₀ := by
    intro r; induction r with
    | zero => intro n _; simp
    | succ r ih =>
      intro n hn
      calc
        quantumOpFun f ((n + (r + 1) : ℕ) : ℤ) α₀
          = quantumOpFun f (((n + r) + 1 : ℕ) : ℤ) α₀ := rfl
        _ ≤ C' * quantumOpFun f ((n + r : ℕ) : ℤ) α₀ := hC' (n + r) (by omega)
        _ ≤ C' * (C' ^ r * quantumOpFun f (n : ℤ) α₀) :=
            mul_le_mul_of_nonneg_left (ih n hn) (by linarith)
        _ = C' ^ (r + 1) * quantumOpFun f (n : ℤ) α₀ := by rw [pow_succ']; ring
  rw [← summable_nat_add_iff (k + 1)]
  have hq1_pos : 0 < quantumOpFun f 1 α₀ := hpos 1 le_rfl
  set K : ℝ := 2 * ((quantumOpFun f 1 α₀)⁻¹ + C' ^ l)
  have hdom : Summable (fun m : ℕ ↦ K ^ k * (‖x‖ ^ (m + (k + 1)) /
      quantumOpFactorial f α₀ (m + (k + 1)) *
      quantumOpFun f ((m + (k + 1) : ℕ) : ℤ) α₀ ^ k)) :=
    ((summable_nat_add_iff (k + 1)).mpr
      (summable_pow_div_quantumOpFactorial_mul_pow_of_tendsto_atTop
        hpos htend ⟨C, hC⟩ ‖x‖ k)).mul_left (K ^ k)
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  set n : ℕ := m + (k + 1)
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hst0, hst_le⟩ :=
    genStirlingSecond_iter_nonneg_and_le hpos hmono k l (n + l) (by omega)
  have h1_le : 1 ≤ (quantumOpFun f 1 α₀)⁻¹ * quantumOpFun f (n : ℤ) α₀ := by
    rw [inv_mul_eq_div, one_le_div hq1_pos]
    simpa using hmono hn1
  have hr : quantumOpFun f ((n + l : ℕ) : ℤ) α₀ ≤ C' ^ l * quantumOpFun f (n : ℤ) α₀ :=
    hiter_ratio l n hn1
  have hqnl_pos : 0 < quantumOpFun f ((n + l : ℕ) : ℤ) α₀ := hpos (n + l) (by omega)
  have hbase_le : 2 * (1 + quantumOpFun f ((n + l : ℕ) : ℤ) α₀) ≤
      K * quantumOpFun f (n : ℤ) α₀ := by
    have hk_eq : K * quantumOpFun f (n : ℤ) α₀ =
        2 * ((quantumOpFun f 1 α₀)⁻¹ * quantumOpFun f (n : ℤ) α₀ +
          C' ^ l * quantumOpFun f (n : ℤ) α₀) := by dsimp [K]; ring
    linarith
  have hpow_le : (2 * (1 + quantumOpFun f ((n + l : ℕ) : ℤ) α₀)) ^ k ≤
      (K * quantumOpFun f (n : ℤ) α₀) ^ k :=
    pow_le_pow_left₀ (by linarith) hbase_le k
  have hst_bound : genStirlingSecond f k l ((f ^ ((n + l : ℕ) : ℤ)) α₀) ≤
      K ^ k * quantumOpFun f (n : ℤ) α₀ ^ k := by simpa [mul_pow] using hst_le.trans hpow_le
  rw [norm_mul, norm_div, norm_pow, Real.norm_of_nonneg (quantumOpFactorial_pos hpos n).le,
    Real.norm_of_nonneg hst0]
  calc
    ‖x‖ ^ n / quantumOpFactorial f α₀ n *
        genStirlingSecond f k l ((f ^ ((n + l : ℕ) : ℤ)) α₀)
      ≤ ‖x‖ ^ n / quantumOpFactorial f α₀ n * (K ^ k * quantumOpFun f (n : ℤ) α₀ ^ k) :=
        mul_le_mul_of_nonneg_left hst_bound
          (div_nonneg (pow_nonneg (norm_nonneg x) n) (quantumOpFactorial_pos hpos n).le)
    _ = K ^ k * (‖x‖ ^ n / quantumOpFactorial f α₀ n * quantumOpFun f (n : ℤ) α₀ ^ k) := by ring

/-- Constant-shift Dobiński identity (inverse-exponential form): for `f = Equiv.addRight c` with
`0 < c`, $\genfrac{\{}{\}}{0pt}{}{k}{l}_f$ is constant, so for every `α₀ x h : ℝ` and `k : ℕ`,
$$\phi_{k, f}(x)(h) = (e_f^x)^{-1}
  \sum_{n = 0}^{\infty} \frac{x^n}{[n]_f(\alpha_0)!} ([n]_f(\alpha_0))^k.$$ -/
theorem genBellPoly_addRight_eq_inv_quantumOpExp_mul_tsum {c : ℝ} (hc : 0 < c)
    (α₀ x h : ℝ) (k : ℕ) :
    genBellPoly (Equiv.addRight c) k x h =
      (quantumOpExp (Equiv.addRight c) α₀ x)⁻¹ *
        ∑' n : ℕ, x ^ n / quantumOpFactorial (Equiv.addRight c) α₀ n *
          quantumOpFun (Equiv.addRight c) (n : ℤ) α₀ ^ k := by
  have hpos : ∀ j : ℕ, 1 ≤ j → 0 < quantumOpFun (Equiv.addRight c) (j : ℤ) α₀ := fun j hj ↦ by
    rw [quantumOpFun_charShift, zsmul_eq_mul, Int.cast_natCast]
    exact mul_pos (Nat.cast_pos.mpr hj) hc
  have htend : Filter.Tendsto (fun n : ℕ ↦ quantumOpFun (Equiv.addRight c) (n : ℤ) α₀)
      Filter.atTop Filter.atTop := by
    simp_rw [quantumOpFun_charShift, zsmul_eq_mul, Int.cast_natCast]
    exact Filter.Tendsto.atTop_mul_const hc tendsto_natCast_atTop_atTop
  have hmono : Monotone (fun n : ℕ ↦ quantumOpFun (Equiv.addRight c) (n : ℤ) α₀) :=
    fun _ _ hab ↦ by
      simp only [quantumOpFun_charShift, zsmul_eq_mul, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hc.le
  have hratio : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      quantumOpFun (Equiv.addRight c) ((n + 1 : ℕ) : ℤ) α₀ ≤
        C * quantumOpFun (Equiv.addRight c) (n : ℤ) α₀ := ⟨2, fun n hn ↦ by
    rw [quantumOpFun_charShift, quantumOpFun_charShift, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    nlinarith⟩
  have hsum_st : ∀ l ∈ Finset.range (k + 1),
      Summable (fun m : ℕ ↦ x ^ m / quantumOpFactorial (Equiv.addRight c) α₀ m *
        genStirlingSecond (Equiv.addRight c) k l
          (((Equiv.addRight c) ^ ((m + l : ℕ) : ℤ)) α₀)) := fun l _ ↦
    summable_genStirlingSecond_of_tendsto_atTop hpos htend hmono hratio x k l
  rw [inv_quantumOpExp_mul_tsum_pow_div_quantumOpFactorial_mul_pow hpos hsum_st,
    genBellPoly_addRight]
  have hexp_ne : quantumOpExp (Equiv.addRight c) α₀ x ≠ 0 := by
    rw [quantumOpExp_addRight]; exact Real.exp_ne_zero _
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [genStirlingSecond_addRight, tsum_mul_right, ← quantumOpExp_def,
    inv_mul_cancel_left₀ hexp_ne, mul_comm (x ^ l)]

/-- Constant-shift Dobiński identity (negated-argument exponential form): for `f = Equiv.addRight c`
with `0 < c`, $e_f^{-x} = (e_f^x)^{-1}$, so for every `α₀ x h : ℝ` and `k : ℕ`,
$$\phi_{k, f}(x)(h) = e_f^{-x}
  \sum_{n = 0}^{\infty} \frac{x^n}{[n]_f(\alpha_0)!} ([n]_f(\alpha_0))^k.$$ -/
theorem genBellPoly_addRight_eq_quantumOpExp_neg_mul_tsum {c : ℝ} (hc : 0 < c)
    (α₀ x h : ℝ) (k : ℕ) :
    genBellPoly (Equiv.addRight c) k x h =
      quantumOpExp (Equiv.addRight c) α₀ (-x) *
        ∑' n : ℕ, x ^ n / quantumOpFactorial (Equiv.addRight c) α₀ n *
          quantumOpFun (Equiv.addRight c) (n : ℤ) α₀ ^ k := by
  rw [genBellPoly_addRight_eq_inv_quantumOpExp_mul_tsum hc α₀ x h k, quantumOpExp_addRight,
    quantumOpExp_addRight, neg_div, Real.exp_neg]

/-- Classical Touchard–Dobiński summation formula: for every `x : ℝ` and `k : ℕ`,
$$T_k(x) = e^{-x} \sum_{n = 0}^{\infty} \frac{x^n}{n!} n^k.$$ -/
theorem touchardBellPoly_eq_exp_neg_mul_tsum (x : ℝ) (k : ℕ) :
    Combinatorics.touchardBellPoly k x =
      Real.exp (-x) * ∑' n : ℕ, x ^ n / (n.factorial : ℝ) * (n : ℝ) ^ k := by
  have h := genBellPoly_addRight_eq_quantumOpExp_neg_mul_tsum zero_lt_one (0 : ℝ) x (0 : ℝ) k
  rw [genBellPoly_addRight_one, quantumOpExp_addRight_one] at h
  rw [h]; congr 1; refine tsum_congr fun n ↦ ?_
  rw [quantumOpFactorial_addRight_one, quantumOpFun_addRight_one, Int.cast_natCast]

end GeneralizedDobinski

/-! ### Canonical $q$-deformed analytic benchmarks and series counterexamples -/

section AffineBenchmarks

/-- Every real affine characteristic bijection `affineCharPerm q c` is smooth ($C^\infty$). -/
theorem contDiff_affineCharPerm (q : ℝˣ) (c : ℝ) : ContDiff ℝ ⊤ (affineCharPerm q c) := by
  change ContDiff ℝ ⊤ (fun x : ℝ ↦ (q : ℝ) * x + c)
  exact (contDiff_const.mul contDiff_id).add contDiff_const

/-- An affine characteristic bijection `affineCharPerm q c` on `ℝ` is strictly increasing whenever
`0 < (q : ℝ)`. -/
theorem strictMono_affineCharPerm {q : ℝˣ} (hq : 0 < (q : ℝ)) (c : ℝ) :
    StrictMono (affineCharPerm q c) := fun _ _ hab ↦
  add_lt_add_left (mul_lt_mul_of_pos_left hab hq) c

/-- Closed form for non-negative iterates of `affineCharPerm q c` at `0` over any field when
`(q : K) ≠ 1`. -/
theorem affineCharPerm_iter_zero {K : Type*} [Field K] {q : Kˣ} (hq : (q : K) ≠ 1) (c : K)
    (m : ℕ) :
    ((affineCharPerm q c) ^ (m : ℤ)) 0 = c * (((q : K) ^ m - 1) / ((q : K) - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : ((affineCharPerm q c) ^ ((m + 1 : ℕ) : ℤ)) 0 =
        affineCharPerm q c (((affineCharPerm q c) ^ (m : ℤ)) 0) := by
      rw [Nat.cast_succ, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rw [hstep, ih, affineCharPerm_apply, pow_succ]
    field_simp [sub_ne_zero.mpr hq]; ring

/-- Closed form for `quantumOpFun (affineCharPerm q c) (m : ℤ) 0` over any field when
`(q : K) ≠ 1`. -/
theorem quantumOpFun_affineCharPerm_zero {K : Type*} [Field K] {q : Kˣ} (hq : (q : K) ≠ 1)
    (c : K) (m : ℕ) :
    quantumOpFun (affineCharPerm q c) (m : ℤ) 0 = c * (((q : K) ^ m - 1) / ((q : K) - 1)) := by
  rw [quantumOpFun_def, affineCharPerm_iter_zero hq c m, sub_zero]

private lemma abs_quantumOpExp_sub_sum_range_le {f : Equiv.Perm ℝ} {α₀ x : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀)
    (hsum : Summable (fun n : ℕ ↦ x ^ n / quantumOpFactorial f α₀ n)) (N : ℕ)
    (hr : ∀ k : ℕ, N + 1 ≤ k → 2 * |x| ≤ quantumOpFun f (k : ℤ) α₀) :
    |quantumOpExp f α₀ x - ∑ n ∈ Finset.range N, x ^ n / quantumOpFactorial f α₀ n| ≤
      2 * (|x| ^ N / quantumOpFactorial f α₀ N) := by
  have htail_bound : ∀ m : ℕ,
      |x ^ (m + N) / quantumOpFactorial f α₀ (m + N)| ≤
        (|x| ^ N / quantumOpFactorial f α₀ N) * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      rw [zero_add, pow_zero, mul_one, abs_div, abs_pow,
        abs_of_pos (quantumOpFactorial_pos hpos N)]
    | succ m ih =>
      have hq_pos : 0 < quantumOpFun f (((m + N) + 1 : ℕ) : ℤ) α₀ := hpos _ (by omega)
      have hstep : x ^ (m + 1 + N) / quantumOpFactorial f α₀ (m + 1 + N) =
          (x ^ (m + N) / quantumOpFactorial f α₀ (m + N)) *
            (x / quantumOpFun f (((m + N) + 1 : ℕ) : ℤ) α₀) := by
        rw [show m + 1 + N = (m + N) + 1 by omega, pow_succ, quantumOpFactorial_succ,
          div_mul_div_comm]
      have hrat : |x / quantumOpFun f (((m + N) + 1 : ℕ) : ℤ) α₀| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos]
        linarith [hr ((m + N) + 1) (by omega)]
      have hnonneg_N : 0 ≤ (|x| ^ N / quantumOpFactorial f α₀ N) * (1 / 2 : ℝ) ^ m :=
        mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg x) N) (quantumOpFactorial_pos hpos N).le)
          (by positivity)
      rw [hstep, abs_mul, pow_succ]
      calc
        |x ^ (m + N) / quantumOpFactorial f α₀ (m + N)| *
            |x / quantumOpFun f (((m + N) + 1 : ℕ) : ℤ) α₀|
          ≤ ((|x| ^ N / quantumOpFactorial f α₀ N) * (1 / 2 : ℝ) ^ m) * (1 / 2) :=
            mul_le_mul ih hrat (abs_nonneg _) hnonneg_N
        _ = (|x| ^ N / quantumOpFactorial f α₀ N) * ((1 / 2 : ℝ) ^ m * (1 / 2)) := by ring
  set C0 : ℝ := |x| ^ N / quantumOpFactorial f α₀ N
  have hgeom : Summable (fun m : ℕ ↦ C0 * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C0
  have htail_abs : Summable (fun m : ℕ ↦ ‖x ^ (m + N) / quantumOpFactorial f α₀ (m + N)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ by simpa only [Real.norm_eq_abs] using htail_bound m) hgeom
  have hsplit : quantumOpExp f α₀ x - ∑ n ∈ Finset.range N, x ^ n / quantumOpFactorial f α₀ n =
      ∑' m : ℕ, x ^ (m + N) / quantumOpFactorial f α₀ (m + N) := by
    rw [quantumOpExp_def, ← hsum.sum_add_tsum_nat_add N]; ring
  rw [hsplit, ← Real.norm_eq_abs]
  calc
    ‖∑' m : ℕ, x ^ (m + N) / quantumOpFactorial f α₀ (m + N)‖
      ≤ ∑' m : ℕ, ‖x ^ (m + N) / quantumOpFactorial f α₀ (m + N)‖ :=
        norm_tsum_le_tsum_norm htail_abs
    _ ≤ ∑' m : ℕ, C0 * (1 / 2 : ℝ) ^ m := htail_abs.tsum_le_tsum
        (fun m ↦ by simpa only [Real.norm_eq_abs] using htail_bound m) hgeom
    _ = C0 * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := tsum_mul_left
    _ = 2 * C0 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

/-! #### The $q = 2$ affine bijection $f(x) = 2x + 1$ -/

/-- The canonical $q = 2$ characteristic bijection $f(x) = 2x + 1$ on `ℝ`. -/
noncomputable def qTwoCharPerm : Equiv.Perm ℝ :=
  affineCharPerm (Units.mk0 2 two_ne_zero) 1

/-- Definitional unfolding of `Papers.arxiv_2606_16647.qTwoCharPerm`. -/
theorem qTwoCharPerm_def : qTwoCharPerm = affineCharPerm (Units.mk0 2 two_ne_zero) 1 := rfl

/-- Evaluation of `qTwoCharPerm` on `x : ℝ`. -/
@[simp, grind =]
theorem qTwoCharPerm_apply (x : ℝ) : qTwoCharPerm x = 2 * x + 1 := rfl

/-- Inverse evaluation of `qTwoCharPerm` on `y : ℝ`. -/
@[simp, grind =]
theorem qTwoCharPerm_symm_apply (y : ℝ) : qTwoCharPerm.symm y = 2⁻¹ * (y - 1) := by
  simp [qTwoCharPerm_def]

/-- `qTwoCharPerm` is smooth ($C^\infty$) on `ℝ`. -/
theorem contDiff_qTwoCharPerm : ContDiff ℝ ⊤ qTwoCharPerm := contDiff_affineCharPerm _ 1

/-- `qTwoCharPerm` is strictly increasing on `ℝ`. -/
theorem strictMono_qTwoCharPerm : StrictMono qTwoCharPerm :=
  strictMono_affineCharPerm (by norm_num) 1

/-- Natural-power evaluation `(qTwoCharPerm ^ m) 0 = 2 ^ m - 1` for all `m : ℕ`. -/
@[simp, grind =]
theorem qTwoCharPerm_pow_zero (m : ℕ) : (qTwoCharPerm ^ m) 0 = (2 : ℝ) ^ m - 1 := by
  have h := affineCharPerm_iter_zero (q := Units.mk0 (2 : ℝ) two_ne_zero) (by norm_num) 1 m
  rw [← qTwoCharPerm_def, zpow_natCast] at h; norm_num at h; exact h

/-- Integer-cast iterate evaluation `(qTwoCharPerm ^ (m : ℤ)) 0 = 2 ^ m - 1` for all `m : ℕ`. -/
@[grind =]
theorem qTwoCharPerm_iter_zero (m : ℕ) : (qTwoCharPerm ^ (m : ℤ)) 0 = (2 : ℝ) ^ m - 1 := by
  rw [zpow_natCast, qTwoCharPerm_pow_zero]

/-- Quantum operator values $[m]_{q = 2}(0) = 2^m - 1$ for `qTwoCharPerm` at `α₀ = 0`. -/
@[simp, grind =]
theorem quantumOpFun_qTwoCharPerm_zero (m : ℕ) :
    quantumOpFun qTwoCharPerm (m : ℤ) 0 = (2 : ℝ) ^ m - 1 := by
  rw [quantumOpFun_def, qTwoCharPerm_iter_zero, sub_zero]

/-- Positivity $0 < [k]_{q = 2}(0)$ for all $k \ge 1$. -/
theorem quantumOpFun_qTwoCharPerm_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < quantumOpFun qTwoCharPerm (k : ℤ) 0 := by
  rw [quantumOpFun_qTwoCharPerm_zero]
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  linarith

/-- Divergence $[n]_{q = 2}(0) = 2^n - 1 \to +\infty$ as $n \to \infty$. -/
theorem tendsto_quantumOpFun_qTwoCharPerm_atTop :
    Filter.Tendsto (fun n : ℕ ↦ quantumOpFun qTwoCharPerm (n : ℤ) 0) Filter.atTop Filter.atTop := by
  simp_rw [quantumOpFun_qTwoCharPerm_zero]
  exact Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))

/-- Global summability of the exponential series of `qTwoCharPerm` at `α₀ = 0` for every `x : ℝ`. -/
theorem summable_pow_div_quantumOpFactorial_qTwoCharPerm (x : ℝ) :
    Summable (fun n : ℕ ↦ x ^ n / quantumOpFactorial qTwoCharPerm 0 n) :=
  summable_pow_div_quantumOpFactorial_of_tendsto_atTop
    (fun _ hk ↦ quantumOpFun_qTwoCharPerm_pos hk) tendsto_quantumOpFun_qTwoCharPerm_atTop x

/-- Global summability of all $k$-th moment series of `qTwoCharPerm` at `α₀ = 0` for every `x : ℝ`
and `k : ℕ`. -/
theorem summable_pow_div_quantumOpFactorial_mul_pow_qTwoCharPerm (x : ℝ) (k : ℕ) :
    Summable (fun n : ℕ ↦ x ^ n / quantumOpFactorial qTwoCharPerm 0 n *
      quantumOpFun qTwoCharPerm (n : ℤ) 0 ^ k) := by
  refine summable_pow_div_quantumOpFactorial_mul_pow_of_tendsto_atTop
    (fun _ hk ↦ quantumOpFun_qTwoCharPerm_pos hk) tendsto_quantumOpFun_qTwoCharPerm_atTop
    ⟨3, fun n hn ↦ ?_⟩ x k
  rw [quantumOpFun_qTwoCharPerm_zero, quantumOpFun_qTwoCharPerm_zero, pow_succ]
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  linarith

/-- Exact closed form for the second-moment series of `qTwoCharPerm` at `α₀ = 0`: for every `x : ℝ`,
$$\sum_{n = 0}^{\infty} \frac{x^n}{[n]_{q = 2}(0)!} \bigl([n]_{q = 2}(0)\bigr)^2 =
  (2 x^2 + x) \, e_{q = 2}^x.$$ -/
theorem tsum_second_moment_qTwoCharPerm (x : ℝ) :
    (∑' n : ℕ, x ^ n / quantumOpFactorial qTwoCharPerm 0 n *
      quantumOpFun qTwoCharPerm (n : ℤ) 0 ^ 2) =
      (2 * x ^ 2 + x) * quantumOpExp qTwoCharPerm 0 x := by
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun qTwoCharPerm (k : ℤ) 0 :=
    fun _ hk ↦ quantumOpFun_qTwoCharPerm_pos hk
  have hsum0 := summable_pow_div_quantumOpFactorial_qTwoCharPerm x
  have hsum1 := summable_pow_div_quantumOpFactorial_mul_quantumOpFun hpos hsum0
  have hsum2 := summable_pow_div_quantumOpFactorial_mul_pow_qTwoCharPerm x 2
  rw [← hsum2.sum_add_tsum_nat_add 1, Finset.sum_range_one, Nat.cast_zero, quantumOpFun_zero,
    zero_pow (by norm_num), mul_zero, zero_add]
  have hcongr : (fun m : ℕ ↦ x ^ (m + 1) / quantumOpFactorial qTwoCharPerm 0 (m + 1) *
      quantumOpFun qTwoCharPerm ((m + 1 : ℕ) : ℤ) 0 ^ 2) =
      fun m : ℕ ↦ 2 * x * (x ^ m / quantumOpFactorial qTwoCharPerm 0 m *
        quantumOpFun qTwoCharPerm (m : ℤ) 0) +
        x * (x ^ m / quantumOpFactorial qTwoCharPerm 0 m) := by
    ext m
    have hq_pos : 0 < quantumOpFun qTwoCharPerm ((m + 1 : ℕ) : ℤ) 0 := hpos (m + 1) (Nat.succ_pos m)
    have hcancel : x ^ (m + 1) / quantumOpFactorial qTwoCharPerm 0 (m + 1) *
        quantumOpFun qTwoCharPerm ((m + 1 : ℕ) : ℤ) 0 ^ 2 =
        x * (x ^ m / quantumOpFactorial qTwoCharPerm 0 m) *
          quantumOpFun qTwoCharPerm ((m + 1 : ℕ) : ℤ) 0 := by
      rw [pow_succ, quantumOpFactorial_succ, sq]
      field_simp [hq_pos.ne', quantumOpFactorial_ne_zero hpos m]
    have hrec : quantumOpFun qTwoCharPerm ((m + 1 : ℕ) : ℤ) 0 =
        2 * quantumOpFun qTwoCharPerm (m : ℤ) 0 + 1 := by
      rw [quantumOpFun_qTwoCharPerm_zero, quantumOpFun_qTwoCharPerm_zero, pow_succ]; ring
    rw [hcancel, hrec]; ring
  rw [hcongr, (hsum1.mul_left (2 * x)).tsum_add (hsum0.mul_left x), tsum_mul_left, tsum_mul_left,
    tsum_pow_div_quantumOpFactorial_mul_quantumOpFun hpos hsum0, ← quantumOpExp_def]
  ring

private lemma quantumOpFactorial_qTwoCharPerm_five :
    quantumOpFactorial qTwoCharPerm 0 0 = 1 ∧
      quantumOpFactorial qTwoCharPerm 0 1 = 1 ∧
      quantumOpFactorial qTwoCharPerm 0 2 = 3 ∧
      quantumOpFactorial qTwoCharPerm 0 3 = 21 ∧
      quantumOpFactorial qTwoCharPerm 0 4 = 315 ∧
      quantumOpFactorial qTwoCharPerm 0 5 = 9765 := by
  have h0 : quantumOpFactorial qTwoCharPerm 0 0 = 1 := quantumOpFactorial_zero _ _
  have h1 : quantumOpFactorial qTwoCharPerm 0 1 = 1 := by
    rw [quantumOpFactorial_succ, h0, quantumOpFun_qTwoCharPerm_zero]; norm_num
  have h2 : quantumOpFactorial qTwoCharPerm 0 2 = 3 := by
    rw [quantumOpFactorial_succ, h1, quantumOpFun_qTwoCharPerm_zero]; norm_num
  have h3 : quantumOpFactorial qTwoCharPerm 0 3 = 21 := by
    rw [quantumOpFactorial_succ, h2, quantumOpFun_qTwoCharPerm_zero]; norm_num
  have h4 : quantumOpFactorial qTwoCharPerm 0 4 = 315 := by
    rw [quantumOpFactorial_succ, h3, quantumOpFun_qTwoCharPerm_zero]; norm_num
  have h5 : quantumOpFactorial qTwoCharPerm 0 5 = 9765 := by
    rw [quantumOpFactorial_succ, h4, quantumOpFun_qTwoCharPerm_zero]; norm_num
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private lemma abs_quantumOpExp_qTwoCharPerm_sub_sum_five {x : ℝ} (hx : |x| ≤ 1) :
    |quantumOpExp qTwoCharPerm 0 x -
        ∑ n ∈ Finset.range 5, x ^ n / quantumOpFactorial qTwoCharPerm 0 n| ≤
      2 * (|x| ^ 5 / 9765) := by
  rw [← quantumOpFactorial_qTwoCharPerm_five.2.2.2.2.2]
  refine abs_quantumOpExp_sub_sum_range_le (fun _ hk ↦ quantumOpFun_qTwoCharPerm_pos hk)
    (summable_pow_div_quantumOpFactorial_qTwoCharPerm x) 5 fun k hk ↦ ?_
  rw [quantumOpFun_qTwoCharPerm_zero]
  have h6 : (64 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  linarith

private lemma sum_range_five_qTwoCharPerm (x : ℝ) :
    ∑ n ∈ Finset.range 5, x ^ n / quantumOpFactorial qTwoCharPerm 0 n =
      1 + x + x ^ 2 / 3 + x ^ 3 / 21 + x ^ 4 / 315 := by
  obtain ⟨h0, h1, h2, h3, h4, _⟩ := quantumOpFactorial_qTwoCharPerm_five
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, h0, h1, h2, h3, h4]
  ring

/-- Sharp rational lower bound $751 / 315 < e_{q = 2}^1$ for `qTwoCharPerm` at `α₀ = 0`. -/
theorem lt_quantumOpExp_qTwoCharPerm_one :
    (751 : ℝ) / 315 < quantumOpExp qTwoCharPerm 0 1 := by
  have hsum := summable_pow_div_quantumOpFactorial_qTwoCharPerm 1
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun qTwoCharPerm (k : ℤ) 0 :=
    fun _ hk ↦ quantumOpFun_qTwoCharPerm_pos hk
  have hle : ∑ n ∈ Finset.range 6, (1 : ℝ) ^ n / quantumOpFactorial qTwoCharPerm 0 n ≤
      quantumOpExp qTwoCharPerm 0 1 := by
    rw [quantumOpExp_def]
    exact hsum.sum_le_tsum (Finset.range 6) fun n _ ↦ by
      positivity [quantumOpFactorial_pos hpos n]
  rw [Finset.sum_range_succ, sum_range_five_qTwoCharPerm,
    quantumOpFactorial_qTwoCharPerm_five.2.2.2.2.2] at hle
  linarith

/-- Rational lower bound $50 / 21 < e_{q = 2}^1$ for `qTwoCharPerm` at `α₀ = 0`. -/
theorem lt_quantumOpExp_qTwoCharPerm_one_coarse :
    (50 : ℝ) / 21 < quantumOpExp qTwoCharPerm 0 1 :=
  lt_trans (by norm_num) lt_quantumOpExp_qTwoCharPerm_one

/-- Sharp rational upper bound $e_{q = 2}^1 < 43 / 18$ for `qTwoCharPerm` at `α₀ = 0`. -/
theorem quantumOpExp_qTwoCharPerm_one_lt :
    quantumOpExp qTwoCharPerm 0 1 < (43 : ℝ) / 18 := by
  have hb := abs_quantumOpExp_qTwoCharPerm_sub_sum_five (x := 1) (by norm_num)
  rw [sum_range_five_qTwoCharPerm] at hb; norm_num at hb; linarith [(abs_le.mp hb).2]

/-- Sharp rational lower bound $97 / 168 < e_{q = 2}^{-1 / 2}$ for `qTwoCharPerm` at `α₀ = 0`. -/
theorem lt_quantumOpExp_qTwoCharPerm_neg_half :
    (97 : ℝ) / 168 < quantumOpExp qTwoCharPerm 0 (-1 / 2) := by
  have hb := abs_quantumOpExp_qTwoCharPerm_sub_sum_five (x := -1 / 2) (by norm_num)
  rw [sum_range_five_qTwoCharPerm] at hb; norm_num at hb; linarith [(abs_le.mp hb).1]

/-- Sharp rational upper bound $e_{q = 2}^{-1 / 2} < 7 / 12$ for `qTwoCharPerm` at `α₀ = 0`. -/
theorem quantumOpExp_qTwoCharPerm_neg_half_lt :
    quantumOpExp qTwoCharPerm 0 (-1 / 2) < (7 : ℝ) / 12 := by
  have hb := abs_quantumOpExp_qTwoCharPerm_sub_sum_five (x := -1 / 2) (by norm_num)
  rw [sum_range_five_qTwoCharPerm] at hb; norm_num at hb; linarith [(abs_le.mp hb).2]

/-- Sharp rational lower bound $2 / 7 < e_{q = 2}^{-1}$ for `qTwoCharPerm` at `α₀ = 0`. -/
theorem lt_quantumOpExp_qTwoCharPerm_neg_one :
    (2 : ℝ) / 7 < quantumOpExp qTwoCharPerm 0 (-1) := by
  have hb := abs_quantumOpExp_qTwoCharPerm_sub_sum_five (x := -1) (by norm_num)
  rw [sum_range_five_qTwoCharPerm] at hb; norm_num at hb; linarith [(abs_le.mp hb).1]

/-- Sharp rational upper bound $e_{q = 2}^{-1} < 1 / 3$ for `qTwoCharPerm` at `α₀ = 0`. -/
theorem quantumOpExp_qTwoCharPerm_neg_one_lt :
    quantumOpExp qTwoCharPerm 0 (-1) < (1 : ℝ) / 3 := by
  have hb := abs_quantumOpExp_qTwoCharPerm_sub_sum_five (x := -1) (by norm_num)
  rw [sum_range_five_qTwoCharPerm] at hb; norm_num at hb; linarith [(abs_le.mp hb).2]

/-- Normalization counterexample at $|z| = 1$: for `qTwoCharPerm` at `α₀ = 0`,
$(e_f^{-1 / 2})^2 e_f^1 < 1$, showing that scaling by $e_f^{-|z|^2 / 2}$ does not normalize the
deformed coherent-state series to unit norm. -/
theorem quantumOpExp_qTwoCharPerm_neg_half_sq_mul_one_lt_one :
    quantumOpExp qTwoCharPerm 0 (-1 / 2) ^ 2 * quantumOpExp qTwoCharPerm 0 1 < 1 := by
  nlinarith [lt_quantumOpExp_qTwoCharPerm_neg_half, quantumOpExp_qTwoCharPerm_neg_half_lt,
    lt_quantumOpExp_qTwoCharPerm_one, quantumOpExp_qTwoCharPerm_one_lt]

/-- Non-unit product $(e_f^{-1 / 2})^2 e_f^1 \ne 1$ for `qTwoCharPerm` at `α₀ = 0`. -/
theorem quantumOpExp_qTwoCharPerm_neg_half_sq_mul_one_ne_one :
    quantumOpExp qTwoCharPerm 0 (-1 / 2) ^ 2 * quantumOpExp qTwoCharPerm 0 1 ≠ 1 :=
  quantumOpExp_qTwoCharPerm_neg_half_sq_mul_one_lt_one.ne

/-- Functional-equation counterexample: for `qTwoCharPerm` at `α₀ = 0`,
$(e_f^{-1 / 2})^2 \ne e_f^{-1}$ (in fact $e_f^{-1} < 1 / 3 < (97 / 168)^2 < (e_f^{-1 / 2})^2$). -/
theorem quantumOpExp_qTwoCharPerm_neg_half_sq_ne_neg_one :
    quantumOpExp qTwoCharPerm 0 (-1 / 2) ^ 2 ≠ quantumOpExp qTwoCharPerm 0 (-1) := by
  have hgt : quantumOpExp qTwoCharPerm 0 (-1) < quantumOpExp qTwoCharPerm 0 (-1 / 2) ^ 2 := by
    nlinarith [lt_quantumOpExp_qTwoCharPerm_neg_half, quantumOpExp_qTwoCharPerm_neg_one_lt]
  exact hgt.ne'

/-- Reciprocal counterexample: for `qTwoCharPerm` at `α₀ = 0`, $e_f^{-1} e_f^1 < 1$. -/
theorem quantumOpExp_qTwoCharPerm_neg_one_mul_one_lt_one :
    quantumOpExp qTwoCharPerm 0 (-1) * quantumOpExp qTwoCharPerm 0 1 < 1 := by
  nlinarith [lt_quantumOpExp_qTwoCharPerm_neg_one, quantumOpExp_qTwoCharPerm_neg_one_lt,
    lt_quantumOpExp_qTwoCharPerm_one, quantumOpExp_qTwoCharPerm_one_lt]

/-- Non-unit product $e_f^{-1} e_f^1 \ne 1$ for `qTwoCharPerm` at `α₀ = 0`. -/
theorem quantumOpExp_qTwoCharPerm_neg_one_mul_one_ne_one :
    quantumOpExp qTwoCharPerm 0 (-1) * quantumOpExp qTwoCharPerm 0 1 ≠ 1 :=
  quantumOpExp_qTwoCharPerm_neg_one_mul_one_lt_one.ne

/-- Generalized Bell polynomial vs. unshifted Dobiński counterexample at `α₀ = 0`, $x = 1$, $k = 2$
for `qTwoCharPerm`: $\phi_{2, f}(1)(1) = 2$, whereas
$e_f^{-1} \sum_{n = 0}^{\infty} \frac{1^n}{[n]_f(0)!} ([n]_f(0))^2 > 2$ and
$(e_f^1)^{-1} \sum_{n = 0}^{\infty} \frac{1^n}{[n]_f(0)!} ([n]_f(0))^2 = 3 \ne 2$. -/
theorem genBellPoly_qTwoCharPerm_two_one_ne_dobinski_rhs :
    genBellPoly qTwoCharPerm 2 1 1 = 2 ∧
      2 < quantumOpExp qTwoCharPerm 0 (-1) *
        (∑' n : ℕ, (1 : ℝ) ^ n / quantumOpFactorial qTwoCharPerm 0 n *
          quantumOpFun qTwoCharPerm (n : ℤ) 0 ^ 2) ∧
      (quantumOpExp qTwoCharPerm 0 1)⁻¹ *
        (∑' n : ℕ, (1 : ℝ) ^ n / quantumOpFactorial qTwoCharPerm 0 n *
          quantumOpFun qTwoCharPerm (n : ℤ) 0 ^ 2) = 3 ∧
      genBellPoly qTwoCharPerm 2 1 1 ≠
        quantumOpExp qTwoCharPerm 0 (-1) *
          (∑' n : ℕ, (1 : ℝ) ^ n / quantumOpFactorial qTwoCharPerm 0 n *
            quantumOpFun qTwoCharPerm (n : ℤ) 0 ^ 2) ∧
      genBellPoly qTwoCharPerm 2 1 1 ≠
        (quantumOpExp qTwoCharPerm 0 1)⁻¹ *
          (∑' n : ℕ, (1 : ℝ) ^ n / quantumOpFactorial qTwoCharPerm 0 n *
            quantumOpFun qTwoCharPerm (n : ℤ) 0 ^ 2) := by
  have hbell : genBellPoly qTwoCharPerm 2 1 1 = 2 := by
    rw [genBellPoly_two, quantumOpFunSecond_one]
    change (1 - qTwoCharPerm.symm 1) * 1 + 1 ^ 2 = 2
    rw [qTwoCharPerm_symm_apply]; norm_num
  have hmom := tsum_second_moment_qTwoCharPerm 1
  have hgt : 2 < quantumOpExp qTwoCharPerm 0 (-1) *
      (∑' n : ℕ, (1 : ℝ) ^ n / quantumOpFactorial qTwoCharPerm 0 n *
        quantumOpFun qTwoCharPerm (n : ℤ) 0 ^ 2) := by
    rw [hmom]; nlinarith [lt_quantumOpExp_qTwoCharPerm_neg_one, lt_quantumOpExp_qTwoCharPerm_one]
  have hexp_ne : quantumOpExp qTwoCharPerm 0 1 ≠ 0 := by linarith [lt_quantumOpExp_qTwoCharPerm_one]
  have hnorm : (quantumOpExp qTwoCharPerm 0 1)⁻¹ *
      (∑' n : ℕ, (1 : ℝ) ^ n / quantumOpFactorial qTwoCharPerm 0 n *
        quantumOpFun qTwoCharPerm (n : ℤ) 0 ^ 2) = 3 := by
    rw [hmom]; field_simp [hexp_ne]; ring
  exact ⟨hbell, hgt, hnorm, hbell ▸ hgt.ne, by rw [hbell, hnorm]; norm_num⟩

/-! #### The $q = 3$ affine bijection $f(x) = 3x + 1$ -/

/-- The canonical $q = 3$ characteristic bijection $f(x) = 3x + 1$ on `ℝ`. -/
noncomputable def qThreeCharPerm : Equiv.Perm ℝ :=
  affineCharPerm (Units.mk0 3 (NeZero.ne 3)) 1

/-- Definitional unfolding of `Papers.arxiv_2606_16647.qThreeCharPerm`. -/
theorem qThreeCharPerm_def : qThreeCharPerm = affineCharPerm (Units.mk0 3 (NeZero.ne 3)) 1 := rfl

/-- Evaluation of `qThreeCharPerm` on `x : ℝ`. -/
@[simp, grind =]
theorem qThreeCharPerm_apply (x : ℝ) : qThreeCharPerm x = 3 * x + 1 := rfl

/-- `qThreeCharPerm` is smooth ($C^\infty$) on `ℝ`. -/
theorem contDiff_qThreeCharPerm : ContDiff ℝ ⊤ qThreeCharPerm := contDiff_affineCharPerm _ 1

/-- `qThreeCharPerm` is strictly increasing on `ℝ`. -/
theorem strictMono_qThreeCharPerm : StrictMono qThreeCharPerm :=
  strictMono_affineCharPerm (by norm_num) 1

/-- Natural-power evaluation `(qThreeCharPerm ^ m) 0 = (3 ^ m - 1) / 2` for all `m : ℕ`. -/
@[simp, grind =]
theorem qThreeCharPerm_pow_zero (m : ℕ) :
    (qThreeCharPerm ^ m) 0 = ((3 : ℝ) ^ m - 1) / 2 := by
  have h := affineCharPerm_iter_zero (q := Units.mk0 (3 : ℝ) (by norm_num)) (by norm_num) 1 m
  rw [← qThreeCharPerm_def, zpow_natCast] at h; norm_num at h; exact h

/-- Integer-cast iterate evaluation `(qThreeCharPerm ^ (m : ℤ)) 0 = (3 ^ m - 1) / 2`. -/
@[grind =]
theorem qThreeCharPerm_iter_zero (m : ℕ) :
    (qThreeCharPerm ^ (m : ℤ)) 0 = ((3 : ℝ) ^ m - 1) / 2 := by
  rw [zpow_natCast, qThreeCharPerm_pow_zero]

/-- Quantum operator values $[m]_{q = 3}(0) = (3^m - 1) / 2$ for `qThreeCharPerm` at `α₀ = 0`. -/
@[simp, grind =]
theorem quantumOpFun_qThreeCharPerm_zero (m : ℕ) :
    quantumOpFun qThreeCharPerm (m : ℤ) 0 = ((3 : ℝ) ^ m - 1) / 2 := by
  rw [quantumOpFun_def, qThreeCharPerm_iter_zero, sub_zero]

/-- Positivity $0 < [k]_{q = 3}(0)$ for all $k \ge 1$. -/
theorem quantumOpFun_qThreeCharPerm_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < quantumOpFun qThreeCharPerm (k : ℤ) 0 := by
  rw [quantumOpFun_qThreeCharPerm_zero]
  have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ k := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk
  linarith

/-- Divergence $[n]_{q = 3}(0) \to +\infty$ as $n \to \infty$. -/
theorem tendsto_quantumOpFun_qThreeCharPerm_atTop :
    Filter.Tendsto (fun n : ℕ ↦ quantumOpFun qThreeCharPerm (n : ℤ) 0)
      Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ n - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))
  refine (Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2) h1).congr fun n ↦ ?_
  rw [quantumOpFun_qThreeCharPerm_zero]; ring

/-- Sign counterexample at $|z| = 2$: for `qThreeCharPerm` at `α₀ = 0`, $e_f^{-2} < 0$, so
$|q_0| = e_f^{-|z|^2 / 2}$ is impossible at $|z| = 2$ since $|q_0| \ge 0$. -/
theorem quantumOpExp_qThreeCharPerm_neg_two_lt_zero :
    quantumOpExp qThreeCharPerm 0 (-2) < 0 := by
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun qThreeCharPerm (k : ℤ) 0 :=
    fun _ hk ↦ quantumOpFun_qThreeCharPerm_pos hk
  have hsum := summable_pow_div_quantumOpFactorial_of_tendsto_atTop hpos
    tendsto_quantumOpFun_qThreeCharPerm_atTop (-2)
  have hb := abs_quantumOpExp_sub_sum_range_le hpos hsum 4 fun k hk ↦ by
    rw [quantumOpFun_qThreeCharPerm_zero]
    have h5 : (243 : ℝ) ≤ (3 : ℝ) ^ k := by
      calc (243 : ℝ) = (3 : ℝ) ^ 5 := by norm_num
        _ ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    norm_num; linarith
  have hf0 : quantumOpFactorial qThreeCharPerm 0 0 = 1 := quantumOpFactorial_zero _ _
  have hf1 : quantumOpFactorial qThreeCharPerm 0 1 = 1 := by
    rw [quantumOpFactorial_succ, hf0, quantumOpFun_qThreeCharPerm_zero]; norm_num
  have hf2 : quantumOpFactorial qThreeCharPerm 0 2 = 4 := by
    rw [quantumOpFactorial_succ, hf1, quantumOpFun_qThreeCharPerm_zero]; norm_num
  have hf3 : quantumOpFactorial qThreeCharPerm 0 3 = 52 := by
    rw [quantumOpFactorial_succ, hf2, quantumOpFun_qThreeCharPerm_zero]; norm_num
  have hf4 : quantumOpFactorial qThreeCharPerm 0 4 = 2080 := by
    rw [quantumOpFactorial_succ, hf3, quantumOpFun_qThreeCharPerm_zero]; norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hf0, hf1, hf2, hf3, hf4] at hb
  norm_num at hb; linarith [(abs_le.mp hb).2]

/-! #### The $q = 1 / 2$ affine bijection $f(x) = x / 2 + 1$ -/

/-- The canonical $q = 1 / 2$ characteristic bijection $f(x) = x / 2 + 1$ on `ℝ`. -/
noncomputable def qHalfCharPerm : Equiv.Perm ℝ :=
  affineCharPerm (Units.mk0 (1 / 2) (one_div_ne_zero two_ne_zero)) 1

/-- Definitional unfolding of `Papers.arxiv_2606_16647.qHalfCharPerm`. -/
theorem qHalfCharPerm_def :
    qHalfCharPerm = affineCharPerm (Units.mk0 (1 / 2) (one_div_ne_zero two_ne_zero)) 1 := rfl

/-- Evaluation of `qHalfCharPerm` on `x : ℝ`. -/
@[simp, grind =]
theorem qHalfCharPerm_apply (x : ℝ) : qHalfCharPerm x = 1 / 2 * x + 1 := rfl

/-- `qHalfCharPerm` is smooth ($C^\infty$) on `ℝ`. -/
theorem contDiff_qHalfCharPerm : ContDiff ℝ ⊤ qHalfCharPerm := contDiff_affineCharPerm _ 1

/-- `qHalfCharPerm` is strictly increasing on `ℝ`. -/
theorem strictMono_qHalfCharPerm : StrictMono qHalfCharPerm :=
  strictMono_affineCharPerm (by norm_num) 1

/-- Natural-power evaluation `(qHalfCharPerm ^ m) 0 = 2 * (1 - (1 / 2) ^ m)` for all `m : ℕ`. -/
@[simp, grind =]
theorem qHalfCharPerm_pow_zero (m : ℕ) :
    (qHalfCharPerm ^ m) 0 = 2 * (1 - (1 / 2 : ℝ) ^ m) := by
  have h := affineCharPerm_iter_zero (q := Units.mk0 (1 / 2 : ℝ) (by norm_num)) (by norm_num) 1 m
  rw [← qHalfCharPerm_def, zpow_natCast] at h; norm_num [Units.val_mk0] at h; linarith

/-- Integer-cast iterate evaluation `(qHalfCharPerm ^ (m : ℤ)) 0 = 2 * (1 - (1 / 2) ^ m)`. -/
@[grind =]
theorem qHalfCharPerm_iter_zero (m : ℕ) :
    (qHalfCharPerm ^ (m : ℤ)) 0 = 2 * (1 - (1 / 2 : ℝ) ^ m) := by
  rw [zpow_natCast, qHalfCharPerm_pow_zero]

/-- Quantum operator values $[m]_{q = 1 / 2}(0) = 2 (1 - 2^{-m})$ for `qHalfCharPerm` at `α₀ = 0`.
-/
@[simp, grind =]
theorem quantumOpFun_qHalfCharPerm_zero (m : ℕ) :
    quantumOpFun qHalfCharPerm (m : ℤ) 0 = 2 * (1 - (1 / 2 : ℝ) ^ m) := by
  rw [quantumOpFun_def, qHalfCharPerm_iter_zero, sub_zero]

/-- Positivity $0 < [k]_{q = 1 / 2}(0)$ for all $k \ge 1$. -/
theorem quantumOpFun_qHalfCharPerm_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < quantumOpFun qHalfCharPerm (k : ℤ) 0 := by
  rw [quantumOpFun_qHalfCharPerm_zero]
  have hle : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hk
  linarith

/-- Boundedness $[k]_{q = 1 / 2}(0) < 2$ of all quantum operator values for `qHalfCharPerm` at
`α₀ = 0`. -/
theorem quantumOpFun_qHalfCharPerm_lt_two (k : ℕ) :
    quantumOpFun qHalfCharPerm (k : ℤ) 0 < 2 := by
  rw [quantumOpFun_qHalfCharPerm_zero]
  have hpow : 0 < (1 / 2 : ℝ) ^ k := by positivity
  linarith

/-- Finite radius of convergence counterexample: although `qHalfCharPerm` is smooth, strictly
increasing, and satisfies $0 < [k]_{q = 1 / 2}(0)$ for all $k \ge 1$, the exponential series
$\sum_{n = 0}^{\infty} 4^n / [n]_{q = 1 / 2}(0)!$ (corresponding to $e_f^{|z|^2}$ at $|z| = 2$) is
not summable. -/
theorem not_summable_qHalfCharPerm_four :
    ¬ Summable (fun n : ℕ ↦ (4 : ℝ) ^ n / quantumOpFactorial qHalfCharPerm 0 n) := by
  intro hsum
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun qHalfCharPerm (k : ℤ) 0 :=
    fun _ hk ↦ quantumOpFun_qHalfCharPerm_pos hk
  have hfact_le : ∀ n : ℕ, quantumOpFactorial qHalfCharPerm 0 n ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [quantumOpFactorial_succ, pow_succ]
      exact mul_le_mul ih (quantumOpFun_qHalfCharPerm_lt_two (n + 1)).le
        (hpos (n + 1) (Nat.succ_pos n)).le (by positivity)
  have hterm_ge_one : ∀ n : ℕ,
      (1 : ℝ) ≤ (4 : ℝ) ^ n / quantumOpFactorial qHalfCharPerm 0 n := fun n ↦ by
    rw [one_le_div (quantumOpFactorial_pos hpos n)]
    exact (hfact_le n).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  obtain ⟨n, hn⟩ := (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).exists
  linarith [hterm_ge_one n]

end AffineBenchmarks

end Papers.arxiv_2606_16647
