module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nibedita Ghosh, "Analysis of an inexact
   Schwarz domain decomposition method in 3D", arXiv:2610.13793, https://arxiv.org/abs/2610.13793.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13793.KernelPositivity

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic Derivatives and Proof Discrepancies (`arXiv:2610.13793`)

Establishes the exact first and second angular derivatives of the truncated 3D Poisson kernel
$\tilde{K}_N(r, \psi) = K_N(r, \cos \psi)$, evaluates them at the antipodal point $\psi = \pi$,
and formalizes four statement/proof discrepancies in the antipodal-minimum argument of
`main.tex` (Section 5.1, lines 456–482). While Theorem
`\label{thm:main}` itself holds unconditionally as formalized in `KernelPositivity`, the
antipodal second-derivative argument used in the paper's proof exhibits these four discrepancies.

## Main declarations

* `Papers.arxiv_2610_13793.antipodalDerivTerm`, `Papers.arxiv_2610_13793.ratioBound`: summand
  $a_n(r)$ and
  ratio threshold $n(2n+1)/((2n+3)(n+2))$ from the antipodal second-derivative test.
* `Papers.arxiv_2610_13793.hasDerivAt_truncatedPoissonKernelAngle`,
  `Papers.arxiv_2610_13793.deriv_truncatedPoissonKernelAngle`,
  `Papers.arxiv_2610_13793.deriv_truncatedPoissonKernelAngle_pi`,
  `Papers.arxiv_2610_13793.iteratedDeriv_two_truncatedPoissonKernelAngle`,
  `Papers.arxiv_2610_13793.iteratedDeriv_two_truncatedPoissonKernelAngle_pi`: exact angular
  derivative
  formulas for $\tilde{K}_N(r, \psi)$ and their antipodal evaluations at $\psi = \pi$.
* `Papers.arxiv_2610_13793.erratum_secondDeriv_antipodal_iff_counterexample`,
  `Papers.arxiv_2610_13793.erratum_secondDeriv_antipodal_not_iff`: refutation of the `iff`
  characterization in `main.tex` line 475 at $N = 5$, $r = 1/4$.
* `Papers.arxiv_2610_13793.ratioBound_one_eq`, `Papers.arxiv_2610_13793.ratioBound_one_le`,
  `Papers.arxiv_2610_13793.erratum_ratioBound_lt_theoreticalRadius`: proof that the uniform ratio
  threshold $1/5$ is strictly below $r_N$ for every $N \ge 7$ (`main.tex` lines 479–482).
* `Papers.arxiv_2610_13793.erratum_globalMin_not_antipodal`: witness at $N = 7$, $r = 19/20$
  showing
  that strict local minimality at $\psi = \pi$ does not imply global minimality on $[0, \pi]$
  (`main.tex` lines 456–482).
* `Papers.arxiv_2610_13793.erratum_interior_critical_point_legendre_deriv`: witness at $N = 5$, $r
  = 3/4$
  producing an interior critical point $\psi \in (0, \pi)$ where $P_1'(\cos \psi) = 1 \ne 0$
  (`main.tex` line 466).

## Source correspondence

* `main.tex` (Section 5.1, proof of `\label{thm:main}`,
  lines 456–482):
  - `deriv_truncatedPoissonKernelAngle` and `iteratedDeriv_two_truncatedPoissonKernelAngle`
    correspond to `main.tex` lines 458–459.
  - `iteratedDeriv_two_truncatedPoissonKernelAngle_pi` and `antipodalDerivTerm` correspond to
    `main.tex` lines 469–471.
  - `ratioBound` corresponds to `main.tex` lines 477–479.
  - The four `erratum_*` theorems document statement/proof discrepancies at `main.tex` lines
    475, 479–482, 456–482, and 466, respectively.

## Formalization Notes

Four statement/proof discrepancies in the proof of `\label{thm:main}` (`main.tex` lines 456–482),
all verified on the formalized kernel and Legendre definitions under the paper's standing
assumptions:

1. **`main.tex` line 475 (`iff` in the antipodal second-derivative sign test)**: at $N = 5$ and
   $r = 1/4$, $\partial_\psi^2 \tilde{K}_5(1/4, \pi) = 285/1024 > 0$, even though
   $a_2(1/4) / a_1(1/4) = 5/4 > 1$.
2. **`main.tex` lines 479–482 (ratio threshold vs. $r_N$)**: the pairwise ratio condition
   $r \le \frac{n(2n+1)}{(2n+3)(n+2)}$ has minimum $1/5$ at $n = 1$, which satisfies $1/5 < r_N$
   for every $N \ge 7$ and thus does not cover $[0, r_N]$.
3. **`main.tex` lines 456–482 (local minimum vs. global minimum)**: at $N = 7$ and $r = 19/20$,
   $\psi = \pi$ is a strict local minimum ($\partial_\psi \tilde{K}_7(19/20, \pi) = 0$ and
   $\partial_\psi^2 \tilde{K}_7(19/20, \pi) > 0$), yet
   $\tilde{K}_7(19/20, \arccos(4/5)) < \tilde{K}_7(19/20, \pi)$.
4. **`main.tex` line 466 (interior critical points)**: at $N = 5$ and $r = 3/4$, there exists
   $\psi \in (0, \pi)$ with $\partial_\psi \tilde{K}_5(3/4, \psi) = 0$ while
   $P_1'(\cos \psi) = 1 \ne 0$.
-/

@[expose] public section

noncomputable section

open scoped Real

namespace Papers.arxiv_2610_13793

/-! ### Antipodal derivative terms and ratio thresholds -/

/-- The $n$-th summand $a_n(r) = n(n + 1)(2n + 1) r^n$ in the antipodal second-derivative
formula for $\tilde{K}_N(r, \psi)$ at $\psi = \pi$. -/
def antipodalDerivTerm (n : ℕ) (r : ℝ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * r ^ n

lemma antipodalDerivTerm_def :
    antipodalDerivTerm = fun (n : ℕ) (r : ℝ) ↦
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * r ^ n :=
  rfl

@[simp, grind =]
lemma antipodalDerivTerm_apply (n : ℕ) (r : ℝ) :
    antipodalDerivTerm n r = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * r ^ n :=
  rfl

/-- The pairwise ratio threshold $\frac{n(2n + 1)}{(2n + 3)(n + 2)}$ from the antipodal
second-derivative ratio test. -/
def ratioBound (n : ℕ) : ℝ :=
  (n : ℝ) * (2 * (n : ℝ) + 1) / ((2 * (n : ℝ) + 3) * ((n : ℝ) + 2))

lemma ratioBound_def :
    ratioBound = fun n : ℕ ↦
      (n : ℝ) * (2 * (n : ℝ) + 1) / ((2 * (n : ℝ) + 3) * ((n : ℝ) + 2)) :=
  rfl

@[simp, grind =]
lemma ratioBound_apply (n : ℕ) :
    ratioBound n = (n : ℝ) * (2 * (n : ℝ) + 1) / ((2 * (n : ℝ) + 3) * ((n : ℝ) + 2)) :=
  rfl

/-! ### Exact angular derivatives of `truncatedPoissonKernelAngle` -/

/-- Differentiability and exact first angular derivative of $\psi \mapsto \tilde{K}_N(r, \psi)$:
$$\frac{\partial \tilde{K}_N}{\partial \psi}(r, \psi)
  = -\sum_{n=0}^N (2n + 1) r^n \sin\psi\, P_n'(\cos\psi).$$ -/
theorem hasDerivAt_truncatedPoissonKernelAngle (N : ℕ) (r ψ : ℝ) :
    HasDerivAt (truncatedPoissonKernelAngle N r)
      (-∑ n ∈ Finset.range (N + 1),
        (2 * (n : ℝ) + 1) * r ^ n * Real.sin ψ *
          (Polynomial.derivative (Polynomial.legendre n)).eval (Real.cos ψ)) ψ := by
  have hfun : truncatedPoissonKernelAngle N r = fun φ ↦
      ∑ n ∈ Finset.range (N + 1),
        (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval (Real.cos φ) := by
    ext φ
    rw [truncatedPoissonKernelAngle_apply, truncatedPoissonKernel_apply]
  rw [hfun]
  have hsum : HasDerivAt
      (fun φ ↦ ∑ n ∈ Finset.range (N + 1),
        (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval (Real.cos φ))
      (∑ n ∈ Finset.range (N + 1),
        (2 * (n : ℝ) + 1) * r ^ n *
          ((Polynomial.derivative (Polynomial.legendre n)).eval (Real.cos ψ) * (-Real.sin ψ)))
      ψ := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    exact (((Polynomial.legendre n).hasDerivAt (Real.cos ψ)).comp ψ
      (Real.hasDerivAt_cos ψ)).const_mul _
  refine hsum.congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- First angular derivative of the truncated 3D Poisson kernel:
$$\frac{\partial \tilde{K}_N}{\partial \psi}(r, \psi)
  = -\sum_{n=0}^N (2n + 1) r^n \sin\psi\, P_n'(\cos\psi).$$ -/
theorem deriv_truncatedPoissonKernelAngle (N : ℕ) (r ψ : ℝ) :
    deriv (truncatedPoissonKernelAngle N r) ψ =
      -∑ n ∈ Finset.range (N + 1),
        (2 * (n : ℝ) + 1) * r ^ n * Real.sin ψ *
          (Polynomial.derivative (Polynomial.legendre n)).eval (Real.cos ψ) :=
  (hasDerivAt_truncatedPoissonKernelAngle N r ψ).deriv

/-- Vanishing of the first angular derivative at the antipodal point $\psi = \pi$:
$\frac{\partial \tilde{K}_N}{\partial \psi}(r, \pi) = 0$. -/
theorem deriv_truncatedPoissonKernelAngle_pi (N : ℕ) (r : ℝ) :
    deriv (truncatedPoissonKernelAngle N r) Real.pi = 0 := by
  simp [deriv_truncatedPoissonKernelAngle]

/-- Second angular derivative of the truncated 3D Poisson kernel:
$$\frac{\partial^2 \tilde{K}_N}{\partial \psi^2}(r, \psi)
  = -\sum_{n=0}^N (2n + 1) r^n \bigl(\cos\psi\, P_n'(\cos\psi)
      - \sin^2\psi\, P_n''(\cos\psi)\bigr).$$ -/
theorem iteratedDeriv_two_truncatedPoissonKernelAngle (N : ℕ) (r ψ : ℝ) :
    iteratedDeriv 2 (truncatedPoissonKernelAngle N r) ψ =
      -∑ n ∈ Finset.range (N + 1),
        (2 * (n : ℝ) + 1) * r ^ n *
          (Real.cos ψ * (Polynomial.derivative (Polynomial.legendre n)).eval (Real.cos ψ) -
            Real.sin ψ ^ 2 *
              (Polynomial.derivative (Polynomial.derivative (Polynomial.legendre n))).eval
                (Real.cos ψ)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  have hderiv_fun : deriv (truncatedPoissonKernelAngle N r) = fun φ ↦
      -∑ n ∈ Finset.range (N + 1),
        (2 * (n : ℝ) + 1) * r ^ n * Real.sin φ *
          (Polynomial.derivative (Polynomial.legendre n)).eval (Real.cos φ) := by
    ext φ
    exact deriv_truncatedPoissonKernelAngle N r φ
  rw [hderiv_fun]
  have hterm : ∀ n ∈ Finset.range (N + 1),
      HasDerivAt
        (fun φ ↦ (2 * (n : ℝ) + 1) * r ^ n * Real.sin φ *
          (Polynomial.derivative (Polynomial.legendre n)).eval (Real.cos φ))
        ((2 * (n : ℝ) + 1) * r ^ n *
          (Real.cos ψ * (Polynomial.derivative (Polynomial.legendre n)).eval (Real.cos ψ) -
            Real.sin ψ ^ 2 *
              (Polynomial.derivative (Polynomial.derivative (Polynomial.legendre n))).eval
                (Real.cos ψ)))
        ψ := by
    intro n _
    have hsin : HasDerivAt Real.sin (Real.cos ψ) ψ := Real.hasDerivAt_sin ψ
    have hpoly : HasDerivAt
        (fun φ ↦ (Polynomial.derivative (Polynomial.legendre n)).eval (Real.cos φ))
        ((Polynomial.derivative (Polynomial.derivative (Polynomial.legendre n))).eval (Real.cos ψ) *
          (-Real.sin ψ))
        ψ :=
      ((Polynomial.derivative (Polynomial.legendre n)).hasDerivAt (Real.cos ψ)).comp ψ
        (Real.hasDerivAt_cos ψ)
    refine (((hsin.const_mul ((2 * (n : ℝ) + 1) * r ^ n)).mul hpoly).congr_deriv
      (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun φ ↦ by
        simp only [Pi.mul_apply])
  exact (HasDerivAt.fun_sum hterm).neg.deriv

private lemma derivative_legendre_eval_neg_one (n : ℕ) :
    (Polynomial.derivative (Polynomial.legendre n)).eval (-1) =
      (-1 : ℝ) ^ (n + 1) * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
  have hode := congr_arg (Polynomial.eval (-1 : ℝ)) (Polynomial.legendre_ode n)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
    Polynomial.legendre_eval_neg_one] at hode
  rw [pow_succ (-1 : ℝ) n]
  linarith

/-- Antipodal second angular derivative of the truncated 3D Poisson kernel at $\psi = \pi$:
$$\frac{\partial^2 \tilde{K}_N}{\partial \psi^2}(r, \pi)
  = \frac{1}{2} \sum_{n=1}^N (-1)^{n+1} n(n + 1)(2n + 1) r^n.$$ -/
theorem iteratedDeriv_two_truncatedPoissonKernelAngle_pi (N : ℕ) (r : ℝ) :
    iteratedDeriv 2 (truncatedPoissonKernelAngle N r) Real.pi =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * antipodalDerivTerm n r := by
  rw [iteratedDeriv_two_truncatedPoissonKernelAngle, Real.cos_pi, Real.sin_pi]
  rw [← Finset.sum_neg_distrib]
  have hterm :
      (∑ n ∈ Finset.range (N + 1),
        -((2 * (n : ℝ) + 1) * r ^ n *
          ((-1 : ℝ) * (Polynomial.derivative (Polynomial.legendre n)).eval (-1) -
            0 ^ 2 *
              (Polynomial.derivative (Polynomial.derivative (Polynomial.legendre n))).eval (-1)))) =
        (1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ (n + 1) * antipodalDerivTerm n r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [derivative_legendre_eval_neg_one, antipodalDerivTerm_apply]
    ring
  rw [hterm]
  congr 1
  have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
    ext k
    simp [Finset.mem_Ico, Finset.mem_Icc]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), hIco]
  simp [antipodalDerivTerm_apply]

/-! ### Legendre evaluation helpers for concrete counterexamples -/

private lemma legendre_eval_succ_succ (n : ℕ) (t : ℝ) :
    (Polynomial.legendre (n + 2)).eval t =
      ((2 * (n : ℝ) + 3) * t * (Polynomial.legendre (n + 1)).eval t -
        ((n : ℝ) + 1) * (Polynomial.legendre n).eval t) / ((n : ℝ) + 2) := by
  have hrec := congr_arg (Polynomial.eval t) (Polynomial.legendre_three_term_recurrence n)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero] at hrec
  have hden : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [eq_div_iff hden]
  linarith

private lemma derivative_legendre_eval_succ (n : ℕ) {t : ℝ} (ht : t ≠ 1) :
    (Polynomial.derivative (Polynomial.legendre (n + 1))).eval t =
      ((n : ℝ) + 1) * ((Polynomial.legendre n).eval t - (Polynomial.legendre (n + 1)).eval t) /
          (1 - t) -
        (Polynomial.derivative (Polynomial.legendre n)).eval t := by
  have hrel := congr_arg (Polynomial.eval t) (Polynomial.one_sub_X_mul_derivative_legendre_add n)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C] at hrel
  have h1mt : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [eq_sub_iff_add_eq, eq_div_iff h1mt]
  linarith

/-! ### Discrepancy 1 (`main.tex:475`): non-necessity of pairwise ratio monotonicity -/

/-- **Discrepancy 1 (`main.tex` line 475)**: the ratio condition $a_{n+1}/a_n \le 1$ for all
$1 \le n \le N$ is not necessary for $\partial_\psi^2 \tilde{K}_N(r, \pi) \ge 0$. At the odd degree
$N = 5 \ge 4$ and $r = 1/4 \in [0, 1)$, we have
$\partial_\psi^2 \tilde{K}_5(1/4, \pi) = 285/1024 > 0$, yet $a_2(1/4)/a_1(1/4) = 5/4 > 1$. -/
theorem erratum_secondDeriv_antipodal_iff_counterexample :
    Odd (5 : ℕ) ∧ 4 ≤ (5 : ℕ) ∧ (0 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧
      iteratedDeriv 2 (truncatedPoissonKernelAngle 5 (1 / 4)) Real.pi = 285 / 1024 ∧
        0 < iteratedDeriv 2 (truncatedPoissonKernelAngle 5 (1 / 4)) Real.pi ∧
          antipodalDerivTerm 2 (1 / 4) / antipodalDerivTerm 1 (1 / 4) = 5 / 4 ∧
            1 < antipodalDerivTerm 2 (1 / 4) / antipodalDerivTerm 1 (1 / 4) := by
  have hd2 : iteratedDeriv 2 (truncatedPoissonKernelAngle 5 (1 / 4)) Real.pi = 285 / 1024 := by
    rw [iteratedDeriv_two_truncatedPoissonKernelAngle_pi,
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 5),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 4),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    simp only [antipodalDerivTerm_apply]
    norm_num
  have hrat : antipodalDerivTerm 2 (1 / 4) / antipodalDerivTerm 1 (1 / 4) = 5 / 4 := by
    simp only [antipodalDerivTerm_apply]
    norm_num
  refine ⟨by decide, by decide, by norm_num, by norm_num, hd2, ?_, hrat, ?_⟩
  · linarith
  · linarith

/-- Explicit negation of the `iff` stated in `main.tex` line 475 at $N = 5$ and $r = 1/4$. -/
theorem erratum_secondDeriv_antipodal_not_iff :
    ¬ (0 ≤ iteratedDeriv 2 (truncatedPoissonKernelAngle 5 (1 / 4)) Real.pi ↔
      ∀ n ∈ Finset.Icc 1 5,
        antipodalDerivTerm (n + 1) (1 / 4) / antipodalDerivTerm n (1 / 4) ≤ 1) := by
  have h := erratum_secondDeriv_antipodal_iff_counterexample
  intro hiff
  have hle := (hiff.mp h.2.2.2.2.2.1.le) 1 (by decide)
  linarith [h.2.2.2.2.2.2.2]

/-! ### Discrepancy 2 (`main.tex:479-482`): ratio threshold vs. theoretical radius -/

/-- Minimum ratio threshold at $n = 1$: $\frac{1 \cdot 3}{5 \cdot 3} = \frac{1}{5}$. -/
theorem ratioBound_one_eq : ratioBound 1 = 1 / 5 := by
  rw [ratioBound_apply]
  norm_num

/-- Monotonicity lower bound: `ratioBound 1 ≤ ratioBound n` for every `n ≥ 1`. -/
theorem ratioBound_one_le {n : ℕ} (hn : 1 ≤ n) : ratioBound 1 ≤ ratioBound n := by
  rw [ratioBound_one_eq, ratioBound_apply, le_div_iff₀ (by positivity)]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfac : 0 ≤ ((n : ℝ) - 1) * (4 * (n : ℝ) + 3) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma two_mul_succ_lt_exp_two_fifths {N : ℕ} (hN : 7 ≤ N) :
    2 * ((N : ℝ) + 1) < Real.exp ((2 / 5 : ℝ) * ((N : ℝ) + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp3 : (16 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (16 : ℝ) < (2.71 : ℝ) ^ 3 := by norm_num
        _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hle : Real.exp 3 ≤ Real.exp ((2 / 5 : ℝ) * (((7 : ℕ) : ℝ) + 1)) :=
      Real.exp_le_exp.mpr (by norm_num)
    linarith
  | succ k hk ih =>
    have hkR : (7 : ℝ) ≤ k := by exact_mod_cast hk
    have hstep : 2 * (((k + 1 : ℕ) : ℝ) + 1) ≤ (9 / 8 : ℝ) * (2 * ((k : ℝ) + 1)) := by
      push_cast
      nlinarith
    have hexp_step : (9 / 8 : ℝ) < Real.exp (2 / 5) := by
      have hadd := Real.add_one_le_exp (2 / 5 : ℝ)
      linarith
    have hexp_eq : Real.exp ((2 / 5 : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) =
        Real.exp (2 / 5) * Real.exp ((2 / 5 : ℝ) * ((k : ℝ) + 1)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_eq]
    calc 2 * (((k + 1 : ℕ) : ℝ) + 1)
        ≤ (9 / 8 : ℝ) * (2 * ((k : ℝ) + 1)) := hstep
      _ < Real.exp (2 / 5) * Real.exp ((2 / 5 : ℝ) * ((k : ℝ) + 1)) :=
          mul_lt_mul' hexp_step.le ih (by positivity) (by positivity)

/-- **Discrepancy 2 (`main.tex` lines 479–482)**: for every $N \ge 7$, the uniform pairwise-ratio
threshold `ratioBound 1 = 1 / 5` is strictly smaller than the theoretical positivity radius
`theoreticalRadius N`. -/
theorem erratum_ratioBound_lt_theoreticalRadius {N : ℕ} (hN : 7 ≤ N) :
    ratioBound 1 < theoreticalRadius N := by
  have hx_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hlog : Real.log (2 * ((N : ℝ) + 1)) < (2 / 5 : ℝ) * ((N : ℝ) + 1) :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr (two_mul_succ_lt_exp_two_fifths hN)
  have hwidth : theoreticalWidth N < 4 / 5 := by
    rw [theoreticalWidth_apply, div_lt_iff₀ hx_pos]
    linarith
  rw [ratioBound_one_eq, theoreticalRadius_apply]
  linarith

/-! ### Discrepancy 3 (`main.tex:456-482`): local minimum vs. global minimum -/

private lemma truncatedPoissonKernel_seven_neg_lt :
    truncatedPoissonKernel 7 (19 / 20) (4 / 5) < truncatedPoissonKernel 7 (19 / 20) (-1) := by
  have hneg1 : truncatedPoissonKernel 7 (19 / 20) (-1) = -11139121 / 2048000 := by
    rw [truncatedPoissonKernel_neg_one_of_odd (by decide) (by norm_num), antipodalClosedForm_apply]
    norm_num
  have hP0 : (Polynomial.legendre 0).eval (4 / 5 : ℝ) = 1 := by
    simp [Polynomial.legendre_zero]
  have hP1 : (Polynomial.legendre 1).eval (4 / 5 : ℝ) = 4 / 5 := by
    simp [Polynomial.legendre_one]
  have hP2 : (Polynomial.legendre 2).eval (4 / 5 : ℝ) = 23 / 50 := by
    rw [legendre_eval_succ_succ 0, hP0, hP1]
    norm_num
  have hP3 : (Polynomial.legendre 3).eval (4 / 5 : ℝ) = 2 / 25 := by
    rw [legendre_eval_succ_succ 1, hP1, hP2]
    norm_num
  have hP4 : (Polynomial.legendre 4).eval (4 / 5 : ℝ) = -233 / 1000 := by
    rw [legendre_eval_succ_succ 2, hP2, hP3]
    norm_num
  have hP5 : (Polynomial.legendre 5).eval (4 / 5 : ℝ) = -2497 / 6250 := by
    rw [legendre_eval_succ_succ 3, hP3, hP4]
    norm_num
  have hP6 : (Polynomial.legendre 6).eval (4 / 5 : ℝ) = -97949 / 250000 := by
    rw [legendre_eval_succ_succ 4, hP4, hP5]
    norm_num
  have hP7 : (Polynomial.legendre 7).eval (4 / 5 : ℝ) = -74891 / 312500 := by
    rw [legendre_eval_succ_succ 5, hP5, hP6]
    norm_num
  have hpos45 : truncatedPoissonKernel 7 (19 / 20) (4 / 5) = -27635647720177 / 5000000000000 := by
    rw [truncatedPoissonKernel_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hP0, hP1, hP2, hP3, hP4, hP5, hP6, hP7]
    norm_num
  rw [hneg1, hpos45]
  norm_num

/-- **Discrepancy 3 (`main.tex` lines 456–482)**: local minimality at the antipodal point
$\psi = \pi$ does not imply global minimality on $[0, \pi]$. At $N = 7$ and $r = 19/20 \in (0, 1)$,
$\partial_\psi \tilde{K}_7(19/20, \pi) = 0$ and $\partial_\psi^2 \tilde{K}_7(19/20, \pi) > 0$, yet
$\tilde{K}_7(19/20, \arccos(4/5)) < \tilde{K}_7(19/20, \pi)$. -/
theorem erratum_globalMin_not_antipodal :
    Odd (7 : ℕ) ∧ 4 ≤ (7 : ℕ) ∧ (19 / 20 : ℝ) ∈ Set.Ioo 0 1 ∧
      deriv (truncatedPoissonKernelAngle 7 (19 / 20)) Real.pi = 0 ∧
        0 < iteratedDeriv 2 (truncatedPoissonKernelAngle 7 (19 / 20)) Real.pi ∧
          Real.arccos (4 / 5) ∈ Set.Icc 0 Real.pi ∧
            truncatedPoissonKernelAngle 7 (19 / 20) (Real.arccos (4 / 5)) <
              truncatedPoissonKernelAngle 7 (19 / 20) Real.pi := by
  have hd2_pos : 0 < iteratedDeriv 2 (truncatedPoissonKernelAngle 7 (19 / 20)) Real.pi := by
    rw [iteratedDeriv_two_truncatedPoissonKernelAngle_pi,
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 7),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 6),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 5),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 4),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    simp only [antipodalDerivTerm_apply]
    norm_num
  have harccos_mem : Real.arccos (4 / 5) ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hlt : truncatedPoissonKernelAngle 7 (19 / 20) (Real.arccos (4 / 5)) <
      truncatedPoissonKernelAngle 7 (19 / 20) Real.pi := by
    rw [truncatedPoissonKernelAngle_apply, truncatedPoissonKernelAngle_apply,
      Real.cos_arccos (by norm_num) (by norm_num), Real.cos_pi]
    exact truncatedPoissonKernel_seven_neg_lt
  exact ⟨by decide, by decide, ⟨by norm_num, by norm_num⟩,
    deriv_truncatedPoissonKernelAngle_pi 7 (19 / 20), hd2_pos, harccos_mem, hlt⟩

/-! ### Discrepancy 4 (`main.tex:466`): interior critical points where `P_1' ≠ 0` -/

private lemma deriv_sum_five_three_quarters_at_zero :
    (∑ n ∈ Finset.range 6,
      (2 * (n : ℝ) + 1) * (3 / 4 : ℝ) ^ n *
        (Polynomial.derivative (Polynomial.legendre n)).eval 0) = 22239 / 8192 := by
  have hP0 : (Polynomial.legendre 0).eval (0 : ℝ) = 1 := by simp [Polynomial.legendre_zero]
  have hP1 : (Polynomial.legendre 1).eval (0 : ℝ) = 0 := by simp [Polynomial.legendre_one]
  have hP2 : (Polynomial.legendre 2).eval (0 : ℝ) = -1 / 2 := by
    rw [legendre_eval_succ_succ 0, hP0, hP1]; norm_num
  have hP3 : (Polynomial.legendre 3).eval (0 : ℝ) = 0 := by
    rw [legendre_eval_succ_succ 1, hP1, hP2]; norm_num
  have hP4 : (Polynomial.legendre 4).eval (0 : ℝ) = 3 / 8 := by
    rw [legendre_eval_succ_succ 2, hP2, hP3]; norm_num
  have hP5 : (Polynomial.legendre 5).eval (0 : ℝ) = 0 := by
    rw [legendre_eval_succ_succ 3, hP3, hP4]; norm_num
  have hD0 : (Polynomial.derivative (Polynomial.legendre 0)).eval (0 : ℝ) = 0 := by
    simp [Polynomial.legendre_zero]
  have hD1 : (Polynomial.derivative (Polynomial.legendre 1)).eval (0 : ℝ) = 1 := by
    simp [Polynomial.legendre_one]
  have hD2 : (Polynomial.derivative (Polynomial.legendre 2)).eval (0 : ℝ) = 0 := by
    rw [derivative_legendre_eval_succ 1 (by norm_num), hP1, hP2, hD1]; norm_num
  have hD3 : (Polynomial.derivative (Polynomial.legendre 3)).eval (0 : ℝ) = -3 / 2 := by
    rw [derivative_legendre_eval_succ 2 (by norm_num), hP2, hP3, hD2]; norm_num
  have hD4 : (Polynomial.derivative (Polynomial.legendre 4)).eval (0 : ℝ) = 0 := by
    rw [derivative_legendre_eval_succ 3 (by norm_num), hP3, hP4, hD3]; norm_num
  have hD5 : (Polynomial.derivative (Polynomial.legendre 5)).eval (0 : ℝ) = 15 / 8 := by
    rw [derivative_legendre_eval_succ 4 (by norm_num), hP4, hP5, hD4]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hD0, hD1, hD2, hD3, hD4, hD5]
  norm_num

private lemma deriv_sum_five_three_quarters_at_half :
    (∑ n ∈ Finset.range 6,
      (2 * (n : ℝ) + 1) * (3 / 4 : ℝ) ^ n *
        (Polynomial.derivative (Polynomial.legendre n)).eval (1 / 2)) = -351981 / 131072 := by
  have hP0 : (Polynomial.legendre 0).eval (1 / 2 : ℝ) = 1 := by simp [Polynomial.legendre_zero]
  have hP1 : (Polynomial.legendre 1).eval (1 / 2 : ℝ) = 1 / 2 := by simp [Polynomial.legendre_one]
  have hP2 : (Polynomial.legendre 2).eval (1 / 2 : ℝ) = -1 / 8 := by
    rw [legendre_eval_succ_succ 0, hP0, hP1]; norm_num
  have hP3 : (Polynomial.legendre 3).eval (1 / 2 : ℝ) = -7 / 16 := by
    rw [legendre_eval_succ_succ 1, hP1, hP2]; norm_num
  have hP4 : (Polynomial.legendre 4).eval (1 / 2 : ℝ) = -37 / 128 := by
    rw [legendre_eval_succ_succ 2, hP2, hP3]; norm_num
  have hP5 : (Polynomial.legendre 5).eval (1 / 2 : ℝ) = 23 / 256 := by
    rw [legendre_eval_succ_succ 3, hP3, hP4]; norm_num
  have hD0 : (Polynomial.derivative (Polynomial.legendre 0)).eval (1 / 2 : ℝ) = 0 := by
    simp [Polynomial.legendre_zero]
  have hD1 : (Polynomial.derivative (Polynomial.legendre 1)).eval (1 / 2 : ℝ) = 1 := by
    simp [Polynomial.legendre_one]
  have hD2 : (Polynomial.derivative (Polynomial.legendre 2)).eval (1 / 2 : ℝ) = 3 / 2 := by
    rw [derivative_legendre_eval_succ 1 (by norm_num), hP1, hP2, hD1]; norm_num
  have hD3 : (Polynomial.derivative (Polynomial.legendre 3)).eval (1 / 2 : ℝ) = 3 / 8 := by
    rw [derivative_legendre_eval_succ 2 (by norm_num), hP2, hP3, hD2]; norm_num
  have hD4 : (Polynomial.derivative (Polynomial.legendre 4)).eval (1 / 2 : ℝ) = -25 / 16 := by
    rw [derivative_legendre_eval_succ 3 (by norm_num), hP3, hP4, hD3]; norm_num
  have hD5 : (Polynomial.derivative (Polynomial.legendre 5)).eval (1 / 2 : ℝ) = -285 / 128 := by
    rw [derivative_legendre_eval_succ 4 (by norm_num), hP4, hP5, hD4]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hD0, hD1, hD2, hD3, hD4, hD5]
  norm_num

/-- **Discrepancy 4 (`main.tex` line 466)**: vanishing of the angular derivative
$\partial_\psi \tilde{K}_N(r, \psi) = 0$ does not imply $\psi \in \{0, \pi\}$ or
$P_n'(\cos \psi) = 0$ for individual $n$. At the odd degree $N = 5 \ge 4$ and
$r = 3/4 \in (0, 1)$, there exists an interior critical point $\psi \in (0, \pi)$ with
$\partial_\psi \tilde{K}_5(3/4, \psi) = 0$, while $P_1'(\cos \psi) = 1 \ne 0$. -/
theorem erratum_interior_critical_point_legendre_deriv :
    Odd (5 : ℕ) ∧ 4 ≤ (5 : ℕ) ∧ (3 / 4 : ℝ) ∈ Set.Ioo 0 1 ∧
      ∃ ψ ∈ Set.Ioo 0 Real.pi,
        deriv (truncatedPoissonKernelAngle 5 (3 / 4)) ψ = 0 ∧
          (Polynomial.derivative (Polynomial.legendre 1)).eval (Real.cos ψ) = 1 ∧
            (Polynomial.derivative (Polynomial.legendre 1)).eval (Real.cos ψ) ≠ 0 := by
  let g : ℝ → ℝ := fun t ↦
    ∑ n ∈ Finset.range 6,
      (2 * (n : ℝ) + 1) * (3 / 4 : ℝ) ^ n * (Polynomial.derivative (Polynomial.legendre n)).eval t
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro t
    have hderiv : HasDerivAt g
        (∑ n ∈ Finset.range 6,
          (2 * (n : ℝ) + 1) * (3 / 4 : ℝ) ^ n *
            (Polynomial.derivative (Polynomial.derivative (Polynomial.legendre n))).eval t)
        t := by
      refine HasDerivAt.fun_sum fun n _ ↦ ?_
      exact ((Polynomial.derivative (Polynomial.legendre n)).hasDerivAt t).const_mul _
    exact hderiv.continuousAt
  have hg0 : 0 < g 0 := by
    dsimp [g]
    rw [deriv_sum_five_three_quarters_at_zero]
    norm_num
  have hg_half : g (1 / 2) < 0 := by
    dsimp [g]
    rw [deriv_sum_five_three_quarters_at_half]
    norm_num
  obtain ⟨t, htIoo, hgt⟩ :=
    intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1 / 2) hg_cont.continuousOn ⟨hg_half, hg0⟩
  refine ⟨by decide, by decide, ⟨by norm_num, by norm_num⟩, Real.arccos t, ?_, ?_, ?_, ?_⟩
  · exact ⟨Real.arccos_pos.mpr (by linarith [htIoo.2]),
      Real.arccos_lt_pi.mpr (by linarith [htIoo.1])⟩
  · rw [deriv_truncatedPoissonKernelAngle]
    have hcos : Real.cos (Real.arccos t) = t :=
      Real.cos_arccos (by linarith [htIoo.1]) (by linarith [htIoo.2])
    have hsum :
        (∑ n ∈ Finset.range 6,
          (2 * (n : ℝ) + 1) * (3 / 4 : ℝ) ^ n * Real.sin (Real.arccos t) *
            (Polynomial.derivative (Polynomial.legendre n)).eval (Real.cos (Real.arccos t))) =
          Real.sin (Real.arccos t) * g (Real.cos (Real.arccos t)) := by
      dsimp [g]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hsum, hcos, hgt, mul_zero, neg_zero]
  · simp [Polynomial.legendre_one]
  · simp [Polynomial.legendre_one]

end Papers.arxiv_2610_13793

end
