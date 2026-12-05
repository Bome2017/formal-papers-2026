module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Schulze-Halberg, "Derivative of the
   Jacobi polynomials with respect to their order and applications to indefinite integration",
   arXiv:2606.28619 (v1), https://arxiv.org/abs/2606.28619. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Definitions for Order Derivatives of Jacobi Polynomials

Canonical definitions and basic identities for the real-order hypergeometric extension of the
Jacobi polynomials, its closed-form order derivative at nonnegative integer order, the Liouville
gauge-transformed Schrödinger potential and solution, the parametric Wronskian, and the real-order
extensions of Gegenbauer, Legendre, and Chebyshev polynomials.

## Main declarations

- `Papers.arxiv_2606_28619.jacobiOrderExt`: hypergeometric extension $P_\mu^{(a,b)}(x)$ of the
  Jacobi polynomial to real order $\mu$.
- `Papers.arxiv_2606_28619.jacobiOrderExtAlt`: alternative hypergeometric representation of
  $P_\mu^{(a,b)}(x)$ around $(1+x)/2$ valid for non-integer $b$.
- `Papers.arxiv_2606_28619.jacobiOrderDeriv`: closed-form expression for
  $[\partial_\mu P_\mu^{(a,b)}(x)]_{\mu=n}$ involving digamma functions and ${}_3F_2$.
- `Papers.arxiv_2606_28619.jacobiSchrodingerSol` and
  `Papers.arxiv_2606_28619.jacobiSchrodingerPotential`: Liouville gauge-transformed wavefunction
  and potential for the Jacobi differential equation.
- `Papers.arxiv_2606_28619.paramWronskian`: parametric Wronskian
  $W_{\partial_\mu u, u}(x, \mu)$.
- `Papers.arxiv_2606_28619.gegenbauerOrderExt`, `Papers.arxiv_2606_28619.legendreOrderExt`,
  `Papers.arxiv_2606_28619.chebyshevTOrderExt`, `Papers.arxiv_2606_28619.chebyshevUOrderExt`:
  real-order extensions of Gegenbauer, Legendre, and Chebyshev polynomials.

## Source correspondence

- `jac_par.tex` (`arXiv:2606.28619v1`):
  - Hypergeometric extension, Equation (1) (Section 2, line 98).
  - Order-derivative formula, Equation (13) (Section 2, lines 203–215).
  - Schrödinger gauge functions, Equation (16), potential $V(x, \mu)$, and Wronskian,
    Equation (18) (Section 3, lines 267–299); `jacobiSchrodingerPotential` uses the
    $+2\mu(1+a+b)+2\mu^2$ sign in the $4(x-1)$ numerator required for $u_{xx} + V u = 0$ and
    $\partial_\mu V = (1+a+b+2\mu)/(1-x^2)$.
  - Alternative representation, Equation (23), and Gegenbauer/Legendre/Chebyshev definitions
    (Section 4, lines 358–401).
-/

public section

namespace Papers.arxiv_2606_28619

open scoped BigOperators Nat
open Finset Real Hypergeometric

/-- Real-order hypergeometric extension $P_\mu^{(a,b)}(x)$ of the Jacobi polynomial,
defined for $a \notin \{-1, -2, \dots\}$ and $|(1-x)/2| < 1$ (or $\mu \in \mathbb{N}$). -/
noncomputable def jacobiOrderExt (a b μ x : ℝ) : ℝ :=
  Real.Gamma (a + μ + 1) / (Real.Gamma (μ + 1) * Real.Gamma (a + 1)) *
    ordinaryHypergeometric (-μ) (a + b + μ + 1) (a + 1) ((1 - x) / 2)

theorem jacobiOrderExt_def (a b μ x : ℝ) :
    jacobiOrderExt a b μ x =
      Real.Gamma (a + μ + 1) / (Real.Gamma (μ + 1) * Real.Gamma (a + 1)) *
        ordinaryHypergeometric (-μ) (a + b + μ + 1) (a + 1) ((1 - x) / 2) := by
  rfl

/-- Alternative hypergeometric representation of $P_\mu^{(a,b)}(x)$ around $(1 + x) / 2$,
valid for $b \notin \mathbb{Z}$. -/
noncomputable def jacobiOrderExtAlt (a b μ x : ℝ) : ℝ :=
  Real.Gamma (-b) / (Real.Gamma (μ + 1) * Real.Gamma (-μ - b)) *
    ordinaryHypergeometric (-μ) (a + b + μ + 1) (b + 1) ((1 + x) / 2)

theorem jacobiOrderExtAlt_def (a b μ x : ℝ) :
    jacobiOrderExtAlt a b μ x =
      Real.Gamma (-b) / (Real.Gamma (μ + 1) * Real.Gamma (-μ - b)) *
        ordinaryHypergeometric (-μ) (a + b + μ + 1) (b + 1) ((1 + x) / 2) := by
  rfl

/-- Closed-form expression for the derivative $[\partial_\mu P_\mu^{(a,b)}(x)]_{\mu = n}$
at a nonnegative integer order $n$. -/
noncomputable def jacobiOrderDeriv (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  let z := (1 - x) / 2
  let pref := Real.Gamma (1 + a + n) / (Real.Gamma (1 + a) * Real.Gamma (1 + n))
  pref * (Real.digamma (1 + a + n) - Real.digamma (1 + n)) *
      ordinaryHypergeometric (-(n : ℝ)) (a + b + n + 1) (a + 1) z +
    Real.Gamma (a + n + 1) / (Real.Gamma (n + 1) * Real.Gamma (a + 1)) *
      (∑ k ∈ Icc 1 n, ∑ j ∈ range k,
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (a + b + n + 1)) /
          ((k ! : ℝ) * (ascPochhammer ℝ k).eval (a + 1)) *
          (-(1 / ((j : ℝ) - n)) + 1 / (a + b + n + 1 + j)) * z ^ k -
        ((ascPochhammer ℝ n).eval (-(n : ℝ)) * (ascPochhammer ℝ (n + 1)).eval (a + b + n + 1)) /
          ((2 : ℝ) ^ (n + 1) * ((n + 1)! : ℝ) * (ascPochhammer ℝ (n + 1)).eval (a + 1)) *
          (1 - x) ^ (n + 1) *
          generalized ![1, 1, 2 + a + b + 2 * n] ![n + 2, n + a + 2] z)

theorem jacobiOrderDeriv_def (a b : ℝ) (n : ℕ) (x : ℝ) :
    jacobiOrderDeriv a b n x =
      let z := (1 - x) / 2
      let pref := Real.Gamma (1 + a + n) / (Real.Gamma (1 + a) * Real.Gamma (1 + n))
      pref * (Real.digamma (1 + a + n) - Real.digamma (1 + n)) *
          ordinaryHypergeometric (-(n : ℝ)) (a + b + n + 1) (a + 1) z +
        Real.Gamma (a + n + 1) / (Real.Gamma (n + 1) * Real.Gamma (a + 1)) *
          (∑ k ∈ Icc 1 n, ∑ j ∈ range k,
            ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (a + b + n + 1)) /
              ((k ! : ℝ) * (ascPochhammer ℝ k).eval (a + 1)) *
              (-(1 / ((j : ℝ) - n)) + 1 / (a + b + n + 1 + j)) * z ^ k -
            ((ascPochhammer ℝ n).eval (-(n : ℝ)) *
                (ascPochhammer ℝ (n + 1)).eval (a + b + n + 1)) /
              ((2 : ℝ) ^ (n + 1) * ((n + 1)! : ℝ) * (ascPochhammer ℝ (n + 1)).eval (a + 1)) *
              (1 - x) ^ (n + 1) *
              generalized ![1, 1, 2 + a + b + 2 * n] ![n + 2, n + a + 2] z) := by
  rfl

/-- Liouville gauge-transformed wavefunction $u(x, \mu) = (1-x)^{(a+1)/2}(1+x)^{(b+1)/2}
P_\mu^{(a,b)}(x)$ solving the Schrödinger equation $u_{xx} + V u = 0$. -/
noncomputable def jacobiSchrodingerSol (a b μ x : ℝ) : ℝ :=
  (1 - x) ^ ((a + 1) / 2) * (1 + x) ^ ((b + 1) / 2) * jacobiOrderExt a b μ x

theorem jacobiSchrodingerSol_def (a b μ x : ℝ) :
    jacobiSchrodingerSol a b μ x =
      (1 - x) ^ ((a + 1) / 2) * (1 + x) ^ ((b + 1) / 2) * jacobiOrderExt a b μ x := by
  rfl

/-- Repaired Schrödinger potential $V(x, \mu)$ associated with `jacobiSchrodingerSol`. -/
noncomputable def jacobiSchrodingerPotential (a b μ x : ℝ) : ℝ :=
  (1 - a ^ 2) / (4 * (x - 1) ^ 2) + (1 - b ^ 2) / (4 * (1 + x) ^ 2) -
    ((1 + a) * (1 + b) + 2 * μ * (1 + a + b) + 2 * μ ^ 2) / (4 * (x - 1)) +
    ((a + 1) * (b + 1) + 2 * μ * (1 + a + b) + 2 * μ ^ 2) / (4 * (x + 1))

theorem jacobiSchrodingerPotential_def (a b μ x : ℝ) :
    jacobiSchrodingerPotential a b μ x =
      (1 - a ^ 2) / (4 * (x - 1) ^ 2) + (1 - b ^ 2) / (4 * (1 + x) ^ 2) -
        ((1 + a) * (1 + b) + 2 * μ * (1 + a + b) + 2 * μ ^ 2) / (4 * (x - 1)) +
        ((a + 1) * (b + 1) + 2 * μ * (1 + a + b) + 2 * μ ^ 2) / (4 * (x + 1)) := by
  rfl

/-- Parametric Wronskian $W_{\partial_\mu u, u}(x, \mu) =
\partial_\mu u(x, \mu) \partial_x u(x, \mu) - u(x, \mu) \partial_x (\partial_\mu u)(x, \mu)$. -/
noncomputable def paramWronskian (u : ℝ → ℝ → ℝ) (x μ : ℝ) : ℝ :=
  deriv (fun ν ↦ u x ν) μ * deriv (fun t ↦ u t μ) x -
    u x μ * deriv (fun t ↦ deriv (fun ν ↦ u t ν) μ) x

theorem paramWronskian_def (u : ℝ → ℝ → ℝ) (x μ : ℝ) :
    paramWronskian u x μ =
      deriv (fun ν ↦ u x ν) μ * deriv (fun t ↦ u t μ) x -
        u x μ * deriv (fun t ↦ deriv (fun ν ↦ u t ν) μ) x := by
  rfl

/-- Real-order extension of the Gegenbauer polynomial $C_\mu^a(x)$. -/
noncomputable def gegenbauerOrderExt (a μ x : ℝ) : ℝ :=
  Real.Gamma (2 * a + μ) * Real.Gamma (a + 1 / 2) /
    (Real.Gamma (2 * a) * Real.Gamma (a + μ + 1 / 2)) *
    jacobiOrderExt (a - 1 / 2) (a - 1 / 2) μ x

theorem gegenbauerOrderExt_def (a μ x : ℝ) :
    gegenbauerOrderExt a μ x =
      Real.Gamma (2 * a + μ) * Real.Gamma (a + 1 / 2) /
        (Real.Gamma (2 * a) * Real.Gamma (a + μ + 1 / 2)) *
        jacobiOrderExt (a - 1 / 2) (a - 1 / 2) μ x := by
  rfl

/-- Real-order extension of the Legendre polynomial $P_\mu(x) = P_\mu^{(0,0)}(x)$. -/
noncomputable def legendreOrderExt (μ x : ℝ) : ℝ :=
  jacobiOrderExt 0 0 μ x

theorem legendreOrderExt_def (μ x : ℝ) :
    legendreOrderExt μ x = jacobiOrderExt 0 0 μ x := by
  rfl

/-- Real-order extension of the Chebyshev polynomial of the first kind
$T_\mu(x) = P_\mu^{(-1/2, -1/2)}(x) / P_\mu^{(-1/2, -1/2)}(1)$. -/
noncomputable def chebyshevTOrderExt (μ x : ℝ) : ℝ :=
  jacobiOrderExt (-(1 / 2)) (-(1 / 2)) μ x / jacobiOrderExt (-(1 / 2)) (-(1 / 2)) μ 1

theorem chebyshevTOrderExt_def (μ x : ℝ) :
    chebyshevTOrderExt μ x =
      jacobiOrderExt (-(1 / 2)) (-(1 / 2)) μ x / jacobiOrderExt (-(1 / 2)) (-(1 / 2)) μ 1 := by
  rfl

/-- Real-order extension of the Chebyshev polynomial of the second kind
$U_\mu(x) = (\mu + 1) P_\mu^{(1/2, 1/2)}(x) / P_\mu^{(1/2, 1/2)}(1)$. -/
noncomputable def chebyshevUOrderExt (μ x : ℝ) : ℝ :=
  (μ + 1) * jacobiOrderExt (1 / 2) (1 / 2) μ x / jacobiOrderExt (1 / 2) (1 / 2) μ 1

theorem chebyshevUOrderExt_def (μ x : ℝ) :
    chebyshevUOrderExt μ x =
      (μ + 1) * jacobiOrderExt (1 / 2) (1 / 2) μ x / jacobiOrderExt (1 / 2) (1 / 2) μ 1 := by
  rfl

/-- Ratio of shifted Gamma values equals the ascending Pochhammer polynomial at natural steps. -/
theorem gamma_add_natCast_div_eq_ascPochhammer {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) (n : ℕ) :
    Real.Gamma (x + n) / Real.Gamma x = (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero =>
    simp [Real.Gamma_ne_zero hx]
  | succ k ih =>
    have hxk : x + (k : ℝ) ≠ 0 := by
      intro h
      exact hx k (by linarith)
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hxk, mul_div_assoc, ih,
      ascPochhammer_succ_eval]
    ring

end Papers.arxiv_2606_28619
