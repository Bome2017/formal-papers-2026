module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payman Eskandari, "On two families of
   period integrals related to Catalan's constant", arXiv:2609.26308,
   https://arxiv.org/abs/2609.26308v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26308.CatalanEvaluations

import Papers.arxiv_2609_26308.HypergeomRecurrences
import Papers.arxiv_2609_26308.MotivicRecurrences
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Main Identities Between Motivic and Hypergeometric Period Integrals

This module completes the inductive comparison between the motivic period integrals on the standard
2-simplex $\Delta$ and the hypergeometric period integrals on $[0, 1]^2$:

* **The base family $(\varepsilon, m) = (1, 0)$**: both $I_1(0, n)$ and $\widehat{J}_1(0, n)$
  satisfy the first-order non-homogeneous recurrence
  $$8(n + 1) X(n + 1) = (2n + 1) X(n) - \frac{(6n + 5)\,(2n)!\,(2n + 1)!}{(4n + 3)!},$$
  and since $I_1(0, 0) = G = \widehat{J}_1(0, 0)$, it follows that $I_1(0, n) = \widehat{J}_1(0, n)$
  for all integers $n \ge 0$.
* **The $m = 1$ slice and general induction on $m$**: combining the non-homogeneous boundary
  relations at $m = 1$ with the homogeneous pole-reduction recurrences yields
  $I_\varepsilon(m, n) = \widehat{J}_\varepsilon(m, n)$ for all $\varepsilon \in \{0, 1\}$ and all
  integers $m, n$ satisfying $0 \le m \le 2n + 1 - \varepsilon$.
* **Explicit integral identities and diagonal specializations**: unpacking the reparametrized
  families gives the odd-pole and even-pole Gamma-factor identities between the motivic simplex
  integrals $\iint_\Delta f^n h^m / g^{2m + \varepsilon}\,dx\,dy$ and the unit-square
  hypergeometric integrals, together with their diagonal $n = m$ specializations where the
  Gamma quotient simplifies to $2^{-2m - 3}$.
* **Explicit Catalan linear-form evaluations**: closed-form evaluations of $I_1(0, 1)$,
  $\widehat{J}_1(0, 1)$, $I_0(1, 0)$, $\widehat{J}_0(1, 0)$, $I_0(1, 1)$, $I_1(1, 1)$, and
  $\widehat{J}_1(1, 1)$ as explicit $\mathbb{Q}$-linear combinations of $1$ and Catalan's constant
  $G$.

## Main declarations

* `Papers.arxiv_2609_26308.hypergeomPlaneIntegral_one_zero_recurrence_beta`,
  `Papers.arxiv_2609_26308.hypergeomPlaneIntegral_one_zero_recurrence`: the first-order
  non-homogeneous recurrence for $J_1(0, n)$ in Beta and Gamma-factorial forms.
* `Papers.arxiv_2609_26308.motivicPlaneIntegral_one_zero_recurrence`,
  `Papers.arxiv_2609_26308.renormHypergeomIntegral_one_zero_recurrence`: the matching first-order
  non-homogeneous recurrence for $I_1(0, n)$ and $\widehat{J}_1(0, n)$.
* `Papers.arxiv_2609_26308.motivicPlaneIntegral_one_zero_eq`: equality
  $I_1(0, n) = \widehat{J}_1(0, n)$ for all integers $n \ge 0$.
* `Papers.arxiv_2609_26308.motivicPlaneIntegral_one_eq_renormHypergeomIntegral`: equality
  $I_\varepsilon(1, n) = \widehat{J}_\varepsilon(1, n)$ for $\varepsilon \in \{0, 1\}$ and
  $n \ge \varepsilon$.
* `Papers.arxiv_2609_26308.motivicPlaneIntegral_eq_renormHypergeomIntegral`,
  `Papers.arxiv_2609_26308.motivicIntegral_zero_eq_gammaFactor_mul_hypergeomIntegral`: the full
  special-plane identity $I_\varepsilon(0, m, n) = A_\varepsilon(m, n) J(n - m + 1 - \varepsilon,
  m, n)$ for $\varepsilon \in \{0, 1\}$ and $0 \le m \le 2n + 1 - \varepsilon$.
* `Papers.arxiv_2609_26308.motivic_eq_hypergeom_odd_pole`,
  `Papers.arxiv_2609_26308.motivic_eq_hypergeom_even_pole`: the main identities relating
  $\iint_\Delta f^n h^m / g^{2m + 1}$ and $\iint_\Delta f^n h^m / g^{2m}$ to hypergeometric
  integrals over $[0, 1]^2$.
* `Papers.arxiv_2609_26308.motivic_eq_hypergeom_diag_odd_pole`,
  `Papers.arxiv_2609_26308.motivic_eq_hypergeom_diag_even_pole`: the $n = m$ diagonal
  identities with prefactor $2^{-2m - 3}$.
* `Papers.arxiv_2609_26308.motivicPlaneIntegral_one_zero_one`,
  `Papers.arxiv_2609_26308.renormHypergeomIntegral_one_zero_one`,
  `Papers.arxiv_2609_26308.motivicPlaneIntegral_zero_one_zero`,
  `Papers.arxiv_2609_26308.renormHypergeomIntegral_zero_one_zero`,
  `Papers.arxiv_2609_26308.motivicPlaneIntegral_zero_one_one`,
  `Papers.arxiv_2609_26308.motivicPlaneIntegral_one_one_one`,
  `Papers.arxiv_2609_26308.renormHypergeomIntegral_one_one_one`: explicit evaluations in
  $\mathbb{Q} + \mathbb{Q} G$ at small parameters, including $(m, n) = (1, 1)$.

## Source correspondence

* `main-v1.tex`, Section 1 (`\label{thm1}`, lines 183–225):
  `motivic_eq_hypergeom_odd_pole`, `motivic_eq_hypergeom_even_pole`,
  `motivic_eq_hypergeom_diag_odd_pole`, `motivic_eq_hypergeom_diag_even_pole`.
* `main-v1.tex`, Section 2 (`\label{thm1 reformulated}`,
  lines 271–278) and Subsection 5.4 (lines 927–944):
  `motivicPlaneIntegral_eq_renormHypergeomIntegral`,
  `motivicIntegral_zero_eq_gammaFactor_mul_hypergeomIntegral`.
* `main-v1.tex`, Subsection 5.2
  (`\label{subsec: nontrivial base case}`, lines 795–902):
  `hypergeomPlaneIntegral_one_zero_recurrence_beta`, `hypergeomPlaneIntegral_one_zero_recurrence`,
  `motivicPlaneIntegral_one_zero_recurrence`, `renormHypergeomIntegral_one_zero_recurrence`,
  `motivicPlaneIntegral_one_zero_eq`.
* `main-v1.tex`, Subsection 5.3 (`\label{eq: thm m=1 case}`,
  lines 904–926): `motivicPlaneIntegral_one_eq_renormHypergeomIntegral`.
* `main-v1.tex`, Section 1 (lines 147–168 and `\label{eq5}` at
  $m = 1$): `motivicPlaneIntegral_one_zero_one`, `renormHypergeomIntegral_one_zero_one`,
  `motivicPlaneIntegral_zero_one_zero`, `renormHypergeomIntegral_zero_one_zero`,
  `motivicPlaneIntegral_zero_one_one`, `motivicPlaneIntegral_one_one_one`,
  `renormHypergeomIntegral_one_one_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26308

open MeasureTheory

/-! ### Order-1 non-homogeneous recurrence and the base family `(ε, m) = (1, 0)` -/

/-- For every natural number $n$, the special-plane hypergeometric period integrals $J_1(0, n)$
satisfy the first-order non-homogeneous Beta-function recurrence
$(4n + 1)(4n + 3) J_1(0, n) - 2(n + 1)(2n + 1) J_1(0, n + 1)
= (4n + 2) B(1/2, n + 1) ((4n + 3) B(1, n + 1/2) - 1)$. -/
theorem hypergeomPlaneIntegral_one_zero_recurrence_beta (n : ℕ) :
    (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) * hypergeomPlaneIntegral 1 0 (n : ℤ) -
      2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * hypergeomPlaneIntegral 1 0 ((n : ℤ) + 1) =
    (4 * (n : ℝ) + 2) * ProbabilityTheory.beta (1 / 2) ((n : ℝ) + 1) *
      ((4 * (n : ℝ) + 3) * ProbabilityTheory.beta 1 ((n : ℝ) + 1 / 2) - 1) := by
  have hbase := hypergeomIntegral_base_boundary_eq (Nat.cast_nonneg n : 0 ≤ (n : ℤ))
  simp only [Int.cast_natCast] at hbase
  have hpas := hypergeomIntegral_pascal (s := (n : ℤ)) (m := 0) (n := (n : ℤ))
    le_rfl (Nat.cast_nonneg n) (by omega)
  simp only [zero_add] at hpas
  have hp00 : hypergeomPlaneIntegral 0 0 (n : ℤ) = hypergeomIntegral ((n : ℤ) + 1) 0 (n : ℤ) := by
    rw [hypergeomPlaneIntegral_def]
    exact congrArg (fun k ↦ hypergeomIntegral k 0 (n : ℤ)) (by omega)
  have hp10 : hypergeomPlaneIntegral 1 0 (n : ℤ) = hypergeomIntegral (n : ℤ) 0 (n : ℤ) := by
    rw [hypergeomPlaneIntegral_def]
    exact congrArg (fun k ↦ hypergeomIntegral k 0 (n : ℤ)) (by omega)
  have hp10s : hypergeomPlaneIntegral 1 0 ((n : ℤ) + 1) =
      hypergeomIntegral ((n : ℤ) + 1) 0 ((n : ℤ) + 1) := by
    rw [hypergeomPlaneIntegral_def]
    exact congrArg (fun k ↦ hypergeomIntegral k 0 ((n : ℤ) + 1)) (by omega)
  rw [← hp00, ← hp10] at hpas
  rw [← hp00, ← hp10s] at hbase
  have hbeta := hypergeomPlaneIntegral_zero_zero_eq_beta n
  linear_combination hbase + (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) * hpas +
    (4 * (n : ℝ) + 2) * (4 * (n : ℝ) + 3) * hbeta

/-- For every natural number $n$, the special-plane hypergeometric period integrals $J_1(0, n)$
satisfy $(4n + 1)(4n + 3) J_1(0, n) - 2(n + 1)(2n + 1) J_1(0, n + 1)
= \frac{2(6n + 5)\,\Gamma(1/2)\,n!}{\Gamma(n + 3/2)}$. -/
theorem hypergeomPlaneIntegral_one_zero_recurrence (n : ℕ) :
    (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) * hypergeomPlaneIntegral 1 0 (n : ℤ) -
      2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * hypergeomPlaneIntegral 1 0 ((n : ℤ) + 1) =
    2 * (6 * (n : ℝ) + 5) * Real.Gamma (1 / 2) * (n.factorial : ℝ) /
      Real.Gamma ((n : ℝ) + 3 / 2) := by
  have hn_half : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hG_ne : Real.Gamma ((n : ℝ) + 3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hypergeomPlaneIntegral_one_zero_recurrence_beta,
    ProbabilityTheory.beta_one_left (by positivity), ProbabilityTheory.beta,
    Real.Gamma_nat_eq_factorial, show (1 / 2 : ℝ) + ((n : ℝ) + 1) = (n : ℝ) + 3 / 2 by ring]
  field_simp
  ring

private lemma beta_two_mul_add_one_sub_add_two (n : ℕ) :
    ProbabilityTheory.beta (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 1) -
      ProbabilityTheory.beta (2 * (n : ℝ) + 2) (2 * (n : ℝ) + 2) =
    (6 * (n : ℝ) + 5) * ((2 * n).factorial : ℝ) * ((2 * n + 1).factorial : ℝ) /
      ((4 * n + 3).factorial : ℝ) := by
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta]
  have hG2n1 : Real.Gamma (2 * (n : ℝ) + 1) = ((2 * n).factorial : ℝ) := by
    rw [show 2 * (n : ℝ) + 1 = ((2 * n : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hG2n2 : Real.Gamma (2 * (n : ℝ) + 2) = ((2 * n + 1).factorial : ℝ) := by
    rw [show 2 * (n : ℝ) + 2 = ((2 * n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hG4n2 : Real.Gamma ((2 * (n : ℝ) + 1) + (2 * (n : ℝ) + 1)) =
      ((4 * n + 1).factorial : ℝ) := by
    rw [show (2 * (n : ℝ) + 1) + (2 * (n : ℝ) + 1) = ((4 * n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hG4n4 : Real.Gamma ((2 * (n : ℝ) + 2) + (2 * (n : ℝ) + 2)) =
      ((4 * n + 3).factorial : ℝ) := by
    rw [show (2 * (n : ℝ) + 2) + (2 * (n : ℝ) + 2) = ((4 * n + 3 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hf2n1 : ((2 * n + 1).factorial : ℝ) = (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hf4n3 : ((4 * n + 3).factorial : ℝ) =
      (4 * (n : ℝ) + 3) * (4 * (n : ℝ) + 2) * ((4 * n + 1).factorial : ℝ) := by
    rw [show 4 * n + 3 = (4 * n + 2) + 1 by omega, Nat.factorial_succ,
      show 4 * n + 2 = (4 * n + 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have h4n1_ne : ((4 * n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h4n2_ne : (4 * (n : ℝ) + 2) ≠ 0 := by positivity
  have h4n3_ne : (4 * (n : ℝ) + 3) ≠ 0 := by positivity
  rw [hG2n1, hG2n2, hG4n2, hG4n4, hf2n1, hf4n3]
  field_simp
  ring

/-- For every natural number $n$, the motivic period integrals $I_1(0, n)$ satisfy the first-order
non-homogeneous recurrence
$8(n + 1) I_1(0, n + 1) = (2n + 1) I_1(0, n) - \frac{(6n + 5)\,(2n)!\,(2n + 1)!}{(4n + 3)!}$. -/
theorem motivicPlaneIntegral_one_zero_recurrence (n : ℕ) :
    8 * ((n : ℝ) + 1) * motivicPlaneIntegral 1 0 ((n : ℤ) + 1) =
      (2 * (n : ℝ) + 1) * motivicPlaneIntegral 1 0 (n : ℤ) -
        (6 * (n : ℝ) + 5) * ((2 * n).factorial : ℝ) * ((2 * n + 1).factorial : ℝ) /
          ((4 * n + 3).factorial : ℝ) := by
  have h1 := motivicIntegral_zero_one_zero_add_eight_mul (Nat.cast_nonneg n : 0 ≤ (n : ℤ))
  have h2 := two_mul_add_one_motivicIntegral_add_zero_one_zero (Nat.cast_nonneg n : 0 ≤ (n : ℤ))
  simp only [Int.cast_natCast] at h1 h2
  rw [motivicPlaneIntegral_def, motivicPlaneIntegral_def]
  have hdiff := beta_two_mul_add_one_sub_add_two n
  linear_combination h1 - h2 - hdiff

private lemma gammaFactor_one_zero_succ_mul_rhs (n : ℕ) :
    4 / (2 * (n : ℝ) + 1) * gammaFactor 1 0 ((n : ℤ) + 1) *
      (2 * (6 * (n : ℝ) + 5) * Real.Gamma (1 / 2) * (n.factorial : ℝ) /
        Real.Gamma ((n : ℝ) + 3 / 2)) =
    (6 * (n : ℝ) + 5) * ((2 * n).factorial : ℝ) * ((2 * n + 1).factorial : ℝ) /
      ((4 * n + 3).factorial : ℝ) := by
  rw [gammaFactor_def]
  simp only [Int.cast_one, Int.cast_zero, sub_zero, zero_add, Int.cast_add, Int.cast_natCast]
  have harg1 : (n : ℝ) + 1 + 1 / 2 = ((n + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
  have harg2 : (n : ℝ) + 1 + 3 / 2 - 1 = ((n + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
  have harg3 : 2 * ((n : ℝ) + 1) + 3 / 2 - 1 = ((2 * n + 2 : ℕ) : ℝ) + 1 / 2 := by
    push_cast; ring
  have harg4 : (n : ℝ) + 3 / 2 = ((n + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
  have hzpow : (2 : ℝ) ^ (-2 * ((n : ℤ) + 1) - 3) = (1 / 8 : ℝ) / (4 : ℝ) ^ (n + 1) := by
    rw [show (4 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (2 * (n + 1)) by rw [pow_mul]; norm_num,
      show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) by norm_num,
      eq_div_iff (by positivity : (2 : ℝ) ^ (2 * (n + 1)) ≠ 0),
      ← zpow_natCast (2 : ℝ) (2 * (n + 1)), ← zpow_add₀ two_ne_zero]
    congr 1
    push_cast
    ring
  rw [harg1, harg2, harg3, harg4, hzpow]
  have hGn1_ne : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 / 2) ≠ 0 := by
    positivity
  have hGhalf_ne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hGn1 := Real.Gamma_nat_add_half_eq_factorial (n + 1)
  have hG2n2 := Real.Gamma_nat_add_half_eq_factorial (2 * n + 2)
  have hG2n2_ne : Real.Gamma (((2 * n + 2 : ℕ) : ℝ) + 1 / 2) ≠ 0 := by positivity
  have hcancel :
      4 / (2 * (n : ℝ) + 1) *
        ((1 / 8 : ℝ) / (4 : ℝ) ^ (n + 1) *
          (Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 / 2) *
            Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 / 2) /
            (Real.Gamma (((2 * n + 2 : ℕ) : ℝ) + 1 / 2) * Real.Gamma (1 / 2)))) *
        (2 * (6 * (n : ℝ) + 5) * Real.Gamma (1 / 2) * (n.factorial : ℝ) /
          Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 / 2)) =
      (6 * (n : ℝ) + 5) * (n.factorial : ℝ) * Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 / 2) /
        ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ (n + 1) *
          Real.Gamma (((2 * n + 2 : ℕ) : ℝ) + 1 / 2)) := by
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h4pow : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [hcancel, hGn1, hG2n2, show 2 * (n + 1) = 2 * n + 2 by omega,
    show 2 * (2 * n + 2) = 4 * n + 4 by omega,
    show (4 : ℝ) ^ (2 * n + 2) = ((4 : ℝ) ^ (n + 1)) ^ 2 by
      rw [show 2 * n + 2 = (n + 1) * 2 by omega, pow_mul]]
  have hf_n1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf_2n2 : ((2 * n + 2).factorial : ℝ) =
      2 * ((n : ℝ) + 1) * ((2 * n + 1).factorial : ℝ) := by
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hf_2n1 : ((2 * n + 1).factorial : ℝ) = (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf_4n4 : ((4 * n + 4).factorial : ℝ) =
      4 * ((n : ℝ) + 1) * ((4 * n + 3).factorial : ℝ) := by
    rw [show 4 * n + 4 = (4 * n + 3) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h2n1_ne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have h4pow_ne : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have hfn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hf2n_ne : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hf4n3_ne : ((4 * n + 3).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [hf_n1, hf_2n2, hf_4n4, hf_2n1]
  field_simp
  ring

/-- For every natural number $n$, the renormalized hypergeometric period integrals
$\widehat{J}_1(0, n) = A_1(0, n) J_1(0, n)$ satisfy the first-order non-homogeneous recurrence
$8(n + 1) \widehat{J}_1(0, n + 1) = (2n + 1) \widehat{J}_1(0, n)
- \frac{(6n + 5)\,(2n)!\,(2n + 1)!}{(4n + 3)!}$. -/
theorem renormHypergeomIntegral_one_zero_recurrence (n : ℕ) :
    8 * ((n : ℝ) + 1) * renormHypergeomIntegral 1 0 ((n : ℤ) + 1) =
      (2 * (n : ℝ) + 1) * renormHypergeomIntegral 1 0 (n : ℤ) -
        (6 * (n : ℝ) + 5) * ((2 * n).factorial : ℝ) * ((2 * n + 1).factorial : ℝ) /
          ((4 * n + 3).factorial : ℝ) := by
  have hrec := hypergeomPlaneIntegral_one_zero_recurrence n
  have hA := gammaFactor_one_zero_eq_succ (n : ℤ)
  simp only [Int.cast_natCast] at hA
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have ht1 : 4 / (2 * (n : ℝ) + 1) * gammaFactor 1 0 ((n : ℤ) + 1) *
      ((4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) * hypergeomPlaneIntegral 1 0 (n : ℤ)) =
      (2 * (n : ℝ) + 1) * renormHypergeomIntegral 1 0 (n : ℤ) := by
    rw [renormHypergeomIntegral_def, hA]
    field_simp
  have ht2 : 4 / (2 * (n : ℝ) + 1) * gammaFactor 1 0 ((n : ℤ) + 1) *
      (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * hypergeomPlaneIntegral 1 0 ((n : ℤ) + 1)) =
      8 * ((n : ℝ) + 1) * renormHypergeomIntegral 1 0 ((n : ℤ) + 1) := by
    rw [renormHypergeomIntegral_def]
    field_simp
    ring
  have hrhs := gammaFactor_one_zero_succ_mul_rhs n
  linear_combination -(4 / (2 * (n : ℝ) + 1) * gammaFactor 1 0 ((n : ℤ) + 1)) * hrec +
    ht1 - ht2 - hrhs

/-- For every nonnegative integer $n \ge 0$, the motivic period integral $I_1(0, n)$ equals the
renormalized hypergeometric period integral $\widehat{J}_1(0, n)$. -/
theorem motivicPlaneIntegral_one_zero_eq {n : ℤ} (hn : 0 ≤ n) :
    motivicPlaneIntegral 1 0 n = renormHypergeomIntegral 1 0 n := by
  lift n to ℕ using hn with k
  induction k with
  | zero => exact motivicPlaneIntegral_one_zero_zero_eq
  | succ k ih =>
    have hI := motivicPlaneIntegral_one_zero_recurrence k
    have hJ := renormHypergeomIntegral_one_zero_recurrence k
    rw [ih] at hI
    have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := Nat.cast_succ k
    rw [hcast]
    exact mul_left_cancel₀ (by positivity : (8 * ((k : ℝ) + 1)) ≠ 0) (hI.trans hJ.symm)

/-! ### The slice `m = 1` and full induction on `m` -/

private lemma motivicPlaneIntegral_zero_one_eq_renormHypergeomIntegral {n : ℤ} (hn : 0 ≤ n) :
    motivicPlaneIntegral 0 1 n = renormHypergeomIntegral 0 1 n := by
  lift n to ℕ using hn with k
  have hI := motivicPlaneIntegral_zero_one_eq (Nat.cast_nonneg k : 0 ≤ (k : ℤ))
  simp only [Int.cast_natCast] at hI
  have hJ := renormHypergeomIntegral_zero_one_eq k
  have h00 := motivicPlaneIntegral_zero_zero_eq (Nat.cast_nonneg k : 0 ≤ (k : ℤ))
  have h10 := motivicPlaneIntegral_one_zero_eq (by omega : 0 ≤ (k : ℤ) + 1)
  rw [hI, hJ, h00, h10]

/-- For $\varepsilon \in \{0, 1\}$ and every integer $n \ge \varepsilon$, the special-plane
motivic period integral $I_\varepsilon(1, n)$ equals the renormalized hypergeometric period
integral $\widehat{J}_\varepsilon(1, n)$. -/
theorem motivicPlaneIntegral_one_eq_renormHypergeomIntegral {ε n : ℤ}
    (hε : ε = 0 ∨ ε = 1) (hn : ε ≤ n) :
    motivicPlaneIntegral ε 1 n = renormHypergeomIntegral ε 1 n := by
  rcases hε with rfl | rfl
  · exact motivicPlaneIntegral_zero_one_eq_renormHypergeomIntegral hn
  · have h01 := motivicPlaneIntegral_zero_one_eq_renormHypergeomIntegral (by omega : 0 ≤ n)
    have h10 := motivicPlaneIntegral_one_zero_eq (by omega : 0 ≤ n)
    have hI := motivicPlaneIntegral_pole_reduction_first (m := 1) (n := n) le_rfl (by omega)
    have hJ := renormHypergeomIntegral_pole_reduction_first (m := 1) (n := n) le_rfl (by omega)
    simp only [sub_self, Int.cast_one] at hI hJ
    rw [h01, h10] at hI
    linarith

private lemma motivicPlaneIntegral_eq_renormHypergeomIntegral_pair (k : ℕ) :
    (∀ ⦃ε n : ℤ⦄, (ε = 0 ∨ ε = 1) → (k : ℤ) ≤ 2 * n + 1 - ε →
      motivicPlaneIntegral ε k n = renormHypergeomIntegral ε k n) ∧
    (∀ ⦃ε n : ℤ⦄, (ε = 0 ∨ ε = 1) → ((k + 1 : ℕ) : ℤ) ≤ 2 * n + 1 - ε →
      motivicPlaneIntegral ε (k + 1 : ℕ) n = renormHypergeomIntegral ε (k + 1 : ℕ) n) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro ε n hε hmn
      rcases hε with rfl | rfl
      · exact motivicPlaneIntegral_zero_zero_eq (by omega)
      · exact motivicPlaneIntegral_one_zero_eq (by omega)
    · intro ε n hε hmn
      simp only [Nat.zero_add, Nat.cast_one] at hmn ⊢
      exact motivicPlaneIntegral_one_eq_renormHypergeomIntegral hε (by omega)
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    let m' : ℤ := (k : ℤ) + 1
    have hm'1 : 1 ≤ m' := by omega
    have hm'R : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'1
    have hcast : ((k + 1 + 1 : ℕ) : ℤ) = m' + 1 := by omega
    have hcast_prev : ((k + 1 : ℕ) : ℤ) = m' := by omega
    have hcast_prev2 : m' - 1 = (k : ℤ) := by omega
    have hzero_case : ∀ ⦃n : ℤ⦄, m' + 1 ≤ 2 * n + 1 →
        motivicPlaneIntegral 0 (m' + 1) n = renormHypergeomIntegral 0 (m' + 1) n := by
      intro n hmn
      have hn0 : 0 ≤ n := by omega
      have hmn' : m' ≤ 2 * n := by omega
      have hI := motivicPlaneIntegral_pole_reduction_second hm'1 hn0
      have hJ := renormHypergeomIntegral_pole_reduction_second hm'1 hmn'
      have e1 : motivicPlaneIntegral 0 m' n = renormHypergeomIntegral 0 m' n := by
        rw [← hcast_prev]
        exact ih.2 (Or.inl rfl) (by omega)
      have e2 : motivicPlaneIntegral 0 (m' - 1) n = renormHypergeomIntegral 0 (m' - 1) n := by
        rw [hcast_prev2]
        exact ih.1 (Or.inl rfl) (by omega)
      have e3 : motivicPlaneIntegral 1 m' (n + 1) = renormHypergeomIntegral 1 m' (n + 1) := by
        rw [← hcast_prev]
        exact ih.2 (Or.inr rfl) (by omega)
      rw [e1, e2, e3] at hI
      exact mul_left_cancel₀ (by linarith : (2 * (m' : ℝ) + 1) ≠ 0) (hI.trans hJ.symm)
    intro ε n hε hmn
    rw [hcast] at hmn ⊢
    rcases hε with rfl | rfl
    · exact hzero_case (by omega)
    · have hn0 : 0 ≤ n := by omega
      have hmn1 : m' + 1 ≤ 2 * n := by omega
      have hI := motivicPlaneIntegral_pole_reduction_first (m := m' + 1) (n := n)
        (by omega) hn0
      have hJ := renormHypergeomIntegral_pole_reduction_first (m := m' + 1) (n := n)
        (by omega) hmn1
      simp only [add_sub_cancel_right] at hI hJ
      have e0 : motivicPlaneIntegral 0 (m' + 1) n = renormHypergeomIntegral 0 (m' + 1) n :=
        hzero_case (by omega)
      have e1 : motivicPlaneIntegral 1 m' n = renormHypergeomIntegral 1 m' n := by
        rw [← hcast_prev]
        exact ih.2 (Or.inr rfl) (by omega)
      rw [e0, e1] at hI
      have hne : (2 * ((m' + 1 : ℤ) : ℝ)) ≠ 0 := by push_cast; linarith
      exact mul_left_cancel₀ hne (by linarith)

/-- For $\varepsilon \in \{0, 1\}$ and integers $m, n$ with $0 \le m \le 2n + 1 - \varepsilon$,
the special-plane motivic period integral $I_\varepsilon(m, n)$ equals the renormalized
hypergeometric period integral $\widehat{J}_\varepsilon(m, n)$. -/
theorem motivicPlaneIntegral_eq_renormHypergeomIntegral {ε m n : ℤ}
    (hε : ε = 0 ∨ ε = 1) (hm : 0 ≤ m) (hmn : m ≤ 2 * n + 1 - ε) :
    motivicPlaneIntegral ε m n = renormHypergeomIntegral ε m n := by
  lift m to ℕ using hm with k
  exact (motivicPlaneIntegral_eq_renormHypergeomIntegral_pair k).1 hε hmn

/-- For $\varepsilon \in \{0, 1\}$ and integers $m, n$ with $0 \le m \le 2n + 1 - \varepsilon$,
the reparametrized motivic period integral at $s = 0$ satisfies
$I_\varepsilon(0, m, n) = A_\varepsilon(m, n) J(n - m + 1 - \varepsilon, m, n)$. -/
theorem motivicIntegral_zero_eq_gammaFactor_mul_hypergeomIntegral {ε m n : ℤ}
    (hε : ε = 0 ∨ ε = 1) (hm : 0 ≤ m) (hmn : m ≤ 2 * n + 1 - ε) :
    motivicIntegral ε 0 m n = gammaFactor ε m n * hypergeomIntegral (n - m + 1 - ε) m n := by
  simpa only [motivicPlaneIntegral_def, renormHypergeomIntegral_def, hypergeomPlaneIntegral_def]
    using motivicPlaneIntegral_eq_renormHypergeomIntegral hε hm hmn

/-! ### Explicit motivic-hypergeometric integral identities and diagonal specializations -/

/-- Odd-pole identity between motivic and hypergeometric period integrals: for integers $m, n$ with
$0 \le m \le 2n$,
$$\iint_\Delta \frac{f^n h^m}{g^{2m + 1}}\,dx\,dy
  = 2^{-2n - 3} \frac{\Gamma(n + 1/2)^2}{\Gamma(2n - m + 1/2)\,\Gamma(m + 1/2)}
    \iint_{[0, 1]^2}
      \frac{x^{m - 1/2} y^m (1 - x)^n (1 - y)^{n - 1/2}}{(1 - x y)^{m + 1}}\,dx\,dy.$$ -/
theorem motivic_eq_hypergeom_odd_pole {m n : ℤ} (hm : 0 ≤ m) (hmn : m ≤ 2 * n) :
    (∫ p in motivicSimplex, motivicF p ^ n * motivicH p ^ m / motivicG p ^ (2 * m + 1)) =
      (2 : ℝ) ^ (-2 * n - 3) *
        (Real.Gamma ((n : ℝ) + 1 / 2) ^ 2 /
          (Real.Gamma (2 * (n : ℝ) - m + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2))) *
        ∫ q in unitSquare,
          q.1 ^ ((m : ℝ) - 1 / 2) * q.2 ^ m * (1 - q.1) ^ n *
            (1 - q.2) ^ ((n : ℝ) - 1 / 2) / (1 - q.1 * q.2) ^ (m + 1) := by
  have h := motivicIntegral_zero_eq_gammaFactor_mul_hypergeomIntegral
    (ε := 1) (m := m) (n := n) (Or.inr rfl) hm (by omega)
  rw [motivicIntegral_eq_zpow_mul_integral, zpow_zero, one_mul, zero_add, mul_zero, zero_add,
    gammaFactor_def, hypergeomIntegral_eq_rpow_integral] at h
  simp only [Int.cast_one] at h
  rw [show (n : ℝ) + 3 / 2 - 1 = (n : ℝ) + 1 / 2 by ring,
    ← sq (Real.Gamma ((n : ℝ) + 1 / 2)),
    show 2 * (n : ℝ) - (m : ℝ) + 3 / 2 - 1 = 2 * (n : ℝ) - (m : ℝ) + 1 / 2 by ring,
    show n - (n - m + 1 - 1) + 1 = m + 1 by ring] at h
  exact h

/-- Even-pole identity between motivic and hypergeometric period integrals: for integers $m, n$ with
$0 \le m \le 2n + 1$,
$$\iint_\Delta \frac{f^n h^m}{g^{2m}}\,dx\,dy
  = 2^{-2n - 3} \frac{\Gamma(n + 1/2)\,\Gamma(n + 3/2)}{\Gamma(2n - m + 3/2)\,\Gamma(m + 1/2)}
    \iint_{[0, 1]^2}
      \frac{x^{m - 1/2} y^m (1 - x)^n (1 - y)^{n - 1/2}}{(1 - x y)^m}\,dx\,dy.$$ -/
theorem motivic_eq_hypergeom_even_pole {m n : ℤ} (hm : 0 ≤ m) (hmn : m ≤ 2 * n + 1) :
    (∫ p in motivicSimplex, motivicF p ^ n * motivicH p ^ m / motivicG p ^ (2 * m)) =
      (2 : ℝ) ^ (-2 * n - 3) *
        (Real.Gamma ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 3 / 2) /
          (Real.Gamma (2 * (n : ℝ) - m + 3 / 2) * Real.Gamma ((m : ℝ) + 1 / 2))) *
        ∫ q in unitSquare,
          q.1 ^ ((m : ℝ) - 1 / 2) * q.2 ^ m * (1 - q.1) ^ n *
            (1 - q.2) ^ ((n : ℝ) - 1 / 2) / (1 - q.1 * q.2) ^ m := by
  have h := motivicIntegral_zero_eq_gammaFactor_mul_hypergeomIntegral
    (ε := 0) (m := m) (n := n) (Or.inl rfl) hm (by omega)
  rw [motivicIntegral_eq_zpow_mul_integral, zpow_zero, one_mul, zero_add, mul_zero, zero_add,
    add_zero, gammaFactor_def, hypergeomIntegral_eq_rpow_integral] at h
  simp only [Int.cast_zero, sub_zero] at h
  rw [show n - (n - m + 1) + 1 = m by ring] at h
  exact h

/-- Diagonal $n = m$ odd-pole specialization: for every integer $m \ge 0$,
$$\iint_\Delta \frac{h^m f^m}{g^{2m + 1}}\,dx\,dy
  = 2^{-2m - 3} \iint_{[0, 1]^2}
      \frac{x^{m - 1/2} y^m (1 - x)^m (1 - y)^{m - 1/2}}{(1 - x y)^{m + 1}}\,dx\,dy.$$ -/
theorem motivic_eq_hypergeom_diag_odd_pole {m : ℤ} (hm : 0 ≤ m) :
    (∫ p in motivicSimplex, motivicH p ^ m * motivicF p ^ m / motivicG p ^ (2 * m + 1)) =
      (2 : ℝ) ^ (-2 * m - 3) *
        ∫ q in unitSquare,
          q.1 ^ ((m : ℝ) - 1 / 2) * q.2 ^ m * (1 - q.1) ^ m *
            (1 - q.2) ^ ((m : ℝ) - 1 / 2) / (1 - q.1 * q.2) ^ (m + 1) := by
  have h := motivicIntegral_zero_eq_gammaFactor_mul_hypergeomIntegral
    (ε := 1) (m := m) (n := m) (Or.inr rfl) hm (by omega)
  rw [motivicIntegral_eq_zpow_mul_integral, zpow_zero, one_mul, zero_add, mul_zero, zero_add,
    gammaFactor_self, hypergeomIntegral_eq_rpow_integral,
    show m - (m - m + 1 - 1) + 1 = m + 1 by ring] at h
  simpa only [mul_comm (motivicH _ ^ m) (motivicF _ ^ m)] using h

/-- Diagonal $n = m$ even-pole specialization: for every integer $m \ge 0$,
$$\iint_\Delta \frac{h^m f^m}{g^{2m}}\,dx\,dy
  = 2^{-2m - 3} \iint_{[0, 1]^2}
      \frac{x^{m - 1/2} y^m (1 - x)^m (1 - y)^{m - 1/2}}{(1 - x y)^m}\,dx\,dy.$$ -/
theorem motivic_eq_hypergeom_diag_even_pole {m : ℤ} (hm : 0 ≤ m) :
    (∫ p in motivicSimplex, motivicH p ^ m * motivicF p ^ m / motivicG p ^ (2 * m)) =
      (2 : ℝ) ^ (-2 * m - 3) *
        ∫ q in unitSquare,
          q.1 ^ ((m : ℝ) - 1 / 2) * q.2 ^ m * (1 - q.1) ^ m *
            (1 - q.2) ^ ((m : ℝ) - 1 / 2) / (1 - q.1 * q.2) ^ m := by
  have h := motivicIntegral_zero_eq_gammaFactor_mul_hypergeomIntegral
    (ε := 0) (m := m) (n := m) (Or.inl rfl) hm (by omega)
  rw [motivicIntegral_eq_zpow_mul_integral, zpow_zero, one_mul, zero_add, mul_zero, zero_add,
    add_zero, gammaFactor_self, hypergeomIntegral_eq_rpow_integral,
    show m - (m - m + 1 - 0) + 1 = m by ring] at h
  simpa only [mul_comm (motivicH _ ^ m) (motivicF _ ^ m)] using h

/-! ### Explicit evaluations as rational linear forms in `1` and Catalan's constant -/

/-- Explicit evaluation $I_1(0, 1) = \frac{G - 5/6}{8}$, where $G$ is Catalan's constant. -/
theorem motivicPlaneIntegral_one_zero_one :
    motivicPlaneIntegral 1 0 1 =
      ((∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)) - 5 / 6) / 8 := by
  have h := motivicPlaneIntegral_one_zero_recurrence 0
  simp only [Nat.cast_zero, mul_zero, zero_add, Nat.factorial, Nat.cast_one,
    show ((6 : ℕ) : ℝ) = 6 by norm_num] at h
  rw [motivicPlaneIntegral_one_zero_zero] at h
  linarith

/-- Explicit evaluation $\widehat{J}_1(0, 1) = \frac{G - 5/6}{8}$, where $G$ is Catalan's
constant. -/
theorem renormHypergeomIntegral_one_zero_one :
    renormHypergeomIntegral 1 0 1 =
      ((∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)) - 5 / 6) / 8 := by
  rw [← motivicPlaneIntegral_one_zero_eq zero_le_one, motivicPlaneIntegral_one_zero_one]

private lemma beta_two_two : ProbabilityTheory.beta 2 2 = 1 / 6 := by
  rw [ProbabilityTheory.beta, show (2 : ℝ) + 2 = ((3 : ℕ) : ℝ) + 1 by norm_num,
    show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

private lemma beta_four_four : ProbabilityTheory.beta 4 4 = 1 / 140 := by
  rw [ProbabilityTheory.beta, show (4 : ℝ) + 4 = ((7 : ℕ) : ℝ) + 1 by norm_num,
    show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

/-- Explicit evaluation $I_0(1, 0) = G - \frac{1}{2}$, where $G$ is Catalan's constant. -/
theorem motivicPlaneIntegral_zero_one_zero :
    motivicPlaneIntegral 0 1 0 =
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)) - 1 / 2 := by
  have h := motivicPlaneIntegral_zero_one_eq (le_rfl : (0 : ℤ) ≤ 0)
  have h00 := motivicPlaneIntegral_zero_zero_eq_factorial 0
  simp only [Nat.cast_zero, Int.cast_zero, mul_zero, zero_add, Nat.factorial, Nat.cast_one,
    show ((2 : ℕ) : ℝ) = 2 by norm_num] at h h00
  rw [h, h00, motivicPlaneIntegral_one_zero_one, beta_two_two]
  ring

/-- Explicit evaluation $\widehat{J}_0(1, 0) = G - \frac{1}{2}$, where $G$ is Catalan's
constant. -/
theorem renormHypergeomIntegral_zero_one_zero :
    renormHypergeomIntegral 0 1 0 =
      (∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)) - 1 / 2 := by
  rw [← motivicPlaneIntegral_one_eq_renormHypergeomIntegral (Or.inl rfl) le_rfl,
    motivicPlaneIntegral_zero_one_zero]

/-- Explicit evaluation $I_0(1, 1) = \frac{3}{8} G - \frac{49}{144}$, where $G$ is Catalan's
constant. -/
theorem motivicPlaneIntegral_zero_one_one :
    motivicPlaneIntegral 0 1 1 =
      3 / 8 * (∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)) - 49 / 144 := by
  have hrec := motivicPlaneIntegral_one_zero_recurrence 1
  have h01 := motivicPlaneIntegral_zero_one_eq zero_le_one
  have h00 := motivicPlaneIntegral_zero_zero_eq_factorial 1
  norm_num [Nat.factorial] at hrec h01 h00
  rw [motivicPlaneIntegral_one_zero_one] at hrec
  rw [h00, beta_four_four] at h01
  linarith

/-- Explicit evaluation $I_1(1, 1) = \frac{13}{32} - \frac{7}{16} G$, confirming that the
first diagonal motivic integral $\iint_\Delta h f / g^3\,dx\,dy$ is a non-degenerate rational
linear form in $1$ and Catalan's constant $G$. -/
theorem motivicPlaneIntegral_one_one_one :
    motivicPlaneIntegral 1 1 1 =
      13 / 32 - 7 / 16 * (∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)) := by
  have hred := motivicPlaneIntegral_pole_reduction_first (m := 1) (n := 1) le_rfl zero_le_one
  norm_num at hred
  rw [motivicPlaneIntegral_zero_one_one, motivicPlaneIntegral_one_zero_one] at hred
  linarith

/-- Explicit evaluation $\widehat{J}_1(1, 1) = \frac{13}{32} - \frac{7}{16} G$, matching the
motivic period integral $I_1(1, 1)$ at $(m, n) = (1, 1)$. -/
theorem renormHypergeomIntegral_one_one_one :
    renormHypergeomIntegral 1 1 1 =
      13 / 32 - 7 / 16 * (∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)) := by
  rw [← motivicPlaneIntegral_one_eq_renormHypergeomIntegral (Or.inr rfl) le_rfl,
    motivicPlaneIntegral_one_one_one]

end Papers.arxiv_2609_26308
