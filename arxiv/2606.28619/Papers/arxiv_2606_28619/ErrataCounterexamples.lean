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

public import Papers.arxiv_2606_28619.JacobiIntegralExample
public import Papers.arxiv_2606_28619.SpecialCases
public import Papers.arxiv_2606_28619.WronskianIntegral

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Compiled Source Discrepancies in `arXiv:2606.28619v1`

Formal counterexamples on genuine carriers disproving the formula discrepancies identified in
`jac_par.tex` (`arXiv:2606.28619v1`), as recorded in
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2606_28619.erratum_special_case_one_one_log_counterexample`: disproves the
  special-case formula on line 232 at $n = 0, a = b = 1, x = 1/2$.
- `Papers.arxiv_2606_28619.erratum_schrodinger_potential_sign_counterexample`: disproves the
  potential formula on line 280 at $a = b = 0, \mu = 1, x = 1/2$.
- `Papers.arxiv_2606_28619.erratum_dux_sign_counterexample`: disproves the spatial derivative
  formula `dux` on line 310 at $a = b = 0, \mu = 1, x = 0$.
- `Papers.arxiv_2606_28619.erratum_example_integrand_sign_counterexample`: disproves the
  worked-example integrand sign on line 324 at $t = 0$.
- `Papers.arxiv_2606_28619.erratum_example_wronskian_intermediate_sign_counterexample`: disproves
  the outer minus sign in `\label{wronskian1}` (lines 330–333) at $x = 1/2$.
- `Papers.arxiv_2606_28619.erratum_alt_rep_non_integer_order_counterexample`: disproves the
  alternative representation `\label{jachyp2}` (line 358) at non-integer order $\mu = 1/2$
  ($a = 0, b = 1/2, x = 0$).
- `Papers.arxiv_2606_28619.erratum_chebyshevT_denom_counterexample` and
  `Papers.arxiv_2606_28619.erratum_chebyshevU_denom_counterexample`: disprove the Chebyshev
  order-derivative formulas on lines 392 and 405 at $n = 1, x = 0$.

## Source correspondence

- `jac_par.tex` (`arXiv:2606.28619v1`):
  - Section 2, line 232 (`n = 0, a = b = 1` logarithm argument).
  - Section 3, line 280 (Schrödinger potential $V(x,\mu)$), line 310 (`dux`), line 324
    (`(t^2 - 1)` sign in worked example), and lines 330–333.
  - Section 4, line 358, lines 392 and 405 (Chebyshev first- and second-kind
    order derivatives).
-/

public section

namespace Papers.arxiv_2606_28619

open scoped Nat
open Finset Real Polynomial Hypergeometric

/-- Counterexample to line 232 of `jac_par.tex`: at $n = 0, a = b = 1, x = 1/2$, the true order
derivative equals $5/6 + \log(3/4)$, whereas the paper's expression with $\log((1-x)/2)$ evaluates
to $5/6 + \log(1/4)$. -/
theorem erratum_special_case_one_one_log_counterexample :
    jacobiOrderDeriv 1 1 0 (1 / 2) ≠
      (1 + 3 * (1 / 2)) / (2 * (1 / 2 + 1)) + Real.log ((1 - 1 / 2) / 2) := by
  rw [jacobiOrderDeriv_zero_one_one (by norm_num)]
  intro h
  have hlog : Real.log ((1 + (1 / 2 : ℝ)) / 2) = Real.log ((1 - (1 / 2 : ℝ)) / 2) := by linarith
  have hlt : Real.log ((1 - (1 / 2 : ℝ)) / 2) < Real.log ((1 + (1 / 2 : ℝ)) / 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- Counterexample to line 280 of `jac_par.tex`: writing $V_{\mathrm{paper}}(x,\mu)$ with
`- 2*μ*(1+a+b) - 2*μ^2` in the numerator over `4*(x-1)` violates both $u_{xx} + V u = 0$ and
$\partial_\mu V = (1+a+b+2\mu)/(1-x^2)$ at $a = b = 0, \mu = 1, x = 1/2$. -/
theorem erratum_schrodinger_potential_sign_counterexample :
    let Vpaper : ℝ → ℝ → ℝ := fun μ x ↦
      (1 - (0 : ℝ) ^ 2) / (4 * (x - 1) ^ 2) + (1 - (0 : ℝ) ^ 2) / (4 * (1 + x) ^ 2) -
        ((1 + 0) * (1 + 0) - 2 * μ * (1 + 0 + 0) - 2 * μ ^ 2) / (4 * (x - 1)) +
        ((0 + 1) * (0 + 1) + 2 * μ * (1 + 0 + 0) + 2 * μ ^ 2) / (4 * (x + 1))
    Vpaper 1 (1 / 2) ≠ jacobiSchrodingerPotential 0 0 1 (1 / 2) := by
  dsimp only
  rw [jacobiSchrodingerPotential_def]
  norm_num

/-- Counterexample to line 310 (`dux`) of `jac_par.tex`: replacing `(1 - x^2)` by `(x^2 - 1)` in
the first bracket gives $-1$ instead of $+1$ for $\partial_x u(0, 1)$ at $a = b = 0$. -/
theorem erratum_dux_sign_counterexample :
    (1 / 2 : ℝ) * (1 - 0) ^ (((0 : ℝ) - 1) / 2) * (1 + 0) ^ (((0 : ℝ) - 1) / 2) *
        ((1 + 0 + 0 + 1) * ((0 : ℝ) ^ 2 - 1) * jacobiOrderExt 1 1 0 0 -
          (0 - 0 + (2 + 0 + 0) * 0) * jacobiOrderExt 0 0 1 0) ≠
      deriv (fun t ↦ jacobiSchrodingerSol 0 0 1 t) 0 := by
  rw [(deriv_jacobiSchrodingerSol_x 0 0 1 (fun m hm ↦ by linarith) (by norm_num))]
  have h0 : jacobiOrderExt 1 1 0 0 = 1 := by
    have h := jacobiOrderExt_natCast_eq_jacobiPoly (a := 1) (b := 1) (n := 0)
      (fun m hm ↦ by linarith) 0
    simpa [Polynomial.jacobiPoly_zero] using h
  norm_num [h0]

/-- Counterexample to line 324 of `jac_par.tex`: at $t = 0$, the integrand with $(t^2 - 1)$
evaluates to $-63/16$, whereas the right-hand side evaluates to $+63/16$. -/
theorem erratum_example_integrand_sign_counterexample :
    7 * ((0 : ℝ) ^ 2 - 1) * ((Polynomial.jacobiPoly ℝ 1 1 2).eval 0) ^ 2 ≠
      (63 - 693 * (0 : ℝ) ^ 2 + 2205 * 0 ^ 4 - 1575 * 0 ^ 6) / 16 := by
  have h := example_integrand_eq 0
  linarith [show 7 * (1 - (0 : ℝ) ^ 2) * ((Polynomial.jacobiPoly ℝ 1 1 2).eval 0) ^ 2 = 63 / 16 by
    linarith]

/-- Counterexample to `\label{wronskian1}` (lines 330–333 of `jac_par.tex`): applying the outer
minus sign to the second bracket `P_1^{(2,2)}(x) [-P_2^{(1,1)}(x) + 5 \partial_\mu P^{(1,1)}(x)]`
disagrees with `W_{\partial_\mu u, u}(x, 2)` at $x = 1/2$. -/
theorem erratum_example_wronskian_intermediate_sign_counterexample :
    (1 / 2 : ℝ) * ((1 / 2) ^ 2 - 1) ^ 2 *
        (-(5 * (Polynomial.jacobiPoly ℝ 1 1 2).eval (1 / 2) * jacobiOrderDeriv 2 2 1 (1 / 2) +
          (Polynomial.jacobiPoly ℝ 2 2 1).eval (1 / 2) *
            (-(Polynomial.jacobiPoly ℝ 1 1 2).eval (1 / 2) +
              5 * jacobiOrderDeriv 1 1 2 (1 / 2)))) ≠
      paramWronskian (fun t ν ↦ jacobiSchrodingerSol 1 1 ν t) (1 / 2) 2 := by
  rw [example_wronskian_intermediate_eq (by norm_num)]
  have hP1 : (Polynomial.jacobiPoly ℝ 2 2 1).eval (1 / 2 : ℝ) = 3 / 2 := by
    rw [Polynomial.jacobiPoly_one]; simp; norm_num
  have hP2 : (Polynomial.jacobiPoly ℝ 1 1 2).eval (1 / 2 : ℝ) = 3 / 16 := by
    rw [Polynomial.jacobiPoly_def]
    simp only [Finset.sum_range_succ, range_zero, sum_empty, zero_add,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    have hc0 : Ring.choose ((1 : ℝ) + (2 : ℕ)) 0 = 1 := Ring.choose_zero_right _
    have hc1 : Ring.choose ((1 : ℝ) + (2 : ℕ)) 1 = 3 := by rw [Ring.choose_one_right]; norm_num
    have hc2 : Ring.choose ((1 : ℝ) + (2 : ℕ)) 2 = 3 := by
      rw [show (1 : ℝ) + (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]; norm_num
    rw [hc0, hc1, hc2]; norm_num
  rw [hP1, hP2, jacobiOrderDeriv_one_one_two (by norm_num)]
  have hlog_neg : Real.log ((1 + (1 / 2 : ℝ)) / 2) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  intro h
  nlinarith

/-- Counterexample to `\label{jachyp2}` (line 358 of `jac_par.tex`): at non-integer order
$\mu = 1/2$ with $a = 0, b = 1/2 \notin \mathbb{Z}, x = 0$, the alternative representation
`jacobiOrderExtAlt` evaluates to $0$ (due to the pole of $\Gamma(-\mu - b)$ at $-1$), whereas
`jacobiOrderExt 0 (1/2) (1/2) 0 > 0`. -/
theorem erratum_alt_rep_non_integer_order_counterexample :
    jacobiOrderExtAlt 0 (1 / 2) (1 / 2) 0 ≠ jacobiOrderExt 0 (1 / 2) (1 / 2) 0 := by
  rw [jacobiOrderExtAlt_def, jacobiOrderExt_def]
  have hGm1 : Real.Gamma (-(1 / 2 : ℝ) - 1 / 2) = 0 := by
    have h := Real.Gamma_add_one (by norm_num : (-1 : ℝ) ≠ 0)
    norm_num at h ⊢
    linarith
  rw [hGm1, mul_zero, div_zero, zero_mul]
  have hgam_pos : 0 < Real.Gamma ((0 : ℝ) + 1 / 2 + 1) /
      (Real.Gamma ((1 / 2 : ℝ) + 1) * Real.Gamma ((0 : ℝ) + 1)) := by
    rw [show (0 : ℝ) + 1 / 2 + 1 = (1 / 2 : ℝ) + 1 by ring,
      show (0 : ℝ) + 1 = 1 by norm_num, Real.Gamma_one, mul_one,
      div_self (Real.Gamma_pos_of_pos (by norm_num)).ne']
    exact zero_lt_one
  have hz : ‖(1 - (0 : ℝ)) / 2‖ < 1 := by norm_num
  have hsum_raw := (hasSum_ordinaryHypergeometric (-(1 / 2 : ℝ)) ((0 : ℝ) + 1 / 2 + 1 / 2 + 1)
    ((0 : ℝ) + 1) hz).summable
  have hsum : Summable (fun k : ℕ ↦
      ((k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (-(1 / 2 : ℝ)) *
        (ascPochhammer ℝ k).eval ((0 : ℝ) + 1 / 2 + 1 / 2 + 1) *
        ((ascPochhammer ℝ k).eval ((0 : ℝ) + 1))⁻¹) • ((1 - (0 : ℝ)) / 2) ^ k) := by
    simpa only [ordinaryHypergeometricCoefficient, smul_eq_mul] using hsum_raw
  have hhead : ∑ k ∈ range 3,
      ((k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (-(1 / 2 : ℝ)) *
        (ascPochhammer ℝ k).eval ((0 : ℝ) + 1 / 2 + 1 / 2 + 1) *
        ((ascPochhammer ℝ k).eval ((0 : ℝ) + 1))⁻¹) • ((1 - (0 : ℝ)) / 2) ^ k = 13 / 32 := by
    simp [Finset.sum_range_succ, ascPochhammer_succ_eval, ascPochhammer_one]
    norm_num
  have htail_ge : -(1 / 8 : ℝ) ≤ ∑' m : ℕ,
      (((m + 3)! : ℝ)⁻¹ * (ascPochhammer ℝ (m + 3)).eval (-(1 / 2 : ℝ)) *
        (ascPochhammer ℝ (m + 3)).eval ((0 : ℝ) + 1 / 2 + 1 / 2 + 1) *
        ((ascPochhammer ℝ (m + 3)).eval ((0 : ℝ) + 1))⁻¹) • ((1 - (0 : ℝ)) / 2) ^ (m + 3) := by
    have hgeom : HasSum (fun m : ℕ ↦ -(1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 3)) (-(1 / 8 : ℝ)) := by
      have hg := (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left
        (-(1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 3)
      have hg' : HasSum (fun m : ℕ ↦ -(1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 3))
          (-(1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 3 * (1 - 1 / 2)⁻¹) :=
        hg.congr_fun fun m ↦ by rw [pow_add]; ring
      convert hg' using 1
      norm_num
    rw [← hgeom.tsum_eq]
    refine hgeom.summable.tsum_le_tsum (fun m ↦ ?_)
      ((hasSum_nat_add_iff' 3).mpr hsum.hasSum).summable
    rw [smul_eq_mul,
      show (0 : ℝ) + 1 / 2 + 1 / 2 + 1 = 2 by norm_num,
      show (0 : ℝ) + 1 = 1 by norm_num,
      show (1 - (0 : ℝ)) / 2 = 1 / 2 by norm_num, ascPochhammer_eval_one]
    have hsplit_all : ∀ k : ℕ, (ascPochhammer ℝ (k + 1)).eval (-(1 / 2 : ℝ)) =
        (-(1 / 2 : ℝ)) * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ n ih =>
        rw [ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval]
        push_cast; ring
    have hsplit : (ascPochhammer ℝ (m + 3)).eval (-(1 / 2 : ℝ)) =
        (-(1 / 2 : ℝ)) * (ascPochhammer ℝ (m + 2)).eval (1 / 2 : ℝ) :=
      hsplit_all (m + 2)
    have h2 : (ascPochhammer ℝ (m + 3)).eval (2 : ℝ) = ((m + 4)! : ℝ) := by
      have hmul : ∀ n : ℕ, (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1)! : ℝ) := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]
          push_cast; ring
      exact hmul (m + 3)
    have hle_fac : (ascPochhammer ℝ (m + 2)).eval (1 / 2 : ℝ) * ((m + 4)! : ℝ) ≤
        (((m + 3)! : ℝ)) * (((m + 3)! : ℝ)) := by
      have h1 : (ascPochhammer ℝ (m + 2)).eval (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * ((m + 2)! : ℝ) := by
        have hhalf : ∀ n : ℕ, (ascPochhammer ℝ (n + 1)).eval (1 / 2 : ℝ) ≤
            (1 / 2 : ℝ) * (((n + 1)! : ℝ)) := by
          intro n
          induction n with
          | zero => simp
          | succ k ih =>
            rw [ascPochhammer_succ_eval, Nat.factorial_succ]
            push_cast
            have hpos := (ascPochhammer_pos (S := ℝ) (k + 1) (1 / 2) (by norm_num)).le
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
        exact hhalf (m + 1)
      have hm4 : ((m + 4)! : ℝ) = ((m + 3)! : ℝ) * ((m : ℝ) + 4) := by
        rw [show m + 4 = (m + 3) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hm3 : ((m + 3)! : ℝ) = ((m + 2)! : ℝ) * ((m : ℝ) + 3) := by
        rw [show m + 3 = (m + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      rw [hm4, hm3]
      have hfac2_pos : (0 : ℝ) < ((m + 2)! : ℝ) := Nat.cast_pos.mpr (m + 2).factorial_pos
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hprod_nn : 0 ≤ ((m + 2)! : ℝ) * ((m : ℝ) + 3) * ((m : ℝ) + 4) := by positivity
      have hle1 : (ascPochhammer ℝ (m + 2)).eval (1 / 2 : ℝ) *
            (((m + 2)! : ℝ) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) ≤
          ((1 / 2 : ℝ) * ((m + 2)! : ℝ)) * (((m + 2)! : ℝ) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) :=
        mul_le_mul_of_nonneg_right h1 hprod_nn
      have hstep : (1 / 2 : ℝ) * ((m : ℝ) + 4) ≤ (m : ℝ) + 3 := by linarith
      have hle2 : ((1 / 2 : ℝ) * ((m + 2)! : ℝ)) *
            (((m + 2)! : ℝ) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) ≤
          (((m + 2)! : ℝ) * ((m : ℝ) + 3)) * (((m + 2)! : ℝ) * ((m : ℝ) + 3)) := by
        calc ((1 / 2 : ℝ) * ((m + 2)! : ℝ)) *
              (((m + 2)! : ℝ) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
            = (((m + 2)! : ℝ) * ((m + 2)! : ℝ) * ((m : ℝ) + 3)) *
                ((1 / 2 : ℝ) * ((m : ℝ) + 4)) := by ring
          _ ≤ (((m + 2)! : ℝ) * ((m + 2)! : ℝ) * ((m : ℝ) + 3)) * ((m : ℝ) + 3) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (((m + 2)! : ℝ) * ((m : ℝ) + 3)) * (((m + 2)! : ℝ) * ((m : ℝ) + 3)) := by ring
      exact hle1.trans hle2
    have hfac3_pos : (0 : ℝ) < (((m + 3)! : ℝ)) := Nat.cast_pos.mpr (m + 3).factorial_pos
    rw [hsplit, h2]
    have hratio : (ascPochhammer ℝ (m + 2)).eval (1 / 2 : ℝ) * ((m + 4)! : ℝ) /
        ((((m + 3)! : ℝ)) * (((m + 3)! : ℝ))) ≤ 1 :=
      (div_le_one (mul_pos hfac3_pos hfac3_pos)).mpr hle_fac
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 3) := by positivity
    have hrew : (((m + 3)! : ℝ))⁻¹ *
        (-(1 / 2 : ℝ) * (ascPochhammer ℝ (m + 2)).eval (1 / 2 : ℝ)) * ((m + 4)! : ℝ) *
        (((m + 3)! : ℝ))⁻¹ * (1 / 2 : ℝ) ^ (m + 3) =
      -(1 / 2 : ℝ) * ((ascPochhammer ℝ (m + 2)).eval (1 / 2 : ℝ) * ((m + 4)! : ℝ) /
        ((((m + 3)! : ℝ)) * (((m + 3)! : ℝ)))) * (1 / 2 : ℝ) ^ (m + 3) := by
      field_simp [hfac3_pos.ne']
    rw [hrew]
    nlinarith
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [← hsum.sum_add_tsum_nat_add 3, hhead]
  have hrhs_pos : 0 < Real.Gamma ((0 : ℝ) + 1 / 2 + 1) /
      (Real.Gamma ((1 / 2 : ℝ) + 1) * Real.Gamma ((0 : ℝ) + 1)) *
      (13 / 32 + ∑' k : ℕ,
        (((k + 3)! : ℝ)⁻¹ * (ascPochhammer ℝ (k + 3)).eval (-(1 / 2 : ℝ)) *
          (ascPochhammer ℝ (k + 3)).eval ((0 : ℝ) + 1 / 2 + 1 / 2 + 1) *
          ((ascPochhammer ℝ (k + 3)).eval ((0 : ℝ) + 1))⁻¹) •
        ((1 - (0 : ℝ)) / 2) ^ (k + 3)) :=
    mul_pos hgam_pos (by linarith)
  exact hrhs_pos.ne

private lemma generalized_3F2_le_geom {a : Fin 3 → ℝ} {b : Fin 2 → ℝ} {C r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcoeff : ∀ m : ℕ, 0 ≤ generalizedCoeff a b (1 / 2) m ∧
      generalizedCoeff a b (1 / 2) m ≤ C * r ^ m) :
    generalized a b (1 / 2) ≤ C / (1 - r) := by
  rw [generalized_def]
  have hgeom := (hasSum_geometric_of_abs_lt_one
    (by rw [abs_of_nonneg hr0]; exact hr1 : |r| < 1)).mul_left C
  have hsum : Summable (generalizedCoeff a b (1 / 2)) :=
    Summable.of_nonneg_of_le (fun m ↦ (hcoeff m).1) (fun m ↦ (hcoeff m).2) hgeom.summable
  have hle : ∑' m : ℕ, generalizedCoeff a b (1 / 2) m ≤ ∑' m : ℕ, C * r ^ m :=
    hsum.tsum_le_tsum (fun m ↦ (hcoeff m).2) hgeom.summable
  rw [hgeom.tsum_eq, div_eq_mul_inv] at hle
  exact hle

private lemma factorial_le_ascPochhammer {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    (m ! : ℝ) ≤ (ascPochhammer ℝ m).eval x := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, ascPochhammer_succ_eval]
    push_cast
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hfac_nn : 0 ≤ (k ! : ℝ) := Nat.cast_nonneg _
    have h1 : (k : ℝ) + 1 ≤ x + (k : ℝ) := by linarith
    calc ((k : ℝ) + 1) * (k ! : ℝ)
        ≤ (x + (k : ℝ)) * (k ! : ℝ) := mul_le_mul_of_nonneg_right h1 hfac_nn
      _ ≤ (x + (k : ℝ)) * (ascPochhammer ℝ k).eval x :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (ascPochhammer ℝ k).eval x * (x + (k : ℝ)) := mul_comm _ _

private lemma digamma_one_half_eq' :
    Real.digamma (1 / 2) = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
  apply Complex.ofReal_injective
  rw [← Complex.digamma_ofReal]
  push_cast
  rw [Complex.digamma_one_half, Complex.ofReal_log (by norm_num)]
  push_cast
  rfl

/-- Counterexample to line 392 of `jac_par.tex`: at $n = 1, x = 0$, $P_1^{(-1/2, -1/2)}(0) = 0$
while $P_1^{(-1/2, -1/2)}(1) = 1/2$, so putting $P_n^{(-1/2,-1/2)}(x)$ in the denominator of the
first term yields $0$ instead of the strictly negative derivative $[\partial_\mu T_\mu(0)]_{\mu=1}$.
-/
theorem erratum_chebyshevT_denom_counterexample :
    (0 : ℝ) ≠ deriv (fun μ ↦ chebyshevTOrderExt μ 0) 1 := by
  have h1 : jacobiOrderExt (-(1 / 2)) (-(1 / 2)) 1 1 = 1 / 2 := by
    have h := jacobiOrderExt_natCast_eq_jacobiPoly (a := -(1 / 2)) (b := -(1 / 2)) (n := 1)
      (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) 1
    rw [Polynomial.jacobiPoly_one] at h
    simp only [Nat.cast_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at h
    linarith
  have h0 : jacobiOrderExt (-(1 / 2)) (-(1 / 2)) 1 0 = 0 := by
    have h := jacobiOrderExt_natCast_eq_jacobiPoly (a := -(1 / 2)) (b := -(1 / 2)) (n := 1)
      (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) 0
    rw [Polynomial.jacobiPoly_one] at h
    simp only [Nat.cast_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at h
    linarith
  have hder := (hasDerivAt_chebyshevTOrderExt_natCast 1 0 (by norm_num)).deriv
  simp only [Nat.cast_one] at hder
  rw [hder, h0, h1]
  simp only [zero_div, zero_mul, sub_zero]
  intro h
  have hzero : jacobiOrderDeriv (-(1 / 2)) (-(1 / 2)) 1 0 = 0 := by linarith
  have h2F1 : ordinaryHypergeometric (-((1 : ℕ) : ℝ))
      (-(1 / 2) + -(1 / 2) + (1 : ℕ) + 1) (-(1 / 2) + 1) ((1 - (0 : ℝ)) / 2) = 0 := by
    rw [ordinaryHypergeometric_eq_tsum]
    dsimp only
    rw [tsum_eq_sum (s := range 2)]
    · simp only [Finset.sum_range_succ, range_zero, sum_empty, zero_add,
        Nat.cast_one, ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X,
        pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, inv_one, mul_one, one_mul,
        smul_eq_mul]
      norm_num
    · intro k hk
      have h1k : 1 < k := Nat.not_le.mp fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle))
      have hp := ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) h1k
      rw [hp]; simp
  have hdig : Real.digamma (1 + -(1 / 2) + (1 : ℕ)) - Real.digamma (1 + (1 : ℕ)) =
      1 - 2 * Real.log 2 := by
    rw [show (1 : ℝ) + -(1 / 2) + (1 : ℕ) = (1 / 2 : ℝ) + 1 by ring,
      show (1 : ℝ) + (1 : ℕ) = (1 : ℝ) + 1 by ring,
      Real.digamma_apply_add_one (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
      Real.digamma_apply_add_one (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
      digamma_one_half_eq', Real.digamma_one]
    norm_num; ring
  have hgam : Real.Gamma (1 + -(1 / 2) + (1 : ℕ)) /
      (Real.Gamma (1 + -(1 / 2)) * Real.Gamma (1 + (1 : ℕ))) = 1 / 2 := by
    rw [show (1 : ℝ) + -(1 / 2) + (1 : ℕ) = (1 + -(1 / 2)) + 1 by ring,
      Real.Gamma_add_one (by norm_num : (1 : ℝ) + -(1 / 2) ≠ 0),
      show (1 : ℝ) + (1 : ℕ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    have hne : Real.Gamma (1 + -(1 / 2)) ≠ 0 :=
      Real.Gamma_ne_zero (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
    field_simp [hne]; norm_num [Nat.factorial]
  have hgam2 : Real.Gamma (-(1 / 2) + (1 : ℕ) + 1) /
      (Real.Gamma ((1 : ℕ) + 1) * Real.Gamma (-(1 / 2) + 1)) = 1 / 2 := by
    rw [show -(1 / 2 : ℝ) + (1 : ℕ) + 1 = 1 + -(1 / 2) + (1 : ℕ) by ring,
      show -(1 / 2 : ℝ) + 1 = 1 + -(1 / 2) by ring,
      show ((1 : ℕ) : ℝ) + 1 = 1 + (1 : ℕ) by ring,
      mul_comm (Real.Gamma (1 + (1 : ℕ)))]
    exact hgam
  have hF32 : generalized ![1, 1, 2 + -(1 / 2) + -(1 / 2) + 2 * 1]
      ![1 + 2, 1 + -(1 / 2) + 2] ((1 - (0 : ℝ)) / 2) ≤ 2 := by
    have hbound_raw := generalized_3F2_le_geom (a := ![1, 1, 2 + -(1 / 2) + -(1 / 2) + 2 * 1])
      (b := ![1 + 2, 1 + -(1 / 2) + 2]) (C := 1) (r := 1 / 2)
      (by norm_num) (by norm_num) fun m ↦ ?_
    · rw [show (1 - (0 : ℝ)) / 2 = 1 / 2 by norm_num]; linarith
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ascPochhammer_eval_one]
    have hnum_eq : (ascPochhammer ℝ m).eval (2 + -(1 / 2) + -(1 / 2) + 2 * 1) =
        (ascPochhammer ℝ m).eval (1 + 2) := by congr 1; norm_num
    have hden_eq : (ascPochhammer ℝ m).eval (1 + -(1 / 2) + 2) =
        (ascPochhammer ℝ m).eval (5 / 2) := by congr 1; norm_num
    rw [hnum_eq, hden_eq]
    have hden_pos : 0 < (ascPochhammer ℝ m).eval (5 / 2 : ℝ) :=
      ascPochhammer_pos m _ (by norm_num)
    have hnum_pos : 0 < (ascPochhammer ℝ m).eval (1 + 2) := ascPochhammer_pos m _ (by norm_num)
    have hfac_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr m.factorial_pos
    have hfac_le : (m ! : ℝ) ≤ (ascPochhammer ℝ m).eval (5 / 2 : ℝ) :=
      factorial_le_ascPochhammer (by norm_num) m
    have hsimp : (m ! : ℝ) * (m ! : ℝ) * (ascPochhammer ℝ m).eval (1 + 2) * (1 / 2 : ℝ) ^ m /
        ((m ! : ℝ) * ((ascPochhammer ℝ m).eval (1 + 2) * (ascPochhammer ℝ m).eval (5 / 2 : ℝ))) =
      (m ! : ℝ) / (ascPochhammer ℝ m).eval (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
      field_simp [hfac_pos.ne', hnum_pos.ne', hden_pos.ne']
    rw [hsimp]
    refine ⟨by positivity, ?_⟩
    have hratio : (m ! : ℝ) / (ascPochhammer ℝ m).eval (5 / 2 : ℝ) ≤ 1 :=
      (div_le_one hden_pos).mpr hfac_le
    nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
  rw [jacobiOrderDeriv_def] at hzero; dsimp only at hzero
  rw [hdig, hgam, hgam2, h2F1,
    show (Icc 1 1 : Finset ℕ) = {1} from rfl, sum_singleton,
    show (range 1 : Finset ℕ) = {0} from rfl, sum_singleton] at hzero
  simp only [Nat.cast_one, Nat.cast_zero, ascPochhammer_one, ascPochhammer_succ_eval,
    Polynomial.eval_X, Nat.factorial_one, show (1 + 1)! = 2 from rfl, pow_one] at hzero
  nlinarith

/-- Counterexample to line 405 of `jac_par.tex`: at $n = 1, x = 0$, $P_1^{(1/2, 1/2)}(0) = 0$
while $P_1^{(1/2, 1/2)}(1) = 3/2$, so putting $P_n^{(1/2,1/2)}(x)$ in the denominator of the
second term yields $1$ instead of $[\partial_\mu U_\mu(0)]_{\mu=1}$. -/
theorem erratum_chebyshevU_denom_counterexample :
    (1 : ℝ) ≠ deriv (fun μ ↦ chebyshevUOrderExt μ 0) 1 := by
  have h1 : jacobiOrderExt (1 / 2) (1 / 2) 1 1 = 3 / 2 := by
    have h := jacobiOrderExt_natCast_eq_jacobiPoly (a := 1 / 2) (b := 1 / 2) (n := 1)
      (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) 1
    rw [Polynomial.jacobiPoly_one] at h
    simp only [Nat.cast_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at h
    linarith
  have h0 : jacobiOrderExt (1 / 2) (1 / 2) 1 0 = 0 := by
    have h := jacobiOrderExt_natCast_eq_jacobiPoly (a := 1 / 2) (b := 1 / 2) (n := 1)
      (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) 0
    rw [Polynomial.jacobiPoly_one] at h
    simp only [Nat.cast_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at h
    linarith
  have hder := (hasDerivAt_chebyshevUOrderExt_natCast 1 0 (by norm_num)).deriv
  simp only [Nat.cast_one] at hder
  rw [hder, h0, h1]
  simp only [zero_div, mul_zero]
  intro h
  have hzero : jacobiOrderDeriv (1 / 2) (1 / 2) 1 0 = 3 / 4 := by linarith
  have h2F1 : ordinaryHypergeometric (-((1 : ℕ) : ℝ))
      (1 / 2 + 1 / 2 + (1 : ℕ) + 1) (1 / 2 + 1) ((1 - (0 : ℝ)) / 2) = 0 := by
    rw [ordinaryHypergeometric_eq_tsum]
    dsimp only
    rw [tsum_eq_sum (s := range 2)]
    · simp only [Finset.sum_range_succ, range_zero, sum_empty, zero_add,
        Nat.cast_one, ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X,
        pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, inv_one, mul_one, one_mul,
        smul_eq_mul]
      norm_num
    · intro k hk
      have h1k : 1 < k := Nat.not_le.mp fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle))
      have hp := ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) h1k
      rw [hp]; simp
  have hdig : Real.digamma (1 + (1 / 2) + (1 : ℕ)) - Real.digamma (1 + (1 : ℕ)) =
      5 / 3 - 2 * Real.log 2 := by
    rw [show (1 : ℝ) + (1 / 2) + (1 : ℕ) = ((1 / 2 : ℝ) + 1) + 1 by ring,
      show (1 : ℝ) + (1 : ℕ) = (1 : ℝ) + 1 by ring,
      Real.digamma_apply_add_one (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
      Real.digamma_apply_add_one (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
      Real.digamma_apply_add_one (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
      digamma_one_half_eq', Real.digamma_one]
    norm_num; ring
  have hgam : Real.Gamma (1 + (1 / 2) + (1 : ℕ)) /
      (Real.Gamma (1 + (1 / 2)) * Real.Gamma (1 + (1 : ℕ))) = 3 / 2 := by
    rw [show (1 : ℝ) + (1 / 2) + (1 : ℕ) = (1 + (1 / 2 : ℝ)) + 1 by ring,
      Real.Gamma_add_one (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0),
      show (1 : ℝ) + (1 : ℕ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    have hne : Real.Gamma (1 + (1 / 2 : ℝ)) ≠ 0 :=
      Real.Gamma_ne_zero (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
    field_simp [hne]; norm_num [Nat.factorial]
  have hgam2 : Real.Gamma ((1 / 2 : ℝ) + (1 : ℕ) + 1) /
      (Real.Gamma ((1 : ℕ) + 1) * Real.Gamma ((1 / 2 : ℝ) + 1)) = 3 / 2 := by
    rw [show (1 / 2 : ℝ) + (1 : ℕ) + 1 = 1 + (1 / 2 : ℝ) + (1 : ℕ) by ring,
      show (1 / 2 : ℝ) + 1 = 1 + (1 / 2 : ℝ) by ring,
      show ((1 : ℕ) : ℝ) + 1 = 1 + (1 : ℕ) by ring,
      mul_comm (Real.Gamma (1 + (1 : ℕ)))]
    exact hgam
  have hF32 : generalized ![1, 1, 2 + 1 / 2 + 1 / 2 + 2 * 1]
      ![1 + 2, 1 + 1 / 2 + 2] ((1 - (0 : ℝ)) / 2) ≤ 40 / 9 := by
    have hbound_raw := generalized_3F2_le_geom (a := ![1, 1, 2 + 1 / 2 + 1 / 2 + 2 * 1])
      (b := ![1 + 2, 1 + 1 / 2 + 2]) (C := 10 / 9) (r := 3 / 4)
      (by norm_num) (by norm_num) fun m ↦ ?_
    · rw [show (1 - (0 : ℝ)) / 2 = 1 / 2 by norm_num]; linarith
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ascPochhammer_eval_one]
    have hnum_eq : (ascPochhammer ℝ m).eval (2 + 1 / 2 + 1 / 2 + 2 * 1) =
        (ascPochhammer ℝ m).eval 5 := by congr 1; norm_num
    have hden_eq : (ascPochhammer ℝ m).eval (1 + 1 / 2 + 2) =
        (ascPochhammer ℝ m).eval (7 / 2) := by congr 1; norm_num
    rw [hnum_eq, hden_eq]
    have hden_pos : 0 < (ascPochhammer ℝ m).eval (7 / 2 : ℝ) :=
      ascPochhammer_pos m _ (by norm_num)
    have hnum_pos : 0 < (ascPochhammer ℝ m).eval (5 : ℝ) := ascPochhammer_pos m _ (by norm_num)
    have h3_pos : 0 < (ascPochhammer ℝ m).eval (1 + 2 : ℝ) := ascPochhammer_pos m _ (by norm_num)
    have hfac_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr m.factorial_pos
    have hfac_le : (m ! : ℝ) ≤ (ascPochhammer ℝ m).eval (7 / 2 : ℝ) :=
      factorial_le_ascPochhammer (by norm_num) m
    have h5_le : (ascPochhammer ℝ m).eval (5 : ℝ) ≤
        (10 / 9 : ℝ) * (3 / 2 : ℝ) ^ m * (ascPochhammer ℝ m).eval (1 + 2 : ℝ) := by
      clear hnum_eq hden_eq hden_pos hnum_pos h3_pos hfac_pos hfac_le
      induction m with
      | zero => simp; norm_num
      | succ k ih =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hp3_nn : 0 ≤ (ascPochhammer ℝ k).eval (1 + 2 : ℝ) :=
          (ascPochhammer_pos k _ (by norm_num)).le
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp; norm_num
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hkpos
          have hstep : 5 + (k : ℝ) ≤ (3 / 2 : ℝ) * (1 + 2 + (k : ℝ)) := by linarith
          calc (ascPochhammer ℝ k).eval 5 * (5 + (k : ℝ))
              ≤ ((10 / 9 : ℝ) * (3 / 2 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 + 2)) *
                  ((3 / 2 : ℝ) * (1 + 2 + (k : ℝ))) :=
                mul_le_mul ih hstep (by linarith) (by positivity)
            _ = (10 / 9 : ℝ) * ((3 / 2 : ℝ) ^ k * (3 / 2 : ℝ)) *
                  ((ascPochhammer ℝ k).eval (1 + 2) * (1 + 2 + (k : ℝ))) := by ring
    have hsimp : (m ! : ℝ) * (m ! : ℝ) * (ascPochhammer ℝ m).eval (5 : ℝ) * (1 / 2 : ℝ) ^ m /
        ((m ! : ℝ) *
          ((ascPochhammer ℝ m).eval (1 + 2 : ℝ) * (ascPochhammer ℝ m).eval (7 / 2 : ℝ))) =
      ((m ! : ℝ) / (ascPochhammer ℝ m).eval (7 / 2 : ℝ)) *
        ((ascPochhammer ℝ m).eval (5 : ℝ) / (ascPochhammer ℝ m).eval (1 + 2 : ℝ)) *
        (1 / 2 : ℝ) ^ m := by
      field_simp [hfac_pos.ne', h3_pos.ne', hden_pos.ne']
    rw [hsimp]
    refine ⟨by positivity, ?_⟩
    have hratio1 : (m ! : ℝ) / (ascPochhammer ℝ m).eval (7 / 2 : ℝ) ≤ 1 :=
      (div_le_one hden_pos).mpr hfac_le
    have hratio2 : (ascPochhammer ℝ m).eval (5 : ℝ) / (ascPochhammer ℝ m).eval (1 + 2 : ℝ) ≤
        (10 / 9 : ℝ) * (3 / 2 : ℝ) ^ m :=
      (div_le_iff₀ h3_pos).mpr h5_le
    have hr1_nn : 0 ≤ (m ! : ℝ) / (ascPochhammer ℝ m).eval (7 / 2 : ℝ) := by positivity
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    calc ((m ! : ℝ) / (ascPochhammer ℝ m).eval (7 / 2 : ℝ)) *
          ((ascPochhammer ℝ m).eval (5 : ℝ) / (ascPochhammer ℝ m).eval (1 + 2 : ℝ)) *
          (1 / 2 : ℝ) ^ m
        ≤ 1 * ((10 / 9 : ℝ) * (3 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hratio1 hratio2 (by positivity) zero_le_one) hpow_nn
      _ = (10 / 9 : ℝ) * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ m := by rw [mul_pow]; ring
      _ = (10 / 9 : ℝ) * (3 / 4 : ℝ) ^ m := by norm_num
  rw [jacobiOrderDeriv_def] at hzero; dsimp only at hzero
  rw [hdig, hgam, hgam2, h2F1,
    show (Icc 1 1 : Finset ℕ) = {1} from rfl, sum_singleton,
    show (range 1 : Finset ℕ) = {0} from rfl, sum_singleton] at hzero
  simp only [Nat.cast_one, Nat.cast_zero, ascPochhammer_one, ascPochhammer_succ_eval,
    Polynomial.eval_X, Nat.factorial_one, show (1 + 1)! = 2 from rfl, Nat.cast_ofNat,
    pow_one] at hzero
  norm_num at hF32 hzero
  generalize hg : generalized (![1, 1, 5] : Fin 3 → ℝ) (![3, 7 / 2] : Fin 2 → ℝ) (1 / 2) = g
    at hF32 hzero
  linarith

end Papers.arxiv_2606_28619
