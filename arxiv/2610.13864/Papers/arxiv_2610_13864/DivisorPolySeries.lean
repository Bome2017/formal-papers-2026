module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin N. Huxley, Matthew C. Lettington,
   Karl Michael Schmidt, "On Divisor Function Polynomials and Dirichlet Series",
   arXiv:2610.13864 (v1), https://arxiv.org/abs/2610.13864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13864.DivisorPolynomials

import Mathlib.NumberTheory.LSeries.Linearity

/-!
# Dirichlet Series and Rational Continuations of Divisor Function Polynomials

This module formalizes Theorem 3.4 (`\label{thm12}`, `\eqref{eq:DP}`–`\eqref{eq:DPQ}`) from
Section 3 (`\label{sec:dfp}`) of Martin N. Huxley, Matthew C. Lettington, and Karl Michael Schmidt,
*On Divisor Function Polynomials and Dirichlet Series* (`arXiv:2610.13864v1`), under standard Lean
axioms.

## Main declarations

* `LSeries_divisorPolyP`, `LSeries_divisorPolyQ`, `LSeries_divisorPolyP_add_one`,
  `LSeries_divisorPolyQ_add_one`: closed-form Dirichlet series on $\mathrm{Re}(s) > 1$.
* `divisorPolyPRat`, `divisorPolyQRat`, `divisorPolyPShiftRat`, `divisorPolyQShiftRat`: rational
  analytic continuations in $(s, x)$ outside $s = 1$ and the polar loci.
* `differentiableAt_uncurry_divisorPolyPRat`, `differentiableAt_uncurry_divisorPolyQRat`,
  `differentiableAt_uncurry_divisorPolyPShiftRat`, `differentiableAt_uncurry_divisorPolyQShiftRat`:
  joint complex differentiability of the rational continuations.
* `divisorPolyPRat_eq_mul`, `divisorPolyPShiftRat_mul_divisorPolyQShiftRat`,
  `LSeries_divisorPolyP_eq_mul`, `LSeries_divisorPolyP_add_one_mul_divisorPolyQ_add_one`:
  factorization identities $D_P = D_{P + e} D_Q$ and $D_{P + e} D_{Q + e} = 2 D_P + 1$.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 3
  (`\label{sec:dfp}`), Theorem 3.4 (`\label{thm12}`, `\eqref{eq:DP}`–`\eqref{eq:DPQ}`):
  `one_add_sub_mul_riemannZeta_ne_zero`, `add_one_sub_mul_riemannZeta_ne_zero`,
  `LSeriesHasSum_divisorPolyP`, `LSeries_divisorPolyP`, `LSeriesHasSum_divisorPolyP_add_one`,
  `LSeries_divisorPolyP_add_one`, `LSeriesHasSum_divisorPolyQ`, `LSeries_divisorPolyQ`,
  `LSeriesHasSum_divisorPolyQ_add_one`, `LSeries_divisorPolyQ_add_one`, `divisorPolyPRat`,
  `divisorPolyQRat`, `divisorPolyPShiftRat`, `divisorPolyQShiftRat`,
  `one_add_sub_mul_riemannZeta_ne_zero_iff`, `add_one_sub_mul_riemannZeta_ne_zero_iff`,
  `differentiableAt_uncurry_divisorPolyPRat`, `differentiableAt_divisorPolyPRat_left`,
  `differentiableAt_uncurry_divisorPolyQRat`, `differentiableAt_divisorPolyQRat_left`,
  `differentiableAt_uncurry_divisorPolyPShiftRat`, `differentiableAt_divisorPolyPShiftRat_left`,
  `differentiableAt_uncurry_divisorPolyQShiftRat`, `differentiableAt_divisorPolyQShiftRat_left`,
  `divisorPolyPRat_eq_mul`, `divisorPolyPShiftRat_mul_divisorPolyQShiftRat`,
  `LSeries_divisorPolyP_eq_mul`, `LSeries_divisorPolyP_add_one_mul_divisorPolyQ_add_one`.
-/

public section

namespace Papers.arxiv_2610_13864

open ArithmeticFunction Finset Nat
open scoped zeta Moebius Omega

/-! ### Dirichlet series and rational analytic continuation -/

section DirichletSeries

open scoped LSeries.notation

private lemma LSeriesHasSum_one_arith (s : ℂ) : LSeriesHasSum ↗(1 : ArithmeticFunction ℂ) s 1 := by
  rw [one_eq_delta]
  exact (hasSum_ite_eq (1 : ℕ) (1 : ℂ)).congr_fun fun n ↦ LSeries.term_delta s n

private lemma norm_term_nonTrivialDivisor_eq_re (j : ℕ) (s : ℂ) (n : ℕ) :
    ‖LSeries.term ↗(nonTrivialDivisor j) s n‖ =
      (LSeries.term ↗(nonTrivialDivisor j) (s.re : ℂ) n).re := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.norm_natCast,
      show ((n : ℂ) ^ (s.re : ℂ)) = (((n : ℝ) ^ s.re : ℝ) : ℂ) by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp,
      ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma riemannZeta_ofReal_re_sub_one_eq_norm {s : ℂ} (hs : 1 < s.re) :
    riemannZeta (s.re : ℂ) - 1 = (‖riemannZeta (s.re : ℂ) - 1‖ : ℂ) ∧
      0 < ‖riemannZeta (s.re : ℂ) - 1‖ := by
  have hs' : 1 < (s.re : ℂ).re := by simpa using hs
  have hhas : LSeriesHasSum ↗(nonTrivialDivisor 1) (s.re : ℂ) (riemannZeta (s.re : ℂ) - 1) := by
    simpa using LSeriesHasSum_nonTrivialDivisor 1 hs'
  have hre : HasSum (fun n ↦ ‖LSeries.term ↗(nonTrivialDivisor 1) s n‖)
      (riemannZeta (s.re : ℂ) - 1).re :=
    (Complex.reCLM.hasSum hhas).congr_fun fun n ↦ norm_term_nonTrivialDivisor_eq_re 1 s n
  have him0 : HasSum (fun n ↦ (LSeries.term ↗(nonTrivialDivisor 1) (s.re : ℂ) n).im)
      (riemannZeta (s.re : ℂ) - 1).im := Complex.imCLM.hasSum hhas
  have him_zero : (riemannZeta (s.re : ℂ) - 1).im = 0 := by
    refine him0.unique (hasSum_zero.congr_fun fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0,
        show ((n : ℂ) ^ (s.re : ℂ)) = (((n : ℝ) ^ s.re : ℝ) : ℂ) by
          rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp,
        ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_im]
  have hterm2 : 0 < ‖LSeries.term ↗(nonTrivialDivisor 1) s 2‖ := by
    rw [LSeries.term_of_ne_zero (by omega), nonTrivialDivisor_one, nonTrivialInd_apply,
      ite_eq_left (by omega), Nat.cast_one, norm_div, norm_one,
      Complex.norm_natCast_cpow_of_pos (by omega)]
    positivity
  have hpos : 0 < (riemannZeta (s.re : ℂ) - 1).re :=
    lt_of_lt_of_le hterm2 (hre.tsum_eq ▸ hre.summable.le_tsum 2 fun _ _ ↦ norm_nonneg _)
  have heq : riemannZeta (s.re : ℂ) - 1 = ((riemannZeta (s.re : ℂ) - 1).re : ℂ) :=
    Complex.ext (by exact (Complex.ofReal_re _).symm) (him_zero.trans (Complex.ofReal_im _).symm)
  have hnorm : ‖riemannZeta (s.re : ℂ) - 1‖ = (riemannZeta (s.re : ℂ) - 1).re := by
    conv_lhs => rw [heq]
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact ⟨hnorm.symm ▸ heq, hnorm.symm ▸ hpos⟩

private lemma norm_mul_riemannZeta_sub_one_lt_one {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) : ‖x * (riemannZeta s - 1)‖ < 1 := by
  obtain ⟨heq, hpos⟩ := riemannZeta_ofReal_re_sub_one_eq_norm hs
  have hs' : 1 < (s.re : ℂ).re := by simpa using hs
  have h1 : LSeriesHasSum ↗(nonTrivialDivisor 1) s (riemannZeta s - 1) := by
    simpa using LSeriesHasSum_nonTrivialDivisor 1 hs
  have h2 : LSeriesHasSum ↗(nonTrivialDivisor 1) (s.re : ℂ) (riemannZeta (s.re : ℂ) - 1) := by
    simpa using LSeriesHasSum_nonTrivialDivisor 1 hs'
  have hsum_re : Complex.reCLM (riemannZeta (s.re : ℂ) - 1) = ‖riemannZeta (s.re : ℂ) - 1‖ := by
    change (riemannZeta (s.re : ℂ) - 1).re = _; conv_lhs => rw [heq]; exact Complex.ofReal_re _
  have hre : HasSum (fun n ↦ ‖LSeries.term ↗(nonTrivialDivisor 1) s n‖)
      ‖riemannZeta (s.re : ℂ) - 1‖ :=
    (hsum_re ▸ Complex.reCLM.hasSum h2).congr_fun fun n ↦ norm_term_nonTrivialDivisor_eq_re 1 s n
  have hle : ‖riemannZeta s - 1‖ ≤ ‖riemannZeta (s.re : ℂ) - 1‖ := by
    rw [← h1.tsum_eq, ← hre.tsum_eq]; exact norm_tsum_le_tsum_norm hre.summable
  calc
    ‖x * (riemannZeta s - 1)‖ = ‖x‖ * ‖riemannZeta s - 1‖ := norm_mul _ _
    _ ≤ ‖x‖ * ‖riemannZeta (s.re : ℂ) - 1‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg x)
    _ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹ * ‖riemannZeta (s.re : ℂ) - 1‖ :=
        mul_lt_mul_of_pos_right hx hpos
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- On $\mathrm{Re}(s) > 1$ with $\lVert x \rVert < \lVert \zeta(\mathrm{Re}(s)) - 1 \rVert^{-1}$,
the denominator $1 + x - x\,\zeta(s)$ is non-zero. -/
theorem one_add_sub_mul_riemannZeta_ne_zero {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) : 1 + x - x * riemannZeta s ≠ 0 := by
  have hlt := norm_mul_riemannZeta_sub_one_lt_one hs hx
  intro hzero
  have h1 : x * (riemannZeta s - 1) = 1 := by linear_combination -hzero
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- On $\mathrm{Re}(s) > 1$ with
$\lVert x - 1 \rVert < \lVert \zeta(\mathrm{Re}(s)) - 1 \rVert^{-1}$, the denominator
$x + (1 - x)\,\zeta(s)$ is non-zero. -/
theorem add_one_sub_mul_riemannZeta_ne_zero {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x - 1‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) : x + (1 - x) * riemannZeta s ≠ 0 :=
  fun hzero ↦ one_add_sub_mul_riemannZeta_ne_zero hs hx (by linear_combination hzero)

/-- On $\mathrm{Re}(s) > 1$ with $\lVert x \rVert < \lVert \zeta(\mathrm{Re}(s)) - 1 \rVert^{-1}$,
the Dirichlet series of `divisorPolyP x` converges absolutely to
$(\zeta(s) - 1) / (1 + x - x\,\zeta(s))$. -/
theorem LSeriesHasSum_divisorPolyP {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeriesHasSum ↗(divisorPolyP x) s ((riemannZeta s - 1) / (1 + x - x * riemannZeta s)) := by
  let F : ℕ → ℕ → ℂ := fun k n ↦ x ^ k * LSeries.term ↗(nonTrivialDivisor (k + 1)) s n
  obtain ⟨hzeta_eq, hzeta_pos⟩ := riemannZeta_ofReal_re_sub_one_eq_norm hs
  have hs' : 1 < (s.re : ℂ).re := by simpa using hs
  have hrow_norm : ∀ k : ℕ,
      HasSum (fun n ↦ ‖F k n‖) (‖x‖ ^ k * ‖riemannZeta (s.re : ℂ) - 1‖ ^ (k + 1)) := fun k ↦ by
    have hc := LSeriesHasSum_nonTrivialDivisor (k + 1) hs'
    rw [hzeta_eq, ← Complex.ofReal_pow] at hc
    have hre : HasSum (fun n ↦ (LSeries.term ↗(nonTrivialDivisor (k + 1)) (s.re : ℂ) n).re)
        (‖riemannZeta (s.re : ℂ) - 1‖ ^ (k + 1)) := by
      have h := Complex.reCLM.hasSum hc
      rwa [show Complex.reCLM ((‖riemannZeta (s.re : ℂ) - 1‖ ^ (k + 1) : ℝ) : ℂ) =
        ‖riemannZeta (s.re : ℂ) - 1‖ ^ (k + 1) from Complex.ofReal_re _] at h
    exact (hre.mul_left (‖x‖ ^ k)).congr_fun fun n ↦ by
      simp [F, norm_pow, norm_term_nonTrivialDivisor_eq_re]
  have hnorm_sum : Summable (fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun k ↦ (hrow_norm k).summable, ?_⟩
    have hr_lt : ‖x‖ * ‖riemannZeta (s.re : ℂ) - 1‖ < 1 :=
      (mul_lt_mul_of_pos_right hx hzeta_pos).trans_eq (inv_mul_cancel₀ hzeta_pos.ne')
    refine ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left
      ‖riemannZeta (s.re : ℂ) - 1‖).congr fun k ↦ ?_
    rw [(hrow_norm k).tsum_eq, _root_.pow_succ', mul_pow]; ring
  have hF : Summable (Function.uncurry F) := .of_norm hnorm_sum
  have hcol : ∀ n : ℕ, HasSum (fun k ↦ F k n) (LSeries.term ↗(divisorPolyP x) s n) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F, hasSum_zero]
    · simp only [F, LSeries.term_of_ne_zero hn0, ← mul_div_assoc]
      exact (hasSum_nat_divisorPolyP n x).div_const ((n : ℂ) ^ s)
  have hrow : ∀ k : ℕ, HasSum (fun n ↦ F k n) (x ^ k * (riemannZeta s - 1) ^ (k + 1)) :=
    fun k ↦ (LSeriesHasSum_nonTrivialDivisor (k + 1) hs).mul_left (x ^ k)
  have houter : HasSum (fun k : ℕ ↦ x ^ k * (riemannZeta s - 1) ^ (k + 1))
      ((riemannZeta s - 1) / (1 + x - x * riemannZeta s)) := by
    have hmul := (hasSum_geometric_of_norm_lt_one
      (norm_mul_riemannZeta_sub_one_lt_one hs hx)).mul_left (riemannZeta s - 1)
    rw [show (riemannZeta s - 1) * (1 - x * (riemannZeta s - 1))⁻¹ =
      (riemannZeta s - 1) / (1 + x - x * riemannZeta s) by
      rw [div_eq_mul_inv]; congr 2; ring] at hmul
    exact hmul.congr_fun fun k ↦ by rw [_root_.pow_succ', mul_pow]; ring
  have hsummable_n : Summable (LSeries.term ↗(divisorPolyP x) s) :=
    hF.prod_symm.prod.congr fun n ↦ (hcol n).tsum_eq
  have htsum_eq : (∑' n, LSeries.term ↗(divisorPolyP x) s n) =
      (riemannZeta s - 1) / (1 + x - x * riemannZeta s) :=
    (tsum_congr fun n ↦ (hcol n).tsum_eq.symm).trans <|
      hF.tsum_comm.trans <| (tsum_congr fun k ↦ (hrow k).tsum_eq).trans houter.tsum_eq
  exact htsum_eq ▸ hsummable_n.hasSum

/-- On $\mathrm{Re}(s) > 1$ with $\lVert x \rVert < \lVert \zeta(\mathrm{Re}(s)) - 1 \rVert^{-1}$,
`divisorPolyP x` is `LSeriesSummable` at $s$. -/
theorem LSeriesSummable_divisorPolyP {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) : LSeriesSummable ↗(divisorPolyP x) s :=
  (LSeriesHasSum_divisorPolyP hs hx).LSeriesSummable

/-- Closed-form Dirichlet series
$L(P(\cdot, x), s) = (\zeta(s) - 1) / (1 + x - x\,\zeta(s))$ on the convergence domain. -/
theorem LSeries_divisorPolyP {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeries ↗(divisorPolyP x) s = (riemannZeta s - 1) / (1 + x - x * riemannZeta s) :=
  (LSeriesHasSum_divisorPolyP hs hx).LSeries_eq

/-- On $\mathrm{Re}(s) > 1$ with $\lVert x \rVert < \lVert \zeta(\mathrm{Re}(s)) - 1 \rVert^{-1}$,
the Dirichlet series of `divisorPolyP x + 1` converges absolutely to
$(x + (1 - x)\,\zeta(s)) / (1 + x - x\,\zeta(s))$. -/
theorem LSeriesHasSum_divisorPolyP_add_one {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeriesHasSum ↗(divisorPolyP x + 1) s
      ((x + (1 - x) * riemannZeta s) / (1 + x - x * riemannZeta s)) := by
  have hsum := (LSeriesHasSum_divisorPolyP hs hx).add (LSeriesHasSum_one_arith s)
  rw [div_add_one (one_add_sub_mul_riemannZeta_ne_zero hs hx),
    show riemannZeta s - 1 + (1 + x - x * riemannZeta s) =
      x + (1 - x) * riemannZeta s by ring] at hsum
  exact (LSeriesHasSum_congr s _ fun {_} _ ↦ rfl).mpr hsum

/-- On $\mathrm{Re}(s) > 1$ with $\lVert x \rVert < \lVert \zeta(\mathrm{Re}(s)) - 1 \rVert^{-1}$,
`divisorPolyP x + 1` is `LSeriesSummable` at $s$. -/
theorem LSeriesSummable_divisorPolyP_add_one {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) : LSeriesSummable ↗(divisorPolyP x + 1) s :=
  (LSeriesHasSum_divisorPolyP_add_one hs hx).LSeriesSummable

/-- Closed-form Dirichlet series
$L(P(\cdot, x) + e, s) = (x + (1 - x)\,\zeta(s)) / (1 + x - x\,\zeta(s))$ on the convergence
domain. -/
theorem LSeries_divisorPolyP_add_one {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeries ↗(divisorPolyP x + 1) s =
      (x + (1 - x) * riemannZeta s) / (1 + x - x * riemannZeta s) :=
  (LSeriesHasSum_divisorPolyP_add_one hs hx).LSeries_eq

/-- Shift relation $L(P(\cdot, x) + e, s) = L(P(\cdot, x), s) + 1$ on the convergence domain. -/
theorem LSeries_divisorPolyP_add_one_eq_add_one {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeries ↗(divisorPolyP x + 1) s = LSeries ↗(divisorPolyP x) s + 1 := by
  rw [LSeries_divisorPolyP_add_one hs hx, LSeries_divisorPolyP hs hx,
    div_add_one (one_add_sub_mul_riemannZeta_ne_zero hs hx)]; congr 1; ring

/-- On $\mathrm{Re}(s) > 1$ with
$\lVert x - 1 \rVert < \lVert \zeta(\mathrm{Re}(s)) - 1 \rVert^{-1}$, the Dirichlet series of
`divisorPolyQ x` converges absolutely to $(\zeta(s) - 1) / (x + (1 - x)\,\zeta(s))$. -/
theorem LSeriesHasSum_divisorPolyQ {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x - 1‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeriesHasSum ↗(divisorPolyQ x) s ((riemannZeta s - 1) / (x + (1 - x) * riemannZeta s)) := by
  rw [← divisorPolyP_sub_one]
  have h := LSeriesHasSum_divisorPolyP hs hx
  rwa [show 1 + (x - 1) - (x - 1) * riemannZeta s = x + (1 - x) * riemannZeta s by ring] at h

/-- On $\mathrm{Re}(s) > 1$ with
$\lVert x - 1 \rVert < \lVert \zeta(\mathrm{Re}(s)) - 1 \rVert^{-1}$, `divisorPolyQ x` is
`LSeriesSummable` at $s$. -/
theorem LSeriesSummable_divisorPolyQ {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x - 1‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) : LSeriesSummable ↗(divisorPolyQ x) s :=
  (LSeriesHasSum_divisorPolyQ hs hx).LSeriesSummable

/-- Closed-form Dirichlet series
$L(Q(\cdot, x), s) = (\zeta(s) - 1) / (x + (1 - x)\,\zeta(s))$ on the convergence domain. -/
theorem LSeries_divisorPolyQ {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x - 1‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeries ↗(divisorPolyQ x) s = (riemannZeta s - 1) / (x + (1 - x) * riemannZeta s) :=
  (LSeriesHasSum_divisorPolyQ hs hx).LSeries_eq

/-- On $\mathrm{Re}(s) > 1$ with
$\lVert x - 1 \rVert < \lVert \zeta(\mathrm{Re}(s)) - 1 \rVert^{-1}$, the Dirichlet series of
`divisorPolyQ x + 1` converges absolutely to
$(x - 1 + (2 - x)\,\zeta(s)) / (x + (1 - x)\,\zeta(s))$. -/
theorem LSeriesHasSum_divisorPolyQ_add_one {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x - 1‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeriesHasSum ↗(divisorPolyQ x + 1) s
      ((x - 1 + (2 - x) * riemannZeta s) / (x + (1 - x) * riemannZeta s)) := by
  rw [← divisorPolyP_sub_one]
  have h := LSeriesHasSum_divisorPolyP_add_one hs hx
  rwa [show x - 1 + (1 - (x - 1)) * riemannZeta s = x - 1 + (2 - x) * riemannZeta s by ring,
    show 1 + (x - 1) - (x - 1) * riemannZeta s = x + (1 - x) * riemannZeta s by ring] at h

/-- On $\mathrm{Re}(s) > 1$ with
$\lVert x - 1 \rVert < \lVert \zeta(\mathrm{Re}(s)) - 1 \rVert^{-1}$, `divisorPolyQ x + 1` is
`LSeriesSummable` at $s$. -/
theorem LSeriesSummable_divisorPolyQ_add_one {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x - 1‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) : LSeriesSummable ↗(divisorPolyQ x + 1) s :=
  (LSeriesHasSum_divisorPolyQ_add_one hs hx).LSeriesSummable

/-- Closed-form Dirichlet series
$L(Q(\cdot, x) + e, s) = (x - 1 + (2 - x)\,\zeta(s)) / (x + (1 - x)\,\zeta(s))$ on the
convergence domain. -/
theorem LSeries_divisorPolyQ_add_one {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x - 1‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeries ↗(divisorPolyQ x + 1) s =
      (x - 1 + (2 - x) * riemannZeta s) / (x + (1 - x) * riemannZeta s) :=
  (LSeriesHasSum_divisorPolyQ_add_one hs hx).LSeries_eq

/-- Shift relation $L(Q(\cdot, x) + e, s) = L(Q(\cdot, x), s) + 1$ on the convergence domain. -/
theorem LSeries_divisorPolyQ_add_one_eq_add_one {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x - 1‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeries ↗(divisorPolyQ x + 1) s = LSeries ↗(divisorPolyQ x) s + 1 := by
  rw [LSeries_divisorPolyQ_add_one hs hx, LSeries_divisorPolyQ hs hx,
    div_add_one (add_one_sub_mul_riemannZeta_ne_zero hs hx)]; congr 1; ring

/-- Rational analytic continuation $(\zeta(s) - 1) / (1 + x - x\,\zeta(s))$ of the Dirichlet
series of $P(\cdot, x)$. -/
noncomputable def divisorPolyPRat (s x : ℂ) : ℂ :=
  (riemannZeta s - 1) / (1 + x - x * riemannZeta s)

/-- Definitional unfolding of `divisorPolyPRat`. -/
theorem divisorPolyPRat_def :
    divisorPolyPRat = fun s x ↦ (riemannZeta s - 1) / (1 + x - x * riemannZeta s) := by rfl

@[simp, grind =] theorem divisorPolyPRat_apply (s x : ℂ) :
    divisorPolyPRat s x = (riemannZeta s - 1) / (1 + x - x * riemannZeta s) := by rfl

/-- Rational analytic continuation $(\zeta(s) - 1) / (x + (1 - x)\,\zeta(s))$ of the Dirichlet
series of $Q(\cdot, x)$. -/
noncomputable def divisorPolyQRat (s x : ℂ) : ℂ :=
  (riemannZeta s - 1) / (x + (1 - x) * riemannZeta s)

/-- Definitional unfolding of `divisorPolyQRat`. -/
theorem divisorPolyQRat_def :
    divisorPolyQRat = fun s x ↦ (riemannZeta s - 1) / (x + (1 - x) * riemannZeta s) := by rfl

@[simp, grind =] theorem divisorPolyQRat_apply (s x : ℂ) :
    divisorPolyQRat s x = (riemannZeta s - 1) / (x + (1 - x) * riemannZeta s) := by rfl

/-- Rational analytic continuation $(x + (1 - x)\,\zeta(s)) / (1 + x - x\,\zeta(s))$ of the
Dirichlet series of $P(\cdot, x) + e$. -/
noncomputable def divisorPolyPShiftRat (s x : ℂ) : ℂ :=
  (x + (1 - x) * riemannZeta s) / (1 + x - x * riemannZeta s)

/-- Definitional unfolding of `divisorPolyPShiftRat`. -/
theorem divisorPolyPShiftRat_def :
    divisorPolyPShiftRat =
      fun s x ↦ (x + (1 - x) * riemannZeta s) / (1 + x - x * riemannZeta s) := by rfl

@[simp, grind =] theorem divisorPolyPShiftRat_apply (s x : ℂ) :
    divisorPolyPShiftRat s x = (x + (1 - x) * riemannZeta s) / (1 + x - x * riemannZeta s) := by rfl

/-- Rational analytic continuation $(x - 1 + (2 - x)\,\zeta(s)) / (x + (1 - x)\,\zeta(s))$ of the
Dirichlet series of $Q(\cdot, x) + e$. -/
noncomputable def divisorPolyQShiftRat (s x : ℂ) : ℂ :=
  (x - 1 + (2 - x) * riemannZeta s) / (x + (1 - x) * riemannZeta s)

/-- Definitional unfolding of `divisorPolyQShiftRat`. -/
theorem divisorPolyQShiftRat_def :
    divisorPolyQShiftRat =
      fun s x ↦ (x - 1 + (2 - x) * riemannZeta s) / (x + (1 - x) * riemannZeta s) := by rfl

@[simp, grind =] theorem divisorPolyQShiftRat_apply (s x : ℂ) :
    divisorPolyQShiftRat s x =
      (x - 1 + (2 - x) * riemannZeta s) / (x + (1 - x) * riemannZeta s) := by rfl

/-- Agreement of `LSeries ↗(divisorPolyP x) s` with `divisorPolyPRat s x` on the convergence
domain. -/
theorem LSeries_divisorPolyP_eq_divisorPolyPRat {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeries ↗(divisorPolyP x) s = divisorPolyPRat s x := LSeries_divisorPolyP hs hx

/-- Agreement of `LSeries ↗(divisorPolyQ x) s` with `divisorPolyQRat s x` on the convergence
domain. -/
theorem LSeries_divisorPolyQ_eq_divisorPolyQRat {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x - 1‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeries ↗(divisorPolyQ x) s = divisorPolyQRat s x := LSeries_divisorPolyQ hs hx

/-- Agreement of `LSeries ↗(divisorPolyP x + 1) s` with `divisorPolyPShiftRat s x` on the
convergence domain. -/
theorem LSeries_divisorPolyP_add_one_eq_divisorPolyPShiftRat {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeries ↗(divisorPolyP x + 1) s = divisorPolyPShiftRat s x :=
  LSeries_divisorPolyP_add_one hs hx

/-- Agreement of `LSeries ↗(divisorPolyQ x + 1) s` with `divisorPolyQShiftRat s x` on the
convergence domain. -/
theorem LSeries_divisorPolyQ_add_one_eq_divisorPolyQShiftRat {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x - 1‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeries ↗(divisorPolyQ x + 1) s = divisorPolyQShiftRat s x :=
  LSeries_divisorPolyQ_add_one hs hx

/-- Whenever $\zeta(s) \neq 1$, $1 + x - x\,\zeta(s) \neq 0 \leftrightarrow
x \neq (\zeta(s) - 1)^{-1}$. -/
theorem one_add_sub_mul_riemannZeta_ne_zero_iff {s x : ℂ} (hζ : riemannZeta s ≠ 1) :
    1 + x - x * riemannZeta s ≠ 0 ↔ x ≠ (riemannZeta s - 1)⁻¹ := by
  have hsub : riemannZeta s - 1 ≠ 0 := sub_ne_zero.mpr hζ
  refine not_congr ⟨fun h ↦ eq_inv_of_mul_eq_one_left (by linear_combination -h), ?_⟩
  rintro rfl
  have hmul : (riemannZeta s - 1)⁻¹ * (riemannZeta s - 1) = 1 := inv_mul_cancel₀ hsub
  linear_combination -hmul

/-- Whenever $\zeta(s) \neq 1$, $x + (1 - x)\,\zeta(s) \neq 0 \leftrightarrow
x \neq \zeta(s) / (\zeta(s) - 1)$. -/
theorem add_one_sub_mul_riemannZeta_ne_zero_iff {s x : ℂ} (hζ : riemannZeta s ≠ 1) :
    x + (1 - x) * riemannZeta s ≠ 0 ↔ x ≠ riemannZeta s / (riemannZeta s - 1) := by
  have hsub : riemannZeta s - 1 ≠ 0 := sub_ne_zero.mpr hζ
  refine not_congr ⟨fun h ↦ (eq_div_iff hsub).mpr (by linear_combination -h), ?_⟩
  rintro rfl
  have hmul : (riemannZeta s / (riemannZeta s - 1)) * (riemannZeta s - 1) = riemannZeta s :=
    div_mul_cancel₀ _ hsub
  linear_combination -hmul

private lemma differentiableAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {p : E} (hf : DifferentiableAt ℂ f p) (hg : DifferentiableAt ℂ g p)
    (hg0 : g p ≠ 0) : DifferentiableAt ℂ (fun q ↦ f q / g q) p := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hg0)

private lemma differentiableAt_zeta_fst {s x : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ riemannZeta p.1) (s, x) :=
  (differentiableAt_riemannZeta hs).comp (s, x) differentiableAt_fst

private lemma differentiableAt_left_of_uncurry {f : ℂ → ℂ → ℂ} {s x : ℂ}
    (hf : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ f p.1 p.2) (s, x)) :
    DifferentiableAt ℂ (fun s' ↦ f s' x) s := by
  simpa [Function.comp_def] using
    hf.comp s ((differentiableAt_id (𝕜 := ℂ)).prodMk (differentiableAt_const x))

/-- Joint complex differentiability of `(s, x) ↦ divisorPolyPRat s x` outside $s = 1$ and
$1 + x - x\,\zeta(s) = 0$. -/
theorem differentiableAt_uncurry_divisorPolyPRat {s x : ℂ} (hs : s ≠ 1)
    (hden : 1 + x - x * riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ divisorPolyPRat p.1 p.2) (s, x) :=
  differentiableAt_fun_div ((differentiableAt_zeta_fst hs).fun_sub (differentiableAt_const 1))
    (((differentiableAt_const 1).fun_add differentiableAt_snd).fun_sub
      (differentiableAt_snd.fun_mul (differentiableAt_zeta_fst hs))) hden

/-- Complex differentiability of `s ↦ divisorPolyPRat s x` outside $s = 1$ and
$1 + x - x\,\zeta(s) = 0$. -/
theorem differentiableAt_divisorPolyPRat_left {s x : ℂ} (hs : s ≠ 1)
    (hden : 1 + x - x * riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (fun s' ↦ divisorPolyPRat s' x) s :=
  differentiableAt_left_of_uncurry (differentiableAt_uncurry_divisorPolyPRat hs hden)

/-- Joint complex differentiability of `(s, x) ↦ divisorPolyQRat s x` outside $s = 1$ and
$x + (1 - x)\,\zeta(s) = 0$. -/
theorem differentiableAt_uncurry_divisorPolyQRat {s x : ℂ} (hs : s ≠ 1)
    (hden : x + (1 - x) * riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ divisorPolyQRat p.1 p.2) (s, x) :=
  differentiableAt_fun_div ((differentiableAt_zeta_fst hs).fun_sub (differentiableAt_const 1))
    (differentiableAt_snd.fun_add (((differentiableAt_const 1).fun_sub
      differentiableAt_snd).fun_mul (differentiableAt_zeta_fst hs))) hden

/-- Complex differentiability of `s ↦ divisorPolyQRat s x` outside $s = 1$ and
$x + (1 - x)\,\zeta(s) = 0$. -/
theorem differentiableAt_divisorPolyQRat_left {s x : ℂ} (hs : s ≠ 1)
    (hden : x + (1 - x) * riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (fun s' ↦ divisorPolyQRat s' x) s :=
  differentiableAt_left_of_uncurry (differentiableAt_uncurry_divisorPolyQRat hs hden)

/-- Joint complex differentiability of `(s, x) ↦ divisorPolyPShiftRat s x` outside $s = 1$ and
$1 + x - x\,\zeta(s) = 0$. -/
theorem differentiableAt_uncurry_divisorPolyPShiftRat {s x : ℂ} (hs : s ≠ 1)
    (hden : 1 + x - x * riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ divisorPolyPShiftRat p.1 p.2) (s, x) :=
  differentiableAt_fun_div (differentiableAt_snd.fun_add (((differentiableAt_const 1).fun_sub
    differentiableAt_snd).fun_mul (differentiableAt_zeta_fst hs)))
    (((differentiableAt_const 1).fun_add differentiableAt_snd).fun_sub
      (differentiableAt_snd.fun_mul (differentiableAt_zeta_fst hs))) hden

/-- Complex differentiability of `s ↦ divisorPolyPShiftRat s x` outside $s = 1$ and
$1 + x - x\,\zeta(s) = 0$. -/
theorem differentiableAt_divisorPolyPShiftRat_left {s x : ℂ} (hs : s ≠ 1)
    (hden : 1 + x - x * riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (fun s' ↦ divisorPolyPShiftRat s' x) s :=
  differentiableAt_left_of_uncurry (differentiableAt_uncurry_divisorPolyPShiftRat hs hden)

/-- Joint complex differentiability of `(s, x) ↦ divisorPolyQShiftRat s x` outside $s = 1$ and
$x + (1 - x)\,\zeta(s) = 0$. -/
theorem differentiableAt_uncurry_divisorPolyQShiftRat {s x : ℂ} (hs : s ≠ 1)
    (hden : x + (1 - x) * riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ divisorPolyQShiftRat p.1 p.2) (s, x) :=
  differentiableAt_fun_div ((differentiableAt_snd.fun_sub (differentiableAt_const 1)).fun_add
    (((differentiableAt_const 2).fun_sub differentiableAt_snd).fun_mul
      (differentiableAt_zeta_fst hs)))
    (differentiableAt_snd.fun_add (((differentiableAt_const 1).fun_sub
      differentiableAt_snd).fun_mul (differentiableAt_zeta_fst hs))) hden

/-- Complex differentiability of `s ↦ divisorPolyQShiftRat s x` outside $s = 1$ and
$x + (1 - x)\,\zeta(s) = 0$. -/
theorem differentiableAt_divisorPolyQShiftRat_left {s x : ℂ} (hs : s ≠ 1)
    (hden : x + (1 - x) * riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (fun s' ↦ divisorPolyQShiftRat s' x) s :=
  differentiableAt_left_of_uncurry (differentiableAt_uncurry_divisorPolyQShiftRat hs hden)

/-- Rational factorization identity $D_P = D_{P + e}\, D_Q$ away from the polar locus of $D_Q$. -/
theorem divisorPolyPRat_eq_mul {s x : ℂ} (hQ : x + (1 - x) * riemannZeta s ≠ 0) :
    divisorPolyPRat s x = divisorPolyPShiftRat s x * divisorPolyQRat s x := by
  simp only [divisorPolyPRat_apply, divisorPolyPShiftRat_apply, divisorPolyQRat_apply,
    div_eq_mul_inv]
  have h1 := mul_inv_cancel₀ hQ
  linear_combination -(riemannZeta s - 1) * (1 + x - x * riemannZeta s)⁻¹ * h1

/-- Rational product identity $D_{P + e}\, D_{Q + e} = 2\, D_P + 1$ away from the polar loci. -/
theorem divisorPolyPShiftRat_mul_divisorPolyQShiftRat {s x : ℂ}
    (hP : 1 + x - x * riemannZeta s ≠ 0) (hQ : x + (1 - x) * riemannZeta s ≠ 0) :
    divisorPolyPShiftRat s x * divisorPolyQShiftRat s x = 2 * divisorPolyPRat s x + 1 := by
  simp only [divisorPolyPShiftRat_apply, divisorPolyQShiftRat_apply, divisorPolyPRat_apply,
    div_eq_mul_inv]
  have h1 := mul_inv_cancel₀ hQ
  have h2 := mul_inv_cancel₀ hP
  linear_combination
    ((x - 1 + (2 - x) * riemannZeta s) * (1 + x - x * riemannZeta s)⁻¹) * h1 + h2

/-- Dirichlet-series factorization
$L(P(\cdot, x), s) = L(P(\cdot, x) + e, s)\, L(Q(\cdot, x), s)$ on the joint convergence domain. -/
theorem LSeries_divisorPolyP_eq_mul {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹)
    (hx1 : ‖x - 1‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeries ↗(divisorPolyP x) s =
      LSeries ↗(divisorPolyP x + 1) s * LSeries ↗(divisorPolyQ x) s := by
  rw [LSeries_divisorPolyP_eq_divisorPolyPRat hs hx,
    LSeries_divisorPolyP_add_one_eq_divisorPolyPShiftRat hs hx,
    LSeries_divisorPolyQ_eq_divisorPolyQRat hs hx1]
  exact divisorPolyPRat_eq_mul (add_one_sub_mul_riemannZeta_ne_zero hs hx1)

/-- Dirichlet-series product identity
$L(P(\cdot, x) + e, s)\, L(Q(\cdot, x) + e, s) = 2\, L(P(\cdot, x), s) + 1$ on the joint
convergence domain. -/
theorem LSeries_divisorPolyP_add_one_mul_divisorPolyQ_add_one {s x : ℂ} (hs : 1 < s.re)
    (hx : ‖x‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹)
    (hx1 : ‖x - 1‖ < ‖riemannZeta (s.re : ℂ) - 1‖⁻¹) :
    LSeries ↗(divisorPolyP x + 1) s * LSeries ↗(divisorPolyQ x + 1) s =
      2 * LSeries ↗(divisorPolyP x) s + 1 := by
  rw [LSeries_divisorPolyP_add_one_eq_divisorPolyPShiftRat hs hx,
    LSeries_divisorPolyQ_add_one_eq_divisorPolyQShiftRat hs hx1,
    LSeries_divisorPolyP_eq_divisorPolyPRat hs hx]
  exact divisorPolyPShiftRat_mul_divisorPolyQShiftRat
    (one_add_sub_mul_riemannZeta_ne_zero hs hx) (add_one_sub_mul_riemannZeta_ne_zero hs hx1)

end DirichletSeries


end Papers.arxiv_2610_13864
