module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "On a
   $_2F_1\big(\frac{1}{4}\big)$-identity due to Gosper", arXiv:2604.04799,
   https://arxiv.org/abs/2604.04799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2604_04799.GosperIntegral

/-!
# Analytic Continuation and Full Statement of Gosper's $_2F_1(1/4)$-Identity

This module extends the Beta-integral evaluation of Gosper's ${}_2F_1(1/4)$-identity from the
real convergence interval $b \in (1/2, 5/6)$ (`gosper_hypergeometric_quarter_of_mem_Ioo`) to all
complex and real parameters $b$ for which the lower parameter $5/2 - 2b$ avoids non-positive
integers, proved under standard Lean axioms:

1. **Unconditional power-series convergence at $z = 1/4$**: establishes `HasSum` for the Gauss
   hypergeometric series defining ${}_2F_1(1/2, b; 5/2 - 2b; 1/4)$ over $\mathbb{C}$ and
   $\mathbb{R}$.
2. **Domain geometry and holomorphy in $b$**: defines the non-pole domain
   `gosperDomain = {b : ℂ | ∀ n : ℕ, (5 / 2 - 2 * b) + n ≠ 0}`, proves it is open and
   preconnected, and proves complex analyticity (`AnalyticOnNhd`) of both sides of Gosper's
   identity on `gosperDomain` via locally uniform geometric series domination and entireness of
   $1 / \Gamma$.
3. **Full complex and real Gosper theorems and concrete specializations**: applies the identity
   principle around $b = 2/3 \in (1/2, 5/6)$ to obtain `theorem_gosper_complex` and
   `theorem_gosper_real`, together with concrete specializations at $b = 0$, $b = 3/2$, and
   $b = i$.

## Main declarations

* `Papers.«arxiv-2604.04799».hasSum_gosper_quarter_complex`
* `Papers.«arxiv-2604.04799».hasSum_gosper_quarter_real`
* `Papers.«arxiv-2604.04799».gosperDomain`
* `Papers.«arxiv-2604.04799».isOpen_gosperDomain`
* `Papers.«arxiv-2604.04799».isPreconnected_gosperDomain`
* `Papers.«arxiv-2604.04799».analyticOnNhd_gosper_lhs`
* `Papers.«arxiv-2604.04799».analyticOnNhd_gosper_rhs`
* `Papers.«arxiv-2604.04799».theorem_gosper_complex`
* `Papers.«arxiv-2604.04799».theorem_gosper_real`
* `Papers.«arxiv-2604.04799».gosper_at_zero`
* `Papers.«arxiv-2604.04799».gosper_at_three_halves`
* `Papers.«arxiv-2604.04799».gosper_witness_complex_I`

## Source correspondence

* `main.tex` (`arXiv:2604.04799v2`, Section 3):
  - Eq. (13) (`\label{mainGosper}`) and Theorem 1 (`\label{theoremGosper}`):
    `theorem_gosper_complex`, `theorem_gosper_real`, `hasSum_gosper_quarter_complex`,
    `hasSum_gosper_quarter_real`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04799

open Filter Finset Metric Polynomial Set
open scoped Nat Topology

/-! ### 1. Series Convergence at $z = 1/4$ -/

/-- Unconditional convergence of the Gauss hypergeometric series for
`₂F₁(1/2, b; 5/2 - 2b; 1/4)` at `b : ℂ`. -/
theorem hasSum_gosper_quarter_complex (b : ℂ) :
    HasSum
      (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient (1 / 2 : ℂ) b (5 / 2 - 2 * b) n * (1 / 4 : ℂ) ^ n)
      (₂F₁ (1 / 2 : ℂ) b (5 / 2 - 2 * b) (1 / 4)) :=
  hasSum_ordinaryHypergeometric (1 / 2 : ℂ) b (5 / 2 - 2 * b) (by norm_num : ‖(1 / 4 : ℂ)‖ < 1)

/-- Unconditional convergence of the Gauss hypergeometric series for
`₂F₁(1/2, b; 5/2 - 2b; 1/4)` at `b : ℝ`. -/
theorem hasSum_gosper_quarter_real (b : ℝ) :
    HasSum
      (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (5 / 2 - 2 * b) n * (1 / 4 : ℝ) ^ n)
      (₂F₁ (1 / 2 : ℝ) b (5 / 2 - 2 * b) (1 / 4)) :=
  hasSum_ordinaryHypergeometric (1 / 2 : ℝ) b (5 / 2 - 2 * b) (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)

/-! ### 2. Geometry of the Non-Pole Parameter Domain -/

/-- Complex parameter domain `{b : ℂ | ∀ n : ℕ, (5 / 2 - 2 * b) + n ≠ 0}` on which the lower
parameter `5 / 2 - 2 * b` avoids all non-positive integers. -/
def gosperDomain : Set ℂ :=
  {b : ℂ | ∀ n : ℕ, (5 / 2 - 2 * b) + n ≠ 0}

/-- Definitional unfolding of `gosperDomain`. -/
theorem gosperDomain_def :
    gosperDomain = {b : ℂ | ∀ n : ℕ, (5 / 2 - 2 * b) + n ≠ 0} := by
  rfl

/-- Membership characterization for `gosperDomain`. -/
@[simp, grind =]
theorem mem_gosperDomain_iff {b : ℂ} :
    b ∈ gosperDomain ↔ ∀ n : ℕ, (5 / 2 - 2 * b) + n ≠ 0 := by
  rfl

private lemma mem_gosperDomain_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) :
    w ∈ gosperDomain := by
  intro n h
  have him : ((5 / 2 - 2 * w) + (n : ℂ)).im = 0 := by rw [h, Complex.zero_im]
  have h52 : ((5 / 2 : ℂ).im) = 0 := by norm_num
  have h2re : ((2 : ℂ).re) = 2 := by norm_num
  have h2im : ((2 : ℂ).im) = 0 := by norm_num
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.natCast_im,
    h52, h2re, h2im] at him
  exact hw (by linarith)

private lemma mem_gosperDomain_of_re_lt {w : ℂ} (hw : w.re < 5 / 4) :
    w ∈ gosperDomain := by
  intro n h
  have hre : ((5 / 2 - 2 * w) + (n : ℂ)).re = 0 := by rw [h, Complex.zero_re]
  have h52 : ((5 / 2 : ℂ).re) = 5 / 2 := by norm_num
  have h2re : ((2 : ℂ).re) = 2 := by norm_num
  have h2im : ((2 : ℂ).im) = 0 := by norm_num
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.natCast_re,
    h52, h2re, h2im] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Uniform local ball around any `b₀ ∈ gosperDomain` avoiding all poles and controlling
large-index Pochhammer ratios. -/
private lemma exists_ball_gosperDomain_bounds {b₀ : ℂ} (hb₀ : b₀ ∈ gosperDomain) :
    let M : ℕ := 5 * (Nat.ceil ‖b₀‖ + 2) + 6
    ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ),
      r ≤ 1 / 4 ∧
      ball b₀ r ⊆ gosperDomain ∧
      (∀ b ∈ ball b₀ r, ∀ k < M, δ ≤ ‖(5 / 2 - 2 * b) + (k : ℂ)‖) ∧
      (∀ b ∈ ball b₀ r, ∀ j ≥ M,
        1 ≤ ‖(5 / 2 - 2 * b) + (j : ℂ)‖ ∧
          ‖b + (j : ℂ)‖ ≤ 2 * ‖(5 / 2 - 2 * b) + (j : ℂ)‖) := by
  intro M
  have hM_pos : 0 < M := by positivity
  obtain ⟨k₀, _, hk₀_min⟩ :=
    exists_min_image (range M) (fun k : ℕ ↦ ‖(5 / 2 - 2 * b₀) + (k : ℂ)‖)
      (nonempty_range_iff.mpr hM_pos.ne')
  set δ₀ : ℝ := ‖(5 / 2 - 2 * b₀) + (k₀ : ℂ)‖
  have hδ₀_pos : 0 < δ₀ := norm_pos_iff.mpr (hb₀ k₀)
  let r : ℝ := min (1 / 4) (δ₀ / 4)
  have hsmall : ∀ b ∈ ball b₀ r, ∀ k < M, δ₀ / 2 ≤ ‖(5 / 2 - 2 * b) + (k : ℂ)‖ := by
    intro b hb k hk
    rw [mem_ball, dist_eq_norm] at hb
    have hbr : ‖b - b₀‖ < δ₀ / 4 := hb.trans_le (min_le_right _ _)
    have hk_le : δ₀ ≤ ‖(5 / 2 - 2 * b₀) + (k : ℂ)‖ := hk₀_min k (mem_range.mpr hk)
    have hdiff : ((5 / 2 - 2 * b₀) + (k : ℂ)) - ((5 / 2 - 2 * b) + (k : ℂ)) = 2 * (b - b₀) := by
      ring
    have htri := norm_sub_norm_le ((5 / 2 - 2 * b₀) + (k : ℂ)) ((5 / 2 - 2 * b) + (k : ℂ))
    rw [hdiff, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
    linarith
  have hlarge : ∀ b ∈ ball b₀ r, ∀ j ≥ M,
      1 ≤ ‖(5 / 2 - 2 * b) + (j : ℂ)‖ ∧ ‖b + (j : ℂ)‖ ≤ 2 * ‖(5 / 2 - 2 * b) + (j : ℂ)‖ := by
    intro b hb j hj
    rw [mem_ball, dist_eq_norm] at hb
    have hbr : ‖b - b₀‖ < 1 / 4 := hb.trans_le (min_le_left _ _)
    have hb_norm : ‖b‖ < (Nat.ceil ‖b₀‖ : ℝ) + 1 / 4 := by
      have h1 : ‖b‖ ≤ ‖b - b₀‖ + ‖b₀‖ := by simpa [sub_add_cancel] using norm_add_le (b - b₀) b₀
      linarith [Nat.le_ceil ‖b₀‖]
    have hj_cast : (5 : ℝ) * ((Nat.ceil ‖b₀‖ : ℝ) + 2) + 6 ≤ (j : ℝ) := by exact_mod_cast hj
    have hceil_nn : (0 : ℝ) ≤ (Nat.ceil ‖b₀‖ : ℝ) := Nat.cast_nonneg _
    have hden_lb : (j : ℝ) + 2 - 2 * (Nat.ceil ‖b₀‖ : ℝ) ≤ ‖(5 / 2 - 2 * b) + (j : ℂ)‖ := by
      have hre : (j : ℝ) + 2 - 2 * (Nat.ceil ‖b₀‖ : ℝ) ≤ ((5 / 2 - 2 * b) + (j : ℂ)).re := by
        have hbre : b.re ≤ ‖b‖ := Complex.re_le_norm b
        have h52 : ((5 / 2 : ℂ).re) = 5 / 2 := by norm_num
        have h2re : ((2 : ℂ).re) = 2 := by norm_num
        have h2im : ((2 : ℂ).im) = 0 := by norm_num
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.natCast_re,
          h52, h2re, h2im]
        linarith
      exact hre.trans (Complex.re_le_norm _)
    have hnum_ub : ‖b + (j : ℂ)‖ ≤ (j : ℝ) + (Nat.ceil ‖b₀‖ : ℝ) + 1 / 4 := by
      have h1 := norm_add_le b (j : ℂ)
      rw [Complex.norm_natCast] at h1
      linarith
    exact ⟨by linarith, by linarith⟩
  refine ⟨r, by positivity, δ₀ / 2, by positivity, min_le_left _ _, ?_, hsmall, hlarge⟩
  intro b hb n
  by_cases hn : n < M
  · exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hsmall b hb n hn))
  · exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hlarge b hb n (le_of_not_gt hn)).1)

/-- The non-pole parameter domain `gosperDomain` is open in `ℂ`. -/
theorem isOpen_gosperDomain : IsOpen gosperDomain := by
  rw [Metric.isOpen_iff]
  intro b₀ hb₀
  obtain ⟨r, hr, _, _, _, hsub, _, _⟩ := exists_ball_gosperDomain_bounds hb₀
  exact ⟨r, hr, hsub⟩

private lemma joinedIn_gosperDomain_I {b : ℂ} (hb : b ∈ gosperDomain) :
    JoinedIn gosperDomain b Complex.I := by
  by_cases hbim : 0 ≤ b.im
  · have hseg1 : segment ℝ b (b + Complex.I) ⊆ gosperDomain := by
      rintro z ⟨u, v, hu, hv, huv, rfl⟩
      rcases hv.eq_or_lt with rfl | hv_pos
      · simp only [add_zero] at huv; simpa [huv] using hb
      · apply mem_gosperDomain_of_im_ne_zero
        have him : (u • b + v • (b + Complex.I)).im = b.im + v := by
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_im]
          linear_combination b.im * huv
        linarith
    have hseg2 : segment ℝ (b + Complex.I) Complex.I ⊆ gosperDomain := by
      rintro z ⟨u, v, hu, _, huv, rfl⟩
      apply mem_gosperDomain_of_im_ne_zero
      have him : (u • (b + Complex.I) + v • Complex.I).im = u * b.im + 1 := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_im]
        linear_combination huv
      linarith [mul_nonneg hu hbim]
    exact (JoinedIn.of_segment_subset hseg1).trans (JoinedIn.of_segment_subset hseg2)
  · push Not at hbim
    have hseg1 : segment ℝ b (-Complex.I) ⊆ gosperDomain := by
      rintro z ⟨u, v, hu, hv, huv, rfl⟩
      apply mem_gosperDomain_of_im_ne_zero
      have him : (u • b + v • (-Complex.I)).im = u * b.im - v := by
        simp only [Complex.add_im, Complex.neg_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_im]
        ring
      rcases hu.eq_or_lt with rfl | hu_pos
      · simp only [zero_add] at huv; linarith
      · linarith [mul_neg_of_pos_of_neg hu_pos hbim]
    have hseg2 : segment ℝ (-Complex.I) Complex.I ⊆ gosperDomain := by
      rintro z ⟨u, v, _, _, _, rfl⟩
      apply mem_gosperDomain_of_re_lt
      have hre : (u • (-Complex.I) + v • Complex.I).re = 0 := by
        simp only [Complex.add_re, Complex.neg_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re]
        ring
      linarith
    exact (JoinedIn.of_segment_subset hseg1).trans (JoinedIn.of_segment_subset hseg2)

/-- The non-pole parameter domain `gosperDomain` is preconnected. -/
theorem isPreconnected_gosperDomain : IsPreconnected gosperDomain := by
  have hpath : IsPathConnected gosperDomain := by
    rw [isPathConnected_iff]
    refine ⟨⟨Complex.I, mem_gosperDomain_of_im_ne_zero (by simp)⟩, fun x hx y hy ↦ ?_⟩
    exact (joinedIn_gosperDomain_I hx).trans (joinedIn_gosperDomain_I hy).symm
  exact hpath.isConnected.isPreconnected

/-! ### 3. Complex Analyticity on `gosperDomain` -/

private lemma ascPochhammer_eval_eq_prod {R : Type*} [CommSemiring R] (n : ℕ) (s : R) :
    (ascPochhammer R n).eval s = ∏ j ∈ range n, (s + (j : R)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, prod_range_succ, ih]

private lemma differentiable_eval_ascPochhammer (n : ℕ) :
    Differentiable ℂ (fun w : ℂ ↦ (ascPochhammer ℂ n).eval w) := by
  induction n with
  | zero =>
    have h0 : (fun w : ℂ ↦ (ascPochhammer ℂ 0).eval w) = fun _ ↦ 1 := by ext w; simp
    exact h0 ▸ differentiable_const 1
  | succ n ih =>
    have hsucc : (fun w : ℂ ↦ (ascPochhammer ℂ (n + 1)).eval w) =
        fun w : ℂ ↦ (ascPochhammer ℂ n).eval w * (w + (n : ℂ)) := by
      ext w; exact ascPochhammer_succ_eval n w
    exact hsucc ▸ ih.mul (differentiable_id.add (differentiable_const _))

private def gosperTerm (n : ℕ) (b : ℂ) : ℂ :=
  ordinaryHypergeometricCoefficient (1 / 2 : ℂ) b (5 / 2 - 2 * b) n * (1 / 4 : ℂ) ^ n

private lemma gosperTerm_zero (b : ℂ) : gosperTerm 0 b = 1 := by
  simp [gosperTerm, ordinaryHypergeometricCoefficient]

private lemma gosperTerm_succ (n : ℕ) (b : ℂ) :
    gosperTerm (n + 1) b =
      gosperTerm n b *
        (((1 / 2 : ℂ) + n) / ((n : ℂ) + 1) *
          ((b + n) / ((5 / 2 - 2 * b) + n)) * (1 / 4 : ℂ)) := by
  simp only [gosperTerm, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, mul_inv,
    div_eq_mul_inv]
  ring

private lemma differentiableOn_gosperTerm (n : ℕ) {U : Set ℂ} (hU : U ⊆ gosperDomain) :
    DifferentiableOn ℂ (gosperTerm n) U := by
  intro b hb
  refine DifferentiableAt.differentiableWithinAt ?_
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ (ascPochhammer ℂ n).eval w) b :=
    differentiable_eval_ascPochhammer n b
  have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ 5 / 2 - 2 * w) b :=
    (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
  have hden_val :
      DifferentiableAt ℂ (fun w : ℂ ↦ (ascPochhammer ℂ n).eval (5 / 2 - 2 * w)) b := by
    change DifferentiableAt ℂ
      ((fun w : ℂ ↦ (ascPochhammer ℂ n).eval w) ∘ fun w : ℂ ↦ 5 / 2 - 2 * w) b
    exact (differentiable_eval_ascPochhammer n (5 / 2 - 2 * b)).comp b hlin
  have hden_ne : (ascPochhammer ℂ n).eval (5 / 2 - 2 * b) ≠ 0 := by
    rw [ascPochhammer_eval_eq_prod]
    exact prod_ne_zero_iff.mpr fun j _ ↦ hU hb j
  have hden : DifferentiableAt ℂ (fun w : ℂ ↦ ((ascPochhammer ℂ n).eval (5 / 2 - 2 * w))⁻¹) b :=
    hden_val.inv hden_ne
  change DifferentiableAt ℂ
    (fun w : ℂ ↦ ((n !⁻¹ : ℂ) * (ascPochhammer ℂ n).eval (1 / 2 : ℂ) *
      (ascPochhammer ℂ n).eval w * ((ascPochhammer ℂ n).eval (5 / 2 - 2 * w))⁻¹) *
      (1 / 4 : ℂ) ^ n) b
  exact (((differentiableAt_const _).mul hnum).mul hden).mul (differentiableAt_const _)

/-- Complex analyticity of the hypergeometric left-hand side
`b ↦ ₂F₁(1/2, b; 5/2 - 2b; 1/4)` on `gosperDomain`. -/
theorem analyticOnNhd_gosper_lhs :
    AnalyticOnNhd ℂ (fun b : ℂ ↦ ₂F₁ (1 / 2 : ℂ) b (5 / 2 - 2 * b) (1 / 4 : ℂ)) gosperDomain := by
  refine DifferentiableOn.analyticOnNhd (fun b₀ hb₀ ↦ ?_) isOpen_gosperDomain
  obtain ⟨r, hr, δ, hδ, hr_le, hsub, hsmall, hlarge⟩ := exists_ball_gosperDomain_bounds hb₀
  set M : ℕ := 5 * (Nat.ceil ‖b₀‖ + 2) + 6
  set B : ℝ := max 1 ((‖b₀‖ + 1 / 4 + (M : ℝ)) / δ)
  have hB1 : 1 ≤ B := le_max_left _ _
  have h2B1 : 1 ≤ 2 * B := by linarith
  have hstep_norm : ∀ b ∈ ball b₀ r, ∀ n : ℕ,
      ‖gosperTerm (n + 1) b‖ ≤
        ‖gosperTerm n b‖ * (‖b + (n : ℂ)‖ / ‖(5 / 2 - 2 * b) + (n : ℂ)‖ * (1 / 4)) := by
    intro b _ n
    rw [gosperTerm_succ, norm_mul, norm_mul, norm_mul, norm_div, norm_div]
    have hhalf_le : ‖(1 / 2 : ℂ) + (n : ℂ)‖ / ‖(n : ℂ) + 1‖ ≤ 1 := by
      rw [show (1 / 2 : ℂ) + (n : ℂ) = (((1 / 2 : ℝ) + n : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by positivity),
        show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    rw [show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    have hnn : 0 ≤ ‖b + (n : ℂ)‖ / ‖(5 / 2 - 2 * b) + (n : ℂ)‖ := by positivity
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hnn hhalf_le) (by norm_num)
  have hbound_min : ∀ b ∈ ball b₀ r, ∀ n : ℕ,
      ‖gosperTerm n b‖ ≤ (2 * B) ^ min n M * (1 / 2 : ℝ) ^ n := by
    intro b hb n
    induction n with
    | zero => simp [gosperTerm_zero]
    | succ n ih =>
      have hst := hstep_norm b hb n
      by_cases hn : n < M
      · rw [min_eq_left (Nat.succ_le_of_lt hn)]
        rw [min_eq_left hn.le] at ih
        have hbn : ‖b + (n : ℂ)‖ ≤ ‖b₀‖ + 1 / 4 + (M : ℝ) := by
          have hbr : ‖b - b₀‖ < 1 / 4 :=
            lt_of_lt_of_le (by simpa [dist_eq_norm] using hb) hr_le
          have hb_norm : ‖b‖ ≤ ‖b - b₀‖ + ‖b₀‖ := by
            simpa [sub_add_cancel] using norm_add_le (b - b₀) b₀
          have h1 := norm_add_le b (n : ℂ)
          rw [Complex.norm_natCast] at h1
          have hnM : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hn.le
          linarith
        have hrat : ‖b + (n : ℂ)‖ / ‖(5 / 2 - 2 * b) + (n : ℂ)‖ ≤ B :=
          (div_le_div₀ (by positivity) hbn hδ (hsmall b hb n hn)).trans (le_max_right _ _)
        have h1 : ‖gosperTerm (n + 1) b‖ ≤ ‖gosperTerm n b‖ * ((2 * B) * (1 / 2)) :=
          hst.trans (mul_le_mul_of_nonneg_left (by nlinarith [hB1]) (norm_nonneg _))
        calc ‖gosperTerm (n + 1) b‖
            ≤ ((2 * B) ^ n * (1 / 2 : ℝ) ^ n) * ((2 * B) * (1 / 2)) :=
              h1.trans (mul_le_mul_of_nonneg_right ih (by positivity))
          _ = (2 * B) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) := by ring
      · have hMn : M ≤ n := le_of_not_gt hn
        rw [min_eq_right (hMn.trans (Nat.le_succ n))]
        rw [min_eq_right hMn] at ih
        obtain ⟨hd1, hrat2⟩ := hlarge b hb n hMn
        have hrat : ‖b + (n : ℂ)‖ / ‖(5 / 2 - 2 * b) + (n : ℂ)‖ ≤ 2 :=
          (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd1)).mpr (by linarith)
        have h1 : ‖gosperTerm (n + 1) b‖ ≤ ‖gosperTerm n b‖ * (1 / 2) :=
          hst.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
        calc ‖gosperTerm (n + 1) b‖
            ≤ ((2 * B) ^ M * (1 / 2 : ℝ) ^ n) * (1 / 2) :=
              h1.trans (mul_le_mul_of_nonneg_right ih (by positivity))
          _ = (2 * B) ^ M * (1 / 2 : ℝ) ^ (n + 1) := by ring
  have hsum : Summable (fun n : ℕ ↦ (2 * B) ^ M * (1 / 2 : ℝ) ^ n) :=
    summable_geometric_two.mul_left ((2 * B) ^ M)
  have hdiff_ball : DifferentiableOn ℂ (fun b : ℂ ↦ ∑' n : ℕ, gosperTerm n b) (ball b₀ r) :=
    Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun n ↦ differentiableOn_gosperTerm n hsub) isOpen_ball fun n b hb ↦ by
        refine (hbound_min b hb n).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact pow_le_pow_right₀ h2B1 (min_le_right n M)
  have htsum_eq : (fun b : ℂ ↦ ∑' n : ℕ, gosperTerm n b) =
      fun b : ℂ ↦ ₂F₁ (1 / 2 : ℂ) b (5 / 2 - 2 * b) (1 / 4 : ℂ) := by
    ext b; exact (hasSum_gosper_quarter_complex b).tsum_eq
  rw [htsum_eq] at hdiff_ball
  exact (hdiff_ball.differentiableAt (ball_mem_nhds b₀ hr)).differentiableWithinAt

/-- Complex analyticity of the Gamma closed form on `gosperDomain`. -/
theorem analyticOnNhd_gosper_rhs :
    AnalyticOnNhd ℂ
      (fun b : ℂ ↦
        ((2 : ℂ) ^ (2 * b) * (Real.sqrt Real.pi : ℂ) / 3) *
          (Complex.Gamma (5 / 2 - 2 * b) / Complex.Gamma (3 / 2 - b) ^ 2))
      gosperDomain := by
  refine DifferentiableOn.analyticOnNhd (fun b hb ↦ ?_) isOpen_gosperDomain
  refine DifferentiableAt.differentiableWithinAt ?_
  have hfun :
      (fun w : ℂ ↦
        ((2 : ℂ) ^ (2 * w) * (Real.sqrt Real.pi : ℂ) / 3) *
          (Complex.Gamma (5 / 2 - 2 * w) / Complex.Gamma (3 / 2 - w) ^ 2)) =
      fun w : ℂ ↦
        ((2 : ℂ) ^ (2 * w) * ((Real.sqrt Real.pi : ℂ) / 3)) *
          (Complex.Gamma (5 / 2 - 2 * w) * ((Complex.Gamma (3 / 2 - w))⁻¹) ^ 2) := by
    ext w; rw [div_eq_mul_inv, inv_pow]; ring
  rw [hfun]
  have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ (2 : ℂ) ^ (2 * w)) b :=
    ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id).const_cpow (Or.inl two_ne_zero)
  have hGnum : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (5 / 2 - 2 * w)) b := by
    have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ 5 / 2 - 2 * w) b :=
      (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
    refine (Complex.differentiableAt_Gamma (5 / 2 - 2 * b) ?_).comp b hlin
    intro m hm; exact hb m (by linear_combination hm)
  have hGinv : DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma (3 / 2 - w))⁻¹) b := by
    have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ 3 / 2 - w) b :=
      (differentiableAt_const _).sub differentiableAt_id
    exact (Complex.differentiable_one_div_Gamma (3 / 2 - b)).comp b hlin
  exact (hpow.mul (differentiableAt_const _)).mul (hGnum.mul (hGinv.pow 2))

/-! ### 4. Full Complex and Real Gosper Identities -/

private lemma gosper_lhs_ofReal (b : ℝ) :
    ₂F₁ (1 / 2 : ℂ) (b : ℂ) (5 / 2 - 2 * (b : ℂ)) (1 / 4 : ℂ) =
      ((₂F₁ (1 / 2 : ℝ) b (5 / 2 - 2 * b) (1 / 4 : ℝ) : ℝ) : ℂ) := by
  have hreal := Complex.hasSum_ofReal.mpr (hasSum_gosper_quarter_real b)
  have hterm :
      (fun n : ℕ ↦
        ((ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (5 / 2 - 2 * b) n *
          (1 / 4 : ℝ) ^ n : ℝ) : ℂ)) =
      fun n : ℕ ↦
        ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (b : ℂ) (5 / 2 - 2 * (b : ℂ)) n *
          (1 / 4 : ℂ) ^ n := by
    ext n
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_eq_prod]
    push_cast; rfl
  rw [hterm] at hreal
  exact (hasSum_gosper_quarter_complex (b : ℂ)).unique hreal

private lemma gosper_rhs_ofReal (b : ℝ) :
    ((2 : ℂ) ^ (2 * (b : ℂ)) * (Real.sqrt Real.pi : ℂ) / 3) *
        (Complex.Gamma (5 / 2 - 2 * (b : ℂ)) / Complex.Gamma (3 / 2 - (b : ℂ)) ^ 2) =
      ((((2 : ℝ) ^ (2 * b) * Real.sqrt Real.pi / 3) *
        (Real.Gamma (5 / 2 - 2 * b) / Real.Gamma (3 / 2 - b) ^ 2) : ℝ) : ℂ) := by
  have hpow : (((2 : ℝ) ^ (2 * b) : ℝ) : ℂ) = (2 : ℂ) ^ (2 * (b : ℂ)) := by
    simpa using Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2) (2 * b)
  have hG1 : ((Real.Gamma (5 / 2 - 2 * b) : ℝ) : ℂ) = Complex.Gamma (5 / 2 - 2 * (b : ℂ)) := by
    simpa using (Complex.Gamma_ofReal (5 / 2 - 2 * b)).symm
  have hG2 : ((Real.Gamma (3 / 2 - b) : ℝ) : ℂ) = Complex.Gamma (3 / 2 - (b : ℂ)) := by
    simpa using (Complex.Gamma_ofReal (3 / 2 - b)).symm
  push_cast
  rw [hpow, hG1, hG2]

/-- Complex Gosper identity for `₂F₁(1/2, b; 5/2 - 2b; 1/4)` valid for all `b : ℂ` whose lower
parameter `5 / 2 - 2 * b` avoids non-positive integers. -/
theorem theorem_gosper_complex {b : ℂ} (hb : ∀ n : ℕ, (5 / 2 - 2 * b) + n ≠ 0) :
    ₂F₁ (1 / 2 : ℂ) b (5 / 2 - 2 * b) (1 / 4) =
      ((2 : ℂ) ^ (2 * b) * (Real.sqrt Real.pi : ℂ) / 3) *
        (Complex.Gamma (5 / 2 - 2 * b) / Complex.Gamma (3 / 2 - b) ^ 2) := by
  have hz₀ : (2 / 3 : ℂ) ∈ gosperDomain := mem_gosperDomain_of_re_lt (by norm_num)
  have hfreq :
      ∃ᶠ z in 𝓝[≠] (2 / 3 : ℂ),
        ₂F₁ (1 / 2 : ℂ) z (5 / 2 - 2 * z) (1 / 4 : ℂ) =
          ((2 : ℂ) ^ (2 * z) * (Real.sqrt Real.pi : ℂ) / 3) *
            (Complex.Gamma (5 / 2 - 2 * z) / Complex.Gamma (3 / 2 - z) ^ 2) := by
    rw [Filter.frequently_iff]
    intro S hS
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hS
    set δ : ℝ := min (ε / 2) (1 / 12)
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_le : δ ≤ 1 / 12 := min_le_right _ _
    set t : ℝ := 2 / 3 + δ with ht_def
    have ht_ball : (t : ℂ) ∈ ball (2 / 3 : ℂ) ε ∩ {(2 / 3 : ℂ)}ᶜ := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm,
          show (t : ℂ) - (2 / 3 : ℂ) = (δ : ℂ) by rw [ht_def]; push_cast; ring,
          Complex.norm_of_nonneg hδ_pos.le]
        exact hδ_lt_ε
      · simp only [mem_compl_iff, mem_singleton_iff]
        intro heq
        have htr : t = 2 / 3 := Complex.ofReal_injective (by simpa using heq)
        linarith [ht_def]
    refine ⟨(t : ℂ), hsub ht_ball, ?_⟩
    rw [gosper_lhs_ofReal, gosper_rhs_ofReal,
      gosper_hypergeometric_quarter_of_mem_Ioo (by linarith [ht_def]) (by linarith [ht_def])]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_gosper_lhs analyticOnNhd_gosper_rhs isPreconnected_gosperDomain hz₀ hfreq hb

/-- Real Gosper identity for `₂F₁(1/2, b; 5/2 - 2b; 1/4)` valid for all `b : ℝ` whose lower
parameter `5 / 2 - 2 * b` avoids non-positive integers. -/
theorem theorem_gosper_real {b : ℝ} (hb : ∀ n : ℕ, (5 / 2 - 2 * b) + n ≠ 0) :
    ₂F₁ (1 / 2 : ℝ) b (5 / 2 - 2 * b) (1 / 4) =
      ((2 : ℝ) ^ (2 * b) * Real.sqrt Real.pi / 3) *
        (Real.Gamma (5 / 2 - 2 * b) / Real.Gamma (3 / 2 - b) ^ 2) := by
  have hbc : ∀ n : ℕ, (5 / 2 - 2 * (b : ℂ)) + (n : ℂ) ≠ 0 := by
    intro n hn
    exact hb n (Complex.ofReal_injective (by push_cast; simpa using hn))
  have h := theorem_gosper_complex hbc
  rw [gosper_lhs_ofReal, gosper_rhs_ofReal] at h
  exact Complex.ofReal_injective h

/-! ### 5. Concrete Evaluations and Non-Vacuity Witnesses -/

/-- Evaluation of Gosper's hypergeometric series at `b = 0`. -/
theorem gosper_at_zero :
    ₂F₁ (1 / 2 : ℝ) 0 (5 / 2) (1 / 4 : ℝ) = 1 := by
  have hs := hasSum_gosper_quarter_real 0
  rw [show (5 / 2 : ℝ) - 2 * 0 = 5 / 2 by ring] at hs
  have hterm :
      (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 0 (5 / 2) n * (1 / 4 : ℝ) ^ n) =
      fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ordinaryHypergeometricCoefficient]
    · simp [ordinaryHypergeometricCoefficient, ascPochhammer_ne_zero_eval_zero (S := ℝ) hn, hn]
  rw [hterm] at hs
  exact hs.unique (hasSum_ite_eq 0 (1 : ℝ))

/-- Evaluation of Gosper's hypergeometric series at `b = 3 / 2`, where `3 / 2 - b = 0` lies at a
pole of `Real.Gamma` so `(1 / Real.Gamma 0) ^ 2 = 0`. -/
theorem gosper_at_three_halves :
    ₂F₁ (1 / 2 : ℝ) (3 / 2) (-1 / 2) (1 / 4 : ℝ) = 0 := by
  have hb : ∀ n : ℕ, (5 / 2 - 2 * (3 / 2 : ℝ)) + n ≠ 0 := by
    intro n hn
    have h2n : (2 * n : ℝ) = 1 := by linarith
    have hnat : 2 * n = 1 := by exact_mod_cast h2n
    omega
  have h := theorem_gosper_real hb
  rw [show (5 / 2 : ℝ) - 2 * (3 / 2) = -1 / 2 by ring,
    show (3 / 2 : ℝ) - 3 / 2 = 0 by ring, Real.Gamma_zero] at h
  simpa using h

/-- Concrete non-real complex witness for `theorem_gosper_complex` at `b = Complex.I`. -/
theorem gosper_witness_complex_I :
    (∀ n : ℕ, (5 / 2 - 2 * Complex.I) + n ≠ 0) ∧
      ₂F₁ (1 / 2 : ℂ) Complex.I (5 / 2 - 2 * Complex.I) (1 / 4) =
        ((2 : ℂ) ^ (2 * Complex.I) * (Real.sqrt Real.pi : ℂ) / 3) *
          (Complex.Gamma (5 / 2 - 2 * Complex.I) /
            Complex.Gamma (3 / 2 - Complex.I) ^ 2) := by
  have hb : ∀ n : ℕ, (5 / 2 - 2 * Complex.I) + n ≠ 0 :=
    mem_gosperDomain_of_im_ne_zero (by simp)
  exact ⟨hb, theorem_gosper_complex hb⟩

end Papers.arxiv_2604_04799
