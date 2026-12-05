module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "The Heavy Chain PDE:
   Rapid Stabilization by Backstepping", arXiv:2609.14947 (v1),
   https://arxiv.org/abs/2609.14947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2609_14947.KernelPolynomials

import PaperLib.Analysis.OrthogonalPolynomials.MarkovCoeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Backstepping Kernel Series Estimates and Scaled Power-Series Kernels

Proves the $\sigma$-weighted energy norm recursion \eqref{eq:coeffrec} for the kernel polynomial
tuples $(a_n, b_n, c_n, d_n)$ constructed in `KernelPolynomials`, deduces rapid decay
$\|k_n\|_w \le M_R R^{-n}$ for every $R > 0$, establishes the Markov derivative,
weighted-to-$L^\infty$, global exponential growth, and singular divided-difference bounds
\eqref{eq:divdiff}, and constructs the scaled power-series kernels
$k^{\xi\xi}, k^{\xi\eta}, k^{\eta\xi}, k^{\eta\eta}(z, \sigma)$ \eqref{eq:scaledk} with $C^1$
regularity, diagonal values, and the scaled PDE system.

## Main declarations

- `weightedPolyNormSq`, `weightedPolyNorm`, `weightedTupleNormSq`, `weightedTupleNorm`,
  `kernelCoeffNorm`: weighted $L^2(\sigma\,d\sigma)$ norms matching \eqref{eq:Edef}.
- `kernelCoeffNorm_rec`, `kernelCoeffNorm_rec_exists`, `kernelCoeffNorm_rapid_decay`: weighted
  coefficient recursion \eqref{eq:coeffrec} and rapid decay $\|k_n\|_w \le M_R R^{-n}$.
- `abs_eval_derivative_le_two_mul_sq_Icc`, `abs_eval_derivative_le_four_mul_sq_Icc01`:
  rescaled A. A. Markov polynomial derivative bounds on $[-1, 1]$ and $[0, 1]$.
- `abs_eval_le_const_mul_sq_weightedPolyNorm`, `abs_eval_le_mul_exp_of_forall_abs_le_Icc`:
  weighted-to-$L^\infty$ bound on $[0, 1]$ and global V. A. Markov exponential growth bound.
- `polyABCD_abs_le_Icc_neg_one_one`, `polyABCD_rapid_decay_on_Icc`: uniform polynomial and
  derivative rapid-decay bounds on compact intervals $|\sigma| \le S$.
- `abs_div_sigma_add_polyA_polyB_le`, `abs_div_sigma_add_polyC_polyD_le`: singular
  divided-difference bounds \eqref{eq:divdiff} on $(0, 1]$.
- `scaledKXX`, `scaledKXY`, `scaledKYX`, `scaledKYY`: scaled power-series kernels
  \eqref{eq:scaledk}, symmetries, `scaledK_branchcond`, termwise derivatives,
  `scaledK_contDiff_one`, `scaledK_eval_one`, and `scaledK_pde`.

## Source correspondence

- `\label{eq:Edef}`, `\label{eq:coeffrec}`: `weightedTupleNormSq`, `kernelCoeffNorm`,
  `kernelCoeffNorm_rec`, `kernelCoeffNorm_rapid_decay`.
- `\label{eq:divdiff}`: `abs_div_sigma_add_polyA_polyB_le`, `abs_div_sigma_add_polyC_polyD_le`.
- `\label{eq:scaledk}`, `\label{eq:branchcond}`, `\label{eq:symmlam}`, `\label{eq:symm}`:
  `scaledKXX`--`scaledKYY`, `scaledK_branchcond`, `scaledK_contDiff_one`, `scaledK_eval_one`,
  `scaledK_pde`.

## Formalization notes

None in this module (see `Papers/arxiv-2609.14947/Kernels.lean` for the weighted energy inequality
`\label{eq:Egron}` note).
-/

public section

noncomputable section

open Polynomial Real MeasureTheory Filter Topology
open scoped Polynomial

namespace Papers.arxiv_2609_14947

/-! ### Section 1: Weighted $L^2(\sigma\,d\sigma)$ Norms and Coefficient Recursion -/

/-- Weighted $L^2(\sigma\,d\sigma)$ quadratic form on $[0, 1]$ for a single polynomial. -/
@[expose] def weightedPolyNormSq (p : ℝ[X]) : ℝ := ∫ σ in (0 : ℝ)..1, σ * (p.eval σ) ^ 2
/-- Weighted $L^2(\sigma\,d\sigma)$ norm $\|p\|_w$ on $[0, 1]$. -/
@[expose] def weightedPolyNorm (p : ℝ[X]) : ℝ := Real.sqrt (weightedPolyNormSq p)

/-- Weighted $L^2(\sigma\,d\sigma)$ quadratic form for a $4$-tuple of functions on $[0, 1]$,
matching $\frac{1}{2} \int_0^1 \sigma(|f_1|^2 + |f_2|^2 + |f_3|^2 + |f_4|^2)\,d\sigma$
of \eqref{eq:Edef}. -/
@[expose] def weightedTupleNormSq (f₁ f₂ f₃ f₄ : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..1, σ * (f₁ σ ^ 2 + f₂ σ ^ 2 + f₃ σ ^ 2 + f₄ σ ^ 2)

/-- Unfolding formula for `weightedTupleNormSq`. -/
theorem weightedTupleNormSq_def (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    weightedTupleNormSq f₁ f₂ f₃ f₄ =
      (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..1, σ * (f₁ σ ^ 2 + f₂ σ ^ 2 + f₃ σ ^ 2 + f₄ σ ^ 2) := rfl

/-- Weighted $L^2(\sigma\,d\sigma)$ norm $\|(f_1, f_2, f_3, f_4)\|_w$ on $[0, 1]$. -/
@[expose] def weightedTupleNorm (f₁ f₂ f₃ f₄ : ℝ → ℝ) : ℝ :=
  Real.sqrt (weightedTupleNormSq f₁ f₂ f₃ f₄)

/-- Weighted norm $\|k_n\|_w$ of the order-$n$ kernel polynomial tuple $(a_n, b_n, c_n, d_n)$. -/
@[expose] def kernelCoeffNorm (n : ℕ) : ℝ :=
  weightedTupleNorm (fun σ ↦ (polyA n).eval σ) (fun σ ↦ (polyB n).eval σ)
    (fun σ ↦ (polyC n).eval σ) (fun σ ↦ (polyD n).eval σ)

theorem weightedPolyNormSq_nonneg (p : ℝ[X]) : 0 ≤ weightedPolyNormSq p :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hσ ↦ mul_nonneg hσ.1 (sq_nonneg _)
theorem weightedPolyNorm_nonneg (p : ℝ[X]) : 0 ≤ weightedPolyNorm p := Real.sqrt_nonneg _
theorem weightedTupleNormSq_nonneg {f₁ f₂ f₃ f₄ : ℝ → ℝ} :
    0 ≤ weightedTupleNormSq f₁ f₂ f₃ f₄ :=
  mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun _ hσ ↦
    mul_nonneg hσ.1 (by positivity))
theorem weightedTupleNorm_nonneg {f₁ f₂ f₃ f₄ : ℝ → ℝ} :
    0 ≤ weightedTupleNorm f₁ f₂ f₃ f₄ := Real.sqrt_nonneg _
theorem kernelCoeffNorm_nonneg (n : ℕ) : 0 ≤ kernelCoeffNorm n := weightedTupleNorm_nonneg

private lemma weighted_int_of_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    IntervalIntegrable (fun σ ↦ σ * f σ) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    (continuousOn_id.mul hf).integrableOn_Icc

private lemma weightedTuple_cauchy_schwarz {f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Icc 0 1)) (hf₂ : ContinuousOn f₂ (Set.Icc 0 1))
    (hf₃ : ContinuousOn f₃ (Set.Icc 0 1)) (hf₄ : ContinuousOn f₄ (Set.Icc 0 1))
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 1)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 1))
    (hg₃ : ContinuousOn g₃ (Set.Icc 0 1)) (hg₄ : ContinuousOn g₄ (Set.Icc 0 1)) :
    (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..1,
        σ * (f₁ σ * g₁ σ + f₂ σ * g₂ σ + f₃ σ * g₃ σ + f₄ σ * g₄ σ) ≤
      weightedTupleNorm f₁ f₂ f₃ f₄ * weightedTupleNorm g₁ g₂ g₃ g₄ := by
  let I := (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..1,
    σ * (f₁ σ * g₁ σ + f₂ σ * g₂ σ + f₃ σ * g₃ σ + f₄ σ * g₄ σ)
  have hf_int := weighted_int_of_cont ((((hf₁.fun_pow 2).fun_add (hf₂.fun_pow 2)).fun_add
    (hf₃.fun_pow 2)).fun_add (hf₄.fun_pow 2))
  have hg_int := weighted_int_of_cont ((((hg₁.fun_pow 2).fun_add (hg₂.fun_pow 2)).fun_add
    (hg₃.fun_pow 2)).fun_add (hg₄.fun_pow 2))
  have hfg_int := weighted_int_of_cont ((((hf₁.fun_mul hg₁).fun_add (hf₂.fun_mul hg₂)).fun_add
    (hf₃.fun_mul hg₃)).fun_add (hf₄.fun_mul hg₄))
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * weightedTupleNormSq f₁ f₂ f₃ f₄ + 2 * t * I +
      weightedTupleNormSq g₁ g₂ g₃ g₄ := fun t ↦ by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..1, σ * ((t * f₁ σ + g₁ σ) ^ 2 +
        (t * f₂ σ + g₂ σ) ^ 2 + (t * f₃ σ + g₃ σ) ^ 2 + (t * f₄ σ + g₄ σ) ^ 2) :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun _ hσ ↦
        mul_nonneg hσ.1 (by positivity))
    rw [show (fun σ : ℝ ↦ σ * ((t * f₁ σ + g₁ σ) ^ 2 + (t * f₂ σ + g₂ σ) ^ 2 +
          (t * f₃ σ + g₃ σ) ^ 2 + (t * f₄ σ + g₄ σ) ^ 2)) =
        fun σ ↦ t ^ 2 * (σ * (f₁ σ ^ 2 + f₂ σ ^ 2 + f₃ σ ^ 2 + f₄ σ ^ 2)) +
          2 * t * (σ * (f₁ σ * g₁ σ + f₂ σ * g₂ σ + f₃ σ * g₃ σ + f₄ σ * g₄ σ)) +
          σ * (g₁ σ ^ 2 + g₂ σ ^ 2 + g₃ σ ^ 2 + g₄ σ ^ 2) from funext fun _ ↦ by ring,
      intervalIntegral.integral_add ((hf_int.const_mul _).add (hfg_int.const_mul _)) hg_int,
      intervalIntegral.integral_add (hf_int.const_mul _) (hfg_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    dsimp [weightedTupleNormSq, I]; linarith
  have hdisc : I ^ 2 ≤ weightedTupleNormSq f₁ f₂ f₃ f₄ * weightedTupleNormSq g₁ g₂ g₃ g₄ := by
    rcases eq_or_lt_of_le (weightedTupleNormSq_nonneg (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (f₄ := f₄))
      with hA0 | hA_pos
    · rw [← hA0, zero_mul]; by_contra! hI
      have hIne : I ≠ 0 := fun h0 ↦ by rw [h0] at hI; norm_num at hI
      have hq := hquad (-(weightedTupleNormSq g₁ g₂ g₃ g₄ + 1) / (2 * I))
      rw [← hA0, show (-(weightedTupleNormSq g₁ g₂ g₃ g₄ + 1) / (2 * I)) ^ 2 * 0 +
        2 * (-(weightedTupleNormSq g₁ g₂ g₃ g₄ + 1) / (2 * I)) * I +
        weightedTupleNormSq g₁ g₂ g₃ g₄ = -1 by field_simp [hIne]; ring] at hq; linarith
    · have hq := hquad (-I / weightedTupleNormSq f₁ f₂ f₃ f₄)
      rw [show (-I / weightedTupleNormSq f₁ f₂ f₃ f₄) ^ 2 * weightedTupleNormSq f₁ f₂ f₃ f₄ +
        2 * (-I / weightedTupleNormSq f₁ f₂ f₃ f₄) * I + weightedTupleNormSq g₁ g₂ g₃ g₄ =
        weightedTupleNormSq g₁ g₂ g₃ g₄ - I ^ 2 / weightedTupleNormSq f₁ f₂ f₃ f₄ by
          field_simp [hA_pos.ne']; ring, sub_nonneg, div_le_iff₀ hA_pos] at hq; linarith
  calc I ≤ |I| := le_abs_self I
    _ = Real.sqrt (I ^ 2) := (Real.sqrt_sq_eq_abs I).symm
    _ ≤ Real.sqrt (weightedTupleNormSq f₁ f₂ f₃ f₄ * weightedTupleNormSq g₁ g₂ g₃ g₄) :=
        Real.sqrt_le_sqrt hdisc
    _ = weightedTupleNorm f₁ f₂ f₃ f₄ * weightedTupleNorm g₁ g₂ g₃ g₄ :=
        Real.sqrt_mul weightedTupleNormSq_nonneg _

private lemma weightedTuple_triangle {f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Icc 0 1)) (hf₂ : ContinuousOn f₂ (Set.Icc 0 1))
    (hf₃ : ContinuousOn f₃ (Set.Icc 0 1)) (hf₄ : ContinuousOn f₄ (Set.Icc 0 1))
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 1)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 1))
    (hg₃ : ContinuousOn g₃ (Set.Icc 0 1)) (hg₄ : ContinuousOn g₄ (Set.Icc 0 1)) :
    weightedTupleNorm (f₁ + g₁) (f₂ + g₂) (f₃ + g₃) (f₄ + g₄) ≤
      weightedTupleNorm f₁ f₂ f₃ f₄ + weightedTupleNorm g₁ g₂ g₃ g₄ := by
  have hf_int := weighted_int_of_cont ((((hf₁.fun_pow 2).fun_add (hf₂.fun_pow 2)).fun_add
    (hf₃.fun_pow 2)).fun_add (hf₄.fun_pow 2))
  have hg_int := weighted_int_of_cont ((((hg₁.fun_pow 2).fun_add (hg₂.fun_pow 2)).fun_add
    (hg₃.fun_pow 2)).fun_add (hg₄.fun_pow 2))
  have hfg_int := weighted_int_of_cont ((((hf₁.fun_mul hg₁).fun_add (hf₂.fun_mul hg₂)).fun_add
    (hf₃.fun_mul hg₃)).fun_add (hf₄.fun_mul hg₄))
  have hcs := weightedTuple_cauchy_schwarz hf₁ hf₂ hf₃ hf₄ hg₁ hg₂ hg₃ hg₄
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg weightedTupleNorm_nonneg weightedTupleNorm_nonneg, ?_⟩
  dsimp [weightedTupleNormSq]
  rw [show (fun σ : ℝ ↦ σ * ((f₁ σ + g₁ σ) ^ 2 + (f₂ σ + g₂ σ) ^ 2 +
        (f₃ σ + g₃ σ) ^ 2 + (f₄ σ + g₄ σ) ^ 2)) =
      fun σ ↦ σ * (f₁ σ ^ 2 + f₂ σ ^ 2 + f₃ σ ^ 2 + f₄ σ ^ 2) +
        2 * (σ * (f₁ σ * g₁ σ + f₂ σ * g₂ σ + f₃ σ * g₃ σ + f₄ σ * g₄ σ)) +
        σ * (g₁ σ ^ 2 + g₂ σ ^ 2 + g₃ σ ^ 2 + g₄ σ ^ 2) from funext fun _ ↦ by ring,
    intervalIntegral.integral_add (hf_int.add (hfg_int.const_mul _)) hg_int,
    intervalIntegral.integral_add hf_int (hfg_int.const_mul _),
    intervalIntegral.integral_const_mul]
  have hA := Real.sq_sqrt (weightedTupleNormSq_nonneg (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (f₄ := f₄))
  have hB := Real.sq_sqrt (weightedTupleNormSq_nonneg (f₁ := g₁) (f₂ := g₂) (f₃ := g₃) (f₄ := g₄))
  dsimp [weightedTupleNorm, weightedTupleNormSq] at hcs hA hB ⊢; nlinarith

private lemma weightedTuple_sum {ι : Type*} (s : Finset ι) (F₁ F₂ F₃ F₄ : ι → ℝ → ℝ)
    (hF₁ : ∀ i ∈ s, ContinuousOn (F₁ i) (Set.Icc 0 1))
    (hF₂ : ∀ i ∈ s, ContinuousOn (F₂ i) (Set.Icc 0 1))
    (hF₃ : ∀ i ∈ s, ContinuousOn (F₃ i) (Set.Icc 0 1))
    (hF₄ : ∀ i ∈ s, ContinuousOn (F₄ i) (Set.Icc 0 1)) :
    weightedTupleNorm (fun σ ↦ ∑ i ∈ s, F₁ i σ) (fun σ ↦ ∑ i ∈ s, F₂ i σ)
        (fun σ ↦ ∑ i ∈ s, F₃ i σ) (fun σ ↦ ∑ i ∈ s, F₄ i σ) ≤
      ∑ i ∈ s, weightedTupleNorm (F₁ i) (F₂ i) (F₃ i) (F₄ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedTupleNorm, weightedTupleNormSq]
  | @insert i s hi ih =>
    have htri := weightedTuple_triangle (hF₁ i (by simp)) (hF₂ i (by simp))
      (hF₃ i (by simp)) (hF₄ i (by simp))
      (continuousOn_finsetSum s fun k hk ↦ hF₁ k (Finset.mem_insert_of_mem hk))
      (continuousOn_finsetSum s fun k hk ↦ hF₂ k (Finset.mem_insert_of_mem hk))
      (continuousOn_finsetSum s fun k hk ↦ hF₃ k (Finset.mem_insert_of_mem hk))
      (continuousOn_finsetSum s fun k hk ↦ hF₄ k (Finset.mem_insert_of_mem hk))
    have hsum_eq : ∀ (F : ι → ℝ → ℝ),
        (fun σ ↦ ∑ k ∈ insert i s, F k σ) = F i + (fun σ ↦ ∑ k ∈ s, F k σ) :=
      fun F ↦ funext fun σ ↦ Finset.sum_insert hi
    rw [hsum_eq F₁, hsum_eq F₂, hsum_eq F₃, hsum_eq F₄, Finset.sum_insert hi]
    exact htri.trans (add_le_add le_rfl (ih
      (fun k hk ↦ hF₁ k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hF₂ k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hF₃ k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hF₄ k (Finset.mem_insert_of_mem hk))))

private lemma weightedTupleNorm_term (r₁ r₂ : ℝ) (hr : r₁ ^ 2 = r₂ ^ 2) (hr₂ : 0 ≤ r₂)
    (a b c d : ℝ → ℝ) :
    weightedTupleNorm (fun σ ↦ r₁ * c σ) (fun σ ↦ r₁ * d σ)
      (fun σ ↦ r₂ * a σ) (fun σ ↦ r₂ * b σ) = r₂ * weightedTupleNorm a b c d := by
  have hsq : weightedTupleNormSq (fun σ ↦ r₁ * c σ) (fun σ ↦ r₁ * d σ)
      (fun σ ↦ r₂ * a σ) (fun σ ↦ r₂ * b σ) = r₂ ^ 2 * weightedTupleNormSq a b c d := by
    dsimp [weightedTupleNormSq]
    rw [show (fun σ : ℝ ↦ σ * ((r₁ * c σ) ^ 2 + (r₁ * d σ) ^ 2 + (r₂ * a σ) ^ 2 +
          (r₂ * b σ) ^ 2)) = fun σ ↦ r₂ ^ 2 * (σ * (a σ ^ 2 + b σ ^ 2 + c σ ^ 2 +
          d σ ^ 2)) from funext fun _ ↦ by rw [mul_pow, mul_pow, hr]; ring,
      intervalIntegral.integral_const_mul]; ring
  rw [weightedTupleNorm, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr₂, weightedTupleNorm]

private lemma quad_energy_bound {n : ℕ} (hn : 1 ≤ n) {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hineq : (n : ℝ) * x ^ 2 ≤ B ^ 2 + 2 * A * x) : x ≤ 2 * A / n + B := by
  by_contra! hgt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnx := mul_lt_mul_of_pos_left hgt hn_pos
  rw [mul_add, mul_div_cancel₀ _ hn_pos.ne'] at hnx
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnB : B ≤ (n : ℝ) * B := by nlinarith
  have hmul : B * B < x * ((n : ℝ) * x - 2 * A) := by nlinarith [show 0 ≤ 2 * A / n by positivity]
  nlinarith

/-- Weighted coefficient recursion \eqref{eq:coeffrec}: for all $n \ge 1$,
$\|k_n\|_w \le \frac{1}{n} \sum_{j=1}^{n-1} \frac{2^j}{j!} \|k_{n-j}\|_w + \frac{2^n}{n!}$. -/
theorem kernelCoeffNorm_rec {n : ℕ} (hn : 1 ≤ n) :
    kernelCoeffNorm n ≤
      (1 / (n : ℝ)) * ∑ j ∈ Finset.Ico 1 n,
        ((2 : ℝ) ^ j / (j.factorial : ℝ)) * kernelCoeffNorm (n - j) +
      (2 : ℝ) ^ n / (n.factorial : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hk1 : kernelCoeffNorm 1 = 1 / 2 := by
      rw [kernelCoeffNorm, weightedTupleNorm, weightedTupleNormSq]
      have hint : ∫ σ in (0 : ℝ)..1, σ * ((polyA 1).eval σ ^ 2 + (polyB 1).eval σ ^ 2 +
          (polyC 1).eval σ ^ 2 + (polyD 1).eval σ ^ 2) = 1 / 2 := by
        simp only [polyA_one, polyB_one, polyC_one, polyD_one, Polynomial.eval_C]
        rw [show (fun σ : ℝ ↦ σ * ((1 / 2 : ℝ) ^ 2 + (-1 / 2 : ℝ) ^ 2 +
            (1 / 2 : ℝ) ^ 2 + (-1 / 2 : ℝ) ^ 2)) = fun σ ↦ σ from funext fun _ ↦ by ring,
          integral_id]; norm_num
      rw [hint, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hk1]; simp; norm_num
  · let g1 : ℕ → ℝ := fun j ↦ (-2 : ℝ) ^ j / (j.factorial : ℝ)
    let g2 : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j / (j.factorial : ℝ)
    let Fa : ℝ → ℝ := fun σ ↦ -1 / 2 * ∑ j ∈ Finset.Ico 1 n, g1 j * (polyC (n - j)).eval σ
    let Fb : ℝ → ℝ := fun σ ↦ -1 / 2 * ∑ j ∈ Finset.Ico 1 n, g1 j * (polyD (n - j)).eval σ
    let Fc : ℝ → ℝ := fun σ ↦ -1 / 2 * ∑ j ∈ Finset.Ico 1 n, g2 j * (polyA (n - j)).eval σ
    let Fd : ℝ → ℝ := fun σ ↦ -1 / 2 * ∑ j ∈ Finset.Ico 1 n, g2 j * (polyB (n - j)).eval σ
    have hpow_g : ∀ k : ℕ, (g1 k) ^ 2 = (g2 k) ^ 2 := fun k ↦ by
      dsimp [g1, g2]; rw [div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul, pow_mul]
      norm_num
    have hibp := sigma_ibp_identity_zero_one (polyA_add_polyB_eval_zero n)
      (polyC_add_polyD_eval_zero n)
    rw [polyB_eval_one hn, polyC_eval_one hn] at hibp
    have hcomb : ∀ σ : ℝ,
        σ * (polyA n).eval σ * ((1 - σ) * (polyA n).derivative.eval σ +
            1 / 2 * (polyA n + polyB n).divX.eval σ) +
          σ * (polyB n).eval σ * (-(1 + σ) * (polyB n).derivative.eval σ -
            1 / 2 * (polyA n + polyB n).divX.eval σ) +
          σ * (polyC n).eval σ * (-(1 + σ) * (polyC n).derivative.eval σ -
            1 / 2 * (polyC n + polyD n).divX.eval σ) +
          σ * (polyD n).eval σ * ((1 - σ) * (polyD n).derivative.eval σ +
            1 / 2 * (polyC n + polyD n).divX.eval σ) =
        -((n : ℝ) - 3 / 2) * (σ * ((polyA n).eval σ ^ 2 + (polyB n).eval σ ^ 2 +
            (polyC n).eval σ ^ 2 + (polyD n).eval σ ^ 2)) -
          σ * ((polyA n).eval σ * (polyC n).eval σ + (polyB n).eval σ * (polyD n).eval σ) +
          σ * ((polyA n).eval σ * Fa σ + (polyB n).eval σ * Fb σ +
            (polyC n).eval σ * Fc σ + (polyD n).eval σ * Fd σ) := fun σ ↦ by
      have ha1 := congrArg (Polynomial.eval σ) (poly_system_a hn)
      have hb1 := congrArg (Polynomial.eval σ) (poly_system_b hn)
      have hc1 := congrArg (Polynomial.eval σ) (poly_system_c hn)
      have hd1 := congrArg (Polynomial.eval σ) (poly_system_d hn)
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_neg,
        Polynomial.eval_finsetSum] at ha1 hb1 hc1 hd1
      dsimp [Fa, Fb, Fc, Fd, g1, g2]
      linear_combination σ * (polyA n).eval σ * ha1 + σ * (polyB n).eval σ * hb1 +
        σ * (polyC n).eval σ * hc1 + σ * (polyD n).eval σ * hd1
    have hcontF : ∀ (g : ℕ → ℝ) (q : ℕ → ℝ[X]),
        ContinuousOn (fun σ ↦ -1 / 2 * ∑ j ∈ Finset.Ico 1 n, g j * (q (n - j)).eval σ)
          (Set.Icc 0 1) := fun g q ↦ continuousOn_const.mul
      (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul (q (n - j)).continuousOn)
    have hcs : (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..1, σ * ((polyA n).eval σ * Fa σ +
        (polyB n).eval σ * Fb σ + (polyC n).eval σ * Fc σ + (polyD n).eval σ * Fd σ) ≤
        kernelCoeffNorm n * weightedTupleNorm Fa Fb Fc Fd :=
      weightedTuple_cauchy_schwarz (polyA n).continuousOn (polyB n).continuousOn
        (polyC n).continuousOn (polyD n).continuousOn (hcontF g1 polyC) (hcontF g1 polyD)
        (hcontF g2 polyA) (hcontF g2 polyB)
    have hF_norm : weightedTupleNorm Fa Fb Fc Fd ≤
        (1 / 2 : ℝ) * ∑ j ∈ Finset.Ico 1 n, g2 j * kernelCoeffNorm (n - j) := by
      have hsq_smul : weightedTupleNormSq Fa Fb Fc Fd = (1 / 2 : ℝ) ^ 2 * weightedTupleNormSq
          (fun σ ↦ ∑ j ∈ Finset.Ico 1 n, g1 j * (polyC (n - j)).eval σ)
          (fun σ ↦ ∑ j ∈ Finset.Ico 1 n, g1 j * (polyD (n - j)).eval σ)
          (fun σ ↦ ∑ j ∈ Finset.Ico 1 n, g2 j * (polyA (n - j)).eval σ)
          (fun σ ↦ ∑ j ∈ Finset.Ico 1 n, g2 j * (polyB (n - j)).eval σ) := by
        dsimp [weightedTupleNormSq, Fa, Fb, Fc, Fd]
        rw [show (fun σ : ℝ ↦ σ * ((-1 / 2 * ∑ j ∈ Finset.Ico 1 n,
              g1 j * (polyC (n - j)).eval σ) ^ 2 +
            (-1 / 2 * ∑ j ∈ Finset.Ico 1 n, g1 j * (polyD (n - j)).eval σ) ^ 2 +
            (-1 / 2 * ∑ j ∈ Finset.Ico 1 n, g2 j * (polyA (n - j)).eval σ) ^ 2 +
            (-1 / 2 * ∑ j ∈ Finset.Ico 1 n, g2 j * (polyB (n - j)).eval σ) ^ 2)) =
            fun σ ↦ (1 / 2 : ℝ) ^ 2 * (σ * ((∑ j ∈ Finset.Ico 1 n,
                g1 j * (polyC (n - j)).eval σ) ^ 2 +
              (∑ j ∈ Finset.Ico 1 n, g1 j * (polyD (n - j)).eval σ) ^ 2 +
              (∑ j ∈ Finset.Ico 1 n, g2 j * (polyA (n - j)).eval σ) ^ 2 +
              (∑ j ∈ Finset.Ico 1 n, g2 j * (polyB (n - j)).eval σ) ^ 2)) from funext fun _ ↦
              by ring, intervalIntegral.integral_const_mul]; ring
      rw [weightedTupleNorm, hsq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
      refine mul_le_mul_of_nonneg_left ((weightedTuple_sum (Finset.Ico 1 n)
        (fun j σ ↦ g1 j * (polyC (n - j)).eval σ) (fun j σ ↦ g1 j * (polyD (n - j)).eval σ)
        (fun j σ ↦ g2 j * (polyA (n - j)).eval σ) (fun j σ ↦ g2 j * (polyB (n - j)).eval σ)
        (fun j _ ↦ continuousOn_const.mul (polyC (n - j)).continuousOn)
        (fun j _ ↦ continuousOn_const.mul (polyD (n - j)).continuousOn)
        (fun j _ ↦ continuousOn_const.mul (polyA (n - j)).continuousOn)
        (fun j _ ↦ continuousOn_const.mul (polyB (n - j)).continuousOn)).trans
        (Finset.sum_le_sum fun j _ ↦ by
          rw [weightedTupleNorm_term (g1 j) (g2 j) (hpow_g j) (by positivity)
            (fun σ ↦ (polyA (n - j)).eval σ) (fun σ ↦ (polyB (n - j)).eval σ)
            (fun σ ↦ (polyC (n - j)).eval σ) (fun σ ↦ (polyD (n - j)).eval σ)]; rfl))
        (by norm_num)
    have h_p4 : ContinuousOn (fun σ : ℝ ↦ (polyA n).eval σ ^ 2 + (polyB n).eval σ ^ 2 +
        (polyC n).eval σ ^ 2 + (polyD n).eval σ ^ 2) (Set.Icc 0 1) :=
      ((((polyA n).continuousOn.fun_pow 2).fun_add ((polyB n).continuousOn.fun_pow 2)).fun_add
        ((polyC n).continuousOn.fun_pow 2)).fun_add ((polyD n).continuousOn.fun_pow 2)
    have hi1 := (weighted_int_of_cont h_p4).const_mul (-((n : ℝ) - 3 / 2))
    have hi2 := weighted_int_of_cont (((polyA n).continuousOn.fun_mul
      (polyC n).continuousOn).fun_add ((polyB n).continuousOn.fun_mul (polyD n).continuousOn))
    have hi3 := weighted_int_of_cont (((((polyA n).continuousOn.fun_mul (hcontF g1 polyC)).fun_add
      ((polyB n).continuousOn.fun_mul (hcontF g1 polyD))).fun_add
      ((polyC n).continuousOn.fun_mul (hcontF g2 polyA))).fun_add
      ((polyD n).continuousOn.fun_mul (hcontF g2 polyB)))
    have hE_rhs : ∫ σ in (0 : ℝ)..1, σ * ((polyA n).eval σ ^ 2 + (polyB n).eval σ ^ 2 +
        (polyC n).eval σ ^ 2 + (polyD n).eval σ ^ 2) = 2 * kernelCoeffNorm n ^ 2 := by
      have hsq := Real.sq_sqrt (weightedTupleNormSq_nonneg (f₁ := fun σ ↦ (polyA n).eval σ)
        (f₂ := fun σ ↦ (polyB n).eval σ) (f₃ := fun σ ↦ (polyC n).eval σ)
        (f₄ := fun σ ↦ (polyD n).eval σ))
      dsimp [kernelCoeffNorm, weightedTupleNorm, weightedTupleNormSq] at hsq ⊢; linarith
    have hibp' : (-(↑n - 3 / 2) * (2 * kernelCoeffNorm n ^ 2) -
        ∫ σ in (0 : ℝ)..1, σ * ((polyA n).eval σ * (polyC n).eval σ +
          (polyB n).eval σ * (polyD n).eval σ)) +
        ∫ σ in (0 : ℝ)..1, σ * ((polyA n).eval σ * Fa σ + (polyB n).eval σ * Fb σ +
          (polyC n).eval σ * Fc σ + (polyD n).eval σ * Fd σ) =
        -(((-2 : ℝ) ^ n / (4 * (n.factorial : ℝ))) ^ 2 +
          ((2 : ℝ) ^ n / (4 * (n.factorial : ℝ))) ^ 2) + 2 * kernelCoeffNorm n ^ 2 := by
      rw [← hE_rhs, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hi1 hi2,
        ← intervalIntegral.integral_add (hi1.sub hi2) hi3]
      simpa only [hcomb] using hibp
    have hcross : -(kernelCoeffNorm n ^ 2) ≤ ∫ σ in (0 : ℝ)..1,
        σ * ((polyA n).eval σ * (polyC n).eval σ + (polyB n).eval σ * (polyD n).eval σ) := by
      have him := intervalIntegral.integral_mono_on zero_le_one
        ((weighted_int_of_cont h_p4).const_mul (-1 / 2)) hi2 fun σ hσ ↦ by
          nlinarith [hσ.1, sq_nonneg ((polyA n).eval σ + (polyC n).eval σ),
            sq_nonneg ((polyB n).eval σ + (polyD n).eval σ)]
      rw [intervalIntegral.integral_const_mul] at him; linarith
    have hbdry : ((-2 : ℝ) ^ n / (4 * (n.factorial : ℝ))) ^ 2 +
        ((2 : ℝ) ^ n / (4 * (n.factorial : ℝ))) ^ 2 ≤ (g2 n) ^ 2 := by
      have h18 : (g1 n / 4) ^ 2 + (g2 n / 4) ^ 2 ≤ (g2 n) ^ 2 := by
        rw [show (g1 n / 4) ^ 2 + (g2 n / 4) ^ 2 = (1 / 8 : ℝ) * g2 n ^ 2 by
          rw [div_pow, hpow_g n, div_pow]; ring]
        nlinarith [sq_nonneg (g2 n)]
      rwa [show g1 n / 4 = (-2 : ℝ) ^ n / (4 * (n.factorial : ℝ)) by dsimp [g1]; ring,
        show g2 n / 4 = (2 : ℝ) ^ n / (4 * (n.factorial : ℝ)) by dsimp [g2]; ring] at h18
    have h2n_ge : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hI_rhs : ∫ σ in (0 : ℝ)..1, σ * ((polyA n).eval σ * Fa σ + (polyB n).eval σ * Fb σ +
        (polyC n).eval σ * Fc σ + (polyD n).eval σ * Fd σ) ≤
        kernelCoeffNorm n * ∑ j ∈ Finset.Ico 1 n, g2 j * kernelCoeffNorm (n - j) := by
      have hm := mul_le_mul_of_nonneg_left hF_norm (kernelCoeffNorm_nonneg n)
      linarith
    have hquad_ineq : (n : ℝ) * kernelCoeffNorm n ^ 2 ≤ (g2 n) ^ 2 +
        2 * ((1 / 2 : ℝ) * ∑ j ∈ Finset.Ico 1 n, g2 j * kernelCoeffNorm (n - j)) *
          kernelCoeffNorm n := by nlinarith [kernelCoeffNorm_nonneg n]
    have hsum_nn : 0 ≤ (1 / 2 : ℝ) * ∑ j ∈ Finset.Ico 1 n, g2 j * kernelCoeffNorm (n - j) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (by positivity) (kernelCoeffNorm_nonneg _))
    calc kernelCoeffNorm n
        ≤ 2 * ((1 / 2 : ℝ) * ∑ j ∈ Finset.Ico 1 n, g2 j * kernelCoeffNorm (n - j)) / n + g2 n :=
          quad_energy_bound hn hsum_nn (by positivity) hquad_ineq
      _ = (1 / (n : ℝ)) * ∑ j ∈ Finset.Ico 1 n, g2 j * kernelCoeffNorm (n - j) + g2 n := by ring

/-- Existential form of the weighted coefficient recursion \eqref{eq:coeffrec}. -/
theorem kernelCoeffNorm_rec_exists :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      kernelCoeffNorm n ≤
        (C / (n : ℝ)) * ∑ j ∈ Finset.Ico 1 n,
          ((2 : ℝ) ^ j / (j.factorial : ℝ)) * kernelCoeffNorm (n - j) +
        C * ((2 : ℝ) ^ n / (n.factorial : ℝ)) :=
  ⟨1, one_pos, 1, fun _ hn ↦ by simpa using kernelCoeffNorm_rec hn⟩

/-- Rapid decay of kernel coefficients: for every $R > 0$, there exists $M_R > 0$ such that
$\|k_n\|_w \le M_R R^{-n}$ for all $n \ge 1$. -/
theorem kernelCoeffNorm_rapid_decay {R : ℝ} (hR : 0 < R) :
    ∃ M > 0, ∀ n : ℕ, 1 ≤ n → kernelCoeffNorm n ≤ M * R ^ (-(n : ℤ)) := by
  let n₀ : ℕ := Nat.ceil (2 * (Real.exp (2 * R) - 1)) + 1
  let B : ℝ := (Finset.Icc 1 n₀).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    fun m ↦ kernelCoeffNorm m * R ^ m
  let M : ℝ := max (2 * Real.exp (2 * R)) B
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hbound : ∀ n : ℕ, 1 ≤ n → kernelCoeffNorm n * R ^ n ≤ M := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hle : n ≤ n₀
      · exact (Finset.le_sup' (fun m ↦ kernelCoeffNorm m * R ^ m)
          (Finset.mem_Icc.mpr ⟨hn, hle⟩)).trans (le_max_right _ _)
      · have hn_big : 2 * (Real.exp (2 * R) - 1) ≤ (n : ℝ) := (Nat.le_ceil _).trans
          (by exact_mod_cast (by omega : Nat.ceil (2 * (Real.exp (2 * R) - 1)) ≤ n))
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hmul := mul_le_mul_of_nonneg_right (kernelCoeffNorm_rec hn) (pow_nonneg hR.le n)
        have hsum_le : (∑ j ∈ Finset.Ico 1 n,
            ((2 : ℝ) ^ j / (j.factorial : ℝ)) * kernelCoeffNorm (n - j)) * R ^ n ≤
            M * (Real.exp (2 * R) - 1) := by
          rw [Finset.sum_mul]
          have h1 : ∑ j ∈ Finset.Ico 1 n,
              ((2 : ℝ) ^ j / (j.factorial : ℝ)) * kernelCoeffNorm (n - j) * R ^ n ≤
              ∑ j ∈ Finset.Ico 1 n, M * ((2 * R) ^ j / (j.factorial : ℝ)) :=
            Finset.sum_le_sum fun j hj ↦ by
              rw [Finset.mem_Ico] at hj
              have hpow : R ^ n = R ^ j * R ^ (n - j) := by
                rw [← pow_add, Nat.add_sub_cancel' hj.2.le]
              rw [show ((2 : ℝ) ^ j / (j.factorial : ℝ)) * kernelCoeffNorm (n - j) * R ^ n =
                  ((2 * R) ^ j / (j.factorial : ℝ)) *
                    (kernelCoeffNorm (n - j) * R ^ (n - j)) by rw [hpow, mul_pow]; ring]
              exact (mul_le_mul_of_nonneg_left (ih (n - j) (by omega) (by omega))
                (by positivity)).trans_eq (by ring)
          refine h1.trans ?_
          rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
          have hexp := Real.sum_le_exp_of_nonneg (mul_nonneg zero_le_two hR.le) n
          rw [Finset.sum_range_eq_add_Ico _ hn] at hexp
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hexp; linarith
        have htail : (2 : ℝ) ^ n / (n.factorial : ℝ) * R ^ n ≤ Real.exp (2 * R) := by
          rw [show (2 : ℝ) ^ n / (n.factorial : ℝ) * R ^ n = (2 * R) ^ n / (n.factorial : ℝ) by
            rw [mul_pow]; ring]
          exact Real.pow_div_factorial_le_exp (2 * R) (by positivity) n
        have hstep1 : 1 / (n : ℝ) * (M * (Real.exp (2 * R) - 1)) ≤ M / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]; nlinarith
        have hpart1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
        have hM_exp : 2 * Real.exp (2 * R) ≤ M := le_max_left _ _
        nlinarith [mul_add (1 / (n : ℝ) * ∑ j ∈ Finset.Ico 1 n,
          ((2 : ℝ) ^ j / (j.factorial : ℝ)) * kernelCoeffNorm (n - j))
          ((2 : ℝ) ^ n / (n.factorial : ℝ)) (R ^ n)]
  refine ⟨M, hM_pos, fun n hn ↦ ?_⟩
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hR n)]
  exact hbound n hn

/-! ### Section 2: Markov Derivative, Weighted-to-$L^\infty$, and Divided-Difference Bounds -/

/-- Rescaled A. A. Markov derivative inequality on $[-1, 1]$ derived from Mathlib's
extremal Chebyshev derivative bound `eval_iterate_derivative_le_of_forall_abs_le_one`:
if $\deg P \le d$ and $|P(u)| \le M$ on $[-1, 1]$, then $|P'(x)| \le 2 d^2 M$ on $[-1, 1]$. -/
theorem abs_eval_derivative_le_two_mul_sq_Icc {d : ℕ} {P : ℝ[X]} (hP : P.degree ≤ d)
    {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.derivative P).eval x| ≤ 2 * (d : ℝ) ^ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbnd 0 (by norm_num))
  rcases eq_or_lt_of_le hM0 with rfl | hM
  · have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
      ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun u hu ↦
        abs_nonpos_iff.mp (hbnd u hu))
    rw [hP0]; simp
  have hright : ∀ {c r : ℝ}, 1 / 2 ≤ |r| →
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, c + r * u ∈ Set.Icc (-1 : ℝ) 1) →
      |(Polynomial.derivative P).eval (c + r)| ≤ 2 * (d : ℝ) ^ 2 * M := by
    intro c r hr_ge hc_mem
    let L : ℝ[X] := C c + C r * X; let Q : ℝ[X] := C M⁻¹ * (P.comp L)
    have hL_nd : L.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
    have hQ_deg : Q.degree ≤ d := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      grw [Polynomial.degree_C_le, zero_add]
      by_cases hp0 : P = 0
      · simp [hp0]
      · refine Polynomial.degree_le_natDegree.trans ?_; rw [Polynomial.natDegree_comp]
        exact_mod_cast (Nat.mul_le_mul (Polynomial.natDegree_le_of_degree_le hP) hL_nd).trans
          (Nat.mul_one d).le
    have hQ_bnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |Q.eval u| ≤ 1 := fun u hu ↦ by
      simp only [Q, L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, abs_mul, abs_of_pos (inv_pos.mpr hM)]
      exact inv_mul_le_one_of_le₀ (hbnd _ (hc_mem u hu)) hM.le
    have hQ_pos := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (n := d) (k := 1) (x := 1) le_rfl hQ_deg hQ_bnd
    have hQ_neg := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (n := d) (k := 1) (x := 1) le_rfl (by rwa [Polynomial.degree_neg])
      (fun u hu ↦ by simpa using hQ_bnd u hu)
    simp only [Function.iterate_one, Polynomial.Chebyshev.derivative_T_eval_one, Int.cast_natCast,
      Polynomial.derivative_neg, Polynomial.eval_neg] at hQ_pos hQ_neg
    have hQ_abs : |(Polynomial.derivative Q).eval 1| ≤ (d : ℝ) ^ 2 :=
      abs_le.mpr ⟨by linarith, hQ_pos⟩
    have hQ_deriv : (Polynomial.derivative Q).eval 1 =
        M⁻¹ * r * (Polynomial.derivative P).eval (c + r) := by
      simp only [Q, L, Polynomial.derivative_comp, Polynomial.derivative_add,
        Polynomial.derivative_C, Polynomial.derivative_mul, Polynomial.derivative_X, zero_add,
        mul_one, zero_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X]; ring
    rw [hQ_deriv, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hM)] at hQ_abs
    have h1 : |r| * |(Polynomial.derivative P).eval (c + r)| ≤ (d : ℝ) ^ 2 * M := by
      have hm := mul_le_mul_of_nonneg_right hQ_abs hM.le
      have : M⁻¹ * |r| * |(Polynomial.derivative P).eval (c + r)| * M =
          |r| * |(Polynomial.derivative P).eval (c + r)| := by field_simp [hM.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_right hr_ge
      (abs_nonneg ((Polynomial.derivative P).eval (c + r)))
    linarith
  by_cases hx0 : 0 ≤ x
  · have h := hright (c := (x - 1) / 2) (r := (x + 1) / 2)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
      fun u hu ↦ ⟨by nlinarith [hx.1, hx.2, hu.1, hu.2], by nlinarith [hx.1, hx.2, hu.1, hu.2]⟩
    rwa [show (x - 1) / 2 + (x + 1) / 2 = x by ring] at h
  · push Not at hx0
    have h := hright (c := (x + 1) / 2) (r := -(1 - x) / 2)
      (by rw [abs_of_neg (by linarith)]; linarith)
      fun u hu ↦ ⟨by nlinarith [hx.1, hx.2, hu.1, hu.2], by nlinarith [hx.1, hx.2, hu.1, hu.2]⟩
    rwa [show (x + 1) / 2 + -(1 - x) / 2 = x by ring] at h

/-- Markov derivative bound on $[0, 1]$: if $\deg P \le d$ and $|P(\sigma)| \le M$ on $[0, 1]$,
then $|P'(\sigma)| \le 4 d^2 M$ for all $\sigma \in [0, 1]$. -/
theorem abs_eval_derivative_le_four_mul_sq_Icc01 {d : ℕ} {P : ℝ[X]} (hP : P.degree ≤ d)
    {M : ℝ} (hbnd : ∀ σ ∈ Set.Icc (0 : ℝ) 1, |P.eval σ| ≤ M)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    |(Polynomial.derivative P).eval σ| ≤ 4 * (d : ℝ) ^ 2 * M := by
  let L : ℝ[X] := C (1 / 2) + C (1 / 2) * X; let Q : ℝ[X] := P.comp L
  have hQ_deg : Q.degree ≤ d := by
    by_cases hp0 : P = 0
    · simp [Q, hp0]
    · refine Polynomial.degree_le_natDegree.trans ?_; rw [Polynomial.natDegree_comp]
      have hL_nd : L.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
      exact_mod_cast (Nat.mul_le_mul (Polynomial.natDegree_le_of_degree_le hP) hL_nd).trans
        (Nat.mul_one d).le
  have hQ_bnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |Q.eval u| ≤ M := fun u hu ↦ by
    have hLu : L.eval u ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simpa [Q, Polynomial.eval_comp] using hbnd (L.eval u) hLu
  have hu₀ : 2 * σ - 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hLu₀ : L.eval (2 * σ - 1) = σ := by simp [L]; ring
  have hderiv : (Polynomial.derivative Q).eval (2 * σ - 1) =
      (1 / 2 : ℝ) * (Polynomial.derivative P).eval σ := by
    simp only [Q, L, Polynomial.derivative_comp, Polynomial.derivative_add,
      Polynomial.derivative_C, Polynomial.derivative_mul, Polynomial.derivative_X,
      zero_add, mul_one, zero_mul, Polynomial.eval_mul, Polynomial.eval_comp, hLu₀,
      Polynomial.eval_C]
  have hmk := abs_eval_derivative_le_two_mul_sq_Icc hQ_deg hQ_bnd hu₀
  rw [hderiv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hmk; linarith

/-- Weighted-to-$L^\infty$ polynomial inequality on $[0, 1]$: if $\deg P \le d$, then for all
$\sigma \in [0, 1]$, $|P(\sigma)| \le 16 \sqrt{2}\,(d + 1)^2 \|P\|_w$. -/
theorem abs_eval_le_const_mul_sq_weightedPolyNorm {d : ℕ} {P : ℝ[X]} (hP : P.degree ≤ d)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    |P.eval σ| ≤ 16 * Real.sqrt 2 * ((d : ℝ) + 1) ^ 2 * weightedPolyNorm P := by
  obtain ⟨x₀, hx₀, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), Set.left_mem_Icc.mpr zero_le_one⟩ P.continuous.abs.continuousOn
  set M := |P.eval x₀|
  have hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |P.eval t| ≤ M := fun t ht ↦ hx₀_max ht
  rcases eq_or_lt_of_le (abs_nonneg (P.eval x₀)) with hM0 | hM_pos
  · exact ((hbnd σ hσ).trans_eq hM0.symm).trans (mul_nonneg (by positivity)
      (weightedPolyNorm_nonneg P))
  · set δ : ℝ := 1 / (8 * ((d : ℝ) + 1) ^ 2)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 2 := by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [show (1 : ℝ) ≤ (d : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) d]]
    have hsub_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - x₀| ≤ δ → M / 2 ≤ |P.eval t| :=
      fun t ht htx ↦ by
        have hc_mvt : ∃ c ∈ Set.Icc (0 : ℝ) 1,
            P.eval t - P.eval x₀ = (Polynomial.derivative P).eval c * (t - x₀) := by
          rcases lt_trichotomy t x₀ with hlt | rfl | hlt
          · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ P.eval y)
              (fun y : ℝ ↦ (Polynomial.derivative P).eval y) hlt P.continuousOn
              fun y _ ↦ P.hasDerivAt y
            rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hs
            exact ⟨c, ⟨ht.1.trans hc.1.le, hc.2.le.trans hx₀.2⟩, by linarith⟩
          · exact ⟨t, ht, by ring⟩
          · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ P.eval y)
              (fun y : ℝ ↦ (Polynomial.derivative P).eval y) hlt P.continuousOn
              fun y _ ↦ P.hasDerivAt y
            rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hs
            exact ⟨c, ⟨hx₀.1.trans hc.1.le, hc.2.le.trans ht.2⟩, by linarith⟩
        obtain ⟨c, hc01, hc_eq⟩ := hc_mvt
        have hdiff_le : |P.eval t - P.eval x₀| ≤ M / 2 := by
          rw [hc_eq, abs_mul]
          have hd_le : 4 * (d : ℝ) ^ 2 * M ≤ 4 * ((d : ℝ) + 1) ^ 2 * M := by gcongr; linarith
          calc |(Polynomial.derivative P).eval c| * |t - x₀|
              ≤ (4 * ((d : ℝ) + 1) ^ 2 * M) * δ :=
                mul_le_mul ((abs_eval_derivative_le_four_mul_sq_Icc01 hP hbnd hc01).trans hd_le)
                  htx (abs_nonneg _) (by positivity)
            _ = M / 2 := by dsimp [δ]; field_simp [show ((d : ℝ) + 1) ^ 2 ≠ 0 by positivity]; ring
        have htri := abs_sub_abs_le_abs_sub (P.eval x₀) (P.eval t)
        rw [abs_sub_comm] at htri; linarith
    have hint_lower : M ^ 2 * δ ^ 2 / 8 ≤ weightedPolyNormSq P := by
      obtain ⟨a, b, ha0, hab_d, hb1, htx_sub⟩ : ∃ a b : ℝ, 0 ≤ a ∧ a + δ ≤ b ∧ b ≤ 1 ∧
          (∀ t ∈ Set.Icc a b, |t - x₀| ≤ δ) := by
        by_cases hx_half : x₀ ≤ 1 / 2
        · exact ⟨x₀, x₀ + δ, hx₀.1, le_rfl, by linarith, fun t ht ↦
            abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
        · exact ⟨x₀ - δ, x₀, by linarith, by linarith, hx₀.2, fun t ht ↦
            abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      have hp_c : Continuous (fun t : ℝ ↦ t * (P.eval t) ^ 2) :=
        continuous_id.fun_mul (P.continuous.fun_pow 2)
      have hint_mono1 : ∫ t in a..b, t * (P.eval t) ^ 2 ≤ weightedPolyNormSq P := by
        have hI1 : 0 ≤ ∫ t in (0 : ℝ)..a, t * (P.eval t) ^ 2 :=
          intervalIntegral.integral_nonneg ha0 fun t ht ↦ mul_nonneg ht.1 (sq_nonneg _)
        have hI2 : 0 ≤ ∫ t in b..1, t * (P.eval t) ^ 2 :=
          intervalIntegral.integral_nonneg hb1 fun t ht ↦
            mul_nonneg (ha0.trans (by linarith [ht.1])) (sq_nonneg _)
        have hs1 := intervalIntegral.integral_add_adjacent_intervals
          (hp_c.intervalIntegrable (μ := volume) 0 a) (hp_c.intervalIntegrable (μ := volume) a b)
        have hs2 := intervalIntegral.integral_add_adjacent_intervals
          (hp_c.intervalIntegrable (μ := volume) 0 b) (hp_c.intervalIntegrable (μ := volume) b 1)
        dsimp [weightedPolyNormSq]; linarith
      have hint_mono2 : (M ^ 2 / 4) * ∫ t in a..b, t ≤ ∫ t in a..b, t * (P.eval t) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith)
          ((continuous_id.const_mul _).intervalIntegrable a b) (hp_c.intervalIntegrable a b)
          fun t ht ↦ ?_
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.trans hb1⟩
        have hsq : (M / 2) ^ 2 ≤ (P.eval t) ^ 2 := by
          rw [← sq_abs (P.eval t)]
          exact pow_le_pow_left₀ (by positivity) (hsub_bound t ht01 (htx_sub t ht)) 2
        calc (M ^ 2 / 4) * t = t * (M / 2) ^ 2 := by ring
          _ ≤ t * (P.eval t) ^ 2 := mul_le_mul_of_nonneg_left hsq ht01.1
      have hint_t : δ ^ 2 / 2 ≤ ∫ t in a..b, t := by
        rw [integral_id]
        nlinarith [sub_nonneg.mpr ha0, sub_nonneg.mpr (show 0 ≤ b - (a + δ) by linarith)]
      calc M ^ 2 * δ ^ 2 / 8 = (M ^ 2 / 4) * (δ ^ 2 / 2) := by ring
        _ ≤ (M ^ 2 / 4) * ∫ t in a..b, t := mul_le_mul_of_nonneg_left hint_t (by positivity)
        _ ≤ ∫ t in a..b, t * (P.eval t) ^ 2 := hint_mono2
        _ ≤ weightedPolyNormSq P := hint_mono1
    have hsqrt_le : M * δ / (2 * Real.sqrt 2) ≤ weightedPolyNorm P := by
      have hrew : (M * δ / (2 * Real.sqrt 2)) ^ 2 = M ^ 2 * δ ^ 2 / 8 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [weightedPolyNorm]; exact Real.le_sqrt_of_sq_le (by linarith)
    have hM_le : M ≤ 16 * Real.sqrt 2 * ((d : ℝ) + 1) ^ 2 * weightedPolyNorm P := by
      have hc_eq : 2 * Real.sqrt 2 / δ = 16 * Real.sqrt 2 * ((d : ℝ) + 1) ^ 2 := by
        dsimp [δ]; rw [div_div_eq_mul_div, div_one]; ring
      calc M = (M * δ / (2 * Real.sqrt 2)) * (2 * Real.sqrt 2 / δ) := by field_simp [hδ_pos.ne']
        _ ≤ weightedPolyNorm P * (2 * Real.sqrt 2 / δ) :=
            mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
        _ = 16 * Real.sqrt 2 * ((d : ℝ) + 1) ^ 2 * weightedPolyNorm P := by rw [hc_eq]; ring
    exact (hbnd σ hσ).trans hM_le

/-- Global polynomial bound from $[-1, 1]$ supremum via V. A. Markov's coefficient
inequality `Polynomial.Chebyshev.abs_coeff_le_chebyshevTildeCoeff`: if $\deg P \le d$ and
$|P| \le M$ on $[-1, 1]$, then $|P(\sigma)| \le M e^{d |\sigma|}$ for all $\sigma \in \mathbb{R}$.
-/
theorem abs_eval_le_mul_exp_of_forall_abs_le_Icc {d : ℕ} {P : ℝ[X]} (hP : P.degree ≤ d)
    {M : ℝ} (hM : 0 ≤ M) (hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ M) (σ : ℝ) :
    |P.eval σ| ≤ M * Real.exp ((d : ℝ) * |σ|) := by
  have hnd : P.natDegree < d + 1 := Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hP)
  rw [Polynomial.eval_eq_sum_range' hnd]
  have hsum : ∑ l ∈ Finset.range (d + 1), |P.coeff l * σ ^ l| ≤
      ∑ l ∈ Finset.range (d + 1), M * (((d : ℝ) * |σ|) ^ l / (l.factorial : ℝ)) :=
    Finset.sum_le_sum fun l hl ↦ by
      have hcoeff := Polynomial.Chebyshev.abs_coeff_le_chebyshevTildeCoeff
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hP hM hbnd
      have htilde := Polynomial.Chebyshev.abs_chebyshevTildeCoeff_le d l; rw [abs_mul, abs_pow]
      calc |P.coeff l| * |σ| ^ l
          ≤ (|Polynomial.Chebyshev.chebyshevTildeCoeff d l| * M) * |σ| ^ l :=
            mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (abs_nonneg σ) l)
        _ ≤ ((d : ℝ) ^ l / (l.factorial : ℝ) * M) * |σ| ^ l :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htilde hM)
              (pow_nonneg (abs_nonneg σ) l)
        _ = M * (((d : ℝ) * |σ|) ^ l / (l.factorial : ℝ)) := by rw [mul_pow]; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (mul_nonneg (Nat.cast_nonneg d) (abs_nonneg σ)) (d + 1)) hM

private lemma weightedPolyNorm_le_sqrt_two_kernelCoeffNorm (n : ℕ) :
    weightedPolyNorm (polyA n) ≤ Real.sqrt 2 * kernelCoeffNorm n ∧
      weightedPolyNorm (polyB n) ≤ Real.sqrt 2 * kernelCoeffNorm n ∧
      weightedPolyNorm (polyC n) ≤ Real.sqrt 2 * kernelCoeffNorm n ∧
      weightedPolyNorm (polyD n) ≤ Real.sqrt 2 * kernelCoeffNorm n := by
  have hsqrt : ∀ p ∈ ({polyA n, polyB n, polyC n, polyD n} : Finset ℝ[X]),
      weightedPolyNorm p ≤ Real.sqrt 2 * kernelCoeffNorm n := fun p hp ↦ by
    rw [weightedPolyNorm, kernelCoeffNorm, weightedTupleNorm, ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_; dsimp [weightedPolyNormSq, weightedTupleNormSq]
    rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    have hc4 : ContinuousOn (fun σ : ℝ ↦ (polyA n).eval σ ^ 2 + (polyB n).eval σ ^ 2 +
        (polyC n).eval σ ^ 2 + (polyD n).eval σ ^ 2) (Set.Icc 0 1) :=
      ((((polyA n).continuousOn.fun_pow 2).fun_add ((polyB n).continuousOn.fun_pow 2)).fun_add
        ((polyC n).continuousOn.fun_pow 2)).fun_add ((polyD n).continuousOn.fun_pow 2)
    refine intervalIntegral.integral_mono_on zero_le_one
      (weighted_int_of_cont (p.continuousOn.fun_pow 2)) (weighted_int_of_cont hc4)
      fun σ hσ ↦ mul_le_mul_of_nonneg_left ?_ hσ.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      linarith [sq_nonneg ((polyA n).eval σ), sq_nonneg ((polyB n).eval σ),
        sq_nonneg ((polyC n).eval σ), sq_nonneg ((polyD n).eval σ)]
  exact ⟨hsqrt (polyA n) (by simp), hsqrt (polyB n) (by simp),
    hsqrt (polyC n) (by simp), hsqrt (polyD n) (by simp)⟩

/-- Uniform bound on $[-1, 1]$ for all four kernel polynomials $a_n, b_n, c_n, d_n$ in terms of
$\|k_n\|_w$: $|p(\sigma)| \le 32 n^2 \|k_n\|_w$ for all $n \ge 1$ and $\sigma \in [-1, 1]$. -/
theorem polyABCD_abs_le_Icc_neg_one_one {n : ℕ} (hn : 1 ≤ n) {σ : ℝ}
    (hσ : σ ∈ Set.Icc (-1 : ℝ) 1) :
    |(polyA n).eval σ| ≤ 32 * (n : ℝ) ^ 2 * kernelCoeffNorm n ∧
      |(polyB n).eval σ| ≤ 32 * (n : ℝ) ^ 2 * kernelCoeffNorm n ∧
      |(polyC n).eval σ| ≤ 32 * (n : ℝ) ^ 2 * kernelCoeffNorm n ∧
      |(polyD n).eval σ| ≤ 32 * (n : ℝ) ^ 2 * kernelCoeffNorm n := by
  have hw := weightedPolyNorm_le_sqrt_two_kernelCoeffNorm n
  have hdeg_eq : (((n - 1 : ℕ) : ℝ) + 1) ^ 2 = (n : ℝ) ^ 2 := by rw [Nat.cast_sub hn]; ring
  have h01 : ∀ {p : ℝ[X]}, p.degree ≤ (n - 1 : ℕ) → weightedPolyNorm p ≤ Real.sqrt 2 *
      kernelCoeffNorm n → ∀ s ∈ Set.Icc (0 : ℝ) 1, |p.eval s| ≤ 32 * (n : ℝ) ^ 2 *
      kernelCoeffNorm n := fun {p} hp hwp s hs ↦ by
    have hb := (abs_eval_le_const_mul_sq_weightedPolyNorm hp hs).trans
      (mul_le_mul_of_nonneg_left hwp (by positivity))
    rw [hdeg_eq] at hb
    calc |p.eval s| ≤ 16 * (Real.sqrt 2 * Real.sqrt 2) * (n : ℝ) ^ 2 * kernelCoeffNorm n := by
          linarith
      _ = 32 * (n : ℝ) ^ 2 * kernelCoeffNorm n := by rw [Real.mul_self_sqrt (by norm_num)]; ring
  have hA01 := h01 (polyA_degree_le n) hw.1; have hB01 := h01 (polyB_degree_le n) hw.2.1
  have hA11 : |(polyA n).eval σ| ≤ 32 * (n : ℝ) ^ 2 * kernelCoeffNorm n := by
    by_cases h0 : 0 ≤ σ
    · exact hA01 σ ⟨h0, hσ.2⟩
    · simpa [polyB_eval] using hB01 (-σ) ⟨by linarith, by linarith [hσ.1]⟩
  have hB11 : |(polyB n).eval σ| ≤ 32 * (n : ℝ) ^ 2 * kernelCoeffNorm n := by
    by_cases h0 : 0 ≤ σ
    · exact hB01 σ ⟨h0, hσ.2⟩
    · simpa [polyB_eval] using hA01 (-σ) ⟨by linarith, by linarith [hσ.1]⟩
  exact ⟨hA11, hB11,
    by simpa [polyC_eval, abs_mul, abs_neg_one_pow] using hB11,
    by simpa [polyD_eval, abs_mul, abs_neg_one_pow] using hA11⟩

private lemma poly_eval_deriv_rapid_decay {R S M : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hMR : kernelCoeffNorm n ≤ M * (1 / R) ^ n) (hM : 0 < M) (hR : 0 < R)
    {p : ℝ[X]} (hp_deg : p.degree ≤ (n - 1 : ℕ))
    (hp_bnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |p.eval u| ≤ 32 * (n : ℝ) ^ 2 * kernelCoeffNorm n)
    {σ : ℝ} (hσ : |σ| ≤ S) :
    |p.eval σ| ≤ 64 * M * (n : ℝ) ^ 2 * (Real.exp S / R) ^ n ∧
      |p.derivative.eval σ| ≤ 64 * M * (n : ℝ) ^ 4 * (Real.exp S / R) ^ n := by
  have hexp : Real.exp (((n - 1 : ℕ) : ℝ) * |σ|) ≤ (Real.exp S) ^ n := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul ((Nat.cast_le (α := ℝ)).mpr (Nat.sub_le n 1))
      hσ (abs_nonneg σ) (Nat.cast_nonneg n))
  have hpd_bnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      |p.derivative.eval u| ≤ 64 * (n : ℝ) ^ 4 * kernelCoeffNorm n := fun u hu ↦ by
    have hm := abs_eval_derivative_le_two_mul_sq_Icc hp_deg hp_bnd hu
    have hn1_sq : ((n - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1) 2
    have hknn := kernelCoeffNorm_nonneg n
    calc |p.derivative.eval u|
        ≤ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 * (32 * (n : ℝ) ^ 2 * kernelCoeffNorm n) := hm
      _ ≤ 2 * (n : ℝ) ^ 2 * (32 * (n : ℝ) ^ 2 * kernelCoeffNorm n) := by gcongr
      _ = 64 * (n : ℝ) ^ 4 * kernelCoeffNorm n := by ring
  have h1 : |p.eval σ| ≤ 64 * M * (n : ℝ) ^ 2 * (Real.exp S / R) ^ n := by
    calc |p.eval σ| ≤ 32 * (n : ℝ) ^ 2 * kernelCoeffNorm n *
          Real.exp (((n - 1 : ℕ) : ℝ) * |σ|) :=
          abs_eval_le_mul_exp_of_forall_abs_le_Icc hp_deg
            (mul_nonneg (by positivity) (kernelCoeffNorm_nonneg n)) hp_bnd σ
      _ ≤ 32 * (n : ℝ) ^ 2 * (M * (1 / R) ^ n) * (Real.exp S) ^ n :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMR (by positivity)) hexp
            (Real.exp_pos _).le (by positivity)
      _ = 32 * M * (n : ℝ) ^ 2 * (Real.exp S / R) ^ n := by rw [div_pow, div_pow, one_pow]; ring
      _ ≤ 64 * M * (n : ℝ) ^ 2 * (Real.exp S / R) ^ n := by gcongr; norm_num
  have h2 : |p.derivative.eval σ| ≤ 64 * M * (n : ℝ) ^ 4 * (Real.exp S / R) ^ n := by
    calc |p.derivative.eval σ| ≤ 64 * (n : ℝ) ^ 4 * kernelCoeffNorm n *
          Real.exp (((n - 1 : ℕ) : ℝ) * |σ|) :=
          abs_eval_le_mul_exp_of_forall_abs_le_Icc (Polynomial.degree_derivative_le.trans hp_deg)
            (mul_nonneg (by positivity) (kernelCoeffNorm_nonneg n)) hpd_bnd σ
      _ ≤ 64 * (n : ℝ) ^ 4 * (M * (1 / R) ^ n) * (Real.exp S) ^ n :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMR (by positivity)) hexp
            (Real.exp_pos _).le (by positivity)
      _ = 64 * M * (n : ℝ) ^ 4 * (Real.exp S / R) ^ n := by rw [div_pow, div_pow, one_pow]; ring
  exact ⟨h1, h2⟩

/-- Rapid-decay $L^\infty$ bound for $a_n, b_n, c_n, d_n$ and their derivatives on
$|\sigma| \le S$: for every $R > 0$ and $S \in \mathbb{R}$, there exists $C > 0$ such that for all
$n \ge 1$ and $|\sigma| \le S$, all four polynomials are bounded by $C n^2 (e^S / R)^n$ and their
derivatives by $C n^4 (e^S / R)^n$. -/
theorem polyABCD_rapid_decay_on_Icc {R S : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ σ : ℝ, |σ| ≤ S →
      |(polyA n).eval σ| ≤ C * (n : ℝ) ^ 2 * (Real.exp S / R) ^ n ∧
      |(polyB n).eval σ| ≤ C * (n : ℝ) ^ 2 * (Real.exp S / R) ^ n ∧
      |(polyC n).eval σ| ≤ C * (n : ℝ) ^ 2 * (Real.exp S / R) ^ n ∧
      |(polyD n).eval σ| ≤ C * (n : ℝ) ^ 2 * (Real.exp S / R) ^ n ∧
      |(polyA n).derivative.eval σ| ≤ C * (n : ℝ) ^ 4 * (Real.exp S / R) ^ n ∧
      |(polyB n).derivative.eval σ| ≤ C * (n : ℝ) ^ 4 * (Real.exp S / R) ^ n ∧
      |(polyC n).derivative.eval σ| ≤ C * (n : ℝ) ^ 4 * (Real.exp S / R) ^ n ∧
      |(polyD n).derivative.eval σ| ≤ C * (n : ℝ) ^ 4 * (Real.exp S / R) ^ n := by
  obtain ⟨M, hM_pos, hM⟩ := kernelCoeffNorm_rapid_decay hR
  refine ⟨64 * M, by positivity, fun n hn σ hσ ↦ ?_⟩
  have hMR : kernelCoeffNorm n ≤ M * (1 / R) ^ n := by
    simpa [zpow_neg, zpow_natCast, one_div, inv_pow] using hM n hn
  have h11 := fun (u : ℝ) (hu : u ∈ Set.Icc (-1) 1) ↦ polyABCD_abs_le_Icc_neg_one_one hn hu
  have hA := poly_eval_deriv_rapid_decay hn hMR hM_pos hR (polyA_degree_le n)
    (fun u hu ↦ (h11 u hu).1) hσ
  have hB := poly_eval_deriv_rapid_decay hn hMR hM_pos hR (polyB_degree_le n)
    (fun u hu ↦ (h11 u hu).2.1) hσ
  have hC := poly_eval_deriv_rapid_decay hn hMR hM_pos hR (polyC_degree_le n)
    (fun u hu ↦ (h11 u hu).2.2.1) hσ
  have hD := poly_eval_deriv_rapid_decay hn hMR hM_pos hR (polyD_degree_le n)
    (fun u hu ↦ (h11 u hu).2.2.2) hσ
  exact ⟨hA.1, hB.1, hC.1, hD.1, hA.2, hB.2, hC.2, hD.2⟩

/-- Divided-difference bound \eqref{eq:divdiff} for $(a_n + b_n)/\sigma$: for every $R > 0$,
there exists $C > 0$ such that for all $n \ge 1$ and $\sigma \in (0, 1]$,
$|(a_n(\sigma) + b_n(\sigma)) / \sigma| \le C n^4 R^{-n}$. -/
theorem abs_div_sigma_add_polyA_polyB_le {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      |((polyA n).eval σ + (polyB n).eval σ) / σ| ≤ C * (n : ℝ) ^ 4 * R ^ (-(n : ℤ)) := by
  obtain ⟨M, hM_pos, hM⟩ := kernelCoeffNorm_rapid_decay hR
  refine ⟨256 * M, by positivity, fun n hn σ hσ ↦ ?_⟩
  let q : ℝ[X] := polyA n + polyB n
  have hq0 : q.eval 0 = 0 := by simp [q]
  have hq_bnd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |q.eval u| ≤ 64 * (n : ℝ) ^ 2 * kernelCoeffNorm n :=
    fun u hu ↦ by
      have h1 := polyABCD_abs_le_Icc_neg_one_one hn ⟨by linarith [hu.1], hu.2⟩
      have hqa : q.eval u = (polyA n).eval u + (polyB n).eval u := by simp [q]
      rw [hqa]; exact (abs_add_le _ _).trans (by linarith [h1.1, h1.2.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ q.eval t)
    (fun t : ℝ ↦ (Polynomial.derivative q).eval t) hσ.1 q.continuousOn fun t _ ↦ q.hasDerivAt t
  have hmk := abs_eval_derivative_le_four_mul_sq_Icc01
    ((Polynomial.degree_add_le _ _).trans (max_le (polyA_degree_le n) (polyB_degree_le n)))
    hq_bnd ⟨hc.1.le, hc.2.le.trans hσ.2⟩
  rw [show ((polyA n).eval σ + (polyB n).eval σ) / σ = (Polynomial.derivative q).eval c by
    simpa [q, hq0] using hslope.symm]
  have hn1_sq : ((n - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1) 2
  have hknn := kernelCoeffNorm_nonneg n
  calc |(Polynomial.derivative q).eval c|
      ≤ 4 * ((n - 1 : ℕ) : ℝ) ^ 2 * (64 * (n : ℝ) ^ 2 * kernelCoeffNorm n) := hmk
    _ ≤ 4 * (n : ℝ) ^ 2 * (64 * (n : ℝ) ^ 2 * (M * R ^ (-(n : ℤ)))) := by gcongr; exact hM n hn
    _ = 256 * M * (n : ℝ) ^ 4 * R ^ (-(n : ℤ)) := by ring

/-- Divided-difference bound \eqref{eq:divdiff} for $(c_n + d_n)/\sigma$: for every $R > 0$,
there exists $C > 0$ such that for all $n \ge 1$ and $\sigma \in (0, 1]$,
$|(c_n(\sigma) + d_n(\sigma)) / \sigma| \le C n^4 R^{-n}$. -/
theorem abs_div_sigma_add_polyC_polyD_le {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      |((polyC n).eval σ + (polyD n).eval σ) / σ| ≤ C * (n : ℝ) ^ 4 * R ^ (-(n : ℤ)) := by
  obtain ⟨C, hC_pos, hC⟩ := abs_div_sigma_add_polyA_polyB_le hR
  refine ⟨C, hC_pos, fun n hn σ hσ ↦ ?_⟩
  rw [show ((polyC n).eval σ + (polyD n).eval σ) / σ =
      (-1 : ℝ) ^ n * (((polyA n).eval σ + (polyB n).eval σ) / σ) by
        rw [polyC_eval, polyD_eval]; ring,
    abs_mul, abs_neg_one_pow, one_mul]
  exact hC n hn σ hσ

/-! ### Section 3: Scaled Power-Series Kernels, Regularity, and Scaled PDE System -/

/-- Scaled power-series kernel $k^{\xi\xi}(z, \sigma) = \sum_{n \ge 1} z^n a_n(\sigma)$
of \eqref{eq:scaledk} (also denoted $a(z, \sigma)$ in \eqref{eq:scalara}). -/
@[expose] def scaledKXX (z σ : ℝ) : ℝ := ∑' n : ℕ, z ^ n * (polyA n).eval σ
/-- Scaled power-series kernel $k^{\xi\eta}(z, \sigma) = \sum_{n \ge 1} z^n b_n(\sigma)$. -/
@[expose] def scaledKXY (z σ : ℝ) : ℝ := ∑' n : ℕ, z ^ n * (polyB n).eval σ
/-- Scaled power-series kernel $k^{\eta\xi}(z, \sigma) = \sum_{n \ge 1} z^n c_n(\sigma)$. -/
@[expose] def scaledKYX (z σ : ℝ) : ℝ := ∑' n : ℕ, z ^ n * (polyC n).eval σ
/-- Scaled power-series kernel $k^{\eta\eta}(z, \sigma) = \sum_{n \ge 1} z^n d_n(\sigma)$. -/
@[expose] def scaledKYY (z σ : ℝ) : ℝ := ∑' n : ℕ, z ^ n * (polyD n).eval σ

theorem scaledKXX_def (z σ : ℝ) : scaledKXX z σ = ∑' n : ℕ, z ^ n * (polyA n).eval σ := rfl
theorem scaledKXY_def (z σ : ℝ) : scaledKXY z σ = ∑' n : ℕ, z ^ n * (polyB n).eval σ := rfl
theorem scaledKYX_def (z σ : ℝ) : scaledKYX z σ = ∑' n : ℕ, z ^ n * (polyC n).eval σ := rfl
theorem scaledKYY_def (z σ : ℝ) : scaledKYY z σ = ∑' n : ℕ, z ^ n * (polyD n).eval σ := rfl

/-- Symmetry $k^{\xi\eta}(z, \sigma) = -k^{\xi\xi}(z, -\sigma)$ of \eqref{eq:symm}. -/
theorem scaledKXY_eq_neg_scaledKXX (z σ : ℝ) : scaledKXY z σ = -scaledKXX z (-σ) := by
  simp only [scaledKXY, scaledKXX, polyB_eval, mul_neg, tsum_neg]

/-- Symmetry $k^{\eta\xi}(z, \sigma) = k^{\xi\eta}(-z, \sigma)$ of \eqref{eq:symmlam}. -/
theorem scaledKYX_eq_scaledKXY_neg (z σ : ℝ) : scaledKYX z σ = scaledKXY (-z) σ := by
  simp only [scaledKYX, scaledKXY, polyC_eval]; congr 1; ext n
  rw [neg_eq_neg_one_mul, mul_pow]; ring

/-- Symmetry $k^{\eta\eta}(z, \sigma) = k^{\xi\xi}(-z, \sigma)$ of \eqref{eq:symmlam}. -/
theorem scaledKYY_eq_scaledKXX_neg (z σ : ℝ) : scaledKYY z σ = scaledKXX (-z) σ := by
  simp only [scaledKYY, scaledKXX, polyD_eval]; congr 1; ext n
  rw [neg_eq_neg_one_mul, mul_pow]; ring

/-- All four scaled kernels vanish at $z = 0$. -/
theorem scaledK_zero_left (σ : ℝ) :
    scaledKXX 0 σ = 0 ∧ scaledKXY 0 σ = 0 ∧ scaledKYX 0 σ = 0 ∧ scaledKYY 0 σ = 0 := by
  have hz : ∀ p : ℕ → ℝ[X], p 0 = 0 → (∑' n : ℕ, (0 : ℝ) ^ n * (p n).eval σ) = 0 := fun p hp0 ↦ by
    have h0 : ∀ n : ℕ, (0 : ℝ) ^ n * (p n).eval σ = 0 := fun n ↦ by
      cases n with | zero => simp [hp0] | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
    simp [h0]
  exact ⟨hz polyA polyA_zero, hz polyB polyB_zero, hz polyC polyC_zero, hz polyD polyD_zero⟩

/-- Branch-selection condition \eqref{eq:branchcond} for all $z \in \mathbb{R}$. -/
theorem scaledK_branchcond (z : ℝ) :
    scaledKXX z 0 + scaledKXY z 0 = 0 ∧ scaledKYX z 0 + scaledKYY z 0 = 0 :=
  ⟨by rw [scaledKXY_eq_neg_scaledKXX, neg_zero, add_neg_cancel],
   by rw [scaledKYX_eq_scaledKXY_neg, scaledKYY_eq_scaledKXX_neg, scaledKXY_eq_neg_scaledKXX,
        neg_zero, neg_add_cancel]⟩

theorem summable_pow_mul_half_pow (k : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * (1 / 2 : ℝ) ^ n) := by
  have h1 : ∀ᶠ n : ℕ in atTop, ‖(n : ℝ) ^ k * (1 / 2 : ℝ) ^ n‖ ≤ (3 / 4 : ℝ) ^ n := by
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := (2 / 3 : ℝ)) (by norm_num)
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      show (n : ℝ) ^ k * (1 / 2 : ℝ) ^ n =
        ((n : ℝ) ^ k * (2 / 3 : ℝ) ^ n) * (3 / 4 : ℝ) ^ n by rw [mul_assoc, ← mul_pow]; norm_num]
    exact (mul_le_mul_of_nonneg_right hn.le (by positivity)).trans (by rw [one_mul])
  exact Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) h1

private lemma summable_of_abs_le_pow_half {M : ℝ} (k : ℕ) {f : ℕ → ℝ}
    (hf : ∀ n, |f n| ≤ M * (n : ℝ) ^ k * (1 / 2 : ℝ) ^ n) : Summable f :=
  Summable.of_norm_bounded ((summable_pow_mul_half_pow k).mul_left M)
    fun n ↦ by rw [Real.norm_eq_abs, ← mul_assoc]; exact hf n

private def IsRapidPolySeq (p : ℕ → ℝ[X]) : Prop :=
  p 0 = 0 ∧ ∀ ⦃R S : ℝ⦄, 0 < R → ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ σ : ℝ, |σ| ≤ S →
    |(p n).eval σ| ≤ C * (n : ℝ) ^ 2 * (Real.exp S / R) ^ n ∧
    |(p n).derivative.eval σ| ≤ C * (n : ℝ) ^ 4 * (Real.exp S / R) ^ n

private lemma isRapidPolySeq_polyA : IsRapidPolySeq polyA := ⟨polyA_zero, fun {_ S} hR ↦ by
  obtain ⟨C, hC_pos, hC⟩ := polyABCD_rapid_decay_on_Icc (S := S) hR
  exact ⟨C, hC_pos, fun n hn σ hσ ↦ ⟨(hC n hn σ hσ).1, (hC n hn σ hσ).2.2.2.2.1⟩⟩⟩
private lemma isRapidPolySeq_polyB : IsRapidPolySeq polyB := ⟨polyB_zero, fun {_ S} hR ↦ by
  obtain ⟨C, hC_pos, hC⟩ := polyABCD_rapid_decay_on_Icc (S := S) hR
  exact ⟨C, hC_pos, fun n hn σ hσ ↦ ⟨(hC n hn σ hσ).2.1, (hC n hn σ hσ).2.2.2.2.2.1⟩⟩⟩
private lemma isRapidPolySeq_polyC : IsRapidPolySeq polyC := ⟨polyC_zero, fun {_ S} hR ↦ by
  obtain ⟨C, hC_pos, hC⟩ := polyABCD_rapid_decay_on_Icc (S := S) hR
  exact ⟨C, hC_pos, fun n hn σ hσ ↦ ⟨(hC n hn σ hσ).2.2.1, (hC n hn σ hσ).2.2.2.2.2.2.1⟩⟩⟩
private lemma isRapidPolySeq_polyD : IsRapidPolySeq polyD := ⟨polyD_zero, fun {_ S} hR ↦ by
  obtain ⟨C, hC_pos, hC⟩ := polyABCD_rapid_decay_on_Icc (S := S) hR
  exact ⟨C, hC_pos, fun n hn σ hσ ↦ ⟨(hC n hn σ hσ).2.2.2.1, (hC n hn σ hσ).2.2.2.2.2.2.2⟩⟩⟩

private lemma IsRapidPolySeq.majorant {p : ℕ → ℝ[X]} (hp : IsRapidPolySeq p) (Z S : ℝ) :
    ∃ M > 0, ∀ n : ℕ, ∀ z σ : ℝ, |z| ≤ Z → |σ| ≤ S →
      |z ^ n * (p n).eval σ| ≤ M * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n ∧
      |z ^ n * (p n).derivative.eval σ| ≤ M * (n : ℝ) ^ 4 * (1 / 2 : ℝ) ^ n ∧
      |(n : ℝ) * z ^ (n - 1) * (p n).eval σ| ≤ M * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n := by
  let Z1 : ℝ := max (max Z 0) 1
  have hZ1_pos : 0 < Z1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R : ℝ := 2 * Z1 * Real.exp S
  obtain ⟨C, hC_pos, hC⟩ := hp.2 (S := S) (by positivity : 0 < R)
  refine ⟨C, hC_pos, fun n z σ hz hσ ↦ ?_⟩
  cases n with
  | zero => simp [hp.1]
  | succ m =>
    have hbound := hC (m + 1) (Nat.succ_pos m) σ hσ
    have hZ_le : |z| ≤ Z1 := hz.trans ((le_max_left Z 0).trans (le_max_left _ 1))
    have hratio : Z1 * (Real.exp S / R) = 1 / 2 := by
      dsimp [R]; field_simp [hZ1_pos.ne', (Real.exp_pos S).ne']
    have hpow : |z| ^ (m + 1) * (Real.exp S / R) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      rw [← mul_pow, ← hratio]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hZ_le (by positivity)) (m + 1)
    have hpow_m : |z| ^ m * (Real.exp S / R) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      have hzm : |z| ^ m ≤ Z1 ^ (m + 1) := (pow_le_pow_left₀ (abs_nonneg z) hZ_le m).trans
        (by rw [pow_succ]; nlinarith [pow_nonneg hZ1_pos.le m, le_max_right (max Z 0) 1])
      exact (mul_le_mul_of_nonneg_right hzm (by positivity)).trans_eq (by rw [← mul_pow, hratio])
    have step : ∀ (q : ℝ[X]) (k : ℕ),
        |q.eval σ| ≤ C * ((m + 1 : ℕ) : ℝ) ^ k * (Real.exp S / R) ^ (m + 1) →
        |z ^ (m + 1) * q.eval σ| ≤ C * ((m + 1 : ℕ) : ℝ) ^ k * (1 / 2 : ℝ) ^ (m + 1) :=
      fun q k hq ↦ by
        rw [abs_mul, abs_pow]
        exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans
          (by rw [show |z| ^ (m + 1) * (C * ((m + 1 : ℕ) : ℝ) ^ k * (Real.exp S / R) ^ (m + 1)) =
                C * ((m + 1 : ℕ) : ℝ) ^ k * (|z| ^ (m + 1) * (Real.exp S / R) ^ (m + 1)) by ring]
              exact mul_le_mul_of_nonneg_left hpow (by positivity))
    refine ⟨step _ 2 hbound.1, step _ 4 hbound.2, ?_⟩
    rw [Nat.add_sub_cancel, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hbound.1 (by positivity)).trans
      (by rw [show ((m + 1 : ℕ) : ℝ) * |z| ^ m *
              (C * ((m + 1 : ℕ) : ℝ) ^ 2 * (Real.exp S / R) ^ (m + 1)) =
            C * ((m + 1 : ℕ) : ℝ) ^ 3 * (|z| ^ m * (Real.exp S / R) ^ (m + 1)) by ring]
          exact mul_le_mul_of_nonneg_left hpow_m (by positivity))

private lemma IsRapidPolySeq.summable_norm {p : ℕ → ℝ[X]} (hp : IsRapidPolySeq p) (z σ : ℝ) :
    Summable (fun n : ℕ ↦ ‖z ^ n * (p n).eval σ‖) := by
  obtain ⟨M, _, hM⟩ := hp.majorant |z| |σ|
  exact (summable_of_abs_le_pow_half 2 fun n ↦ (hM n z σ le_rfl le_rfl).1).norm

theorem summable_scaled_terms (z σ : ℝ) :
    Summable (fun n : ℕ ↦ ‖z ^ n * (polyA n).eval σ‖) ∧
    Summable (fun n : ℕ ↦ ‖z ^ n * (polyB n).eval σ‖) ∧
    Summable (fun n : ℕ ↦ ‖z ^ n * (polyC n).eval σ‖) ∧
    Summable (fun n : ℕ ↦ ‖z ^ n * (polyD n).eval σ‖) :=
  ⟨isRapidPolySeq_polyA.summable_norm z σ, isRapidPolySeq_polyB.summable_norm z σ,
   isRapidPolySeq_polyC.summable_norm z σ, isRapidPolySeq_polyD.summable_norm z σ⟩

private lemma IsRapidPolySeq.hasDerivAt_z {p : ℕ → ℝ[X]} (hp : IsRapidPolySeq p) (z σ : ℝ) :
    HasDerivAt (fun w : ℝ ↦ ∑' n : ℕ, w ^ n * (p n).eval σ)
      (∑' n : ℕ, (n : ℝ) * z ^ (n - 1) * (p n).eval σ) z := by
  obtain ⟨M, _, hM⟩ := hp.majorant (|z| + 1) |σ|
  let t : Set ℝ := Set.Ioo (z - 1) (z + 1)
  have hz_mem : z ∈ t := ⟨by linarith, by linarith⟩
  have ht_abs : ∀ w ∈ t, |w| ≤ |z| + 1 := fun w hw ↦
    abs_le.mpr ⟨by linarith [hw.1, neg_le_abs z], by linarith [hw.2, le_abs_self z]⟩
  have hu : Summable (fun n : ℕ ↦ M * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n) := by
    simpa [mul_assoc] using (summable_pow_mul_half_pow 3).mul_left M
  exact hasDerivAt_tsum_of_isPreconnected
    (g' := fun (n : ℕ) w ↦ (n : ℝ) * w ^ (n - 1) * (p n).eval σ) hu isOpen_Ioo isPreconnected_Ioo
    (fun n w _ ↦ (hasDerivAt_pow n w).mul_const ((p n).eval σ))
    (fun n w hw ↦ by rw [Real.norm_eq_abs]; exact (hM n w σ (ht_abs w hw) le_rfl).2.2)
    hz_mem (hp.summable_norm z σ).of_norm hz_mem

private lemma IsRapidPolySeq.hasDerivAt_sigma {p : ℕ → ℝ[X]} (hp : IsRapidPolySeq p) (z σ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑' n : ℕ, z ^ n * (p n).eval s)
      (∑' n : ℕ, z ^ n * (p n).derivative.eval σ) σ := by
  obtain ⟨M, _, hM⟩ := hp.majorant |z| (|σ| + 1)
  let t : Set ℝ := Set.Ioo (σ - 1) (σ + 1)
  have hσ_mem : σ ∈ t := ⟨by linarith, by linarith⟩
  have ht_abs : ∀ s ∈ t, |s| ≤ |σ| + 1 := fun s hs ↦
    abs_le.mpr ⟨by linarith [hs.1, neg_le_abs σ], by linarith [hs.2, le_abs_self σ]⟩
  have hu : Summable (fun n : ℕ ↦ M * (n : ℝ) ^ 4 * (1 / 2 : ℝ) ^ n) := by
    simpa [mul_assoc] using (summable_pow_mul_half_pow 4).mul_left M
  exact hasDerivAt_tsum_of_isPreconnected
    (g' := fun (n : ℕ) s ↦ z ^ n * (p n).derivative.eval s) hu isOpen_Ioo isPreconnected_Ioo
    (fun n s _ ↦ ((p n).hasDerivAt s).const_mul (z ^ n))
    (fun n s hs ↦ by rw [Real.norm_eq_abs]; exact (hM n z s le_rfl (ht_abs s hs)).2.1)
    hσ_mem (hp.summable_norm z σ).of_norm hσ_mem

/-- Termwise $z$-derivative of `scaledKXX`. -/
theorem hasDerivAt_scaledKXX_z (z σ : ℝ) :
    HasDerivAt (fun w ↦ scaledKXX w σ) (∑' n : ℕ, (n : ℝ) * z ^ (n - 1) * (polyA n).eval σ) z :=
  isRapidPolySeq_polyA.hasDerivAt_z z σ
/-- Termwise $z$-derivative of `scaledKXY`. -/
theorem hasDerivAt_scaledKXY_z (z σ : ℝ) :
    HasDerivAt (fun w ↦ scaledKXY w σ) (∑' n : ℕ, (n : ℝ) * z ^ (n - 1) * (polyB n).eval σ) z :=
  isRapidPolySeq_polyB.hasDerivAt_z z σ
/-- Termwise $z$-derivative of `scaledKYX`. -/
theorem hasDerivAt_scaledKYX_z (z σ : ℝ) :
    HasDerivAt (fun w ↦ scaledKYX w σ) (∑' n : ℕ, (n : ℝ) * z ^ (n - 1) * (polyC n).eval σ) z :=
  isRapidPolySeq_polyC.hasDerivAt_z z σ
/-- Termwise $z$-derivative of `scaledKYY`. -/
theorem hasDerivAt_scaledKYY_z (z σ : ℝ) :
    HasDerivAt (fun w ↦ scaledKYY w σ) (∑' n : ℕ, (n : ℝ) * z ^ (n - 1) * (polyD n).eval σ) z :=
  isRapidPolySeq_polyD.hasDerivAt_z z σ
/-- Termwise $\sigma$-derivative of `scaledKXX`. -/
theorem hasDerivAt_scaledKXX_sigma (z σ : ℝ) :
    HasDerivAt (fun s ↦ scaledKXX z s) (∑' n : ℕ, z ^ n * (polyA n).derivative.eval σ) σ :=
  isRapidPolySeq_polyA.hasDerivAt_sigma z σ
/-- Termwise $\sigma$-derivative of `scaledKXY`. -/
theorem hasDerivAt_scaledKXY_sigma (z σ : ℝ) :
    HasDerivAt (fun s ↦ scaledKXY z s) (∑' n : ℕ, z ^ n * (polyB n).derivative.eval σ) σ :=
  isRapidPolySeq_polyB.hasDerivAt_sigma z σ
/-- Termwise $\sigma$-derivative of `scaledKYX`. -/
theorem hasDerivAt_scaledKYX_sigma (z σ : ℝ) :
    HasDerivAt (fun s ↦ scaledKYX z s) (∑' n : ℕ, z ^ n * (polyC n).derivative.eval σ) σ :=
  isRapidPolySeq_polyC.hasDerivAt_sigma z σ
/-- Termwise $\sigma$-derivative of `scaledKYY`. -/
theorem hasDerivAt_scaledKYY_sigma (z σ : ℝ) :
    HasDerivAt (fun s ↦ scaledKYY z s) (∑' n : ℕ, z ^ n * (polyD n).derivative.eval σ) σ :=
  isRapidPolySeq_polyD.hasDerivAt_sigma z σ

private lemma IsRapidPolySeq.contDiff_one {p : ℕ → ℝ[X]} (hp : IsRapidPolySeq p) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ ∑' n : ℕ, q.1 ^ n * (p n).eval q.2) := by
  let fz : ℝ × ℝ → ℝ := fun q ↦ ∑' n : ℕ, (n : ℝ) * q.1 ^ (n - 1) * (p n).eval q.2
  let fσ : ℝ × ℝ → ℝ := fun q ↦ ∑' n : ℕ, q.1 ^ n * (p n).derivative.eval q.2
  let L : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun q ↦
    fz q • ContinuousLinearMap.fst ℝ ℝ ℝ + fσ q • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst_norm : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [Prod.norm_def, one_mul]; exact le_max_left _ _
  have hsnd_norm : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [Prod.norm_def, one_mul]; exact le_max_right _ _
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨L, ?_, ?_⟩
  · have hcont_box : ∀ Z S : ℝ, ContinuousOn fz (Set.Ioo (-Z) Z ×ˢ Set.Ioo (-S) S) ∧
        ContinuousOn fσ (Set.Ioo (-Z) Z ×ˢ Set.Ioo (-S) S) := fun Z S ↦ by
      obtain ⟨M, _, hM⟩ := hp.majorant Z S
      have huz : Summable (fun n : ℕ ↦ M * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n) := by
        simpa [mul_assoc] using (summable_pow_mul_half_pow 3).mul_left M
      have huσ : Summable (fun n : ℕ ↦ M * (n : ℝ) ^ 4 * (1 / 2 : ℝ) ^ n) := by
        simpa [mul_assoc] using (summable_pow_mul_half_pow 4).mul_left M
      refine ⟨continuousOn_tsum (fun n ↦ ((continuous_const.fun_mul
          (continuous_fst.fun_pow (n - 1))).fun_mul
          ((p n).continuous.comp continuous_snd)).continuousOn) huz
          (fun n q hq ↦ by
            simpa [Real.norm_eq_abs] using
              (hM n q.1 q.2 (abs_lt.mpr hq.1).le (abs_lt.mpr hq.2).le).2.2),
        continuousOn_tsum (fun n ↦ ((continuous_fst.fun_pow n).fun_mul
          ((p n).derivative.continuous.comp continuous_snd)).continuousOn) huσ
          (fun n q hq ↦ by
            simpa [Real.norm_eq_abs] using
              (hM n q.1 q.2 (abs_lt.mpr hq.1).le (abs_lt.mpr hq.2).le).2.1)⟩
    have hnhds : ∀ q : ℝ × ℝ,
        Set.Ioo (-(|q.1| + 1)) (|q.1| + 1) ×ˢ Set.Ioo (-(|q.2| + 1)) (|q.2| + 1) ∈ 𝓝 q :=
      fun q ↦ (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨by linarith [neg_le_abs q.1], by linarith [le_abs_self q.1]⟩,
         ⟨by linarith [neg_le_abs q.2], by linarith [le_abs_self q.2]⟩⟩
    exact ((continuous_iff_continuousAt.mpr fun q ↦
        (hcont_box (|q.1| + 1) (|q.2| + 1)).1.continuousAt (hnhds q)).smul continuous_const).add
      ((continuous_iff_continuousAt.mpr fun q ↦
        (hcont_box (|q.1| + 1) (|q.2| + 1)).2.continuousAt (hnhds q)).smul continuous_const)
  · intro q
    let U : Set (ℝ × ℝ) := Set.Ioo (q.1 - 1) (q.1 + 1) ×ˢ Set.Ioo (q.2 - 1) (q.2 + 1)
    have hq_mem : q ∈ U := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨M, _, hM⟩ := hp.majorant (|q.1| + 1) (|q.2| + 1)
    let fn : ℕ → (ℝ × ℝ) → ℝ := fun n r ↦ r.1 ^ n * (p n).eval r.2
    let fn' : ℕ → (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ := fun n r ↦
      ((n : ℝ) * r.1 ^ (n - 1) * (p n).eval r.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (r.1 ^ n * (p n).derivative.eval r.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hfd : ∀ n r, HasFDerivAt (fn n) (fn' n r) r := fun n r ↦ by
      have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 ^ n)
          (((n : ℝ) * r.1 ^ (n - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) r :=
        ((hasDerivAt_pow n r.1).comp_hasFDerivAt r hasFDerivAt_fst).congr_fderiv (by ext <;> simp)
      have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ (p n).eval x.2)
          (((p n).derivative.eval r.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) r :=
        (((p n).hasDerivAt r.2).comp_hasFDerivAt r hasFDerivAt_snd).congr_fderiv (by ext <;> simp)
      exact (h1.fun_mul h2).congr_fderiv (by ext <;> simp [fn']; ring)
    have hu : Summable (fun n : ℕ ↦ M * ((n : ℝ) ^ 3 + (n : ℝ) ^ 4) * (1 / 2 : ℝ) ^ n) := by
      simpa [mul_add, add_mul, mul_assoc] using
        ((summable_pow_mul_half_pow 3).mul_left M).add ((summable_pow_mul_half_pow 4).mul_left M)
    have hfn'_bnd : ∀ n r, r ∈ U →
        ‖fn' n r‖ ≤ M * ((n : ℝ) ^ 3 + (n : ℝ) ^ 4) * (1 / 2 : ℝ) ^ n := fun n r hr ↦ by
      have hr1 : |r.1| ≤ |q.1| + 1 :=
        abs_le.mpr ⟨by linarith [hr.1.1, neg_le_abs q.1], by linarith [hr.1.2, le_abs_self q.1]⟩
      have hr2 : |r.2| ≤ |q.2| + 1 :=
        abs_le.mpr ⟨by linarith [hr.2.1, neg_le_abs q.2], by linarith [hr.2.2, le_abs_self q.2]⟩
      have hbd := hM n r.1 r.2 hr1 hr2
      have hnorm1 : ‖((n : ℝ) * r.1 ^ (n - 1) * (p n).eval r.2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ M * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left hfst_norm (abs_nonneg _)).trans (by simpa using hbd.2.2)
      have hnorm2 : ‖(r.1 ^ n * (p n).derivative.eval r.2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ M * (n : ℝ) ^ 4 * (1 / 2 : ℝ) ^ n := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left hsnd_norm (abs_nonneg _)).trans (by simpa using hbd.2.1)
      exact (norm_add_le _ _).trans ((add_le_add hnorm1 hnorm2).trans_eq (by ring))
    have htsum := hasFDerivAt_tsum_of_isPreconnected hu (isOpen_Ioo.prod isOpen_Ioo)
      (isPreconnected_Ioo.prod isPreconnected_Ioo) (fun n r _ ↦ hfd n r) hfn'_bnd hq_mem
      (hp.summable_norm q.1 q.2).of_norm hq_mem
    have hsum_z : Summable (fun n : ℕ ↦ (n : ℝ) * q.1 ^ (n - 1) * (p n).eval q.2) :=
      summable_of_abs_le_pow_half 3 fun n ↦ (hM n q.1 q.2 (by linarith) (by linarith)).2.2
    have hsum_σ : Summable (fun n : ℕ ↦ q.1 ^ n * (p n).derivative.eval q.2) :=
      summable_of_abs_le_pow_half 4 fun n ↦ (hM n q.1 q.2 (by linarith) (by linarith)).2.1
    have hs1 := hsum_z.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have hs2 := hsum_σ.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact htsum.congr_fderiv (by
      rw [show (∑' n : ℕ, fn' n q) = _ from hs1.tsum_add hs2,
        hsum_z.tsum_smul_const, hsum_σ.tsum_smul_const])

/-- All four scaled kernels are $C^1$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem scaledK_contDiff_one :
    ContDiff ℝ 1 (Function.uncurry scaledKXX) ∧
    ContDiff ℝ 1 (Function.uncurry scaledKXY) ∧
    ContDiff ℝ 1 (Function.uncurry scaledKYX) ∧
    ContDiff ℝ 1 (Function.uncurry scaledKYY) :=
  ⟨isRapidPolySeq_polyA.contDiff_one, isRapidPolySeq_polyB.contDiff_one,
   isRapidPolySeq_polyC.contDiff_one, isRapidPolySeq_polyD.contDiff_one⟩

private lemma summable_norm_exp_div (w : ℝ) :
    Summable (fun j : ℕ ↦ ‖w ^ j / (j.factorial : ℝ)‖) :=
  (NormedSpace.expSeries_div_hasSum_exp |w|).summable.congr fun j ↦ by
    simp only [Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.factorial)]

private lemma exp_scaled_range_term (α z σ : ℝ) {p : ℕ → ℝ[X]} (hp0 : p 0 = 0) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
      (α * z) ^ j / (j.factorial : ℝ) * (z ^ (n - j) * (p (n - j)).eval σ)) =
      z ^ n * ∑ j ∈ Finset.range n, (α ^ j / (j.factorial : ℝ)) * (p (n - j)).eval σ := by
  rw [Finset.sum_range_succ, Nat.sub_self, hp0, Polynomial.eval_zero, mul_zero, mul_zero,
    add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mul_pow, show α ^ j * z ^ j / (j.factorial : ℝ) * (z ^ (n - j) * (p (n - j)).eval σ) =
      (z ^ j * z ^ (n - j)) * ((α ^ j / (j.factorial : ℝ)) * (p (n - j)).eval σ) by ring,
    ← pow_add, Nat.add_sub_cancel' (Finset.mem_range.mp hj).le]

private lemma exp_mul_scaled_eq_tsum (α z σ : ℝ) (p : ℕ → ℝ[X]) (hp0 : p 0 = 0)
    (hsum_p : Summable (fun n : ℕ ↦ ‖z ^ n * (p n).eval σ‖)) :
    Real.exp (α * z) * (∑' n : ℕ, z ^ n * (p n).eval σ) =
      ∑' n : ℕ, z ^ n * (∑ j ∈ Finset.range n, (α ^ j / (j.factorial : ℝ)) *
        (p (n - j)).eval σ) := by
  have hexp : Real.exp (α * z) = ∑' j : ℕ, (α * z) ^ j / (j.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (summable_norm_exp_div (α * z)) hsum_p]
  exact tsum_congr (exp_scaled_range_term α z σ hp0)

/-- Diagonal values of the scaled kernels at $\sigma = 1$:
$k^{\xi\xi}(z, 1) = z/2$, $k^{\xi\eta}(z, 1) = (e^{-2z} - 1)/4$,
$k^{\eta\xi}(z, 1) = (e^{2z} - 1)/4$, $k^{\eta\eta}(z, 1) = -z/2$. -/
theorem scaledK_eval_one (z : ℝ) :
    scaledKXX z 1 = z / 2 ∧ scaledKXY z 1 = (Real.exp (-2 * z) - 1) / 4 ∧
    scaledKYX z 1 = (Real.exp (2 * z) - 1) / 4 ∧ scaledKYY z 1 = -z / 2 := by
  have hXX_all : ∀ w : ℝ, scaledKXX w 1 = w / 2 := fun w ↦ by
    rw [scaledKXX, tsum_eq_single 1]
    · simp [polyA_one]; ring
    · intro n hn
      rcases eq_or_ne n 0 with rfl | hn0; · simp [polyA_zero]
      rw [polyA_eval_one_eq_zero (by omega), mul_zero]
  have hexp_sum : ∀ w α : ℝ,
      (∑' n : ℕ, if n = 0 then (0 : ℝ) else w ^ n * (α ^ n / (4 * (n.factorial : ℝ)))) =
        (Real.exp (α * w) - 1) / 4 := fun w α ↦ by
    have hs : HasSum (fun n : ℕ ↦ (α * w) ^ n / (n.factorial : ℝ)) (Real.exp (α * w)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (α * w)
    have hsplit := hs.tsum_eq; rw [hs.summable.tsum_eq_zero_add] at hsplit
    have hsub : (∑' n : ℕ, (α * w) ^ (n + 1) / ((n + 1).factorial : ℝ)) =
        Real.exp (α * w) - 1 := by simp at hsplit; linarith
    have hdiv : Summable (fun n : ℕ ↦
        if n = 0 then (0 : ℝ) else w ^ n * (α ^ n / (4 * (n.factorial : ℝ)))) :=
      Summable.of_norm_bounded ((summable_norm_exp_div (α * w)).div_const (4 : ℝ)) fun n ↦ by
        by_cases hn : n = 0; · simp [hn]
        simp only [hn, ↓reduceIte, Real.norm_eq_abs]
        rw [show w ^ n * (α ^ n / (4 * (n.factorial : ℝ))) =
          ((α * w) ^ n / (n.factorial : ℝ)) / 4 by rw [mul_pow]; ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [hdiv.tsum_eq_zero_add, ite_eq_left rfl, zero_add]
    have hterm : ∀ n : ℕ, (if n + 1 = 0 then (0 : ℝ)
        else w ^ (n + 1) * (α ^ (n + 1) / (4 * ((n + 1).factorial : ℝ)))) =
        ((α * w) ^ (n + 1) / ((n + 1).factorial : ℝ)) / 4 := fun n ↦ by
      simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [mul_pow]; ring
    simp_rw [hterm, tsum_div_const, hsub]
  have hXY_all : ∀ w : ℝ, scaledKXY w 1 = (Real.exp (-2 * w) - 1) / 4 := fun w ↦ by
    rw [scaledKXY, ← hexp_sum w (-2)]; congr 1; ext n
    cases n with | zero => simp [polyB_zero] | succ m => simp [polyB_eval_one (Nat.succ_pos m)]
  exact ⟨hXX_all z, hXY_all z, by rw [scaledKYX_eq_scaledKXY_neg, hXY_all (-z)]; ring_nf,
    by rw [scaledKYY_eq_scaledKXX_neg, hXX_all (-z)]⟩

private lemma scaledK_pde_xx (z σ : ℝ) (hσ : σ ≠ 0) :
    (1 - σ) * (∑' n : ℕ, z ^ n * (polyA n).derivative.eval σ) +
      z * (∑' n : ℕ, (n : ℝ) * z ^ (n - 1) * (polyA n).eval σ) -
      (3 / 2 : ℝ) * scaledKXX z σ + (scaledKXX z σ + scaledKXY z σ) / (2 * σ) +
      (Real.exp (-2 * z) / 2) * scaledKYX z σ = 0 := by
  obtain ⟨M, _, hM⟩ := isRapidPolySeq_polyA.majorant |z| |σ|
  have hA := (summable_scaled_terms z σ).1.of_norm
  have hB := (summable_scaled_terms z σ).2.1.of_norm
  have hAd := summable_of_abs_le_pow_half 4 fun n ↦ (hM n z σ le_rfl le_rfl).2.1
  have hAz := summable_of_abs_le_pow_half 3 fun n ↦ (hM n z σ le_rfl le_rfl).2.2
  have hnormC := (summable_scaled_terms z σ).2.2.1
  have hEC : Summable (fun n : ℕ ↦ z ^ n * (∑ j ∈ Finset.range n,
      ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * (polyC (n - j)).eval σ)) := by
    have hsum_e := summable_norm_exp_div (-2 * z)
    exact (summable_sum_mul_range_of_summable_norm' hsum_e hsum_e.of_norm
      hnormC hnormC.of_norm).congr (exp_scaled_range_term (-2) z σ polyC_zero)
  have h1 := hAd.mul_left (1 - σ); have h2 := hAz.mul_left z
  have h3 := hA.mul_left (-(3 / 2 : ℝ)); have h4 := (hA.add hB).div_const (2 * σ)
  have h5 := hEC.mul_left (1 / 2 : ℝ)
  have hzero : (∑' n : ℕ, (1 - σ) * (z ^ n * (polyA n).derivative.eval σ)) +
      (∑' n : ℕ, z * ((n : ℝ) * z ^ (n - 1) * (polyA n).eval σ)) +
      (∑' n : ℕ, -(3 / 2 : ℝ) * (z ^ n * (polyA n).eval σ)) +
      (∑' n : ℕ, (z ^ n * (polyA n).eval σ + z ^ n * (polyB n).eval σ) / (2 * σ)) +
      (∑' n : ℕ, (1 / 2 : ℝ) * (z ^ n * ∑ j ∈ Finset.range n,
        ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * (polyC (n - j)).eval σ)) = 0 := by
    rw [← h1.tsum_add h2, ← (h1.add h2).tsum_add h3, ← ((h1.add h2).add h3).tsum_add h4,
      ← (((h1.add h2).add h3).add h4).tsum_add h5]
    suffices hterm : ∀ n : ℕ,
        (1 - σ) * (z ^ n * (polyA n).derivative.eval σ) +
          z * ((n : ℝ) * z ^ (n - 1) * (polyA n).eval σ) +
          -(3 / 2 : ℝ) * (z ^ n * (polyA n).eval σ) +
          (z ^ n * (polyA n).eval σ + z ^ n * (polyB n).eval σ) / (2 * σ) +
          (1 / 2 : ℝ) * (z ^ n * ∑ j ∈ Finset.range n,
            ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * (polyC (n - j)).eval σ) = 0 by
      simp_rw [hterm, tsum_zero]
    intro n; cases n with
    | zero => simp [polyA_zero, polyB_zero, polyC_zero]
    | succ m =>
      have hn : 1 ≤ m + 1 := Nat.succ_pos m
      have hsys := congrArg (Polynomial.eval σ) (poly_system_a hn)
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_finsetSum] at hsys
      have hdiv := divX_eval_of_eval_zero
        (by rw [Polynomial.eval_add, polyA_add_polyB_eval_zero (m + 1)]) hσ
      rw [Polynomial.eval_add] at hdiv; rw [hdiv] at hsys
      have hpow_z : z * (((m + 1 : ℕ) : ℝ) * z ^ m * (polyA (m + 1)).eval σ) =
          ((m + 1 : ℕ) : ℝ) * (z ^ (m + 1) * (polyA (m + 1)).eval σ) := by rw [pow_succ]; ring
      have hIco : (∑ j ∈ Finset.range (m + 1),
          ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * (polyC (m + 1 - j)).eval σ) =
          (polyC (m + 1)).eval σ + ∑ j ∈ Finset.Ico 1 (m + 1),
            ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * (polyC (m + 1 - j)).eval σ := by
        rw [show Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
          Finset.sum_insert (by simp)]; simp
      rw [Nat.add_sub_cancel, hpow_z, hIco]
      have hrew : (1 - σ) * (z ^ (m + 1) * (polyA (m + 1)).derivative.eval σ) +
          ((m + 1 : ℕ) : ℝ) * (z ^ (m + 1) * (polyA (m + 1)).eval σ) +
          -(3 / 2 : ℝ) * (z ^ (m + 1) * (polyA (m + 1)).eval σ) +
          (z ^ (m + 1) * (polyA (m + 1)).eval σ + z ^ (m + 1) * (polyB (m + 1)).eval σ) /
            (2 * σ) + (1 / 2 : ℝ) * (z ^ (m + 1) * ((polyC (m + 1)).eval σ +
            ∑ j ∈ Finset.Ico 1 (m + 1),
              (-2 : ℝ) ^ j / (j.factorial : ℝ) * (polyC (m + 1 - j)).eval σ)) =
          z ^ (m + 1) * (((1 - σ) * (polyA (m + 1)).derivative.eval σ +
            (((m + 1 : ℕ) : ℝ) - 3 / 2) * (polyA (m + 1)).eval σ +
            1 / 2 * (((polyA (m + 1)).eval σ + (polyB (m + 1)).eval σ) / σ) +
            1 / 2 * (polyC (m + 1)).eval σ) + 1 / 2 * ∑ j ∈ Finset.Ico 1 (m + 1),
              (-2 : ℝ) ^ j / (j.factorial : ℝ) * (polyC (m + 1 - j)).eval σ) := by
        field_simp [hσ]; ring
      rw [hrew, hsys]; ring
  have hE : (Real.exp (-2 * z) / 2) * scaledKYX z σ =
      ∑' n : ℕ, (1 / 2 : ℝ) * (z ^ n * ∑ j ∈ Finset.range n,
        ((-2 : ℝ) ^ j / (j.factorial : ℝ)) * (polyC (n - j)).eval σ) := by
    rw [div_mul_eq_mul_div, scaledKYX, exp_mul_scaled_eq_tsum (-2) z σ polyC polyC_zero hnormC,
      div_eq_mul_inv, mul_comm, ← tsum_mul_left]; simp [one_div]
  rw [tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_div_const, hA.tsum_add hB, ← hE] at hzero
  rw [scaledKXX, scaledKXY]; linarith

/-- Scaled PDE system satisfied by `(scaledKXX, scaledKXY, scaledKYX, scaledKYY)` for all
$z \in \mathbb{R}$ and $\sigma \ne 0$. -/
theorem scaledK_pde (z σ : ℝ) (hσ : σ ≠ 0) :
    ((1 - σ) * (∑' n : ℕ, z ^ n * (polyA n).derivative.eval σ) +
      z * (∑' n : ℕ, (n : ℝ) * z ^ (n - 1) * (polyA n).eval σ) -
      (3 / 2 : ℝ) * scaledKXX z σ + (scaledKXX z σ + scaledKXY z σ) / (2 * σ) +
      (Real.exp (-2 * z) / 2) * scaledKYX z σ = 0) ∧
    (-(1 + σ) * (∑' n : ℕ, z ^ n * (polyB n).derivative.eval σ) +
      z * (∑' n : ℕ, (n : ℝ) * z ^ (n - 1) * (polyB n).eval σ) -
      (3 / 2 : ℝ) * scaledKXY z σ - (scaledKXX z σ + scaledKXY z σ) / (2 * σ) +
      (Real.exp (-2 * z) / 2) * scaledKYY z σ = 0) ∧
    (-(1 + σ) * (∑' n : ℕ, z ^ n * (polyC n).derivative.eval σ) +
      z * (∑' n : ℕ, (n : ℝ) * z ^ (n - 1) * (polyC n).eval σ) -
      (3 / 2 : ℝ) * scaledKYX z σ - (scaledKYX z σ + scaledKYY z σ) / (2 * σ) +
      (Real.exp (2 * z) / 2) * scaledKXX z σ = 0) ∧
    ((1 - σ) * (∑' n : ℕ, z ^ n * (polyD n).derivative.eval σ) +
      z * (∑' n : ℕ, (n : ℝ) * z ^ (n - 1) * (polyD n).eval σ) -
      (3 / 2 : ℝ) * scaledKYY z σ + (scaledKYX z σ + scaledKYY z σ) / (2 * σ) +
      (Real.exp (2 * z) / 2) * scaledKXY z σ = 0) := by
  have hxy_all : ∀ w s : ℝ, s ≠ 0 →
      -(1 + s) * (∑' n : ℕ, w ^ n * (polyB n).derivative.eval s) +
        w * (∑' n : ℕ, (n : ℝ) * w ^ (n - 1) * (polyB n).eval s) - (3 / 2 : ℝ) * scaledKXY w s -
        (scaledKXX w s + scaledKXY w s) / (2 * s) +
        (Real.exp (-2 * w) / 2) * scaledKYY w s = 0 := fun w s hs ↦ by
    have h := scaledK_pde_xx w (-s) (neg_ne_zero.mpr hs)
    have hB' : ∀ n : ℕ, (polyA n).derivative.eval (-s) = (polyB n).derivative.eval s := fun n ↦ by
      have hd : (polyB n).derivative = (polyA n).derivative.comp (-X) := by
        rw [polyB_def, Polynomial.derivative_neg, Polynomial.derivative_comp,
          Polynomial.derivative_neg, Polynomial.derivative_X]; ring
      rw [hd, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
    have hBz : (∑' n : ℕ, (n : ℝ) * w ^ (n - 1) * (polyA n).eval (-s)) =
        -(∑' n : ℕ, (n : ℝ) * w ^ (n - 1) * (polyB n).eval s) := by
      rw [← tsum_neg]; congr 1; ext n; rw [polyB_eval]; ring
    simp_rw [hB'] at h
    rw [hBz, show scaledKXX w (-s) = -scaledKXY w s by rw [scaledKXY_eq_neg_scaledKXX, neg_neg],
      show scaledKXY w (-s) = -scaledKXX w s by rw [scaledKXY_eq_neg_scaledKXX, neg_neg],
      show scaledKYX w (-s) = -scaledKYY w s by
        rw [scaledKYX_eq_scaledKXY_neg, scaledKXY_eq_neg_scaledKXX, neg_neg,
          ← scaledKYY_eq_scaledKXX_neg],
      show (-scaledKXY w s + -scaledKXX w s) / (2 * -s) =
        (scaledKXX w s + scaledKXY w s) / (2 * s) by field_simp [hs]; ring] at h; linarith
  have hneg_z_deriv : ∀ (p q : ℕ → ℝ[X]), (∀ n, q n = ((-1 : ℝ) ^ n) • p n) →
      (∑' n : ℕ, (-z) ^ n * (p n).derivative.eval σ) =
        ∑' n : ℕ, z ^ n * (q n).derivative.eval σ := fun p q hpq ↦ by
    congr 1; ext n; rw [hpq n, Polynomial.derivative_smul, Polynomial.eval_smul, smul_eq_mul,
      neg_eq_neg_one_mul, mul_pow]; ring
  have hneg_z_term : ∀ (p q : ℕ → ℝ[X]), p 0 = 0 → q 0 = 0 →
      (∀ n, (q n).eval σ = (-1 : ℝ) ^ n * (p n).eval σ) →
      (-z) * (∑' n : ℕ, (n : ℝ) * (-z) ^ (n - 1) * (p n).eval σ) =
        z * (∑' n : ℕ, (n : ℝ) * z ^ (n - 1) * (q n).eval σ) := fun p q hp0 hq0 hpq ↦ by
    rw [← tsum_mul_left, ← tsum_mul_left]; congr 1; ext n; cases n with
    | zero => simp [hp0, hq0]
    | succ m =>
      rw [Nat.add_sub_cancel, hpq (m + 1),
        show (-z) * (((m + 1 : ℕ) : ℝ) * (-z) ^ m * (p (m + 1)).eval σ) =
          ((m + 1 : ℕ) : ℝ) * (-z) ^ (m + 1) * (p (m + 1)).eval σ by rw [pow_succ]; ring,
        neg_eq_neg_one_mul, mul_pow, pow_succ]; ring
  refine ⟨scaledK_pde_xx z σ hσ, hxy_all z σ hσ, ?_, ?_⟩
  · have h := hxy_all (-z) σ hσ
    rw [hneg_z_deriv polyB polyC polyC_def,
      hneg_z_term polyB polyC polyB_zero polyC_zero (fun n ↦ polyC_eval n σ),
      ← scaledKYX_eq_scaledKXY_neg, ← scaledKYY_eq_scaledKXX_neg,
      show scaledKYY (-z) σ = scaledKXX z σ by rw [scaledKYY_eq_scaledKXX_neg, neg_neg],
      show Real.exp (-2 * -z) = Real.exp (2 * z) by ring_nf,
      show scaledKYY z σ + scaledKYX z σ = scaledKYX z σ + scaledKYY z σ by ring] at h; exact h
  · have h := scaledK_pde_xx (-z) σ hσ
    rw [hneg_z_deriv polyA polyD polyD_def,
      hneg_z_term polyA polyD polyA_zero polyD_zero (fun n ↦ polyD_eval n σ),
      ← scaledKYY_eq_scaledKXX_neg, ← scaledKYX_eq_scaledKXY_neg,
      show scaledKYX (-z) σ = scaledKXY z σ by rw [scaledKYX_eq_scaledKXY_neg, neg_neg],
      show Real.exp (-2 * -z) = Real.exp (2 * z) by ring_nf,
      show scaledKYY z σ + scaledKYX z σ = scaledKYX z σ + scaledKYY z σ by ring] at h; exact h

end Papers.arxiv_2609_14947
