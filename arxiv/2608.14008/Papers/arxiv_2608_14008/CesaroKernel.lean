module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "Cesaro Means along
   Polynomial Subsequences of Fourier Partial Sums at Lebesgue Points", arXiv:2608.14008v1,
   https://arxiv.org/abs/2608.14008v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Summability.Convergence
public import PaperLib.Analysis.Fourier.Summability.Kernels
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Cesàro Numbers, Subsequential Means, Lebesgue Points, and Kernel Representation

This module formalizes the foundational objects and preliminary identities for subsequential
Cesàro means of periodic Fourier partial sums on $\mathbb{T} = \mathbb{R} / (2\pi\mathbb{Z})$
under standard Lean axioms:

1. Fourier coefficient and symmetric partial sum formulas on `AddCircle (2 * Real.pi)` written as
   explicit integrals over $[-\pi, \pi]$ and exponential sums $\sum_{|m| \le n} \widehat{f}(m)
   e^{imx}$.
2. Generalized Cesàro binomial numbers $A_n^\beta = \binom{n + \beta}{n}$, their multiplicative
   product formula, positivity for $\beta > -1$, summation identity $\sum_{j=0}^N A_j^{\alpha-1}
   = A_N^\alpha$, first-difference identity and antitonicity for $0 < \alpha \le 1$, and global
   two-sided $(n + 1)^\beta$ asymptotic bounds $A_n^\beta \asymp_\beta (n + 1)^\beta$.
3. Subsequential $(C, \alpha)$ means $\sigma_{N,\alpha}^a f(x)$ along a sequence $a : \mathbb{N}
   \to \mathbb{N}$ and their specialization at $\alpha = 1$ to arithmetic means.
4. Lebesgue points on $\mathbb{T}$, continuity and almost-everywhere Lebesgue differentiation
   criteria for $f \in L^1(\mathbb{T})$, the symmetric difference $\varphi_x(t) = f(x+t) + f(x-t)
   - 2f(x)$ and its cumulative norm integral $\Phi_x(h) = \int_0^h |\varphi_x(t)|\,dt = o(h)$, and
   the Dirichlet-type kernel representation of $\sigma_{N,\alpha}^a f(x) - f(x)$ on $[0, \pi]$.

## Main declarations

* `Papers.«arxiv-2608.14008».instFactTwoPiPos`,
  `Papers.«arxiv-2608.14008».integrable_haarAddCircle_iff`,
  `Papers.«arxiv-2608.14008».fourierCoeff_eq_neg_pi_pi_integral`,
  `Papers.«arxiv-2608.14008».circlePartialSum_coe_eq_sum_exp`: Haar/Lebesgue integrability
  equivalence and classical exponential formulas on $\mathbb{R} / (2\pi\mathbb{Z})$.
* `Papers.«arxiv-2608.14008».cesaroNum`, `Papers.«arxiv-2608.14008».cesaroNum_succ`,
  `Papers.«arxiv-2608.14008».cesaroNum_eq_prod`, `Papers.«arxiv-2608.14008».cesaroNum_pos`,
  `Papers.«arxiv-2608.14008».sum_cesaroNum_sub_one`,
  `Papers.«arxiv-2608.14008».cesaroNum_sub_one_sub_succ`,
  `Papers.«arxiv-2608.14008».cesaroNum_sub_one_antitone`,
  `Papers.«arxiv-2608.14008».exists_pos_cesaroNum_bounds`,
  `Papers.«arxiv-2608.14008».isTheta_cesaroNum`: Cesàro numbers, algebraic identities, and
  asymptotic two-sided power bounds.
* `Papers.«arxiv-2608.14008».cesaroSubseqMean`,
  `Papers.«arxiv-2608.14008».cesaroSubseqMean_one_order`: subsequential $(C, \alpha)$ means of
  Fourier partial sums and the $\alpha = 1$ arithmetic-mean specialization.
* `Papers.«arxiv-2608.14008».IsLebesguePoint`,
  `Papers.«arxiv-2608.14008».IsLebesguePoint.of_continuousAt`,
  `Papers.«arxiv-2608.14008».ae_isLebesguePoint`: Lebesgue points on $\mathbb{T}$, continuity
  sufficiency, and almost-everywhere property for integrable functions.
* `Papers.«arxiv-2608.14008».symmDiff`, `Papers.«arxiv-2608.14008».symmDiffIntegral`,
  `Papers.«arxiv-2608.14008».IsLebesguePoint.symmDiffIntegral_isLittleO`,
  `Papers.«arxiv-2608.14008».cesaroSubseqNumer`, `Papers.«arxiv-2608.14008».cesaroSubseqKernel`,
  `Papers.«arxiv-2608.14008».cesaroSubseqMean_sub_eq_integral_kernel`: symmetric difference,
  cumulative integral $o(h)$ bound, subsequential Cesàro kernel, and integral representation of
  $\sigma_{N,\alpha}^a f(x) - f(x)$.

## Source correspondence

* Section 1 (Introduction, lines 88–121 of `Cesaro_polynomial_subsequences.tex`):
  Fourier coefficients $\widehat{f}(m)$, partial sums $S_n f(x)$, Cesàro numbers $A_n^\beta$,
  subsequential $(C, \alpha)$ means $\sigma_{N,\alpha}^a f(x)$, and Lebesgue points on
  $\mathbb{T}$.
* Section 2 (Proof of the Main Result, lines 174–217 and 405–410 of
  `Cesaro_polynomial_subsequences.tex`):
  Eq. `(2.1)` (`sum_cesaroNum_sub_one`), Eq. `(2.2)` (`exists_pos_cesaroNum_bounds`,
  `isTheta_cesaroNum`), $\Phi_x(h) = o(h)$ (`IsLebesguePoint.symmDiffIntegral_isLittleO`),
  Eq. `(2.3)` (`cesaroSubseqMean_sub_eq_integral_kernel`), and the Cesàro difference identity
  (`cesaroNum_sub_one_sub_succ`, `cesaroNum_sub_one_antitone`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Asymptotics Polynomial
open scoped Finset Topology

namespace Papers.arxiv_2608_14008

/-! ### 1. Circle Measure Instance and Fourier Coefficient / Partial Sum Formulas -/

/-- Positivity witness `0 < 2 * π` equipping `AddCircle (2 * Real.pi)` with its Haar and Lebesgue
measures. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Integrability with respect to normalized Haar measure `AddCircle.haarAddCircle` on
`AddCircle (2 * Real.pi)` is equivalent to integrability with respect to Lebesgue `volume`. -/
theorem integrable_haarAddCircle_iff {f : AddCircle (2 * Real.pi) → ℂ} :
    MeasureTheory.Integrable f (AddCircle.haarAddCircle (T := 2 * Real.pi)) ↔
      MeasureTheory.Integrable f := by
  rw [← memLp_one_iff_integrable, ← memLp_one_iff_integrable, MeasureTheory.memLp_haarAddCircle_iff]

private lemma fourier_two_pi_coe (m : ℤ) (x : ℝ) :
    fourier (T := 2 * Real.pi) m (x : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Explicit interval-integral formula on $[-\pi, \pi]$ for the $m$-th Fourier coefficient on
`AddCircle (2 * Real.pi)`. -/
theorem fourierCoeff_eq_neg_pi_pi_integral (f : AddCircle (2 * Real.pi) → ℂ) (m : ℤ) :
    fourierCoeff f m =
      (2 * Real.pi)⁻¹ •
        ∫ x in (-Real.pi)..Real.pi,
          f (x : AddCircle (2 * Real.pi)) * Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) := by
  rw [fourierCoeff_eq_intervalIntegral f m (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [fourier_two_pi_coe (-m) x, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- Exponential-sum representation of the $n$-th symmetric Fourier partial sum evaluated at a
real angle `x` modulo `2 * π`. -/
theorem circlePartialSum_coe_eq_sum_exp (n : ℕ) (f : AddCircle (2 * Real.pi) → ℂ) (x : ℝ) :
    AddCircle.circlePartialSum n f (x : AddCircle (2 * Real.pi)) =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        fourierCoeff f m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) := by
  rw [AddCircle.circlePartialSum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [fourier_two_pi_coe m x, smul_eq_mul, mul_comm]

/-! ### 2. Generalized Cesàro Binomial Numbers $A_n^\beta = \binom{n + \beta}{n}$ -/

/-- The generalized Cesàro number $A_n^\beta = \binom{n + \beta}{n}$. -/
noncomputable def cesaroNum (β : ℝ) (n : ℕ) : ℝ :=
  Ring.choose ((n : ℝ) + β) n

/-- Definitional unfolding of `cesaroNum`. -/
theorem cesaroNum_def (β : ℝ) (n : ℕ) :
    cesaroNum β n = Ring.choose ((n : ℝ) + β) n := by
  rfl

/-- Base value $A_0^\beta = 1$ for every $\beta \in \mathbb{R}$. -/
@[simp, grind =] theorem cesaroNum_zero (β : ℝ) : cesaroNum β 0 = 1 := by
  simp [cesaroNum]

/-- At order $\beta = 0$, $A_n^0 = 1$ for all $n \in \mathbb{N}$. -/
@[simp, grind =] theorem cesaroNum_zero_left (n : ℕ) : cesaroNum 0 n = 1 := by
  rw [cesaroNum, add_zero, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]

/-- At order $\beta = 1$, $A_n^1 = n + 1$ for all $n \in \mathbb{N}$. -/
@[simp, grind =] theorem cesaroNum_one_left (n : ℕ) : cesaroNum 1 n = (n : ℝ) + 1 := by
  have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [cesaroNum, hcast, Ring.choose_natCast, Nat.choose_succ_self_right, Nat.cast_add,
    Nat.cast_one]

/-- Multiplicative step recurrence $A_{n+1}^\beta = (1 + \beta / (n + 1)) A_n^\beta$. -/
theorem cesaroNum_succ (β : ℝ) (n : ℕ) :
    cesaroNum β (n + 1) = (1 + β / ((n : ℝ) + 1)) * cesaroNum β n := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpoch : (descPochhammer ℤ (n + 1)).smeval (((n + 1 : ℕ) : ℝ) + β) =
      (((n : ℝ) + 1 + β)) * (descPochhammer ℤ n).smeval ((n : ℝ) + β) := by
    rw [descPochhammer_succ_left, smeval_mul, smeval_comp, smeval_sub, smeval_X, smeval_one]
    simp only [pow_one, pow_zero, one_smul]
    congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  rw [cesaroNum, cesaroNum, Ring.choose_eq_smul, Ring.choose_eq_smul, hpoch,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, smul_eq_mul, smul_eq_mul]
  field_simp [hn1, hfac]

/-- Multiplicative product representation $A_n^\beta = \prod_{j=0}^{n-1} (1 + \beta / (j + 1))$. -/
theorem cesaroNum_eq_prod (β : ℝ) (n : ℕ) :
    cesaroNum β n = ∏ j ∈ Finset.range n, (1 + β / ((j : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ k ih => rw [cesaroNum_succ, ih, Finset.prod_range_succ, mul_comm]

/-- Strict positivity $A_n^\beta > 0$ for all $n \in \mathbb{N}$ whenever $\beta > -1$. -/
theorem cesaroNum_pos {β : ℝ} (hβ : -1 < β) (n : ℕ) : 0 < cesaroNum β n := by
  rw [cesaroNum_eq_prod]
  refine Finset.prod_pos fun j _ ↦ ?_
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [show 1 + β / ((j : ℝ) + 1) = ((j : ℝ) + 1 + β) / ((j : ℝ) + 1) by field_simp [hj.ne']]
  exact div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]) hj

/-- Nonnegativity $0 \le A_n^\beta$ for all $n \in \mathbb{N}$ whenever $\beta > -1$. -/
theorem cesaroNum_nonneg {β : ℝ} (hβ : -1 < β) (n : ℕ) : 0 ≤ cesaroNum β n :=
  (cesaroNum_pos hβ n).le

/-- Parallel summation identity $\sum_{j=0}^N A_j^{\alpha-1} = A_N^\alpha$ for all
$\alpha \in \mathbb{R}$ and $N \in \mathbb{N}$. -/
theorem sum_cesaroNum_sub_one (α : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), cesaroNum (α - 1) j = cesaroNum α N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, cesaroNum, cesaroNum, cesaroNum]
    have h1 : ((k + 1 : ℕ) : ℝ) + α = ((k : ℝ) + α) + 1 := by push_cast; ring
    have h2 : ((k + 1 : ℕ) : ℝ) + (α - 1) = (k : ℝ) + α := by push_cast; ring
    rw [h1, h2, Ring.choose_succ_succ ((k : ℝ) + α) k]

/-- First-difference identity $A_M^{\alpha-1} - A_{M+1}^{\alpha-1} = \frac{1-\alpha}{M+1}
A_M^{\alpha-1}$. -/
theorem cesaroNum_sub_one_sub_succ (α : ℝ) (M : ℕ) :
    cesaroNum (α - 1) M - cesaroNum (α - 1) (M + 1) =
      (1 - α) / ((M : ℝ) + 1) * cesaroNum (α - 1) M := by
  rw [cesaroNum_succ]
  have hM : ((M : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hM]
  ring

/-- For $0 < \alpha \le 1$, the sequence $M \mapsto A_M^{\alpha-1}$ is antitone
(nonincreasing). -/
theorem cesaroNum_sub_one_antitone {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    Antitone (cesaroNum (α - 1)) := by
  refine antitone_nat_of_succ_le fun M ↦ ?_
  have hdiff := cesaroNum_sub_one_sub_succ α M
  have hpos : 0 ≤ (1 - α) / ((M : ℝ) + 1) * cesaroNum (α - 1) M :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) (cesaroNum_nonneg (by linarith) M)
  linarith

private lemma log_one_add_bounds {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    u - 2 * u ^ 2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u := by
  have h1u : 0 < 1 + u := by linarith
  have hub := Real.log_le_sub_one_of_pos h1u
  refine ⟨?_, by linarith⟩
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hinv
  have halg : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1u.ne']; ring
  have hge : u - 2 * u ^ 2 ≤ u / (1 + u) := by
    rw [le_div_iff₀ h1u]
    have h2 : (0 : ℝ) ≤ u ^ 2 * (1 + 2 * u) := mul_nonneg (sq_nonneg u) (by linarith)
    nlinarith
  linarith

private lemma sum_inv_sq_Ico_le_two (j₀ n : ℕ) :
    ∑ j ∈ Finset.Ico j₀ n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  rcases le_or_gt n j₀ with hnj | hjn
  · rw [Finset.Ico_eq_empty_of_le hnj, Finset.sum_empty]; norm_num
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun _ _ _ ↦ by positivity).trans ?_
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, one_pow, div_one]
    have htele : ∀ k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
        1 / ((k : ℝ) + 1) - 1 / (((k : ℝ) + 1) + 1) := by
      intro k
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hsub : (1 : ℝ) / ((k : ℝ) + 1) - 1 / (((k : ℝ) + 1) + 1) =
          1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        rw [show ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 by ring]; field_simp [hk1.ne', hk2.ne']; ring
      rw [hsub, show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
      exact one_div_le_one_div_of_le (mul_pos hk1 hk2) (by nlinarith)
    have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.range m) ↦ htele k
    have hsum_eq : ∑ k ∈ Finset.range m, (1 / ((k : ℝ) + 1) - 1 / (((k : ℝ) + 1) + 1)) =
        1 - 1 / ((m : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
        Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) m
    linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity]

private lemma log_np1_eq_sum_range (n : ℕ) :
    Real.log ((n : ℝ) + 1) = ∑ j ∈ Finset.range n, Real.log (1 + 1 / ((j : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmul : ((k : ℝ) + 1) * (1 + 1 / ((k : ℝ) + 1)) = ((k + 1 : ℕ) : ℝ) + 1 := by
      field_simp [hk1.ne']; push_cast; ring
    rw [← Real.log_mul hk1.ne' (by positivity), hmul]

/-- Global two-sided $(n + 1)^\beta$ bounds for $A_n^\beta$ when $\beta > -1$: there exist
constants $c_1, c_2 > 0$ depending only on $\beta$ such that
$c_1 (n + 1)^\beta \le A_n^\beta \le c_2 (n + 1)^\beta$ for every $n \in \mathbb{N}$. -/
theorem exists_pos_cesaroNum_bounds {β : ℝ} (hβ : -1 < β) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ n : ℕ,
      c₁ * ((n : ℝ) + 1) ^ β ≤ cesaroNum β n ∧ cesaroNum β n ≤ c₂ * ((n : ℝ) + 1) ^ β := by
  let j₀ : ℕ := Nat.ceil (2 * |β|) + 1
  let g : ℕ → ℝ := fun j ↦
    Real.log (1 + β / ((j : ℝ) + 1)) - β * Real.log (1 + 1 / ((j : ℝ) + 1))
  let C₀ : ℝ := 2 * β ^ 2 + 2 * |β|
  let B : ℝ := (∑ j ∈ Finset.range j₀, |g j|) + 2 * C₀
  have hlog_ces (n : ℕ) :
      Real.log (cesaroNum β n) - β * Real.log ((n : ℝ) + 1) = ∑ j ∈ Finset.range n, g j := by
    have hne : ∀ j ∈ Finset.range n, 1 + β / ((j : ℝ) + 1) ≠ 0 := fun j _ ↦ by
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hrew : 1 + β / ((j : ℝ) + 1) = ((j : ℝ) + 1 + β) / ((j : ℝ) + 1) := by
        field_simp [hj.ne']
      rw [hrew]; exact (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]) hj).ne'
    rw [cesaroNum_eq_prod, Real.log_prod hne, log_np1_eq_sum_range, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  have hterm_tail {j : ℕ} (hj : j₀ ≤ j) : |g j| ≤ C₀ / ((j : ℝ) + 1) ^ 2 := by
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj_ge : 2 * |β| ≤ (j : ℝ) + 1 := by
      linarith [Nat.le_ceil (2 * |β|),
        (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_add_right_le hj)]
    have hu_abs : |β / ((j : ℝ) + 1)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hj1_pos, div_le_iff₀ hj1_pos]; linarith
    obtain ⟨hu1, hu2⟩ := log_one_add_bounds (abs_le.mp hu_abs).1
    obtain ⟨hv1, hv2⟩ := log_one_add_bounds
      (by linarith [show (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) by positivity] :
        -(1 / 2 : ℝ) ≤ 1 / ((j : ℝ) + 1))
    have hdiff1 : |Real.log (1 + β / ((j : ℝ) + 1)) - β / ((j : ℝ) + 1)| ≤
        2 * (β / ((j : ℝ) + 1)) ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiff2 : |Real.log (1 + 1 / ((j : ℝ) + 1)) - 1 / ((j : ℝ) + 1)| ≤
        2 * (1 / ((j : ℝ) + 1)) ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hgj_eq : g j = (Real.log (1 + β / ((j : ℝ) + 1)) - β / ((j : ℝ) + 1)) -
        β * (Real.log (1 + 1 / ((j : ℝ) + 1)) - 1 / ((j : ℝ) + 1)) := by dsimp only [g]; ring
    calc
      |g j| ≤ |Real.log (1 + β / ((j : ℝ) + 1)) - β / ((j : ℝ) + 1)| +
          |β| * |Real.log (1 + 1 / ((j : ℝ) + 1)) - 1 / ((j : ℝ) + 1)| := by
        rw [hgj_eq, ← abs_mul]; exact abs_sub _ _
      _ ≤ 2 * (β / ((j : ℝ) + 1)) ^ 2 + |β| * (2 * (1 / ((j : ℝ) + 1)) ^ 2) :=
        add_le_add hdiff1 (mul_le_mul_of_nonneg_left hdiff2 (abs_nonneg β))
      _ = C₀ / ((j : ℝ) + 1) ^ 2 := by dsimp only [C₀]; field_simp [hj1_pos.ne']
  have hbound_all (n : ℕ) : |Real.log (cesaroNum β n) - β * Real.log ((n : ℝ) + 1)| ≤ B := by
    rw [hlog_ces]
    have hC0 : 0 ≤ C₀ := by dsimp only [C₀]; positivity
    calc
      |∑ j ∈ Finset.range n, g j| ≤ ∑ j ∈ Finset.range n, |g j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ j ∈ Finset.range j₀, |g j|) + ∑ j ∈ Finset.Ico j₀ n, |g j| := by
        rcases le_or_gt n j₀ with hnj | hjn
        · rw [Finset.Ico_eq_empty_of_le hnj, Finset.sum_empty, add_zero]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnj)
            (fun _ _ _ ↦ abs_nonneg _)
        · rw [← Finset.sum_range_add_sum_Ico _ hjn.le]
      _ ≤ (∑ j ∈ Finset.range j₀, |g j|) + ∑ j ∈ Finset.Ico j₀ n, C₀ / ((j : ℝ) + 1) ^ 2 := by
        gcongr with j hj; exact hterm_tail (Finset.mem_Ico.mp hj).1
      _ = (∑ j ∈ Finset.range j₀, |g j|) +
          C₀ * ∑ j ∈ Finset.Ico j₀ n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (∑ j ∈ Finset.range j₀, |g j|) + C₀ * 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le_two j₀ n) hC0)
      _ = B := by dsimp only [B]; ring
  refine ⟨Real.exp (-B), Real.exp_pos _, Real.exp B, Real.exp_pos _, fun n ↦ ?_⟩
  have hces_pos : 0 < cesaroNum β n := cesaroNum_pos hβ n
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨hlow, hhigh⟩ := abs_sub_le_iff.mp (hbound_all n)
  have hexp_ces : Real.exp (Real.log (cesaroNum β n)) = cesaroNum β n := Real.exp_log hces_pos
  have hexp_rpow (c : ℝ) :
      Real.exp c * ((n : ℝ) + 1) ^ β = Real.exp (c + β * Real.log ((n : ℝ) + 1)) := by
    rw [Real.rpow_def_of_pos hn1_pos, ← Real.exp_add, mul_comm (Real.log _)]
  exact ⟨by rw [hexp_rpow (-B), ← hexp_ces]; exact Real.exp_le_exp.mpr (by linarith),
    by rw [hexp_rpow B, ← hexp_ces]; exact Real.exp_le_exp.mpr (by linarith)⟩

/-- Asymptotic equivalence $A_n^\beta = \Theta((n + 1)^\beta)$ as $n \to \infty$ for every
$\beta > -1$. -/
theorem isTheta_cesaroNum {β : ℝ} (hβ : -1 < β) :
    (fun n : ℕ ↦ cesaroNum β n) =Θ[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ) + 1) ^ β) := by
  obtain ⟨c₁, hc₁, c₂, _, hb⟩ := exists_pos_cesaroNum_bounds hβ
  refine ⟨IsBigO.of_bound c₂ (Eventually.of_forall fun n ↦ ?_),
    IsBigO.of_bound c₁⁻¹ (Eventually.of_forall fun n ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (cesaroNum_nonneg hβ n),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) β)]
    exact (hb n).2
  · rw [Real.norm_of_nonneg (cesaroNum_nonneg hβ n),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) β)]
    exact (le_inv_mul_iff₀ hc₁).mpr (mul_comm c₁ _ ▸ (hb n).1)

/-! ### 3. Subsequential $(C, \alpha)$ Means $\sigma_{N,\alpha}^a f(x)$ -/

/-- The subsequential $(C, \alpha)$ mean $\sigma_{N,\alpha}^a f(x) = \frac{1}{A_{N-1}^\alpha}
\sum_{k=1}^N A_{N-k}^{\alpha-1} S_{a_k} f(x)$ of periodic Fourier partial sums on
`AddCircle (2 * Real.pi)` (`0` when `N = 0`). -/
noncomputable def cesaroSubseqMean (α : ℝ) (a : ℕ → ℕ) (N : ℕ)
    (f : AddCircle (2 * Real.pi) → ℂ) (x : AddCircle (2 * Real.pi)) : ℂ :=
  (cesaroNum α (N - 1))⁻¹ •
    ∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k) • AddCircle.circlePartialSum (a k) f x

/-- Function-level definitional formula for `cesaroSubseqMean`. -/
theorem cesaroSubseqMean_def (α : ℝ) (a : ℕ → ℕ) (N : ℕ) (f : AddCircle (2 * Real.pi) → ℂ) :
    cesaroSubseqMean α a N f = fun x ↦
      (cesaroNum α (N - 1))⁻¹ •
        ∑ k ∈ Finset.Icc 1 N,
          cesaroNum (α - 1) (N - k) • AddCircle.circlePartialSum (a k) f x := by
  ext x; rfl

/-- Pointwise evaluation formula for `cesaroSubseqMean`. -/
@[grind =] theorem cesaroSubseqMean_apply (α : ℝ) (a : ℕ → ℕ) (N : ℕ)
    (f : AddCircle (2 * Real.pi) → ℂ) (x : AddCircle (2 * Real.pi)) :
    cesaroSubseqMean α a N f x =
      (cesaroNum α (N - 1))⁻¹ •
        ∑ k ∈ Finset.Icc 1 N,
          cesaroNum (α - 1) (N - k) • AddCircle.circlePartialSum (a k) f x := by
  rfl

/-- At `N = 0`, the subsequential Cesàro mean `cesaroSubseqMean α a 0 f x` vanishes. -/
@[simp, grind =] theorem cesaroSubseqMean_zero (α : ℝ) (a : ℕ → ℕ)
    (f : AddCircle (2 * Real.pi) → ℂ) (x : AddCircle (2 * Real.pi)) :
    cesaroSubseqMean α a 0 f x = 0 := by
  simp [cesaroSubseqMean]

/-- At order $\alpha = 1$ and $N \ge 1$, `cesaroSubseqMean 1 a N f x` reduces to the arithmetic
mean $\frac{1}{N} \sum_{k=1}^N S_{a_k} f(x)$. -/
theorem cesaroSubseqMean_one_order (a : ℕ → ℕ) {N : ℕ} (hN : 1 ≤ N)
    (f : AddCircle (2 * Real.pi) → ℂ) (x : AddCircle (2 * Real.pi)) :
    cesaroSubseqMean 1 a N f x =
      (N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N, AddCircle.circlePartialSum (a k) f x := by
  rw [cesaroSubseqMean_apply, cesaroNum_one_left, Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sub_self, cesaroNum_zero_left, one_smul]

/-! ### 4. Lebesgue Points, Symmetric Difference, and Kernel Representation -/

/-- A point $x \in \mathbb{T} = \mathbb{R} / (2\pi\mathbb{Z})$ is a **Lebesgue point** of
$f : \mathbb{T} \to \mathbb{C}$ if $\int_{-h}^h \|f(x + t) - f(x)\|\,dt = o(h)$ as
$h \downarrow 0$. -/
def IsLebesguePoint (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) : Prop :=
  (fun h : ℝ ↦ ∫ t in (-h)..h, ‖f (x + (t : AddCircle (2 * Real.pi))) - f x‖)
    =o[nhdsWithin 0 (Set.Ioi 0)] id

/-- Definitional `Iff` characterization of `IsLebesguePoint`. -/
@[simp, grind =] theorem isLebesguePoint_iff (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) :
    IsLebesguePoint f x ↔
      (fun h : ℝ ↦ ∫ t in (-h)..h, ‖f (x + (t : AddCircle (2 * Real.pi))) - f x‖)
        =o[nhdsWithin 0 (Set.Ioi 0)] id := by
  rfl

/-- Characterization of `IsLebesguePoint` via convergence of the symmetric integral average to
`0` as $h \downarrow 0$. -/
theorem isLebesguePoint_iff_tendsto (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) :
    IsLebesguePoint f x ↔
      Filter.Tendsto
        (fun h : ℝ ↦ h⁻¹ * ∫ t in (-h)..h, ‖f (x + (t : AddCircle (2 * Real.pi))) - f x‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hne : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
      id h = 0 → (∫ t in (-h)..h, ‖f (x + (t : AddCircle (2 * Real.pi))) - f x‖) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with h hh h0
    exact absurd h0 (ne_of_gt (Set.mem_Ioi.mp hh))
  rw [isLebesguePoint_iff, isLittleO_iff_tendsto' hne]
  exact Filter.tendsto_congr fun h ↦ by simp [div_eq_inv_mul]

private lemma periodic_lift_two_pi {E : Type*} (g : AddCircle (2 * Real.pi) → E) :
    Function.Periodic (fun t : ℝ ↦ g (t : AddCircle (2 * Real.pi))) (2 * Real.pi) := by
  intro t
  dsimp only
  rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]

private lemma intervalIntegrable_lift_of_integrable {E : Type*} [NormedAddCommGroup E]
    {g : AddCircle (2 * Real.pi) → E} (hg : MeasureTheory.Integrable g) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ g (t : AddCircle (2 * Real.pi))) MeasureTheory.volume a b := by
  refine (periodic_lift_two_pi g).intervalIntegrable₀ Real.two_pi_pos.ne' ?_ a b
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
  have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) 0
  rw [zero_add] at hmp
  exact hmp.integrable_comp_of_integrable hg

private lemma integrable_shift_norm_sub {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : MeasureTheory.Integrable f) (x : AddCircle (2 * Real.pi)) :
    MeasureTheory.Integrable (fun z : AddCircle (2 * Real.pi) ↦ ‖f (x + z) - f x‖) :=
  (((measurePreserving_add_left volume x).integrable_comp_of_integrable hf).sub
    (integrable_const (f x))).norm

private lemma integrable_sub_shift_norm_sub {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : MeasureTheory.Integrable f) (x : AddCircle (2 * Real.pi)) :
    MeasureTheory.Integrable (fun z : AddCircle (2 * Real.pi) ↦ ‖f (x - z) - f x‖) :=
  (((Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable hf).sub
    (integrable_const (f x))).norm

/-- Every point of continuity of an integrable function $f \in L^1(\mathbb{T})$ is a Lebesgue
point of $f$. -/
theorem IsLebesguePoint.of_continuousAt {f : AddCircle (2 * Real.pi) → ℂ}
    {x : AddCircle (2 * Real.pi)} (hf : MeasureTheory.Integrable f) (hc : ContinuousAt f x) :
    IsLebesguePoint f x := by
  rw [isLebesguePoint_iff, isLittleO_iff]
  intro c hc_pos
  have hcont : ContinuousAt (fun t : ℝ ↦ ‖f (x + (t : AddCircle (2 * Real.pi))) - f x‖) 0 := by
    have h1 : ContinuousAt (fun t : ℝ ↦ x + (t : AddCircle (2 * Real.pi))) 0 :=
      continuousAt_const.add (AddCircle.continuous_mk' (2 * Real.pi)).continuousAt
    exact ((ContinuousAt.comp (by simpa using hc) h1).sub continuousAt_const).norm
  have h0 : ‖f (x + ((0 : ℝ) : AddCircle (2 * Real.pi))) - f x‖ = 0 := by simp
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (c / 2) (half_pos hc_pos)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h ⟨hh_pos, hh_lt⟩
  have hint := intervalIntegrable_lift_of_integrable (integrable_shift_norm_sub hf x) (-h) h
  have hnonneg : 0 ≤ ∫ t in (-h)..h, ‖f (x + (t : AddCircle (2 * Real.pi))) - f x‖ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hnonneg, id_eq, Real.norm_of_nonneg hh_pos.le]
  refine (intervalIntegral.integral_mono_on (g := fun _ : ℝ ↦ c / 2) (by linarith) hint
    intervalIntegrable_const fun t ht ↦ ?_).trans_eq ?_
  · have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hval := hδ hdist
    rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hval
    exact hval.le
  · rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- **Lebesgue differentiation theorem on $\mathbb{T}$**: for every $f \in L^1(\mathbb{T})$,
almost every $x \in \mathbb{T}$ is a Lebesgue point of $f$. -/
theorem ae_isLebesguePoint {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.Integrable f) :
    ∀ᵐ x : AddCircle (2 * Real.pi), IsLebesguePoint f x := by
  let g : ℝ → ℂ := fun y ↦ f (y : AddCircle (2 * Real.pi))
  have hg_loc : LocallyIntegrable g volume := by
    rw [locallyIntegrable_iff]; intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hR
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by linarith [abs_nonneg R] : -|R| ≤ |R|)).mp
      (intervalIntegrable_lift_of_integrable hf (-|R|) |R|) |>.mono_set
      (hR.trans (Icc_subset_Icc (neg_le_neg (le_abs_self R)) (le_abs_self R)))
  let qMap : ℚ × ℚ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hdense : ∀ z : ℂ, ∀ δ > (0 : ℝ), ∃ p : ℚ × ℚ, ‖z - qMap p‖ < δ := fun z δ hδ ↦ by
    obtain ⟨_, ⟨r₁, rfl⟩, hr₁⟩ :=
      Metric.mem_closure_iff.mp (Rat.denseRange_cast z.re) (δ / 2) (half_pos hδ)
    obtain ⟨_, ⟨r₂, rfl⟩, hr₂⟩ :=
      Metric.mem_closure_iff.mp (Rat.denseRange_cast z.im) (δ / 2) (half_pos hδ)
    refine ⟨(r₁, r₂), ?_⟩
    have hz : z - qMap (r₁, r₂) = ((z.re - r₁ : ℝ) : ℂ) + ((z.im - r₂ : ℝ) : ℂ) * Complex.I := by
      dsimp only [qMap]; apply Complex.ext <;> simp
    rw [hz]
    calc
      ‖((z.re - r₁ : ℝ) : ℂ) + ((z.im - r₂ : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((z.re - r₁ : ℝ) : ℂ)‖ + ‖((z.im - r₂ : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = dist z.re (r₁ : ℝ) + dist z.im (r₂ : ℝ) := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.dist_eq, Real.dist_eq]
      _ < δ / 2 + δ / 2 := add_lt_add hr₁ hr₂
      _ = δ := add_halves δ
  have hloc_norm (c : ℂ) : LocallyIntegrable (fun s : ℝ ↦ ‖g s - c‖) volume :=
    locallyIntegrableOn_univ.mp (locallyIntegrableOn_univ.mpr
      (hg_loc.sub (locallyIntegrable_const c))).norm
  have hae_q : ∀ᵐ u : ℝ, ∀ p : ℚ × ℚ,
      HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, ‖g s - qMap p‖) ‖g u - qMap p‖ u := by
    rw [ae_all_iff]; intro p
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (hloc_norm (qMap p))] with u hu
      using hu 0
  have hae_real : ∀ᵐ u : ℝ, IsLebesguePoint f (u : AddCircle (2 * Real.pi)) := by
    filter_upwards [hae_q] with u hu
    rw [isLebesguePoint_iff_tendsto, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨p, hp⟩ := hdense (g u) (ε / 5) (by positivity)
    have hderiv := hasDerivAt_iff_tendsto_slope.mp (hu p)
    have hint_p (a b : ℝ) : IntervalIntegrable (fun s ↦ ‖g s - qMap p‖) volume a b :=
      ((hloc_norm (qMap p)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have hright : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ s in u..(u + h), ‖g s - qMap p‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖g u - qMap p‖) := by
      have hmap : Tendsto (fun h : ℝ ↦ u + h) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin u {u}ᶜ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous (fun h : ℝ ↦ u + h) := continuous_const.add continuous_id
          have h0 : Tendsto (fun h : ℝ ↦ u + h) (nhds 0) (nhds (u + 0)) := hc.continuousAt.tendsto
          rw [add_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with h hh
          exact ne_of_gt (lt_add_of_pos_right u (Set.mem_Ioi.mp hh))
      refine (hderiv.comp hmap).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      dsimp only [Function.comp_apply, slope]
      rw [add_sub_cancel_left, vsub_eq_sub, smul_eq_mul,
        intervalIntegral.integral_interval_sub_left (hint_p 0 (u + h)) (hint_p 0 u)]
    have hleft : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ s in (u - h)..u, ‖g s - qMap p‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖g u - qMap p‖) := by
      have hmap : Tendsto (fun h : ℝ ↦ u - h) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin u {u}ᶜ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous (fun h : ℝ ↦ u - h) := continuous_const.sub continuous_id
          have h0 : Tendsto (fun h : ℝ ↦ u - h) (nhds 0) (nhds (u - 0)) := hc.continuousAt.tendsto
          rw [sub_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with h hh
          exact ne_of_lt (sub_lt_self u (Set.mem_Ioi.mp hh))
      refine (hderiv.comp hmap).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      dsimp only [Function.comp_apply, slope]
      rw [show u - h - u = -h by ring, vsub_eq_sub, smul_eq_mul,
        ← intervalIntegral.integral_interval_sub_left (hint_p 0 u) (hint_p 0 (u - h)), inv_neg]
      ring
    have hsum_tend : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ t in (-h)..h, ‖g (u + t) - qMap p‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * ‖g u - qMap p‖)) := by
      rw [show 2 * ‖g u - qMap p‖ = ‖g u - qMap p‖ + ‖g u - qMap p‖ by ring]
      refine (hleft.add hright).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
        (hint_p (u - h) u) (hint_p u (u + h))]
      congr 1
      simpa [sub_eq_add_neg] using (intervalIntegral.integral_comp_add_left
        (fun s ↦ ‖g s - qMap p‖) u (a := -h) (b := h)).symm
    filter_upwards [self_mem_nhdsWithin,
      (Metric.tendsto_nhds.mp hsum_tend) (ε / 5) (by positivity)] with h hh_mem hh_dist
    have hh_pos : 0 < h := Set.mem_Ioi.mp hh_mem
    have hnonneg : 0 ≤ h⁻¹ *
        ∫ t in (-h)..h, ‖f ((u : AddCircle (2 * Real.pi)) + (t : AddCircle (2 * Real.pi))) -
          f (u : AddCircle (2 * Real.pi))‖ :=
      mul_nonneg (inv_nonneg.mpr hh_pos.le)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    have htri_int : ∫ t in (-h)..h,
        ‖f ((u : AddCircle (2 * Real.pi)) + (t : AddCircle (2 * Real.pi))) -
          f (u : AddCircle (2 * Real.pi))‖ ≤
        (∫ t in (-h)..h, ‖g (u + t) - qMap p‖) + ∫ _ in (-h)..h, ‖qMap p - g u‖ := by
      have hint_lhs := intervalIntegrable_lift_of_integrable
        (integrable_shift_norm_sub hf (u : AddCircle (2 * Real.pi))) (-h) h
      have hint_rhs1 : IntervalIntegrable (fun t : ℝ ↦ ‖g (u + t) - qMap p‖) volume (-h) h := by
        simpa [sub_eq_add_neg] using (hint_p (u - h) (u + h)).comp_add_left u
      rw [← intervalIntegral.integral_add hint_rhs1 intervalIntegrable_const]
      refine intervalIntegral.integral_mono_on (by linarith) hint_lhs
        (hint_rhs1.add intervalIntegrable_const) fun t _ ↦ ?_
      rw [(QuotientAddGroup.mk_add _ u t).symm]
      exact (congrArg norm (show g (u + t) - g u = (g (u + t) - qMap p) + (qMap p - g u) by abel))
        |>.trans_le (norm_add_le _ _)
    have hconst_q : h⁻¹ * ∫ _ in (-h)..h, ‖qMap p - g u‖ = 2 * ‖g u - qMap p‖ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, norm_sub_rev]; field_simp [hh_pos.ne']; ring
    have h1 : h⁻¹ * ∫ t in (-h)..h, ‖g (u + t) - qMap p‖ < 2 * ‖g u - qMap p‖ + ε / 5 := by
      rw [Real.dist_eq] at hh_dist; linarith [(abs_lt.mp hh_dist).2]
    have h2 := (mul_le_mul_of_nonneg_left htri_int (inv_nonneg.mpr hh_pos.le)).trans_eq
      (mul_add _ _ _)
    linarith
  have hmp_sub : MeasurePreserving
      (fun x : AddCircle (2 * Real.pi) ↦ (AddCircle.equivIoc (2 * Real.pi) 0 x : ℝ))
      volume (volume.restrict (Ioc 0 (0 + 2 * Real.pi))) :=
    (measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc (2 * Real.pi) (a := 0))
  filter_upwards [hmp_sub.quasiMeasurePreserving.ae (ae_restrict_of_ae hae_real)] with x hx
  simpa using hx

/-- The symmetric second-type difference $\varphi_x(t) = f(x + t) + f(x - t) - 2 f(x)$ on
`AddCircle (2 * Real.pi)` for $t \in \mathbb{R}$. -/
noncomputable def symmDiff (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) (t : ℝ) : ℂ :=
  f (x + (t : AddCircle (2 * Real.pi))) + f (x - (t : AddCircle (2 * Real.pi))) - 2 • f x

/-- Function-level definitional formula for `symmDiff`. -/
theorem symmDiff_def (f : AddCircle (2 * Real.pi) → ℂ) (x : AddCircle (2 * Real.pi)) :
    symmDiff f x =
      fun t : ℝ ↦ f (x + (t : AddCircle (2 * Real.pi))) +
        f (x - (t : AddCircle (2 * Real.pi))) - 2 • f x := by
  ext t; rfl

/-- Pointwise evaluation formula for `symmDiff`. -/
@[simp, grind =] theorem symmDiff_apply (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) (t : ℝ) :
    symmDiff f x t =
      f (x + (t : AddCircle (2 * Real.pi))) +
        f (x - (t : AddCircle (2 * Real.pi))) - 2 • f x := by
  rfl

/-- Cumulative norm integral $\Phi_x(h) = \int_0^h \|\varphi_x(t)\|\,dt$ of the symmetric
difference. -/
noncomputable def symmDiffIntegral (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) (h : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..h, ‖symmDiff f x t‖

/-- Function-level definitional formula for `symmDiffIntegral`. -/
theorem symmDiffIntegral_def (f : AddCircle (2 * Real.pi) → ℂ) (x : AddCircle (2 * Real.pi)) :
    symmDiffIntegral f x = fun h : ℝ ↦ ∫ t in (0 : ℝ)..h, ‖symmDiff f x t‖ := by
  ext h; rfl

/-- Pointwise evaluation formula for `symmDiffIntegral`. -/
@[grind =] theorem symmDiffIntegral_apply (f : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) (h : ℝ) :
    symmDiffIntegral f x h = ∫ t in (0 : ℝ)..h, ‖symmDiff f x t‖ := by
  rfl

/-- Interval integrability of `symmDiff f x` on `[a, b]` for every $f \in L^1(\mathbb{T})$. -/
theorem Integrable.intervalIntegrable_symmDiff {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : MeasureTheory.Integrable f) (x : AddCircle (2 * Real.pi)) (a b : ℝ) :
    IntervalIntegrable (symmDiff f x) MeasureTheory.volume a b := by
  have h1 := (measurePreserving_add_left volume x).integrable_comp_of_integrable hf
  have h2 := (Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable hf
  exact intervalIntegrable_lift_of_integrable ((h1.add h2).sub (integrable_const (2 • f x))) a b

/-- Interval integrability of `t ↦ ‖symmDiff f x t‖` on `[a, b]` for every
$f \in L^1(\mathbb{T})$. -/
theorem Integrable.intervalIntegrable_norm_symmDiff {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : MeasureTheory.Integrable f) (x : AddCircle (2 * Real.pi)) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ ‖symmDiff f x t‖) MeasureTheory.volume a b :=
  (Integrable.intervalIntegrable_symmDiff hf x a b).norm

/-- At every Lebesgue point $x$ of $f \in L^1(\mathbb{T})$, the cumulative symmetric-difference
integral satisfies $\Phi_x(h) = o(h)$ as $h \downarrow 0$. -/
theorem IsLebesguePoint.symmDiffIntegral_isLittleO {f : AddCircle (2 * Real.pi) → ℂ}
    {x : AddCircle (2 * Real.pi)} (hf : MeasureTheory.Integrable f) (hx : IsLebesguePoint f x) :
    symmDiffIntegral f x =o[nhdsWithin 0 (Set.Ioi 0)] id := by
  refine (IsBigO.of_bound 1 ?_).trans_isLittleO hx
  filter_upwards [self_mem_nhdsWithin] with h hh_mem
  have hh : 0 < h := Set.mem_Ioi.mp hh_mem
  have hint_pos := intervalIntegrable_lift_of_integrable (integrable_shift_norm_sub hf x)
  have hint_neg := intervalIntegrable_lift_of_integrable (integrable_sub_shift_norm_sub hf x)
  rw [symmDiffIntegral_apply,
    Real.norm_of_nonneg (intervalIntegral.integral_nonneg hh.le fun _ _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _),
    one_mul]
  have htri : ∫ t in (0 : ℝ)..h, ‖symmDiff f x t‖ ≤
      (∫ t in (0 : ℝ)..h, ‖f (x + (t : AddCircle (2 * Real.pi))) - f x‖) +
        ∫ t in (0 : ℝ)..h, ‖f (x - (t : AddCircle (2 * Real.pi))) - f x‖ := by
    rw [← intervalIntegral.integral_add (hint_pos 0 h) (hint_neg 0 h)]
    refine intervalIntegral.integral_mono_on hh.le
      (Integrable.intervalIntegrable_norm_symmDiff hf x 0 h)
      ((hint_pos 0 h).add (hint_neg 0 h)) fun t _ ↦ ?_
    rw [show symmDiff f x t = (f (x + (t : AddCircle (2 * Real.pi))) - f x) +
        (f (x - (t : AddCircle (2 * Real.pi))) - f x) by rw [symmDiff_apply, two_smul]; abel]
    exact norm_add_le _ _
  have hneg_eq : ∫ t in (0 : ℝ)..h, ‖f (x - (t : AddCircle (2 * Real.pi))) - f x‖ =
      ∫ t in (-h)..(0 : ℝ), ‖f (x + (t : AddCircle (2 * Real.pi))) - f x‖ := by
    have h1 := intervalIntegral.integral_comp_neg
      (fun t : ℝ ↦ ‖f (x + (t : AddCircle (2 * Real.pi))) - f x‖) (a := 0) (b := h)
    rw [neg_zero] at h1; rw [← h1]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [QuotientAddGroup.mk_neg, ← sub_eq_add_neg]
  rwa [hneg_eq, add_comm, intervalIntegral.integral_add_adjacent_intervals
    (hint_pos (-h) 0) (hint_pos 0 h)] at htri

/-- Trigonometric numerator $H_{N,\alpha}(t) = \sum_{k=1}^N A_{N-k}^{\alpha-1}
\sin((a_k + 1/2) t)$ of the subsequential Cesàro kernel. -/
noncomputable def cesaroSubseqNumer (α : ℝ) (a : ℕ → ℕ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k) * Real.sin (((a k : ℝ) + 1 / 2) * t)

/-- Function-level definitional formula for `cesaroSubseqNumer`. -/
theorem cesaroSubseqNumer_def (α : ℝ) (a : ℕ → ℕ) (N : ℕ) :
    cesaroSubseqNumer α a N = fun t : ℝ ↦
      ∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k) * Real.sin (((a k : ℝ) + 1 / 2) * t) := by
  ext t; rfl

/-- Pointwise evaluation formula for `cesaroSubseqNumer`. -/
@[grind =] theorem cesaroSubseqNumer_apply (α : ℝ) (a : ℕ → ℕ) (N : ℕ) (t : ℝ) :
    cesaroSubseqNumer α a N t =
      ∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k) * Real.sin (((a k : ℝ) + 1 / 2) * t) := by
  rfl

/-- The subsequential Cesàro kernel $K_{N,\alpha}(t) = \frac{1}{A_{N-1}^\alpha}
\frac{H_{N,\alpha}(t)}{2 \sin(t/2)}$. -/
noncomputable def cesaroSubseqKernel (α : ℝ) (a : ℕ → ℕ) (N : ℕ) (t : ℝ) : ℝ :=
  (cesaroNum α (N - 1))⁻¹ * (cesaroSubseqNumer α a N t / (2 * Real.sin (t / 2)))

/-- Function-level definitional formula for `cesaroSubseqKernel`. -/
theorem cesaroSubseqKernel_def (α : ℝ) (a : ℕ → ℕ) (N : ℕ) :
    cesaroSubseqKernel α a N = fun t : ℝ ↦
      (cesaroNum α (N - 1))⁻¹ * (cesaroSubseqNumer α a N t / (2 * Real.sin (t / 2))) := by
  ext t; rfl

/-- Pointwise evaluation formula for `cesaroSubseqKernel`. -/
@[grind =] theorem cesaroSubseqKernel_apply (α : ℝ) (a : ℕ → ℕ) (N : ℕ) (t : ℝ) :
    cesaroSubseqKernel α a N t =
      (cesaroNum α (N - 1))⁻¹ * (cesaroSubseqNumer α a N t / (2 * Real.sin (t / 2))) := by
  rfl

private lemma dirichlet_half_eq_quotient (n : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    ((2 : ℝ)⁻¹ • AddCircle.circleDirichletKernel n (t : AddCircle (2 * Real.pi))) =
      (((Real.sin (((n : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)) : ℝ) : ℂ)) := by
  have hpi := Real.pi_pos
  have hsin_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have harg1 : Real.pi * t / (2 * Real.pi) = t / 2 := by field_simp [Real.pi_ne_zero]
  have harg2 : (2 * (n : ℝ) + 1) * Real.pi * t / (2 * Real.pi) = ((n : ℝ) + 1 / 2) * t := by
    field_simp [Real.pi_ne_zero]
  have hsin_ne : Real.sin (Real.pi * t / (2 * Real.pi)) ≠ 0 := by rw [harg1]; exact hsin_pos.ne'
  rw [AddCircle.circleDirichletKernel_coe_of_sin_ne_zero n hsin_ne, harg1, harg2,
    Complex.real_smul, Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1; ring

private lemma circlePartialSum_sub_eq_integral_dirichlet (n : ℕ)
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.Integrable f)
    (x : AddCircle (2 * Real.pi)) :
    AddCircle.circlePartialSum n f x - f x =
      Real.pi⁻¹ • ∫ t in (0 : ℝ)..Real.pi,
        (Real.sin (((n : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) • symmDiff f x t := by
  have hf_haar := integrable_haarAddCircle_iff.mpr hf
  have hconv := AddCircle.circlePartialSum_eq_circleConv n hf_haar x
  have hconst : AddCircle.circleConv (AddCircle.circleDirichletKernel n) (fun _ ↦ f x) x = f x := by
    rw [AddCircle.circleConv_const, AddCircle.integral_circleDirichletKernel, one_smul]
  have hdiff : AddCircle.circlePartialSum n f x - f x =
      ∫ y : AddCircle (2 * Real.pi),
        AddCircle.circleDirichletKernel n y • (f (x - y) - f x) ∂AddCircle.haarAddCircle := by
    have hsub := congr_fun (AddCircle.circleConv_sub_right_of_continuous_left
      (AddCircle.continuous_circleDirichletKernel n) hf_haar (integrable_const (f x))) x
    rw [Pi.sub_apply, ← hconv, hconst, AddCircle.circleConv_apply] at hsub; exact hsub.symm
  rw [hdiff, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  let G : AddCircle (2 * Real.pi) → ℂ :=
    fun y ↦ AddCircle.circleDirichletKernel n y • (f (x - y) - f x)
  have hG_ivl (a b : ℝ) : IntervalIntegrable
      (fun t : ℝ ↦ G (t : AddCircle (2 * Real.pi))) volume a b :=
    intervalIntegrable_lift_of_integrable (integrable_haarAddCircle_iff.mp
      (AddCircle.integrable_circleConv_slice_of_continuous_left
        (AddCircle.continuous_circleDirichletKernel n) (hf_haar.sub (integrable_const (f x))) x))
      a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hG_ivl (-Real.pi) 0) (hG_ivl 0 Real.pi)]
  have hneg_part : ∫ t in (-Real.pi)..(0 : ℝ), G (t : AddCircle (2 * Real.pi)) =
      ∫ t in (0 : ℝ)..Real.pi,
        AddCircle.circleDirichletKernel n (t : AddCircle (2 * Real.pi)) •
          (f (x + (t : AddCircle (2 * Real.pi))) - f x) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun t : ℝ ↦ G (t : AddCircle (2 * Real.pi))) (a := 0) (b := Real.pi)
    rw [neg_zero] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [G]
    rw [QuotientAddGroup.mk_neg, AddCircle.circleDirichletKernel_neg, sub_neg_eq_add]
  have hint_pos : IntervalIntegrable
      (fun t : ℝ ↦ AddCircle.circleDirichletKernel n (t : AddCircle (2 * Real.pi)) •
        (f (x + (t : AddCircle (2 * Real.pi))) - f x)) volume 0 Real.pi := by
    have hf_shift := ((measurePreserving_add_left volume x).integrable_comp_of_integrable hf).sub
      (integrable_const (f x))
    have hD_cont := AddCircle.continuous_circleDirichletKernel (T := 2 * Real.pi) n
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hD_cont.continuousOn
    exact intervalIntegrable_lift_of_integrable ((hf_shift.norm.const_mul M).mono'
      (hD_cont.aestronglyMeasurable.smul hf_shift.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ (norm_smul _ _).trans_le
        (mul_le_mul_of_nonneg_right (hM y (mem_univ y)) (norm_nonneg _)))) 0 Real.pi
  rw [hneg_part, ← intervalIntegral.integral_add hint_pos (hG_ivl 0 Real.pi),
    show (2 * Real.pi)⁻¹ = Real.pi⁻¹ * (2 : ℝ)⁻¹ by ring, mul_smul,
    ← intervalIntegral.integral_smul]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le fun t ht ↦ ?_
  dsimp only [G]
  rw [← smul_add, show (f (x + (t : AddCircle (2 * Real.pi))) - f x) +
      (f (x - (t : AddCircle (2 * Real.pi))) - f x) = symmDiff f x t by
    rw [symmDiff_apply, two_smul]; abel, ← smul_assoc, dirichlet_half_eq_quotient n ht]
  exact Complex.real_smul.symm

/-- **Dirichlet-type kernel representation** of the subsequential Cesàro mean error: for
$\alpha > -1$, $N \ge 1$, and $f \in L^1(\mathbb{T})$,
$$\sigma_{N,\alpha}^a f(x) - f(x) = \frac{1}{\pi} \int_0^\pi K_{N,\alpha}(t)\, \varphi_x(t)\, dt.$$
-/
theorem cesaroSubseqMean_sub_eq_integral_kernel {α : ℝ} (hα : -1 < α) (a : ℕ → ℕ)
    {N : ℕ} (hN : 1 ≤ N) {f : AddCircle (2 * Real.pi) → ℂ} (hf : MeasureTheory.Integrable f)
    (x : AddCircle (2 * Real.pi)) :
    cesaroSubseqMean α a N f x - f x =
      Real.pi⁻¹ • ∫ t in (0 : ℝ)..Real.pi, cesaroSubseqKernel α a N t • symmDiff f x t := by
  have hA_ne : cesaroNum α (N - 1) ≠ 0 := (cesaroNum_pos hα (N - 1)).ne'
  have hsum_weights : ∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k) = cesaroNum α (N - 1) := by
    rw [← sum_cesaroNum_sub_one α (N - 1)]
    refine Finset.sum_nbij (fun k ↦ N - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      dsimp only at heq; omega
    · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨N - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
  have hmean_sub : cesaroSubseqMean α a N f x - f x =
      (cesaroNum α (N - 1))⁻¹ •
        ∑ k ∈ Finset.Icc 1 N,
          cesaroNum (α - 1) (N - k) • (AddCircle.circlePartialSum (a k) f x - f x) := by
    have hfx_eq : f x = (cesaroNum α (N - 1))⁻¹ •
        ∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k) • f x := by
      rw [← Finset.sum_smul, hsum_weights, smul_smul, inv_mul_cancel₀ hA_ne, one_smul]
    conv_lhs => rw [cesaroSubseqMean_apply, hfx_eq]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm)
  rw [hmean_sub]
  simp_rw [circlePartialSum_sub_eq_integral_dirichlet _ hf x]
  have hterm_ivl : ∀ k ∈ Finset.Icc 1 N,
      IntervalIntegrable
        (fun t : ℝ ↦ (cesaroNum (α - 1) (N - k) *
          (Real.sin (((a k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))) • symmDiff f x t)
        volume 0 Real.pi := by
    intro k _
    have hD_cont : Continuous (fun t : ℝ ↦
        ((2 : ℝ)⁻¹ • AddCircle.circleDirichletKernel (a k) (t : AddCircle (2 * Real.pi)))) :=
      ((AddCircle.continuous_circleDirichletKernel (a k)).comp
        (AddCircle.continuous_mk' (2 * Real.pi))).const_smul (2 : ℝ)⁻¹
    have hbase : IntervalIntegrable
        (fun t : ℝ ↦
          ((2 : ℝ)⁻¹ • AddCircle.circleDirichletKernel (a k) (t : AddCircle (2 * Real.pi))) •
            symmDiff f x t) volume 0 Real.pi :=
      (Integrable.intervalIntegrable_symmDiff hf x 0 Real.pi).continuousOn_smul
        hD_cont.continuousOn
    have hbase_eq : IntervalIntegrable
        (fun t : ℝ ↦ (Real.sin (((a k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) •
          symmDiff f x t) volume 0 Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le] at hbase ⊢
      refine hbase.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      dsimp only; rw [dirichlet_half_eq_quotient (a k) ht]; exact Complex.real_smul.symm
    exact (hbase_eq.smul (cesaroNum (α - 1) (N - k))).congr fun _ _ ↦ by
      dsimp only [Pi.smul_apply]; rw [mul_smul]
  have hinner : ∑ k ∈ Finset.Icc 1 N,
      cesaroNum (α - 1) (N - k) •
        (Real.pi⁻¹ • ∫ t in (0 : ℝ)..Real.pi,
          (Real.sin (((a k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) • symmDiff f x t) =
      Real.pi⁻¹ • ∑ k ∈ Finset.Icc 1 N,
        ∫ t in (0 : ℝ)..Real.pi,
          (cesaroNum (α - 1) (N - k) *
            (Real.sin (((a k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))) •
              symmDiff f x t := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_comm (cesaroNum (α - 1) (N - k)) Real.pi⁻¹, ← intervalIntegral.integral_smul]
    exact congrArg _ (intervalIntegral.integral_congr fun _ _ ↦ by rw [mul_smul])
  rw [hinner, smul_comm, ← intervalIntegral.integral_finsetSum hterm_ivl,
    ← intervalIntegral.integral_smul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← Finset.sum_smul, smul_smul, cesaroSubseqKernel_apply, cesaroSubseqNumer_apply]
  congr 2
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Papers.arxiv_2608_14008
