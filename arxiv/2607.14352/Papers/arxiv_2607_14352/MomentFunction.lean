module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang,
"Capacity of Uniform Noise Channels Under Average Input Power Constraints",
arXiv:2607.14352 (v1), https://arxiv.org/abs/2607.14352.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_14352.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Regularity and Monotonicity of the Moment Function $Q_v$

This module develops the local analytic properties of the second-moment function $Q_v(\lambda)$
associated with the capacity-achieving output distribution of the additive uniform noise channel
$Y = X + Z_v$ ($Z_v \sim \mathrm{Unif}([-v, v))$):

1. **Equivalence of the logarithmic-derivative and moment formulas for $Q_v$**:
   termwise $\lambda$-differentiation of $\Theta_{\lambda, v}(s)$ and
   $\log \Theta_{\lambda, v}(s)$, equivalence between
   $-(2v)^{-1} \int_{-v}^v \partial_\lambda \log \Theta_{\lambda, v}(s)\,ds$ and
   `uniformChannelQ v lam`, and the discrete Gaussian expectation representation
   $\Omega_{\lambda, v}(s) / \Theta_{\lambda, v}(s) =
   \sum_{k \in \mathbb{Z}} (s + 2kv)^2 p_{k, \lambda}(s)$.
2. **Strict decreasing monotonicity of $Q_v$ on $(0, \infty)$**:
   $\lambda$-derivatives of $p_{k, \lambda}(s)$, $\Omega_{\lambda, v}(s)$, and
   $\Omega_{\lambda, v}(s) / \Theta_{\lambda, v}(s)$, strict positivity of the discrete Gaussian
   variance of $(s + 2kv)^2$, and strict antitonicity of $s$-pointwise ratios and of $Q_v$ on
   $(0, \infty)$.
3. **Joint continuity and continuity of $Q_v$ on $(0, \infty)$**:
   uniform Weierstrass convergence and joint continuity of $\Theta_{\lambda, v}(s)$,
   $\Omega_{\lambda, v}(s)$, and $\Omega_{\lambda, v}(s) / \Theta_{\lambda, v}(s)$ on
   $(0, \infty) \times \mathbb{R}$, and dominated continuity of `uniformChannelQ v` on
   $(0, \infty)$.

## Main declarations

- `Papers.«arxiv-2607.14352».hasDerivAt_uniformChannelTheta_left`,
  `Papers.«arxiv-2607.14352».hasDerivAt_log_uniformChannelTheta_left`,
  `Papers.«arxiv-2607.14352».uniformChannelQ_eq_neg_integral_deriv_log`,
  `Papers.«arxiv-2607.14352».omega_div_theta_eq_tsum_sq_mul_pmf`.
- `Papers.«arxiv-2607.14352».hasDerivAt_uniformChannelLatticePMF_left`,
  `Papers.«arxiv-2607.14352».hasDerivAt_uniformChannelOmega_left`,
  `Papers.«arxiv-2607.14352».hasDerivAt_omega_div_theta_left`,
  `Papers.«arxiv-2607.14352».strictAntiOn_omega_div_theta`,
  `Papers.«arxiv-2607.14352».strictAntiOn_uniformChannelQ`.
- `Papers.«arxiv-2607.14352».continuousOn_uniformChannelTheta`,
  `Papers.«arxiv-2607.14352».continuousOn_uniformChannelOmega`,
  `Papers.«arxiv-2607.14352».continuous_uniformChannelOmega_right`,
  `Papers.«arxiv-2607.14352».continuousOn_omega_div_theta`,
  `Papers.«arxiv-2607.14352».continuousOn_uniformChannelQ`.

## Source correspondence

- `main.tex`, `\label{eqn:Q}` and `\label{eqn:QQ}`:
  `Papers.«arxiv-2607.14352».hasDerivAt_uniformChannelTheta_left`,
  `Papers.«arxiv-2607.14352».hasDerivAt_log_uniformChannelTheta_left`,
  `Papers.«arxiv-2607.14352».uniformChannelQ_eq_neg_integral_deriv_log`,
  `Papers.«arxiv-2607.14352».omega_div_theta_eq_tsum_sq_mul_pmf`.
- `main.tex`, `\label{eqn:pk}` and `\label{lem:Q}` (monotonicity
  and continuity):
  `Papers.«arxiv-2607.14352».hasDerivAt_uniformChannelLatticePMF_left`,
  `Papers.«arxiv-2607.14352».hasDerivAt_omega_div_theta_left`,
  `Papers.«arxiv-2607.14352».strictAntiOn_omega_div_theta`,
  `Papers.«arxiv-2607.14352».strictAntiOn_uniformChannelQ`,
  `Papers.«arxiv-2607.14352».continuousOn_uniformChannelQ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14352

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### 1. $\lambda$-Differentiation of $\Theta_{\lambda, v}$ and Equivalence of $Q_v$ Formulas -/

section DerivativeAndFormula

private theorem abs_pow_le_one_add_pow_two_mul (x : ℝ) (m : ℕ) :
    |x| ^ m ≤ 1 + x ^ (2 * m) := by
  rcases le_or_gt |x| 1 with hx | hx
  · have h1 : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    linarith [pow_nonneg (sq_nonneg x) m, show x ^ (2 * m) = (x ^ 2) ^ m by rw [pow_mul]]
  · have h1 : |x| ^ m ≤ |x| ^ (2 * m) :=
      pow_le_pow_right₀ hx.le (by omega)
    have h2 : |x| ^ (2 * m) = x ^ (2 * m) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    linarith

private theorem summable_abs_pow_mul_uniformChannelTheta_term {lam v : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) (s : ℝ) (m : ℕ) :
    Summable (fun k : ℤ ↦
      |s + 2 * (k : ℝ) * v| ^ m * Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)) := by
  refine ((summable_uniformChannelTheta_term hlam hv s).add
    (summable_pow_mul_uniformChannelTheta_term hlam hv s (2 * m))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
  have hle := abs_pow_le_one_add_pow_two_mul (s + 2 * (k : ℝ) * v) m
  have hexp := (Real.exp_pos (-lam * (s + 2 * (k : ℝ) * v) ^ 2)).le
  calc |s + 2 * (k : ℝ) * v| ^ m * Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)
      ≤ (1 + (s + 2 * (k : ℝ) * v) ^ (2 * m)) *
          Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) :=
        mul_le_mul_of_nonneg_right hle hexp
    _ = Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) +
          (s + 2 * (k : ℝ) * v) ^ (2 * m) * Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2) := by
        ring

private theorem hasDerivAt_tsum_pow_mul_uniformChannelTheta_left {lam v : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) (s : ℝ) (m : ℕ) :
    HasDerivAt
      (fun t ↦ ∑' k : ℤ, (s + 2 * (k : ℝ) * v) ^ m *
        Real.exp (-t * (s + 2 * (k : ℝ) * v) ^ 2))
      (-∑' k : ℤ, (s + 2 * (k : ℝ) * v) ^ (m + 2) *
        Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)) lam := by
  have hu : Summable (fun k : ℤ ↦
      |s + 2 * (k : ℝ) * v| ^ (m + 2) *
        Real.exp (-(lam / 2) * (s + 2 * (k : ℝ) * v) ^ 2)) :=
    summable_abs_pow_mul_uniformChannelTheta_term (half_pos hlam) hv s (m + 2)
  have hg : ∀ k : ℤ, ∀ t : ℝ, t ∈ Set.Ioi (lam / 2) →
      HasDerivAt
        (fun y ↦ (s + 2 * (k : ℝ) * v) ^ m * Real.exp (-y * (s + 2 * (k : ℝ) * v) ^ 2))
        (-((s + 2 * (k : ℝ) * v) ^ (m + 2) *
          Real.exp (-t * (s + 2 * (k : ℝ) * v) ^ 2))) t := by
    intro k t _
    have h1 : HasDerivAt (fun y ↦ -y * (s + 2 * (k : ℝ) * v) ^ 2)
        (-(s + 2 * (k : ℝ) * v) ^ 2) t := by
      simpa using ((hasDerivAt_id t).neg.mul_const ((s + 2 * (k : ℝ) * v) ^ 2))
    refine (h1.exp.const_mul ((s + 2 * (k : ℝ) * v) ^ m)).congr_deriv ?_
    ring
  have hbound : ∀ k : ℤ, ∀ t ∈ Set.Ioi (lam / 2),
      ‖-((s + 2 * (k : ℝ) * v) ^ (m + 2) *
        Real.exp (-t * (s + 2 * (k : ℝ) * v) ^ 2))‖ ≤
        |s + 2 * (k : ℝ) * v| ^ (m + 2) *
          Real.exp (-(lam / 2) * (s + 2 * (k : ℝ) * v) ^ 2) := by
    intro k t ht
    have hlt : lam / 2 < t := ht
    rw [norm_neg, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [sq_nonneg (s + 2 * (k : ℝ) * v)]
  have hlam_mem : lam ∈ Set.Ioi (lam / 2) := by simpa using half_lt_self hlam
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hbound
    hlam_mem (summable_pow_mul_uniformChannelTheta_term hlam hv s m) hlam_mem
  simpa [tsum_neg] using hd

/-- Termwise $\lambda$-derivative of $\Theta_{\lambda, v}(s)$ for $\lambda > 0$ and $v > 0$:
$\partial_\lambda \Theta_{\lambda, v}(s) = -\Omega_{\lambda, v}(s)$. -/
theorem hasDerivAt_uniformChannelTheta_left {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (s : ℝ) :
    HasDerivAt (fun t ↦ uniformChannelTheta t v s) (-uniformChannelOmega lam v s) lam := by
  have hd := hasDerivAt_tsum_pow_mul_uniformChannelTheta_left hlam hv s 0
  simpa [uniformChannelTheta_def, uniformChannelOmega_def] using hd

/-- $\lambda$-derivative of $\log \Theta_{\lambda, v}(s)$ for $\lambda > 0$ and $v > 0$:
$\partial_\lambda \log \Theta_{\lambda, v}(s) =
-\Omega_{\lambda, v}(s) / \Theta_{\lambda, v}(s)$. -/
theorem hasDerivAt_log_uniformChannelTheta_left {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (s : ℝ) :
    HasDerivAt (fun t ↦ Real.log (uniformChannelTheta t v s))
      (-(uniformChannelOmega lam v s / uniformChannelTheta lam v s)) lam := by
  have hd := (hasDerivAt_uniformChannelTheta_left hlam hv s).log
    (uniformChannelTheta_pos hlam hv s).ne'
  rwa [neg_div] at hd

/-- Equivalence of the logarithmic-derivative and moment-ratio expressions for
`uniformChannelQ v lam` when $\lambda > 0$ and $v > 0$. -/
theorem uniformChannelQ_eq_neg_integral_deriv_log {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    uniformChannelQ v lam = -(2 * v)⁻¹ *
      ∫ s in Set.Ioc (-v) v, deriv (fun t ↦ Real.log (uniformChannelTheta t v s)) lam := by
  have hderiv : ∀ s : ℝ,
      deriv (fun t ↦ Real.log (uniformChannelTheta t v s)) lam =
        -(uniformChannelOmega lam v s / uniformChannelTheta lam v s) :=
    fun s ↦ (hasDerivAt_log_uniformChannelTheta_left hlam hv s).deriv
  simp_rw [hderiv, integral_neg, neg_mul_neg]
  rw [uniformChannelQ_def]

/-- Representation of the ratio $\Omega_{\lambda, v}(s) / \Theta_{\lambda, v}(s)$ as the second
moment $\sum_{k \in \mathbb{Z}} (s + 2kv)^2 p_{k, \lambda}(s)$ under the discrete Gaussian lattice
weights. -/
theorem omega_div_theta_eq_tsum_sq_mul_pmf (lam v s : ℝ) :
    uniformChannelOmega lam v s / uniformChannelTheta lam v s =
      ∑' k : ℤ, (s + 2 * (k : ℝ) * v) ^ 2 * uniformChannelLatticePMF lam v s k := by
  rw [uniformChannelOmega_def, ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  rw [uniformChannelLatticePMF_def, mul_div_assoc]

end DerivativeAndFormula

/-! ### 2. Strict Decreasing Monotonicity of $Q_v$ on $(0, \infty)$ -/

section Monotonicity

/-- $\lambda$-derivative of each discrete Gaussian lattice weight $p_{k, \lambda}(s)$ for
$\lambda > 0$ and $v > 0$. -/
theorem hasDerivAt_uniformChannelLatticePMF_left {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (s : ℝ) (k : ℤ) :
    HasDerivAt (fun t ↦ uniformChannelLatticePMF t v s k)
      (-((s + 2 * (k : ℝ) * v) ^ 2 * uniformChannelLatticePMF lam v s k -
        uniformChannelLatticePMF lam v s k *
          (uniformChannelOmega lam v s / uniformChannelTheta lam v s))) lam := by
  have htheta_pos : 0 < uniformChannelTheta lam v s := uniformChannelTheta_pos hlam hv s
  have htheta_ne : uniformChannelTheta lam v s ≠ 0 := htheta_pos.ne'
  have hnum : HasDerivAt (fun t ↦ Real.exp (-t * (s + 2 * (k : ℝ) * v) ^ 2))
      (-(s + 2 * (k : ℝ) * v) ^ 2 * Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)) lam := by
    have h1 : HasDerivAt (fun t ↦ -t * (s + 2 * (k : ℝ) * v) ^ 2)
        (-(s + 2 * (k : ℝ) * v) ^ 2) lam := by
      simpa using ((hasDerivAt_id lam).neg.mul_const ((s + 2 * (k : ℝ) * v) ^ 2))
    refine h1.exp.congr_deriv ?_
    ring
  have hdiv := hnum.div (hasDerivAt_uniformChannelTheta_left hlam hv s) htheta_ne
  have hfun : (fun t ↦ uniformChannelLatticePMF t v s k) =
      fun t ↦ Real.exp (-t * (s + 2 * (k : ℝ) * v) ^ 2) / uniformChannelTheta t v s :=
    funext fun t ↦ uniformChannelLatticePMF_def t v s k
  rw [hfun]
  refine hdiv.congr_deriv ?_
  rw [uniformChannelLatticePMF_def]
  field_simp [htheta_ne]
  ring

/-- Termwise $\lambda$-derivative of $\Omega_{\lambda, v}(s)$ for $\lambda > 0$ and $v > 0$:
$\partial_\lambda \Omega_{\lambda, v}(s) =
-\sum_{k \in \mathbb{Z}} (s + 2kv)^4 \exp(-\lambda (s + 2kv)^2)$. -/
theorem hasDerivAt_uniformChannelOmega_left {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (s : ℝ) :
    HasDerivAt (fun t ↦ uniformChannelOmega t v s)
      (-∑' k : ℤ, (s + 2 * (k : ℝ) * v) ^ 4 *
        Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)) lam := by
  have hd := hasDerivAt_tsum_pow_mul_uniformChannelTheta_left hlam hv s 2
  simpa [uniformChannelOmega_def] using hd

/-- Variance identity and strict positivity: for $\lambda > 0$, $v > 0$, and every
$s \in \mathbb{R}$,
$\sum_{k \in \mathbb{Z}} ((s + 2kv)^2 - \Omega_{\lambda, v}(s) / \Theta_{\lambda, v}(s))^2
p_{k, \lambda}(s) = \sum_{k \in \mathbb{Z}} (s + 2kv)^4 p_{k, \lambda}(s) -
(\Omega_{\lambda, v}(s) / \Theta_{\lambda, v}(s))^2 > 0$. -/
private theorem tsum_variance_sq_mul_pmf_eq_and_pos {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (s : ℝ) :
    (∑' k : ℤ, ((s + 2 * (k : ℝ) * v) ^ 2 -
        uniformChannelOmega lam v s / uniformChannelTheta lam v s) ^ 2 *
        uniformChannelLatticePMF lam v s k =
      (∑' k : ℤ, (s + 2 * (k : ℝ) * v) ^ 4 * uniformChannelLatticePMF lam v s k) -
        (uniformChannelOmega lam v s / uniformChannelTheta lam v s) ^ 2) ∧
    0 < ∑' k : ℤ, ((s + 2 * (k : ℝ) * v) ^ 2 -
        uniformChannelOmega lam v s / uniformChannelTheta lam v s) ^ 2 *
        uniformChannelLatticePMF lam v s k := by
  set μ := uniformChannelOmega lam v s / uniformChannelTheta lam v s
  set θ := uniformChannelTheta lam v s
  have hθ : 0 < θ := uniformChannelTheta_pos hlam hv s
  have hsum4 : Summable (fun k : ℤ ↦
      (s + 2 * (k : ℝ) * v) ^ 4 * uniformChannelLatticePMF lam v s k) := by
    have h := (summable_pow_mul_uniformChannelTheta_term hlam hv s 4).div_const θ
    refine h.congr fun k ↦ ?_
    rw [uniformChannelLatticePMF_def, mul_div_assoc]
  have hsum2 : Summable (fun k : ℤ ↦
      (s + 2 * (k : ℝ) * v) ^ 2 * uniformChannelLatticePMF lam v s k) := by
    have h := (summable_pow_mul_uniformChannelTheta_term hlam hv s 2).div_const θ
    refine h.congr fun k ↦ ?_
    rw [uniformChannelLatticePMF_def, mul_div_assoc]
  have hsum0 : Summable (fun k : ℤ ↦ uniformChannelLatticePMF lam v s k) :=
    summable_uniformChannelLatticePMF hlam hv s
  have hterm : (fun k : ℤ ↦
      ((s + 2 * (k : ℝ) * v) ^ 2 - μ) ^ 2 * uniformChannelLatticePMF lam v s k) =
      fun k : ℤ ↦
        (s + 2 * (k : ℝ) * v) ^ 4 * uniformChannelLatticePMF lam v s k -
        2 * μ * ((s + 2 * (k : ℝ) * v) ^ 2 * uniformChannelLatticePMF lam v s k) +
        μ ^ 2 * uniformChannelLatticePMF lam v s k := by
    funext k
    ring
  have heq : (∑' k : ℤ,
      ((s + 2 * (k : ℝ) * v) ^ 2 - μ) ^ 2 * uniformChannelLatticePMF lam v s k) =
      (∑' k : ℤ, (s + 2 * (k : ℝ) * v) ^ 4 * uniformChannelLatticePMF lam v s k) - μ ^ 2 := by
    rw [hterm, (hsum4.sub (hsum2.mul_left (2 * μ))).tsum_add (hsum0.mul_left (μ ^ 2)),
      hsum4.tsum_sub (hsum2.mul_left (2 * μ)), tsum_mul_left, tsum_mul_left,
      ← omega_div_theta_eq_tsum_sq_mul_pmf lam v s, tsum_uniformChannelLatticePMF hlam hv s]
    ring
  have hsum_var : Summable (fun k : ℤ ↦
      ((s + 2 * (k : ℝ) * v) ^ 2 - μ) ^ 2 * uniformChannelLatticePMF lam v s k) := by
    rw [hterm]
    exact (hsum4.sub (hsum2.mul_left (2 * μ))).add (hsum0.mul_left (μ ^ 2))
  have hpos_one : ∃ k : ℤ,
      0 < ((s + 2 * (k : ℝ) * v) ^ 2 - μ) ^ 2 * uniformChannelLatticePMF lam v s k := by
    by_contra hnone
    push Not at hnone
    have h0 := hnone 0
    have h1 := hnone 1
    have h2 := hnone 2
    have hpmf0 : 0 < uniformChannelLatticePMF lam v s 0 := uniformChannelLatticePMF_pos hlam hv s 0
    have hpmf1 : 0 < uniformChannelLatticePMF lam v s 1 := uniformChannelLatticePMF_pos hlam hv s 1
    have hpmf2 : 0 < uniformChannelLatticePMF lam v s 2 := uniformChannelLatticePMF_pos hlam hv s 2
    have hsq0 : ((s + 2 * ((0 : ℤ) : ℝ) * v) ^ 2 - μ) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left h0 hpmf0) (sq_nonneg _)
    have hsq1 : ((s + 2 * ((1 : ℤ) : ℝ) * v) ^ 2 - μ) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left h1 hpmf1) (sq_nonneg _)
    have hsq2 : ((s + 2 * ((2 : ℤ) : ℝ) * v) ^ 2 - μ) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left h2 hpmf2) (sq_nonneg _)
    rw [sq_eq_zero_iff, sub_eq_zero] at hsq0 hsq1 hsq2
    simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat] at hsq0 hsq1 hsq2
    have hv0 : 4 * v * (s + v) = 0 := by nlinarith
    have hv1 : 8 * v * (s + 2 * v) = 0 := by nlinarith
    rcases mul_eq_zero.mp hv0 with hv_eq | hs1
    · linarith
    · rcases mul_eq_zero.mp hv1 with hv_eq2 | hs2
      · linarith
      · linarith
  obtain ⟨k₀, hk₀⟩ := hpos_one
  refine ⟨heq, hsum_var.tsum_pos (fun k ↦ mul_nonneg (sq_nonneg _)
    (uniformChannelLatticePMF_nonneg hlam hv s k)) k₀ hk₀⟩

/-- $\lambda$-derivative of $\Omega_{\lambda, v}(s) / \Theta_{\lambda, v}(s)$ for $\lambda > 0$ and
$v > 0$, expressed as the negated discrete Gaussian variance of $(s + 2kv)^2$. -/
theorem hasDerivAt_omega_div_theta_left {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (s : ℝ) :
    HasDerivAt (fun t ↦ uniformChannelOmega t v s / uniformChannelTheta t v s)
      (-∑' k : ℤ, ((s + 2 * (k : ℝ) * v) ^ 2 -
        uniformChannelOmega lam v s / uniformChannelTheta lam v s) ^ 2 *
        uniformChannelLatticePMF lam v s k) lam := by
  set θ := uniformChannelTheta lam v s
  set ω := uniformChannelOmega lam v s
  set M4 := ∑' k : ℤ, (s + 2 * (k : ℝ) * v) ^ 4 * Real.exp (-lam * (s + 2 * (k : ℝ) * v) ^ 2)
  have hθ_pos : 0 < θ := uniformChannelTheta_pos hlam hv s
  have hθ_ne : θ ≠ 0 := hθ_pos.ne'
  have hdiv := (hasDerivAt_uniformChannelOmega_left hlam hv s).div
    (hasDerivAt_uniformChannelTheta_left hlam hv s) hθ_ne
  refine hdiv.congr_deriv ?_
  have hvar := (tsum_variance_sq_mul_pmf_eq_and_pos hlam hv s).1
  rw [hvar]
  have hM4 : M4 / θ =
      ∑' k : ℤ, (s + 2 * (k : ℝ) * v) ^ 4 * uniformChannelLatticePMF lam v s k := by
    dsimp only [M4, θ]
    rw [← tsum_div_const]
    refine tsum_congr fun k ↦ ?_
    rw [uniformChannelLatticePMF_def, mul_div_assoc]
  change (-M4 * θ - ω * -ω) / θ ^ 2 = -((∑' k : ℤ, (s + 2 * (k : ℝ) * v) ^ 4 *
    uniformChannelLatticePMF lam v s k) - (ω / θ) ^ 2)
  rw [← hM4]
  field_simp [hθ_ne]
  ring

/-- For every $v > 0$ and $s \in \mathbb{R}$, the ratio
$\lambda \mapsto \Omega_{\lambda, v}(s) / \Theta_{\lambda, v}(s)$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_omega_div_theta {v : ℝ} (hv : 0 < v) (s : ℝ) :
    StrictAntiOn (fun lam ↦ uniformChannelOmega lam v s / uniformChannelTheta lam v s)
      (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · exact fun lam hlam ↦
      (hasDerivAt_omega_div_theta_left hlam hv s).continuousAt.continuousWithinAt
  · intro lam hlam
    rw [interior_Ioi] at hlam
    rw [(hasDerivAt_omega_div_theta_left hlam hv s).deriv]
    exact neg_lt_zero.mpr (tsum_variance_sq_mul_pmf_eq_and_pos hlam hv s).2

private theorem continuousOn_tsum_pow_mul_uniformChannelTheta_prod {v a R : ℝ}
    (ha : 0 < a) (hv : 0 < v) (hR : 0 ≤ R) (m : ℕ) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ ∑' k : ℤ, (p.2 + 2 * (k : ℝ) * v) ^ m *
        Real.exp (-p.1 * (p.2 + 2 * (k : ℝ) * v) ^ 2))
      (Set.Ici a ×ˢ Set.Icc (-R) R) := by
  have hσ : (1 / (2 * v * Real.sqrt a) : ℝ) ≠ 0 := by positivity
  have hu : Summable (fun k : ℤ ↦
      (R + 2 * v * |(k : ℝ)|) ^ m *
        Real.exp (a * R ^ 2 - 2 * a * v ^ 2 * (k : ℝ) ^ 2)) := by
    have hpoly : ∀ k : ℤ, (R + 2 * v * |(k : ℝ)|) ^ m =
        ∑ i ∈ Finset.range (m + 1),
          ((m.choose i : ℝ) * R ^ (m - i) * (2 * v) ^ i) * |(k : ℝ)| ^ i := by
      intro k
      rw [add_comm R, add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow]
      ring
    have hterm : (fun k : ℤ ↦
        (R + 2 * v * |(k : ℝ)|) ^ m *
          Real.exp (a * R ^ 2 - 2 * a * v ^ 2 * (k : ℝ) ^ 2)) =
        fun k : ℤ ↦ ∑ i ∈ Finset.range (m + 1),
          ((m.choose i : ℝ) * R ^ (m - i) * (2 * v) ^ i * Real.exp (a * R ^ 2)) *
            (|(k : ℝ)| ^ i * Real.exp (-((k : ℝ) - 0) ^ 2 /
              (2 * (1 / (2 * v * Real.sqrt a)) ^ 2))) := by
      funext k
      rw [hpoly k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : -((k : ℝ) - 0) ^ 2 / (2 * (1 / (2 * v * Real.sqrt a)) ^ 2) =
          -(2 * a * v ^ 2 * (k : ℝ) ^ 2) := by
        rw [sub_zero, div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt ha.le]
        field_simp
      rw [hsq, sub_eq_add_neg, Real.exp_add]
      ring
    rw [hterm]
    refine summable_sum fun i _ ↦ ?_
    exact (Real.summable_abs_pow_mul_exp_neg_sub_sq_div i 0
      (mul_pos two_pos (sq_pos_of_ne_zero hσ))).mul_left _
  refine continuousOn_tsum
    (f := fun (k : ℤ) (p : ℝ × ℝ) ↦
      (p.2 + 2 * (k : ℝ) * v) ^ m * Real.exp (-p.1 * (p.2 + 2 * (k : ℝ) * v) ^ 2))
    (s := Set.Ici a ×ˢ Set.Icc (-R) R)
    (fun k ↦ (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (p.2 + 2 * (k : ℝ) * v) ^ m * Real.exp (-p.1 * (p.2 + 2 * (k : ℝ) * v) ^ 2)).continuousOn)
    hu fun k p hp ↦ ?_
  have hp1 : a ≤ p.1 := hp.1
  have hp2 : |p.2| ≤ R := abs_le.mpr hp.2
  have hsq2 : p.2 ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2, hp2]
  have h2kv : |2 * (k : ℝ) * v| = 2 * v * |(k : ℝ)| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hv]
    ring
  have hbase : |p.2 + 2 * (k : ℝ) * v| ≤ R + 2 * v * |(k : ℝ)| := by
    calc |p.2 + 2 * (k : ℝ) * v|
        ≤ |p.2| + |2 * (k : ℝ) * v| := abs_add_le _ _
      _ = |p.2| + 2 * v * |(k : ℝ)| := by rw [h2kv]
      _ ≤ R + 2 * v * |(k : ℝ)| := by gcongr
  have hpow : |p.2 + 2 * (k : ℝ) * v| ^ m ≤ (R + 2 * v * |(k : ℝ)|) ^ m :=
    pow_le_pow_left₀ (abs_nonneg _) hbase m
  have hexp_le : -p.1 * (p.2 + 2 * (k : ℝ) * v) ^ 2 ≤ a * R ^ 2 - 2 * a * v ^ 2 * (k : ℝ) ^ 2 := by
    have h2 : (2 * (k : ℝ) * v) ^ 2 ≤ 2 * (p.2 + 2 * (k : ℝ) * v) ^ 2 + 2 * p.2 ^ 2 := by
      nlinarith [sq_nonneg (2 * p.2 + 2 * (k : ℝ) * v)]
    nlinarith [sq_nonneg (p.2 + 2 * (k : ℝ) * v), hsq2, hp1]
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul hpow (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)

/-- For every $v > 0$, the moment function $Q_v$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_uniformChannelQ {v : ℝ} (hv : 0 < v) :
    StrictAntiOn (uniformChannelQ v) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  rw [uniformChannelQ_def, uniformChannelQ_def]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hcont (lam : ℝ) (hlam : 0 < lam) :
      Continuous (fun s ↦ uniformChannelOmega lam v s / uniformChannelTheta lam v s) := by
    refine Continuous.div (continuous_iff_continuousAt.mpr fun s ↦ ?_)
      (continuous_uniformChannelTheta_right hlam hv)
      fun s ↦ (uniformChannelTheta_pos hlam hv s).ne'
    have hcon := continuousOn_tsum_pow_mul_uniformChannelTheta_prod (half_pos hlam) hv
      (by positivity : 0 ≤ |s| + 1) 2
    have hmem : Set.Ici (lam / 2) ×ˢ Set.Icc (-(|s| + 1)) (|s| + 1) ∈ 𝓝 (lam, s) :=
      prod_mem_nhds (Ici_mem_nhds (half_lt_self hlam))
        (Icc_mem_nhds (by linarith [neg_abs_le s]) (by linarith [le_abs_self s]))
    have hslice : ContinuousAt (fun x : ℝ ↦ (lam, x)) s :=
      continuousAt_const.prodMk continuousAt_id
    have hcat : ContinuousAt (fun x : ℝ ↦ uniformChannelOmega lam v x) s := by
      refine ((hcon.continuousAt hmem).comp (x := s) hslice).congr ?_
      filter_upwards with x
      exact (uniformChannelOmega_def lam v x).symm
    exact hcat
  have hint1 : IntegrableOn
      (fun s ↦ uniformChannelOmega lam₁ v s / uniformChannelTheta lam₁ v s) (Set.Ioc (-v) v) :=
    (hcont lam₁ hlam₁).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn
      (fun s ↦ uniformChannelOmega lam₂ v s / uniformChannelTheta lam₂ v s) (Set.Ioc (-v) v) :=
    (hcont lam₂ hlam₂).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← sub_pos, ← integral_sub hint1 hint2]
  have hdiff_pos : ∀ s : ℝ,
      0 < uniformChannelOmega lam₁ v s / uniformChannelTheta lam₁ v s -
        uniformChannelOmega lam₂ v s / uniformChannelTheta lam₂ v s :=
    fun s ↦ sub_pos.mpr (strictAntiOn_omega_div_theta hv s hlam₁ hlam₂ hlt)
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support
        (fun s ↦ uniformChannelOmega lam₁ v s / uniformChannelTheta lam₁ v s -
          uniformChannelOmega lam₂ v s / uniformChannelTheta lam₂ v s) = Set.univ := by
      ext s
      simp [(hdiff_pos s).ne']
    rw [hsupp, Set.univ_inter, Real.volume_Ioc, ENNReal.ofReal_pos]
    linarith
  · exact ae_of_all _ fun s ↦ (hdiff_pos s).le
  · exact hint1.sub hint2

end Monotonicity

/-! ### 3. Joint Continuity and Continuity of $Q_v$ on $(0, \infty)$ -/

section Continuity

/-- Joint continuity of $(\lambda, s) \mapsto \Theta_{\lambda, v}(s)$ on
$(0, \infty) \times \mathbb{R}$ for $v > 0$. -/
theorem continuousOn_uniformChannelTheta {v : ℝ} (hv : 0 < v) :
    ContinuousOn (fun p : ℝ × ℝ ↦ uniformChannelTheta p.1 v p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  intro p hp
  have hp1 : 0 < p.1 := hp.1
  have hcon := continuousOn_tsum_pow_mul_uniformChannelTheta_prod (half_pos hp1) hv
    (by positivity : 0 ≤ |p.2| + 1) 0
  have hmem : Set.Ici (p.1 / 2) ×ˢ Set.Icc (-(|p.2| + 1)) (|p.2| + 1) ∈ 𝓝 p := by
    refine prod_mem_nhds (Ici_mem_nhds (half_lt_self hp1)) ?_
    exact Icc_mem_nhds (by linarith [neg_abs_le p.2]) (by linarith [le_abs_self p.2])
  have hcat : ContinuousAt (fun q : ℝ × ℝ ↦ uniformChannelTheta q.1 v q.2) p := by
    refine (hcon.continuousAt hmem).congr ?_
    filter_upwards with q
    simp [uniformChannelTheta_def]
  exact hcat.continuousWithinAt

/-- Joint continuity of $(\lambda, s) \mapsto \Omega_{\lambda, v}(s)$ on
$(0, \infty) \times \mathbb{R}$ for $v > 0$. -/
theorem continuousOn_uniformChannelOmega {v : ℝ} (hv : 0 < v) :
    ContinuousOn (fun p : ℝ × ℝ ↦ uniformChannelOmega p.1 v p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  intro p hp
  have hp1 : 0 < p.1 := hp.1
  have hcon := continuousOn_tsum_pow_mul_uniformChannelTheta_prod (half_pos hp1) hv
    (by positivity : 0 ≤ |p.2| + 1) 2
  have hmem : Set.Ici (p.1 / 2) ×ˢ Set.Icc (-(|p.2| + 1)) (|p.2| + 1) ∈ 𝓝 p := by
    refine prod_mem_nhds (Ici_mem_nhds (half_lt_self hp1)) ?_
    exact Icc_mem_nhds (by linarith [neg_abs_le p.2]) (by linarith [le_abs_self p.2])
  have hcat : ContinuousAt (fun q : ℝ × ℝ ↦ uniformChannelOmega q.1 v q.2) p := by
    refine (hcon.continuousAt hmem).congr ?_
    filter_upwards with q
    simp [uniformChannelOmega_def]
  exact hcat.continuousWithinAt

/-- Continuity of $s \mapsto \Omega_{\lambda, v}(s)$ on $\mathbb{R}$ for $\lambda > 0$ and
$v > 0$. -/
theorem continuous_uniformChannelOmega_right {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Continuous (uniformChannelOmega lam v) :=
  (continuousOn_uniformChannelOmega hv).comp_continuous (continuous_const.prodMk continuous_id)
    fun _ ↦ ⟨hlam, trivial⟩

/-- Joint continuity of $(\lambda, s) \mapsto \Omega_{\lambda, v}(s) / \Theta_{\lambda, v}(s)$ on
$(0, \infty) \times \mathbb{R}$ for $v > 0$. -/
theorem continuousOn_omega_div_theta {v : ℝ} (hv : 0 < v) :
    ContinuousOn (fun p : ℝ × ℝ ↦ uniformChannelOmega p.1 v p.2 / uniformChannelTheta p.1 v p.2)
      (Set.Ioi 0 ×ˢ Set.univ) :=
  (continuousOn_uniformChannelOmega hv).div (continuousOn_uniformChannelTheta hv)
    fun p hp ↦ (uniformChannelTheta_pos hp.1 hv p.2).ne'

/-- Continuity of $Q_v$ on $(0, \infty)$ for $v > 0$. -/
theorem continuousOn_uniformChannelQ {v : ℝ} (hv : 0 < v) :
    ContinuousOn (uniformChannelQ v) (Set.Ioi 0) := by
  intro lam₀ hlam₀
  have hlam₀_pos : 0 < lam₀ := hlam₀
  have h_half_pos : 0 < lam₀ / 2 := half_pos hlam₀_pos
  have hcont_bound : Continuous
      (fun s ↦ uniformChannelOmega (lam₀ / 2) v s / uniformChannelTheta (lam₀ / 2) v s) :=
    (continuous_uniformChannelOmega_right h_half_pos hv).div
      (continuous_uniformChannelTheta_right h_half_pos hv)
      fun s ↦ (uniformChannelTheta_pos h_half_pos hv s).ne'
  have hint_bound : Integrable
      (fun s ↦ uniformChannelOmega (lam₀ / 2) v s / uniformChannelTheta (lam₀ / 2) v s)
      (volume.restrict (Set.Ioc (-v) v)) :=
    hcont_bound.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF_meas : ∀ᶠ lam in 𝓝 lam₀, AEStronglyMeasurable
      (fun s ↦ uniformChannelOmega lam v s / uniformChannelTheta lam v s)
      (volume.restrict (Set.Ioc (-v) v)) := by
    filter_upwards [Ioi_mem_nhds hlam₀_pos] with lam hlam
    exact ((continuous_uniformChannelOmega_right hlam hv).div
      (continuous_uniformChannelTheta_right hlam hv)
      fun s ↦ (uniformChannelTheta_pos hlam hv s).ne').aestronglyMeasurable
  have h_bound : ∀ᶠ lam in 𝓝 lam₀, ∀ᵐ s ∂(volume.restrict (Set.Ioc (-v) v)),
      ‖uniformChannelOmega lam v s / uniformChannelTheta lam v s‖ ≤
        uniformChannelOmega (lam₀ / 2) v s / uniformChannelTheta (lam₀ / 2) v s := by
    filter_upwards [Ioi_mem_nhds (half_lt_self hlam₀_pos)] with lam hlam
    refine ae_of_all _ fun s ↦ ?_
    have hnonneg : 0 ≤ uniformChannelOmega lam v s / uniformChannelTheta lam v s :=
      div_nonneg (uniformChannelOmega_nonneg lam v s) (uniformChannelTheta_nonneg lam v s)
    rw [Real.norm_of_nonneg hnonneg]
    exact (strictAntiOn_omega_div_theta hv s).antitoneOn h_half_pos (h_half_pos.trans hlam) hlam.le
  have h_cont : ∀ᵐ s ∂(volume.restrict (Set.Ioc (-v) v)),
      ContinuousAt (fun lam ↦ uniformChannelOmega lam v s / uniformChannelTheta lam v s) lam₀ := by
    refine ae_of_all _ fun s ↦ ?_
    have hjoint : ContinuousAt
        (fun p : ℝ × ℝ ↦ uniformChannelOmega p.1 v p.2 / uniformChannelTheta p.1 v p.2)
        (lam₀, s) :=
      (continuousOn_omega_div_theta hv).continuousAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hlam₀_pos, trivial⟩)
    have hslice : ContinuousAt (fun lam : ℝ ↦ (lam, s)) lam₀ :=
      continuousAt_id.prodMk continuousAt_const
    exact hjoint.comp (x := lam₀) hslice
  have h_int_cont : ContinuousAt
      (fun lam ↦ ∫ s in Set.Ioc (-v) v, uniformChannelOmega lam v s / uniformChannelTheta lam v s)
      lam₀ :=
    MeasureTheory.continuousAt_of_dominated hF_meas h_bound hint_bound h_cont
  have hQ_cont : ContinuousAt (uniformChannelQ v) lam₀ := by
    have hmul : ContinuousAt
        (fun lam ↦ (2 * v)⁻¹ *
          ∫ s in Set.Ioc (-v) v, uniformChannelOmega lam v s / uniformChannelTheta lam v s)
        lam₀ :=
      continuousAt_const.mul h_int_cont
    refine hmul.congr ?_
    filter_upwards with lam
    exact (uniformChannelQ_def v lam).symm
  exact hQ_cont.continuousWithinAt

end Continuity

end Papers.arxiv_2607_14352
end
