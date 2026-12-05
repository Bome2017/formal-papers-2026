/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "The logistic-normal integral
   and the moments of the logistic-normal distribution", arXiv:2607.07889 (v2),
   https://arxiv.org/abs/2607.07889. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2607_07889.Derivatives
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Moments of Logistic-Normal Random Variables

This module formalizes Section 5 (`\label{sec:5}`, Proposition 5.1, `\label{mom1}`–`\label{mom4}`,
`\label{X2mom}`, `\label{Xmomrec}`, and lines 753–754) of Pirjol (`arXiv:2607.07889v2`,
`paperR1.tex`): closed-form expressions for the first four moments of a logistic-normal random
variable $X \sim \mathrm{LogitNormal}(\mu, \sigma^2)$ in terms of $\varphi_j(-\mu, \sigma^2)$ for
$j = 0, 1, 2, 3$ (together with the shifted alternative form of $\mathbb{E}[X^2]$ in terms of
$\varphi(-\mu - \sigma^2, \sigma^2)$ and $\varphi_1(-\mu - \sigma^2, \sigma^2)$), the
higher-moment differential recursion
$p(\mathbb{E}[X^p] - \mathbb{E}[X^{p+1}]) = \frac{d}{d\mu}\mathbb{E}[X^p]$, and the general
polynomial-coefficient representation of $\mathbb{E}[X^p]$ in terms of $\varphi_j(-\mu, \sigma^2)$
($j = 0, 1, \dots, p - 1$).

## Main declarations

- `Papers.«arxiv-2607.07889».integral_id_logitNormalMeasure_ofReal` and
  `Papers.«arxiv-2607.07889».integral_id_logitNormalMeasure_eq`: First moment
  $\mathbb{E}[X] = \mathrm{Re}\,\varphi(-\mu, \sigma^2)$ (Proposition 5.1(i), `\label{mom1}`).
- `Papers.«arxiv-2607.07889».integral_sq_logitNormalMeasure_ofReal` and
  `Papers.«arxiv-2607.07889».integral_sq_logitNormalMeasure_eq`: Second moment $\mathbb{E}[X^2]$
  in terms of $\varphi(-\mu, \sigma^2)$ and $\varphi_1(-\mu, \sigma^2)$
  (Proposition 5.1(ii), `\label{mom2}`).
- `Papers.«arxiv-2607.07889».integral_sq_logitNormalMeasure_ofReal_shifted` and
  `Papers.«arxiv-2607.07889».integral_sq_logitNormalMeasure_eq_shifted`: Alternative shifted form
  of $\mathbb{E}[X^2]$ via $\varphi_{2,0}(-\mu, \sigma^2)$.
- `Papers.«arxiv-2607.07889».integral_pow_three_logitNormalMeasure_ofReal` and
  `Papers.«arxiv-2607.07889».integral_pow_three_logitNormalMeasure_eq`: Third moment
  $\mathbb{E}[X^3]$ (Proposition 5.1(iii), `\label{mom3}`).
- `Papers.«arxiv-2607.07889».integral_pow_four_logitNormalMeasure_ofReal` and
  `Papers.«arxiv-2607.07889».integral_pow_four_logitNormalMeasure_eq`: Fourth moment
  $\mathbb{E}[X^4]$ (Proposition 5.1(iv), `\label{mom4}`).
- `Papers.«arxiv-2607.07889».hasDerivAt_integral_pow_logitNormalMeasure` and
  `Papers.«arxiv-2607.07889».logitNormalMeasure_moment_rec`: Higher-moment differential
  recursion (`\label{Xmomrec}`).
- `Papers.«arxiv-2607.07889».logitNormalMeasure_moment_rec_one_eq`,
  `Papers.«arxiv-2607.07889».logitNormalMeasure_moment_rec_one_eq_mom2`, and
  `Papers.«arxiv-2607.07889».logitNormalMeasure_moment_rec_one_eq_X2mom`: Consistency checks at
  $p = 1$ (`\label{X2mom}`).
- `Papers.«arxiv-2607.07889».exists_poly_integral_pow_logitNormalMeasure`: General expression for
  every positive integer moment $\mathbb{E}[X^p]$ as a $\mu$-polynomial linear combination of
  $\varphi_j(-\mu, \sigma^2)$ for $j = 0, 1, \dots, p - 1$ (`paperR1.tex` lines 753–754).

## Source correspondence

- `paperR1.tex`, Section 5 (`\label{sec:5}`, lines 666–761).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_07889

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Moments of Logistic-Normal Random Variables (`\label{sec:5}`, Prop. 5.1, `\label{Xmomrec}`)
-/

/-- Auxiliary identity expressing the $n$-th moment of `TauCeti.Probability.logitNormalMeasure`
as a real Gaussian integral against $(1 + e^y)^{-n}$. -/
private lemma integral_pow_logitNormalMeasure_eq_integral (n : ℕ) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, x ^ n ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      ∫ y : ℝ, (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(1 / (2 * σ ^ 2)) * (-μ - y) ^ 2) * (1 / (1 + Real.exp y) ^ n) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hv : v ≠ 0 := by
    intro h
    have h0 : (v : ℝ) = 0 := congrArg NNReal.toReal h
    rw [hv_coe] at h0
    exact (sq_pos_of_pos hσ).ne' h0
  rw [TauCeti.Probability.integral_pow_logitNormalMeasure μ v n,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv, ← integral_neg_eq_self]
  congr 1 with y
  rw [smul_eq_mul, gaussianPDFReal_def, Real.sigmoid, hv_coe]
  dsimp only
  have hexp : -(-y - μ) ^ 2 / (2 * σ ^ 2) = -(1 / (2 * σ ^ 2)) * (-μ - y) ^ 2 := by ring
  rw [hexp, neg_neg, inv_pow]
  simp only [one_div]

/-- Complex-cast first moment of a logistic-normal random variable (Section 5, Proposition 5.1(i),
`\label{mom1}`, `paperR1.tex` line 678):
$$\mathbb{E}[X] = \varphi(-\mu, \sigma^2).$$ -/
theorem integral_id_logitNormalMeasure_ofReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ((∫ x : ℝ, x ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ) : ℂ) =
      logisticNormalIntegral ((-μ : ℝ) : ℂ) (σ ^ 2) := by
  have ht : 0 < σ ^ 2 := by positivity
  have h1 : (∫ x : ℝ, x ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      logisticNormalIntegralReal (-μ) (σ ^ 2) := by
    have hpow := integral_pow_logitNormalMeasure_eq_integral 1 μ hσ
    simp only [pow_one] at hpow
    rw [hpow, logisticNormalIntegralReal_eq_integral (-μ) ht]
  rw [h1, ← logisticNormalIntegral_ofReal (-μ) ht]

/-- Real first moment of a logistic-normal random variable (Section 5, Proposition 5.1(i),
`\label{mom1}`, `paperR1.tex` line 678):
$$\mathbb{E}[X] = \mathrm{Re}\,\varphi(-\mu, \sigma^2).$$ -/
theorem integral_id_logitNormalMeasure_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, x ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      (logisticNormalIntegral ((-μ : ℝ) : ℂ) (σ ^ 2)).re := by
  have h := congrArg Complex.re (integral_id_logitNormalMeasure_ofReal μ hσ)
  simpa using h

/-- Alternative shifted complex-cast second moment of a logistic-normal random variable obtained
from integration by parts for $\varphi_{2,0}(-\mu, \sigma^2)$:
$$\mathbb{E}[X^2] = e^{\mu + \frac{1}{2}\sigma^2}\left(-\left(1 + \frac{\mu}{\sigma^2}\right)
\varphi(-\mu - \sigma^2, \sigma^2)
- \frac{1}{\sigma^2}\varphi_1(-\mu - \sigma^2, \sigma^2)\right).$$ -/
theorem integral_sq_logitNormalMeasure_ofReal_shifted (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ((∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ) : ℂ) =
      Complex.exp ((μ : ℂ) + (1 / 2 : ℂ) * (σ : ℂ) ^ 2) *
        (-((1 : ℂ) + (μ : ℂ) / (σ : ℂ) ^ 2) *
            logisticNormalIntegral ((-μ - σ ^ 2 : ℝ) : ℂ) (σ ^ 2) -
          (1 / (σ : ℂ) ^ 2) *
            genLogisticNormalIntegral 1 ((-μ - σ ^ 2 : ℝ) : ℂ) (σ ^ 2)) := by
  have ht : 0 < σ ^ 2 := by positivity
  have hsq_cast :
      ((∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ) : ℂ) =
        sqLogisticNormalIntegral ((-μ : ℝ) : ℂ) (σ ^ 2) := by
    rw [integral_pow_logitNormalMeasure_eq_integral 2 μ hσ]
    unfold sqLogisticNormalIntegral
    change RCLike.ofReal (∫ y : ℝ, _) = ∫ y : ℝ, _
    rw [← integral_ofReal]
    congr 1 with y
    change (((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(1 / (2 * σ ^ 2)) * (-μ - y) ^ 2) * (1 / (1 + Real.exp y) ^ 2) : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * ((σ ^ 2 : ℝ) : ℂ))) * ((y : ℂ) - ((-μ : ℝ) : ℂ)) ^ 2) *
        (1 / (1 + Complex.exp (y : ℂ)) ^ 2)
    push_cast
    have hexp : -(1 / (2 * (σ : ℂ) ^ 2)) * (-(μ : ℂ) - (y : ℂ)) ^ 2 =
        -(1 / (2 * (σ : ℂ) ^ 2)) * ((y : ℂ) - -(μ : ℂ)) ^ 2 := by ring
    rw [hexp]
  rw [hsq_cast, sqLogisticNormalIntegral_eq ht ((-μ : ℝ) : ℂ)]
  have ha1 : -((-μ : ℝ) : ℂ) + (1 / 2 : ℂ) * ((σ ^ 2 : ℝ) : ℂ) =
      (μ : ℂ) + (1 / 2 : ℂ) * (σ : ℂ) ^ 2 := by push_cast; ring
  have ha2 : ((-μ : ℝ) : ℂ) / ((σ ^ 2 : ℝ) : ℂ) - 1 = -((1 : ℂ) + (μ : ℂ) / (σ : ℂ) ^ 2) := by
    push_cast; ring
  have ha3 : ((-μ : ℝ) : ℂ) - ((σ ^ 2 : ℝ) : ℂ) = ((-μ - σ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have ha4 : (1 / ((σ ^ 2 : ℝ) : ℂ)) = 1 / (σ : ℂ) ^ 2 := by push_cast; rfl
  rw [ha1, ha2, ha3, ha4]

/-- Alternative shifted real second moment of a logistic-normal random variable. -/
theorem integral_sq_logitNormalMeasure_eq_shifted (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      (Complex.exp ((μ : ℂ) + (1 / 2 : ℂ) * (σ : ℂ) ^ 2) *
        (-((1 : ℂ) + (μ : ℂ) / (σ : ℂ) ^ 2) *
            logisticNormalIntegral ((-μ - σ ^ 2 : ℝ) : ℂ) (σ ^ 2) -
          (1 / (σ : ℂ) ^ 2) *
            genLogisticNormalIntegral 1 ((-μ - σ ^ 2 : ℝ) : ℂ) (σ ^ 2))).re := by
  have h := congrArg Complex.re (integral_sq_logitNormalMeasure_ofReal_shifted μ hσ)
  simpa using h

/-- Pointwise derivative of `Real.sigmoid`: $\sigma'(x) = \sigma(x)(1 - \sigma(x))$. -/
private lemma hasDerivAt_sigmoid (x : ℝ) :
    HasDerivAt Real.sigmoid (Real.sigmoid x * (1 - Real.sigmoid x)) x := by
  have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hd : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (-u)) (-Real.exp (-x)) x := by
    simpa using ((hasDerivAt_id x).neg.exp).const_add (1 : ℝ)
  have hinv : HasDerivAt (fun u : ℝ ↦ (1 + Real.exp (-u))⁻¹)
      (-(-Real.exp (-x)) / (1 + Real.exp (-x)) ^ 2) x :=
    hd.inv hden
  have hfun : (fun u : ℝ ↦ (1 + Real.exp (-u))⁻¹) = Real.sigmoid := by
    ext u; unfold Real.sigmoid; simp
  rw [hfun] at hinv
  convert hinv using 1
  rw [Real.sigmoid]
  field_simp [hden]
  ring

/-- Derivative with respect to the location parameter $\mu$ of the $p$-th logistic-normal moment
(Section 5, `\label{Xmomrec}`, `paperR1.tex` line 743). -/
theorem hasDerivAt_integral_pow_logitNormalMeasure {p : ℕ} (hp : 1 ≤ p) (μ : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt
      (fun m : ℝ ↦ ∫ x : ℝ, x ^ p ∂TauCeti.Probability.logitNormalMeasure m
        ⟨σ ^ 2, sq_nonneg σ⟩)
      ((p : ℝ) * ((∫ x : ℝ, x ^ p ∂TauCeti.Probability.logitNormalMeasure μ
          ⟨σ ^ 2, sq_nonneg σ⟩) -
        (∫ x : ℝ, x ^ (p + 1) ∂TauCeti.Probability.logitNormalMeasure μ
          ⟨σ ^ 2, sq_nonneg σ⟩))) μ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hv : v ≠ 0 := by
    intro h
    have h0 : (v : ℝ) = 0 := congrArg NNReal.toReal h
    rw [hv_coe] at h0
    exact (sq_pos_of_pos hσ).ne' h0
  have hshift : ∀ (k : ℕ) (m : ℝ),
      (∫ x : ℝ, x ^ k ∂TauCeti.Probability.logitNormalMeasure m v) =
        ∫ u : ℝ, Real.sigmoid (u + m) ^ k ∂gaussianReal 0 v := by
    intro k m
    rw [TauCeti.Probability.integral_pow_logitNormalMeasure m v k,
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv,
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
    have htrans := integral_add_right_eq_self (μ := volume)
      (fun y : ℝ ↦ gaussianPDFReal m v y • Real.sigmoid y ^ k) m
    rw [← htrans]
    congr 1 with u
    simp only [smul_eq_mul, gaussianPDFReal_def, add_sub_cancel_right, sub_zero]
  have hfun_eq :
      (fun m : ℝ ↦ ∫ x : ℝ, x ^ p ∂TauCeti.Probability.logitNormalMeasure m
        ⟨σ ^ 2, sq_nonneg σ⟩) =
      fun m : ℝ ↦ ∫ u : ℝ, Real.sigmoid (u + m) ^ p ∂gaussianReal 0 v :=
    funext (hshift p)
  rw [hfun_eq]
  have hsig_bounds : ∀ x : ℝ, 0 ≤ Real.sigmoid x ∧ Real.sigmoid x ≤ 1 := fun x ↦
    ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := fun (m : ℝ) (u : ℝ) ↦ Real.sigmoid (u + m) ^ p)
    (F' := fun (m : ℝ) (u : ℝ) ↦
      (p : ℝ) * (Real.sigmoid (u + m) ^ p - Real.sigmoid (u + m) ^ (p + 1)))
    (μ := gaussianReal 0 v)
    (Metric.ball_mem_nhds μ zero_lt_one)
    (Filter.Eventually.of_forall fun m ↦ by
      have hcont : Continuous (fun u : ℝ ↦ Real.sigmoid (u + m) ^ p) := by fun_prop
      exact hcont.aestronglyMeasurable)
    (by
      have hcont : Continuous (fun u : ℝ ↦ Real.sigmoid (u + μ) ^ p) := by fun_prop
      refine Integrable.mono' (integrable_const (1 : ℝ)) hcont.aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hsig_bounds _).1 p)]
      exact pow_le_one₀ (hsig_bounds _).1 (hsig_bounds _).2)
    (by
      have hcont : Continuous (fun u : ℝ ↦
          (p : ℝ) * (Real.sigmoid (u + μ) ^ p - Real.sigmoid (u + μ) ^ (p + 1))) := by fun_prop
      exact hcont.aestronglyMeasurable)
    (ae_of_all _ fun u m _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
      have h01 := hsig_bounds (u + m)
      have hp1 : 0 ≤ Real.sigmoid (u + m) ^ p ∧ Real.sigmoid (u + m) ^ p ≤ 1 :=
        ⟨pow_nonneg h01.1 p, pow_le_one₀ h01.1 h01.2⟩
      have hp2 : 0 ≤ Real.sigmoid (u + m) ^ (p + 1) ∧ Real.sigmoid (u + m) ^ (p + 1) ≤ 1 :=
        ⟨pow_nonneg h01.1 (p + 1), pow_le_one₀ h01.1 h01.2⟩
      have habs : |Real.sigmoid (u + m) ^ p - Real.sigmoid (u + m) ^ (p + 1)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) p])
    (integrable_const (2 * (p : ℝ)))
    (ae_of_all _ fun u m _ ↦ by
      have harg : HasDerivAt (fun w : ℝ ↦ u + w) 1 m := by
        simpa using (hasDerivAt_id m).const_add u
      have hcomp := ((hasDerivAt_sigmoid (u + m)).comp m harg).pow p
      convert hcomp using 1
      · ext w; rfl
      · have hp_split : Real.sigmoid (u + m) ^ p =
            Real.sigmoid (u + m) ^ (p - 1) * Real.sigmoid (u + m) := by
          conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
        dsimp only [Function.comp_apply]
        rw [pow_succ, hp_split]
        ring)
  have hint_eq :
      (∫ u : ℝ, (p : ℝ) * (Real.sigmoid (u + μ) ^ p - Real.sigmoid (u + μ) ^ (p + 1))
        ∂gaussianReal 0 v) =
      (p : ℝ) * ((∫ u : ℝ, Real.sigmoid (u + μ) ^ p ∂gaussianReal 0 v) -
        (∫ u : ℝ, Real.sigmoid (u + μ) ^ (p + 1) ∂gaussianReal 0 v)) := by
    have hint_k : ∀ k : ℕ,
        Integrable (fun u : ℝ ↦ Real.sigmoid (u + μ) ^ k) (gaussianReal 0 v) := by
      intro k
      have hcont : Continuous (fun u : ℝ ↦ Real.sigmoid (u + μ) ^ k) := by fun_prop
      refine Integrable.mono' (integrable_const (1 : ℝ)) hcont.aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hsig_bounds _).1 k)]
      exact pow_le_one₀ (hsig_bounds _).1 (hsig_bounds _).2
    rw [integral_const_mul, integral_sub (hint_k p) (hint_k (p + 1))]
  have hres := hdiff.2
  rw [hint_eq, ← hshift p μ, ← hshift (p + 1) μ] at hres
  exact hres

/-- Higher-moment differential recursion for logistic-normal random variables (Section 5,
`\label{Xmomrec}`, `paperR1.tex` line 743): for every integer $p \ge 1$ and $\sigma > 0$,
$$p\left(\mathbb{E}[X^p] - \mathbb{E}[X^{p+1}]\right) = \frac{d}{d\mu}\mathbb{E}[X^p].$$ -/
theorem logitNormalMeasure_moment_rec {p : ℕ} (hp : 1 ≤ p) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (p : ℝ) * ((∫ x : ℝ, x ^ p ∂TauCeti.Probability.logitNormalMeasure μ
        ⟨σ ^ 2, sq_nonneg σ⟩) -
      (∫ x : ℝ, x ^ (p + 1) ∂TauCeti.Probability.logitNormalMeasure μ
        ⟨σ ^ 2, sq_nonneg σ⟩)) =
    deriv (fun m : ℝ ↦ ∫ x : ℝ, x ^ p ∂TauCeti.Probability.logitNormalMeasure m
      ⟨σ ^ 2, sq_nonneg σ⟩) μ :=
  (hasDerivAt_integral_pow_logitNormalMeasure hp μ hσ).deriv.symm

/-- Real-parameter derivative of $m \mapsto \varphi_j(-m, \sigma^2)$ with respect to $m$ at $\mu$,
from `\label{dphi}` (`hasDerivAt_genLogisticNormalIntegral_left`). -/
private lemma hasDerivAt_genLogisticNormalIntegral_neg_ofReal (j : ℕ) (μ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) :
    HasDerivAt (fun m : ℝ ↦ genLogisticNormalIntegral j ((-m : ℝ) : ℂ) (σ ^ 2))
      (-((μ : ℂ) / (σ : ℂ) ^ 2) * genLogisticNormalIntegral j ((-μ : ℝ) : ℂ) (σ ^ 2) -
        (1 / (σ : ℂ) ^ 2) * genLogisticNormalIntegral (j + 1) ((-μ : ℝ) : ℂ) (σ ^ 2)) μ := by
  have ht : 0 < σ ^ 2 := by positivity
  exact (((hasDerivAt_genLogisticNormalIntegral_left j ht ((-μ : ℝ) : ℂ)).comp_ofReal).scomp μ
    (hasDerivAt_neg μ)).congr_deriv (by
      rw [neg_smul, one_smul]
      push_cast
      ring)

/-- Complex-cast one-step moment recursion: if $\mathbb{E}[X^p] = f(\mu)$ for all $\mu$ and $f$
has real-variable derivative $d$ at $\mu$, then $\mathbb{E}[X^{p+1}] = f(\mu) - d / p$. -/
private lemma integral_pow_succ_logitNormalMeasure_ofReal_of_hasDerivAt {p : ℕ} (hp : 1 ≤ p)
    (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℂ} {d : ℂ}
    (hM : ∀ m : ℝ, ((∫ x : ℝ, x ^ p ∂TauCeti.Probability.logitNormalMeasure m
        ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ) : ℂ) = f m)
    (hf : HasDerivAt f d μ) :
    ((∫ x : ℝ, x ^ (p + 1) ∂TauCeti.Probability.logitNormalMeasure μ
      ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ) : ℂ) = f μ - d / (p : ℂ) := by
  have hd_real := (hasDerivAt_integral_pow_logitNormalMeasure hp μ hσ).ofReal_comp
  have hfun : (fun m : ℝ ↦ ((∫ x : ℝ, x ^ p ∂TauCeti.Probability.logitNormalMeasure m
      ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ) : ℂ)) = f := funext hM
  rw [hfun] at hd_real
  have huniq : (((p : ℝ) * ((∫ x : ℝ, x ^ p ∂TauCeti.Probability.logitNormalMeasure μ
      ⟨σ ^ 2, sq_nonneg σ⟩) -
    (∫ x : ℝ, x ^ (p + 1) ∂TauCeti.Probability.logitNormalMeasure μ
      ⟨σ ^ 2, sq_nonneg σ⟩)) : ℝ) : ℂ) = d := hd_real.unique hf
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at huniq
  rw [hM μ] at huniq
  rw [← huniq]
  field_simp [hp0]
  ring

/-- Complex-cast second moment of a logistic-normal random variable (Section 5, Proposition 5.1(ii),
`\label{mom2}`, `paperR1.tex` lines 680–682):
$$\mathbb{E}[X^2] = \left(1 + \frac{\mu}{\sigma^2}\right)\varphi(-\mu, \sigma^2)
+ \frac{1}{\sigma^2}\varphi_1(-\mu, \sigma^2).$$ -/
theorem integral_sq_logitNormalMeasure_ofReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ((∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ) : ℂ) =
      ((1 : ℂ) + (μ : ℂ) / (σ : ℂ) ^ 2) *
          logisticNormalIntegral ((-μ : ℝ) : ℂ) (σ ^ 2) +
        (1 / (σ : ℂ) ^ 2) *
          genLogisticNormalIntegral 1 ((-μ : ℝ) : ℂ) (σ ^ 2) := by
  have h0 := hasDerivAt_genLogisticNormalIntegral_neg_ofReal 0 μ hσ
  simp only [genLogisticNormalIntegral_zero_eq, zero_add] at h0
  have hstep := integral_pow_succ_logitNormalMeasure_ofReal_of_hasDerivAt (le_refl 1) μ hσ
    (fun m ↦ by simpa only [pow_one] using integral_id_logitNormalMeasure_ofReal m hσ) h0
  simp only [Nat.reduceAdd, Nat.cast_one, div_one] at hstep
  rw [hstep]
  ring

/-- Real second moment of a logistic-normal random variable (Section 5, Proposition 5.1(ii),
`\label{mom2}`, `paperR1.tex` lines 680–682). -/
theorem integral_sq_logitNormalMeasure_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      (((1 : ℂ) + (μ : ℂ) / (σ : ℂ) ^ 2) *
          logisticNormalIntegral ((-μ : ℝ) : ℂ) (σ ^ 2) +
        (1 / (σ : ℂ) ^ 2) *
          genLogisticNormalIntegral 1 ((-μ : ℝ) : ℂ) (σ ^ 2)).re := by
  have h := congrArg Complex.re (integral_sq_logitNormalMeasure_ofReal μ hσ)
  simpa using h

/-- Complex-cast third moment of a logistic-normal random variable (Section 5, Proposition 5.1(iii),
`\label{mom3}`, `paperR1.tex` lines 686–691):
$$\mathbb{E}[X^3] = \left(\left(1 + \frac{\mu}{\sigma^2}\right)\left(1 +
\frac{\mu}{2\sigma^2}\right)
- \frac{1}{2\sigma^2}\right)\varphi(-\mu, \sigma^2)
+ \frac{1}{\sigma^2}\left(\frac{3}{2} + \frac{\mu}{\sigma^2}\right)\varphi_1(-\mu, \sigma^2)
+ \frac{1}{2\sigma^4}\varphi_2(-\mu, \sigma^2).$$ -/
theorem integral_pow_three_logitNormalMeasure_ofReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ((∫ x : ℝ, x ^ 3 ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ) : ℂ) =
      (((1 : ℂ) + (μ : ℂ) / (σ : ℂ) ^ 2) * ((1 : ℂ) + (μ : ℂ) / (2 * (σ : ℂ) ^ 2)) -
          1 / (2 * (σ : ℂ) ^ 2)) *
          logisticNormalIntegral ((-μ : ℝ) : ℂ) (σ ^ 2) +
        (1 / (σ : ℂ) ^ 2) * ((3 / 2 : ℂ) + (μ : ℂ) / (σ : ℂ) ^ 2) *
          genLogisticNormalIntegral 1 ((-μ : ℝ) : ℂ) (σ ^ 2) +
        (1 / (2 * (σ : ℂ) ^ 4)) *
          genLogisticNormalIntegral 2 ((-μ : ℝ) : ℂ) (σ ^ 2) := by
  have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have h0 := hasDerivAt_genLogisticNormalIntegral_neg_ofReal 0 μ hσ
  simp only [genLogisticNormalIntegral_zero_eq, zero_add] at h0
  have h1 := hasDerivAt_genLogisticNormalIntegral_neg_ofReal 1 μ hσ
  have hm : HasDerivAt (fun m : ℝ ↦ (m : ℂ)) (1 : ℂ) μ :=
    (hasDerivAt_id μ).ofReal_comp
  have hc0 : HasDerivAt (fun m : ℝ ↦ (1 : ℂ) + (m : ℂ) / (σ : ℂ) ^ 2)
      ((1 : ℂ) / (σ : ℂ) ^ 2) μ := by
    simpa using (hm.div_const ((σ : ℂ) ^ 2)).const_add (1 : ℂ)
  have hf := (hc0.mul h0).add (h1.const_mul (1 / (σ : ℂ) ^ 2))
  have hstep := integral_pow_succ_logitNormalMeasure_ofReal_of_hasDerivAt
    (by norm_num : 1 ≤ 2) μ hσ (fun m ↦ integral_sq_logitNormalMeasure_ofReal m hσ) hf
  rw [hstep]
  push_cast
  field_simp [hσ0]
  ring

/-- Real third moment of a logistic-normal random variable (Section 5, Proposition 5.1(iii),
`\label{mom3}`, `paperR1.tex` lines 686–691). -/
theorem integral_pow_three_logitNormalMeasure_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, x ^ 3 ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      ((((1 : ℂ) + (μ : ℂ) / (σ : ℂ) ^ 2) * ((1 : ℂ) + (μ : ℂ) / (2 * (σ : ℂ) ^ 2)) -
          1 / (2 * (σ : ℂ) ^ 2)) *
          logisticNormalIntegral ((-μ : ℝ) : ℂ) (σ ^ 2) +
        (1 / (σ : ℂ) ^ 2) * ((3 / 2 : ℂ) + (μ : ℂ) / (σ : ℂ) ^ 2) *
          genLogisticNormalIntegral 1 ((-μ : ℝ) : ℂ) (σ ^ 2) +
        (1 / (2 * (σ : ℂ) ^ 4)) *
          genLogisticNormalIntegral 2 ((-μ : ℝ) : ℂ) (σ ^ 2)).re := by
  have h := congrArg Complex.re (integral_pow_three_logitNormalMeasure_ofReal μ hσ)
  simpa using h

/-- Pure algebraic step for Proposition 5.1(iv) (`\label{mom4}`). -/
private lemma mom4_alg {μ t φ0 φ1 φ2 φ3 : ℂ} (ht : t ≠ 0) :
    (((1 + μ / t) * (1 + μ / (2 * t)) - 1 / (2 * t)) * φ0 +
      (1 / t) * (3 / 2 + μ / t) * φ1 + (1 / (2 * t ^ 2)) * φ2) -
    (((3 / (2 * t) + μ / t ^ 2) * φ0 +
      ((1 + μ / t) * (1 + μ / (2 * t)) - 1 / (2 * t)) * (-(μ / t) * φ0 - (1 / t) * φ1)) +
      ((1 / t ^ 2) * φ1 + (1 / t) * (3 / 2 + μ / t) * (-(μ / t) * φ1 - (1 / t) * φ2)) +
      (1 / (2 * t ^ 2)) * (-(μ / t) * φ2 - (1 / t) * φ3)) / 3 =
    (1 + μ ^ 3 / (6 * t ^ 3) - μ / (2 * t ^ 2) + μ ^ 2 / t ^ 2 - 1 / t + 11 * μ / (6 * t)) * φ0 +
      (μ ^ 2 / (2 * t ^ 3) - 1 / (2 * t ^ 2) + 2 * μ / t ^ 2 + 11 / (6 * t)) * φ1 +
      (μ / (2 * t ^ 3) + 1 / t ^ 2) * φ2 + (1 / (6 * t ^ 3)) * φ3 := by
  field_simp [ht]
  ring

/-- Complex-cast fourth moment of a logistic-normal random variable (Section 5, Proposition 5.1(iv),
`\label{mom4}`, `paperR1.tex` lines 695–707):
$$\mathbb{E}[X^4] = \left(1 + \frac{\mu^3}{6\sigma^6} - \frac{\mu}{2\sigma^4}
+ \frac{\mu^2}{\sigma^4} - \frac{1}{\sigma^2} + \frac{11\mu}{6\sigma^2}\right)
\varphi(-\mu, \sigma^2)
+ \left(\frac{\mu^2}{2\sigma^6} - \frac{1}{2\sigma^4} + \frac{2\mu}{\sigma^4}
+ \frac{11}{6\sigma^2}\right)\varphi_1(-\mu, \sigma^2)
+ \left(\frac{\mu}{2\sigma^6} + \frac{1}{\sigma^4}\right)\varphi_2(-\mu, \sigma^2)
+ \frac{1}{6\sigma^6}\varphi_3(-\mu, \sigma^2).$$ -/
theorem integral_pow_four_logitNormalMeasure_ofReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ((∫ x : ℝ, x ^ 4 ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ) : ℂ) =
      ((1 : ℂ) + (μ : ℂ) ^ 3 / (6 * (σ : ℂ) ^ 6) - (μ : ℂ) / (2 * (σ : ℂ) ^ 4) +
          (μ : ℂ) ^ 2 / (σ : ℂ) ^ 4 - 1 / (σ : ℂ) ^ 2 +
          11 * (μ : ℂ) / (6 * (σ : ℂ) ^ 2)) *
          logisticNormalIntegral ((-μ : ℝ) : ℂ) (σ ^ 2) +
        ((μ : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 6) - 1 / (2 * (σ : ℂ) ^ 4) +
          2 * (μ : ℂ) / (σ : ℂ) ^ 4 + 11 / (6 * (σ : ℂ) ^ 2)) *
          genLogisticNormalIntegral 1 ((-μ : ℝ) : ℂ) (σ ^ 2) +
        ((μ : ℂ) / (2 * (σ : ℂ) ^ 6) + 1 / (σ : ℂ) ^ 4) *
          genLogisticNormalIntegral 2 ((-μ : ℝ) : ℂ) (σ ^ 2) +
        (1 / (6 * (σ : ℂ) ^ 6)) *
          genLogisticNormalIntegral 3 ((-μ : ℝ) : ℂ) (σ ^ 2) := by
  have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  set t : ℂ := (σ : ℂ) ^ 2
  have ht0 : t ≠ 0 := pow_ne_zero 2 hσ0
  have h0 := hasDerivAt_genLogisticNormalIntegral_neg_ofReal 0 μ hσ
  simp only [genLogisticNormalIntegral_zero_eq, zero_add] at h0
  have h1 := hasDerivAt_genLogisticNormalIntegral_neg_ofReal 1 μ hσ
  have h2 := hasDerivAt_genLogisticNormalIntegral_neg_ofReal 2 μ hσ
  have hm : HasDerivAt (fun m : ℝ ↦ (m : ℂ)) (1 : ℂ) μ :=
    (hasDerivAt_id μ).ofReal_comp
  have hc0a : HasDerivAt (fun m : ℝ ↦ (1 : ℂ) + (m : ℂ) / t) ((1 : ℂ) / t) μ :=
    (hm.div_const t).const_add (1 : ℂ)
  have hc0b : HasDerivAt (fun m : ℝ ↦ (1 : ℂ) + (m : ℂ) / (2 * t)) ((1 : ℂ) / (2 * t)) μ :=
    (hm.div_const (2 * t)).const_add (1 : ℂ)
  have hc0 : HasDerivAt
      (fun m : ℝ ↦ ((1 : ℂ) + (m : ℂ) / t) * ((1 : ℂ) + (m : ℂ) / (2 * t)) - 1 / (2 * t))
      (3 / (2 * t) + (μ : ℂ) / t ^ 2) μ :=
    ((hc0a.mul hc0b).sub_const (1 / (2 * t))).congr_deriv (by field_simp [ht0]; ring)
  have hc1 : HasDerivAt (fun m : ℝ ↦ (1 / t) * ((3 / 2 : ℂ) + (m : ℂ) / t)) (1 / t ^ 2) μ :=
    (((hm.div_const t).const_add (3 / 2 : ℂ)).const_mul (1 / t)).congr_deriv
      (by field_simp [ht0])
  have hf := ((hc0.mul h0).add (hc1.mul h1)).add (h2.const_mul (1 / (2 * (σ : ℂ) ^ 4)))
  have hstep := integral_pow_succ_logitNormalMeasure_ofReal_of_hasDerivAt
    (by norm_num : 1 ≤ 3) μ hσ (fun m ↦ integral_pow_three_logitNormalMeasure_ofReal m hσ) hf
  rw [hstep]
  have ht4 : (σ : ℂ) ^ 4 = t ^ 2 := by simp only [t]; ring
  have ht6 : (σ : ℂ) ^ 6 = t ^ 3 := by simp only [t]; ring
  have h11 : (1 + 1 : ℕ) = 2 := rfl
  have h21 : (2 + 1 : ℕ) = 3 := rfl
  have h3c : ((3 : ℕ) : ℂ) = (3 : ℂ) := by norm_num
  rw [ht4, ht6, h11, h21, h3c]
  exact mom4_alg ht0

/-- Real fourth moment of a logistic-normal random variable (Section 5, Proposition 5.1(iv),
`\label{mom4}`, `paperR1.tex` lines 695–707). -/
theorem integral_pow_four_logitNormalMeasure_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, x ^ 4 ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      (((1 : ℂ) + (μ : ℂ) ^ 3 / (6 * (σ : ℂ) ^ 6) - (μ : ℂ) / (2 * (σ : ℂ) ^ 4) +
          (μ : ℂ) ^ 2 / (σ : ℂ) ^ 4 - 1 / (σ : ℂ) ^ 2 +
          11 * (μ : ℂ) / (6 * (σ : ℂ) ^ 2)) *
          logisticNormalIntegral ((-μ : ℝ) : ℂ) (σ ^ 2) +
        ((μ : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 6) - 1 / (2 * (σ : ℂ) ^ 4) +
          2 * (μ : ℂ) / (σ : ℂ) ^ 4 + 11 / (6 * (σ : ℂ) ^ 2)) *
          genLogisticNormalIntegral 1 ((-μ : ℝ) : ℂ) (σ ^ 2) +
        ((μ : ℂ) / (2 * (σ : ℂ) ^ 6) + 1 / (σ : ℂ) ^ 4) *
          genLogisticNormalIntegral 2 ((-μ : ℝ) : ℂ) (σ ^ 2) +
        (1 / (6 * (σ : ℂ) ^ 6)) *
          genLogisticNormalIntegral 3 ((-μ : ℝ) : ℂ) (σ ^ 2)).re := by
  have h := congrArg Complex.re (integral_pow_four_logitNormalMeasure_ofReal μ hσ)
  simpa using h

/-- Consistency check (Section 5, `\label{X2mom}`, `paperR1.tex` line 734): combining the recursion
`\label{Xmomrec}` at $p = 1$ gives $\mathbb{E}[X^2] = \mathbb{E}[X] - \frac{d}{d\mu}\mathbb{E}[X]$.
-/
theorem logitNormalMeasure_moment_rec_one_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      (∫ x : ℝ, x ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) -
        deriv (fun m : ℝ ↦ ∫ x : ℝ, x ∂TauCeti.Probability.logitNormalMeasure m
          ⟨σ ^ 2, sq_nonneg σ⟩) μ := by
  have hrec := logitNormalMeasure_moment_rec (le_refl 1) μ hσ
  simp only [Nat.cast_one, one_mul, pow_one, Nat.reduceAdd] at hrec
  linarith

/-- Direct consistency check (Section 5, `\label{X2mom}` and `\label{mom2}`, `paperR1.tex`
lines 734–737): $\mathbb{E}[X] - \frac{d}{d\mu}\mathbb{E}[X]$ matches the Proposition 5.1(ii)
formula in terms of $\varphi(-\mu, \sigma^2)$ and $\varphi_1(-\mu, \sigma^2)$. -/
theorem logitNormalMeasure_moment_rec_one_eq_mom2 (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ((∫ x : ℝ, x ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ -
        deriv (fun m : ℝ ↦ ∫ x : ℝ, x ∂TauCeti.Probability.logitNormalMeasure m
          ⟨σ ^ 2, sq_nonneg σ⟩) μ : ℝ) : ℂ) =
      ((1 : ℂ) + (μ : ℂ) / (σ : ℂ) ^ 2) *
          logisticNormalIntegral ((-μ : ℝ) : ℂ) (σ ^ 2) +
        (1 / (σ : ℂ) ^ 2) *
          genLogisticNormalIntegral 1 ((-μ : ℝ) : ℂ) (σ ^ 2) := by
  rw [← logitNormalMeasure_moment_rec_one_eq μ hσ, integral_sq_logitNormalMeasure_ofReal μ hσ]

/-- Explicit re-expansion of the shifted second-moment form from `\label{X2mom}` at $p = 1$. -/
theorem logitNormalMeasure_moment_rec_one_eq_X2mom (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ((∫ x : ℝ, x ∂TauCeti.Probability.logitNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ -
        deriv (fun m : ℝ ↦ ∫ x : ℝ, x ∂TauCeti.Probability.logitNormalMeasure m
          ⟨σ ^ 2, sq_nonneg σ⟩) μ : ℝ) : ℂ) =
      Complex.exp ((μ : ℂ) + (1 / 2 : ℂ) * (σ : ℂ) ^ 2) *
        (-((1 : ℂ) + (μ : ℂ) / (σ : ℂ) ^ 2) *
            logisticNormalIntegral ((-μ - σ ^ 2 : ℝ) : ℂ) (σ ^ 2) -
          (1 / (σ : ℂ) ^ 2) *
            genLogisticNormalIntegral 1 ((-μ - σ ^ 2 : ℝ) : ℂ) (σ ^ 2)) := by
  rw [← logitNormalMeasure_moment_rec_one_eq μ hσ,
    integral_sq_logitNormalMeasure_ofReal_shifted μ hσ]

/-- Pure algebraic step for the inductive polynomial moment representation. -/
private lemma poly_step_alg {p p' φ0 φ1 μ t n : ℂ} (ht : t ≠ 0) (hn : n ≠ 0) :
    p * φ0 - (p' * φ0 + p * (-(μ / t) * φ0 - (1 / t) * φ1)) / n =
      ((1 + 1 / (n * t) * μ) * p - (1 / n) * p') * φ0 + (1 / (n * t) * p) * φ1 := by
  field_simp [ht, hn]
  ring

/-- General polynomial representation of positive integer logistic-normal moments (Section 5,
`paperR1.tex` lines 753–754): for every $p \ge 1$ and $\sigma > 0$, there exist real polynomials
$P_0, \dots, P_{p-1} \in \mathbb{R}[\mu]$ (depending on $p$ and $\sigma$, independent of $\mu$)
such that for all $\mu \in \mathbb{R}$,
$$\mathbb{E}[X^p] = \sum_{j=0}^{p-1} P_j(\mu)\,\varphi_j(-\mu, \sigma^2).$$ -/
theorem exists_poly_integral_pow_logitNormalMeasure {p : ℕ} (hp : 1 ≤ p) {σ : ℝ} (hσ : 0 < σ) :
    ∃ P : Fin p → Polynomial ℝ, ∀ μ : ℝ,
      ((∫ x : ℝ, x ^ p ∂TauCeti.Probability.logitNormalMeasure μ
          ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ) : ℂ) =
        ∑ j : Fin p, (((P j).eval μ : ℝ) : ℂ) *
          genLogisticNormalIntegral j ((-μ : ℝ) : ℂ) (σ ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 1, fun μ ↦ ?_⟩
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Polynomial.eval_one, Complex.ofReal_one, one_mul,
      genLogisticNormalIntegral_zero_eq, zero_add, pow_one]
    exact integral_id_logitNormalMeasure_ofReal μ hσ
  | succ k ih =>
    set n : ℕ := k + 1
    obtain ⟨P, hP⟩ := ih (Nat.succ_pos k)
    let A : Fin n → Polynomial ℝ := fun j ↦
      (1 + Polynomial.C (1 / ((n : ℝ) * σ ^ 2)) * Polynomial.X) * P j -
        Polynomial.C (1 / (n : ℝ)) * (P j).derivative
    let B : Fin n → Polynomial ℝ := fun j ↦
      Polynomial.C (1 / ((n : ℝ) * σ ^ 2)) * P j
    let Q1 : Fin (n + 1) → Polynomial ℝ := Fin.lastCases 0 A
    let Q2 : Fin (n + 1) → Polynomial ℝ := Fin.cases 0 B
    refine ⟨fun i ↦ Q1 i + Q2 i, fun μ ↦ ?_⟩
    have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hterm_deriv : ∀ j : Fin n,
        HasDerivAt
          (fun m : ℝ ↦ (((P j).eval m : ℝ) : ℂ) *
            genLogisticNormalIntegral j ((-m : ℝ) : ℂ) (σ ^ 2))
          ((((P j).derivative.eval μ : ℝ) : ℂ) *
              genLogisticNormalIntegral j ((-μ : ℝ) : ℂ) (σ ^ 2) +
            (((P j).eval μ : ℝ) : ℂ) *
              (-((μ : ℂ) / (σ : ℂ) ^ 2) *
                  genLogisticNormalIntegral j ((-μ : ℝ) : ℂ) (σ ^ 2) -
                (1 / (σ : ℂ) ^ 2) *
                  genLogisticNormalIntegral (j + 1) ((-μ : ℝ) : ℂ) (σ ^ 2))) μ := fun j ↦
      ((P j).hasDerivAt μ).ofReal_comp.mul
        (hasDerivAt_genLogisticNormalIntegral_neg_ofReal j μ hσ)
    have hsum_deriv := HasDerivAt.fun_sum (u := Finset.univ)
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦ hterm_deriv j)
    have hstep := integral_pow_succ_logitNormalMeasure_ofReal_of_hasDerivAt
      (p := n) (Nat.succ_pos k) μ hσ hP hsum_deriv
    rw [hstep]
    have hQ_split :
        (∑ i : Fin (n + 1), (((Q1 i + Q2 i).eval μ : ℝ) : ℂ) *
          genLogisticNormalIntegral i ((-μ : ℝ) : ℂ) (σ ^ 2)) =
        (∑ j : Fin n, (((A j).eval μ : ℝ) : ℂ) *
          genLogisticNormalIntegral j ((-μ : ℝ) : ℂ) (σ ^ 2)) +
        (∑ j : Fin n, (((B j).eval μ : ℝ) : ℂ) *
          genLogisticNormalIntegral (j + 1) ((-μ : ℝ) : ℂ) (σ ^ 2)) := by
      have hadd :
          (∑ i : Fin (n + 1), (((Q1 i + Q2 i).eval μ : ℝ) : ℂ) *
            genLogisticNormalIntegral i ((-μ : ℝ) : ℂ) (σ ^ 2)) =
          (∑ i : Fin (n + 1), (((Q1 i).eval μ : ℝ) : ℂ) *
            genLogisticNormalIntegral i ((-μ : ℝ) : ℂ) (σ ^ 2)) +
          (∑ i : Fin (n + 1), (((Q2 i).eval μ : ℝ) : ℂ) *
            genLogisticNormalIntegral i ((-μ : ℝ) : ℂ) (σ ^ 2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.eval_add, Complex.ofReal_add, add_mul]
      rw [hadd]
      congr 1
      · rw [Fin.sum_univ_castSucc]
        simp only [Q1, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_castSucc,
          Polynomial.eval_zero, Complex.ofReal_zero, zero_mul, add_zero]
      · rw [Fin.sum_univ_succ]
        simp only [Q2, Fin.cases_zero, Fin.cases_succ, Fin.val_succ,
          Polynomial.eval_zero, Complex.ofReal_zero, zero_mul, zero_add]
    rw [hQ_split, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [A, B, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_pow]
    exact poly_step_alg (pow_ne_zero 2 hσ0) hn0

end Papers.arxiv_2607_07889
