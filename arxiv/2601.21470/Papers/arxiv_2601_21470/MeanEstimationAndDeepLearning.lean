module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruicheng Ao, Hongyu Chen, Haoyang Liu,
   David Simchi-Levi, Will Wei Sun, "PPI-SVRG: Unifying Prediction-Powered Inference and
   Variance Reduction for Semi-Supervised Optimization", arXiv:2601.21470 (v1),
   https://arxiv.org/abs/2601.21470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21470.GeneralConvexity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Mean Estimation, Standard Errors, and Deep Learning Distillation Variants

Formalizes the mathematical estimators, standard-error variance decompositions, confidence
intervals, distillation auxiliary objective, ramp-up control-variate schedule, and
momentum/Adam variance-reduced updates from Section 6 and Appendix C of `arXiv:2601.21470v1`:

* Quadratic mean estimation objective $\ell_y(\theta) = \frac{1}{2}(\theta - y)^2$, closed-form
  naive estimator $\hat\theta_{\mathrm{naive}} = \bar{Y}_{\mathrm{lab}}$ as the unique global
  minimizer of the labeled empirical loss, and its standard error
  $\widehat{\mathrm{SE}}_{\mathrm{naive}} = \sqrt{\widehat{\mathrm{Var}}(Y^i) / n}$.
* Closed-form PPI mean estimator
  $\hat\theta_{\mathrm{PPI}} = \bar{Y}_{\mathrm{lab}} + \bar{F}_{\mathrm{all}} -
  \bar{F}_{\mathrm{lab}} = \bar{Y}_{\mathrm{lab}} + w(\bar{F}_{\mathrm{unlab}} -
  \bar{F}_{\mathrm{lab}})$ with unlabeled proportion $w = \frac{N}{N + n}$, proof that
  $\hat\theta_{\mathrm{PPI}}$ is the unique global minimizer of the PPI-augmented objective
  $L^{\mathrm{PPI}}(\theta)$, variance decomposition
  $\widehat{\mathrm{SE}}_{\mathrm{PPI}}^2 = \frac{\widehat{\mathrm{Var}}(Y^i - w F^i)}{n} +
  \frac{\widehat{\mathrm{Var}}(w F^j)}{N}$, deflated bootstrap standard error
  $\widehat{\mathrm{SE}}_{\mathrm{SVRG}} = 0.95 \sqrt{\frac{1}{B-1}\sum_{b=1}^B
  (\hat\theta^{*(b)} - \bar\theta^*)^2}$, and normal-approximation confidence intervals.
* Temperature-scaled softmax $F(x) = \mathrm{softmax}(z^{(T)}(x) / T_g) \in \Delta^C$,
  distillation soft cross-entropy auxiliary loss
  $g_\theta(x, F) = T_g^2 \left(-\sum_{c=1}^C F_c(x) \log \hat{p}_{\theta, c}(x)\right)$,
  ramp-up schedule $\lambda_u(t) = u_{\max} \min(1, p(t) / \mathrm{ramp\_u})$, scaled
  variance-reduced update direction
  $v_t = g_t^{\mathrm{sup}} - \alpha \lambda_u(t) \rho (g_t^{g, \mathrm{snap}} - \tilde\mu_s)$,
  and `PPI-SVRG-Momentum` / `PPI-SVRG-Adam` updates.

## Main declarations

* `Papers.arxiv_2601_21470.quadMeanLoss`, `Papers.arxiv_2601_21470.quadMeanGrad`,
  `Papers.arxiv_2601_21470.naiveMeanEst`, `Papers.arxiv_2601_21470.isMinOn_naiveMeanEst_iff`,
  `Papers.arxiv_2601_21470.naiveSeSq`, `Papers.arxiv_2601_21470.naiveSe`: quadratic mean
  estimation loss, unique naive estimator optimality, and standard error.
* `Papers.arxiv_2601_21470.ppiUnlabeledWeight`,
  `Papers.arxiv_2601_21470.ppiAllPredMean`,
  `Papers.arxiv_2601_21470.ppiMeanEst`,
  `Papers.arxiv_2601_21470.ppiMeanEstWeighted`,
  `Papers.arxiv_2601_21470.ppiMeanEst_eq_ppiMeanEstWeighted`,
  `Papers.arxiv_2601_21470.isMinOn_ppiObjective_quadMean_iff`,
  `Papers.arxiv_2601_21470.isMinOn_ppiObjective_quadMean_append_iff`,
  `Papers.arxiv_2601_21470.ppiSeSq`, `Papers.arxiv_2601_21470.ppiSe`: closed-form PPI mean
  estimator, equivalence of pooled and weighted forms, unique optimality for the PPI-augmented
  quadratic objective, and standard-error variance decomposition.
* `Papers.arxiv_2601_21470.ppiSvrgBootstrapVar`,
  `Papers.arxiv_2601_21470.ppiSvrgBootstrapSe`,
  `Papers.arxiv_2601_21470.normalCi`,
  `Papers.arxiv_2601_21470.normalCiWidth`: bootstrap standard error with $0.95$ deflation and
  confidence intervals.
* `Papers.arxiv_2601_21470.tempSoftmax`,
  `Papers.arxiv_2601_21470.distillSoftCrossEntropy`,
  `Papers.arxiv_2601_21470.rampUpCoeff`,
  `Papers.arxiv_2601_21470.ppiSvrgScaledDir`,
  `Papers.arxiv_2601_21470.ppiSvrgMomentumBuf`,
  `Papers.arxiv_2601_21470.ppiSvrgMomentumStep`,
  `Papers.arxiv_2601_21470.ppiSvrgAdamStep`: deep learning distillation auxiliary loss, ramp-up
  schedule, scaled variance-reduced update, and Momentum/Adam variants.

## Source correspondence

From `arXiv:2601.21470`, Section `\label{sec:experiments}` and Appendix
`\label{app:numerical}`:

* `\label{sec:exp-mean}`, `\label{app:se-ci}`:
  `Papers.arxiv_2601_21470.quadMeanLoss`,
  `Papers.arxiv_2601_21470.naiveMeanEst`,
  `Papers.arxiv_2601_21470.isMinOn_naiveMeanEst_iff`,
  `Papers.arxiv_2601_21470.ppiMeanEst`,
  `Papers.arxiv_2601_21470.ppiMeanEstWeighted`,
  `Papers.arxiv_2601_21470.ppiMeanEst_eq_ppiMeanEstWeighted`,
  `Papers.arxiv_2601_21470.isMinOn_ppiObjective_quadMean_iff`,
  `Papers.arxiv_2601_21470.isMinOn_ppiObjective_quadMean_append_iff`,
  `Papers.arxiv_2601_21470.ppiSeSq`,
  `Papers.arxiv_2601_21470.ppiSvrgBootstrapSe`,
  `Papers.arxiv_2601_21470.normalCi`.
* `\label{sec:exp-deep}`, `\label{eq:vr-update}`:
  `Papers.arxiv_2601_21470.tempSoftmax`,
  `Papers.arxiv_2601_21470.distillSoftCrossEntropy`,
  `Papers.arxiv_2601_21470.rampUpCoeff`,
  `Papers.arxiv_2601_21470.ppiSvrgScaledDir`,
  `Papers.arxiv_2601_21470.ppiSvrgMomentumStep`,
  `Papers.arxiv_2601_21470.ppiSvrgAdamStep`.
-/

public section

noncomputable section

open Finset Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2601_21470

/-! ### Quadratic mean estimation and the naive estimator (Section 6.1 & Appendix C.4.1) -/

section NaiveMeanEstimator

/-- Quadratic component loss $\ell_y(\theta) = \frac{1}{2}(\theta - y)^2$ for population mean
estimation $\theta_\star = \mathbb{E}[Y]$. -/
def quadMeanLoss (y θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (θ - y) ^ 2

/-- Defining formula for `quadMeanLoss`. -/
theorem quadMeanLoss_def (y θ : ℝ) :
    quadMeanLoss y θ = (1 / 2 : ℝ) * (θ - y) ^ 2 := by rfl

/-- Gradient $\nabla_\theta \ell_y(\theta) = \theta - y$ of the quadratic mean estimation loss. -/
def quadMeanGrad (y θ : ℝ) : ℝ :=
  θ - y

/-- Defining formula for `quadMeanGrad`. -/
theorem quadMeanGrad_def (y θ : ℝ) :
    quadMeanGrad y θ = θ - y := by rfl

/-- Fréchet derivative of `quadMeanLoss y` at `θ`. -/
theorem hasFDerivAt_quadMeanLoss (y θ : ℝ) :
    HasFDerivAt (quadMeanLoss y) (innerSL ℝ (quadMeanGrad y θ)) θ := by
  have h1 : HasFDerivAt (fun t : ℝ ↦ t - y) (ContinuousLinearMap.id ℝ ℝ) θ :=
    (hasFDerivAt_id θ).sub_const y
  have h2 := (h1.fun_mul h1).const_mul (1 / 2 : ℝ)
  have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * ((t - y) * (t - y))) = quadMeanLoss y := by
    ext t
    dsimp [quadMeanLoss]
    ring
  have hlin : (1 / 2 : ℝ) • ((θ - y) • ContinuousLinearMap.id ℝ ℝ +
      (θ - y) • ContinuousLinearMap.id ℝ ℝ) = innerSL ℝ (quadMeanGrad y θ) := by
    ext
    simp [quadMeanGrad, innerSL_apply_apply]
    ring
  rw [hfun, hlin] at h2
  exact h2

/-- `quadMeanLoss y` is $1$-strongly convex on `ℝ`. -/
theorem strongConvexOn_quadMeanLoss (y : ℝ) :
    StrongConvexOn univ (1 : ℝ) (quadMeanLoss y) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  simp only [quadMeanLoss, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  linarith

/-- `quadMeanLoss y` is convex on `ℝ`. -/
theorem convexOn_quadMeanLoss (y : ℝ) :
    ConvexOn ℝ univ (quadMeanLoss y) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  have hsc := (strongConvexOn_quadMeanLoss y).2 (mem_univ x) (mem_univ z) ha hb hab
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul] at hsc ⊢
  have hnonneg : 0 ≤ a * b * (1 / 2 * (x - z) ^ 2) := by positivity
  linarith

/-- `quadMeanLoss y` is $1$-smooth with gradient `quadMeanGrad y`. -/
theorem hasLipschitzGrad_quadMeanLoss (y : ℝ) :
    TauCeti.HasLipschitzGrad (1 : ℝ) (quadMeanLoss y) (quadMeanGrad y) := by
  refine ⟨zero_le_one, fun θ ↦ hasFDerivAt_quadMeanLoss y θ, fun x z ↦ ?_⟩
  simp only [quadMeanGrad, sub_sub_sub_cancel_right, one_mul, le_refl]

/-- Naive mean estimator $\hat\theta_{\mathrm{naive}} = \bar{Y}_{\mathrm{lab}} =
\frac{1}{n}\sum_{i=1}^n Y^i$ using only labeled data (Appendix C.4.1). -/
def naiveMeanEst (n : ℕ) (Y : Fin n → ℝ) : ℝ :=
  empScalarMean Y

/-- Defining formula for `naiveMeanEst`. -/
theorem naiveMeanEst_def (n : ℕ) (Y : Fin n → ℝ) :
    naiveMeanEst n Y = empScalarMean Y := by rfl

/-- The empirical gradient of the quadratic mean loss on sample `Y` equals
$\theta - \hat\theta_{\mathrm{naive}}$. -/
theorem empiricalGrad_quadMeanGrad_eq {n : ℕ} (hn : 0 < n) (Y : Fin n → ℝ) (θ : ℝ) :
    empiricalGrad n (fun i ↦ quadMeanGrad (Y i)) θ = θ - naiveMeanEst n Y := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [empiricalGrad_def, quadMeanGrad, naiveMeanEst, empScalarMean_def, smul_eq_mul,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
    ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

/-- The empirical gradient vanishes if and only if $\theta = \hat\theta_{\mathrm{naive}}$. -/
theorem empiricalGrad_quadMeanGrad_eq_zero_iff {n : ℕ} (hn : 0 < n) (Y : Fin n → ℝ) (θ : ℝ) :
    empiricalGrad n (fun i ↦ quadMeanGrad (Y i)) θ = 0 ↔ θ = naiveMeanEst n Y := by
  rw [empiricalGrad_quadMeanGrad_eq hn, sub_eq_zero]

/-- Bias-variance quadratic decomposition of the empirical mean-estimation objective around
$\hat\theta_{\mathrm{naive}}$:
$L^n(\theta) = \frac{1}{2}\widehat{\mathrm{Var}}(Y) +
\frac{1}{2}(\theta - \hat\theta_{\mathrm{naive}})^2$. -/
theorem empiricalLoss_quadMeanLoss_eq {n : ℕ} (hn : 0 < n) (Y : Fin n → ℝ) (θ : ℝ) :
    empiricalLoss n (fun i ↦ quadMeanLoss (Y i)) θ =
      (1 / 2 : ℝ) * empVar Y + (1 / 2 : ℝ) * (θ - naiveMeanEst n Y) ^ 2 := by
  have h1 : empiricalLoss n (fun i ↦ quadMeanLoss (Y i)) θ =
      (1 / 2 : ℝ) * empSecondMoment (E := ℝ) (fun i ↦ Y i - θ) := by
    simp only [empiricalLoss_def, quadMeanLoss, empSecondMoment_def, Real.norm_eq_abs, sq_abs]
    rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  have hvar := empSecondMoment_sub_const_eq hn Y θ
  have hmeanY : empMean Y = naiveMeanEst n Y := empMean_eq_empScalarMean Y
  rw [h1, hvar, hmeanY]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- The naive estimator $\hat\theta_{\mathrm{naive}} = \bar{Y}_{\mathrm{lab}}$ is a global
minimizer of the labeled empirical quadratic loss. -/
theorem isMinOn_naiveMeanEst {n : ℕ} (hn : 0 < n) (Y : Fin n → ℝ) :
    IsMinOn (empiricalLoss n (fun i ↦ quadMeanLoss (Y i))) univ (naiveMeanEst n Y) := by
  intro θ _
  change empiricalLoss n (fun i ↦ quadMeanLoss (Y i)) (naiveMeanEst n Y) ≤
    empiricalLoss n (fun i ↦ quadMeanLoss (Y i)) θ
  rw [empiricalLoss_quadMeanLoss_eq hn Y (naiveMeanEst n Y),
    empiricalLoss_quadMeanLoss_eq hn Y θ]
  nlinarith [sq_nonneg (θ - naiveMeanEst n Y)]

/-- Uniqueness characterization: $\theta$ is a global minimizer of the labeled empirical quadratic
loss if and only if $\theta = \hat\theta_{\mathrm{naive}}$. -/
theorem isMinOn_naiveMeanEst_iff {n : ℕ} (hn : 0 < n) (Y : Fin n → ℝ) (θ : ℝ) :
    IsMinOn (empiricalLoss n (fun i ↦ quadMeanLoss (Y i))) univ θ ↔ θ = naiveMeanEst n Y := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ isMinOn_naiveMeanEst hn Y⟩
  have hle : empiricalLoss n (fun i ↦ quadMeanLoss (Y i)) θ ≤
      empiricalLoss n (fun i ↦ quadMeanLoss (Y i)) (naiveMeanEst n Y) :=
    hmin (mem_univ _)
  rw [empiricalLoss_quadMeanLoss_eq hn Y θ,
    empiricalLoss_quadMeanLoss_eq hn Y (naiveMeanEst n Y)] at hle
  have hsq : (θ - naiveMeanEst n Y) ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))

/-- Squared standard error $\widehat{\mathrm{SE}}_{\mathrm{naive}}^2 =
\widehat{\mathrm{Var}}(Y^i) / n$ of the naive mean estimator (Appendix C.4.1). -/
def naiveSeSq (n : ℕ) (Y : Fin n → ℝ) : ℝ :=
  empVar Y / (n : ℝ)

/-- Defining formula for `naiveSeSq`. -/
theorem naiveSeSq_def (n : ℕ) (Y : Fin n → ℝ) :
    naiveSeSq n Y = empVar Y / (n : ℝ) := by rfl

/-- `naiveSeSq` is nonnegative. -/
theorem naiveSeSq_nonneg (n : ℕ) (Y : Fin n → ℝ) :
    0 ≤ naiveSeSq n Y :=
  div_nonneg (empVar_nonneg Y) (Nat.cast_nonneg n)

/-- Standard error $\widehat{\mathrm{SE}}_{\mathrm{naive}} =
\sqrt{\widehat{\mathrm{Var}}(Y^i) / n}$ of the naive mean estimator (Appendix C.4.1). -/
def naiveSe (n : ℕ) (Y : Fin n → ℝ) : ℝ :=
  Real.sqrt (naiveSeSq n Y)

/-- Defining formula for `naiveSe`. -/
theorem naiveSe_def (n : ℕ) (Y : Fin n → ℝ) :
    naiveSe n Y = Real.sqrt (naiveSeSq n Y) := by rfl

/-- Squaring `naiveSe` recovers `naiveSeSq`. -/
@[simp, grind =]
theorem naiveSe_sq (n : ℕ) (Y : Fin n → ℝ) :
    naiveSe n Y ^ 2 = naiveSeSq n Y :=
  Real.sq_sqrt (naiveSeSq_nonneg n Y)

end NaiveMeanEstimator

/-! ### Closed-form PPI mean estimator and SE variance decomposition (Appendix C.4.2) -/

section PpiMeanEstimator

/-- Unlabeled sample proportion $w = \frac{N}{N + n}$ (denoted $w$ in Appendix C.4.2 and $\rho$ in
Appendix C.2.4 `\label{eq:vr-update}`). -/
def ppiUnlabeledWeight (n N : ℕ) : ℝ :=
  (N : ℝ) / ((N : ℝ) + (n : ℝ))

/-- Defining formula for `ppiUnlabeledWeight`. -/
theorem ppiUnlabeledWeight_def (n N : ℕ) :
    ppiUnlabeledWeight n N = (N : ℝ) / ((N : ℝ) + (n : ℝ)) := by rfl

/-- The unlabeled sample proportion $w = \frac{N}{N + n}$ is nonnegative. -/
theorem ppiUnlabeledWeight_nonneg (n N : ℕ) :
    0 ≤ ppiUnlabeledWeight n N := by
  rw [ppiUnlabeledWeight]
  positivity

/-- The unlabeled sample proportion satisfies $w \le 1$ whenever $0 < N + n$. -/
theorem ppiUnlabeledWeight_le_one {n N : ℕ} (h : 0 < N + n) :
    ppiUnlabeledWeight n N ≤ 1 := by
  have hpos : (0 : ℝ) < (N : ℝ) + (n : ℝ) := by exact_mod_cast h
  rw [ppiUnlabeledWeight, div_le_one hpos]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- When $N = 0$ and $n > 0$ (no unlabeled data), $w = 0$. -/
theorem ppiUnlabeledWeight_zero_right {n : ℕ} (hn : 0 < n) :
    ppiUnlabeledWeight n 0 = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [ppiUnlabeledWeight, Nat.cast_zero, zero_add]
  exact (div_eq_iff hn0).2 (by simp)

/-- Complementary labeled proportion $1 - w = \frac{n}{N + n}$ when $N + n > 0$. -/
theorem one_sub_ppiUnlabeledWeight {n N : ℕ} (h : 0 < N + n) :
    1 - ppiUnlabeledWeight n N = (n : ℝ) / ((N : ℝ) + (n : ℝ)) := by
  have hpos : (0 : ℝ) < (N : ℝ) + (n : ℝ) := by exact_mod_cast h
  rw [ppiUnlabeledWeight, one_sub_div hpos.ne', add_sub_cancel_left]

/-- Pooled prediction mean
$\bar{F}_{\mathrm{all}} = \frac{1}{N + n}\left(\sum_{i=1}^n F_{\mathrm{lab}}^i +
\sum_{j=1}^N F_{\mathrm{unlab}}^j\right)$ across all $N + n$ samples (Appendix C.4.2). -/
def ppiAllPredMean (n N : ℕ) (FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) : ℝ :=
  (((N : ℝ) + (n : ℝ)))⁻¹ * (∑ i : Fin n, FLab i + ∑ j : Fin N, FUnlab j)

/-- Defining formula for `ppiAllPredMean`. -/
theorem ppiAllPredMean_def (n N : ℕ) (FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) :
    ppiAllPredMean n N FLab FUnlab =
      (((N : ℝ) + (n : ℝ)))⁻¹ * (∑ i : Fin n, FLab i + ∑ j : Fin N, FUnlab j) := by rfl

/-- Exact equality between `ppiAllPredMean` and `empScalarMean` of the concatenated pooled
prediction vector `Fin.append FUnlab FLab : Fin (N + n) → ℝ`. -/
theorem ppiAllPredMean_eq_empScalarMean_append (n N : ℕ) (FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) :
    ppiAllPredMean n N FLab FUnlab = empScalarMean (Fin.append FUnlab FLab) := by
  rw [ppiAllPredMean_def, empScalarMean_def, Nat.cast_add, Fin.sum_univ_add]
  simp [add_comm]

/-- Convex-combination identity $\bar{F}_{\mathrm{all}} = (1 - w)\bar{F}_{\mathrm{lab}} +
w \bar{F}_{\mathrm{unlab}}$ for the pooled prediction mean. -/
theorem ppiAllPredMean_eq_weighted {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) :
    ppiAllPredMean n N FLab FUnlab =
      (1 - ppiUnlabeledWeight n N) * empScalarMean FLab +
        ppiUnlabeledWeight n N * empScalarMean FUnlab := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [one_sub_ppiUnlabeledWeight (Nat.add_pos_left hN n), ppiUnlabeledWeight, ppiAllPredMean,
    empScalarMean_def, empScalarMean_def]
  have h1 : (n : ℝ) / ((N : ℝ) + (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, FLab i) =
      (((N : ℝ) + (n : ℝ)))⁻¹ * ∑ i : Fin n, FLab i := by
    rw [div_eq_mul_inv, mul_comm (n : ℝ), mul_assoc, mul_inv_cancel_left₀ hn0]
  have h2 : (N : ℝ) / ((N : ℝ) + (n : ℝ)) * ((N : ℝ)⁻¹ * ∑ j : Fin N, FUnlab j) =
      (((N : ℝ) + (n : ℝ)))⁻¹ * ∑ j : Fin N, FUnlab j := by
    rw [div_eq_mul_inv, mul_comm (N : ℝ), mul_assoc, mul_inv_cancel_left₀ hN0]
  rw [h1, h2, ← mul_add]

/-- Rectifier identity $\bar{F}_{\mathrm{all}} - \bar{F}_{\mathrm{lab}} =
w (\bar{F}_{\mathrm{unlab}} - \bar{F}_{\mathrm{lab}})$ (Appendix C.4.2). -/
theorem ppiAllPredMean_sub_empScalarMean_eq {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) :
    ppiAllPredMean n N FLab FUnlab - empScalarMean FLab =
      ppiUnlabeledWeight n N * (empScalarMean FUnlab - empScalarMean FLab) := by
  rw [ppiAllPredMean_eq_weighted hn hN]
  ring

/-- Closed-form PPI mean estimator
$\hat\theta_{\mathrm{PPI}} = \bar{Y}_{\mathrm{lab}} + \bar{F}_{\mathrm{all}} -
\bar{F}_{\mathrm{lab}}$ (Appendix C.4.2 equation (208)). -/
def ppiMeanEst (n N : ℕ) (Y FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) : ℝ :=
  empScalarMean Y + ppiAllPredMean n N FLab FUnlab - empScalarMean FLab

/-- Defining formula for `ppiMeanEst`. -/
theorem ppiMeanEst_def (n N : ℕ) (Y FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) :
    ppiMeanEst n N Y FLab FUnlab =
      empScalarMean Y + ppiAllPredMean n N FLab FUnlab - empScalarMean FLab := by rfl

/-- Weighted closed-form PPI mean estimator
$\hat\theta_{\mathrm{PPI}} = \bar{Y}_{\mathrm{lab}} +
w(\bar{F}_{\mathrm{unlab}} - \bar{F}_{\mathrm{lab}})$ with $w = \frac{N}{N + n}$
(Appendix C.4.2 line 212). -/
def ppiMeanEstWeighted (n N : ℕ) (Y FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) : ℝ :=
  empScalarMean Y + ppiUnlabeledWeight n N * (empScalarMean FUnlab - empScalarMean FLab)

/-- Defining formula for `ppiMeanEstWeighted`. -/
theorem ppiMeanEstWeighted_def (n N : ℕ) (Y FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) :
    ppiMeanEstWeighted n N Y FLab FUnlab =
      empScalarMean Y + ppiUnlabeledWeight n N * (empScalarMean FUnlab - empScalarMean FLab) := by
  rfl

/-- Exact algebraic equivalence of the two closed-form expressions for the PPI mean estimator
(Appendix C.4.2 lines 208–212):
$\bar{Y}_{\mathrm{lab}} + \bar{F}_{\mathrm{all}} - \bar{F}_{\mathrm{lab}} =
\bar{Y}_{\mathrm{lab}} + w(\bar{F}_{\mathrm{unlab}} - \bar{F}_{\mathrm{lab}})$. -/
theorem ppiMeanEst_eq_ppiMeanEstWeighted {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (Y FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) :
    ppiMeanEst n N Y FLab FUnlab = ppiMeanEstWeighted n N Y FLab FUnlab := by
  rw [ppiMeanEst, ppiMeanEstWeighted, add_sub_assoc,
    ppiAllPredMean_sub_empScalarMean_eq hn hN]

/-- When predictions on the labeled and unlabeled sets have equal means
($\bar{F}_{\mathrm{unlab}} = \bar{F}_{\mathrm{lab}}$), the PPI mean estimator coincides with the
naive estimator $\bar{Y}_{\mathrm{lab}}$. -/
theorem ppiMeanEstWeighted_eq_naiveMeanEst_of_eq (n N : ℕ) (Y FLab : Fin n → ℝ)
    (FUnlab : Fin N → ℝ) (hF : empScalarMean FUnlab = empScalarMean FLab) :
    ppiMeanEstWeighted n N Y FLab FUnlab = naiveMeanEst n Y := by
  rw [ppiMeanEstWeighted, naiveMeanEst, hF, sub_self, mul_zero, add_zero]

/-- For the PPI-augmented quadratic objective $L^{\mathrm{PPI}}(\theta)$ with pooled predictions
`FAll : Fin (N + n) → ℝ` and labeled
predictions `FLab : Fin n → ℝ`, the PPI gradient equals
$\theta - (\bar{Y}_{\mathrm{lab}} + \bar{F}_{\mathrm{all}} - \bar{F}_{\mathrm{lab}})$. -/
theorem ppiGrad_quadMeanGrad_eq {n N : ℕ} (hn : 0 < n) (hNn : 0 < N + n)
    (Y FLab : Fin n → ℝ) (FAll : Fin (N + n) → ℝ) (θ : ℝ) :
    ppiGrad n N (fun i ↦ quadMeanGrad (Y i)) (fun j ↦ quadMeanGrad (FAll j))
        (fun i ↦ quadMeanGrad (FLab i)) θ =
      θ - (empScalarMean Y + empScalarMean FAll - empScalarMean FLab) := by
  rw [ppiGrad_def, empiricalGrad_quadMeanGrad_eq hn Y, empiricalGrad_quadMeanGrad_eq hNn FAll,
    empiricalGrad_quadMeanGrad_eq hn FLab]
  simp only [naiveMeanEst]
  ring

/-- The PPI-augmented quadratic gradient vanishes if and only if
$\theta = \bar{Y}_{\mathrm{lab}} + \bar{F}_{\mathrm{all}} - \bar{F}_{\mathrm{lab}}$. -/
theorem ppiGrad_quadMeanGrad_eq_zero_iff {n N : ℕ} (hn : 0 < n) (hNn : 0 < N + n)
    (Y FLab : Fin n → ℝ) (FAll : Fin (N + n) → ℝ) (θ : ℝ) :
    ppiGrad n N (fun i ↦ quadMeanGrad (Y i)) (fun j ↦ quadMeanGrad (FAll j))
        (fun i ↦ quadMeanGrad (FLab i)) θ = 0 ↔
      θ = empScalarMean Y + empScalarMean FAll - empScalarMean FLab := by
  rw [ppiGrad_quadMeanGrad_eq hn hNn, sub_eq_zero]

/-- Exact quadratic expansion of the PPI-augmented objective $L^{\mathrm{PPI}}(\theta)$ around
the closed-form PPI estimator
$\hat\theta_{\mathrm{PPI}} = \bar{Y}_{\mathrm{lab}} + \bar{F}_{\mathrm{all}} -
\bar{F}_{\mathrm{lab}}$:
$L^{\mathrm{PPI}}(\theta) = L^{\mathrm{PPI}}(\hat\theta_{\mathrm{PPI}}) +
\frac{1}{2}(\theta - \hat\theta_{\mathrm{PPI}})^2$. -/
theorem ppiObjective_quadMeanLoss_eq {n N : ℕ} (hn : 0 < n) (hNn : 0 < N + n)
    (Y FLab : Fin n → ℝ) (FAll : Fin (N + n) → ℝ) (θ : ℝ) :
    let θPPI := empScalarMean Y + empScalarMean FAll - empScalarMean FLab
    ppiObjective n N (fun i ↦ quadMeanLoss (Y i)) (fun j ↦ quadMeanLoss (FAll j))
        (fun i ↦ quadMeanLoss (FLab i)) θ =
      ppiObjective n N (fun i ↦ quadMeanLoss (Y i)) (fun j ↦ quadMeanLoss (FAll j))
          (fun i ↦ quadMeanLoss (FLab i)) θPPI +
        (1 / 2 : ℝ) * (θ - θPPI) ^ 2 := by
  intro θPPI
  simp only [ppiObjective_def, empiricalLoss_quadMeanLoss_eq hn Y,
    empiricalLoss_quadMeanLoss_eq hNn FAll, empiricalLoss_quadMeanLoss_eq hn FLab, naiveMeanEst,
    θPPI]
  ring

/-- The closed-form PPI estimator
$\hat\theta_{\mathrm{PPI}} = \bar{Y}_{\mathrm{lab}} + \bar{F}_{\mathrm{all}} -
\bar{F}_{\mathrm{lab}}$ is a global minimizer of the PPI-augmented quadratic objective
$L^{\mathrm{PPI}}(\theta)$. -/
theorem isMinOn_ppiObjective_quadMean {n N : ℕ} (hn : 0 < n) (hNn : 0 < N + n)
    (Y FLab : Fin n → ℝ) (FAll : Fin (N + n) → ℝ) :
    let θPPI := empScalarMean Y + empScalarMean FAll - empScalarMean FLab
    IsMinOn (ppiObjective n N (fun i ↦ quadMeanLoss (Y i)) (fun j ↦ quadMeanLoss (FAll j))
      (fun i ↦ quadMeanLoss (FLab i))) univ θPPI := by
  intro θPPI θ _
  change ppiObjective n N (fun i ↦ quadMeanLoss (Y i)) (fun j ↦ quadMeanLoss (FAll j))
      (fun i ↦ quadMeanLoss (FLab i)) θPPI ≤
    ppiObjective n N (fun i ↦ quadMeanLoss (Y i)) (fun j ↦ quadMeanLoss (FAll j))
      (fun i ↦ quadMeanLoss (FLab i)) θ
  rw [ppiObjective_quadMeanLoss_eq hn hNn Y FLab FAll θ]
  nlinarith [sq_nonneg (θ - θPPI)]

/-- Uniqueness characterization: $\theta$ is a global minimizer of the PPI-augmented quadratic
objective $L^{\mathrm{PPI}}(\theta)$ if and only if
$\theta = \bar{Y}_{\mathrm{lab}} + \bar{F}_{\mathrm{all}} - \bar{F}_{\mathrm{lab}}$. -/
theorem isMinOn_ppiObjective_quadMean_iff {n N : ℕ} (hn : 0 < n) (hNn : 0 < N + n)
    (Y FLab : Fin n → ℝ) (FAll : Fin (N + n) → ℝ) (θ : ℝ) :
    IsMinOn (ppiObjective n N (fun i ↦ quadMeanLoss (Y i)) (fun j ↦ quadMeanLoss (FAll j))
      (fun i ↦ quadMeanLoss (FLab i))) univ θ ↔
      θ = empScalarMean Y + empScalarMean FAll - empScalarMean FLab := by
  let θPPI := empScalarMean Y + empScalarMean FAll - empScalarMean FLab
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ isMinOn_ppiObjective_quadMean hn hNn Y FLab FAll⟩
  have hle : ppiObjective n N (fun i ↦ quadMeanLoss (Y i)) (fun j ↦ quadMeanLoss (FAll j))
        (fun i ↦ quadMeanLoss (FLab i)) θ ≤
      ppiObjective n N (fun i ↦ quadMeanLoss (Y i)) (fun j ↦ quadMeanLoss (FAll j))
        (fun i ↦ quadMeanLoss (FLab i)) θPPI := hmin (mem_univ _)
  rw [ppiObjective_quadMeanLoss_eq hn hNn Y FLab FAll θ] at hle
  have hsq : (θ - θPPI) ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))

/-- Direct optimality bridge on concatenated pooled predictions `Fin.append FUnlab FLab`:
$\theta$ globally minimizes the PPI-augmented quadratic objective if and only if
$\theta = \hat\theta_{\mathrm{PPI}} = \mathrm{ppiMeanEst}\,n\,N\,Y\,F_{\mathrm{lab}}\,
F_{\mathrm{unlab}}$. -/
theorem isMinOn_ppiObjective_quadMean_append_iff {n N : ℕ} (hn : 0 < n)
    (Y FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) (θ : ℝ) :
    IsMinOn (ppiObjective n N (fun i ↦ quadMeanLoss (Y i))
        (fun j ↦ quadMeanLoss (Fin.append FUnlab FLab j))
        (fun i ↦ quadMeanLoss (FLab i))) univ θ ↔
      θ = ppiMeanEst n N Y FLab FUnlab := by
  rw [isMinOn_ppiObjective_quadMean_iff hn (Nat.add_pos_right N hn), ppiMeanEst_def,
    ppiAllPredMean_eq_empScalarMean_append]

/-- Squared standard error of the PPI estimator via variance decomposition under independent
labeled and unlabeled sampling (Appendix C.4.2 equation (216)):
$\widehat{\mathrm{SE}}_{\mathrm{PPI}}^2 =
\frac{\widehat{\mathrm{Var}}(Y^i - w F^i)}{n} + \frac{\widehat{\mathrm{Var}}(w F^j)}{N}$. -/
def ppiSeSq (n N : ℕ) (Y FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) : ℝ :=
  empVar (fun i ↦ Y i - ppiUnlabeledWeight n N * FLab i) / (n : ℝ) +
    empVar (fun j ↦ ppiUnlabeledWeight n N * FUnlab j) / (N : ℝ)

/-- Defining formula for `ppiSeSq`. -/
theorem ppiSeSq_def (n N : ℕ) (Y FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) :
    ppiSeSq n N Y FLab FUnlab =
      empVar (fun i ↦ Y i - ppiUnlabeledWeight n N * FLab i) / (n : ℝ) +
        empVar (fun j ↦ ppiUnlabeledWeight n N * FUnlab j) / (N : ℝ) := by rfl

/-- `ppiSeSq` is nonnegative. -/
theorem ppiSeSq_nonneg (n N : ℕ) (Y FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) :
    0 ≤ ppiSeSq n N Y FLab FUnlab :=
  add_nonneg (div_nonneg (empVar_nonneg _) (Nat.cast_nonneg n))
    (div_nonneg (empVar_nonneg _) (Nat.cast_nonneg N))

/-- Standard error $\widehat{\mathrm{SE}}_{\mathrm{PPI}} =
\sqrt{\widehat{\mathrm{SE}}_{\mathrm{PPI}}^2}$ of the PPI mean estimator (Appendix C.4.2). -/
def ppiSe (n N : ℕ) (Y FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) : ℝ :=
  Real.sqrt (ppiSeSq n N Y FLab FUnlab)

/-- Defining formula for `ppiSe`. -/
theorem ppiSe_def (n N : ℕ) (Y FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) :
    ppiSe n N Y FLab FUnlab = Real.sqrt (ppiSeSq n N Y FLab FUnlab) := by rfl

/-- Squaring `ppiSe` recovers `ppiSeSq`. -/
@[simp, grind =]
theorem ppiSe_sq (n N : ℕ) (Y FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) :
    ppiSe n N Y FLab FUnlab ^ 2 = ppiSeSq n N Y FLab FUnlab :=
  Real.sq_sqrt (ppiSeSq_nonneg n N Y FLab FUnlab)

/-- Factoring $w^2$ out of the unlabeled variance term in $\widehat{\mathrm{SE}}_{\mathrm{PPI}}^2$:
$\widehat{\mathrm{SE}}_{\mathrm{PPI}}^2 =
\frac{\widehat{\mathrm{Var}}(Y^i - w F^i)}{n} + w^2 \frac{\widehat{\mathrm{Var}}(F^j)}{N}$. -/
theorem ppiSeSq_eq_add_weight_sq_mul (n N : ℕ) (Y FLab : Fin n → ℝ) (FUnlab : Fin N → ℝ) :
    ppiSeSq n N Y FLab FUnlab =
      empVar (fun i ↦ Y i - ppiUnlabeledWeight n N * FLab i) / (n : ℝ) +
        ppiUnlabeledWeight n N ^ 2 * (empVar FUnlab / (N : ℝ)) := by
  let w := ppiUnlabeledWeight n N
  have hvar_scale : empVar (fun j ↦ w * FUnlab j) = w ^ 2 * empVar FUnlab := by
    have hmean : empMean (fun j ↦ w * FUnlab j) = w * empMean FUnlab := by
      simp only [empMean_def, smul_eq_mul, ← mul_sum]
      ring
    simp only [empVar_def, hmean, Real.norm_eq_abs, sq_abs]
    rw [← mul_assoc, mul_comm (w ^ 2), mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  rw [ppiSeSq, hvar_scale, mul_div_assoc]

end PpiMeanEstimator

/-! ### Deflated bootstrap standard error and confidence intervals (Appendix C.1.4 & C.4.3) -/

section BootstrapAndConfidenceIntervals

/-- Unbiased bootstrap sample variance
$\frac{1}{B - 1}\sum_{b=1}^B (\hat\theta^{*(b)} - \bar\theta^*)^2$ over $B$ bootstrap replicates
(Appendix C.4.3 equation (224)). -/
def ppiSvrgBootstrapVar (B : ℕ) (θBoot : Fin B → ℝ) : ℝ :=
  ((B : ℝ) - 1)⁻¹ * ∑ b : Fin B, (θBoot b - empScalarMean θBoot) ^ 2

/-- Defining formula for `ppiSvrgBootstrapVar`. -/
theorem ppiSvrgBootstrapVar_def (B : ℕ) (θBoot : Fin B → ℝ) :
    ppiSvrgBootstrapVar B θBoot =
      ((B : ℝ) - 1)⁻¹ * ∑ b : Fin B, (θBoot b - empScalarMean θBoot) ^ 2 := by rfl

/-- Exact relation between the $(B - 1)$-normalized bootstrap sample variance and the
$B$-normalized empirical variance: $(B - 1) \cdot \mathrm{ppiSvrgBootstrapVar} =
B \cdot \widehat{\mathrm{Var}}(\hat\theta^*)$ for $B \ge 2$. -/
theorem mul_ppiSvrgBootstrapVar_eq_mul_empVar {B : ℕ} (hB : 2 ≤ B) (θBoot : Fin B → ℝ) :
    ((B : ℝ) - 1) * ppiSvrgBootstrapVar B θBoot = (B : ℝ) * empVar θBoot := by
  have hB_pos : (0 : ℝ) < B := by positivity
  have hB1_pos : (0 : ℝ) < (B : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  rw [ppiSvrgBootstrapVar, ← mul_assoc, mul_inv_cancel₀ hB1_pos.ne', one_mul, empVar_def,
    ← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [empMean_eq_empScalarMean, Real.norm_eq_abs, sq_abs]

/-- `ppiSvrgBootstrapVar` is nonnegative for $B \ge 2$. -/
theorem ppiSvrgBootstrapVar_nonneg {B : ℕ} (hB : 2 ≤ B) (θBoot : Fin B → ℝ) :
    0 ≤ ppiSvrgBootstrapVar B θBoot := by
  have hB1 : (0 : ℝ) ≤ (B : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  exact mul_nonneg (inv_nonneg.2 hB1) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Deflated bootstrap standard error for PPI-SVRG (Appendix C.4.3 equation (224)):
$\widehat{\mathrm{SE}}_{\mathrm{SVRG}} =
0.95 \times \sqrt{\frac{1}{B - 1}\sum_{b=1}^B (\hat\theta^{*(b)} - \bar\theta^*)^2}$. -/
def ppiSvrgBootstrapSe (B : ℕ) (θBoot : Fin B → ℝ) : ℝ :=
  (95 / 100 : ℝ) * Real.sqrt (ppiSvrgBootstrapVar B θBoot)

/-- Defining formula for `ppiSvrgBootstrapSe`. -/
theorem ppiSvrgBootstrapSe_def (B : ℕ) (θBoot : Fin B → ℝ) :
    ppiSvrgBootstrapSe B θBoot =
      (95 / 100 : ℝ) * Real.sqrt (ppiSvrgBootstrapVar B θBoot) := by rfl

/-- `ppiSvrgBootstrapSe` is nonnegative. -/
theorem ppiSvrgBootstrapSe_nonneg (B : ℕ) (θBoot : Fin B → ℝ) :
    0 ≤ ppiSvrgBootstrapSe B θBoot :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

/-- Normal-approximation confidence interval
$\mathrm{CI} = [\hat\theta - z \cdot \widehat{\mathrm{SE}},
\hat\theta + z \cdot \widehat{\mathrm{SE}}]$ (Appendix C.1.4 & C.4.2). -/
def normalCi (θHat z se : ℝ) : Set ℝ :=
  Icc (θHat - z * se) (θHat + z * se)

/-- Defining formula for `normalCi`. -/
theorem normalCi_def (θHat z se : ℝ) :
    normalCi θHat z se = Icc (θHat - z * se) (θHat + z * se) := by rfl

/-- Confidence interval width $2 z \cdot \widehat{\mathrm{SE}}$ (Appendix C.1.4 line 54). -/
def normalCiWidth (z se : ℝ) : ℝ :=
  2 * z * se

/-- Defining formula for `normalCiWidth`. -/
theorem normalCiWidth_def (z se : ℝ) :
    normalCiWidth z se = 2 * z * se := by rfl

/-- The difference between the upper and lower endpoints of `normalCi θHat z se` equals
`normalCiWidth z se`. -/
theorem normalCi_upper_sub_lower (θHat z se : ℝ) :
    (θHat + z * se) - (θHat - z * se) = normalCiWidth z se := by
  rw [normalCiWidth]
  ring

/-- Coverage characterization: the true parameter $\theta_\star$ lies in
$\mathrm{CI}(\hat\theta, z, \widehat{\mathrm{SE}})$ if and only if
$|\hat\theta - \theta_\star| \le z \cdot \widehat{\mathrm{SE}}$. -/
theorem mem_normalCi_iff_abs_sub_le (θStar θHat z se : ℝ) :
    θStar ∈ normalCi θHat z se ↔ |θHat - θStar| ≤ z * se := by
  rw [normalCi, Set.mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith

end BootstrapAndConfidenceIntervals

/-! ### Temperature-scaled softmax, distillation soft cross-entropy, ramp-up, and optimizers -/

section DeepLearningSetup

/-- Temperature-scaled softmax prediction
$F_c(x) = \mathrm{softmax}(z(x) / T_g)_c =
\frac{\exp(z_c / T_g)}{\sum_{k=1}^C \exp(z_k / T_g)}$
over $C$ classes with temperature parameter $T_g$ (Appendix C.2.2). -/
def tempSoftmax (C : ℕ) (Tg : ℝ) (z : Fin C → ℝ) (c : Fin C) : ℝ :=
  Real.exp (z c / Tg) / ∑ k : Fin C, Real.exp (z k / Tg)

/-- Defining formula for `tempSoftmax`. -/
theorem tempSoftmax_def (C : ℕ) (Tg : ℝ) (z : Fin C → ℝ) (c : Fin C) :
    tempSoftmax C Tg z c = Real.exp (z c / Tg) / ∑ k : Fin C, Real.exp (z k / Tg) := by rfl

/-- Every coordinate of `tempSoftmax` is strictly positive. -/
theorem tempSoftmax_pos (C : ℕ) (Tg : ℝ) (z : Fin C → ℝ) (c : Fin C) :
    0 < tempSoftmax C Tg z c := by
  have hdenom : 0 < ∑ k : Fin C, Real.exp (z k / Tg) :=
    sum_pos (fun k _ ↦ Real.exp_pos _) ⟨c, mem_univ c⟩
  exact div_pos (Real.exp_pos _) hdenom

/-- Every coordinate of `tempSoftmax` is at most `1`. -/
theorem tempSoftmax_le_one (C : ℕ) (Tg : ℝ) (z : Fin C → ℝ) (c : Fin C) :
    tempSoftmax C Tg z c ≤ 1 := by
  have hdenom : 0 < ∑ k : Fin C, Real.exp (z k / Tg) :=
    sum_pos (fun k _ ↦ Real.exp_pos _) ⟨c, mem_univ c⟩
  rw [tempSoftmax, div_le_one hdenom]
  exact single_le_sum (fun k _ ↦ (Real.exp_pos (z k / Tg)).le) (mem_univ c)

/-- The temperature-scaled softmax coordinates sum to `1` on the probability simplex $\Delta^C$
whenever $C > 0$ (Appendix C.2.2). -/
theorem sum_tempSoftmax_eq_one {C : ℕ} (hC : 0 < C) (Tg : ℝ) (z : Fin C → ℝ) :
    ∑ c : Fin C, tempSoftmax C Tg z c = 1 := by
  have hdenom : 0 < ∑ k : Fin C, Real.exp (z k / Tg) :=
    sum_pos (fun k _ ↦ Real.exp_pos _) ⟨⟨0, hC⟩, mem_univ _⟩
  simp only [tempSoftmax, ← sum_div]
  exact div_self hdenom.ne'

/-- Distillation-style soft cross-entropy auxiliary function (Appendix C.2.3):
$g_\theta(x, F) = T_g^2 \cdot \left(-\sum_{c=1}^C F_c(x) \log \hat{p}_{\theta, c}(x)\right)$
where $\hat{p}_\theta(x) = \mathrm{softmax}(z_\theta(x) / T_g)$. -/
def distillSoftCrossEntropy (C : ℕ) (Tg : ℝ) (F z : Fin C → ℝ) : ℝ :=
  Tg ^ 2 * (-∑ c : Fin C, F c * Real.log (tempSoftmax C Tg z c))

/-- Defining formula for `distillSoftCrossEntropy`. -/
theorem distillSoftCrossEntropy_def (C : ℕ) (Tg : ℝ) (F z : Fin C → ℝ) :
    distillSoftCrossEntropy C Tg F z =
      Tg ^ 2 * (-∑ c : Fin C, F c * Real.log (tempSoftmax C Tg z c)) := by rfl

/-- `distillSoftCrossEntropy` is nonnegative for any nonnegative target distribution $F \ge 0$. -/
theorem distillSoftCrossEntropy_nonneg (C : ℕ) (Tg : ℝ) {F : Fin C → ℝ}
    (hF : ∀ c : Fin C, 0 ≤ F c) (z : Fin C → ℝ) :
    0 ≤ distillSoftCrossEntropy C Tg F z := by
  refine mul_nonneg (sq_nonneg Tg) (neg_nonneg.2 (sum_nonpos fun c _ ↦ ?_))
  exact mul_nonpos_of_nonneg_of_nonpos (hF c)
    (Real.log_nonpos (tempSoftmax_pos C Tg z c).le (tempSoftmax_le_one C Tg z c))

/-- Exact log-sum-exp decomposition of the distillation soft cross-entropy auxiliary loss
$g_\theta(x, F)$ for $T_g > 0$ and any probability vector $F \in \Delta^C$ ($\sum_{c=1}^C F_c = 1$):
$g_\theta(x, F) =
T_g^2 \log\left(\sum_{k=1}^C \exp(z_k / T_g)\right) - T_g \sum_{c=1}^C F_c z_c$. -/
theorem distillSoftCrossEntropy_eq_logSumExp_sub {C : ℕ} (hC : 0 < C) {Tg : ℝ} (hTg : 0 < Tg)
    {F : Fin C → ℝ} (hF_sum : ∑ c : Fin C, F c = 1) (z : Fin C → ℝ) :
    distillSoftCrossEntropy C Tg F z =
      Tg ^ 2 * Real.log (∑ k : Fin C, Real.exp (z k / Tg)) -
        Tg * ∑ c : Fin C, F c * z c := by
  have hdenom : 0 < ∑ k : Fin C, Real.exp (z k / Tg) :=
    sum_pos (fun k _ ↦ Real.exp_pos _) ⟨⟨0, hC⟩, mem_univ _⟩
  have hlog : ∀ c : Fin C,
      Real.log (tempSoftmax C Tg z c) =
        z c / Tg - Real.log (∑ k : Fin C, Real.exp (z k / Tg)) := by
    intro c
    rw [tempSoftmax, Real.log_div (Real.exp_pos _).ne' hdenom.ne', Real.log_exp]
  simp only [distillSoftCrossEntropy, hlog, mul_sub, sum_sub_distrib, ← sum_mul, hF_sum,
    one_mul]
  have hdiv : ∑ c : Fin C, F c * (z c / Tg) = (∑ c : Fin C, F c * z c) / Tg := by
    rw [sum_div]
    refine sum_congr rfl fun c _ ↦ ?_
    ring
  rw [hdiv]
  field_simp [hTg.ne']
  ring

/-- Ramp-up coefficient
$\lambda_u(t) = u_{\max} \cdot \min\left(1, \frac{p(t)}{\mathrm{ramp\_u}}\right)$
used to stabilize early training by down-weighting the control variate (Appendix C.2.5). -/
def rampUpCoeff (uMax rampU p : ℝ) : ℝ :=
  uMax * min 1 (p / rampU)

/-- Defining formula for `rampUpCoeff`. -/
theorem rampUpCoeff_def (uMax rampU p : ℝ) :
    rampUpCoeff uMax rampU p = uMax * min 1 (p / rampU) := by rfl

/-- At training start $p(0) = 0$ with $\mathrm{ramp\_u} > 0$, the ramp-up coefficient vanishes
($\lambda_u(0) = 0$). -/
theorem rampUpCoeff_zero (uMax : ℝ) {rampU : ℝ} (hr : 0 < rampU) :
    rampUpCoeff uMax rampU 0 = 0 := by
  have hzero : (0 : ℝ) / rampU = 0 := (div_eq_iff hr.ne').2 (by simp)
  rw [rampUpCoeff_def, hzero, min_eq_right zero_le_one, mul_zero]

/-- Once training progress reaches the ramp-up threshold ($p(t) \ge \mathrm{ramp\_u} > 0$),
$\lambda_u(t) = u_{\max}$. -/
theorem rampUpCoeff_eq_uMax {uMax rampU p : ℝ} (hr : 0 < rampU) (hp : rampU ≤ p) :
    rampUpCoeff uMax rampU p = uMax := by
  have h1 : 1 ≤ p / rampU := (one_le_div hr).2 hp
  simp [rampUpCoeff, min_eq_left h1]

/-- For $u_{\max} \ge 0$, $\mathrm{ramp\_u} > 0$, and $p(t) \ge 0$, the ramp-up coefficient lies in
$[0, u_{\max}]$. -/
theorem rampUpCoeff_mem_Icc {uMax rampU p : ℝ} (hu : 0 ≤ uMax) (hr : 0 < rampU) (hp : 0 ≤ p) :
    rampUpCoeff uMax rampU p ∈ Icc 0 uMax := by
  refine ⟨?_, ?_⟩
  · rw [rampUpCoeff]
    exact mul_nonneg hu (le_min zero_le_one (div_nonneg hp hr.le))
  · rw [rampUpCoeff]
    exact mul_le_of_le_one_right hu (min_le_left 1 (p / rampU))

/-- The ramp-up schedule $p \mapsto \lambda_u(p)$ is monotone nondecreasing when $u_{\max} \ge 0$
and $\mathrm{ramp\_u} > 0$. -/
theorem rampUpCoeff_mono {uMax rampU : ℝ} (hu : 0 ≤ uMax) (hr : 0 < rampU) :
    Monotone (rampUpCoeff uMax rampU) := by
  intro p₁ p₂ hp
  dsimp [rampUpCoeff]
  exact mul_le_mul_of_nonneg_left (min_le_min_left 1 (div_le_div_of_nonneg_right hp hr.le)) hu

end DeepLearningSetup

/-! ### Scaled variance-reduced update and Momentum/Adam variants (Appendix C.2.4 & C.2.6) -/

section DeepLearningOptimizers

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Scaled variance-reduced update direction (`\label{eq:vr-update}`, Appendix C.2.4):
$v_t = g_t^{\mathrm{sup}} - \alpha \cdot \lambda_u(t) \cdot \rho \cdot
(g_t^{g, \mathrm{snap}} - \tilde\mu_s)$, where $\rho = \frac{N}{N + n}$ is the unlabeled
proportion `ppiUnlabeledWeight n N`. -/
def ppiSvrgScaledDir (n N : ℕ) (α lamU : ℝ) (gSup gSnap μSnap : E) : E :=
  gSup - (α * lamU * ppiUnlabeledWeight n N) • (gSnap - μSnap)

/-- Defining formula for `ppiSvrgScaledDir`. -/
theorem ppiSvrgScaledDir_def (n N : ℕ) (α lamU : ℝ) (gSup gSnap μSnap : E) :
    ppiSvrgScaledDir n N α lamU gSup gSnap μSnap =
      gSup - (α * lamU * ppiUnlabeledWeight n N) • (gSnap - μSnap) := by rfl

/-- At the start of ramp-up ($\lambda_u = 0$), the scaled variance-reduced update direction
reduces purely to the supervised mini-batch gradient $g_t^{\mathrm{sup}}$. -/
@[simp, grind =]
theorem ppiSvrgScaledDir_zero_ramp (n N : ℕ) (α : ℝ) (gSup gSnap μSnap : E) :
    ppiSvrgScaledDir n N α 0 gSup gSnap μSnap = gSup := by
  simp [ppiSvrgScaledDir]

/-- When there are no unlabeled samples ($N = 0$ and $n > 0$, so $\rho = 0$), `ppiSvrgScaledDir`
reduces purely to the supervised gradient $g_t^{\mathrm{sup}}$. -/
theorem ppiSvrgScaledDir_zero_unlabeled {n : ℕ} (hn : 0 < n) (α lamU : ℝ) (gSup gSnap μSnap : E) :
    ppiSvrgScaledDir n 0 α lamU gSup gSnap μSnap = gSup := by
  rw [ppiSvrgScaledDir, ppiUnlabeledWeight_zero_right hn]
  simp

/-- When the composite control-variate weight $\alpha \cdot \lambda_u(t) \cdot \rho = 1$,
`ppiSvrgScaledDir` coincides with the unscaled `ppiSvrgDir` update $g_t^{\mathrm{sup}} -
g_t^{g, \mathrm{snap}} + \tilde\mu_s$. -/
theorem ppiSvrgScaledDir_eq_unscaled_of_mul_eq_one {n N : ℕ} {α lamU : ℝ}
    (h1 : α * lamU * ppiUnlabeledWeight n N = 1) (gSup gSnap μSnap : E) :
    ppiSvrgScaledDir n N α lamU gSup gSnap μSnap = gSup - gSnap + μSnap := by
  rw [ppiSvrgScaledDir, h1, one_smul]
  abel

/-- Zero-mean control-variate property under the Benchmark Fairness Protocol (Appendix C.2.7):
for any finite batch index set `Fin B` ($B > 0$), if the mini-batch auxiliary gradient satisfies
$\frac{1}{B}\sum_{b=1}^B g_b^{g, \mathrm{snap}} = \tilde\mu_s$, then the average of the scaled
variance-reduced update direction `ppiSvrgScaledDir` equals the average supervised gradient
$\frac{1}{B}\sum_{b=1}^B g_b^{\mathrm{sup}}$ for every choice of $\alpha, \lambda_u, \rho$. -/
theorem empMean_ppiSvrgScaledDir_eq_empMean_sup {B : ℕ} (hB : 0 < B) (n N : ℕ) (α lamU : ℝ)
    (gSup gSnap : Fin B → E) (μSnap : E) (hfair : empMean gSnap = μSnap) :
    empMean (fun b ↦ ppiSvrgScaledDir n N α lamU (gSup b) (gSnap b) μSnap) =
      empMean gSup := by
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  have hzero : (B : ℝ)⁻¹ • ∑ b : Fin B, (gSnap b - μSnap) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hB0, one_smul, ← empMean_def, hfair,
      sub_self]
  rw [empMean_def, empMean_def]
  simp only [ppiSvrgScaledDir, sum_sub_distrib]
  rw [← smul_sum, smul_sub, smul_comm (B : ℝ)⁻¹, hzero, smul_zero, sub_zero]

/-- Momentum buffer update $m_t = \beta m_{t-1} + v_t$ of `PPI-SVRG-Momentum`
(Appendix C.2.6 equation (125)). -/
def ppiSvrgMomentumBuf (β : ℝ) (mPrev v : E) : E :=
  β • mPrev + v

/-- Defining formula for `ppiSvrgMomentumBuf`. -/
theorem ppiSvrgMomentumBuf_def (β : ℝ) (mPrev v : E) :
    ppiSvrgMomentumBuf β mPrev v = β • mPrev + v := by rfl

/-- Parameter update $\theta_{t+1} = \theta_t - \eta(v_t + \beta m_t)$ of `PPI-SVRG-Momentum`
integrating Nesterov momentum with the variance-reduced direction $v_t$
(Appendix C.2.6 equation (125)). -/
def ppiSvrgMomentumStep (β η : ℝ) (θ mPrev v : E) : E :=
  θ - η • (v + β • ppiSvrgMomentumBuf β mPrev v)

/-- Defining formula for `ppiSvrgMomentumStep`. -/
theorem ppiSvrgMomentumStep_def (β η : ℝ) (θ mPrev v : E) :
    ppiSvrgMomentumStep β η θ mPrev v =
      θ - η • (v + β • ppiSvrgMomentumBuf β mPrev v) := by rfl

/-- When the momentum coefficient $\beta = 0$, `ppiSvrgMomentumStep` reduces to the standard
variance-reduced step $\theta - \eta v_t$. -/
@[simp, grind =]
theorem ppiSvrgMomentumStep_zero_beta (η : ℝ) (θ mPrev v : E) :
    ppiSvrgMomentumStep 0 η θ mPrev v = θ - η • v := by
  simp [ppiSvrgMomentumStep]

/-- Expanded Nesterov form of `ppiSvrgMomentumStep`:
$\theta_{t+1} = \theta_t - \eta((1 + \beta) v_t + \beta^2 m_{t-1})$. -/
theorem ppiSvrgMomentumStep_eq (β η : ℝ) (θ mPrev v : E) :
    ppiSvrgMomentumStep β η θ mPrev v =
      θ - η • ((1 + β) • v + (β ^ 2) • mPrev) := by
  rw [ppiSvrgMomentumStep, ppiSvrgMomentumBuf]
  module

/-- First-moment update $m_t = \beta_1 m_{t-1} + (1 - \beta_1) v_t$ of `PPI-SVRG-Adam`
(Appendix C.2.6 equation (134)). -/
def ppiSvrgAdamFirstMoment (β₁ : ℝ) (mPrev v : ℝ) : ℝ :=
  β₁ * mPrev + (1 - β₁) * v

/-- Defining formula for `ppiSvrgAdamFirstMoment`. -/
theorem ppiSvrgAdamFirstMoment_def (β₁ : ℝ) (mPrev v : ℝ) :
    ppiSvrgAdamFirstMoment β₁ mPrev v = β₁ * mPrev + (1 - β₁) * v := by rfl

/-- Second-moment update $s_t = \beta_2 s_{t-1} + (1 - \beta_2) v_t^2$ of `PPI-SVRG-Adam`
(Appendix C.2.6 equation (135)). -/
def ppiSvrgAdamSecondMoment (β₂ : ℝ) (sPrev v : ℝ) : ℝ :=
  β₂ * sPrev + (1 - β₂) * v ^ 2

/-- Defining formula for `ppiSvrgAdamSecondMoment`. -/
theorem ppiSvrgAdamSecondMoment_def (β₂ : ℝ) (sPrev v : ℝ) :
    ppiSvrgAdamSecondMoment β₂ sPrev v = β₂ * sPrev + (1 - β₂) * v ^ 2 := by rfl

/-- `ppiSvrgAdamSecondMoment` preserves nonnegativity whenever $\beta_2 \in [0, 1]$ and
$s_{t-1} \ge 0$. -/
theorem ppiSvrgAdamSecondMoment_nonneg {β₂ sPrev : ℝ} (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ ≤ 1)
    (hs : 0 ≤ sPrev) (v : ℝ) :
    0 ≤ ppiSvrgAdamSecondMoment β₂ sPrev v := by
  rw [ppiSvrgAdamSecondMoment]
  have h1 : 0 ≤ 1 - β₂ := by linarith
  positivity

/-- Bias-corrected moment $\hat{x}_t = x_t / (1 - \beta^t)$ of `PPI-SVRG-Adam`
(Appendix C.2.6 equation (136)). -/
def ppiSvrgAdamBiasCorrect (β : ℝ) (t : ℕ) (x : ℝ) : ℝ :=
  x / (1 - β ^ t)

/-- Defining formula for `ppiSvrgAdamBiasCorrect`. -/
theorem ppiSvrgAdamBiasCorrect_def (β : ℝ) (t : ℕ) (x : ℝ) :
    ppiSvrgAdamBiasCorrect β t x = x / (1 - β ^ t) := by rfl

/-- For $\beta \in [0, 1)$, $t \ge 1$, and $x \ge 0$, the bias-corrected moment
$\hat{x}_t = x / (1 - \beta^t)$ is nonnegative. -/
theorem ppiSvrgAdamBiasCorrect_nonneg {β x : ℝ} {t : ℕ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (ht : 0 < t) (hx : 0 ≤ x) :
    0 ≤ ppiSvrgAdamBiasCorrect β t x := by
  have hpow : β ^ t < 1 := pow_lt_one₀ hβ₀ hβ₁ ht.ne'
  exact div_nonneg hx (by linarith)

/-- Coordinatewise parameter update
$\theta_{t+1} = \theta_t - \eta \cdot \hat{m}_t / (\sqrt{\hat{s}_t} + \epsilon)$
of `PPI-SVRG-Adam` (Appendix C.2.6 equation (137)). -/
def ppiSvrgAdamStep (β₁ β₂ η ε : ℝ) (t : ℕ) (θ mPrev sPrev v : ℝ) : ℝ :=
  let mt := ppiSvrgAdamFirstMoment β₁ mPrev v
  let st := ppiSvrgAdamSecondMoment β₂ sPrev v
  let mHat := ppiSvrgAdamBiasCorrect β₁ t mt
  let sHat := ppiSvrgAdamBiasCorrect β₂ t st
  θ - η * mHat / (Real.sqrt sHat + ε)

/-- Defining formula for `ppiSvrgAdamStep`. -/
theorem ppiSvrgAdamStep_def (β₁ β₂ η ε : ℝ) (t : ℕ) (θ mPrev sPrev v : ℝ) :
    ppiSvrgAdamStep β₁ β₂ η ε t θ mPrev sPrev v =
      θ - η * ppiSvrgAdamBiasCorrect β₁ t (ppiSvrgAdamFirstMoment β₁ mPrev v) /
        (Real.sqrt (ppiSvrgAdamBiasCorrect β₂ t (ppiSvrgAdamSecondMoment β₂ sPrev v)) + ε) := by rfl

/-- The denominator $\sqrt{\hat{s}_t} + \epsilon$ of `ppiSvrgAdamStep` is strictly positive for
$\beta_2 \in [0, 1)$, $t \ge 1$, $s_{t-1} \ge 0$, and $\epsilon > 0$. -/
theorem ppiSvrgAdamStep_denom_pos {β₂ sPrev ε : ℝ} {t : ℕ} (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1)
    (ht : 0 < t) (hs : 0 ≤ sPrev) (hε : 0 < ε) (v : ℝ) :
    0 < Real.sqrt (ppiSvrgAdamBiasCorrect β₂ t (ppiSvrgAdamSecondMoment β₂ sPrev v)) + ε := by
  have hsHat : 0 ≤ ppiSvrgAdamBiasCorrect β₂ t (ppiSvrgAdamSecondMoment β₂ sPrev v) :=
    ppiSvrgAdamBiasCorrect_nonneg hβ₀ hβ₁ ht
      (ppiSvrgAdamSecondMoment_nonneg hβ₀ hβ₁.le hs v)
  exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε

end DeepLearningOptimizers

end Papers.arxiv_2601_21470
