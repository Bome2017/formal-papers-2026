module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Logistic Gene Regulatory
   Networks: A Modelling Framework Beyond Hill Functions", arXiv:2606.11028,
   https://arxiv.org/abs/2606.11028. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperLib.Dynamics.Interval.Schwarzian
public import PaperLib.Analysis.ODE.GlobalRay

/-!
# Logistic Gene Regulatory Functions and Shared Analytical Foundations

This module formalizes the core logistic activation and repression functions from Sections 2, 3.3,
and 4.4 of Ismail Belgacem, *Logistic Gene Regulatory Networks: A Modelling Framework Beyond Hill
Functions* (`arXiv:2606.11028`), together with shared analytical tools used across the paper:

* Increasing and decreasing logistic kernels `logisticPos` ($f^+$) and `logisticNeg` ($f^-$)
  built on Mathlib's `Real.sigmoid`, their smoothness, self-referential derivatives, global
  Lipschitz bound $\lambda/4$, closed-form logit inverse, closed-form antiderivative, and negative
  Schwarzian derivative ($S(f^\pm) = -\lambda^2/2 < 0$).
* Quantitative comparison with Hill functions (`hillPos`, `hillNeg`) at the threshold $x = \theta$
  and the slope-matching rule $\lambda = n/\theta$ (Section 2.2, Table 1).
* Parameter-rescaling equivalence between weighted and fixed-weight logistic formulations
  (Section 4.4, equations (11)–(16)).
* Integrating-factor comparison estimates for scalar synthesis–degradation ODEs
  $\dot{x} = \kappa \phi(t) - \gamma x$, yielding forward invariance of $[0, \kappa/\gamma]$,
  global trajectory bounds, and finite-time entry into $[0, \kappa/\gamma]$.
* A one-dimensional Barbalat lemma for non-negative Lipschitz functions with bounded integral.
-/

public section

namespace Papers.arxiv_2606_11028

open Real Filter Set MeasureTheory
open scoped Topology

/-! ### Core Logistic, Hill, Logit, and Antiderivative Definitions -/

/-- Increasing logistic activation function
$f^+(x, \theta, \lambda) = (1 + e^{-\lambda(x - \theta)})^{-1}$ (eq. (1)). -/
noncomputable def logisticPos (x θ lam : ℝ) : ℝ :=
  Real.sigmoid (lam * (x - θ))

/-- Decreasing logistic repression function
$f^-(x, \theta, \lambda) = (1 + e^{\lambda(x - \theta)})^{-1}
= (1 + e^{-\lambda(\theta - x)})^{-1}$ (eq. (2)). -/
noncomputable def logisticNeg (x θ lam : ℝ) : ℝ :=
  Real.sigmoid (lam * (θ - x))

/-- Increasing Hill activation function $h^+(x, \theta, n) = x^n / (\theta^n + x^n)$
(Section 2.1). -/
noncomputable def hillPos (x θ n : ℝ) : ℝ :=
  x ^ n / (θ ^ n + x ^ n)

/-- Decreasing Hill repression function $h^-(x, \theta, n) = \theta^n / (\theta^n + x^n)$
(Section 2.1). -/
noncomputable def hillNeg (x θ n : ℝ) : ℝ :=
  θ ^ n / (θ ^ n + x ^ n)

/-- Closed-form logit inverse $(f^+)^{-1}(y) = \theta + \lambda^{-1} \ln(y / (1 - y))$
(Section 2.2). -/
noncomputable def logitInv (y θ lam : ℝ) : ℝ :=
  θ + lam⁻¹ * Real.log (y / (1 - y))

/-- Closed-form antiderivative $\lambda^{-1} \ln(1 + e^{\lambda(x - \theta)})$ of
$f^+(x, \theta, \lambda)$ (Table 1). -/
noncomputable def logisticPosAntideriv (x θ lam : ℝ) : ℝ :=
  lam⁻¹ * Real.log (1 + Real.exp (lam * (x - θ)))

theorem logisticPos_def (x θ lam : ℝ) :
    logisticPos x θ lam = Real.sigmoid (lam * (x - θ)) := by rfl

theorem logisticNeg_def (x θ lam : ℝ) :
    logisticNeg x θ lam = Real.sigmoid (lam * (θ - x)) := by rfl

theorem hillPos_def (x θ n : ℝ) :
    hillPos x θ n = x ^ n / (θ ^ n + x ^ n) := by rfl

theorem hillNeg_def (x θ n : ℝ) :
    hillNeg x θ n = θ ^ n / (θ ^ n + x ^ n) := by rfl

theorem logitInv_def (y θ lam : ℝ) :
    logitInv y θ lam = θ + lam⁻¹ * Real.log (y / (1 - y)) := by rfl

theorem logisticPosAntideriv_def (x θ lam : ℝ) :
    logisticPosAntideriv x θ lam = lam⁻¹ * Real.log (1 + Real.exp (lam * (x - θ))) := by rfl

/-! ### Algebraic Identities, Bounds, and Monotonicity -/

theorem logisticPos_eq_inv (x θ lam : ℝ) :
    logisticPos x θ lam = 1 / (1 + Real.exp (-(lam * (x - θ)))) := by
  rw [logisticPos_def, Real.sigmoid_def, one_div]

theorem logisticNeg_eq_inv (x θ lam : ℝ) :
    logisticNeg x θ lam = 1 / (1 + Real.exp (lam * (x - θ))) := by
  rw [logisticNeg_def, Real.sigmoid_def, one_div]
  have h : -(lam * (θ - x)) = lam * (x - θ) := by ring
  rw [h]

theorem logisticNeg_eq_inv_sub (x θ lam : ℝ) :
    logisticNeg x θ lam = 1 / (1 + Real.exp (-(lam * (θ - x)))) := by
  rw [logisticNeg_def, Real.sigmoid_def, one_div]

@[simp]
theorem logisticNeg_eq_one_sub_logisticPos (x θ lam : ℝ) :
    logisticNeg x θ lam = 1 - logisticPos x θ lam := by
  rw [logisticNeg_def, logisticPos_def]
  have h : lam * (θ - x) = -(lam * (x - θ)) := by ring
  rw [h, Real.sigmoid_neg]

theorem logisticPos_add_logisticNeg (x θ lam : ℝ) :
    logisticPos x θ lam + logisticNeg x θ lam = 1 := by
  rw [logisticNeg_eq_one_sub_logisticPos]
  ring

theorem one_sub_logisticNeg (x θ lam : ℝ) :
    1 - logisticNeg x θ lam = logisticPos x θ lam := by
  rw [logisticNeg_eq_one_sub_logisticPos]
  ring

theorem logisticPos_pos (x θ lam : ℝ) : 0 < logisticPos x θ lam :=
  Real.sigmoid_pos _

theorem logisticPos_nonneg (x θ lam : ℝ) : 0 ≤ logisticPos x θ lam :=
  Real.sigmoid_nonneg _

theorem logisticPos_lt_one (x θ lam : ℝ) : logisticPos x θ lam < 1 :=
  Real.sigmoid_lt_one _

theorem logisticPos_le_one (x θ lam : ℝ) : logisticPos x θ lam ≤ 1 :=
  Real.sigmoid_le_one _

theorem logisticNeg_pos (x θ lam : ℝ) : 0 < logisticNeg x θ lam :=
  Real.sigmoid_pos _

theorem logisticNeg_nonneg (x θ lam : ℝ) : 0 ≤ logisticNeg x θ lam :=
  Real.sigmoid_nonneg _

theorem logisticNeg_lt_one (x θ lam : ℝ) : logisticNeg x θ lam < 1 :=
  Real.sigmoid_lt_one _

theorem logisticNeg_le_one (x θ lam : ℝ) : logisticNeg x θ lam ≤ 1 :=
  Real.sigmoid_le_one _

@[simp]
theorem logisticPos_self (θ lam : ℝ) : logisticPos θ θ lam = 1 / 2 := by
  rw [logisticPos_def, sub_self, mul_zero, Real.sigmoid_zero, one_div]

theorem logisticNeg_self (θ lam : ℝ) : logisticNeg θ θ lam = 1 / 2 := by
  rw [logisticNeg_def, sub_self, mul_zero, Real.sigmoid_zero, one_div]

theorem logisticPos_zero (θ lam : ℝ) :
    logisticPos 0 θ lam = 1 / (1 + Real.exp (lam * θ)) := by
  rw [logisticPos_eq_inv]
  have h : -(lam * (0 - θ)) = lam * θ := by ring
  rw [h]

theorem logisticNeg_zero (θ lam : ℝ) :
    logisticNeg 0 θ lam = 1 / (1 + Real.exp (-(lam * θ))) := by
  rw [logisticNeg_eq_inv_sub]
  have h : -(lam * (θ - 0)) = -(lam * θ) := by ring
  rw [h]

theorem logisticNeg_zero_gt_half {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam) :
    1 / 2 < logisticNeg 0 θ lam := by
  rw [logisticNeg_def, ← logisticNeg_self θ lam, logisticNeg_def]
  apply Real.sigmoid_strictMono
  nlinarith

theorem logisticPos_eq_half_iff {x θ lam : ℝ} (hlam : lam ≠ 0) :
    logisticPos x θ lam = 1 / 2 ↔ x = θ := by
  rw [logisticPos_def, show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero, one_div],
    Real.sigmoid_inj]
  constructor
  · intro h
    have hx : x - θ = 0 := (mul_eq_zero.mp h).resolve_left hlam
    linarith
  · rintro rfl
    ring

theorem logisticNeg_eq_half_iff {x θ lam : ℝ} (hlam : lam ≠ 0) :
    logisticNeg x θ lam = 1 / 2 ↔ x = θ := by
  rw [logisticNeg_eq_one_sub_logisticPos]
  constructor
  · intro h
    exact (logisticPos_eq_half_iff hlam).mp (by linarith)
  · intro h
    rw [(logisticPos_eq_half_iff hlam).mpr h]
    norm_num

theorem logisticPos_strictMono {θ lam : ℝ} (hlam : 0 < lam) :
    StrictMono (fun x ↦ logisticPos x θ lam) := by
  intro a b hab
  exact Real.sigmoid_strictMono (mul_lt_mul_of_pos_left (sub_lt_sub_right hab θ) hlam)

theorem logisticNeg_strictAnti {θ lam : ℝ} (hlam : 0 < lam) :
    StrictAnti (fun x ↦ logisticNeg x θ lam) := by
  intro a b hab
  exact Real.sigmoid_strictMono (mul_lt_mul_of_pos_left (sub_lt_sub_left hab θ) hlam)

theorem logisticNeg_reflect (x θ lam : ℝ) :
    logisticNeg (2 * θ - x) θ lam = 1 - logisticNeg x θ lam := by
  rw [one_sub_logisticNeg, logisticNeg_def, logisticPos_def]
  congr 1
  ring

theorem tendsto_logisticPos_atTop {θ lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x ↦ logisticPos x θ lam) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x ↦ lam * (x - θ)) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hlam
  exact Real.tendsto_sigmoid_atTop.comp h1

theorem tendsto_logisticPos_atBot {θ lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x ↦ logisticPos x θ lam) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x ↦ lam * (x - θ)) atBot atBot :=
    (tendsto_id.atBot_add tendsto_const_nhds).const_mul_atBot hlam
  exact Real.tendsto_sigmoid_atBot.comp h1

theorem tendsto_logisticNeg_atTop {θ lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x ↦ logisticNeg x θ lam) atTop (𝓝 0) := by
  have h : (fun x ↦ logisticNeg x θ lam) = fun x ↦ 1 - logisticPos x θ lam :=
    funext fun x ↦ logisticNeg_eq_one_sub_logisticPos x θ lam
  rw [h, show (0 : ℝ) = 1 - 1 by norm_num]
  exact tendsto_const_nhds.sub (tendsto_logisticPos_atTop hlam)

theorem tendsto_logisticNeg_atBot {θ lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x ↦ logisticNeg x θ lam) atBot (𝓝 1) := by
  have h : (fun x ↦ logisticNeg x θ lam) = fun x ↦ 1 - logisticPos x θ lam :=
    funext fun x ↦ logisticNeg_eq_one_sub_logisticPos x θ lam
  rw [h]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_logisticPos_atBot hlam)

/-! ### Smoothness, Derivatives, Lipschitz Bounds, and Schwarzian Derivative -/

theorem contDiff_logisticPos (θ lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ logisticPos x θ lam) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ lam * (x - θ)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hf : (fun x ↦ logisticPos x θ lam) = Real.sigmoid ∘ fun x ↦ lam * (x - θ) :=
    funext fun x ↦ logisticPos_def x θ lam
  rw [hf]
  exact (contDiff_sigmoid.of_le (by simp)).comp hlin

theorem contDiff_logisticNeg (θ lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ logisticNeg x θ lam) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ lam * (θ - x)) :=
    contDiff_const.mul (contDiff_const.sub contDiff_id)
  have hf : (fun x ↦ logisticNeg x θ lam) = Real.sigmoid ∘ fun x ↦ lam * (θ - x) :=
    funext fun x ↦ logisticNeg_def x θ lam
  rw [hf]
  exact (contDiff_sigmoid.of_le (by simp)).comp hlin

theorem hasDerivAt_logisticPos (x θ lam : ℝ) :
    HasDerivAt (fun t ↦ logisticPos t θ lam)
      (lam * logisticPos x θ lam * (1 - logisticPos x θ lam)) x := by
  have hf : (fun t ↦ logisticPos t θ lam) = Real.sigmoid ∘ fun t ↦ lam * (t - θ) :=
    funext fun t ↦ logisticPos_def t θ lam
  rw [hf]
  have h1 : HasDerivAt (fun t : ℝ ↦ lam * (t - θ)) lam x := by
    simpa using ((hasDerivAt_id x).sub_const θ).const_mul lam
  have h2 := (Real.hasDerivAt_sigmoid (lam * (x - θ))).comp x h1
  convert h2 using 1
  rw [logisticPos_def]
  ring

theorem hasDerivAt_logisticNeg (x θ lam : ℝ) :
    HasDerivAt (fun t ↦ logisticNeg t θ lam)
      (-(lam * logisticNeg x θ lam * (1 - logisticNeg x θ lam))) x := by
  have hf : (fun t ↦ logisticNeg t θ lam) = Real.sigmoid ∘ fun t ↦ lam * (θ - t) :=
    funext fun t ↦ logisticNeg_def t θ lam
  rw [hf]
  have h1 : HasDerivAt (fun t : ℝ ↦ lam * (θ - t)) (-lam) x := by
    simpa using ((hasDerivAt_id x).const_sub θ).const_mul lam
  have h2 := (Real.hasDerivAt_sigmoid (lam * (θ - x))).comp x h1
  convert h2 using 1
  rw [logisticNeg_def]
  ring

theorem deriv_logisticPos (x θ lam : ℝ) :
    deriv (fun t ↦ logisticPos t θ lam) x =
      lam * logisticPos x θ lam * (1 - logisticPos x θ lam) :=
  (hasDerivAt_logisticPos x θ lam).deriv

theorem deriv_logisticNeg (x θ lam : ℝ) :
    deriv (fun t ↦ logisticNeg t θ lam) x =
      -(lam * logisticNeg x θ lam * (1 - logisticNeg x θ lam)) :=
  (hasDerivAt_logisticNeg x θ lam).deriv

private theorem mul_one_sub_le_quarter (p : ℝ) : p * (1 - p) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (p - 1 / 2)]

theorem deriv_logisticPos_pos {x θ lam : ℝ} (hlam : 0 < lam) :
    0 < deriv (fun t ↦ logisticPos t θ lam) x := by
  rw [deriv_logisticPos]
  have hp := logisticPos_pos x θ lam
  have h1 := sub_pos.mpr (logisticPos_lt_one x θ lam)
  positivity

theorem deriv_logisticNeg_neg {x θ lam : ℝ} (hlam : 0 < lam) :
    deriv (fun t ↦ logisticNeg t θ lam) x < 0 := by
  rw [deriv_logisticNeg]
  have hp := logisticNeg_pos x θ lam
  have h1 := sub_pos.mpr (logisticNeg_lt_one x θ lam)
  nlinarith [mul_pos (mul_pos hlam hp) h1]

theorem abs_deriv_logisticPos_le {x θ lam : ℝ} (hlam : 0 ≤ lam) :
    |deriv (fun t ↦ logisticPos t θ lam) x| ≤ lam / 4 := by
  rw [deriv_logisticPos]
  have hp := logisticPos_nonneg x θ lam
  have h1 : 0 ≤ 1 - logisticPos x θ lam := sub_nonneg.mpr (logisticPos_le_one x θ lam)
  rw [abs_of_nonneg (by positivity)]
  have hq := mul_one_sub_le_quarter (logisticPos x θ lam)
  nlinarith

theorem abs_deriv_logisticNeg_le {x θ lam : ℝ} (hlam : 0 ≤ lam) :
    |deriv (fun t ↦ logisticNeg t θ lam) x| ≤ lam / 4 := by
  rw [deriv_logisticNeg, abs_neg]
  have hp := logisticNeg_nonneg x θ lam
  have h1 : 0 ≤ 1 - logisticNeg x θ lam := sub_nonneg.mpr (logisticNeg_le_one x θ lam)
  rw [abs_of_nonneg (by positivity)]
  have hq := mul_one_sub_le_quarter (logisticNeg x θ lam)
  nlinarith

theorem deriv_logisticPos_self (θ lam : ℝ) :
    deriv (fun t ↦ logisticPos t θ lam) θ = lam / 4 := by
  rw [deriv_logisticPos, logisticPos_self]
  ring

theorem deriv_logisticNeg_self (θ lam : ℝ) :
    deriv (fun t ↦ logisticNeg t θ lam) θ = -(lam / 4) := by
  rw [deriv_logisticNeg, logisticNeg_self]
  ring

theorem abs_logisticPos_sub_le {θ lam : ℝ} (hlam : 0 ≤ lam) (x y : ℝ) :
    |logisticPos x θ lam - logisticPos y θ lam| ≤ (lam / 4) * |x - y| := by
  let K : NNReal := ⟨lam / 4, by positivity⟩
  have hlip : LipschitzWith K (fun t ↦ logisticPos t θ lam) := by
    apply lipschitzWith_of_nnNorm_deriv_le ((contDiff_logisticPos θ lam).differentiable (by simp))
    intro t
    change (‖deriv (fun t ↦ logisticPos t θ lam) t‖₊ : ℝ) ≤ (K : ℝ)
    rw [coe_nnNorm, Real.norm_eq_abs]
    exact abs_deriv_logisticPos_le hlam
  have hdist := hlip.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at hdist
  exact hdist

theorem abs_logisticNeg_sub_le {θ lam : ℝ} (hlam : 0 ≤ lam) (x y : ℝ) :
    |logisticNeg x θ lam - logisticNeg y θ lam| ≤ (lam / 4) * |x - y| := by
  let K : NNReal := ⟨lam / 4, by positivity⟩
  have hlip : LipschitzWith K (fun t ↦ logisticNeg t θ lam) := by
    apply lipschitzWith_of_nnNorm_deriv_le ((contDiff_logisticNeg θ lam).differentiable (by simp))
    intro t
    change (‖deriv (fun t ↦ logisticNeg t θ lam) t‖₊ : ℝ) ≤ (K : ℝ)
    rw [coe_nnNorm, Real.norm_eq_abs]
    exact abs_deriv_logisticNeg_le hlam
  have hdist := hlip.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at hdist
  exact hdist

/-- Higher derivatives of `Real.sigmoid` and its negative Schwarzian derivative `-1 / 2`. -/
theorem iteratedDeriv_two_sigmoid (x : ℝ) :
    iteratedDeriv 2 Real.sigmoid x =
      Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sigmoid]
  have hd : HasDerivAt (fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t))
      ((Real.sigmoid x * (1 - Real.sigmoid x)) * (1 - Real.sigmoid x) +
        Real.sigmoid x * -(Real.sigmoid x * (1 - Real.sigmoid x))) x :=
    (Real.hasDerivAt_sigmoid x).fun_mul ((Real.hasDerivAt_sigmoid x).const_sub 1)
  rw [hd.deriv]
  ring

theorem iteratedDeriv_three_sigmoid (x : ℝ) :
    iteratedDeriv 3 Real.sigmoid x =
      Real.sigmoid x * (1 - Real.sigmoid x) *
        (1 - 6 * Real.sigmoid x + 6 * Real.sigmoid x ^ 2) := by
  rw [iteratedDeriv_succ]
  have h2 : iteratedDeriv 2 Real.sigmoid =
      fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t) :=
    funext iteratedDeriv_two_sigmoid
  rw [h2]
  have hs := Real.hasDerivAt_sigmoid x
  have hprod : HasDerivAt (fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t))
      (Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x)) x := by
    convert hs.fun_mul (hs.const_sub 1) using 1
    ring
  have hlin : HasDerivAt (fun t ↦ 1 - 2 * Real.sigmoid t)
      (-(2 * (Real.sigmoid x * (1 - Real.sigmoid x)))) x := by
    convert (hs.const_mul 2).const_sub 1 using 1
  rw [(hprod.fun_mul hlin).deriv]
  ring

theorem schwarzian_sigmoid (x : ℝ) : Dynamics.schwarzian Real.sigmoid x = -(1 / 2 : ℝ) := by
  rw [Dynamics.schwarzian_def, iteratedDeriv_three_sigmoid, iteratedDeriv_two_sigmoid,
    Real.deriv_sigmoid]
  have hpos : Real.sigmoid x * (1 - Real.sigmoid x) ≠ 0 :=
    ne_of_gt (mul_pos (Real.sigmoid_pos x) (sub_pos.mpr (Real.sigmoid_lt_one x)))
  have h1 : Real.sigmoid x * (1 - Real.sigmoid x) *
      (1 - 6 * Real.sigmoid x + 6 * Real.sigmoid x ^ 2) /
      (Real.sigmoid x * (1 - Real.sigmoid x)) =
      1 - 6 * Real.sigmoid x + 6 * Real.sigmoid x ^ 2 := mul_div_cancel_left₀ _ hpos
  have h2 : Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x) /
      (Real.sigmoid x * (1 - Real.sigmoid x)) = 1 - 2 * Real.sigmoid x :=
    mul_div_cancel_left₀ _ hpos
  rw [h1, h2]
  ring

theorem hasNegSchwarzianOn_sigmoid : Dynamics.HasNegSchwarzianOn Real.sigmoid Set.univ := by
  rw [Dynamics.hasNegSchwarzianOn_iff]
  refine ⟨fun x _ ↦ (contDiff_sigmoid.of_le (by simp)).contDiffAt, fun x _ _ ↦ ?_⟩
  rw [schwarzian_sigmoid]
  norm_num

theorem hasNegSchwarzianOn_affine_mul_logisticNeg {a θ lam : ℝ} (ha : a ≠ 0) (hlam : lam ≠ 0) :
    Dynamics.HasNegSchwarzianOn (fun x ↦ a * logisticNeg x θ lam) Set.univ := by
  rw [Dynamics.hasNegSchwarzianOn_iff]
  have hcont : ContDiff ℝ 3 (fun x ↦ a * logisticNeg x θ lam) :=
    contDiff_const.mul ((contDiff_logisticNeg θ lam).of_le (by simp))
  refine ⟨fun x _ ↦ hcont.contDiffAt, fun x _ _ ↦ ?_⟩
  have h1 : (fun y ↦ a * logisticNeg y θ lam) =
      (fun z ↦ (a * z + 0) / (0 * z + 1)) ∘ (Real.sigmoid ∘ (fun y ↦ lam * (θ - y))) := by
    ext y
    rw [logisticNeg_def]
    simp
  rw [h1]
  have hg : ContDiffAt ℝ 3 (Real.sigmoid ∘ fun y ↦ lam * (θ - y)) x := by
    have hEq : (Real.sigmoid ∘ fun y ↦ lam * (θ - y)) = fun y ↦ logisticNeg y θ lam :=
      funext fun y ↦ (logisticNeg_def y θ lam).symm
    rw [hEq]
    exact ((contDiff_logisticNeg θ lam).of_le (by simp)).contDiffAt
  have hmob := Dynamics.schwarzian_moebius_comp (a := a) (b := 0) (c := 0) (d := 1)
    (by simp [ha]) hg (by simp)
  change Dynamics.schwarzian (fun y ↦ (a * (Real.sigmoid ∘ fun t ↦ lam * (θ - t)) y + 0) /
    (0 * (Real.sigmoid ∘ fun t ↦ lam * (θ - t)) y + 1)) x < 0
  rw [hmob]
  have hlin_c : ContDiffAt ℝ 3 (fun y : ℝ ↦ lam * (θ - y)) x :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).contDiffAt
  have hsig_c : ContDiffAt ℝ 3 Real.sigmoid (lam * (θ - x)) :=
    (contDiff_sigmoid.of_le (by simp)).contDiffAt
  have hsig_d : deriv Real.sigmoid (lam * (θ - x)) ≠ 0 := by
    rw [Real.deriv_sigmoid]
    exact ne_of_gt (mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _)))
  rw [Dynamics.schwarzian_comp hlin_c hsig_c hsig_d, schwarzian_sigmoid]
  have hlin_eq : (fun y : ℝ ↦ lam * (θ - y)) =
      fun y : ℝ ↦ ((-lam) * y + lam * θ) / (0 * y + 1) := by
    ext y; ring
  have hlin_s : Dynamics.schwarzian (fun y : ℝ ↦ lam * (θ - y)) x = 0 := by
    rw [hlin_eq]
    exact Dynamics.schwarzian_moebius (by norm_num)
  have hlin_d : deriv (fun y : ℝ ↦ lam * (θ - y)) x = -lam := by
    have hd : HasDerivAt (fun y : ℝ ↦ lam * (θ - y)) (-lam) x := by
      simpa using ((hasDerivAt_id x).const_sub θ).const_mul lam
    exact hd.deriv
  rw [hlin_s, hlin_d, add_zero]
  have hlam2 : 0 < (-lam) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hlam)
  nlinarith

/-! ### Closed-Form Logit Inverse and Antiderivative -/

theorem logisticPos_logitInv {y θ lam : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hlam : lam ≠ 0) :
    logisticPos (logitInv y θ lam) θ lam = y := by
  rw [logisticPos_eq_inv, logitInv_def]
  have hsub : θ + lam⁻¹ * Real.log (y / (1 - y)) - θ = lam⁻¹ * Real.log (y / (1 - y)) := by ring
  rw [hsub, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul, Real.exp_neg,
    Real.exp_log (div_pos hy0 (sub_pos.mpr hy1))]
  have h1y : 1 - y ≠ 0 := ne_of_gt (sub_pos.mpr hy1)
  have hy0' : y ≠ 0 := ne_of_gt hy0
  field_simp [h1y, hy0']
  ring

theorem logitInv_logisticPos {x θ lam : ℝ} (hlam : lam ≠ 0) :
    logitInv (logisticPos x θ lam) θ lam = x := by
  rw [logitInv_def, logisticPos_eq_inv]
  have hexp : 0 < Real.exp (-(lam * (x - θ))) := Real.exp_pos _
  have hden : 1 + Real.exp (-(lam * (x - θ))) ≠ 0 := by positivity
  have hratio :
      (1 / (1 + Real.exp (-(lam * (x - θ))))) /
          (1 - 1 / (1 + Real.exp (-(lam * (x - θ))))) =
        Real.exp (lam * (x - θ)) := by
    rw [Real.exp_neg]
    have hexp' : Real.exp (lam * (x - θ)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    field_simp [hexp', hden]
    ring
  rw [hratio, Real.log_exp, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul]
  ring

theorem hasDerivAt_logisticPosAntideriv {x θ lam : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (fun t ↦ logisticPosAntideriv t θ lam) (logisticPos x θ lam) x := by
  unfold logisticPosAntideriv
  have hlin : HasDerivAt (fun t : ℝ ↦ lam * (t - θ)) lam x := by
    simpa using ((hasDerivAt_id x).sub_const θ).const_mul lam
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (lam * (t - θ)))
      (Real.exp (lam * (x - θ)) * lam) x := by
    simpa using (hlin.exp).const_add 1
  have hpos : 1 + Real.exp (lam * (x - θ)) ≠ 0 := by positivity
  have hlog := (hexp.log hpos).const_mul lam⁻¹
  convert hlog using 1
  rw [logisticPos_eq_inv, Real.exp_neg]
  have he : Real.exp (lam * (x - θ)) ≠ 0 := ne_of_gt (Real.exp_pos _)
  field_simp [hlam, he, hpos]
  ring

/-! ### Comparison with Hill Functions at the Threshold (Section 2.2, Table 1) -/

theorem hillPos_zero {θ n : ℝ} (hn : 0 < n) : hillPos 0 θ n = 0 := by
  rw [hillPos_def, Real.zero_rpow (ne_of_gt hn), zero_div]

theorem hillNeg_zero {θ n : ℝ} (hθ : 0 < θ) (hn : 0 < n) : hillNeg 0 θ n = 1 := by
  rw [hillNeg_def, Real.zero_rpow (ne_of_gt hn), add_zero]
  exact div_self (ne_of_gt (Real.rpow_pos_of_pos hθ n))

theorem hillPos_self {θ n : ℝ} (hθ : 0 < θ) : hillPos θ θ n = 1 / 2 := by
  rw [hillPos_def]
  have hpos : θ ^ n ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hθ n)
  field_simp [hpos]
  ring

theorem hasDerivAt_hillPos_self {θ n : ℝ} (hθ : 0 < θ) :
    HasDerivAt (fun x ↦ hillPos x θ n) (n / (4 * θ)) θ := by
  unfold hillPos
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ n) (n * θ ^ (n - 1)) θ := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hθ)))
  have hden : HasDerivAt (fun x : ℝ ↦ θ ^ n + x ^ n) (n * θ ^ (n - 1)) θ := by
    simpa using hpow.const_add (θ ^ n)
  have hne : θ ^ n + θ ^ n ≠ 0 := by positivity
  have hq := hpow.div hden hne
  convert hq using 1
  have hθ' : θ ≠ 0 := ne_of_gt hθ
  have hθn : θ ^ n ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hθ n)
  have hsplit : θ ^ (n - 1) = θ ^ n / θ := by
    rw [Real.rpow_sub hθ, Real.rpow_one]
  rw [hsplit]
  field_simp [hθ', hθn]
  ring

theorem slope_matching_hill_logistic {θ n : ℝ} (hθ : 0 < θ) :
    logisticPos θ θ (n / θ) = hillPos θ θ n ∧
    deriv (fun x ↦ logisticPos x θ (n / θ)) θ = deriv (fun x ↦ hillPos x θ n) θ := by
  refine ⟨by rw [logisticPos_self, hillPos_self hθ], ?_⟩
  rw [deriv_logisticPos_self, (hasDerivAt_hillPos_self hθ).deriv]
  ring

/-! ### Weighted vs. Fixed-Weight Rescaling Equivalence (Section 4.4) -/

theorem logisticPos_weighted_eq_rescaled {x θ lam w : ℝ} (hw : w ≠ 0) :
    logisticPos (w * x) θ lam = logisticPos x (θ / w) (lam * w) := by
  rw [logisticPos_def, logisticPos_def]
  congr 1
  field_simp [hw]

theorem logisticNeg_weighted_eq_rescaled {x θ lam w : ℝ} (hw : w ≠ 0) :
    logisticNeg (w * x) θ lam = logisticNeg x (θ / w) (lam * w) := by
  rw [logisticNeg_def, logisticNeg_def]
  congr 1
  field_simp [hw]

/-- Product-of-logistics weighted vs. fixed-weight equivalence (eqs. (15)–(16)). -/
theorem prod_logistic_weighted_eq_rescaled {ι : Type*} (A R : Finset ι)
    (x : ι → ℝ) (θA lamA wA θR lamR wR : ι → ℝ)
    (hwA : ∀ j ∈ A, wA j ≠ 0) (hwR : ∀ k ∈ R, wR k ≠ 0) :
    (∏ j ∈ A, logisticPos (wA j * x j) (θA j) (lamA j)) *
      (∏ k ∈ R, logisticNeg (wR k * x k) (θR k) (lamR k)) =
    (∏ j ∈ A, logisticPos (x j) (θA j / wA j) (lamA j * wA j)) *
      (∏ k ∈ R, logisticNeg (x k) (θR k / wR k) (lamR k * wR k)) := by
  congr 1
  · exact Finset.prod_congr rfl fun j hj ↦ logisticPos_weighted_eq_rescaled (hwA j hj)
  · exact Finset.prod_congr rfl fun k hk ↦ logisticNeg_weighted_eq_rescaled (hwR k hk)

/-! ### Scalar Integrating-Factor Comparison and Box Invariance -/

/-- Exact variation-of-constants identity for a scalar synthesis–degradation ODE
$\dot{x}(t) = \kappa \phi(t) - \gamma x(t)$ on $[0, \infty)$. -/
theorem scalar_ode_variation_of_constants {x φ : ℝ → ℝ} {κ γ : ℝ}
    (hcont : ContinuousOn φ (Ici 0))
    (hderiv : ∀ t ∈ Ici 0, HasDerivWithinAt x (κ * φ t - γ * x t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (γ * t) * x t - x 0 = ∫ s in (0 : ℝ)..t, Real.exp (γ * s) * (κ * φ s) := by
  have hg_deriv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivWithinAt (fun u ↦ Real.exp (γ * u) * x u)
        (Real.exp (γ * s) * (κ * φ s)) (Ici 0) s := by
    intro s hs
    have hs0 : s ∈ Ici (0 : ℝ) := by
      rw [uIcc_of_le ht] at hs
      exact hs.1
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (γ * u)) (Real.exp (γ * s) * γ) (Ici 0) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ γ * u) γ s := by
        simpa using (hasDerivAt_id s).const_mul γ
      exact (h1.exp).hasDerivWithinAt
    have hmul := hexp.mul (hderiv s hs0)
    convert hmul using 1
    ring
  have hg_int : IntervalIntegrable (fun s ↦ Real.exp (γ * s) * (κ * φ s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact ((continuous_const.mul continuous_id).rexp.continuousOn).mul
      (continuousOn_const.mul (hcont.mono fun s hs ↦ hs.1))
  have hg_cont : ContinuousOn (fun u ↦ Real.exp (γ * u) * x u) (Icc 0 t) := by
    intro s hs
    exact (hg_deriv s (by rw [uIcc_of_le ht]; exact hs)).continuousWithinAt.mono
      (fun u hu ↦ hu.1)
  have hg_ioo : ∀ s ∈ Ioo (0 : ℝ) t,
      HasDerivAt (fun u ↦ Real.exp (γ * u) * x u) (Real.exp (γ * s) * (κ * φ s)) s := by
    intro s hs
    exact (hg_deriv s (by rw [uIcc_of_le ht]; exact ⟨le_of_lt hs.1, le_of_lt hs.2⟩)).hasDerivAt
      (Ici_mem_nhds hs.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_ioo hg_int
  simpa using hftc.symm

/-- Integrating-factor lower and upper bounds for $\dot{x} = \kappa \phi(t) - \gamma x$
when $a \le \phi(t) \le b$ on $[0, \infty)$. -/
theorem scalar_ode_bounds_of_Icc {x φ : ℝ → ℝ} {κ γ a b : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ)
    (hcont : ContinuousOn φ (Ici 0))
    (hderiv : ∀ t ∈ Ici 0, HasDerivWithinAt x (κ * φ t - γ * x t) (Ici 0) t)
    (hlo : ∀ t ∈ Ici 0, a ≤ φ t) (hhi : ∀ t ∈ Ici 0, φ t ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(γ * t)) * x 0 + (κ / γ) * a * (1 - Real.exp (-(γ * t))) ≤ x t ∧
    x t ≤ Real.exp (-(γ * t)) * x 0 + (κ / γ) * b * (1 - Real.exp (-(γ * t))) := by
  have hvoc := scalar_ode_variation_of_constants hcont hderiv ht
  have hint_exp : ∫ s in (0 : ℝ)..t, Real.exp (γ * s) = (Real.exp (γ * t) - 1) / γ := by
    have hderiv_e : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u ↦ Real.exp (γ * u) / γ) (Real.exp (γ * s)) s := by
      intro s _
      have h1 : HasDerivAt (fun u : ℝ ↦ γ * u) γ s := by
        simpa using (hasDerivAt_id s).const_mul γ
      convert (h1.exp.div_const γ) using 1
      field_simp [ne_of_gt hγ]
    have hcont_e : IntervalIntegrable (fun s ↦ Real.exp (γ * s)) volume 0 t :=
      ((continuous_const.mul continuous_id).rexp).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_e hcont_e]
    simp [sub_div]
  have hint_phi : IntervalIntegrable (fun s ↦ Real.exp (γ * s) * (κ * φ s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact ((continuous_const.mul continuous_id).rexp.continuousOn).mul
      (continuousOn_const.mul (hcont.mono fun s hs ↦ hs.1))
  have hint_const : ∀ c : ℝ,
      ∫ s in (0 : ℝ)..t, Real.exp (γ * s) * (κ * c) =
        (κ / γ) * c * (Real.exp (γ * t) - 1) := by
    intro c
    have hrew : (fun s ↦ Real.exp (γ * s) * (κ * c)) = fun s ↦ (κ * c) * Real.exp (γ * s) := by
      ext s; ring
    rw [hrew, intervalIntegral.integral_const_mul, hint_exp]
    ring
  have h_le_lo : (κ / γ) * a * (Real.exp (γ * t) - 1) ≤ Real.exp (γ * t) * x t - x 0 := by
    rw [hvoc, ← hint_const a]
    apply intervalIntegral.integral_mono_on ht
    · exact (((continuous_const.mul continuous_id).rexp).mul
        continuous_const).intervalIntegrable _ _
    · exact hint_phi
    · intro s hs
      have h1 : κ * a ≤ κ * φ s := mul_le_mul_of_nonneg_left (hlo s hs.1) (le_of_lt hκ)
      exact mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
  have h_le_hi : Real.exp (γ * t) * x t - x 0 ≤ (κ / γ) * b * (Real.exp (γ * t) - 1) := by
    rw [hvoc, ← hint_const b]
    apply intervalIntegral.integral_mono_on ht
    · exact hint_phi
    · exact (((continuous_const.mul continuous_id).rexp).mul
        continuous_const).intervalIntegrable _ _
    · intro s hs
      have h1 : κ * φ s ≤ κ * b := mul_le_mul_of_nonneg_left (hhi s hs.1) (le_of_lt hκ)
      exact mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
  have hexp_pos : 0 < Real.exp (-(γ * t)) := Real.exp_pos _
  have hmul_id : Real.exp (-(γ * t)) * Real.exp (γ * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  constructor
  · have := mul_le_mul_of_nonneg_left h_le_lo (le_of_lt hexp_pos)
    have hlhs : Real.exp (-(γ * t)) * ((κ / γ) * a * (Real.exp (γ * t) - 1)) =
        (κ / γ) * a * (1 - Real.exp (-(γ * t))) := by
      calc Real.exp (-(γ * t)) * ((κ / γ) * a * (Real.exp (γ * t) - 1))
          = (κ / γ) * a * (Real.exp (-(γ * t)) * Real.exp (γ * t) - Real.exp (-(γ * t))) := by
            ring
        _ = (κ / γ) * a * (1 - Real.exp (-(γ * t))) := by rw [hmul_id]
    have hrhs : Real.exp (-(γ * t)) * (Real.exp (γ * t) * x t - x 0) =
        x t - Real.exp (-(γ * t)) * x 0 := by
      calc Real.exp (-(γ * t)) * (Real.exp (γ * t) * x t - x 0)
          = (Real.exp (-(γ * t)) * Real.exp (γ * t)) * x t - Real.exp (-(γ * t)) * x 0 := by ring
        _ = x t - Real.exp (-(γ * t)) * x 0 := by rw [hmul_id, one_mul]
    linarith
  · have := mul_le_mul_of_nonneg_left h_le_hi (le_of_lt hexp_pos)
    have hrhs : Real.exp (-(γ * t)) * ((κ / γ) * b * (Real.exp (γ * t) - 1)) =
        (κ / γ) * b * (1 - Real.exp (-(γ * t))) := by
      calc Real.exp (-(γ * t)) * ((κ / γ) * b * (Real.exp (γ * t) - 1))
          = (κ / γ) * b * (Real.exp (-(γ * t)) * Real.exp (γ * t) - Real.exp (-(γ * t))) := by
            ring
        _ = (κ / γ) * b * (1 - Real.exp (-(γ * t))) := by rw [hmul_id]
    have hlhs : Real.exp (-(γ * t)) * (Real.exp (γ * t) * x t - x 0) =
        x t - Real.exp (-(γ * t)) * x 0 := by
      calc Real.exp (-(γ * t)) * (Real.exp (γ * t) * x t - x 0)
          = (Real.exp (-(γ * t)) * Real.exp (γ * t)) * x t - Real.exp (-(γ * t)) * x 0 := by ring
        _ = x t - Real.exp (-(γ * t)) * x 0 := by rw [hmul_id, one_mul]
    linarith

/-- Forward invariance of `[0, κ / γ]` and global bounds `[min (x 0) 0, max (x 0) (κ / γ)]`
for any scalar ODE $\dot{x} = \kappa \phi(t) - \gamma x$ with $\phi(t) \in [0, 1]$. -/
theorem scalar_ode_global_bounds_and_invariance {x φ : ℝ → ℝ} {κ γ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ)
    (hcont : ContinuousOn φ (Ici 0))
    (hderiv : ∀ t ∈ Ici 0, HasDerivWithinAt x (κ * φ t - γ * x t) (Ici 0) t)
    (hphi : ∀ t ∈ Ici 0, φ t ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    min (x 0) 0 ≤ x t ∧ x t ≤ max (x 0) (κ / γ) := by
  have hb := scalar_ode_bounds_of_Icc hκ hγ hcont hderiv
    (fun s hs ↦ (hphi s hs).1) (fun s hs ↦ (hphi s hs).2) ht
  have he_pos : 0 < Real.exp (-(γ * t)) := Real.exp_pos _
  have he_le : Real.exp (-(γ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : Real.exp (-(γ * t)) * x 0 ≤ x t := by simpa using hb.1
  have h2 : x t ≤ Real.exp (-(γ * t)) * x 0 + (κ / γ) * (1 - Real.exp (-(γ * t))) := by
    simpa using hb.2
  constructor
  · have hmin0 : min (x 0) 0 ≤ 0 := min_le_right _ _
    have hminx : min (x 0) 0 ≤ x 0 := min_le_left _ _
    nlinarith
  · have hmax1 : x 0 ≤ max (x 0) (κ / γ) := le_max_left _ _
    have hmax2 : κ / γ ≤ max (x 0) (κ / γ) := le_max_right _ _
    nlinarith

/-- Forward invariance of `[0, κ / γ]` when $x(0) \in [0, \kappa / \gamma]$ and
$\phi(t) \in [0, 1]$. -/
theorem scalar_ode_forward_invariant_Icc {x φ : ℝ → ℝ} {κ γ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ)
    (hcont : ContinuousOn φ (Ici 0))
    (hderiv : ∀ t ∈ Ici 0, HasDerivWithinAt x (κ * φ t - γ * x t) (Ici 0) t)
    (hphi : ∀ t ∈ Ici 0, φ t ∈ Icc (0 : ℝ) 1)
    (hx0 : x 0 ∈ Icc (0 : ℝ) (κ / γ))
    {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ Icc (0 : ℝ) (κ / γ) := by
  have hgb := scalar_ode_global_bounds_and_invariance hκ hγ hcont hderiv hphi ht
  rw [min_eq_right hx0.1, max_eq_right hx0.2] at hgb
  exact hgb

/-- Finite-time entry into `[0, κ / γ]` when $\phi(t)$ is strictly bounded away from $0$ and $1$:
$0 < a \le \phi(t) \le b < 1$ on $[0, \infty)$. -/
theorem scalar_ode_finite_time_entry {x φ : ℝ → ℝ} {κ γ a b : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (ha : 0 < a) (hb : b < 1)
    (hcont : ContinuousOn φ (Ici 0))
    (hderiv : ∀ t ∈ Ici 0, HasDerivWithinAt x (κ * φ t - γ * x t) (Ici 0) t)
    (hlo : ∀ t ∈ Ici 0, a ≤ φ t) (hhi : ∀ t ∈ Ici 0, φ t ≤ b) :
    ∃ T ≥ 0, ∀ t ≥ T, x t ∈ Icc (0 : ℝ) (κ / γ) := by
  have he : Tendsto (fun t ↦ Real.exp (-(γ * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hγ))
  have hlim_lo : Tendsto
      (fun t ↦ Real.exp (-(γ * t)) * x 0 + (κ / γ) * a * (1 - Real.exp (-(γ * t))))
      atTop (𝓝 ((κ / γ) * a)) := by
    simpa using (he.mul_const (x 0)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub he).const_mul ((κ / γ) * a))
  have hlim_hi : Tendsto
      (fun t ↦ Real.exp (-(γ * t)) * x 0 + (κ / γ) * b * (1 - Real.exp (-(γ * t))))
      atTop (𝓝 ((κ / γ) * b)) := by
    simpa using (he.mul_const (x 0)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub he).const_mul ((κ / γ) * b))
  have hpos_a : 0 < (κ / γ) * a := mul_pos (div_pos hκ hγ) ha
  have hlt_b : (κ / γ) * b < κ / γ := by
    have hρ : 0 < κ / γ := div_pos hκ hγ
    nlinarith
  have hev_lo : ∀ᶠ t in atTop,
      0 < Real.exp (-(γ * t)) * x 0 + (κ / γ) * a * (1 - Real.exp (-(γ * t))) :=
    hlim_lo.eventually (Ioi_mem_nhds hpos_a)
  have hev_hi : ∀ᶠ t in atTop,
      Real.exp (-(γ * t)) * x 0 + (κ / γ) * b * (1 - Real.exp (-(γ * t))) < κ / γ :=
    hlim_hi.eventually (Iio_mem_nhds hlt_b)
  rcases (Filter.eventually_atTop.mp (hev_lo.and hev_hi)) with ⟨T₀, hT₀⟩
  refine ⟨max T₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have ht1 : T₀ ≤ t := le_trans (le_max_left _ _) ht
  have hbounds := scalar_ode_bounds_of_Icc hκ hγ hcont hderiv hlo hhi ht0
  have hT := hT₀ t ht1
  exact ⟨le_trans (le_of_lt hT.1) hbounds.1, le_trans hbounds.2 (le_of_lt hT.2)⟩

/-! ### One-Dimensional Barbalat Lemma -/

/-- Barbalat's lemma for a non-negative globally Lipschitz function on $[0, \infty)$ with
uniformly bounded integrals $\int_0^T g(t)\,dt \le M$: then $g(t) \to 0$ as $t \to \infty$. -/
theorem barbalat_of_lipschitzOn {g : ℝ → ℝ} {L M : ℝ}
    (hL : 0 < L)
    (hnonneg : ∀ t ≥ 0, 0 ≤ g t)
    (hlip : ∀ s ≥ 0, ∀ t ≥ 0, |g s - g t| ≤ L * |s - t|)
    (hcont : ContinuousOn g (Ici 0))
    (hint : ∀ T ≥ 0, ∫ t in (0 : ℝ)..T, g t ≤ M) :
    Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  -- Construct a sequence `t_k` spaced by `2 δ` where `g(t_k) ≥ ε`, with `δ = ε / (2 L)`.
  set δ : ℝ := ε / (2 * L) with hδ_def
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hstep : ∀ A : ℝ, ∃ t ≥ max A 0, ε ≤ g t := by
    intro A
    rcases hnot (max A 0) with ⟨t, ht, hgt⟩
    refine ⟨t, ht, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg t (le_trans (le_max_right _ _) ht))] at hgt
    exact hgt
  -- Pick `n` disjoint intervals `[t_k, t_k + δ]` on which `g ≥ ε / 2`.
  have hchunk : ∀ k : ℕ, ∃ T : ℝ, 0 ≤ T ∧ (k : ℝ) * ((ε / 2) * δ) ≤ ∫ t in (0 : ℝ)..T, g t := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, le_rfl, ?_⟩
      simp
    | succ k ih =>
      rcases ih with ⟨T, hT0, hT⟩
      rcases hstep T with ⟨t₁, ht₁, hgt₁⟩
      have ht₁T : T ≤ t₁ := le_trans (le_max_left _ _) ht₁
      have ht₁0 : 0 ≤ t₁ := le_trans hT0 ht₁T
      refine ⟨t₁ + δ, by linarith, ?_⟩
      have hint_0_T : IntervalIntegrable g volume 0 T :=
        (hcont.mono (by rw [uIcc_of_le hT0]; intro u hu; exact hu.1)).intervalIntegrable
      have hint_T_t1 : IntervalIntegrable g volume T t₁ :=
        (hcont.mono (by
          rw [uIcc_of_le ht₁T]
          intro u hu; exact le_trans hT0 hu.1)).intervalIntegrable
      have hint_t1_end : IntervalIntegrable g volume t₁ (t₁ + δ) :=
        (hcont.mono (by
          rw [uIcc_of_le (by linarith)]
          intro u hu; exact le_trans ht₁0 hu.1)).intervalIntegrable
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint_0_T hint_T_t1
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_0_T.trans hint_T_t1) hint_t1_end
      have hmid_nonneg : 0 ≤ ∫ t in T..t₁, g t :=
        intervalIntegral.integral_nonneg ht₁T fun s hs ↦ hnonneg s (le_trans hT0 hs.1)
      have htail_ge : (ε / 2) * δ ≤ ∫ t in t₁..(t₁ + δ), g t := by
        have hconst : (ε / 2) * δ = ∫ _ in t₁..(t₁ + δ), (ε / 2 : ℝ) := by
          rw [intervalIntegral.integral_const]
          simp [smul_eq_mul, mul_comm]
        rw [hconst]
        apply intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const hint_t1_end
        intro s hs
        have hs0 : 0 ≤ s := le_trans ht₁0 hs.1
        have hd : |g s - g t₁| ≤ L * |s - t₁| := hlip s hs0 t₁ ht₁0
        have hst : |s - t₁| ≤ δ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
          linarith [hs.2]
        have hLδ : L * δ = ε / 2 := by
          rw [hδ_def]
          field_simp [ne_of_gt hL]
        have hsub : g t₁ - g s ≤ L * δ := by
          have := (abs_le.mp hd).1
          nlinarith
        linarith
      rw [← hsplit2, ← hsplit1]
      push_cast
      linarith
  have hpos_chunk : 0 < (ε / 2) * δ := mul_pos (half_pos hε) hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (M / ((ε / 2) * δ))
  rcases hchunk k with ⟨T, hT0, hT⟩
  have hMT : ∫ t in (0 : ℝ)..T, g t ≤ M := hint T hT0
  have hlt : M < (k : ℝ) * ((ε / 2) * δ) := (div_lt_iff₀ hpos_chunk).mp hk
  linarith

end Papers.arxiv_2606_11028
