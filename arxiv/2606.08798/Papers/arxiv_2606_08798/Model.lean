module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Ismail Belgacem, "State-Feedback Control of Logistic-Based
Gene Regulatory Networks: Closed-Form Lyapunov Certificates, Monostabilization,
and Delay-Uniform Stability", arXiv:2606.08798 (2026-06-07),
https://arxiv.org/abs/2606.08798. Original paper copyright (c) 2026 Ismail
Belgacem, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Logistic Gene Regulatory Network Model and Control Architecture

Formalization of the logistic and Hill regulatory functions, multi-gene network products,
control architectures (argument-modulating Architecture A, additive Architecture B, and
output-multiplicative control), and the two-gene benchmark oscillator from Section 2 of
Ismail Belgacem, *State-Feedback Control of Logistic-Based Gene Regulatory Networks: Closed-Form
Lyapunov Certificates, Monostabilization, and Delay-Uniform Stability* (`arXiv:2606.08798`).

## Main declarations

- **Scalar logistic sigmoids**: `LogisticGRN.logisticAct`, `LogisticGRN.logisticRep`,
  `LogisticGRN.logisticAct_def`, `LogisticGRN.logisticRep_def`,
  `LogisticGRN.logisticRep_eq_one_sub`, `LogisticGRN.logisticAct_add_logisticRep`,
  `LogisticGRN.logisticAct_shift`, `LogisticGRN.logisticRep_shift`,
  `LogisticGRN.logisticAct_pos`, `LogisticGRN.logisticAct_lt_one`,
  `LogisticGRN.logisticRep_pos`, `LogisticGRN.logisticRep_lt_one`,
  `LogisticGRN.logisticAct_zero`, `LogisticGRN.logisticRep_zero`,
  `LogisticGRN.logisticAct_self`, `LogisticGRN.logisticRep_self`,
  `LogisticGRN.logisticAct_strictMono`, `LogisticGRN.logisticRep_strictAnti`,
  `LogisticGRN.tendsto_logisticAct_atTop`, `LogisticGRN.tendsto_logisticAct_atBot`,
  `LogisticGRN.tendsto_logisticRep_atTop`, `LogisticGRN.tendsto_logisticRep_atBot`,
  `LogisticGRN.hasDerivAt_logisticAct`, `LogisticGRN.hasDerivAt_logisticRep`,
  `LogisticGRN.contDiff_logisticAct`, `LogisticGRN.contDiff_logisticRep`,
  `LogisticGRN.mul_one_sub_le_quarter`, `LogisticGRN.mul_one_sub_eq_quarter_iff`,
  `LogisticGRN.logisticAct_deriv_le_quarter`, `LogisticGRN.logisticAct_deriv_at_self`,
  `LogisticGRN.abs_logisticRep_deriv_le_quarter`, `LogisticGRN.abs_logisticAct_sub_le`,
  `LogisticGRN.abs_logisticRep_sub_le`.
- **Scalar Hill functions**: `LogisticGRN.hillAct`, `LogisticGRN.hillRep`,
  `LogisticGRN.hillAct_def`, `LogisticGRN.hillRep_def`, `LogisticGRN.hillAct_zero`,
  `LogisticGRN.hillRep_zero`, `LogisticGRN.hillAct_nonneg`, `LogisticGRN.hillAct_lt_one`,
  `LogisticGRN.hillRep_pos`, `LogisticGRN.hillRep_le_one`, `LogisticGRN.hillAct_add_hillRep`,
  `LogisticGRN.hasDerivAt_hillAct`, `LogisticGRN.hasDerivAt_hillRep`.
- **Multi-gene network products and vector fields**: `LogisticGRN.logisticProd`,
  `LogisticGRN.logisticProd_pos`, `LogisticGRN.logisticProd_le_one`,
  `LogisticGRN.logisticProd_sub_abs_le`, `LogisticGRN.logisticProd_sub_abs_le_union`,
  `LogisticGRN.logisticProdPartial`, `LogisticGRN.hasFDerivAt_logisticProd`,
  `LogisticGRN.abs_logisticProdPartial_pos`, `LogisticGRN.abs_logisticProdPartial_le`,
  `LogisticGRN.logisticProdPartial_eq_zero`, `LogisticGRN.hillProd`,
  `LogisticGRN.hillProd_eq_zero_of_mem`, `LogisticGRN.hillProd_nonneg`,
  `LogisticGRN.hillProd_le_one`, `LogisticGRN.argModulatingField`,
  `LogisticGRN.additiveOpenLoopField`, `LogisticGRN.outputMultField`.
- **Two-gene benchmark**: `LogisticGRN.twoGeneOpenLoopField`,
  `LogisticGRN.twoGeneOpenLoopField_apply_zero`,
  `LogisticGRN.twoGeneOpenLoopField_apply_one`,
  `LogisticGRN.twoGeneOpenLoopField_eq_additiveOpenLoopField`,
  `LogisticGRN.twoGene_basal_wakeup_pos`.

## Source correspondence

- `Paper_StateFeedback_arxiv.tex` (`arXiv:2606.08798`):
  - Section 2: Definition, Section 2.1, and Section 2.2.
  - Hill activation/repression comparison formulas in Section 1 (`lines 98--100`) and
    Section 3.3 (`lines 724--750`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_08798

namespace LogisticGRN

open Filter Real
open scoped Topology ContDiff

/-! ### Scalar logistic sigmoids -/

section LogisticScalar

/-- Activating logistic sigmoid $f^+(x; \theta, \lambda) = (1 + e^{-\lambda(x - \theta)})^{-1}$.
Defined via `Real.sigmoid (lam * (x - θ))`. -/
noncomputable def logisticAct (θ lam x : ℝ) : ℝ :=
  Real.sigmoid (lam * (x - θ))

/-- Repressing logistic sigmoid $f^-(x; \theta, \lambda) = (1 + e^{\lambda(x - \theta)})^{-1}$.
Defined via `Real.sigmoid (-lam * (x - θ))`. -/
noncomputable def logisticRep (θ lam x : ℝ) : ℝ :=
  Real.sigmoid (-lam * (x - θ))

/-- Unfolding identity for `LogisticGRN.logisticAct`. -/
theorem logisticAct_def (θ lam x : ℝ) :
    logisticAct θ lam x = Real.sigmoid (lam * (x - θ)) :=
  rfl

/-- Unfolding identity for `LogisticGRN.logisticRep`. -/
theorem logisticRep_def (θ lam x : ℝ) :
    logisticRep θ lam x = Real.sigmoid (-lam * (x - θ)) :=
  rfl

/-- Explicit exponential formula for `LogisticGRN.logisticAct`. -/
theorem logisticAct_eq_inv (θ lam x : ℝ) :
    logisticAct θ lam x = (1 + Real.exp (-lam * (x - θ)))⁻¹ := by
  rw [logisticAct_def, Real.sigmoid_def, neg_mul]

/-- Explicit exponential formula for `LogisticGRN.logisticRep`. -/
theorem logisticRep_eq_inv (θ lam x : ℝ) :
    logisticRep θ lam x = (1 + Real.exp (lam * (x - θ)))⁻¹ := by
  rw [logisticRep_def, Real.sigmoid_def, neg_mul, neg_neg]

/-- Complementarity identity $f^-(x; \theta, \lambda) = 1 - f^+(x; \theta, \lambda)$. -/
@[grind =]
theorem logisticRep_eq_one_sub (θ lam x : ℝ) :
    logisticRep θ lam x = 1 - logisticAct θ lam x := by
  rw [logisticRep_def, logisticAct_def, neg_mul, Real.sigmoid_neg]

/-- Sum of activating and repressing logistic sigmoids equals $1$. -/
@[simp, grind =]
theorem logisticAct_add_logisticRep (θ lam x : ℝ) :
    logisticAct θ lam x + logisticRep θ lam x = 1 := by
  rw [logisticRep_eq_one_sub, add_sub_cancel]

/-- Argument translation identity for `LogisticGRN.logisticAct`. -/
@[simp, grind =]
theorem logisticAct_shift (θ lam y c : ℝ) :
    logisticAct θ lam (y + c) = logisticAct (θ - c) lam y := by
  simp only [logisticAct_def]
  ring_nf

/-- Argument translation identity for `LogisticGRN.logisticRep`. -/
@[simp, grind =]
theorem logisticRep_shift (θ lam y c : ℝ) :
    logisticRep θ lam (y + c) = logisticRep (θ - c) lam y := by
  simp only [logisticRep_def]
  ring_nf

/-- Strict positivity of `LogisticGRN.logisticAct`. -/
@[bound]
theorem logisticAct_pos (θ lam x : ℝ) : 0 < logisticAct θ lam x :=
  Real.sigmoid_pos _

/-- Strict upper bound `logisticAct θ lam x < 1`. -/
@[bound]
theorem logisticAct_lt_one (θ lam x : ℝ) : logisticAct θ lam x < 1 :=
  Real.sigmoid_lt_one _

/-- Strict positivity of `LogisticGRN.logisticRep`. -/
@[bound]
theorem logisticRep_pos (θ lam x : ℝ) : 0 < logisticRep θ lam x :=
  Real.sigmoid_pos _

/-- Strict upper bound `logisticRep θ lam x < 1`. -/
@[bound]
theorem logisticRep_lt_one (θ lam x : ℝ) : logisticRep θ lam x < 1 :=
  Real.sigmoid_lt_one _

/-- Basal value of `LogisticGRN.logisticAct` at `x = 0`. -/
@[simp, grind =]
theorem logisticAct_zero (θ lam : ℝ) :
    logisticAct θ lam 0 = (1 + Real.exp (lam * θ))⁻¹ := by
  rw [logisticAct_eq_inv]
  ring_nf

/-- Value of `LogisticGRN.logisticRep` at `x = 0`. -/
@[simp, grind =]
theorem logisticRep_zero (θ lam : ℝ) :
    logisticRep θ lam 0 = (1 + Real.exp (-lam * θ))⁻¹ := by
  rw [logisticRep_eq_inv]
  ring_nf

/-- Value of `LogisticGRN.logisticAct` at the threshold `x = θ`. -/
@[simp, grind =]
theorem logisticAct_self (θ lam : ℝ) : logisticAct θ lam θ = 2⁻¹ := by
  simp [logisticAct_def]

/-- Value of `LogisticGRN.logisticRep` at the threshold `x = θ`. -/
@[simp, grind =]
theorem logisticRep_self (θ lam : ℝ) : logisticRep θ lam θ = 2⁻¹ := by
  rw [logisticRep_eq_one_sub, logisticAct_self]
  norm_num

/-- `LogisticGRN.logisticAct θ lam` is strictly increasing for `0 < lam`. -/
theorem logisticAct_strictMono (θ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    StrictMono (logisticAct θ lam) := by
  intro x y hxy
  rw [logisticAct_def, logisticAct_def]
  exact Real.sigmoid_strictMono (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy θ) hlam)

/-- `LogisticGRN.logisticRep θ lam` is strictly decreasing for `0 < lam`. -/
theorem logisticRep_strictAnti (θ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    StrictAnti (logisticRep θ lam) := by
  intro x y hxy
  rw [logisticRep_eq_one_sub, logisticRep_eq_one_sub]
  exact sub_lt_sub_left (logisticAct_strictMono θ hlam hxy) 1

/-- Limit of `LogisticGRN.logisticAct θ lam` as `x → +∞` when `0 < lam`. -/
theorem tendsto_logisticAct_atTop (θ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (logisticAct θ lam) atTop (𝓝 1) := by
  refine Real.tendsto_sigmoid_atTop.comp ?_
  exact tendsto_const_nhds.pos_mul_atTop hlam (tendsto_id.atTop_add tendsto_const_nhds)

/-- Limit of `LogisticGRN.logisticAct θ lam` as `x → -∞` when `0 < lam`. -/
theorem tendsto_logisticAct_atBot (θ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (logisticAct θ lam) atBot (𝓝 0) := by
  refine Real.tendsto_sigmoid_atBot.comp ?_
  exact tendsto_const_nhds.pos_mul_atBot hlam (tendsto_id.atBot_add tendsto_const_nhds)

/-- Limit of `LogisticGRN.logisticRep θ lam` as `x → +∞` when `0 < lam`. -/
theorem tendsto_logisticRep_atTop (θ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (logisticRep θ lam) atTop (𝓝 0) := by
  have h : logisticRep θ lam = fun x ↦ 1 - logisticAct θ lam x :=
    funext (logisticRep_eq_one_sub θ lam)
  rw [h]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_logisticAct_atTop θ hlam)

/-- Limit of `LogisticGRN.logisticRep θ lam` as `x → -∞` when `0 < lam`. -/
theorem tendsto_logisticRep_atBot (θ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (logisticRep θ lam) atBot (𝓝 1) := by
  have h : logisticRep θ lam = fun x ↦ 1 - logisticAct θ lam x :=
    funext (logisticRep_eq_one_sub θ lam)
  rw [h]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_logisticAct_atBot θ hlam)

/-- Derivative of `LogisticGRN.logisticAct θ lam` at `x`:
$\lambda f^+(x)(1 - f^+(x))$. -/
theorem hasDerivAt_logisticAct (θ lam x : ℝ) :
    HasDerivAt (logisticAct θ lam)
      (lam * logisticAct θ lam x * (1 - logisticAct θ lam x)) x := by
  have harg : HasDerivAt (fun y ↦ lam * (y - θ)) lam x := by
    simpa using ((hasDerivAt_id x).sub_const θ).const_mul lam
  have hfun : logisticAct θ lam = Real.sigmoid ∘ fun y ↦ lam * (y - θ) :=
    funext (logisticAct_def θ lam)
  rw [hfun]
  convert (Real.hasDerivAt_sigmoid (lam * (x - θ))).comp x harg using 1
  simp only [Function.comp_apply]
  ring

/-- Derivative of `LogisticGRN.logisticRep θ lam` at `x`:
$-\lambda f^-(x)(1 - f^-(x))$. -/
theorem hasDerivAt_logisticRep (θ lam x : ℝ) :
    HasDerivAt (logisticRep θ lam)
      (-lam * logisticRep θ lam x * (1 - logisticRep θ lam x)) x := by
  have harg : HasDerivAt (fun y ↦ -lam * (y - θ)) (-lam) x := by
    simpa using ((hasDerivAt_id x).sub_const θ).const_mul (-lam)
  have hfun : logisticRep θ lam = Real.sigmoid ∘ fun y ↦ -lam * (y - θ) :=
    funext (logisticRep_def θ lam)
  rw [hfun]
  convert (Real.hasDerivAt_sigmoid (-lam * (x - θ))).comp x harg using 1
  simp only [Function.comp_apply]
  ring

/-- Smoothness (`C^ω` / `C^∞`) of `LogisticGRN.logisticAct θ lam`. -/
@[fun_prop]
theorem contDiff_logisticAct (θ lam : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (logisticAct θ lam) := by
  have h : logisticAct θ lam = Real.sigmoid ∘ fun x ↦ lam * (x - θ) :=
    funext (logisticAct_def θ lam)
  rw [h]
  exact (_root_.contDiff_sigmoid.of_le le_top).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- Smoothness (`C^ω` / `C^∞`) of `LogisticGRN.logisticRep θ lam`. -/
@[fun_prop]
theorem contDiff_logisticRep (θ lam : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (logisticRep θ lam) := by
  have h : logisticRep θ lam = Real.sigmoid ∘ fun x ↦ -lam * (x - θ) :=
    funext (logisticRep_def θ lam)
  rw [h]
  exact (_root_.contDiff_sigmoid.of_le le_top).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- Universal quadratic bound $p(1 - p) \le 1/4$ for any real $p$. -/
theorem mul_one_sub_le_quarter (p : ℝ) : p * (1 - p) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- Equality characterization $p(1 - p) = 1/4 \iff p = 1/2$. -/
theorem mul_one_sub_eq_quarter_iff (p : ℝ) : p * (1 - p) = 1 / 4 ↔ p = 1 / 2 := by
  constructor
  · intro h
    nlinarith [sq_nonneg (p - 1 / 2)]
  · rintro rfl
    norm_num

/-- Universal slope bound $\lambda f^+(x)(1 - f^+(x)) \le \lambda / 4$ for `0 ≤ lam`. -/
theorem logisticAct_deriv_le_quarter (θ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    lam * logisticAct θ lam x * (1 - logisticAct θ lam x) ≤ lam / 4 := by
  rw [mul_assoc]
  calc
    lam * (logisticAct θ lam x * (1 - logisticAct θ lam x))
      ≤ lam * (1 / 4) := mul_le_mul_of_nonneg_left (mul_one_sub_le_quarter _) hlam
    _ = lam / 4 := by ring

/-- The maximum logistic slope $\lambda / 4$ is attained at the threshold `x = θ`. -/
theorem logisticAct_deriv_at_self (θ lam : ℝ) :
    lam * logisticAct θ lam θ * (1 - logisticAct θ lam θ) = lam / 4 := by
  rw [logisticAct_self]
  ring

/-- Universal derivative magnitude bound for `LogisticGRN.logisticRep` when `0 ≤ lam`. -/
theorem abs_logisticRep_deriv_le_quarter (θ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    |(-lam * logisticRep θ lam x * (1 - logisticRep θ lam x))| ≤ lam / 4 := by
  have hp : 0 ≤ logisticRep θ lam x := (logisticRep_pos θ lam x).le
  have h1p : 0 ≤ 1 - logisticRep θ lam x := sub_nonneg.mpr (logisticRep_lt_one θ lam x).le
  have hnn : 0 ≤ lam * logisticRep θ lam x * (1 - logisticRep θ lam x) := by positivity
  have hneg : -lam * logisticRep θ lam x * (1 - logisticRep θ lam x) =
      -(lam * logisticRep θ lam x * (1 - logisticRep θ lam x)) := by ring
  rw [hneg, abs_neg, abs_of_nonneg hnn, mul_assoc]
  calc
    lam * (logisticRep θ lam x * (1 - logisticRep θ lam x))
      ≤ lam * (1 / 4) := mul_le_mul_of_nonneg_left (mul_one_sub_le_quarter _) hlam
    _ = lam / 4 := by ring

/-- Global Lipschitz bound `|logisticAct θ lam x - logisticAct θ lam y| ≤ (lam / 4) * |x - y|`
for `0 ≤ lam`. -/
theorem abs_logisticAct_sub_le (θ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x y : ℝ) :
    |logisticAct θ lam x - logisticAct θ lam y| ≤ (lam / 4) * |x - y| := by
  have hderiv : ∀ z ∈ Set.univ,
      HasDerivWithinAt (logisticAct θ lam)
        (lam * logisticAct θ lam z * (1 - logisticAct θ lam z)) Set.univ z :=
    fun z _ ↦ (hasDerivAt_logisticAct θ lam z).hasDerivWithinAt
  have hbound : ∀ z ∈ Set.univ,
      ‖lam * logisticAct θ lam z * (1 - logisticAct θ lam z)‖ ≤ lam / 4 := by
    intro z _
    have hp : 0 ≤ logisticAct θ lam z := (logisticAct_pos θ lam z).le
    have h1p : 0 ≤ 1 - logisticAct θ lam z := sub_nonneg.mpr (logisticAct_lt_one θ lam z).le
    have hnn : 0 ≤ lam * logisticAct θ lam z * (1 - logisticAct θ lam z) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact logisticAct_deriv_le_quarter θ hlam z
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (Set.mem_univ y) (Set.mem_univ x)

/-- Global Lipschitz bound `|logisticRep θ lam x - logisticRep θ lam y| ≤ (lam / 4) * |x - y|`
for `0 ≤ lam`. -/
theorem abs_logisticRep_sub_le (θ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x y : ℝ) :
    |logisticRep θ lam x - logisticRep θ lam y| ≤ (lam / 4) * |x - y| := by
  have hdiff : logisticRep θ lam x - logisticRep θ lam y =
      -(logisticAct θ lam x - logisticAct θ lam y) := by
    rw [logisticRep_eq_one_sub, logisticRep_eq_one_sub]
    ring
  rw [hdiff, abs_neg]
  exact abs_logisticAct_sub_le θ hlam x y

end LogisticScalar

/-! ### Scalar Hill functions -/

section HillScalar

/-- Activating Hill function $h^+(x; \theta, n) = x^n / (x^n + \theta^n)$. -/
noncomputable def hillAct (θ n x : ℝ) : ℝ :=
  x ^ n / (x ^ n + θ ^ n)

/-- Repressing Hill function $h^-(x; \theta, n) = \theta^n / (x^n + \theta^n)$. -/
noncomputable def hillRep (θ n x : ℝ) : ℝ :=
  θ ^ n / (x ^ n + θ ^ n)

/-- Unfolding identity for `LogisticGRN.hillAct`. -/
theorem hillAct_def (θ n x : ℝ) :
    hillAct θ n x = x ^ n / (x ^ n + θ ^ n) :=
  rfl

/-- Unfolding identity for `LogisticGRN.hillRep`. -/
theorem hillRep_def (θ n x : ℝ) :
    hillRep θ n x = θ ^ n / (x ^ n + θ ^ n) :=
  rfl

/-- Vanishing of the activating Hill function at `x = 0` for `n ≠ 0`. -/
@[simp, grind =]
theorem hillAct_zero (θ : ℝ) {n : ℝ} (hn : n ≠ 0) : hillAct θ n 0 = 0 := by
  rw [hillAct_def, Real.zero_rpow hn, zero_div]

/-- Value of the repressing Hill function at `x = 0` for `0 < θ` and `n ≠ 0`. -/
@[simp, grind =]
theorem hillRep_zero {θ n : ℝ} (hθ : 0 < θ) (hn : n ≠ 0) : hillRep θ n 0 = 1 := by
  have hpos : θ ^ n ≠ 0 := (Real.rpow_pos_of_pos hθ n).ne'
  rw [hillRep_def, Real.zero_rpow hn, zero_add, div_self hpos]

/-- Nonnegativity of `LogisticGRN.hillAct` for `0 ≤ x` and `0 < θ`. -/
@[bound]
theorem hillAct_nonneg {θ : ℝ} (hθ : 0 < θ) (n : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ hillAct θ n x := by
  have hx' : 0 ≤ x ^ n := Real.rpow_nonneg hx n
  have hθ' : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
  rw [hillAct_def]; positivity

/-- Strict upper bound `hillAct θ n x < 1` for `0 ≤ x` and `0 < θ`. -/
@[bound]
theorem hillAct_lt_one {θ : ℝ} (hθ : 0 < θ) (n : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    hillAct θ n x < 1 := by
  have hx' : 0 ≤ x ^ n := Real.rpow_nonneg hx n
  have hθ' : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
  rw [hillAct_def, div_lt_one (by positivity)]
  linarith

/-- Strict positivity of `LogisticGRN.hillRep` for `0 ≤ x` and `0 < θ`. -/
@[bound]
theorem hillRep_pos {θ : ℝ} (hθ : 0 < θ) (n : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 < hillRep θ n x := by
  have hx' : 0 ≤ x ^ n := Real.rpow_nonneg hx n
  have hθ' : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
  rw [hillRep_def]; positivity

/-- Upper bound `hillRep θ n x ≤ 1` for `0 ≤ x` and `0 < θ`. -/
@[bound]
theorem hillRep_le_one {θ : ℝ} (hθ : 0 < θ) (n : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    hillRep θ n x ≤ 1 := by
  have hx' : 0 ≤ x ^ n := Real.rpow_nonneg hx n
  have hθ' : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
  rw [hillRep_def, div_le_one (by positivity)]
  linarith

/-- Sum of activating and repressing Hill functions equals $1$ when `0 ≤ x` and `0 < θ`. -/
theorem hillAct_add_hillRep {θ : ℝ} (hθ : 0 < θ) (n : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    hillAct θ n x + hillRep θ n x = 1 := by
  have hx' : 0 ≤ x ^ n := Real.rpow_nonneg hx n
  have hθ' : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
  rw [hillAct_def, hillRep_def, ← add_div]
  exact div_self (by positivity)

/-- Derivative of the activating Hill function for `0 < θ` and `0 < x`:
$n \theta^n x^{n - 1} / (x^n + \theta^n)^2$. -/
theorem hasDerivAt_hillAct {θ : ℝ} (hθ : 0 < θ) (n : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hillAct θ n) (n * θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2) x := by
  have hnum : HasDerivAt (fun y : ℝ ↦ y ^ n) (n * x ^ (n - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hden : HasDerivAt (fun y : ℝ ↦ y ^ n + θ ^ n) (n * x ^ (n - 1)) x := by
    simpa using hnum.add_const (θ ^ n)
  have hpos : x ^ n + θ ^ n ≠ 0 :=
    (add_pos (Real.rpow_pos_of_pos hx n) (Real.rpow_pos_of_pos hθ n)).ne'
  rw [show hillAct θ n = fun y ↦ y ^ n / (y ^ n + θ ^ n) from funext (hillAct_def θ n)]
  convert hnum.div hden hpos using 1
  ring

/-- Derivative of the repressing Hill function for `0 < θ` and `0 < x`:
$-n \theta^n x^{n - 1} / (x^n + \theta^n)^2$. -/
theorem hasDerivAt_hillRep {θ : ℝ} (hθ : 0 < θ) (n : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hillRep θ n) (-(n * θ ^ n * x ^ (n - 1)) / (x ^ n + θ ^ n) ^ 2) x := by
  have hnum : HasDerivAt (fun y : ℝ ↦ y ^ n) (n * x ^ (n - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hden : HasDerivAt (fun y : ℝ ↦ y ^ n + θ ^ n) (n * x ^ (n - 1)) x := by
    simpa using hnum.add_const (θ ^ n)
  have hpos : x ^ n + θ ^ n ≠ 0 :=
    (add_pos (Real.rpow_pos_of_pos hx n) (Real.rpow_pos_of_pos hθ n)).ne'
  rw [show hillRep θ n = fun y ↦ θ ^ n / (y ^ n + θ ^ n) from funext (hillRep_def θ n)]
  convert (hasDerivAt_const x (θ ^ n)).div hden hpos using 1
  ring

end HillScalar

/-! ### Multi-gene regulatory networks and control architectures -/

section NetworkModel

private lemma abs_prod_sub_prod_le {κ : Type*} (s : Finset κ) (a b : κ → ℝ)
    (ha0 : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∀ j ∈ s, a j ≤ 1)
    (hb0 : ∀ j ∈ s, 0 ≤ b j) (hb1 : ∀ j ∈ s, b j ≤ 1) :
    |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ ∑ j ∈ s, |a j - b j| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.prod_insert hks, Finset.sum_insert hks]
    have ha_s0 : 0 ≤ ∏ j ∈ s, a j :=
      Finset.prod_nonneg fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
    have ha_s1 : ∏ j ∈ s, a j ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj))
    have hb_k0 : 0 ≤ b k := hb0 k (Finset.mem_insert_self k s)
    have hb_k1 : b k ≤ 1 := hb1 k (Finset.mem_insert_self k s)
    have hid : a k * ∏ j ∈ s, a j - b k * ∏ j ∈ s, b j =
        (a k - b k) * ∏ j ∈ s, a j + b k * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    have htri : |a k * ∏ j ∈ s, a j - b k * ∏ j ∈ s, b j| ≤
        |a k - b k| * |∏ j ∈ s, a j| + |b k| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| := by
      rw [hid]
      simpa [abs_mul] using
        abs_add_le ((a k - b k) * ∏ j ∈ s, a j) (b k * (∏ j ∈ s, a j - ∏ j ∈ s, b j))
    have h1 : |a k - b k| * |∏ j ∈ s, a j| ≤ |a k - b k| := by
      rw [abs_of_nonneg ha_s0]; exact mul_le_of_le_one_right (abs_nonneg _) ha_s1
    have h2 : |b k| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ |∏ j ∈ s, a j - ∏ j ∈ s, b j| := by
      rw [abs_of_nonneg hb_k0]; exact mul_le_of_le_one_left (abs_nonneg _) hb_k1
    have h3 := ih (fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb1 j (Finset.mem_insert_of_mem hj))
    linarith

private lemma prod_logisticAct_nonneg {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ ι) : 0 ≤ ∏ j ∈ s, logisticAct (θ j) lam (x j) :=
  Finset.prod_nonneg fun _ _ ↦ (logisticAct_pos _ _ _).le

private lemma prod_logisticAct_le_one {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ ι) : ∏ j ∈ s, logisticAct (θ j) lam (x j) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ (logisticAct_pos _ _ _).le)
    (fun _ _ ↦ (logisticAct_lt_one _ _ _).le)

private lemma prod_logisticRep_nonneg {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ ι) : 0 ≤ ∏ k ∈ s, logisticRep (θ k) lam (x k) :=
  Finset.prod_nonneg fun _ _ ↦ (logisticRep_pos _ _ _).le

private lemma prod_logisticRep_le_one {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ ι) : ∏ k ∈ s, logisticRep (θ k) lam (x k) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ (logisticRep_pos _ _ _).le)
    (fun _ _ ↦ (logisticRep_lt_one _ _ _).le)

variable {ι : Type*}

/-- Multi-gene logistic regulatory production factor
$f_i(\mathbf{x}) = (\prod_{j \in \mathcal{A}_i} f^+(x_j; \theta_{ij}, \lambda))
(\prod_{k \in \mathcal{R}_i} f^-(x_k; \theta_{ik}, \lambda))$. -/
noncomputable def logisticProd (A R : ι → Finset ι) (θ : ι → ι → ℝ) (lam : ℝ) (i : ι)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (∏ j ∈ A i, logisticAct (θ i j) lam (x j)) * (∏ k ∈ R i, logisticRep (θ i k) lam (x k))

/-- Unfolding identity for `LogisticGRN.logisticProd`. -/
theorem logisticProd_def (A R : ι → Finset ι) (θ : ι → ι → ℝ) (lam : ℝ) (i : ι)
    (x : EuclideanSpace ℝ ι) :
    logisticProd A R θ lam i x =
      (∏ j ∈ A i, logisticAct (θ i j) lam (x j)) *
        (∏ k ∈ R i, logisticRep (θ i k) lam (x k)) :=
  rfl

/-- Strict positivity of `LogisticGRN.logisticProd` everywhere on `EuclideanSpace ℝ ι`. -/
@[bound]
theorem logisticProd_pos (A R : ι → Finset ι) (θ : ι → ι → ℝ) (lam : ℝ) (i : ι)
    (x : EuclideanSpace ℝ ι) : 0 < logisticProd A R θ lam i x := by
  rw [logisticProd_def]
  exact mul_pos (Finset.prod_pos fun j _ ↦ logisticAct_pos _ _ _)
    (Finset.prod_pos fun k _ ↦ logisticRep_pos _ _ _)

/-- Upper bound `logisticProd A R θ lam i x ≤ 1` everywhere on `EuclideanSpace ℝ ι`. -/
@[bound]
theorem logisticProd_le_one (A R : ι → Finset ι) (θ : ι → ι → ℝ) (lam : ℝ) (i : ι)
    (x : EuclideanSpace ℝ ι) : logisticProd A R θ lam i x ≤ 1 := by
  rw [logisticProd_def]
  exact (mul_le_of_le_one_left (prod_logisticRep_nonneg (R i) (θ i) lam x)
    (prod_logisticAct_le_one (A i) (θ i) lam x)).trans
    (prod_logisticRep_le_one (R i) (θ i) lam x)

/-- Global Lipschitz estimate for `LogisticGRN.logisticProd` over activating and repressing
regulators. -/
theorem logisticProd_sub_abs_le (A R : ι → Finset ι) (θ : ι → ι → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (i : ι) (x y : EuclideanSpace ℝ ι) :
    |logisticProd A R θ lam i x - logisticProd A R θ lam i y| ≤
      (lam / 4) * ((∑ j ∈ A i, |x j - y j|) + ∑ k ∈ R i, |x k - y k|) := by
  rw [logisticProd_def, logisticProd_def]
  set pAx := ∏ j ∈ A i, logisticAct (θ i j) lam (x j)
  set pAy := ∏ j ∈ A i, logisticAct (θ i j) lam (y j)
  set pRx := ∏ k ∈ R i, logisticRep (θ i k) lam (x k)
  set pRy := ∏ k ∈ R i, logisticRep (θ i k) lam (y k)
  have hpRx0 := prod_logisticRep_nonneg (R i) (θ i) lam x
  have hpRx1 := prod_logisticRep_le_one (R i) (θ i) lam x
  have hpAy0 := prod_logisticAct_nonneg (A i) (θ i) lam y
  have hpAy1 := prod_logisticAct_le_one (A i) (θ i) lam y
  have htri : |pAx * pRx - pAy * pRy| ≤ |pAx - pAy| + |pRx - pRy| := by
    rw [show pAx * pRx - pAy * pRy = (pAx - pAy) * pRx + pAy * (pRx - pRy) from by ring]
    have hadd := abs_add_le ((pAx - pAy) * pRx) (pAy * (pRx - pRy))
    rw [abs_mul, abs_mul, abs_of_nonneg hpRx0, abs_of_nonneg hpAy0] at hadd
    linarith [mul_le_of_le_one_right (abs_nonneg (pAx - pAy)) hpRx1,
      mul_le_of_le_one_left (abs_nonneg (pRx - pRy)) hpAy1]
  have hprodA : |pAx - pAy| ≤ ∑ j ∈ A i, |logisticAct (θ i j) lam (x j) -
      logisticAct (θ i j) lam (y j)| :=
    abs_prod_sub_prod_le (A i) (fun j ↦ logisticAct (θ i j) lam (x j))
      (fun j ↦ logisticAct (θ i j) lam (y j))
      (fun _ _ ↦ (logisticAct_pos _ _ _).le) (fun _ _ ↦ (logisticAct_lt_one _ _ _).le)
      (fun _ _ ↦ (logisticAct_pos _ _ _).le) (fun _ _ ↦ (logisticAct_lt_one _ _ _).le)
  have hprodR : |pRx - pRy| ≤ ∑ k ∈ R i, |logisticRep (θ i k) lam (x k) -
      logisticRep (θ i k) lam (y k)| :=
    abs_prod_sub_prod_le (R i) (fun k ↦ logisticRep (θ i k) lam (x k))
      (fun k ↦ logisticRep (θ i k) lam (y k))
      (fun _ _ ↦ (logisticRep_pos _ _ _).le) (fun _ _ ↦ (logisticRep_lt_one _ _ _).le)
      (fun _ _ ↦ (logisticRep_pos _ _ _).le) (fun _ _ ↦ (logisticRep_lt_one _ _ _).le)
  have hsumA : ∑ j ∈ A i, |logisticAct (θ i j) lam (x j) - logisticAct (θ i j) lam (y j)| ≤
      (lam / 4) * ∑ j ∈ A i, |x j - y j| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ abs_logisticAct_sub_le (θ i j) hlam (x j) (y j)
  have hsumR : ∑ k ∈ R i, |logisticRep (θ i k) lam (x k) - logisticRep (θ i k) lam (y k)| ≤
      (lam / 4) * ∑ k ∈ R i, |x k - y k| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ abs_logisticRep_sub_le (θ i k) hlam (x k) (y k)
  linarith

/-- Disjoint-regulator version of `LogisticGRN.logisticProd_sub_abs_le`, summed over `A i ∪ R i`. -/
theorem logisticProd_sub_abs_le_union [DecidableEq ι] (A R : ι → Finset ι) (θ : ι → ι → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) {i : ι} (hdisj : Disjoint (A i) (R i))
    (x y : EuclideanSpace ℝ ι) :
    |logisticProd A R θ lam i x - logisticProd A R θ lam i y| ≤
      (lam / 4) * ∑ j ∈ A i ∪ R i, |x j - y j| := by
  rw [Finset.sum_union hdisj]
  exact logisticProd_sub_abs_le A R θ hlam i x y

/-- Partial derivative $\partial f_i / \partial x_j(\mathbf{x})$ of
`LogisticGRN.logisticProd A R θ lam i` assuming disjoint activating and repressing sets
$j \in \mathcal{A}_i \sqcup \mathcal{R}_i$. -/
noncomputable def logisticProdPartial [DecidableEq ι] (A R : ι → Finset ι) (θ : ι → ι → ℝ)
    (lam : ℝ) (i j : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  if j ∈ A i then
    lam * (1 - logisticAct (θ i j) lam (x j)) * logisticProd A R θ lam i x
  else if j ∈ R i then
    -lam * (1 - logisticRep (θ i j) lam (x j)) * logisticProd A R θ lam i x
  else 0

/-- Unfolding identity for `LogisticGRN.logisticProdPartial`. -/
theorem logisticProdPartial_def [DecidableEq ι] (A R : ι → Finset ι) (θ : ι → ι → ℝ)
    (lam : ℝ) (i j : ι) (x : EuclideanSpace ℝ ι) :
    logisticProdPartial A R θ lam i j x =
      if j ∈ A i then
        lam * (1 - logisticAct (θ i j) lam (x j)) * logisticProd A R θ lam i x
      else if j ∈ R i then
        -lam * (1 - logisticRep (θ i j) lam (x j)) * logisticProd A R θ lam i x
      else 0 :=
  rfl

/-- Coordinate partial derivative of `LogisticGRN.logisticProd` when `j ∈ A i`. -/
@[simp, grind =]
theorem logisticProdPartial_of_mem_act [DecidableEq ι] (A R : ι → Finset ι) (θ : ι → ι → ℝ)
    (lam : ℝ) {i j : ι} (hj : j ∈ A i) (x : EuclideanSpace ℝ ι) :
    logisticProdPartial A R θ lam i j x =
      lam * (1 - logisticAct (θ i j) lam (x j)) * logisticProd A R θ lam i x := by
  simp [logisticProdPartial_def, hj]

/-- Coordinate partial derivative of `LogisticGRN.logisticProd` when `j ∈ R i` and `j ∉ A i`. -/
@[simp, grind =]
theorem logisticProdPartial_of_mem_rep [DecidableEq ι] (A R : ι → Finset ι) (θ : ι → ι → ℝ)
    (lam : ℝ) {i j : ι} (hjA : j ∉ A i) (hjR : j ∈ R i) (x : EuclideanSpace ℝ ι) :
    logisticProdPartial A R θ lam i j x =
      -lam * (1 - logisticRep (θ i j) lam (x j)) * logisticProd A R θ lam i x := by
  simp [logisticProdPartial_def, hjA, hjR]

/-- Vanishing of `LogisticGRN.logisticProdPartial` outside `A i ∪ R i`. -/
@[simp, grind =]
theorem logisticProdPartial_eq_zero [DecidableEq ι] (A R : ι → Finset ι) (θ : ι → ι → ℝ)
    (lam : ℝ) {i j : ι} (hj : j ∉ A i ∪ R i) (x : EuclideanSpace ℝ ι) :
    logisticProdPartial A R θ lam i j x = 0 := by
  rw [Finset.mem_union, not_or] at hj
  simp [logisticProdPartial_def, hj.1, hj.2]

/-- Alternate form of `LogisticGRN.logisticProdPartial` for `j ∈ A i` factoring out `f_j(1 - f_j)`
and the remaining factors. -/
theorem logisticProdPartial_of_mem_act_eq [DecidableEq ι] (A R : ι → Finset ι) (θ : ι → ι → ℝ)
    (lam : ℝ) {i j : ι} (hj : j ∈ A i) (x : EuclideanSpace ℝ ι) :
    logisticProdPartial A R θ lam i j x =
      lam * logisticAct (θ i j) lam (x j) * (1 - logisticAct (θ i j) lam (x j)) *
        (∏ a ∈ (A i).erase j, logisticAct (θ i a) lam (x a)) *
        (∏ k ∈ R i, logisticRep (θ i k) lam (x k)) := by
  rw [logisticProdPartial_of_mem_act A R θ lam hj, logisticProd_def,
    ← Finset.mul_prod_erase (A i) (fun a ↦ logisticAct (θ i a) lam (x a)) hj]
  ring

/-- Alternate form of `LogisticGRN.logisticProdPartial` for `j ∈ R i` and `j ∉ A i` factoring out
`f_j(1 - f_j)` and the remaining factors. -/
theorem logisticProdPartial_of_mem_rep_eq [DecidableEq ι] (A R : ι → Finset ι) (θ : ι → ι → ℝ)
    (lam : ℝ) {i j : ι} (hjA : j ∉ A i) (hjR : j ∈ R i) (x : EuclideanSpace ℝ ι) :
    logisticProdPartial A R θ lam i j x =
      -lam * logisticRep (θ i j) lam (x j) * (1 - logisticRep (θ i j) lam (x j)) *
        (∏ a ∈ A i, logisticAct (θ i a) lam (x a)) *
        (∏ k ∈ (R i).erase j, logisticRep (θ i k) lam (x k)) := by
  rw [logisticProdPartial_of_mem_rep A R θ lam hjA hjR, logisticProd_def,
    ← Finset.mul_prod_erase (R i) (fun k ↦ logisticRep (θ i k) lam (x k)) hjR]
  ring

/-- Fréchet derivative of `LogisticGRN.logisticProd A R θ lam i` at `x : EuclideanSpace ℝ ι`
when `Disjoint (A i) (R i)`. -/
theorem hasFDerivAt_logisticProd [Finite ι] [DecidableEq ι] (A R : ι → Finset ι)
    (θ : ι → ι → ℝ) (lam : ℝ) {i : ι} (hdisj : Disjoint (A i) (R i))
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (logisticProd A R θ lam i)
      (∑ j ∈ A i ∪ R i,
        logisticProdPartial A R θ lam i j x • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
  have := Fintype.ofFinite ι
  have hAct : ∀ a ∈ A i, HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ logisticAct (θ i a) lam (y a))
      ((lam * logisticAct (θ i a) lam (x a) * (1 - logisticAct (θ i a) lam (x a))) •
        EuclideanSpace.proj (𝕜 := ℝ) a) x := fun a _ ↦ by
    have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y a)
        (EuclideanSpace.proj (𝕜 := ℝ) a) x := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x a
    simpa [Function.comp_def] using
      (hasDerivAt_logisticAct (θ i a) lam (x a)).comp_hasFDerivAt x hcoord
  have hRep : ∀ k ∈ R i, HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ logisticRep (θ i k) lam (y k))
      ((-lam * logisticRep (θ i k) lam (x k) * (1 - logisticRep (θ i k) lam (x k))) •
        EuclideanSpace.proj (𝕜 := ℝ) k) x := fun k _ ↦ by
    have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y k)
        (EuclideanSpace.proj (𝕜 := ℝ) k) x := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x k
    simpa [Function.comp_def] using
      (hasDerivAt_logisticRep (θ i k) lam (x k)).comp_hasFDerivAt x hcoord
  have hMul := (HasFDerivAt.finsetProd hAct).mul (HasFDerivAt.finsetProd hRep)
  have hfun : logisticProd A R θ lam i =
      ((fun y : EuclideanSpace ℝ ι ↦ ∏ j ∈ A i, logisticAct (θ i j) lam (y j)) *
        (fun y : EuclideanSpace ℝ ι ↦ ∏ k ∈ R i, logisticRep (θ i k) lam (y k))) := by
    ext y; simp [logisticProd_def]
  rw [hfun]
  refine hMul.congr_fderiv ?_
  rw [Finset.sum_union hdisj, Finset.smul_sum, Finset.smul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [logisticProdPartial_of_mem_act_eq A R θ lam ha x]
    simp only [smul_smul]; congr 1; ring
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkA : k ∉ A i := Finset.disjoint_right.mp hdisj hk
    rw [logisticProdPartial_of_mem_rep_eq A R θ lam hkA hk x]
    simp only [smul_smul]; congr 1; ring

/-- Strict positivity of `|logisticProdPartial A R θ lam i j x|` for every regulator
`j ∈ A i ∪ R i` when `0 < lam`. -/
theorem abs_logisticProdPartial_pos [DecidableEq ι] (A R : ι → Finset ι) (θ : ι → ι → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {i j : ι} (hj : j ∈ A i ∪ R i) (x : EuclideanSpace ℝ ι) :
    0 < |logisticProdPartial A R θ lam i j x| := by
  have hprod := logisticProd_pos A R θ lam i x
  by_cases hjA : j ∈ A i
  · rw [logisticProdPartial_of_mem_act A R θ lam hjA]
    have h1 : 0 < 1 - logisticAct (θ i j) lam (x j) := sub_pos.mpr (logisticAct_lt_one _ _ _)
    positivity
  · have hjR : j ∈ R i := (Finset.mem_union.mp hj).resolve_left hjA
    rw [logisticProdPartial_of_mem_rep A R θ lam hjA hjR]
    have h1 : 0 < 1 - logisticRep (θ i j) lam (x j) := sub_pos.mpr (logisticRep_lt_one _ _ _)
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hlam, abs_of_pos h1, abs_of_pos hprod]
    positivity

/-- Uniform upper bound `|logisticProdPartial A R θ lam i j x| ≤ lam / 4` when `0 ≤ lam`. -/
theorem abs_logisticProdPartial_le [DecidableEq ι] (A R : ι → Finset ι) (θ : ι → ι → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (i j : ι) (x : EuclideanSpace ℝ ι) :
    |logisticProdPartial A R θ lam i j x| ≤ lam / 4 := by
  by_cases hjA : j ∈ A i
  · rw [logisticProdPartial_of_mem_act_eq A R θ lam hjA]
    have hpA1 := prod_logisticAct_le_one ((A i).erase j) (θ i) lam x
    have hpR0 := prod_logisticRep_nonneg (R i) (θ i) lam x
    have hpR1 := prod_logisticRep_le_one (R i) (θ i) lam x
    have hprod0 := mul_nonneg (prod_logisticAct_nonneg ((A i).erase j) (θ i) lam x) hpR0
    have hprod1 : (∏ a ∈ (A i).erase j, logisticAct (θ i a) lam (x a)) *
        (∏ k ∈ R i, logisticRep (θ i k) lam (x k)) ≤ 1 :=
      (mul_le_of_le_one_left hpR0 hpA1).trans hpR1
    have hf : 0 ≤ logisticAct (θ i j) lam (x j) := (logisticAct_pos _ _ _).le
    have hf1 : 0 ≤ 1 - logisticAct (θ i j) lam (x j) :=
      sub_nonneg.mpr (logisticAct_lt_one _ _ _).le
    have hslope0 : 0 ≤ lam * logisticAct (θ i j) lam (x j) * (1 - logisticAct (θ i j) lam (x j)) :=
      by positivity
    rw [mul_assoc _ (∏ a ∈ (A i).erase j, _) _, abs_of_nonneg (mul_nonneg hslope0 hprod0)]
    exact (mul_le_of_le_one_right hslope0 hprod1).trans
      (logisticAct_deriv_le_quarter (θ i j) hlam (x j))
  · by_cases hjR : j ∈ R i
    · rw [logisticProdPartial_of_mem_rep_eq A R θ lam hjA hjR]
      have hpA1 := prod_logisticAct_le_one (A i) (θ i) lam x
      have hpR0 := prod_logisticRep_nonneg ((R i).erase j) (θ i) lam x
      have hpR1 := prod_logisticRep_le_one ((R i).erase j) (θ i) lam x
      have hprod0 := mul_nonneg (prod_logisticAct_nonneg (A i) (θ i) lam x) hpR0
      have hprod1 : (∏ a ∈ A i, logisticAct (θ i a) lam (x a)) *
          (∏ k ∈ (R i).erase j, logisticRep (θ i k) lam (x k)) ≤ 1 :=
        (mul_le_of_le_one_left hpR0 hpA1).trans hpR1
      rw [mul_assoc _ (∏ a ∈ A i, _) _, abs_mul, abs_of_nonneg hprod0]
      exact (mul_le_of_le_one_right (abs_nonneg _) hprod1).trans
        (abs_logisticRep_deriv_le_quarter (θ i j) hlam (x j))
    · have hj : j ∉ A i ∪ R i := fun h ↦ (Finset.mem_union.mp h).elim hjA hjR
      rw [logisticProdPartial_eq_zero A R θ lam hj, abs_zero]
      linarith

/-- Multi-gene Hill regulatory production factor
$h_i(\mathbf{x}) = (\prod_{j \in \mathcal{A}_i} h^+(x_j; \theta_{ij}, n))
(\prod_{k \in \mathcal{R}_i} h^-(x_k; \theta_{ik}, n))$. -/
noncomputable def hillProd (A R : ι → Finset ι) (θ : ι → ι → ℝ) (n : ℝ) (i : ι)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (∏ j ∈ A i, hillAct (θ i j) n (x j)) * (∏ k ∈ R i, hillRep (θ i k) n (x k))

/-- Unfolding identity for `LogisticGRN.hillProd`. -/
theorem hillProd_def (A R : ι → Finset ι) (θ : ι → ι → ℝ) (n : ℝ) (i : ι)
    (x : EuclideanSpace ℝ ι) :
    hillProd A R θ n i x =
      (∏ j ∈ A i, hillAct (θ i j) n (x j)) * (∏ k ∈ R i, hillRep (θ i k) n (x k)) :=
  rfl

/-- Vanishing of `LogisticGRN.hillProd` whenever an activating regulator `j ∈ A i` is zero
and `n ≠ 0`. -/
theorem hillProd_eq_zero_of_mem (A R : ι → Finset ι) (θ : ι → ι → ℝ) {n : ℝ} (hn : n ≠ 0)
    {i j : ι} (hj : j ∈ A i) {x : EuclideanSpace ℝ ι} (hxj : x j = 0) :
    hillProd A R θ n i x = 0 := by
  rw [hillProd_def]
  have hzero : ∏ a ∈ A i, hillAct (θ i a) n (x a) = 0 :=
    Finset.prod_eq_zero hj (by rw [hxj, hillAct_zero (θ i j) hn])
  rw [hzero, zero_mul]

/-- Nonnegativity of `LogisticGRN.hillProd` on the nonnegative orthant when thresholds are
positive. -/
theorem hillProd_nonneg (A R : ι → Finset ι) {θ : ι → ι → ℝ} (hθ : ∀ i j, 0 < θ i j) (n : ℝ)
    (i : ι) {x : EuclideanSpace ℝ ι} (hx : ∀ j, 0 ≤ x j) :
    0 ≤ hillProd A R θ n i x := by
  rw [hillProd_def]
  exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ hillAct_nonneg (hθ i j) n (hx j))
    (Finset.prod_nonneg fun k _ ↦ (hillRep_pos (hθ i k) n (hx k)).le)

/-- Upper bound `hillProd A R θ n i x ≤ 1` on the nonnegative orthant when thresholds are
positive. -/
theorem hillProd_le_one (A R : ι → Finset ι) {θ : ι → ι → ℝ} (hθ : ∀ i j, 0 < θ i j) (n : ℝ)
    (i : ι) {x : EuclideanSpace ℝ ι} (hx : ∀ j, 0 ≤ x j) :
    hillProd A R θ n i x ≤ 1 := by
  rw [hillProd_def]
  have hA1 : ∏ j ∈ A i, hillAct (θ i j) n (x j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ hillAct_nonneg (hθ i j) n (hx j))
      (fun j _ ↦ (hillAct_lt_one (hθ i j) n (hx j)).le)
  have hR0 : 0 ≤ ∏ k ∈ R i, hillRep (θ i k) n (x k) :=
    Finset.prod_nonneg fun k _ ↦ (hillRep_pos (hθ i k) n (hx k)).le
  have hR1 : ∏ k ∈ R i, hillRep (θ i k) n (x k) ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ ↦ (hillRep_pos (hθ i k) n (hx k)).le)
      (fun k _ ↦ hillRep_le_one (hθ i k) n (hx k))
  exact (mul_le_of_le_one_left hR0 hA1).trans hR1

/-- Architecture A (argument-modulating) vector field on `EuclideanSpace ℝ ι`:
$\dot{x}_i = \kappa_i f_i(\mathbf{x}; \mathbf{u}_i) - \gamma_i x_i$, where control inputs
`u i j` scale regulator coordinates `x j`. -/
noncomputable def argModulatingField (A R : ι → Finset ι) (κ γ : ι → ℝ) (θ : ι → ι → ℝ)
    (lam : ℝ) (u : ι → ι → ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦
    κ i * ((∏ j ∈ A i, logisticAct (θ i j) lam (u i j * x j)) *
        (∏ k ∈ R i, logisticRep (θ i k) lam (u i k * x k))) - γ i * x i

/-- Unfolding identity for `LogisticGRN.argModulatingField`. -/
theorem argModulatingField_def (A R : ι → Finset ι) (κ γ : ι → ℝ) (θ : ι → ι → ℝ) (lam : ℝ)
    (u : ι → ι → ℝ) (x : EuclideanSpace ℝ ι) :
    argModulatingField A R κ γ θ lam u x =
      WithLp.toLp 2 fun i ↦
        κ i * ((∏ j ∈ A i, logisticAct (θ i j) lam (u i j * x j)) *
            (∏ k ∈ R i, logisticRep (θ i k) lam (u i k * x k))) - γ i * x i :=
  rfl

/-- Coordinate evaluation of `LogisticGRN.argModulatingField`. -/
@[simp, grind =]
theorem argModulatingField_apply (A R : ι → Finset ι) (κ γ : ι → ℝ) (θ : ι → ι → ℝ) (lam : ℝ)
    (u : ι → ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    argModulatingField A R κ γ θ lam u x i =
      κ i * ((∏ j ∈ A i, logisticAct (θ i j) lam (u i j * x j)) *
          (∏ k ∈ R i, logisticRep (θ i k) lam (u i k * x k))) - γ i * x i :=
  rfl

/-- Architecture B (additive open-loop) vector field on `EuclideanSpace ℝ ι`:
$\dot{x}_i = \kappa_i f_i(\mathbf{x}) - \gamma_i x_i + u_i$. -/
noncomputable def additiveOpenLoopField (A R : ι → Finset ι) (κ γ : ι → ℝ) (θ : ι → ι → ℝ)
    (lam : ℝ) (u x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ κ i * logisticProd A R θ lam i x - γ i * x i + u i

/-- Unfolding identity for `LogisticGRN.additiveOpenLoopField`. -/
theorem additiveOpenLoopField_def (A R : ι → Finset ι) (κ γ : ι → ℝ) (θ : ι → ι → ℝ) (lam : ℝ)
    (u x : EuclideanSpace ℝ ι) :
    additiveOpenLoopField A R κ γ θ lam u x =
      WithLp.toLp 2 fun i ↦ κ i * logisticProd A R θ lam i x - γ i * x i + u i :=
  rfl

/-- Coordinate evaluation of `LogisticGRN.additiveOpenLoopField`. -/
@[simp, grind =]
theorem additiveOpenLoopField_apply (A R : ι → Finset ι) (κ γ : ι → ℝ) (θ : ι → ι → ℝ)
    (lam : ℝ) (u x : EuclideanSpace ℝ ι) (i : ι) :
    additiveOpenLoopField A R κ γ θ lam u x i =
      κ i * logisticProd A R θ lam i x - γ i * x i + u i :=
  rfl

/-- Output-multiplicative control vector field on `EuclideanSpace ℝ ι`:
$\dot{x}_i = \kappa_i u_i f_i(\mathbf{x}) - \gamma_i x_i$. -/
noncomputable def outputMultField (A R : ι → Finset ι) (κ γ : ι → ℝ) (θ : ι → ι → ℝ)
    (lam : ℝ) (u x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ κ i * u i * logisticProd A R θ lam i x - γ i * x i

/-- Unfolding identity for `LogisticGRN.outputMultField`. -/
theorem outputMultField_def (A R : ι → Finset ι) (κ γ : ι → ℝ) (θ : ι → ι → ℝ) (lam : ℝ)
    (u x : EuclideanSpace ℝ ι) :
    outputMultField A R κ γ θ lam u x =
      WithLp.toLp 2 fun i ↦ κ i * u i * logisticProd A R θ lam i x - γ i * x i :=
  rfl

/-- Coordinate evaluation of `LogisticGRN.outputMultField`. -/
@[simp, grind =]
theorem outputMultField_apply (A R : ι → Finset ι) (κ γ : ι → ℝ) (θ : ι → ι → ℝ) (lam : ℝ)
    (u x : EuclideanSpace ℝ ι) (i : ι) :
    outputMultField A R κ γ θ lam u x i =
      κ i * u i * logisticProd A R θ lam i x - γ i * x i :=
  rfl

end NetworkModel

/-! ### Two-gene activator-repressor benchmark -/

section TwoGeneBenchmark

/-- Two-gene activator-repressor benchmark in Architecture B on `EuclideanSpace ℝ (Fin 2)`:
gene 0 is repressed by gene 1, and gene 1 is activated by gene 0. -/
noncomputable def twoGeneOpenLoopField (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam : ℝ)
    (u x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[κ₁ * logisticRep θ₂ lam (x 1) - γ₁ * x 0 + u 0,
     κ₂ * logisticAct θ₁ lam (x 0) - γ₂ * x 1 + u 1]

/-- Unfolding identity for `LogisticGRN.twoGeneOpenLoopField`. -/
theorem twoGeneOpenLoopField_def (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam : ℝ)
    (u x : EuclideanSpace ℝ (Fin 2)) :
    twoGeneOpenLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam u x =
      !₂[κ₁ * logisticRep θ₂ lam (x 1) - γ₁ * x 0 + u 0,
         κ₂ * logisticAct θ₁ lam (x 0) - γ₂ * x 1 + u 1] :=
  rfl

/-- First coordinate of `LogisticGRN.twoGeneOpenLoopField`. -/
@[simp, grind =]
theorem twoGeneOpenLoopField_apply_zero (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam : ℝ)
    (u x : EuclideanSpace ℝ (Fin 2)) :
    twoGeneOpenLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam u x 0 =
      κ₁ * logisticRep θ₂ lam (x 1) - γ₁ * x 0 + u 0 :=
  rfl

/-- Second coordinate of `LogisticGRN.twoGeneOpenLoopField`. -/
@[simp, grind =]
theorem twoGeneOpenLoopField_apply_one (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam : ℝ)
    (u x : EuclideanSpace ℝ (Fin 2)) :
    twoGeneOpenLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam u x 1 =
      κ₂ * logisticAct θ₁ lam (x 0) - γ₂ * x 1 + u 1 :=
  rfl

/-- Bridge identifying `LogisticGRN.twoGeneOpenLoopField` as an explicit instance of
`LogisticGRN.additiveOpenLoopField` on `Fin 2`. -/
theorem twoGeneOpenLoopField_eq_additiveOpenLoopField (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam : ℝ)
    (u x : EuclideanSpace ℝ (Fin 2)) :
    twoGeneOpenLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam u x =
      additiveOpenLoopField
        ![∅, {0}]
        ![{1}, ∅]
        ![κ₁, κ₂]
        ![γ₁, γ₂]
        (fun i j ↦ if i = 0 ∧ j = 1 then θ₂ else θ₁)
        lam u x := by
  ext i
  fin_cases i
  · simp [logisticProd_def]
  · simp [logisticProd_def]

/-- Strict positivity of the two-gene open-loop wake-up drive at `(x, u) = (0, 0)` when
`0 < κ₁` and `0 < κ₂`. -/
theorem twoGene_basal_wakeup_pos {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (γ₁ γ₂ θ₁ θ₂ lam : ℝ) :
    0 < twoGeneOpenLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam 0 0 0 ∧
      0 < twoGeneOpenLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam 0 0 1 := by
  rw [twoGeneOpenLoopField_apply_zero, twoGeneOpenLoopField_apply_one]
  simp only [PiLp.zero_apply, mul_zero, sub_zero, add_zero]
  exact ⟨mul_pos hκ₁ (logisticRep_pos θ₂ lam 0), mul_pos hκ₂ (logisticAct_pos θ₁ lam 0)⟩

end TwoGeneBenchmark

end LogisticGRN

end Papers.arxiv_2606_08798

end
